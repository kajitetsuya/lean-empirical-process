/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockFidi
import DependentEmpiricalProcess.BlockResampling
import DependentEmpiricalProcess.SequentialDonsker
import DependentEmpiricalProcess.ArrayDonsker
import EmpiricalProcess.Bootstrap.Assembly
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# The block bootstrap for empirical processes of dependent data

From the data `x 0, x 1, …`, `k` blocks of `ℓ` consecutive observations are drawn with replacement from the `M` blocks that
start at the times `s 0, …, s (M - 1)`.

* `blockBootProcLInf`, `blockBootLawLInf`: the bootstrap empirical process in `ℓ^∞(𝓕)`, and its law given the data.
* `tendsto_measure_dBL_blockBootLawLInf`: the law of the bootstrap process is close in the bounded Lipschitz distance to a
  tight normal law with the long-run covariances, with probability tending to one.
* `IsBlockBootstrapConsistent`: this property for every choice of the blocks.
* `exists_weakConv_and_isBlockBootstrapConsistent`: the empirical process converges weakly to a tight normal limit, and the
  block bootstrap is consistent for that limit.

The length `ℓ n` and the number `k n` of the blocks tend to infinity, and neither is tied to the mixing rate. The starting
points are arbitrary, as long as no window of length `ℓ n` holds more than a bounded multiple of `M n / k n` of the `M n`
starting points. This limits the number of draws: for moving blocks in a sample of size `n`, `k n` is at most of the order of
`n / ℓ n`.

The class has small oscillation over all finite sets of times. That is more than the Donsker property. For example, let
`X t = (ξ t, ξ (t + 1))` with an independent sequence `ξ`, and let the class consist of the functions `(u, v) ↦ c u - c v`.
The empirical process is a telescoping sum and tends to zero if the `c` are uniformly bounded. The sum over a block leaves the
values at its two ends, and these do not cancel between blocks. If the class of the `c` is large enough, the bootstrap process
does not tend to zero. `DependentEmpiricalProcessExamples.BlockBootstrapFailure` proves a case.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

section Cells

variable {T : Type*} {ν : Measure (LInf T)} [IsProbabilityMeasure ν]

/-- A tight law on `ℓ^∞(T)` has small oscillation within the cells of a finite partition. -/
theorem exists_cells_of_tight (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) : ∃ (m : ℕ) (cell : T → Fin m),
      ν {z | ∃ s t : T, cell s = cell t ∧ x < |z s - z t|} ≤ ENNReal.ofReal η := by
  have hw : WeakConv (fun _ : ℕ => ν) (fun _ z => z) atTop ν := fun f => by
    have h1 : outerExp ν (fun z => f z) = ∫ z, f z ∂ν :=
      outerExp_eq_integral ⟨‖f‖, fun z => f.norm_coe_le_norm z⟩ f.continuous.measurable
    simp only [h1]; exact tendsto_const_nhds
  obtain ⟨m, cell, h⟩ := exists_cells_of_weakConv hν hw hx hη
  exact ⟨m, cell, h.exists.choose_spec⟩

/-- The error of the step map for a law with small oscillation within the cells. -/
theorem integral_min_norm_sub_realStep_le {m : ℕ} {κ : Type*} {cell : T → κ} {φ : Fin m → T} {jf : T → Fin m}
    (hjf : ∀ t, cell t = cell (φ (jf t))) {x : ℝ} (hx : 0 ≤ x)
    (h : ν {z | ∃ s t : T, cell s = cell t ∧ x < |z s - z t|} ≤ ENNReal.ofReal x) :
    ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂ν ≤ 3 * x := by
  set A := toMeasurable ν {z : LInf T | ∃ s t : T, cell s = cell t ∧ x < |z s - z t|} with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hAx : ν.real A ≤ x := by
    rw [measureReal_def, hA, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hx h
  have h1 : ∀ z : LInf T, min 2 ‖z - realStep jf (coordVec φ z)‖ ≤ A.indicator (fun _ => 2) z + x := fun z => by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]; exact (min_le_left _ _).trans (by linarith)
    · rw [indicator_of_notMem hz, zero_add]
      refine (min_le_right _ _).trans (lp.norm_le_of_forall_le hx fun t => ?_)
      by_contra hcon
      exact hz (subset_toMeasurable _ _ ⟨t, φ (jf t), hjf t, not_le.1 hcon⟩)
  have h2 : Integrable (fun z : LInf T => A.indicator (fun _ => (2 : ℝ)) z + x) ν :=
    ((integrable_const (2 : ℝ)).indicator hAm).add (integrable_const x)
  refine (integral_mono_of_nonneg (.of_forall fun z => le_min zero_le_two (norm_nonneg _)) h2 (.of_forall h1)).trans ?_
  rw [integral_add ((integrable_const (2 : ℝ)).indicator hAm) (integrable_const x), integral_indicator_const _ hAm]
  simp only [smul_eq_mul, integral_const, probReal_univ, one_mul]
  linarith

end Cells

section Draws

/-- The sum of `w (I j)` over all draws `I`. -/
theorem sum_draws_apply {M k : ℕ} (w : Fin M → ℝ) (j : Fin k) :
    ∑ I : Fin k → Fin M, w (I j) = (M : ℝ) ^ (k - 1) * ∑ m, w m := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin M))) fun i m => if i = j then w m else 1
  rw [Fintype.piFinset_univ] at h1
  have h2 : ∀ I : Fin k → Fin M, (∏ i, if i = j then w (I i) else 1) = w (I j) := fun I => by simp
  simp only [h2] at h1
  rw [← h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h3 : ∀ i ∈ Finset.univ.erase j, (∑ m : Fin M, if i = j then w m else (1 : ℝ)) = M := fun i hi => by
    simp [Finset.ne_of_mem_erase hi]
  rw [Finset.prod_congr rfl h3, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  simp [mul_comm]

/-- The mean of the sum of `k` draws, by the average over all draws. -/
theorem ofReal_abs_mul_mean_le {M k : ℕ} [NeZero M] (w : Fin M → ℝ) :
    ENNReal.ofReal |k * ((M : ℝ)⁻¹ * ∑ m, w m)| ≤ unifAvg fun I : Fin k → Fin M => ENNReal.ofReal |∑ j, w (I j)| := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [unifAvg_ofReal _ fun _ => abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (k : ℝ) * ((M : ℝ)⁻¹ * ∑ m, w m) = (Fintype.card (Fin k → Fin M) : ℝ)⁻¹ * ∑ I : Fin k → Fin M, ∑ j, w (I j) := by
    rw [Finset.sum_comm]
    simp only [sum_draws_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_fun]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
      push_cast
      simp only [zero_add, pow_succ]
      field_simp
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

end Draws

section Process

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {M k : ℕ}

/-- The evaluation `f ↦ f x` at a point, as an element of `ℓ^∞(𝓕)`. -/
noncomputable def pointLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (x : 𝒳) : LInf 𝓕 :=
  ⟨fun f => f.1 x, memℓp_infty_iff.2 ⟨F x, by rintro _ ⟨f, rfl⟩; exact hfF _ f.2 x⟩⟩

/-- The normalized sum over the block of `ℓ` times that starts at `u`, as an element of `ℓ^∞(𝓕)`. -/
noncomputable def blockLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (ℓ : ℕ) (x : ℕ → 𝒳) (u : ℕ) : LInf 𝓕 :=
  (√(ℓ : ℝ))⁻¹ • ∑ i ∈ Finset.Ico u (u + ℓ), pointLInf hfF (x i)

theorem blockLInf_apply (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (ℓ : ℕ) (x : ℕ → 𝒳) (u : ℕ) (f : 𝓕) :
    blockLInf hfF ℓ x u f = (√(ℓ : ℝ))⁻¹ * ∑ i ∈ Finset.Ico u (u + ℓ), f.1 (x i) := by
  rw [blockLInf, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

/-- **The block bootstrap empirical process.** The blocks that start at the times `s (I j)`, for `j < k`, are joined, and
the sum is centered at its mean over the draws and divided by the square root of the number `k * ℓ` of terms. -/
noncomputable def blockBootProcLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳)
    (I : Fin k → Fin M) : LInf 𝓕 := resampledMean (fun m => blockLInf hfF ℓ x (s m)) I

theorem blockBootProcLInf_apply (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳) (I : Fin k → Fin M)
    (f : 𝓕) : blockBootProcLInf hfF s ℓ x I f = (√((k : ℝ) * ℓ))⁻¹ * ∑ j, (∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ), f.1 (x i) -
      (M : ℝ)⁻¹ * ∑ m, ∑ i ∈ Finset.Ico (s m) (s m + ℓ), f.1 (x i)) := by
  have h1 : blockBootProcLInf hfF s ℓ x I f =
      (√(k : ℝ))⁻¹ * ∑ j, (blockLInf hfF ℓ x (s (I j)) f - (M : ℝ)⁻¹ * ∑ m, blockLInf hfF ℓ x (s m) f) := by
    rw [blockBootProcLInf, resampledMean, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, populationMean, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_eq_mul]
  rw [h1, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc]
  rw [Finset.mul_sum _ _ (√(ℓ : ℝ))⁻¹]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [blockLInf_apply, ← Finset.mul_sum]
  ring

/-- **The law of the block bootstrap empirical process given the data** `x`, with `k` independent uniform draws. -/
noncomputable def blockBootLawLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) :
    Measure (LInf 𝓕) := unifLaw (blockBootProcLInf hfF s ℓ x : (Fin k → Fin M) → LInf 𝓕)

instance (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ k : ℕ) (x : ℕ → 𝒳) [NeZero M] :
    IsProbabilityMeasure (blockBootLawLInf hfF s ℓ k x) :=
  haveI : Nonempty (Fin k → Fin M) := ⟨fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  isProbabilityMeasure_unifLaw _

/-- The increments of the bootstrap process, by the centered sums over the blocks. -/
theorem blockBootProcLInf_sub (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (s : Fin M → ℕ) (ℓ : ℕ) (x : ℕ → 𝒳) [NeZero M]
    (I : Fin k → Fin M) (f g : 𝓕) (a : ℝ) :
    blockBootProcLInf hfF s ℓ x I f - blockBootProcLInf hfF s ℓ x I g = (√((k : ℝ) * ℓ))⁻¹ *
      (∑ j, ∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ), ((f.1 (x i) - g.1 (x i)) - a) -
        k * ((M : ℝ)⁻¹ * ∑ m, ∑ i ∈ Finset.Ico (s m) (s m + ℓ), ((f.1 (x i) - g.1 (x i)) - a))) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [blockBootProcLInf_apply, blockBootProcLInf_apply, ← mul_sub]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin]
  field_simp
  ring

end Process

section Consistency

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ} {F : 𝒳 → ℝ} {𝓕 : Set (𝒳 → ℝ)}

omit [IsProbabilityMeasure μ] in
/-- **The oscillation of the bootstrap process.** On average over the data and the draws, the bootstrap process varies
little within the cells of a partition for which the sums over finite sets of times do. -/
theorem exists_majorant_oscSup_blockBootLawLInf {P : Measure 𝒳} (hXm : ∀ i, Measurable (X i)) (hP : ∀ i, μ.map (X i) = P)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {m n₀ : ℕ} {cell : 𝓕 → Fin m} {η : ℝ} (hη : 0 ≤ η)
    (hcell : ∀ A : Finset ℕ, n₀ ≤ A.card → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
      (∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √A.card)) {ℓ k M : ℕ} (hℓ : 0 < ℓ) (hℓn : n₀ ≤ ℓ) (hk : 0 < k) [NeZero M]
    {s : Fin M → ℕ} {c : ℝ} (hc : 0 ≤ c) (hs : ∀ a, k * ((Finset.univ.filter fun i => s i / ℓ = a).card : ℝ) ≤ c * M)
    {ρ : 𝓕 → 𝓕 → ℝ} {δ : ℝ} (hρ : ∀ f g, ρ f g < δ → cell f = cell g) :
    ∃ Θ : Ω → ℝ≥0∞, Measurable Θ ∧
      (∀ ω, ∫⁻ z, ENNReal.ofReal (oscSup ρ δ z) ∂(blockBootLawLInf hfF s ℓ k fun i => X i ω) ≤ Θ ω) ∧
      ∫⁻ ω, Θ ω ∂μ ≤ ENNReal.ofReal (16 * η * √(2 * Real.exp c)) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : Nonempty (Fin k → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  obtain ⟨Φ, hΦm, hΦ, hΦi⟩ := exists_majorant_average_blocks hη hcell hℓ hℓn hM hc hs
  set r : ℝ := (√((k : ℝ) * ℓ))⁻¹ with hr
  have hkl : 0 < √((k : ℝ) * ℓ) := Real.sqrt_pos.2 (by positivity)
  have hr0 : 0 ≤ r := by positivity
  set A : Ω → ℝ≥0∞ := fun ω => unifAvg fun I => Φ I ω with hA
  have hAm : Measurable A := measurable_unifAvg hΦm
  refine ⟨fun ω => ENNReal.ofReal r * (A ω + A ω), (hAm.add hAm).const_mul _, fun ω => ?_, ?_⟩
  · have h1 : ∀ I : Fin k → Fin M, ENNReal.ofReal (oscSup ρ δ (blockBootProcLInf hfF s ℓ (fun i => X i ω) I)) ≤
        ENNReal.ofReal r * (Φ I ω + A ω) := fun I => by
      refine ofReal_oscSup_le fun f g hfg => ?_
      have hc := hρ f g hfg
      have hint : ∀ i, ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ = ∫ x, (f.1 x - g.1 x) ∂P := fun i => by
        rw [← hP i, integral_map (f := fun x => f.1 x - g.1 x) (hXm i).aemeasurable
          ((hfm _ f.2).sub (hfm _ g.2)).aestronglyMeasurable]
      have h2 : ∀ I, ENNReal.ofReal |∑ j, ∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ),
          ((f.1 (X i ω) - g.1 (X i ω)) - ∫ x, (f.1 x - g.1 x) ∂P)| ≤ Φ I ω := fun I => by
        simpa only [hint] using hΦ I f g hc ω
      rw [blockBootProcLInf_sub hfF s ℓ (fun i => X i ω) I f g (∫ x, (f.1 x - g.1 x) ∂P), abs_mul, abs_of_nonneg hr0,
        ENNReal.ofReal_mul hr0]
      gcongr
      refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact add_le_add (h2 I) ((ofReal_abs_mul_mean_le (k := k) fun m => ∑ i ∈ Finset.Ico (s m) (s m + ℓ),
        ((f.1 (X i ω) - g.1 (X i ω)) - ∫ x, (f.1 x - g.1 x) ∂P)).trans (unifAvg_mono h2))
    rw [blockBootLawLInf, lintegral_unifLaw]
    calc (Fintype.card (Fin k → Fin M) : ℝ≥0∞)⁻¹ * ∑ I,
          ENNReal.ofReal (oscSup ρ δ (blockBootProcLInf hfF s ℓ (fun i => X i ω) I))
        ≤ unifAvg fun I : Fin k → Fin M => ENNReal.ofReal r * (Φ I ω + A ω) :=
          unifAvg_mono h1
      _ = ENNReal.ofReal r * (A ω + A ω) := by rw [unifAvg_const_mul, unifAvg_add, unifAvg_const]
  · change ∫⁻ ω, ENNReal.ofReal r * (A ω + A ω) ∂μ ≤ _
    rw [lintegral_const_mul (f := fun ω => A ω + A ω) _ (hAm.add hAm), lintegral_add_left hAm]
    refine (mul_le_mul_right (add_le_add hΦi hΦi) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hr0]
    congr 1
    rw [hr]; field_simp; ring

omit [IsProbabilityMeasure μ] in
/-- The coordinates of the bootstrap process are normalized means of resampled blocks. -/
theorem map_coordVec_blockBootLawLInf (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) {P : Measure 𝒳} (hXm : ∀ i, Measurable (X i))
    (hP : ∀ i, μ.map (X i) = P) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℕ} [NeZero M] (s : Fin M → ℕ) (ℓ k : ℕ) {d : ℕ}
    (φ : Fin d → 𝓕) (ω : Ω) : (blockBootLawLInf hfF s ℓ k fun i => X i ω).map (coordVec φ) =
      resampledMeanLaw (fun m => blockVec μ X (fun j => (φ j).1) ℓ (s m) ω) k := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [blockBootLawLInf, map_unifLaw _ (continuous_coordVec φ).measurable, resampledMeanLaw]
  congr 1
  funext I
  ext j
  have hint : ∀ i, ∫ ω, (φ j).1 (X i ω) ∂μ = ∫ x, (φ j).1 x ∂P := fun i => by
    rw [← hP i, integral_map (hXm i).aemeasurable (hfm _ (φ j).2).aestronglyMeasurable]
  change blockBootProcLInf hfF s ℓ (fun i => X i ω) I (φ j) = _
  rw [blockBootProcLInf_apply, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc]
  simp only [resampledMean, populationMean, blockVec, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply,
    smul_eq_mul, hint, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum]
  field_simp
  ring

private theorem tendsto_measure_dBL_blockBootLawLInf_aux (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X)
    (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (hfm : ∀ f ∈ 𝓕, Measurable f)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
      longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) {M k ℓ : ℕ → ℕ} [∀ n, NeZero (M n)]
    (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ n a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν}) atTop (𝓝 0) := by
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
  -- the partition
  obtain ⟨m₁, cell₁, n₀, h₁⟩ := hosc (ε * η / (128 * (C + 1))) (by positivity)
  obtain ⟨m₂, cell₂, h₂⟩ := exists_cells_of_tight hν (show 0 < ε / 12 by positivity) (show 0 < ε / 12 by positivity)
  let cell : 𝓕 → Fin m₁ × Fin m₂ := fun f => (cell₁ f, cell₂ f)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (range cell)
  let jf : 𝓕 → Fin m := fun f => e ⟨cell f, mem_range_self f⟩
  let φ : Fin m → 𝓕 := fun j => (e.symm j).2.choose
  have hφ : ∀ j, cell (φ j) = (e.symm j).1 := fun j => (e.symm j).2.choose_spec
  have hjf : ∀ f, cell f = cell (φ (jf f)) := fun f => by rw [hφ, Equiv.symm_apply_apply]
  let ρ : 𝓕 → 𝓕 → ℝ := fun f g => if cell f = cell g then 0 else 1
  have hρ : ∀ f g, ρ f g < 1 ↔ cell f = cell g := fun f g => by
    dsimp only [ρ]; split_ifs with h <;> simp [h]
  have hνφ : ∫ z, min 2 ‖z - realStep jf (coordVec φ z)‖ ∂ν ≤ 3 * (ε / 12) := by
    refine integral_min_norm_sub_realStep_le hjf (by positivity) (le_trans (measure_mono ?_) h₂)
    rintro z ⟨f, g, hfg, h⟩
    exact ⟨f, g, congrArg Prod.snd hfg, h⟩
  -- the finite-dimensional distributions
  have hfd := tendsto_measure_dBL_resampledMeanLaw_blockVec (h := fun j => (φ j).1) hX hst hb hF (fun j => hfm _ (φ j).2)
    (fun j => hfF _ (φ j).2) hk hℓ hs (show 0 < ε / 4 by positivity)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hfd (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.2 (by positivity)),
    hk.eventually_ge_atTop 1, hℓ.eventually_ge_atTop (max n₀ 1)] with n hn hkn hℓn
  obtain ⟨Θ, hΘm, hΘ, hΘi⟩ := exists_majorant_oscSup_blockBootLawLInf hXm hP hfm hfF (by positivity) h₁
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hℓn)) ((le_max_left _ _).trans hℓn) hkn hc (hs n)
    (ρ := ρ) (δ := 1) fun f g h => congrArg Prod.fst ((hρ f g).1 h)
  have hsub : {ω | ε < dBL (blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν} ⊆
      {ω | ENNReal.ofReal (ε / 4) ≤ Θ ω} ∪ {ω | ε / 4 < dBL (resampledMeanLaw (fun m => blockVec μ X (fun j => (φ j).1) (ℓ n)
        (s n m) ω) (k n)) (multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)))} := fun ω hω => by
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt] at hcon
    have h3 := dBL_le_osc_add_marginal (blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν (ρ := ρ) (δ := 1) φ jf
      fun f => (hρ _ _).2 (hjf f)
    rw [map_coordVec_blockBootLawLInf hfF hXm hP hfm, hνm] at h3
    have h4 : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup ρ 1 z)) ∂(blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω)).toReal ≤
        ε / 4 := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ((hΘ ω).trans hcon.1.le))
    have h5 : ε < dBL (blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν := hω
    have h6 := hcon.2
    change dBL _ (multivariateGaussian 0 (Matrix.of fun i j => longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ))
      (φ i) (φ j))) ≤ _ at h6
    linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add (?_ : _ ≤ ENNReal.ofReal (η / 2)) hn).trans (le_trans ?_ hηη'.le)))
  · have h7 := (meas_ge_le_lintegral_div hΘm.aemeasurable (ε := ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (μ := μ)).trans (ENNReal.div_le_div_right hΘi _)
    refine h7.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    have h8 : ε * η / (128 * (C + 1)) * C ≤ ε * η / 128 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_pos hε hη]
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ENNReal.ofReal_coe_nnreal]

/-- **Consistency of the block bootstrap.** Let `X` be strictly stationary and strongly mixing, and let the class have an
envelope that satisfies the condition for the central limit theorem, and small oscillation over finite sets of times. Let `ν`
be a tight law whose finite-dimensional distributions are normal with the long-run covariances. Then the law of the block
bootstrap process given the data is close to `ν` in the bounded Lipschitz distance, with probability tending to one. The blocks
start at the times `s n i`, and no window of length `ℓ n` holds more than `c * M n / k n` of the `M n` starting points. -/
theorem tendsto_measure_dBL_blockBootLawLInf (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2) (hst : IsStationary μ X)
    (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F) (hfm : ∀ f ∈ 𝓕, Measurable f)
    (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
      longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) {M k ℓ : ℕ → ℕ}
    (hM : ∀ᶠ n in atTop, 0 < M n) (hk : Tendsto k atTop atTop) (hℓ : Tendsto ℓ atTop atTop) {s : ∀ n, Fin (M n) → ℕ} {c : ℝ}
    (hs : ∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL (blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) ν}) atTop (𝓝 0) := by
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
  have key := tendsto_measure_dBL_blockBootLawLInf_aux hX hst hb hF hfm hfF hosc hν hνm (M := fun n => (t n).1)
    (k := fun n => (t n).2.2) (s := fun n => (t n).2.1) (hk.congr' (ht.mono fun n hn => (congrArg (fun q => q.2.2) hn).symm)) hℓ hs' hε
  exact key.congr' (ht.mono fun n hn => by rw [hn])

/-- **The block bootstrap is consistent for `ν`**: the law of the bootstrap process given the data converges to `ν` in the
bounded Lipschitz distance, in probability. The number `k n` and the length `ℓ n` of the blocks tend to
infinity. The blocks start at the times `s n i`, for `i < M n`, and no window `[a * ℓ n, (a + 1) * ℓ n)` holds more than
`c * M n / k n` of these times. So `k n` is at most `c` times the number of the windows that hold starting points. -/
def IsBlockBootstrapConsistent (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (ν : Measure (LInf 𝓕)) :
    Prop :=
  ∀ (M k ℓ : ℕ → ℕ) (s : ∀ n, Fin (M n) → ℕ) (c : ℝ), (∀ᶠ n in atTop, 0 < M n) → Tendsto k atTop atTop →
    Tendsto ℓ atTop atTop →
    (∀ᶠ n in atTop, ∀ a, k n * ((Finset.univ.filter fun i => s n i / ℓ n = a).card : ℝ) ≤ c * M n) →
    CondWeakConvOuterProb μ (fun n ω => blockBootLawLInf hfF (s n) (ℓ n) (k n) fun i => X i ω) atTop ν

/-- **A Donsker theorem with a consistent block bootstrap.** Under the conditions of
`tendsto_measure_dBL_blockBootLawLInf` on the sequence and the class, the empirical process converges weakly to a tight
normal limit, and the block bootstrap is consistent for that limit. -/
theorem exists_weakConv_and_isBlockBootstrapConsistent [Nonempty 𝓕] (hX : IsStronglyMixing μ 𝒢 ℱ X fun k => b k / 2)
    (hst : IsStationary μ X) (hb : Summable b) (hF : IsUniformEnvelope (fun _ : ℕ => μ.map (X 0)) b F)
    (hfm : ∀ f ∈ 𝓕, Measurable f) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hosc : HasSmallOscillation μ X 𝓕)
    (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      IsBlockBootstrapConsistent μ X hfF ν := by
  have hXm := hX.measurable
  have hps := hst.isPairwiseStationary hXm
  have hemp : ∀ n ω (f : 𝓕), empProcLInfOf (μ.map (X 0)) hB (fun i : Fin n => X i ω) f = (√(n : ℝ))⁻¹ * centeredSum μ X n f.1 ω :=
    fun n ω f => by
      rw [empProcLInfOf_apply, empProc, centeredSum, ← Fin.sum_univ_eq_sum_range fun i => f.1 (X i ω) - ∫ ω, f.1 (X i ω) ∂μ]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hps.map_eq i, integral_map (hXm i).aemeasurable (hfm _ f.2).aestronglyMeasurable]
  have hfidi : ∀ d (φ : Fin d → 𝓕), TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 fun j => empProcLInfOf (μ.map (X 0)) hB (fun i : Fin n => X i ω) (φ j)) atTop id
      (fun _ => μ) (multivariateGaussian 0 (Matrix.of fun i j =>
        longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) := fun d φ => by
    have h1 := tendstoInDistribution_partialSums (l := atTop) (N := fun n : ℕ => n) (μ := fun _ => μ) (X := fun _ => X)
      (𝒢 := fun _ => 𝒢) (ℱ := fun _ => ℱ) (h := fun j => (φ j).1) (Γ := lagCovariance μ X fun j => (φ j).1)
      (s := fun _ => 1) tendsto_id (fun _ => hX) (fun _ => hps) hb hF (fun j => hfm _ (φ j).2)
      (fun j => hfF _ (φ j).2) (fun r i j => tendsto_const_nhds) fun j => ⟨zero_le_one, le_rfl⟩
    simp only [mul_one, Nat.floor_natCast, min_self, one_mul] at h1
    simp only [hemp]
    exact h1
  have hcells : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f g : 𝓕, cell f = cell g ∧ x < |empProcLInfOf (μ.map (X 0)) hB (fun i : Fin n => X i ω) f -
        empProcLInfOf (μ.map (X 0)) hB (fun i : Fin n => X i ω) g|} ≤ ENNReal.ofReal η := fun x hx η hη => by
    obtain ⟨m, cell, n₀, h⟩ := hosc (x * η) (by positivity)
    refine ⟨m, cell, ?_⟩
    filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
    obtain ⟨Ψ, hΨm, hΨ, hΨi⟩ := h (Finset.range n) (by rw [Finset.card_range]; exact (le_max_left _ _).trans hn)
    have hn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [Finset.card_range] at hΨi
    have hint : ∀ (f : 𝓕) i, Integrable (fun ω => f.1 (X i ω)) μ := fun f i => by
      have h1 : Integrable f.1 (μ.map (X i)) := by
        rw [hps.map_eq i]
        exact ((hF.memLp_two 0).integrable one_le_two).mono' (hfm _ f.2).aestronglyMeasurable
          (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF _ f.2 x)
      exact h1.comp_measurable (hXm i)
    refine (measure_mono (t := {ω | ENNReal.ofReal (x * √(n : ℝ)) ≤ Ψ ω}) ?_).trans ?_
    · rintro ω ⟨f, g, hfg, hlt⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hΨ f g hfg ω)
      rw [hemp, hemp, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hn0), lt_inv_mul_iff₀ hn0,
        ← centeredSum_sub (hint f) (hint g), mul_comm] at hlt
      exact hlt.le
    · refine (meas_ge_le_lintegral_div hΨm.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hΨi _).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
  obtain ⟨ν, hν1, hν, hw, hνm⟩ := exists_weakConv_of_tendstoInDistribution (l := atTop) (μ := fun _ : ℕ => μ)
    (Z := fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) (fun n f => by
      simp only [hemp]; exact (measurable_centeredSum hXm _ (hfm _ f.2)).const_mul _)
    (fun d φ => multivariateGaussian 0 (Matrix.of fun i j =>
      longRunCovariance (lagCovariance μ X fun f : 𝓕 => (f : 𝒳 → ℝ)) (φ i) (φ j))) hfidi hcells
  exact ⟨ν, hν1, hν, hνm, hw, fun M k ℓ s c hM hk hℓ hs => condWeakConvOuterProb_iff.2 fun ε hε =>
    tendsto_measure_dBL_blockBootLawLInf hX hst hb hF hfm hfF hosc hν hνm hM hk hℓ hs hε⟩

end Consistency

end DependentEmpiricalProcess
