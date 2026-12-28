/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.IndependentRows
import DependentEmpiricalProcess.ResampledMean
import DependentEmpiricalProcess.SequentialProcess
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeLevy
import EmpiricalProcess.Donsker.SequentialHalfLinePointwise
import EmpiricalProcess.Weak.Metrization

/-!
# The functional central limit theorem for resampling from a finite population

A sample of size `k` is drawn with replacement from a finite population of `M` elements of `ℓ^∞(T)`.

* `seqResampledMean`, `seqResampledMeanLaw`: the process of the partial sums over the first `⌊k s⌋` draws, for `s` in `[0, 1]`,
  centered at the mean of the population and divided by `√k`, and its distribution in `ℓ^∞([0, 1] × T)`.
* `tendsto_dBL_seqResampledMeanLaw`: **the functional central limit theorem** for populations of vectors whose means tend to
  zero, whose second moments converge, and whose squared norms are uniformly integrable.
* `exists_forall_dBL_seqResampledMeanLaw_le`: the quantitative form, as in `exists_forall_dBL_resampledMeanLaw_le`. It applies
  to random populations.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing LongRunVariance
open scoped ENNReal

namespace DependentEmpiricalProcess

section Def

variable {S T : Type*} {M k : ℕ}

/-- The mean of a population in `ℓ^∞(T)`, at a point. -/
theorem populationMean_apply (y : Fin M → LInf T) (t : T) : populationMean y t = (M : ℝ)⁻¹ * ∑ m, y m t := by
  rw [populationMean, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]

/-- **The partial sum process of the draws** `y (I 0), …, y (I (k - 1))`, centered at the mean of the population and divided by
`√k`. -/
noncomputable def seqResampledMean (y : Fin M → LInf T) (I : Fin k → Fin M) : LInf (Icc (0 : ℝ) 1 × T) :=
  ⟨fun p => (√(k : ℝ))⁻¹ * ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊, (y (I j) p.2 - populationMean y p.2),
    memℓp_infty_iff.2 ⟨(√(k : ℝ))⁻¹ * ∑ j, ‖y (I j) - populationMean y‖, by
      rintro _ ⟨p, rfl⟩
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(k : ℝ))⁻¹)]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => abs_nonneg _).trans (Finset.sum_le_sum fun j _ => ?_))
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (y (I j) - populationMean y) p.2⟩⟩

theorem seqResampledMean_apply (y : Fin M → LInf T) (I : Fin k → Fin M) (p : Icc (0 : ℝ) 1 × T) : seqResampledMean y I p =
    (√(k : ℝ))⁻¹ * ∑ j ∈ Finset.univ.filter fun j : Fin k => (j : ℕ) < ⌊(k : ℝ) * p.1⌋₊, (y (I j) p.2 - (M : ℝ)⁻¹ * ∑ m, y m p.2) := by
  rw [← populationMean_apply]; rfl

/-- The distribution of `seqResampledMean y I` if `I` consists of `k` independent uniform draws. -/
noncomputable def seqResampledMeanLaw (y : Fin M → LInf T) (k : ℕ) : Measure (LInf (Icc (0 : ℝ) 1 × T)) :=
  unifLaw (seqResampledMean y : (Fin k → Fin M) → LInf (Icc (0 : ℝ) 1 × T))

instance [NeZero M] (y : Fin M → LInf T) (k : ℕ) : IsProbabilityMeasure (seqResampledMeanLaw y k) :=
  isProbabilityMeasure_unifLaw _

/-- The process does not depend on constants that are added to the population. -/
theorem seqResampledMean_eq_of_sub_eq [NeZero M] {y z : Fin M → LInf T} {c : T → ℝ} (h : ∀ m t, y m t - z m t = c t)
    (I : Fin k → Fin M) : seqResampledMean y I = seqResampledMean z I := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have h' : ∀ m t, y m t = z m t + c t := fun m t => by linarith [h m t]
  ext p
  simp only [seqResampledMean_apply, h', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- The process at the points `e s`. -/
theorem pullbackLInf_seqResampledMean (e : S → T) (y : Fin M → LInf T) (I : Fin k → Fin M) :
    pullbackLInf (Prod.map id e) (seqResampledMean y I) = seqResampledMean (fun m => pullbackLInf e (y m)) I := by
  ext p
  simp only [pullbackLInf_apply, seqResampledMean_apply, Prod.map_fst, Prod.map_snd, id]

end Def

section Draws

variable {M : ℕ} [NeZero M]

/-- The first `k` coordinates of a sequence of independent uniform draws are uniformly distributed on `Fin k → Fin M`. -/
theorem map_infinitePi_unifLaw (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => unifLaw (id : Fin M → Fin M)).map (fun (ω : ℕ → Fin M) (j : Fin k) => ω j) =
      unifLaw (id : (Fin k → Fin M) → Fin k → Fin M) := by
  have : IsProbabilityMeasure (unifLaw (id : Fin M → Fin M)) := isProbabilityMeasure_unifLaw _
  have : IsProbabilityMeasure (unifLaw (id : (Fin k → Fin M) → Fin k → Fin M)) := isProbabilityMeasure_unifLaw _
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Fin M) => ω i) (Measure.infinitePi fun _ : ℕ => unifLaw (id : Fin M → Fin M)) :=
    iIndepFun_infinitePi (P := fun _ => unifLaw (id : Fin M → Fin M)) (X := fun _ => id) fun _ => measurable_id
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun j : Fin k => (measurable_pi_apply (j : ℕ)).aemeasurable).1
    (hi.precomp (g := fun j : Fin k => (j : ℕ)) Fin.val_injective)
  have h2 : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ => unifLaw (id : Fin M → Fin M)).map (fun ω => ω i) =
      unifLaw (id : Fin M → Fin M) := fun i => Measure.infinitePi_map_eval _ i
  simp only [h2] at h1
  rw [h1]
  refine Measure.ext_of_singleton fun I => ?_
  rw [Measure.pi_singleton, unifLaw_id_singleton]
  simp only [unifLaw_id_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
  rw [← ENNReal.inv_pow, Nat.cast_pow]

end Draws

section CLT

variable {d : ℕ}

/-- **The functional central limit theorem for resampling from finite populations.** The population means tend to zero, the
second moments converge, and the squared norms are uniformly integrable. The limit `ν` is tight, and its finite-dimensional
distributions are normal with the covariances `min s t * Γ i j`. -/
theorem tendsto_dBL_seqResampledMeanLaw [NeZero d] {M k : ℕ → ℕ} [∀ n, NeZero (M n)] (hk : Tendsto k atTop atTop)
    {v : ∀ n, Fin (M n) → EuclideanSpace ℝ (Fin d)} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (h1 : ∀ i, Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, v n m i) atTop (𝓝 0))
    (h2 : ∀ i j, Tendsto (fun n => (M n : ℝ)⁻¹ * ∑ m, v n m i * v n m j) atTop (𝓝 (Γ i j)))
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ n, (M n : ℝ)⁻¹ * ∑ m, max (‖v n m‖ ^ 2 - T) 0 ≤ ε)
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × Fin d)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ r (φ : Fin r → Icc (0 : ℝ) 1 × Fin d), ν.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * Γ (φ i).2 (φ j).2)) :
    Tendsto (fun n => dBL (seqResampledMeanLaw (fun m => realStep id (v n m)) (k n)) ν) atTop (𝓝 0) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  -- the draws as an independent sequence
  let U : ∀ n, Measure (Fin (M n)) := fun n => unifLaw id
  have hU : ∀ n, IsProbabilityMeasure (U n) := fun n => isProbabilityMeasure_unifLaw _
  let μ : ∀ n, Measure (ℕ → Fin (M n)) := fun n => Measure.infinitePi fun _ => U n
  let X : ∀ n, ℕ → (ℕ → Fin (M n)) → EuclideanSpace ℝ (Fin d) := fun n i ω => v n (ω i)
  have hXm : ∀ n i, Measurable (X n i) := fun n i => (measurable_of_finite (v n)).comp (measurable_pi_apply i)
  have hXi : ∀ n, iIndepFun (X n) (μ n) := fun n =>
    iIndepFun_infinitePi (P := fun _ => U n) (X := fun _ => v n) fun _ => measurable_of_finite _
  have hXP : ∀ n i, (μ n).map (X n i) = (U n).map (v n) := fun n i => by
    change (μ n).map (v n ∘ fun ω => ω i) = _
    rw [← Measure.map_map (measurable_of_finite (v n)) (measurable_pi_apply i)]
    exact congrArg (Measure.map (v n)) (Measure.infinitePi_map_eval _ i)
  have hint : ∀ n i (g : EuclideanSpace ℝ (Fin d) → ℝ), Measurable g →
      ∫ ω, g (X n i ω) ∂(μ n) = (M n : ℝ)⁻¹ * ∑ m, g (v n m) := fun n i g hg => by
    rw [← integral_map (hXm n i).aemeasurable hg.aestronglyMeasurable, hXP,
      integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable, integral_unifLaw]
    simp
  have hlint : ∀ n (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable g →
      ∫⁻ x, g x ∂((μ n).map (X n 0)) = (M n : ℝ≥0∞)⁻¹ * ∑ m, g (v n m) := fun n g hg => by
    rw [hXP, lintegral_map hg (measurable_of_finite _), lintegral_unifLaw]
    simp
  have hPp : ∀ n, IsProbabilityMeasure ((μ n).map (X n 0)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hXm n 0).aemeasurable).2 inferInstance
  have hM : ∀ n, (0 : ℝ) < M n := fun n => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (M n))
  -- the envelope
  have hF : IsUniformEnvelope (fun n => (μ n).map (X n 0)) (fun k => if k = 0 then 1 else 0)
      (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) := by
    refine isUniformEnvelope_of_uniformIntegrable measurable_norm (fun x => norm_nonneg x) fun ε hε => ?_
    obtain ⟨T, hT, h⟩ := h3 ε hε
    refine ⟨T, hT, fun n => ?_⟩
    rw [hlint n _ ((measurable_norm.eNorm.pow_const 2).sub_const _)]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (h n))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (hM n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => le_max_right _ _]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_sub _ hT]
    rcases le_total (‖v n m‖ ^ 2 - T) 0 with h0 | h0
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
    · rw [max_eq_left h0]
  -- the class of the coordinates
  let c : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x => x i
  have hcm : ∀ i, Measurable (c i) := fun i => by fun_prop
  have hcF : ∀ i x, |c i x| ≤ ‖x‖ := fun i x => PiLp.norm_apply_le x i
  have hci : Function.Injective c := fun i j hij => by
    by_contra hne
    have := congrFun hij (EuclideanSpace.single i 1)
    simp [c, Ne.symm hne] at this
  let 𝓕 : Set (EuclideanSpace ℝ (Fin d) → ℝ) := range c
  let e : Fin d ≃ 𝓕 := Equiv.ofInjective c hci
  have he : ∀ i, (e i).1 = c i := fun i => rfl
  have hes : ∀ f : 𝓕, f.1 = c (e.symm f) := fun f => by rw [← he, Equiv.apply_symm_apply]
  have : Nonempty 𝓕 := ⟨e (Classical.arbitrary _)⟩
  have hfm : ∀ f ∈ 𝓕, Measurable f := by rintro _ ⟨i, rfl⟩; exact hcm i
  have hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ ‖x‖ := by rintro _ ⟨i, rfl⟩; exact hcF i
  have hL : ∀ n i j, MemLp (fun ω => c i (X n j ω)) 2 (μ n) := fun n i j =>
    MemLp.of_bound ((hcm i).comp (hXm n j)).aestronglyMeasurable (∑ m, ‖v n m‖) (.of_forall fun ω =>
      (hcF i _).trans (Finset.single_le_sum (f := fun m => ‖v n m‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (ω j))))
  have hB : ∀ n, IsCenteredBounded (μ n) (X n) 𝓕 := fun n i ω => by
    have : Finite 𝓕 := (finite_range c).to_subtype
    exact (finite_range _).bddAbove
  have hreg := fun n => isAbsolutelyRegular_of_iIndepFun (hXm n) (hXi n)
  let Γ' : ℕ → Matrix 𝓕 𝓕 ℝ := fun r => if r = 0 then Matrix.of fun f g => Γ (e.symm f) (e.symm g) else 0
  have hb : Summable fun k : ℕ => if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
  have hcov : ∀ r (f g : 𝓕), Tendsto (fun n => cov[fun ω => f.1 (X n 0 ω), fun ω => g.1 (X n r ω); μ n]) atTop (𝓝 (Γ' r f g)) :=
      fun r f g => by
    simp only [hes]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h4 := (h2 (e.symm f) (e.symm g)).sub ((h1 (e.symm f)).mul (h1 (e.symm g)))
      rw [mul_zero, sub_zero] at h4
      refine (h4.congr fun n => ?_)
      rw [covariance_eq_sub (hL n _ _) (hL n _ _), hint n 0 _ (hcm _), hint n 0 _ (hcm _)]
      congr 1
      exact (hint n 0 (fun x => c (e.symm f) x * c (e.symm g) x) ((hcm _).mul (hcm _))).symm
    · simp only [Γ', hr.ne', ite_false, Matrix.zero_apply]
      refine tendsto_const_nhds.congr fun n => ?_
      exact (((hXi n).indepFun (show 0 ≠ r by omega)).comp (hcm _) (hcm _)).covariance_eq_zero (hL n _ _) (hL n _ _) |>.symm
  have hosc : ∀ x > 0, ∀ η > 0, ∃ (m : ℕ) (cell : 𝓕 → Fin m), ∀ᶠ n in atTop, ∀ j ≤ k n,
      μ n {ω | ∃ f g : 𝓕, cell f = cell g ∧ x * √(k n) < |centeredSum (μ n) (X n) j (fun y => f.1 y - g.1 y) ω|} ≤
        ENNReal.ofReal η := fun x hx η hη => by
    refine ⟨d, e.symm, .of_forall fun n j _ => ?_⟩
    have : {ω | ∃ f g : 𝓕, e.symm f = e.symm g ∧ x * √(k n) < |centeredSum (μ n) (X n) j (fun y => f.1 y - g.1 y) ω|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨f, g, hfg, h⟩ := hω
      rw [e.symm.injective hfg] at h
      simp only [sub_self, centeredSum, integral_zero, Finset.sum_const_zero, abs_zero] at h
      exact absurd h (not_lt.2 (by positivity))
    rw [this, measure_empty]; exact zero_le
  obtain ⟨ν', hν'p, hν', hw, hν'm⟩ := exists_weakConv_seqProcLInf (l := atTop) (N := k) (μ := μ) (X := X) (𝓖 := 𝓕) (Γ := Γ') hk
    (fun n => (hreg n).isStronglyMixing) (fun n => isStationary_of_iIndepFun (hXm n) (hXi n) (hXP n)) hb hF hfm hfF
    Subset.rfl (countable_range c) (fun f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) hcov
    hosc hB
  -- the limit in terms of the coordinates
  let π : LInf (Icc (0 : ℝ) 1 × 𝓕) → LInf (Icc (0 : ℝ) 1 × Fin d) := pullbackLInf (Prod.map id e)
  have hπ : Continuous π := continuous_pullbackLInf _
  have hν'' : ν'.map π = ν := by
    have : IsProbabilityMeasure (ν'.map π) :=
      (Measure.isProbabilityMeasure_map_iff (μ := ν') hπ.measurable.aemeasurable).2 inferInstance
    refine measure_eq_of_map_coordVec_eq_of_isTight (fun ε hε => ?_) hν fun r φ => ?_
    · obtain ⟨K, hK, h⟩ := hν' ε hε
      refine ⟨π '' K, hK.image hπ, h.trans ?_⟩
      rw [Measure.map_apply hπ.measurable (hK.image hπ).measurableSet]
      exact measure_mono (subset_preimage_image _ _)
    · rw [Measure.map_map (continuous_coordVec φ).measurable hπ.measurable, hνm]
      change ν'.map (coordVec fun i => Prod.map id e (φ i)) = _
      rw [hν'm]
      congr 1
      ext i j
      simp [longRunCovariance, Γ']
  have hw' := hw.map hπ
  rw [hν''] at hw'
  -- the law of the process
  have hproc : ∀ n ω, π (seqProcLInf (hB n) (k n) ω) =
      seqResampledMean (fun m => realStep id (v n m)) fun j : Fin (k n) => ω j := fun n ω => by
    ext p
    have hle : ⌊(k n : ℝ) * p.1⌋₊ ≤ k n := natFloor_mul_le_self p.1.2.2
    rw [seqResampledMean_apply]
    change (√(k n : ℝ))⁻¹ * centeredSum (μ n) (X n) ⌊(k n : ℝ) * p.1⌋₊ (c p.2) ω = _
    congr 1
    rw [centeredSum, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < ⌊(k n : ℝ) * p.1⌋₊ then
      ((realStep id (v n (ω j)) : LInf (Fin d)) p.2 - (M n : ℝ)⁻¹ * ∑ m, (realStep id (v n m) : LInf (Fin d)) p.2) else 0) (k n),
      ← Finset.sum_filter]
    have : (Finset.range (k n)).filter (fun j => j < ⌊(k n : ℝ) * p.1⌋₊) = Finset.range ⌊(k n : ℝ) * p.1⌋₊ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hint n j _ (hcm _)]
    rfl
  have hr : ∀ n, Measurable fun (ω : ℕ → Fin (M n)) (j : Fin (k n)) => ω j := fun n =>
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  obtain ⟨S, -, hS, hνS⟩ := exists_isSeparable_of_totallyBounded ν fun ε hε => by
    rcases eq_or_ne ε ∞ with rfl | hεt
    · exact ⟨∅, .empty, totallyBounded_empty, le_top⟩
    obtain ⟨K, hK, h⟩ := hν ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
    refine ⟨K, hK.isClosed.measurableSet, hK.totallyBounded, ?_⟩
    have := measure_compl_le_of_ofReal_one_sub_le hK.isClosed.measurableSet h
    rwa [ENNReal.ofReal_toReal hεt] at this
  refine (hw'.tendsto_supBL1 hS hνS).congr fun n => ?_
  unfold supBL1 dBL
  congr 1
  funext f
  have hf : ∀ ω, f.1 (π (seqProcLInf (hB n) (k n) ω)) =
      (fun I : Fin (k n) → Fin (M n) => f.1 (seqResampledMean (fun m => realStep id (v n m)) I)) fun j => ω j := fun ω => by
    rw [hproc]
  have hfin : Measurable fun I : Fin (k n) → Fin (M n) => f.1 (seqResampledMean (fun m => realStep id (v n m)) I) :=
    measurable_of_finite _
  simp only [hf]
  rw [outerExp_eq_integral ⟨1, fun ω => f.2.1 _⟩ (hfin.comp (hr n)),
    ← integral_map (φ := fun (ω : ℕ → Fin (M n)) (j : Fin (k n)) => ω j) (hr n).aemeasurable hfin.aestronglyMeasurable,
    map_infinitePi_unifLaw, integral_unifLaw, seqResampledMeanLaw, integral_unifLaw]
  rfl

/-- **The quantitative form.** Let the numbers `τ r` be given. The distance between the distribution of the partial sum process
and its limit is small if the moment conditions hold up to a small enough error, and the mean of the excess of the squared norm
over `τ r` is at most `1 / (r + 1)` for sufficiently many `r`. -/
theorem exists_forall_dBL_seqResampledMeanLaw_le [NeZero d] {Γ : Matrix (Fin d) (Fin d) ℝ} (τ : ℕ → ℝ)
    {ν : Measure (LInf (Icc (0 : ℝ) 1 × Fin d))} [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × Fin d)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hνm : ∀ r (φ : Fin r → Icc (0 : ℝ) 1 × Fin d), ν.map (coordVec φ) =
      multivariateGaussian 0 (Matrix.of fun i j => min ((φ i).1 : ℝ) (φ j).1 * Γ (φ i).2 (φ j).2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (M k : ℕ) [NeZero M] (v : Fin M → EuclideanSpace ℝ (Fin d)), N ≤ k →
      (∀ i, |(M : ℝ)⁻¹ * ∑ m, v m i| ≤ 1 / ((N : ℝ) + 1)) →
      (∀ i j, |(M : ℝ)⁻¹ * ∑ m, v m i * v m j - Γ i j| ≤ 1 / ((N : ℝ) + 1)) →
      (∀ r ≤ N, (M : ℝ)⁻¹ * ∑ m, max (‖v m‖ ^ 2 - τ r) 0 ≤ 1 / ((r : ℝ) + 1)) →
      dBL (seqResampledMeanLaw (fun m => realStep id (v m)) k) ν ≤ ε := by
  by_contra! hcon
  choose M k hM v h0 h1 h2 h3 h4 using hcon
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono h0 tendsto_id
  have key := tendsto_dBL_seqResampledMeanLaw hk (v := v) (Γ := Γ)
    (fun i => squeeze_zero_norm (fun n => h1 n i) hlim)
    (fun i j => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => h2 n i j) hlim))
    (fun δ hδ => ?_) hν hνm
  · obtain ⟨n, hn⟩ := (key.eventually (gt_mem_nhds hε)).exists
    exact absurd (h4 n) (not_lt.2 hn.le)
  · obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    let B : ℝ := ∑ n ∈ Finset.range r, ∑ m, ‖v n m‖ ^ 2
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    refine ⟨max (max (τ r) 0) B, le_max_of_le_right hB0, fun n => ?_⟩
    rcases lt_or_ge n r with hn | hn
    · have h5 : ∀ m, ‖v n m‖ ^ 2 ≤ max (max (τ r) 0) B := fun m => le_max_of_le_right
        ((Finset.single_le_sum (f := fun m => ‖v n m‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ m)).trans
          (Finset.single_le_sum (f := fun n => ∑ m, ‖v n m‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (Finset.mem_range.2 hn)))
      have h6 : ∀ m, max (‖v n m‖ ^ 2 - max (max (τ r) 0) B) 0 = 0 := fun m => max_eq_right (by linarith [h5 m])
      simp only [h6, Finset.sum_const_zero, mul_zero]; exact hδ.le
    · refine le_trans ?_ ((h3 n r hn).trans hr.le)
      gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)

end CLT

end DependentEmpiricalProcess
