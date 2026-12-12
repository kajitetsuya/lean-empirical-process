/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FairBoolIndependenceModel
import EmpiricalProcess.Statistics.IndependenceCriticalValuesGaussian
import EmpiricalProcess.Donsker.UniformMore
import EmpiricalProcess.Weak.UlamTight

/-!
# Actual fair-Bool independence bootstrap and its full Gaussian limit

Theorem 3.9.3 of van der Vaart and Wellner (2023), pp. 515–516, is applied
to the actual product-empirical-marginal bootstrap. A finite three-index
enlargement supplies every primitive entropy, moment and measurability
input. All entries of each repeated-coordinate covariance matrix are
1/16: the law is rank one, not a diagonal matrix with independent copies.
Both tight laws and ALL finite marginals identify the bootstrap limit
with the explicit Unit-constant image of N(0,1/16).
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

private noncomputable def gaussianPath (v : ℝ) : LInf Unit := lInfOfFintype fun _ => v

private theorem continuous_gaussianPath : Continuous gaussianPath :=
  lipschitzWith_lInfOfFintype.continuous.comp (continuous_pi fun _ => continuous_id)

private theorem gaussianPath_apply (v : ℝ) (t : Unit) : gaussianPath v t = v := rfl

private theorem norm_gaussianPath (v : ℝ) : ‖gaussianPath v‖ = |v| := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (abs_nonneg v)
    intro t
    change |v| ≤ |v|
    exact le_rfl
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (gaussianPath v) ()
    rw [gaussianPath_apply, Real.norm_eq_abs] at h
    exact h

/-- The explicit tight nonzero Unit-constant Gaussian limit of the actual
independence bootstrap (Theorem 3.9.3, pp. 515–516), with scalar variance 1/16. -/
noncomputable def gaussianLaw : Measure (LInf Unit) :=
  (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map gaussianPath

/-- Probability of the pinned Theorem 3.9.3 Gaussian law (pp. 515–516). -/
instance isProbabilityMeasure_gaussianLaw : IsProbabilityMeasure gaussianLaw :=
  (Measure.isProbabilityMeasure_map_iff continuous_gaussianPath.measurable.aemeasurable).2
    inferInstance

private theorem tight_gaussianLaw : IsTightMeasureSet {gaussianLaw} := by
  have ht : IsTightMeasureSet {gaussianReal (0 : ℝ) (1 / 16 : ℝ).toNNReal} :=
    isTightMeasureSet_singleton_of_isSeparable (S := univ)
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set ℝ)) (by simp)
  simpa only [image_singleton, gaussianLaw] using ht.map continuous_gaussianPath

/-- Compact tightness of the explicit Theorem 3.9.3 limit (pp. 515–516),
in the probability form used by the native critical-value theorem. -/
theorem gaussianLaw_compact (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (LInf Unit), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ gaussianLaw K := by
  obtain ⟨K, hK, hν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    tight_gaussianLaw _ (ENNReal.ofReal_pos.2 hε)
  refine ⟨K, hK, ?_⟩
  have he : gaussianLaw K = 1 - gaussianLaw Kᶜ := by
    simpa only [compl_compl, measure_univ] using
      measure_compl hK.isClosed.measurableSet.compl (measure_ne_top gaussianLaw Kᶜ)
  calc
    ENNReal.ofReal (1 - ε) = 1 - ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
    _ ≤ 1 - gaussianLaw Kᶜ := tsub_le_tsub_left (hν _ (mem_singleton _)) 1
    _ = _ := he.symm

/-- FULL finite-dimensional Gaussian law of the Unit-constant bootstrap
limit (Theorem 3.9.3, pp. 515–516). EVERY covariance entry is 1/16, including
off-diagonal entries when a coordinate is repeated. -/
theorem gaussianLaw_marginals (k : ℕ) (c : Fin k → Unit) :
    gaussianLaw.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin k => (1 / 16 : ℝ)) := by
  rw [gaussianLaw, Measure.map_map (continuous_coordVec c).measurable
    continuous_gaussianPath.measurable]
  change (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map
    (fun v => (WithLp.toLp 2 fun _ : Fin k => v : EuclideanSpace ℝ (Fin k))) = _
  exact map_gaussianReal_diag (by norm_num)

/-- The scalar coordinate law of the SAME explicit independence-bootstrap
target is N(0,1/16) (Theorem 3.9.3, pp. 515–516). -/
theorem gaussianLaw_map_eval :
    gaussianLaw.map (fun z : LInf Unit => z ()) = gaussianReal 0 (1 / 16 : ℝ).toNNReal := by
  rw [gaussianLaw, Measure.map_map (continuous_apply_linf ()).measurable
    continuous_gaussianPath.measurable]
  change (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map id = _
  exact Measure.map_id

/-- The pinned actual bootstrap limit in Theorem 3.9.3 (pp. 515–516)
is nonzero, since its Unit coordinate has Gaussian variance 1/16. -/
theorem gaussianLaw_ne_dirac : gaussianLaw ≠ Measure.dirac 0 := by
  intro h
  have he := gaussianLaw_map_eval
  rw [h, Measure.map_dirac' (continuous_apply_linf ()).measurable] at he
  change Measure.dirac (0 : ℝ) = gaussianReal 0 (1 / 16 : ℝ).toNNReal at he
  have hv := congrArg (fun P : Measure ℝ => Var[fun x : ℝ => x; P]) he
  simp only [variance_dirac, variance_fun_id_gaussianReal] at hv
  norm_num at hv

/-- The norm law of the actual independence-bootstrap limit is the folded
N(0,1/16) law, as used by the critical quantile on p. 516. -/
theorem gaussianLaw_map_norm :
    gaussianLaw.map (fun z : LInf Unit => ‖z‖) =
      (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map abs := by
  rw [gaussianLaw, Measure.map_map continuous_norm.measurable
    continuous_gaussianPath.measurable]
  have he : (fun v : ℝ => ‖gaussianPath v‖) = abs := funext norm_gaussianPath
  change (gaussianReal 0 (1 / 16 : ℝ).toNNReal).map (fun v => ‖gaussianPath v‖) = _
  rw [he]

private theorem exists_bootstrap_limit :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf Unit), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ k (c : Fin k → Unit), ν.map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun _ _ : Fin k => (1 / 16 : ℝ))) ∧
      ∀ᵐ z ∂canonLaw nullLaw,
        WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
          (bootstrapProcess z) atTop ν := by
  let H := nullLaw
  let ι : Bool → ℝ := indicatorTrue
  have hιm : Measurable ι := measurable_of_countable _
  have hι01 : ∀ x, 0 ≤ ι x ∧ ι x ≤ 1 := by
    intro x
    cases x <;> norm_num [ι, indicatorTrue]
  set f' : Fin 3 → Bool → ℝ := ![ι, ι, fun _ => 1]
  set g' : Fin 3 → Bool → ℝ := ![ι, fun _ => 1, ι]
  have hf'm : ∀ s, Measurable (f' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact hιm
    · exact measurable_const
  have hg'm : ∀ s, Measurable (g' s) := fun s => by
    fin_cases s
    · exact hιm
    · exact measurable_const
    · exact hιm
  have hf'01 : ∀ s x, 0 ≤ f' s x ∧ f' s x ≤ 1 := fun s x => by
    fin_cases s
    · exact hι01 x
    · exact hι01 x
    · exact ⟨zero_le_one, le_rfl⟩
  have hg'01 : ∀ s y, 0 ≤ g' s y ∧ g' s y ≤ 1 := fun s y => by
    fin_cases s
    · exact hι01 y
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hι01 y
  have hf'1 : ∀ s x, |f' s x| ≤ 1 := fun s x => by
    rw [abs_of_nonneg (hf'01 s x).1]; exact (hf'01 s x).2
  have hg'1 : ∀ s y, |g' s y| ≤ 1 := fun s y => by
    rw [abs_of_nonneg (hg'01 s y).1]; exact (hg'01 s y).2
  set h : Fin 3 → Bool × Bool → ℝ := fun s p => f' s p.1 * g' s p.2
  have hhm : ∀ s, Measurable (h s) := fun s =>
    ((hf'm s).comp measurable_fst).mul ((hg'm s).comp measurable_snd)
  have hh01 : ∀ s p, 0 ≤ h s p ∧ h s p ≤ 1 := fun s p =>
    ⟨mul_nonneg (hf'01 s p.1).1 (hg'01 s p.2).1,
      by nlinarith [hf'01 s p.1, hg'01 s p.2]⟩
  have hGC : ∀ {𝓒 : Set (Bool × Bool → ℝ)}, 𝓒.Finite → (∀ c ∈ 𝓒, Measurable c) →
      (∀ c ∈ 𝓒, ∀ p, |c p| ≤ 1) → IsGlivenkoCantelli H 𝓒 := fun h𝓒 hm hc =>
    isGlivenkoCantelli_of_finite H h𝓒 hm measurable_const (integrable_const 1) hc
  let : MetricSpace (Fin 3) := MetricSpace.induced Fin.val Fin.val_injective inferInstance
  have hdist : ∀ s t : Fin 3, dist s t = |((s : ℕ) : ℝ) - (t : ℕ)| := fun s t => rfl
  have hff : ∀ q : Fin 3 × Fin 3, Measurable fun z : Bool × Bool => f' q.1 z.1 * f' q.2 z.1 :=
    fun q => ((hf'm _).comp measurable_fst).mul ((hf'm _).comp measurable_fst)
  have hgg : ∀ q : Fin 3 × Fin 3, Measurable fun z : Bool × Bool => g' q.1 z.2 * g' q.2 z.2 :=
    fun q => ((hg'm _).comp measurable_snd).mul ((hg'm _).comp measurable_snd)
  have hff1 : ∀ (q : Fin 3 × Fin 3) (z : Bool × Bool), |f' q.1 z.1 * f' q.2 z.1| ≤ 1 := by
    intro q z
    rw [abs_mul]; nlinarith [hf'1 q.1 z.1, hf'1 q.2 z.1, abs_nonneg (f' q.1 z.1)]
  have hgg1 : ∀ (q : Fin 3 × Fin 3) (z : Bool × Bool), |g' q.1 z.2 * g' q.2 z.2| ≤ 1 := by
    intro q z
    rw [abs_mul]; nlinarith [hg'1 q.1 z.2, hg'1 q.2 z.2, abs_nonneg (g' q.1 z.2)]
  have hρ : ∀ s t, ∫ p, (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2
      ∂(H.map Prod.fst).prod (H.map Prod.snd) ≤ dist s t ^ 2 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    · have hd : 1 ≤ dist s t := by
        rw [hdist]
        fin_cases s <;> fin_cases t <;> simp_all <;> norm_num
      have hle : ∀ p : Bool × Bool,
          (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2 ≤ 1 := fun p => by
        have := hh01 s p
        have := hh01 t p
        simp only [h] at *
        nlinarith
      have hint : Integrable (fun p : Bool × Bool =>
          (f' s p.1 * g' s p.2 - f' t p.1 * g' t p.2) ^ 2)
          ((H.map Prod.fst).prod (H.map Prod.snd)) :=
        Integrable.of_bound (((hhm s).sub (hhm t)).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle p)
      calc _ ≤ ∫ _p, (1 : ℝ) ∂(H.map Prod.fst).prod (H.map Prod.snd) :=
            integral_mono hint (integrable_const 1) hle
        _ = 1 := by simp
        _ ≤ dist s t ^ 2 := by nlinarith
  obtain ⟨ν, hν, htν, hm, hw⟩ := ae_weakConv_indepBootZ (S := Fin 3) (T := Unit)
    Set.finite_univ.totallyBounded H hf'm hg'm measurable_const measurable_const hf'1 hg'1
    (integrable_const _) (integrable_const _) hρ
    (tendsto_uniformEntropyIntegral_of_isVCClass (isVCClass_of_finite ((finite_range _).image _))
      (by rintro _ ⟨s, rfl⟩; exact hhm s) (measurable_const.mul measurable_const)
      (by rintro _ ⟨s, rfl⟩ p; rw [abs_of_nonneg (hh01 s p).1]; simpa using (hh01 s p).2))
    ⟨range h, subset_rfl, countable_range _,
      fun s => ⟨fun _ => h s, fun _ => mem_range_self s, fun _ => tendsto_const_nhds⟩⟩
    (fun _n _δ _hδ _e => measurable_of_countable _)
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hff q)
      (by rintro _ ⟨q, rfl⟩ p; exact hff1 q p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact hgg q)
      (by rintro _ ⟨q, rfl⟩ p; exact hgg1 q p))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact (hf'm _).comp measurable_fst)
      (by rintro _ ⟨q, rfl⟩ p; exact hf'1 _ _))
    (hGC (finite_range _) (by rintro _ ⟨q, rfl⟩; exact (hg'm _).comp measurable_snd)
      (by rintro _ ⟨q, rfl⟩ p; exact hg'1 _ _))
    (f := fun _ => ι) (g := fun _ => ι) (jfg := fun _ => 0) (jf := fun _ => 1)
    (jg := fun _ => 2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun z n x t => bootstrapProcess_apply z n x t)
  let : IsProbabilityMeasure ν := hν
  have hfst : H.map Prod.fst = fairLaw := by
    change (fairLaw.prod fairLaw).map Prod.fst = fairLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : H.map Prod.snd = fairLaw := by
    change (fairLaw.prod fairLaw).map Prod.snd = fairLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hιmean : (∫ x, ι x ∂fairLaw) = 1 / 2 := indicator_fair_moments.1
  have hιsq : (∫ x, ι x * ι x ∂fairLaw) = 1 / 2 := by
    simpa only [ι, ← pow_two] using indicator_fair_moments.2.1
  have hfull : ∀ k (c : Fin k → Unit), ν.map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin k => (1 / 16 : ℝ)) := by
    intro k c
    apply map_coordVec_eq_of_integral_eq
    intro φ
    have h := hm k c φ
    norm_num only [hfst, hsnd, hιmean, hιsq] at h
    exact h
  exact ⟨ν, hν, htν, hfull, hw⟩

private theorem compact_compl_of_lower {T : Type*} (ν : Measure (LInf T))
    [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ν Kᶜ ≤ ENNReal.ofReal ε := by
  intro ε hε
  let a := min (ε / 2) (1 / 2 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 / 2 := min_le_right _ _
  have haε : a ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨K, hK, hνK⟩ := h a ha
  refine ⟨K, hK, ?_⟩
  calc
    ν Kᶜ = 1 - ν K := by
      rw [measure_compl hK.isClosed.measurableSet (measure_ne_top ν K), measure_univ]
    _ ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left hνK 1
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - a)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal haε

/-- Theorem 3.9.3 (van der Vaart and Wellner (2023), pp. 515–516), fully
instantiated for the ACTUAL fair-Bool independence bootstrap. All finite
entropy, proper moment, local signed-sup measurability and GC inputs are
derived. The returned tight law is pinned by BOTH tightness and ALL joint
Gaussian marginals to the explicit constant-path N(0,1/16) law. No desired
conditional CLT or Gaussian-bootstrap replacement is an input. -/
theorem ae_weakConv_actual_bootstrap :
    ∀ᵐ z ∂canonLaw nullLaw,
      WeakConv (fun n => Measure.pi fun _ : Fin n => indepBootLaw z n)
        (bootstrapProcess z) atTop gaussianLaw := by
  obtain ⟨ν, hν, htν, hmν, hw⟩ := exists_bootstrap_limit
  let : IsProbabilityMeasure ν := hν
  have hg : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf Unit), IsCompact K ∧
      gaussianLaw Kᶜ ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K, hK, hνK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      tight_gaussianLaw _ (ENNReal.ofReal_pos.2 hε)
    exact ⟨K, hK, hνK _ (mem_singleton _)⟩
  have heq : ν = gaussianLaw := measure_eq_of_map_coordVec_eq
    (compact_compl_of_lower ν htν) hg
      (fun k c => (hmν k c).trans (gaussianLaw_marginals k c).symm)
  simpa only [heq] using hw

end EmpiricalProcess.FairBoolIndependence
