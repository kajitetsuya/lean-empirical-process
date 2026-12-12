/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaLaplaceAlong
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Almost-sure agreement of Bernoulli and Gaussian coordinate enumerations

Bednorz and Latała (2014), *On the boundedness of Bernoulli processes*, Annals of
Mathematics 180, pp. 1167–1169, defines the Bernoulli and Gaussian processes by their
square-summable coefficient series. Two fixed coordinate enumerations give the same
almost-sure limit. The argument uses unconditional summability in the Hilbert space
`L²` and uniqueness of convergence in probability.
For each fixed pair, a countable coefficient family has a common full-measure agreement
set. Simultaneous agreement over uncountable coefficient families or uncountable
collections of enumerations requires a separate argument.
-/

namespace EmpiricalProcess.BednorzLatala

open Real MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

open Classical in
private theorem ae_eq_of_orthogonal_series {Ω I : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hinner : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = if i = j then 1 else 0)
    {t : I → ℝ} (ht : Summable fun i => t i ^ 2) (e e' : ℕ ≃ I)
    {f g : Ω → ℝ}
    (hf : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ n ∈ range N, t (e n) * X (e n) ω)
      atTop (𝓝 (f ω)))
    (hg : ∀ᵐ ω ∂μ, Tendsto (fun N => ∑ n ∈ range N, t (e' n) * X (e' n) ω)
      atTop (𝓝 (g ω))) : f =ᵐ[μ] g := by
  classical
  let v : I → Lp ℝ 2 μ := fun i => (hX i).toLp (X i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    calc
      (∫ ω, ⟪v i ω, v j ω⟫ ∂μ) = ∫ ω, X i ω * X j ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hX i).coeFn_toLp, (hX j).coeFn_toLp] with ω hi hj
        simp [v, hi, hj, mul_comm]
      _ = _ := hinner i j
  have hsum : Summable fun i => t i • v i := by
    have h := (hv.orthogonalFamily.summable_iff_norm_sq_summable t).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using ht)
    simpa only [LinearIsometry.toSpanSingleton_apply] using h
  let z : Lp ℝ 2 μ := ∑' i, t i • v i
  have hlim : ∀ (d : ℕ ≃ I) (F : Ω → ℝ),
      (∀ᵐ ω ∂μ, Tendsto (fun N => ∑ n ∈ range N, t (d n) * X (d n) ω)
        atTop (𝓝 (F ω))) → F =ᵐ[μ] z := by
    intro d F hF
    have hsumd := (d.summable_iff (f := fun i => t i • v i)).mpr hsum
    have hL : Tendsto (fun N => ∑ n ∈ range N, t (d n) • v (d n)) atTop (𝓝 z) := by
      have h := hsumd.hasSum.tendsto_sum_nat
      change Tendsto (fun N => ∑ n ∈ range N, t (d n) • v (d n)) atTop
        (𝓝 (∑' n, t (d n) • v (d n))) at h
      rw [d.tsum_eq (fun i => t i • v i)] at h
      exact h
    have hrep : ∀ N, (fun ω => (∑ n ∈ range N, t (d n) • v (d n)) ω) =ᵐ[μ]
        (fun ω => ∑ n ∈ range N, t (d n) * X (d n) ω) := by
      intro N
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have hterm : ∀ n ∈ range N, ⇑(t (d n) • v (d n)) =ᵐ[μ]
          (fun ω => t (d n) * X (d n) ω) := by
        intro n _
        filter_upwards [Lp.coeFn_smul (t (d n)) (v (d n)),
          (hX (d n)).coeFn_toLp] with ω hs hx
        exact hs.trans (congrArg (fun x => t (d n) * x) hx)
      filter_upwards [eventuallyEq_sum hterm] with ω hω
      simpa only [Finset.sum_apply] using hω
    have ha : ∀ᵐ ω ∂μ, Tendsto
        (fun N => (∑ n ∈ range N, t (d n) • v (d n)) ω) atTop (𝓝 (F ω)) := by
      filter_upwards [ae_all_iff.mpr hrep, hF] with ω hω hFω
      exact hFω.congr' (Eventually.of_forall fun N => (hω N).symm)
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_ae (fun N => Lp.aestronglyMeasurable _) ha)
      (tendstoInMeasure_of_tendsto_Lp hL)
  exact (hlim e f hf).trans (hlim e' g hg).symm

private theorem integral_eval_product {B I : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (i : I) (g : B → ℝ)
    (hg : AEStronglyMeasurable g ν) :
    (∫ ω, g (ω i) ∂Measure.infinitePi (fun _ : I => ν)) = ∫ x, g x ∂ν := by
  have hp := measurePreserving_eval_infinitePi (fun _ : I => ν) i
  calc
    _ = ∫ x, g x ∂(Measure.infinitePi (fun _ : I => ν)).map (Function.eval i) :=
      (integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)).symm
    _ = _ := by rw [hp.map_eq]

open Classical in
private theorem product_coordinate_moments {B I : Type*} [MeasurableSpace B]
    (ν : Measure B) [IsProbabilityMeasure ν] (g : B → ℝ) (hg : Measurable g)
    (hg2 : MemLp g 2 ν) (hg0 : (∫ x, g x ∂ν) = 0)
    (hgsq : (∫ x, g x ^ 2 ∂ν) = 1) :
    (∀ i : I, MemLp (fun ω : I → B => g (ω i)) 2 (Measure.infinitePi fun _ => ν)) ∧
    ∀ i j : I, (∫ ω : I → B, g (ω i) * g (ω j) ∂Measure.infinitePi (fun _ => ν)) =
      if i = j then 1 else 0 := by
  have hmem : ∀ i : I, MemLp (fun ω : I → B => g (ω i)) 2
      (Measure.infinitePi fun _ => ν) := fun i =>
    hg2.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : I => ν) i)
  refine ⟨hmem, fun i j => ?_⟩
  have hind := iIndepFun_infinitePi (P := fun _ : I => ν) (X := fun _ => g) (fun _ => hg)
  by_cases hij : i = j
  · subst j
    simpa [sq] using
      (integral_eval_product ν i (fun x => g x ^ 2) (hg.pow_const 2).aestronglyMeasurable).trans
        hgsq
  · rw [ite_eq_right hij]
    have h := (hind.indepFun hij).integral_mul_eq_mul_integral
      (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable
    simpa only [Pi.mul_apply, integral_eval_product ν i g hg.aestronglyMeasurable,
      integral_eval_product ν j g hg.aestronglyMeasurable, hg0, zero_mul] using h

/-- Bernoulli series with square-summable coefficients agree almost surely under two
fixed enumerations of the coordinates (Bednorz and Latała, 2014, pp. 1167–1168).
The square-summable regime includes coefficient vectors outside `ℓ¹`. -/
theorem ae_signSeriesAlong_eq {I : Type*} (e e' : ℕ ≃ I) {t : I → ℝ}
    (ht : Summable fun i => t i ^ 2) :
    signSeriesAlong e t =ᵐ[signFamilyMeasure I] signSeriesAlong e' t := by
  have : IsProbabilityMeasure (signFamilyMeasure I) := by
    unfold signFamilyMeasure
    infer_instance
  have hb : MemLp boolSign 2 boolUniform := MemLp.of_bound
    (measurable_of_countable boolSign).aestronglyMeasurable 1
    (ae_of_all _ fun b => by cases b <;> norm_num [boolSign])
  have hb0 : (∫ b, boolSign b ∂boolUniform) = 0 := by
    simp [boolUniform, integral_count, boolSign]
  have hb2 : (∫ b, boolSign b ^ 2 ∂boolUniform) = 1 := by
    have heq : (fun b => boolSign b ^ 2) = fun _ => (1 : ℝ) := by
      funext b; cases b <;> norm_num [boolSign]
    rw [heq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨hmem, hinner⟩ := product_coordinate_moments (I := I) boolUniform boolSign
    (measurable_of_countable _) hb hb0 hb2
  exact ae_eq_of_orthogonal_series (signFamilyMeasure I) (fun i ω => boolSign (ω i))
    hmem hinner ht e e' (ae_tendsto_signSeriesAlong e ht) (ae_tendsto_signSeriesAlong e' ht)

/-- Gaussian series with square-summable coefficients agree almost surely under two
fixed enumerations of the coordinates (Bednorz and Latała, 2014, pp. 1168–1169). -/
theorem ae_gaussSeriesAlong_eq {I : Type*} (e e' : ℕ ≃ I) {t : I → ℝ}
    (ht : Summable fun i => t i ^ 2) :
    gaussSeriesAlong e t =ᵐ[gaussFamilyMeasure I] gaussSeriesAlong e' t := by
  have : IsProbabilityMeasure (gaussFamilyMeasure I) := by
    unfold gaussFamilyMeasure
    infer_instance
  have hg2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub hg2] at h
    simpa [Function.id_def, integral_id_gaussianReal] using h
  obtain ⟨hmem, hinner⟩ := product_coordinate_moments (I := I) (gaussianReal 0 1) id
    measurable_id hg2 (integral_id_gaussianReal (μ := 0) (v := 1)) hsq
  exact ae_eq_of_orthogonal_series (gaussFamilyMeasure I) (fun i ω => ω i)
    hmem hinner ht e e' (ae_tendsto_gaussSeriesAlong e ht) (ae_tendsto_gaussSeriesAlong e' ht)

/-- For two fixed coordinate enumerations and a countable family of square-summable
vectors, all Bernoulli series agree on one common full-measure set. -/
theorem ae_signSeriesAlong_family_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    ∀ᵐ ω ∂signFamilyMeasure I, ∀ t, signSeriesAlong e (y t) ω = signSeriesAlong e' (y t) ω :=
  ae_all_iff.mpr fun t => ae_signSeriesAlong_eq e e' (hy t)

/-- For two fixed coordinate enumerations and a countable family of square-summable
vectors, all Gaussian series agree on one common full-measure set. -/
theorem ae_gaussSeriesAlong_family_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    ∀ᵐ ω ∂gaussFamilyMeasure I, ∀ t,
      gaussSeriesAlong e (y t) ω = gaussSeriesAlong e' (y t) ω :=
  ae_all_iff.mpr fun t => ae_gaussSeriesAlong_eq e e' (hy t)

/-- The shifted Bernoulli supremum over a countable coefficient family agrees almost
surely under two fixed enumerations. This identifies the random variables to which
the concentration bounds of Theorem 2.5 of Bednorz and Latała (2014), p. 1176, apply. -/
theorem ae_seriesShiftedSupAlong_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (a : τ → ℝ) (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    seriesShiftedSupAlong e a y =ᵐ[signFamilyMeasure I] seriesShiftedSupAlong e' a y := by
  filter_upwards [ae_signSeriesAlong_family_eq e e' y hy] with ω hω
  exact iSup_congr fun t => congrArg (fun x => a t + x) (hω t)

/-- The shifted Gaussian supremum over a countable coefficient family agrees almost
surely under two fixed enumerations. -/
theorem ae_iSup_gaussSeriesAlong_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (a : τ → ℝ) (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    (fun ω => ⨆ t, a t + gaussSeriesAlong e (y t) ω) =ᵐ[gaussFamilyMeasure I]
      (fun ω => ⨆ t, a t + gaussSeriesAlong e' (y t) ω) := by
  filter_upwards [ae_gaussSeriesAlong_family_eq e e' y hy] with ω hω
  exact iSup_congr fun t => congrArg (fun x => a t + x) (hω t)

/-- Expectations of the countable-family shifted Bernoulli supremum are invariant under
the choice of coordinate enumeration. Under the hypotheses of Theorem 2.5 of Bednorz
and Latała (2014), p. 1176, these are the integrable supremum means. -/
theorem integral_seriesShiftedSupAlong_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (a : τ → ℝ) (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) =
      ∫ ω, seriesShiftedSupAlong e' a y ω ∂signFamilyMeasure I :=
  integral_congr_ae (ae_seriesShiftedSupAlong_eq e e' a y hy)

/-- The law of the countable-family shifted Bernoulli supremum is independent of the
coordinate enumeration. Thus every concentration bound for one enumeration transfers
to any other fixed enumeration of the same coordinates. -/
theorem map_seriesShiftedSupAlong_eq {I τ : Type*} [Countable τ] (e e' : ℕ ≃ I)
    (a : τ → ℝ) (y : τ → I → ℝ) (hy : ∀ t, Summable fun i => y t i ^ 2) :
    (signFamilyMeasure I).map (seriesShiftedSupAlong e a y) =
      (signFamilyMeasure I).map (seriesShiftedSupAlong e' a y) :=
  Measure.map_congr (ae_seriesShiftedSupAlong_eq e e' a y hy)

/-- An infinite-coordinate example exercising enumeration agreement in `ℓ² \ ℓ¹`:
`tᵢ = 1/(e₀⁻¹(i)+1)` on `ℤ`, for the canonical enumeration `e₀`. Agreement holds for
each fixed pair of enumerations, for both sign and Gaussian series and for the shifted
infinite family with offsets `−1/(k+1)`. Both sign suprema are bounded above. -/
theorem ae_seriesAlong_int_harmonic_eq (e e' : ℕ ≃ ℤ) :
    let t : ℤ → ℝ := fun i => harmonicSeq (Equiv.intEquivNat i)
    let a : ℕ → ℝ := fun k => -1 / ((k : ℝ) + 1)
    ¬ Summable t ∧ Summable (fun i => t i ^ 2) ∧
    signSeriesAlong e t =ᵐ[signFamilyMeasure ℤ] signSeriesAlong e' t ∧
    gaussSeriesAlong e t =ᵐ[gaussFamilyMeasure ℤ] gaussSeriesAlong e' t ∧
    (∀ d : ℕ ≃ ℤ, ∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun k => a k + signSeriesAlong d t ω)) ∧
    seriesShiftedSupAlong e a (fun _ => t) =ᵐ[signFamilyMeasure ℤ]
      seriesShiftedSupAlong e' a (fun _ => t) := by
  dsimp only
  let t : ℤ → ℝ := fun i => harmonicSeq (Equiv.intEquivNat i)
  let a : ℕ → ℝ := fun k => -1 / ((k : ℝ) + 1)
  have ht : Summable fun i => t i ^ 2 :=
    bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.1 t (Or.inl rfl)
  have hn : ¬ Summable t := bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.2.1
  have hb : ∀ d : ℕ ≃ ℤ, ∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun k => a k + signSeriesAlong d t ω) := by
    intro d
    apply ae_of_all
    intro ω
    refine ⟨signSeriesAlong d t ω, ?_⟩
    rintro _ ⟨k, rfl⟩
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    dsimp [a]
    rw [neg_div]
    linarith
  exact ⟨hn, ht, ae_signSeriesAlong_eq e e' ht, ae_gaussSeriesAlong_eq e e' ht, hb,
    ae_seriesShiftedSupAlong_eq e e' a (fun _ => t) (fun _ => ht)⟩

end EmpiricalProcess.BednorzLatala
