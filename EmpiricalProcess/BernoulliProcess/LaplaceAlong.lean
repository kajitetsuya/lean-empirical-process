/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.SeriesCountable

/-!
# Concentration of Bernoulli series along countable coordinate enumerations

Bednorz and Latała (2014), *On the boundedness of Bernoulli processes*, Annals of
Mathematics 180, Theorem 2.5, p. 1176, gives integrability and mean-centered concentration
for suprema of shifted Bernoulli series. Here the coordinate set is any countably infinite
type `I`, enumerated by `e : ℕ ≃ I`. The family of coefficient vectors is countable.
All laws and expectations are taken under the product sign law on `I` itself.

The Laplace constant is `4`, the mean-centered tail constant is `16`, and the mean-median
distance bound is `sqrt (16 σ² log 2)`. The almost-sure upper bound on the family of
shifted series is an explicit hypothesis. The supremum is defined using series summed
along the chosen enumeration. `ae_seriesShiftedSupAlong_eq` identifies the supremum almost
surely for each fixed pair of enumerations and every countable coefficient family.
Uncountable simultaneous choices require separate justification.
-/

namespace EmpiricalProcess.BernoulliProcess

open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {I τ : Type*}

/-- The supremum of shifted sign series, summed along `e : ℕ ≃ I`. -/
noncomputable def seriesShiftedSupAlong (e : ℕ ≃ I) (a : τ → ℝ) (y : τ → I → ℝ)
    (ω : I → Bool) : ℝ := ⨆ t, a t + signSeriesAlong e (y t) ω

private def signReindex (e : ℕ ≃ I) : (I → Bool) ≃ᵐ (ℕ → Bool) where
  toFun ω := ω ∘ e
  invFun ω := ω ∘ e.symm
  left_inv ω := by funext i; simp
  right_inv ω := by funext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (e n)
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)

private theorem signReindex_preserving (e : ℕ ≃ I) :
    MeasurePreserving (signReindex e) (signFamilyMeasure I) signSeqMeasure :=
  measurePreserving_comp_equiv_sign e

private theorem integral_reindex (e : ℕ ≃ I) (f : (ℕ → Bool) → ℝ) :
    (∫ ω, f (ω ∘ e) ∂signFamilyMeasure I) = ∫ ω, f ω ∂signSeqMeasure :=
  (signReindex_preserving e).integral_comp (signReindex e).measurableEmbedding f

private theorem measureReal_reindex (e : ℕ ≃ I) (s : Set (ℕ → Bool)) :
    (signFamilyMeasure I).real ((fun ω => ω ∘ e) ⁻¹' s) = signSeqMeasure.real s := by
  simp only [measureReal_def]
  exact congrArg ENNReal.toReal
    ((signReindex_preserving e).measure_preimage_emb (signReindex e).measurableEmbedding s)

private theorem bounded_reindex (e : ℕ ≃ I) (a : τ → ℝ) (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω)) :
    ∀ᵐ ω ∂signSeqMeasure,
      BddAbove (Set.range fun t => a t + signSeries (y t ∘ e) ω) := by
  have h := ((signReindex_preserving e).symm (signReindex e)).quasiMeasurePreserving.ae hbdd
  simpa [signReindex, signSeriesAlong, Function.comp_def] using h

private theorem summable_reindex (e : ℕ ≃ I) (y : τ → I → ℝ)
    (hy2 : ∀ t, Summable fun i => y t i ^ 2) :
    ∀ t, Summable fun n => (y t ∘ e) n ^ 2 :=
  fun t => (e.summable_iff (f := fun i => y t i ^ 2)).mpr (hy2 t)

private theorem sq_reindex (e : ℕ ≃ I) (y : τ → I → ℝ) {σ : ℝ}
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    ∀ t, ∑' n, (y t ∘ e) n ^ 2 ≤ σ ^ 2 := by
  intro t
  calc
    (∑' n, (y t ∘ e) n ^ 2) = ∑' i, y t i ^ 2 := e.tsum_eq (fun i => y t i ^ 2)
    _ ≤ σ ^ 2 := hyσ t

variable [Countable τ]

/-- The shifted supremum along any coordinate enumeration is measurable. -/
theorem measurable_seriesShiftedSupAlong (e : ℕ ≃ I) (a : τ → ℝ) (y : τ → I → ℝ) :
    Measurable (seriesShiftedSupAlong e a y) :=
  (measurable_seriesShiftedSup a (fun t => y t ∘ e)).comp
    (signReindex e).measurable

variable [Nonempty τ]

/-- Theorem 2.5 of Bednorz and Latała (2014), p. 1176, integrability on any countably
infinite coordinate set, for a countable family with a uniform square-norm bound. -/
theorem integrable_seriesShiftedSupAlong (e : ℕ ≃ I) (a : τ → ℝ) (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    Integrable (seriesShiftedSupAlong e a y) (signFamilyMeasure I) :=
  (signReindex_preserving e).integrable_comp_of_integrable
    (integrable_seriesShiftedSup a (fun t => y t ∘ e) (bounded_reindex e a y hbdd)
      (summable_reindex e y hy2) (sq_reindex e y hyσ))

/-- Theorem 2.5 of Bednorz and Latała (2014), p. 1176, Laplace form with constant `4`
on a countably infinite coordinate set: `E exp(λ(S−ES)) ≤ exp(4λ²σ²)`. -/
theorem integral_exp_mul_seriesShiftedSupAlong_sub_le (e : ℕ ≃ I) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ : ℝ} (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) (l : ℝ) :
    Integrable (fun ω => exp (l * (seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure I))) (signFamilyMeasure I) ∧
    ∫ ω, exp (l * (seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure I)) ∂signFamilyMeasure I ≤
      exp (4 * l ^ 2 * σ ^ 2) := by
  have h := integral_exp_mul_seriesShiftedSup_sub_le a (fun t => y t ∘ e)
    (bounded_reindex e a y hbdd) (summable_reindex e y hy2) (sq_reindex e y hyσ) l
  have hmean := integral_reindex e (seriesShiftedSup a (fun t => y t ∘ e))
  change (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) = _ at hmean
  constructor
  · rw [hmean]
    exact (signReindex_preserving e).integrable_comp_of_integrable h.1
  · rw [hmean]
    exact (le_of_eq (integral_reindex e _)).trans h.2

/-- Bednorz and Latała (2014), Theorem 2.5, p. 1176: the upper mean-centered
tail on a countably infinite coordinate set, with tail constant `16`. -/
theorem measureReal_seriesShiftedSupAlong_sub_ge_le (e : ℕ ≃ I) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | u ≤ seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure I} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have hmean := integral_reindex e (seriesShiftedSup a (fun t => y t ∘ e))
  change (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) = _ at hmean
  rw [hmean]
  exact (le_of_eq (measureReal_reindex e _)).trans
    (measureReal_seriesShiftedSup_sub_ge_le a (fun t => y t ∘ e) (bounded_reindex e a y hbdd)
      hσ hu (summable_reindex e y hy2) (sq_reindex e y hyσ))

/-- Bednorz and Latała (2014), Theorem 2.5, p. 1176: the lower mean-centered
tail on a countably infinite coordinate set, with tail constant `16`. -/
theorem measureReal_seriesShiftedSupAlong_sub_le_le (e : ℕ ≃ I) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure I ≤ -u} ≤
      exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have hmean := integral_reindex e (seriesShiftedSup a (fun t => y t ∘ e))
  change (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) = _ at hmean
  rw [hmean]
  exact (le_of_eq (measureReal_reindex e _)).trans
    (measureReal_seriesShiftedSup_sub_le_le a (fun t => y t ∘ e) (bounded_reindex e a y hbdd)
      hσ hu (summable_reindex e y hy2) (sq_reindex e y hyσ))

/-- Bednorz and Latała (2014), Theorem 2.5, p. 1176: the two-sided mean-centered
tail on a countably infinite coordinate set, with tail constant `16`. -/
theorem measureReal_abs_seriesShiftedSupAlong_sub_ge_le (e : ℕ ≃ I) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2) :
    (signFamilyMeasure I).real {ω | u ≤ |seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure I|} ≤
      2 * exp (-u ^ 2 / (16 * σ ^ 2)) := by
  have hmean := integral_reindex e (seriesShiftedSup a (fun t => y t ∘ e))
  change (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) = _ at hmean
  rw [hmean]
  exact (le_of_eq (measureReal_reindex e _)).trans
    (measureReal_abs_seriesShiftedSup_sub_ge_le a (fun t => y t ∘ e) (bounded_reindex e a y hbdd)
      hσ hu (summable_reindex e y hy2) (sq_reindex e y hyσ))

/-- Bednorz and Latała (2014), Theorem 2.5, p. 1176: every median lies within
`sqrt (16 σ² log 2)` of the mean on a countably infinite coordinate set. -/
theorem abs_median_sub_integral_seriesShiftedSupAlong_le (e : ℕ ≃ I) (a : τ → ℝ)
    (y : τ → I → ℝ)
    (hbdd : ∀ᵐ ω ∂signFamilyMeasure I,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω))
    {σ m : ℝ} (hσ : 0 < σ) (hy2 : ∀ t, Summable fun i => y t i ^ 2)
    (hyσ : ∀ t, ∑' i, y t i ^ 2 ≤ σ ^ 2)
    (hm₁ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | m ≤ seriesShiftedSupAlong e a y ω})
    (hm₂ : 1 / 2 ≤ (signFamilyMeasure I).real {ω | seriesShiftedSupAlong e a y ω ≤ m}) :
    |m - ∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I| ≤
      √(16 * σ ^ 2 * Real.log 2) := by
  have hmean := integral_reindex e (seriesShiftedSup a (fun t => y t ∘ e))
  change (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure I) = _ at hmean
  rw [hmean]
  apply abs_median_sub_integral_seriesShiftedSup_le a (fun t => y t ∘ e)
    (bounded_reindex e a y hbdd) hσ (summable_reindex e y hy2) (sq_reindex e y hyσ)
  · exact hm₁.trans_eq (measureReal_reindex e
      {ω | m ≤ seriesShiftedSup a (fun t => y t ∘ e) ω})
  · exact hm₂.trans_eq (measureReal_reindex e
      {ω | seriesShiftedSup a (fun t => y t ∘ e) ω ≤ m})

/-- A non-degenerate example on `I = ℤ`: an infinite shifted family with coefficients
supported at the first enumerated coordinate, supremum equal to that symmetric sign,
mean zero, and the Laplace bound with `σ = 1`. The supremum is attained nowhere. -/
theorem seriesShiftedSupAlong_int_laplace :
    let e := Equiv.intEquivNat.symm
    let a : ℕ → ℝ := fun k => -1 / ((k : ℝ) + 1)
    let y : ℕ → ℤ → ℝ := fun _ i => (Pi.single 0 1 : ℕ → ℝ) (e.symm i)
    (∀ ω, seriesShiftedSupAlong e a y ω = boolSign (ω (e 0))) ∧
    (∀ ω t, a t + signSeriesAlong e (y t) ω < seriesShiftedSupAlong e a y ω) ∧
    (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure ℤ) = 0 ∧
    (∀ t, Summable fun i => y t i ^ 2) ∧
    (∀ t, ∑' i, y t i ^ 2 ≤ (1 : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω)) ∧
    (signFamilyMeasure ℤ).real {ω | 0 ≤ seriesShiftedSupAlong e a y ω} = 1 / 2 ∧
    (signFamilyMeasure ℤ).real {ω | seriesShiftedSupAlong e a y ω ≤ 0} = 1 / 2 ∧
    (∀ l : ℝ, ∫ ω, exp (l * (seriesShiftedSupAlong e a y ω -
      ∫ ω', seriesShiftedSupAlong e a y ω' ∂signFamilyMeasure ℤ)) ∂signFamilyMeasure ℤ ≤
        exp (4 * l ^ 2 * 1 ^ 2)) := by
  dsimp only
  let e := Equiv.intEquivNat.symm
  let a : ℕ → ℝ := fun k => -1 / ((k : ℝ) + 1)
  let y : ℕ → ℤ → ℝ := fun _ i => (Pi.single 0 1 : ℕ → ℝ) (e.symm i)
  have hy : ∀ t, y t ∘ e = Pi.single 0 1 := by intro t; funext n; simp [y]
  have hS : ∀ ω, seriesShiftedSupAlong e a y ω = boolSign (ω (e 0)) := by
    intro ω
    change seriesShiftedSup a (fun t => y t ∘ e) (ω ∘ e) = _
    simp_rw [hy]
    exact seriesShiftedSup_harmonic_laplace.1 (ω ∘ e)
  have hmean : (∫ ω, seriesShiftedSupAlong e a y ω ∂signFamilyMeasure ℤ) = 0 := by
    change (∫ ω, seriesShiftedSup a (fun t => y t ∘ e) (ω ∘ e) ∂signFamilyMeasure ℤ) = 0
    rw [integral_reindex]
    simp_rw [hy]
    exact seriesShiftedSup_harmonic_laplace.2.1
  have hnot : ∀ ω t, a t + signSeriesAlong e (y t) ω < seriesShiftedSupAlong e a y ω := by
    intro ω t
    rw [hS]
    change a t + signSeries (y t ∘ e) (ω ∘ e) < _
    rw [hy t, signSeries_single_zero]
    have : 0 < 1 / ((t : ℝ) + 1) := by positivity
    dsimp [a]
    rw [neg_div]
    linarith
  have hsum : ∀ t, Summable fun i => y t i ^ 2 := by
    intro t
    apply (e.summable_iff (f := fun i => y t i ^ 2)).mp
    change Summable fun n => (y t ∘ e) n ^ 2
    rw [hy t]
    exact summable_of_ne_finset_zero (s := {0}) fun i hi => by
      simp [Finset.mem_singleton.not.mp hi]
  have hnorm : ∀ t, ∑' i, y t i ^ 2 ≤ (1 : ℝ) ^ 2 := by
    intro t
    rw [← e.tsum_eq (fun i => y t i ^ 2)]
    change (∑' n, (y t ∘ e) n ^ 2) ≤ _
    rw [hy t]
    rw [tsum_eq_single 0 fun i hi => by simp [hi]]
    simp
  have hbdd : ∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun t => a t + signSeriesAlong e (y t) ω) := by
    apply ae_of_all
    intro ω
    refine ⟨boolSign (ω (e 0)), ?_⟩
    rintro _ ⟨t, rfl⟩
    change a t + signSeries (y t ∘ e) (ω ∘ e) ≤ _
    rw [hy t, signSeries_single_zero]
    have : 0 < 1 / ((t : ℝ) + 1) := by positivity
    dsimp [a]
    rw [neg_div]
    linarith
  have hmed₁ : (signFamilyMeasure ℤ).real
      {ω | 0 ≤ seriesShiftedSupAlong e a y ω} = 1 / 2 := by
    rw [show {ω | 0 ≤ seriesShiftedSupAlong e a y ω} =
      (fun ω => ω ∘ e) ⁻¹' {ω | 0 ≤ boolSign (ω 0)} by ext ω; simp [hS]]
    rw [measureReal_reindex]
    change signSeqMeasure.real {ω | 0 ≤ boolSign (firstSigns 1 ω 0)} = _
    rw [measureReal_setOf_firstSigns 1 (fun ω => 0 ≤ boolSign (ω 0))]
    rw [fintypeAvg_fin_one (fun b => if 0 ≤ boolSign b then 1 else 0)]
    norm_num [boolSign]
  have hmed₂ : (signFamilyMeasure ℤ).real
      {ω | seriesShiftedSupAlong e a y ω ≤ 0} = 1 / 2 := by
    rw [show {ω | seriesShiftedSupAlong e a y ω ≤ 0} =
      (fun ω => ω ∘ e) ⁻¹' {ω | boolSign (ω 0) ≤ 0} by ext ω; simp [hS]]
    rw [measureReal_reindex]
    change signSeqMeasure.real {ω | boolSign (firstSigns 1 ω 0) ≤ 0} = _
    rw [measureReal_setOf_firstSigns 1 (fun ω => boolSign (ω 0) ≤ 0)]
    rw [fintypeAvg_fin_one (fun b => if boolSign b ≤ 0 then 1 else 0)]
    norm_num [boolSign]
  exact ⟨hS, hnot, hmean, hsum, hnorm, hbdd, hmed₁, hmed₂, fun l =>
    (integral_exp_mul_seriesShiftedSupAlong_sub_le e a y hbdd hsum hnorm l).2⟩

/-- A genuinely infinite-series example on `ℤ`: the two vectors `±t`, where
`tᵢ = 1/(e⁻¹(i)+1)`, belong to `ℓ²` and fail to belong to `ℓ¹`. Their supremum is
integrable and satisfies the Laplace bound for every real parameter. -/
theorem seriesShiftedSupAlong_int_harmonic_laplace :
    let e := Equiv.intEquivNat.symm
    let t : ℤ → ℝ := fun i => harmonicSeq (e.symm i)
    let y : Bool → ℤ → ℝ := fun b => if b then t else -t
    let σ := √(∑' i, t i ^ 2)
    ¬ Summable t ∧
    (∀ b, Summable fun i => y b i ^ 2) ∧
    (∀ b, ∑' i, y b i ^ 2 ≤ σ ^ 2) ∧
    (∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun b => (0 : ℝ) + signSeriesAlong e (y b) ω)) ∧
    Integrable (seriesShiftedSupAlong e (fun _ => 0) y) (signFamilyMeasure ℤ) ∧
    (∀ l : ℝ, ∫ ω, exp (l * (seriesShiftedSupAlong e (fun _ => 0) y ω -
      ∫ ω', seriesShiftedSupAlong e (fun _ => 0) y ω' ∂signFamilyMeasure ℤ))
        ∂signFamilyMeasure ℤ ≤ exp (4 * l ^ 2 * σ ^ 2)) := by
  dsimp only
  let e := Equiv.intEquivNat.symm
  let t : ℤ → ℝ := fun i => harmonicSeq (e.symm i)
  let y : Bool → ℤ → ℝ := fun b => if b then t else -t
  let σ := √(∑' i, t i ^ 2)
  have hT : ∀ s ∈ ({t, -t} : Set (ℤ → ℝ)), Summable fun i => s i ^ 2 :=
    bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.1
  have hnot : ¬ Summable t :=
    bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.2.1
  have hsum : ∀ b, Summable fun i => y b i ^ 2 := by
    intro b
    apply hT (y b)
    cases b <;> simp [y]
  have hs : 0 ≤ ∑' i, t i ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hnorm : ∀ b, ∑' i, y b i ^ 2 ≤ σ ^ 2 := by
    intro b
    dsimp [σ]
    rw [Real.sq_sqrt hs]
    cases b <;> simp [y, Pi.neg_apply]
  have hbdd : ∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun b => (0 : ℝ) + signSeriesAlong e (y b) ω) :=
    ae_of_all _ fun _ => (Set.finite_range _).bddAbove
  exact ⟨hnot, hsum, hnorm, hbdd, integrable_seriesShiftedSupAlong e (fun _ => 0) y
    hbdd hsum hnorm, fun l =>
      (integral_exp_mul_seriesShiftedSupAlong_sub_le e (fun _ => 0) y hbdd hsum hnorm l).2⟩

end EmpiricalProcess.BernoulliProcess
