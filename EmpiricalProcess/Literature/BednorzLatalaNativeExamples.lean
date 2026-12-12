/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaFunctionalNative
import EmpiricalProcess.Literature.BednorzLatalaLaplaceNative
import EmpiricalProcess.Literature.BednorzLatalaLaplaceAlong

/-!
# Finite and infinite clients of the same native series interface

These examples instantiate the countable-coordinate series convention of
Bednorz and Latała (2014), *On the boundedness of Bernoulli processes*,
Ann. Math. 180, pp. 1167–1169, and the concentration hypotheses of Theorem 2.5,
p. 1176. Both encodings leave infinitely many unused natural-number coordinates.
The finite example is nondegenerate, while the integer harmonic coefficients
are square summable and are not absolutely summable.
-/

namespace EmpiricalProcess.BednorzLatala

open Real Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- A holed encoding of two coordinates for the series convention of
Bednorz–Latała (2014), p. 1168. -/
def nativeFinTwoEmbedding : Fin 2 ↪ ℕ :=
  ⟨fun i ↦ 2 * i.val + 1, fun i j h ↦ by
    change 2 * i.val + 1 = 2 * j.val + 1 at h
    exact Fin.ext (by omega)⟩

/-- The finite nondegenerate coefficient vector `(1,1/2)` in the ℓ²
setting of Bednorz–Latała (2014), pp. 1167–1168. -/
noncomputable def nativeFinTwoCoefficients (i : Fin 2) : ℝ := if i = 0 then 1 else 1 / 2

private noncomputable def finite_pair (b : Bool) : Fin 2 → ℝ :=
  if b then nativeFinTwoCoefficients else -nativeFinTwoCoefficients

private theorem finite_square_sum (b : Bool) :
    (∑' i, finite_pair b i ^ 2) = (5 / 4 : ℝ) := by
  cases b <;> norm_num [tsum_fintype, Fin.sum_univ_two, finite_pair,
    nativeFinTwoCoefficients, Pi.neg_apply]

private theorem finite_sign_law : signFamilyMeasure (Fin 2) = rademacherMeasure 2 := by
  rw [signFamilyMeasure, Measure.infinitePi_eq_pi, rademacherMeasure_eq_pi]

private theorem native_bool_sup (f : Bool → ℝ) : (⨆ b, f b) = max (f true) (f false) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · apply ciSup_le
    intro b
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (le_ciSup hb true) (le_ciSup hb false)

private theorem finite_sup_values (ω : Fin 2 → Bool) :
    seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair ω =
      if ω 0 = ω 1 then 3 / 2 else 1 / 2 := by
  cases h0 : ω 0 <;> cases h1 : ω 1 <;>
    norm_num [seriesShiftedSupOn, signSeriesOn_eq_sum, Fin.sum_univ_two,
      native_bool_sup, finite_pair, nativeFinTwoCoefficients, Pi.neg_apply, boolSign, h0, h1]

private theorem integral_finite_native (f : (Fin 2 → Bool) → ℝ) :
    (∫ ω, f ω ∂signFamilyMeasure (Fin 2)) = fintypeAvg f := by
  rw [finite_sign_law, integral_rad]
  simp only [fintypeAvg, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem finite_sup_mean :
    (∫ ω, seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair ω
      ∂signFamilyMeasure (Fin 2)) = 1 := by
  have hS : seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair =
      fun ω ↦ if ω 0 = ω 1 then (3 / 2 : ℝ) else 1 / 2 := funext finite_sup_values
  rw [integral_finite_native, hS]
  rw [fintypeAvg_fin_cons]
  simp only [Fin.cons_zero, Fin.cons_one]
  rw [fintypeAvg_fin_cons, fintypeAvg_fin_cons]
  norm_num [Fin.cons_zero, fintypeAvg_const]

private theorem finite_positive_tail :
    (signFamilyMeasure (Fin 2)).real {ω |
      (1 / 2 : ℝ) ≤ seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair ω -
        ∫ ω', seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair ω'
          ∂signFamilyMeasure (Fin 2)} = 1 / 2 := by
  rw [finite_sup_mean]
  have hset : {ω | (1 / 2 : ℝ) ≤
      seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair ω - 1} =
      {ω : Fin 2 → Bool | ω 0 = ω 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [finite_sup_values]
    split_ifs <;> norm_num [*]
  rw [hset, ← integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply 0)
    (measurable_pi_apply 1)), integral_finite_native]
  have hInd : ({ω : Fin 2 → Bool | ω 0 = ω 1}.indicator (1 : (Fin 2 → Bool) → ℝ)) =
      (fun ω ↦ if ω 0 = ω 1 then (1 : ℝ) else 0) := by
    funext ω
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
  rw [hInd]
  rw [fintypeAvg_fin_cons]
  simp only [Fin.cons_zero, Fin.cons_one]
  rw [fintypeAvg_fin_cons, fintypeAvg_fin_cons]
  norm_num [Fin.cons_zero, fintypeAvg_const]

private theorem finite_pair_mean :
    seriesSupMeanOn nativeFinTwoEmbedding
      {nativeFinTwoCoefficients, -nativeFinTwoCoefficients} = 1 := by
  classical
  have hF : ({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
      Finset (Fin 2 → ℝ)).Nonempty := by simp
  simp only [seriesSupMeanOn, hF, ↓reduceDIte]
  have heq : (fun ω ↦ ({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
      Finset (Fin 2 → ℝ)).sup' hF (fun t ↦ signSeriesOn nativeFinTwoEmbedding t ω)) =
      seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finite_pair := by
    funext ω
    simp [seriesShiftedSupOn, finite_pair, native_bool_sup]
  rw [heq]
  exact finite_sup_mean

/-- The native finite client has positive finite Bernoulli and Gaussian
functionals, using the finite-subset convention of Bednorz–Latała (2014),
pp. 1167–1169. Thus the same interface applies nontrivially to finite coordinates. -/
theorem native_finTwo_functionals :
    let T : Set (Fin 2 → ℝ) := {nativeFinTwoCoefficients, -nativeFinTwoCoefficients}
    0 < bernoulliBIndex T ∧ bernoulliBIndex T < ∞ ∧
      0 < gaussianGIndex T ∧ gaussianGIndex T < ∞ := by
  classical
  intro T
  have hT : ∀ t ∈ T, Summable fun i ↦ t i ^ 2 := fun _ _ ↦ (hasSum_fintype _).summable
  have hB : (1 : ℝ≥0∞) ≤ bernoulliBIndex T := by
    rw [bernoulliBIndex_eq_iSup_seriesSupMeanOn nativeFinTwoEmbedding hT]
    have hFT : (({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ⊆ T := by simp [T]
    have h := le_iSup₂_of_le (f := fun (F : Finset (Fin 2 → ℝ)) (_ : (F : Set _) ⊆ T) ↦
      ENNReal.ofReal (seriesSupMeanOn nativeFinTwoEmbedding F))
      {nativeFinTwoCoefficients, -nativeFinTwoCoefficients} hFT le_rfl
    simpa only [finite_pair_mean, ENNReal.ofReal_one] using h
  have hbpos : 0 < bernoulliBIndex T := zero_lt_one.trans_le hB
  have hbfin : bernoulliBIndex T < ∞ := by
    rw [bernoulliBIndex_eq_bernoulliB]
    have hTcoe : T = (({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) := by ext t; simp [T]
    rw [hTcoe, bernoulliB_coe_finset]
    exact ENNReal.ofReal_lt_top
  have hgfin : gaussianGIndex T < ∞ := by
    rw [gaussianGIndex_eq_gaussianG]
    exact gaussianG_lt_top (by simp [T])
  have hgpos : 0 < gaussianGIndex T := by
    by_contra h
    have hg : gaussianGIndex T = 0 := le_antisymm (not_lt.mp h) bot_le
    have hc := bernoulliB_le_sqrt_mul_gaussianG T
    rw [← bernoulliBIndex_eq_bernoulliB, ← gaussianGIndex_eq_gaussianG, hg, mul_zero] at hc
    exact (not_le_of_gt hbpos) hc
  exact ⟨hbpos, hbfin, hgpos, hgfin⟩

/-- The finite native Gaussian series is its actual nonzero linear form,
not a law supplied as a premise. Bednorz–Latała (2014), pp. 1167–1168. -/
theorem native_finTwo_gaussian (ω : Fin 2 → ℝ) :
    gaussSeriesOn nativeFinTwoEmbedding nativeFinTwoCoefficients ω = ω 0 + ω 1 / 2 := by
  rw [gaussSeriesOn_eq_sum]
  simp only [Fin.sum_univ_two, nativeFinTwoCoefficients, ite_true, one_mul]
  norm_num
  ring

/-- Empty coordinate sets give the zero Bernoulli and Gaussian series
pointwise in the unified convention of Bednorz–Latała (2014), pp. 1167–1168. -/
theorem native_empty_series (e : Empty ↪ ℕ) (t : Empty → ℝ)
    (ω : Empty → Bool) (g : Empty → ℝ) :
    signSeriesOn e t ω = 0 ∧ gaussSeriesOn e t g = 0 := by
  simp only [signSeriesOn_eq_sum, gaussSeriesOn_eq_sum, Finset.univ_eq_empty, Finset.sum_empty,
    and_self]

/-- A fully discharged finite-coordinate client of the native concentration
interface, with coefficients `(1,1/2)`, a holed encoding, proper sign and
Gaussian `L²`, mean `1`, and an actual positive centred tail of probability
`1/2`. Bednorz–Latała (2014), pp. 1167–1168 and Theorem 2.5, p. 1176. -/
theorem native_finTwo_concentration :
    let e := nativeFinTwoEmbedding
    let a : Bool → ℝ := fun _ ↦ 0
    let y := finite_pair
    (∀ b, Summable fun i ↦ y b i ^ 2) ∧
    (∀ b, ∑' i, y b i ^ 2 = (5 / 4 : ℝ)) ∧
    (∀ b, MemLp (signSeriesOn e (y b)) 2 (signFamilyMeasure (Fin 2))) ∧
    (∀ b, MemLp (gaussSeriesOn e (y b)) 2 (gaussFamilyMeasure (Fin 2))) ∧
    (∫ ω, seriesShiftedSupOn e a y ω ∂signFamilyMeasure (Fin 2)) = 1 ∧
    (signFamilyMeasure (Fin 2)).real {ω | (1 / 2 : ℝ) ≤ seriesShiftedSupOn e a y ω -
      ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure (Fin 2)} = 1 / 2 ∧
    ∀ l : ℝ,
      Integrable (fun ω ↦ exp (l * (seriesShiftedSupOn e a y ω -
        ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure (Fin 2))))
        (signFamilyMeasure (Fin 2)) ∧
      ∫ ω, exp (l * (seriesShiftedSupOn e a y ω -
        ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure (Fin 2)))
        ∂signFamilyMeasure (Fin 2) ≤ exp (4 * l ^ 2 * (Real.sqrt (5 / 4)) ^ 2) := by
  dsimp only
  have h2 : ∀ b, Summable fun i ↦ finite_pair b i ^ 2 := fun _ ↦ (hasSum_fintype _).summable
  have hσ : ∀ b, ∑' i, finite_pair b i ^ 2 ≤ (Real.sqrt (5 / 4)) ^ 2 := by
    intro b
    rw [finite_square_sum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hbdd : ∀ᵐ ω ∂signFamilyMeasure (Fin 2),
      BddAbove (Set.range fun b ↦ (0 : ℝ) + signSeriesOn nativeFinTwoEmbedding (finite_pair b) ω) :=
    ae_of_all _ fun _ ↦ (Set.finite_range _).bddAbove
  exact ⟨h2, finite_square_sum, fun b ↦ memLp_signSeriesOn _ (h2 b),
    (fun b ↦ memLp_gaussSeriesOn _ (h2 b)), finite_sup_mean, finite_positive_tail,
    fun l ↦ integral_exp_mul_seriesShiftedSupOn_sub_le _ _ _ hbdd h2 hσ l⟩

/-- A holed encoding of the integer coordinates used for the square-summable
harmonic series in Bednorz–Latała's (2014), p. 1168, setting. -/
def nativeIntEmbedding : ℤ ↪ ℕ :=
  ⟨fun i ↦ 2 * Equiv.intEquivNat i, fun i j h ↦ by
    change 2 * Equiv.intEquivNat i = 2 * Equiv.intEquivNat j at h
    exact Equiv.intEquivNat.injective (by omega)⟩

/-- The integer harmonic coefficient vector, in ℓ² but not ℓ¹, for
Bednorz–Latała (2014), pp. 1168–1169. -/
noncomputable def nativeIntCoefficients (i : ℤ) : ℝ := harmonicSeq (Equiv.intEquivNat i)

private noncomputable def integer_pair (b : Bool) : ℤ → ℝ :=
  if b then nativeIntCoefficients else -nativeIntCoefficients

private theorem integer_square_family :
    ∀ s ∈ ({nativeIntCoefficients, -nativeIntCoefficients} : Set (ℤ → ℝ)),
      Summable fun i ↦ s i ^ 2 :=
  bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.1

private def integer_firstTwo : Fin 2 ↪ ℤ :=
  ⟨fun i ↦ Equiv.intEquivNat.symm i.val,
    fun _ _ h ↦ Fin.ext (Equiv.intEquivNat.symm.injective h)⟩

private theorem integer_projection :
    restrictAlong integer_firstTwo ''
      ({nativeIntCoefficients, -nativeIntCoefficients} : Set (ℤ → ℝ)) =
        {nativeFinTwoCoefficients, -nativeFinTwoCoefficients} := by
  have ht : restrictAlong integer_firstTwo nativeIntCoefficients =
      nativeFinTwoCoefficients := by
    funext i
    change nativeIntCoefficients (Equiv.intEquivNat.symm i.val) = nativeFinTwoCoefficients i
    fin_cases i <;> norm_num [restrictAlong, integer_firstTwo, nativeIntCoefficients,
      nativeFinTwoCoefficients, harmonicSeq]
  have hn : restrictAlong integer_firstTwo (-nativeIntCoefficients) =
      -nativeFinTwoCoefficients := by
    funext i
    exact congrArg Neg.neg (congrFun ht i)
  rw [Set.image_pair, ht, hn]

/-- The holed harmonic example invokes the native finite-subset functionals
for both processes, and has genuinely positive Bernoulli and Gaussian widths.
The coefficients are outside ℓ¹. Bednorz–Latała (2014), pp. 1167–1169. -/
theorem native_int_harmonic_functionals :
    let e := nativeIntEmbedding
    let T : Set (ℤ → ℝ) := {nativeIntCoefficients, -nativeIntCoefficients}
    ¬ Summable nativeIntCoefficients ∧
    0 < bernoulliBIndex T ∧ 0 < gaussianGIndex T ∧
    bernoulliBIndex T = ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ T),
      ENNReal.ofReal (seriesSupMeanOn e F) ∧
    gaussianGIndex T = ⨆ (F : Finset (ℤ → ℝ)) (_ : (F : Set (ℤ → ℝ)) ⊆ T),
      ENNReal.ofReal (gaussSupMeanOn e F) := by
  dsimp only
  have hb : 0 < bernoulliB ({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
      Set (Fin 2 → ℝ)) := by
    rw [← bernoulliBIndex_eq_bernoulliB]
    exact native_finTwo_functionals.1
  have hg : 0 < gaussianG ({nativeFinTwoCoefficients, -nativeFinTwoCoefficients} :
      Set (Fin 2 → ℝ)) := by
    rw [← gaussianGIndex_eq_gaussianG]
    exact native_finTwo_functionals.2.2.1
  have hb' := bernoulliB_le_bernoulliBIndex integer_firstTwo
    ({nativeIntCoefficients, -nativeIntCoefficients} : Set (ℤ → ℝ))
  have hg' := gaussianG_le_gaussianGIndex integer_firstTwo
    ({nativeIntCoefficients, -nativeIntCoefficients} : Set (ℤ → ℝ))
  rw [integer_projection] at hb' hg'
  exact ⟨bernoulliBIndex_eq_iSup_seriesSupMeanAlong_int_harmonic.2.1,
    hb.trans_le hb', hg.trans_le hg',
    bernoulliBIndex_eq_iSup_seriesSupMeanOn _ integer_square_family,
    gaussianGIndex_eq_iSup_gaussSupMeanOn _ integer_square_family⟩

/-- A fully discharged infinite-coordinate client of the same native
Laplace interface. Harmonic coefficients lie outside ℓ¹; both actual native
series have proper `L²`, and the Bernoulli supremum has proper exponential
moments with the displayed bound. Bednorz–Latała (2014), pp. 1168–1169 and
Theorem 2.5, p. 1176; no claim of optimal constants is made. -/
theorem native_int_harmonic_concentration :
    let e := nativeIntEmbedding
    let a : Bool → ℝ := fun _ ↦ 0
    let y := integer_pair
    let σ := √(∑' i, nativeIntCoefficients i ^ 2)
    ¬ Summable nativeIntCoefficients ∧
    (∀ b, Summable fun i ↦ y b i ^ 2) ∧
    (∀ b, ∑' i, y b i ^ 2 ≤ σ ^ 2) ∧
    (∀ b, MemLp (signSeriesOn e (y b)) 2 (signFamilyMeasure ℤ)) ∧
    (∀ b, MemLp (gaussSeriesOn e (y b)) 2 (gaussFamilyMeasure ℤ)) ∧
    (∀ᵐ ω ∂signFamilyMeasure ℤ, ∀ b,
      signSeriesOn e (y b) ω = signSeriesAlong Equiv.intEquivNat.symm (y b) ω) ∧
    ∀ l : ℝ,
      Integrable (fun ω ↦ exp (l * (seriesShiftedSupOn e a y ω -
        ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure ℤ))) (signFamilyMeasure ℤ) ∧
      ∫ ω, exp (l * (seriesShiftedSupOn e a y ω -
        ∫ ω', seriesShiftedSupOn e a y ω' ∂signFamilyMeasure ℤ))
        ∂signFamilyMeasure ℤ ≤ exp (4 * l ^ 2 * σ ^ 2) := by
  dsimp only
  have hOld := seriesShiftedSupAlong_int_harmonic_laplace
  change ¬ Summable nativeIntCoefficients ∧
    (∀ b, Summable fun i ↦ integer_pair b i ^ 2) ∧
    (∀ b, ∑' i, integer_pair b i ^ 2 ≤ (√(∑' i, nativeIntCoefficients i ^ 2)) ^ 2) ∧ _ at hOld
  have h2 := hOld.2.1
  have hσ := hOld.2.2.1
  have hbdd : ∀ᵐ ω ∂signFamilyMeasure ℤ,
      BddAbove (Set.range fun b ↦ (0 : ℝ) + signSeriesOn nativeIntEmbedding (integer_pair b) ω) :=
    ae_of_all _ fun _ ↦ (Set.finite_range _).bddAbove
  refine ⟨hOld.1, h2, hσ, (fun b ↦ memLp_signSeriesOn _ (h2 b)),
    (fun b ↦ memLp_gaussSeriesOn _ (h2 b)), ?_, ?_⟩
  · exact ae_all_iff.mpr fun b ↦ ae_signSeriesOn_eq_along _ _ (h2 b)
  · exact fun l ↦ integral_exp_mul_seriesShiftedSupOn_sub_le _ _ _ hbdd h2 hσ l

end EmpiricalProcess.BednorzLatala
