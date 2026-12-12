/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.BednorzLatalaEssentialSupremum
import EmpiricalProcess.Literature.BednorzLatalaNativeExamples
import Mathlib.Analysis.Real.Cardinality

/-!
# A negative, nonattaining essential supremum with uncountably many coefficients

The parameter runs through `(-1,1)`, with distinct coefficient vectors
`u*(1,1/2,0,...)`, shift `-2`, and an actual infinite product sample law.
A fixed holed coordinate encoding is used. The essential supremum is
`-2+|ε₀+ε₁/2|`, which is negative and is attained by no parameter.

This is a client of the locally derived essential-supremum extension of
Bednorz and Latała (2014), Ann. Math. 180, Theorem 2.5, p. 1176.
Uniform pointwise scalar identities are proved from finite active support
for this model; they are not asserted for general uncountable series families.
-/

namespace EmpiricalProcess.BednorzLatala

open Real Finset Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

private def firstTwo : Fin 2 ↪ ℕ := ⟨Fin.val, fun _ _ h ↦ Fin.ext h⟩

/-- A holed coordinate encoding for the uncountable-family client of the
essential-supremum extension of Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
def essentialHoleEmbedding : ℕ ↪ ℕ :=
  ⟨fun n ↦ 2 * n + 1, fun i j h ↦ by
    change 2 * i + 1 = 2 * j + 1 at h
    omega⟩

/-- The uncountable family `u*(1,1/2,0,...)`, `-1<u<1`, on a native infinite
coordinate space. This gives a concrete client of the essential-supremum form
of Bednorz–Latała (2014), pp. 1168 and 1176. -/
noncomputable def essentialCoefficients (u : Set.Ioo (-1 : ℝ) 1) : ℕ → ℝ :=
  seriesZeroPad firstTwo (fun i ↦ (u : ℝ) * nativeFinTwoCoefficients i)

private noncomputable def signValue (ω : ℕ → Bool) : ℝ := boolSign (ω 0) + boolSign (ω 1) / 2

/-- The explicit negative candidate `-2+|ε₀+ε₁/2|` on the actual infinite
sign product law, for the essential-supremum extension of Bednorz–Latała
(2014), Theorem 2.5, p. 1176. -/
noncomputable def essentialNegativeSup (ω : ℕ → Bool) : ℝ := -2 + |signValue ω|

private theorem native_comp_pad (e : ℕ ↪ ℕ) (t : Fin 2 → ℝ) (ω : ℕ → Bool) :
    signSeriesOn e (seriesZeroPad firstTwo t) ω =
      signSeriesOn (firstTwo.trans e) t (ω ∘ firstTwo) := by
  have hpad : seriesZeroPad e (seriesZeroPad firstTwo t) =
      seriesZeroPad (firstTwo.trans e) t := by
    change Function.extend e (Function.extend firstTwo t 0) 0 =
      Function.extend (e ∘ firstTwo) t 0
    exact (firstTwo.injective.extend_comp e.injective t 0).symm
  have heval : (Function.extend e ω (fun _ ↦ false)) ∘ (firstTwo.trans e) =
      ω ∘ firstTwo := by
    funext i
    change Function.extend e ω (fun _ ↦ false) (e (firstTwo i)) = ω (firstTwo i)
    exact e.injective.extend_apply _ _ _
  calc
    _ = signSeries (seriesZeroPad e (seriesZeroPad firstTwo t))
        (Function.extend e ω (fun _ ↦ false)) := rfl
    _ = signSeries (seriesZeroPad (firstTwo.trans e) t)
        (Function.extend e ω (fun _ ↦ false)) := by rw [hpad]
    _ = signSeriesOn (firstTwo.trans e) t
        ((Function.extend e ω (fun _ ↦ false)) ∘ (firstTwo.trans e)) :=
      (signSeriesOn_restrict _ _ _).symm
    _ = _ := by rw [heval]

private theorem essential_series_formula (u : Set.Ioo (-1 : ℝ) 1) (ω : ℕ → Bool) :
    signSeriesOn essentialHoleEmbedding (essentialCoefficients u) ω = (u : ℝ) * signValue ω := by
  rw [essentialCoefficients, native_comp_pad, signSeriesOn_eq_sum]
  change (∑ i : Fin 2, ((u : ℝ) * nativeFinTwoCoefficients i) * boolSign (ω i.val)) = _
  norm_num [Fin.sum_univ_two, nativeFinTwoCoefficients, signValue]
  ring

private theorem essential_coeff_zero (u : Set.Ioo (-1 : ℝ) 1) :
    essentialCoefficients u 0 = (u : ℝ) := by
  change Function.extend firstTwo (fun i ↦ (u : ℝ) * nativeFinTwoCoefficients i) 0
    (firstTwo 0) = _
  rw [firstTwo.injective.extend_apply]
  norm_num [nativeFinTwoCoefficients]

/-- The concrete coefficient family is genuinely uncountable and has no
duplicate labels. Bednorz–Latała (2014), pp. 1168 and 1176, permits arbitrary
coefficient sets; this example invokes the essential-supremum formulation. -/
theorem essentialCoefficients_uncountable :
    Function.Injective essentialCoefficients ∧ ¬ (Set.range essentialCoefficients).Countable := by
  have hinj : Function.Injective essentialCoefficients := by
    intro u v huv
    apply Subtype.ext
    have h := congrFun huv 0
    simpa only [essential_coeff_zero] using h
  refine ⟨hinj, fun hcount ↦ ?_⟩
  have : Countable (Set.range essentialCoefficients) := hcount.to_subtype
  have hmap : Function.Injective (fun u : Set.Ioo (-1 : ℝ) 1 ↦
      (⟨essentialCoefficients u, ⟨u, rfl⟩⟩ : Set.range essentialCoefficients)) := by
    intro u v h
    exact hinj (congrArg Subtype.val h)
  have hτ : Countable (Set.Ioo (-1 : ℝ) 1) := hmap.countable
  have hset : (Set.Ioo (-1 : ℝ) 1).Countable := Set.countable_coe_iff.1 hτ
  have h := Cardinal.Real.Ioo_countable_iff.1 hset
  norm_num at h

private theorem measurable_signValue : Measurable signValue := by
  have h0 : Measurable (fun ω : ℕ → Bool ↦ boolSign (ω 0)) :=
    (measurable_of_countable boolSign).comp (measurable_pi_apply (0 : ℕ))
  have h1 : Measurable (fun ω : ℕ → Bool ↦ boolSign (ω 1)) :=
    (measurable_of_countable boolSign).comp (measurable_pi_apply (1 : ℕ))
  exact h0.add (h1.div_const 2)

private theorem measurable_negativeSup : Measurable essentialNegativeSup := by
  have ha : Measurable (fun ω : ℕ → Bool ↦ |signValue ω|) := by
    simpa only [Real.norm_eq_abs] using measurable_signValue.norm
  exact measurable_const.add ha

private theorem signValue_bounds (ω : ℕ → Bool) :
    signValue ω ≠ 0 ∧ |signValue ω| ≤ (3 / 2 : ℝ) := by
  cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [signValue, boolSign, h0, h1]

private theorem model_upper (u : Set.Ioo (-1 : ℝ) 1) (ω : ℕ → Bool) :
    -2 + signSeriesOn essentialHoleEmbedding (essentialCoefficients u) ω ≤
      essentialNegativeSup ω := by
  rw [essential_series_formula]
  change -2 + (u : ℝ) * signValue ω ≤ -2 + |signValue ω|
  have h : (u : ℝ) * signValue ω ≤ |signValue ω| := calc
    (u : ℝ) * signValue ω ≤ |(u : ℝ) * signValue ω| := le_abs_self _
    _ = |(u : ℝ)| * |signValue ω| := abs_mul _ _
    _ ≤ 1 * |signValue ω| :=
      mul_le_mul_of_nonneg_right (abs_lt.2 u.2).le (abs_nonneg _)
    _ = _ := one_mul _
  linarith

private noncomputable def edgeValue (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem edgeValue_bounds (n : ℕ) : 0 < edgeValue n ∧ edgeValue n < 1 := by
  have hd : 0 < (n : ℝ) + 2 := by positivity
  have hp : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.2 hd
  have hl : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hd).2 (by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  dsimp only [edgeValue]
  constructor <;> linarith

private noncomputable def edgeParam (b : Bool) (n : ℕ) : Set.Ioo (-1 : ℝ) 1 :=
  ⟨if b then edgeValue n else -edgeValue n, by
    have h := edgeValue_bounds n
    cases b
    · change -1 < -edgeValue n ∧ -edgeValue n < 1
      constructor <;> linarith
    · change -1 < edgeValue n ∧ edgeValue n < 1
      constructor <;> linarith⟩

private theorem tendsto_edgeValue : Tendsto edgeValue atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hi := tendsto_inv_atTop_zero.comp hn
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [one_div, sub_zero, Function.comp_def] using h

/-- The negative, unattained candidate is the essential least upper bound
of the actual uncountable native family. Leastness uses TWO FIXED countable
endpoint-approaching sequences, never a sample-dependent parameter inside
separate AE hypotheses. This is a client of the essential-order extension of
Bednorz–Latała (2014), Theorem 2.5, p. 1176. -/
theorem essentialNegativeSup_isAEEssSup :
    IsAEEssSup (signFamilyMeasure ℕ)
      (fun u : Set.Ioo (-1 : ℝ) 1 ↦ fun ω ↦
        -2 + signSeriesOn essentialHoleEmbedding (essentialCoefficients u) ω)
      essentialNegativeSup := by
  constructor
  · exact fun u ↦ ae_of_all _ (model_upper u)
  · intro W hW
    have hb : ∀ p : Bool × ℕ, ∀ᵐ ω ∂signFamilyMeasure ℕ,
        -2 + (edgeParam p.1 p.2 : ℝ) * signValue ω ≤ W ω := by
      intro p
      filter_upwards [hW (edgeParam p.1 p.2)] with ω hω
      simpa only [essential_series_formula] using hω
    filter_upwards [ae_all_iff.mpr hb] with ω hω
    have hp : -2 + signValue ω ≤ W ω := by
      have hl : Tendsto (fun n ↦ -2 + edgeValue n * signValue ω) atTop
          (𝓝 (-2 + signValue ω)) := by
        simpa only [one_mul] using (tendsto_const_nhds (x := (-2 : ℝ))).add
          (tendsto_edgeValue.mul_const (signValue ω))
      apply le_of_tendsto' hl
      intro n
      simpa [edgeParam] using hω (true, n)
    have hn : -2 - signValue ω ≤ W ω := by
      have hl : Tendsto (fun n ↦ -2 + (-edgeValue n) * signValue ω) atTop
          (𝓝 (-2 - signValue ω)) := by
        simpa only [neg_one_mul, sub_eq_add_neg] using (tendsto_const_nhds (x := (-2 : ℝ))).add
          (tendsto_edgeValue.neg.mul_const (signValue ω))
      apply le_of_tendsto' hl
      intro n
      simpa [edgeParam] using hω (false, n)
    have ha : |signValue ω| ≤ W ω + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    dsimp only [essentialNegativeSup]
    linarith

/-- All parameters lie strictly below the negative supremum in this
nondegenerate uncountable model. Finite active support proves the pointwise
formula uniformly; no general uncountable common-event claim is used.
Bednorz–Latała (2014), Theorem 2.5, p. 1176, essential-supremum extension. -/
theorem essentialNegativeSup_unattained :
    (∀ ω : ℕ → Bool, essentialNegativeSup ω < 0) ∧
    ∀ (u : Set.Ioo (-1 : ℝ) 1) (ω : ℕ → Bool),
      -2 + signSeriesOn essentialHoleEmbedding (essentialCoefficients u) ω <
        essentialNegativeSup ω := by
  constructor
  · intro ω
    have h := (signValue_bounds ω).2
    dsimp only [essentialNegativeSup]
    linarith
  · intro u ω
    rw [essential_series_formula]
    change -2 + (u : ℝ) * signValue ω < -2 + |signValue ω|
    have h : (u : ℝ) * signValue ω < |signValue ω| := calc
      (u : ℝ) * signValue ω ≤ |(u : ℝ) * signValue ω| := le_abs_self _
      _ = |(u : ℝ)| * |signValue ω| := abs_mul _ _
      _ < 1 * |signValue ω| :=
        mul_lt_mul_of_pos_right (abs_lt.2 u.2) (abs_pos.2 (signValue_bounds ω).1)
      _ = _ := one_mul _
    linarith

private theorem model_summable (u : Set.Ioo (-1 : ℝ) 1) :
    Summable fun i ↦ essentialCoefficients u i ^ 2 :=
  (summable_seriesZeroPad_sq firstTwo _).2 (hasSum_fintype _).summable

private theorem model_square_radius (u : Set.Ioo (-1 : ℝ) 1) :
    (∑' i, essentialCoefficients u i ^ 2) ≤ (Real.sqrt (5 / 4)) ^ 2 := by
  rw [essentialCoefficients, tsum_seriesZeroPad_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hul : -1 < (u : ℝ) := u.2.1
  have hur : (u : ℝ) < 1 := u.2.2
  have hs : (u : ℝ) ^ 2 ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1 - (u : ℝ) by linarith)
      (show 0 ≤ (u : ℝ) + 1 by linarith)
    nlinarith
  simp only [tsum_fintype, Fin.sum_univ_two]
  norm_num [nativeFinTwoCoefficients]
  nlinarith

private theorem model_envelope : ∀ u : Set.Ioo (-1 : ℝ) 1,
    (fun ω ↦ -2 + signSeriesOn essentialHoleEmbedding (essentialCoefficients u) ω)
      ≤ᵐ[signFamilyMeasure ℕ] (fun _ ↦ (-1 / 2 : ℝ)) := by
  intro u
  apply ae_of_all
  intro ω
  have h := (signValue_bounds ω).2
  have hu := model_upper u ω
  dsimp only [essentialNegativeSup] at hu
  linarith

private noncomputable def finitePair (b : Bool) : Fin 2 → ℝ :=
  if b then nativeFinTwoCoefficients else -nativeFinTwoCoefficients

private noncomputable def finiteAbs (ω : Fin 2 → Bool) : ℝ :=
  |boolSign (ω 0) + boolSign (ω 1) / 2|

private theorem boolSup (f : Bool → ℝ) : (⨆ b, f b) = max (f true) (f false) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · apply ciSup_le
    intro b
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (le_ciSup hb true) (le_ciSup hb false)

private theorem finiteSup_formula (ω : Fin 2 → Bool) :
    seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair ω = finiteAbs ω := by
  cases h0 : ω 0 <;> cases h1 : ω 1 <;>
    norm_num [seriesShiftedSupOn, boolSup, signSeriesOn_eq_sum, Fin.sum_univ_two,
      finitePair, nativeFinTwoCoefficients, Pi.neg_apply, finiteAbs, boolSign, h0, h1]

private theorem finiteAbs_mean : (∫ ω, finiteAbs ω ∂signFamilyMeasure (Fin 2)) = 1 := by
  have h := native_finTwo_concentration.2.2.2.2.1
  change (∫ ω, seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair ω
    ∂signFamilyMeasure (Fin 2)) = 1 at h
  rw [show seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair =
    finiteAbs from funext finiteSup_formula] at h
  exact h

private theorem finiteAbs_tail :
    (signFamilyMeasure (Fin 2)).real {ω | (1 / 2 : ℝ) ≤ finiteAbs ω - 1} = 1 / 2 := by
  have h := native_finTwo_concentration.2.2.2.2.2.1
  change (signFamilyMeasure (Fin 2)).real {ω | (1 / 2 : ℝ) ≤
    seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair ω -
      ∫ ω', seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair ω'
        ∂signFamilyMeasure (Fin 2)} = 1 / 2 at h
  rw [show seriesShiftedSupOn nativeFinTwoEmbedding (fun _ : Bool ↦ 0) finitePair =
    finiteAbs from funext finiteSup_formula, finiteAbs_mean] at h
  exact h

private theorem firstTwo_preserving :
    MeasurePreserving (fun ω : ℕ → Bool ↦ ω ∘ firstTwo) (signFamilyMeasure ℕ)
      (signFamilyMeasure (Fin 2)) :=
  measurePreserving_restrict_sign firstTwo

private theorem integrable_abs_signValue :
    Integrable (fun ω ↦ |signValue ω|) (signFamilyMeasure ℕ) := by
  have h := firstTwo_preserving.integrable_comp_of_integrable
    (show Integrable finiteAbs (signFamilyMeasure (Fin 2)) from Integrable.of_finite)
  exact h

private theorem integral_abs_signValue :
    (∫ ω, |signValue ω| ∂signFamilyMeasure ℕ) = 1 := by
  have h := integral_map (μ := signFamilyMeasure ℕ)
    firstTwo_preserving.measurable.aemeasurable
    (measurable_of_countable finiteAbs).aestronglyMeasurable
  rw [firstTwo_preserving.map_eq] at h
  change (∫ ω, finiteAbs ω ∂signFamilyMeasure (Fin 2)) =
    (∫ ω, |signValue ω| ∂signFamilyMeasure ℕ) at h
  exact h.symm.trans finiteAbs_mean

/-- The actual negative essential supremum has mean `-1`, derived under
the infinite native product law by its genuine two-coordinate restriction.
This calibrates the uncountable-family extension of Bednorz–Latała (2014),
Theorem 2.5, p. 1176; no desired mean or law is supplied as a premise. -/
theorem essentialNegativeSup_mean :
    (∫ ω, essentialNegativeSup ω ∂signFamilyMeasure ℕ) = -1 := by
  change (∫ ω, -2 + |signValue ω| ∂signFamilyMeasure ℕ) = -1
  rw [integral_add (integrable_const _) integrable_abs_signValue, integral_abs_signValue]
  norm_num

/-- The actual centred upper tail at threshold `1/2` has probability `1/2`.
The infinite product-law restriction is proved; a dummy reverse lift is not
used. Bednorz–Latała (2014), Theorem 2.5, p. 1176, essential-supremum client. -/
theorem essentialNegativeSup_positive_tail :
    (signFamilyMeasure ℕ).real {ω | (1 / 2 : ℝ) ≤ essentialNegativeSup ω -
      ∫ ω', essentialNegativeSup ω' ∂signFamilyMeasure ℕ} = 1 / 2 := by
  rw [essentialNegativeSup_mean]
  let A : Set (Fin 2 → Bool) := {ω | (1 / 2 : ℝ) ≤ finiteAbs ω - 1}
  have hset : {ω | (1 / 2 : ℝ) ≤ essentialNegativeSup ω - (-1)} =
      (fun ω : ℕ → Bool ↦ ω ∘ firstTwo) ⁻¹' A := by
    ext ω
    change (1 / 2 : ℝ) ≤ (-2 + |signValue ω|) - (-1) ↔ 1 / 2 ≤ |signValue ω| - 1
    constructor <;> intro h <;> linarith
  rw [hset]
  have hm : MeasurableSet A := measurableSet_le measurable_const
    ((measurable_of_countable finiteAbs).sub measurable_const)
  have hp := congrArg (fun ν : Measure (Fin 2 → Bool) ↦ ν.real A) firstTwo_preserving.map_eq
  have heq : (signFamilyMeasure ℕ).real ((fun ω : ℕ → Bool ↦ ω ∘ firstTwo) ⁻¹' A) =
      (signFamilyMeasure (Fin 2)).real A := by
    simpa only [measureReal_def, Measure.map_apply firstTwo_preserving.measurable hm] using hp
  exact heq.trans finiteAbs_tail

private theorem model_median_upper :
    (signFamilyMeasure ℕ).real {ω | (-1 : ℝ) ≤ essentialNegativeSup ω} = 1 / 2 := by
  have hset : {ω | (-1 : ℝ) ≤ essentialNegativeSup ω} =
      {ω | (1 / 2 : ℝ) ≤ essentialNegativeSup ω -
        ∫ ω', essentialNegativeSup ω' ∂signFamilyMeasure ℕ} := by
    rw [essentialNegativeSup_mean]
    ext ω
    cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      norm_num [essentialNegativeSup, signValue, boolSign, h0, h1]
  rw [hset]
  exact essentialNegativeSup_positive_tail

private theorem model_median_lower :
    (signFamilyMeasure ℕ).real {ω | essentialNegativeSup ω ≤ (-1 : ℝ)} = 1 / 2 := by
  have hset : {ω | essentialNegativeSup ω ≤ (-1 : ℝ)} =
      {ω | (-1 : ℝ) ≤ essentialNegativeSup ω}ᶜ := by
    ext ω
    cases h0 : ω 0 <;> cases h1 : ω 1 <;>
      norm_num [essentialNegativeSup, signValue, boolSign, h0, h1]
  rw [hset, measureReal_compl (measurableSet_le measurable_const measurable_negativeSup),
    probReal_univ, model_median_upper]
  norm_num

/-- A fully discharged client of the NEW arbitrary-family essential-supremum
consumer. The index is `(-1,1)`, all coefficient vectors are distinct, the
infinite native sign law and a holed encoding are actual, and the negative
supremum is unattained. Proper exponential moments, mean and median tails
are derived from structural envelope `-1/2` and square radius `sqrt(5/4)`.
This is a local essential-supremum extension of Bednorz–Latała (2014),
Theorem 2.5, p. 1176; no optimality or general pointwise-supremum claim is made. -/
theorem essentialNegativeSup_concentration :
    Integrable essentialNegativeSup (signFamilyMeasure ℕ) ∧
    (∀ l : ℝ,
      Integrable (fun ω ↦ exp (l * (essentialNegativeSup ω -
        ∫ ω', essentialNegativeSup ω' ∂signFamilyMeasure ℕ))) (signFamilyMeasure ℕ) ∧
      ∫ ω, exp (l * (essentialNegativeSup ω -
        ∫ ω', essentialNegativeSup ω' ∂signFamilyMeasure ℕ)) ∂signFamilyMeasure ℕ ≤
          exp (4 * l ^ 2 * (Real.sqrt (5 / 4)) ^ 2)) ∧
    (∀ u : ℝ, 0 ≤ u → (signFamilyMeasure ℕ).real
      {ω | u ≤ essentialNegativeSup ω - ∫ ω', essentialNegativeSup ω' ∂signFamilyMeasure ℕ} ≤
        exp (-u ^ 2 / (16 * (Real.sqrt (5 / 4)) ^ 2))) ∧
    (∀ u : ℝ, 0 ≤ u → (signFamilyMeasure ℕ).real {ω | u ≤ |essentialNegativeSup ω - (-1)|} ≤
      4 * exp (-u ^ 2 / (16 * (Real.sqrt (5 / 4)) ^ 2))) := by
  let t0 : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hs : 0 < Real.sqrt (5 / 4) := Real.sqrt_pos.2 (by norm_num)
  exact ⟨integrable_seriesEssentialSupOn essentialHoleEmbedding (fun _ ↦ -2)
      essentialCoefficients t0 (fun _ ↦ -1 / 2) measurable_const model_envelope
      model_summable model_square_radius essentialNegativeSup essentialNegativeSup_isAEEssSup,
    (fun l ↦ integral_exp_mul_seriesEssentialSupOn_sub_le essentialHoleEmbedding (fun _ ↦ -2)
      essentialCoefficients t0 (fun _ ↦ -1 / 2) measurable_const model_envelope
      model_summable model_square_radius essentialNegativeSup essentialNegativeSup_isAEEssSup l),
    (fun u hu ↦ measureReal_seriesEssentialSupOn_sub_ge_le essentialHoleEmbedding (fun _ ↦ -2)
      essentialCoefficients t0 (fun _ ↦ -1 / 2) measurable_const model_envelope hs hu
      model_summable model_square_radius essentialNegativeSup essentialNegativeSup_isAEEssSup),
    (fun u hu ↦ measureReal_abs_seriesEssentialSupOn_sub_median_le essentialHoleEmbedding
      (fun _ ↦ -2) essentialCoefficients t0 (fun _ ↦ -1 / 2) measurable_const model_envelope hs hu
      model_summable model_square_radius essentialNegativeSup essentialNegativeSup_isAEEssSup
      model_median_upper.ge model_median_lower.ge)⟩

end EmpiricalProcess.BednorzLatala
