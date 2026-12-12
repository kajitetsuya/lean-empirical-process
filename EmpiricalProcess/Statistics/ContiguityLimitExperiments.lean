/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ContiguityProblems

/-!
# Contiguity and limit experiments: Problem 3.11.1

van der Vaart and Wellner (2023), §3.11, Problems and Complements 1 (p. 558), in the encoding
of `EmpiricalProcess.Statistics.Contiguity` (nets as filters `l`, subnets as filters `l' ≤ l`,
`likelihoodRatio Q P` for `dQ/dP`).

## Main results

* `exists_pair_weakConv_likelihoodRatio_of_ultrafilter` and
  `exists_subnet_pair_weakConv_likelihoodRatio` (**Problem 3.11.1, first assertion**): for nets of
  probability measures `Pα, Qα` there are a subnet and probability measures `P, Q` on `ℝ` with
  `dQα/dPα ⇝ dQ/dP` under `Pα` and `dPα/dQα ⇝ dP/dQ` under `Qα` along the subnet (the laws of
  the limits computed under `P` and `Q`). Every ultrafilter `U ≤ l` is such a subnet.
* `exists_subseq_pair_weakConv_likelihoodRatio`: the same for sequences, along a subsequence.
* `contiguous_iff_forall_pair_absolutelyContinuous` (**Problem 3.11.1, second assertion**, the
  book's form): `Qα ◁ Pα` iff `Q ≪ P` for every subnet and every pair `(P, Q)` with both limits
  as above.
* `contiguous_atTop_iff_forall_subseq_pair_absolutelyContinuous`: the sequential form of the
  second assertion, with subsequences in place of subnets.

## Construction

As in the book's hint, with `Sα = Pα + Qα` and `Wα = dPα/dSα ∈ [0, 1]`: a weak limit point `ν`
of the laws of `Wα` under the probability measures `Sα/2` (the book uses `Sα`, of mass `2`)
gives `P = 2w·ν(dw)` and `Q = 2(1 − w)·ν(dw)`. The book's continuous mapping step in `[0, ∞]` is
replaced by an identity: for bounded continuous `f`,
`E_{Pα} f(dQα/dPα) = ∫ G_f(Wα) d(Sα/2)` with the bounded continuous function
`G_f(w) = 2w f((1 − w)/w)` on `[0, 1]` (extended by clamping; `G_f(0) = 0`, continuous because
`f` is bounded), and the same identity holds for the limit pair with `ν` in place of the law of
`Wα` (`integral_comp_likelihoodRatio_eq_integral_ratioTest`,
`integral_comp_likelihoodRatio_withDensity`).

## Deviations

* The limit pair lives on `ℝ` (concentrated on `[0, 1]` in the book); on `ℝ` it is the pair
  `(ν.withDensity (2 ratioClamp), ν.withDensity (2 (1 − ratioClamp)))` for a probability `ν`.
* In the second assertion the pairs in the "if" half range over probability measures on `ℝ`
  only, which makes that half stronger than the book's; the "only if" half holds for pairs on any
  measurable space and needs only the convergence under `Pα`
  (`Contiguous.absolutelyContinuous_of_weakConv`).
* Subnets are nontrivial filters `l' ≤ l` (the trivial filter makes every convergence vacuous).
* The sequential second assertion is proved directly (a subsequence along which contiguity fails
  is refined to one along which both likelihood ratios converge); the library does not use the
  subsequence forms of Theorem 3.11.5 (ii)–(iv).
* Non-vacuity: `example`s below give the limit pair for a constant net and the second assertion
  for the non-contiguous Bernoulli sequence of Problem 3.11.2.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The clamp to `[0, 1]` and the test functions `G_f` -/

section Clamp

/-- The clamp `w ↦ max 0 (min w 1)` of a real number to `[0, 1]`. -/
noncomputable def ratioClamp (w : ℝ) : ℝ := max 0 (min w 1)

theorem ratioClamp_nonneg (w : ℝ) : 0 ≤ ratioClamp w := le_max_left _ _

theorem ratioClamp_le_one (w : ℝ) : ratioClamp w ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem ratioClamp_of_mem {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : ratioClamp w = w := by
  simp [ratioClamp, h0, h1]

theorem ratioClamp_one_sub (w : ℝ) : ratioClamp (1 - w) = 1 - ratioClamp w := by
  unfold ratioClamp
  rcases le_total w 0 with h | h
  · rw [min_eq_right (by linarith : (1 : ℝ) ≤ 1 - w), max_eq_right zero_le_one,
      max_eq_left (le_trans (min_le_left _ _) h)]
    ring
  · rcases le_total w 1 with h' | h'
    · rw [min_eq_left (by linarith : 1 - w ≤ 1), max_eq_right (by linarith),
        min_eq_left h', max_eq_right h]
    · rw [min_eq_left (by linarith : 1 - w ≤ 1), max_eq_left (by linarith),
        min_eq_right h', max_eq_right zero_le_one]
      ring

theorem continuous_ratioClamp : Continuous ratioClamp :=
  continuous_const.max (continuous_id.min continuous_const)

theorem measurable_ratioClamp : Measurable ratioClamp := continuous_ratioClamp.measurable

/-- The function `G_f(w) = 2c f((1 − c)/c)`, `c = ratioClamp w`, as a real function. -/
noncomputable def ratioTestFun (f : ℝ →ᵇ ℝ) (w : ℝ) : ℝ :=
  2 * ratioClamp w * f ((1 - ratioClamp w) / ratioClamp w)

theorem abs_ratioTestFun_le (f : ℝ →ᵇ ℝ) (w : ℝ) :
    |ratioTestFun f w| ≤ 2 * ratioClamp w * ‖f‖ := by
  rw [ratioTestFun, abs_mul, abs_of_nonneg (by positivity [ratioClamp_nonneg w])]
  have := ratioClamp_nonneg w
  gcongr
  exact (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm _)

theorem continuous_ratioTestFun (f : ℝ →ᵇ ℝ) : Continuous (ratioTestFun f) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases (ratioClamp_nonneg w).lt_or_eq with hpos | hzero
  · exact ((continuous_const.mul continuous_ratioClamp).continuousAt).mul
      (f.continuous.continuousAt.comp ((continuous_const.sub continuous_ratioClamp).continuousAt.div
        continuous_ratioClamp.continuousAt hpos.ne'))
  · have hw : ratioTestFun f w = 0 := by simp [ratioTestFun, ← hzero]
    rw [ContinuousAt, hw]
    refine squeeze_zero_norm (fun v => (Real.norm_eq_abs _).symm ▸ abs_ratioTestFun_le f v) ?_
    have h := ((continuous_const.mul continuous_ratioClamp).mul continuous_const).tendsto w
      (f := fun v => 2 * ratioClamp v * ‖f‖)
    simpa [← hzero] using h

/-- **The test function `G_f`** of Problem 3.11.1: `G_f(w) = 2w f((1 − w)/w)` on `(0, 1]`,
`G_f(0) = 0`, extended to `ℝ` through `ratioClamp`; bounded by `2‖f‖` and continuous since `f`
is bounded. -/
noncomputable def ratioTest (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨ratioTestFun f, continuous_ratioTestFun f⟩ (4 * ‖f‖)
    fun v w => by
      have h1 := abs_ratioTestFun_le f v
      have h2 := abs_ratioTestFun_le f w
      have := ratioClamp_le_one v
      have := ratioClamp_le_one w
      have := ratioClamp_nonneg v
      have := ratioClamp_nonneg w
      have hf := norm_nonneg f
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      refine (abs_sub _ _).trans ?_
      nlinarith

theorem ratioTest_apply (f : ℝ →ᵇ ℝ) (w : ℝ) :
    ratioTest f w = 2 * ratioClamp w * f ((1 - ratioClamp w) / ratioClamp w) := rfl

/-- `G_f` composed with `w ↦ 1 − w`, the test function for the reverse likelihood ratio. -/
noncomputable def ratioTestRev (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  (ratioTest f).compContinuous ⟨fun w => 1 - w, continuous_const.sub continuous_id⟩

theorem ratioTestRev_apply (f : ℝ →ᵇ ℝ) (w : ℝ) : ratioTestRev f w = ratioTest f (1 - w) := rfl

end Clamp

/-! ### The likelihood ratio through the mixture weight -/

section Mixture

variable {α : Type*} [MeasurableSpace α]

/-- The mixture weight `W = dP/d(P + Q)`, as a real map. -/
noncomputable def mixtureWeight (P Q : Measure α) (ω : α) : ℝ :=
  (P.rnDeriv (P + Q) ω).toReal

theorem measurable_mixtureWeight (P Q : Measure α) : Measurable (mixtureWeight P Q) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

variable (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- `dP/d(P + Q) + dQ/d(P + Q) = 1`, `(P + Q)`-almost everywhere. -/
theorem rnDeriv_add_rnDeriv_add_eq_one :
    ∀ᵐ ω ∂(P + Q), P.rnDeriv (P + Q) ω + Q.rnDeriv (P + Q) ω = 1 := by
  filter_upwards [Measure.rnDeriv_add' P Q (P + Q), Measure.rnDeriv_self (P + Q)] with ω h1 h2
  rw [← Pi.add_apply, ← h1, h2]

theorem rnDeriv_add_le_one : ∀ᵐ ω ∂(P + Q), P.rnDeriv (P + Q) ω ≤ 1 := by
  filter_upwards [rnDeriv_add_rnDeriv_add_eq_one P Q] with ω h
  rw [← h]; exact le_self_add

theorem mixtureWeight_mem_Icc : ∀ᵐ ω ∂(P + Q), mixtureWeight P Q ω ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [rnDeriv_add_le_one P Q] with ω h
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)⟩

/-- `dQ/d(Q + P) = 1 − dP/d(P + Q)`, `(P + Q)`-almost everywhere. -/
theorem mixtureWeight_swap_ae_eq :
    ∀ᵐ ω ∂(P + Q), mixtureWeight Q P ω = 1 - mixtureWeight P Q ω := by
  filter_upwards [rnDeriv_add_rnDeriv_add_eq_one P Q, rnDeriv_add_le_one P Q] with ω h hle
  have hq : Q.rnDeriv (P + Q) ω = 1 - P.rnDeriv (P + Q) ω :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle) (by rw [add_comm, h])
  rw [mixtureWeight, mixtureWeight, add_comm Q P, hq, ENNReal.toReal_sub_of_le hle
    ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **The likelihood ratio through the mixture weight**: `dQ/dP = (1 − W)/W`, `P`-almost
everywhere, with `W = dP/d(P + Q)`. -/
theorem likelihoodRatio_ae_eq_mixtureWeight :
    ∀ᵐ ω ∂P, likelihoodRatio Q P ω = (1 - mixtureWeight P Q ω) / mixtureWeight P Q ω := by
  have hPS : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right _
  have hQS : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' _
  filter_upwards [Measure.rnDeriv_eq_div hQS hPS, hPS (rnDeriv_add_rnDeriv_add_eq_one P Q),
    hPS (rnDeriv_add_le_one P Q)] with ω hdiv hsum hle
  have hq : Q.rnDeriv (P + Q) ω = 1 - P.rnDeriv (P + Q) ω :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle) (by rw [add_comm, hsum])
  rw [likelihoodRatio, hdiv, hq, ENNReal.toReal_div, ENNReal.toReal_sub_of_le hle
    ENNReal.one_ne_top, ENNReal.toReal_one, mixtureWeight]

/-- `E_P φ(dQ/dP) = ∫ W φ((1 − W)/W) d(P + Q)` for every `φ : ℝ → ℝ` (both sides `0` when not
integrable). -/
theorem integral_comp_likelihoodRatio_eq (φ : ℝ → ℝ) :
    ∫ ω, φ (likelihoodRatio Q P ω) ∂P =
      ∫ ω, mixtureWeight P Q ω * φ ((1 - mixtureWeight P Q ω) / mixtureWeight P Q ω) ∂(P + Q) := by
  have hPS : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right _
  rw [integral_congr_ae (likelihoodRatio_ae_eq_mixtureWeight P Q |>.mono fun ω h => by rw [h]),
    ← integral_rnDeriv_smul hPS]
  rfl

/-- **The identity behind Problem 3.11.1**: `E_P f(dQ/dP) = ∫ G_f(W) d((P + Q)/2)`. -/
theorem integral_comp_likelihoodRatio_eq_integral_ratioTest (f : ℝ →ᵇ ℝ) :
    ∫ ω, f (likelihoodRatio Q P ω) ∂P =
      ∫ ω, ratioTest f (mixtureWeight P Q ω) ∂((2 : ℝ≥0∞)⁻¹ • (P + Q)) := by
  rw [integral_comp_likelihoodRatio_eq, integral_smul_measure, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mixtureWeight_mem_Icc P Q] with ω hω
  rw [ratioTest_apply, ratioClamp_of_mem hω.1 hω.2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- The reverse identity: `E_Q f(dP/dQ) = ∫ G_f(1 − W) d((P + Q)/2)`, `W = dP/d(P + Q)`. -/
theorem integral_comp_likelihoodRatio_swap_eq_integral_ratioTestRev (f : ℝ →ᵇ ℝ) :
    ∫ ω, f (likelihoodRatio P Q ω) ∂Q =
      ∫ ω, ratioTestRev f (mixtureWeight P Q ω) ∂((2 : ℝ≥0∞)⁻¹ • (P + Q)) := by
  rw [integral_comp_likelihoodRatio_eq_integral_ratioTest Q P, add_comm Q P]
  refine integral_congr_ae ?_
  have hac : (2 : ℝ≥0∞)⁻¹ • (P + Q) ≪ P + Q := (Measure.AbsolutelyContinuous.refl _).smul_left _
  filter_upwards [hac (mixtureWeight_swap_ae_eq P Q)] with ω hω
  rw [ratioTestRev_apply, ← hω]

end Mixture

/-! ### The limit pair -/

section LimitPair

variable (ν : Measure ℝ) [IsFiniteMeasure ν]

/-- The measure `2u·ν`, for `u : ℝ → [0, 1]`. -/
noncomputable def twiceDensity (u : ℝ → ℝ) : Measure ℝ :=
  ν.withDensity fun w => ENNReal.ofReal (2 * u w)

variable {ν}

theorem isFiniteMeasure_twiceDensity (u : ℝ → ℝ) (hb : ∀ w, u w ≤ 1) :
    IsFiniteMeasure (twiceDensity ν u) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _, 2 ∂ν) ?_ ?_)
  · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)
  · refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith [hb w])

/-- **The limit-pair identity**: for `u : ℝ → [0, 1]` measurable, `P = 2u·ν` and
`Q = 2(1 − u)·ν` satisfy `E_P φ(dQ/dP) = ∫ 2u φ((1 − u)/u) dν` for every `φ`. -/
theorem integral_comp_likelihoodRatio_withDensity (u : ℝ → ℝ) (hu : Measurable u)
    (hu0 : ∀ w, 0 ≤ u w) (hu1 : ∀ w, u w ≤ 1) (φ : ℝ → ℝ) :
    ∫ w, φ (likelihoodRatio (twiceDensity ν fun w => 1 - u w) (twiceDensity ν u) w)
        ∂(twiceDensity ν u) =
      ∫ w, 2 * u w * φ ((1 - u w) / u w) ∂ν := by
  have hu' : Measurable fun w => 1 - u w := measurable_const.sub hu
  have := isFiniteMeasure_twiceDensity (ν := ν) u hu1
  have := isFiniteMeasure_twiceDensity (ν := ν) (fun w => 1 - u w)
    (fun w => by linarith [hu0 w])
  have hmP : Measurable fun w => ENNReal.ofReal (2 * u w) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hu)
  have hmQ : Measurable fun w => ENNReal.ofReal (2 * (1 - u w)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hu')
  have hPν : twiceDensity ν u ≪ ν := withDensity_absolutelyContinuous _ _
  have hQν : twiceDensity ν (fun w => 1 - u w) ≪ ν := withDensity_absolutelyContinuous _ _
  have hlr : ∀ᵐ w ∂(twiceDensity ν u),
      likelihoodRatio (twiceDensity ν fun w => 1 - u w) (twiceDensity ν u) w = (1 - u w) / u w := by
    filter_upwards [Measure.rnDeriv_eq_div hQν hPν, hPν (Measure.rnDeriv_withDensity ν hmP),
      hPν (Measure.rnDeriv_withDensity ν hmQ)] with w hdiv hP hQ
    rw [likelihoodRatio, hdiv, twiceDensity, twiceDensity, hP, hQ, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (by linarith [hu1 w]), ENNReal.toReal_ofReal (by linarith [hu0 w])]
    rcases (hu0 w).lt_or_eq with h | h
    · field_simp
    · simp [← h]
  rw [integral_congr_ae (hlr.mono fun w h => by rw [h]), twiceDensity,
    integral_withDensity_eq_integral_toReal_smul hmP (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith [hu0 w])]

/-- `∫ G_f dν = E_P f(dQ/dP)` for the pair `P = 2c·ν`, `Q = 2(1 − c)·ν`, `c = ratioClamp`. -/
theorem integral_ratioTest_eq_limitPair (f : ℝ →ᵇ ℝ) :
    ∫ w, ratioTest f w ∂ν =
      ∫ w, f (likelihoodRatio (twiceDensity ν fun w => 1 - ratioClamp w)
        (twiceDensity ν ratioClamp) w) ∂(twiceDensity ν ratioClamp) := by
  rw [integral_comp_likelihoodRatio_withDensity ratioClamp measurable_ratioClamp ratioClamp_nonneg
    ratioClamp_le_one]
  rfl

/-- `∫ G_f(1 − ·) dν = E_Q f(dP/dQ)` for the pair of `integral_ratioTest_eq_limitPair`. -/
theorem integral_ratioTestRev_eq_limitPair (f : ℝ →ᵇ ℝ) :
    ∫ w, ratioTestRev f w ∂ν =
      ∫ w, f (likelihoodRatio (twiceDensity ν ratioClamp)
        (twiceDensity ν fun w => 1 - ratioClamp w) w)
        ∂(twiceDensity ν fun w => 1 - ratioClamp w) := by
  have h := integral_comp_likelihoodRatio_withDensity (ν := ν) (fun w => 1 - ratioClamp w)
    (measurable_const.sub measurable_ratioClamp) (fun w => by linarith [ratioClamp_le_one w])
    (fun w => by linarith [ratioClamp_nonneg w]) f
  simp only [sub_sub_cancel] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  rw [ratioTestRev_apply, ratioTest_apply, ratioClamp_one_sub, sub_sub_cancel]

end LimitPair

/-! ### Problem 3.11.1, first assertion -/

section FirstAssertion

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]

/-- The probability measure `(P + Q)/2`. -/
instance isProbabilityMeasure_half_add {α : Type*} [MeasurableSpace α] (P' Q' : Measure α)
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (P' + Q')) := by
  constructor
  simp only [Measure.coe_smul, Measure.coe_add, Pi.smul_apply, Pi.add_apply, measure_univ,
    smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The mixture weights `Wα` are uniformly tight under `(Pα + Qα)/2` (they lie in `[0, 1]`). -/
theorem mixtureWeight_tail (k : ℕ) (i : ι) :
    ((2 : ℝ≥0∞)⁻¹ • (P i + Q i)) {ω | (k : ℝ) < |mixtureWeight (P i) (Q i) ω|} ≤
      (k : ℝ≥0∞)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  refine le_of_eq_of_le ?_ zero_le
  have hac : (2 : ℝ≥0∞)⁻¹ • (P i + Q i) ≪ P i + Q i :=
    (Measure.AbsolutelyContinuous.refl _).smul_left _
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [hac (mixtureWeight_mem_Icc (P i) (Q i))] with ω hω
  simp only [not_lt, abs_of_nonneg hω.1]
  exact hω.2.trans (by exact_mod_cast hk)

/-- **The limit pair from a limit of the mixture weights**: if the laws of
`Wα = dPα/d(Pα + Qα)` under `(Pα + Qα)/2` converge to `ν` along a nontrivial filter `l`, then
`P = 2c·ν` and `Q = 2(1 − c)·ν` (`c = ratioClamp`) are probability measures with
`dQα/dPα ⇝ dQ/dP` under `Pα` and `dPα/dQα ⇝ dP/dQ` under `Qα` along `l`. -/
theorem pair_weakConv_likelihoodRatio_of_weakConv_mixtureWeight {l : Filter ι} [l.NeBot]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hconv : WeakConv (fun i => (2 : ℝ≥0∞)⁻¹ • (P i + Q i)) (fun i => mixtureWeight (P i) (Q i))
      l ν) :
    IsProbabilityMeasure (twiceDensity ν ratioClamp) ∧
      IsProbabilityMeasure (twiceDensity ν fun w => 1 - ratioClamp w) ∧
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l ((twiceDensity ν ratioClamp).map
        (likelihoodRatio (twiceDensity ν fun w => 1 - ratioClamp w) (twiceDensity ν ratioClamp))) ∧
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l
        ((twiceDensity ν fun w => 1 - ratioClamp w).map (likelihoodRatio
          (twiceDensity ν ratioClamp) (twiceDensity ν fun w => 1 - ratioClamp w))) := by
  set P' := twiceDensity ν ratioClamp with hP'
  set Q' := twiceDensity ν (fun w => 1 - ratioClamp w) with hQ'
  have : IsFiniteMeasure P' := isFiniteMeasure_twiceDensity _ ratioClamp_le_one
  have : IsFiniteMeasure Q' :=
    isFiniteMeasure_twiceDensity _ fun w => by linarith [ratioClamp_nonneg w]
  -- along `l`, integrals of `G_f(Wα)` converge
  have hlimP : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (likelihoodRatio (Q i) (P i) ω) ∂P i) l
      (𝓝 (∫ w, f (likelihoodRatio Q' P' w) ∂P')) := by
    intro f
    have h := hconv (ratioTest f)
    rw [integral_ratioTest_eq_limitPair] at h
    refine h.congr fun i => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp _ _) ((ratioTest f).continuous.measurable.comp
      (measurable_mixtureWeight _ _)), integral_comp_likelihoodRatio_eq_integral_ratioTest]
  have hlimQ : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ ω, f (likelihoodRatio (P i) (Q i) ω) ∂Q i) l
      (𝓝 (∫ w, f (likelihoodRatio P' Q' w) ∂Q')) := by
    intro f
    have h := hconv (ratioTestRev f)
    rw [integral_ratioTestRev_eq_limitPair] at h
    refine h.congr fun i => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp _ _) ((ratioTestRev f).continuous.measurable.comp
      (measurable_mixtureWeight _ _)), integral_comp_likelihoodRatio_swap_eq_integral_ratioTestRev]
  -- the total masses are `1`
  have hmass : ∀ (R : Measure ℝ) [IsFiniteMeasure R] (g : ℝ → ℝ),
      Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 (∫ w, (1 : ℝ →ᵇ ℝ) (g w) ∂R)) →
      IsProbabilityMeasure R := by
    intro R _ g h
    have h1 := tendsto_nhds_unique tendsto_const_nhds h
    simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
      mul_one] at h1
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top R univ), ← measureReal_def, ← h1,
      ENNReal.ofReal_one]
  have hPprob : IsProbabilityMeasure P' :=
    hmass P' (likelihoodRatio Q' P') ((hlimP 1).congr fun i => by simp)
  have hQprob : IsProbabilityMeasure Q' :=
    hmass Q' (likelihoodRatio P' Q') ((hlimQ 1).congr fun i => by simp)
  refine ⟨hPprob, hQprob, fun f => ?_, fun f => ?_⟩
  · rw [integral_map (measurable_likelihoodRatio _ _).aemeasurable
      f.continuous.aestronglyMeasurable]
    refine (hlimP f).congr fun i => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp f _)
      (f.continuous.measurable.comp (measurable_likelihoodRatio _ _))]
  · rw [integral_map (measurable_likelihoodRatio _ _).aemeasurable
      f.continuous.aestronglyMeasurable]
    refine (hlimQ f).congr fun i => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp f _)
      (f.continuous.measurable.comp (measurable_likelihoodRatio _ _))]

/-- **Problem 3.11.1, first assertion, along ultrafilters** (p. 558): for every ultrafilter
`U` (a universal subnet of any net `l ≥ U`) there are probability measures `P, Q` on `ℝ` with
`dQα/dPα ⇝ dQ/dP` under `Pα` and `dPα/dQα ⇝ dP/dQ` under `Qα` along `U`, the laws of the limits
computed under `P` and `Q`. The pair is `P = 2c·ν`, `Q = 2(1 − c)·ν` (`c = ratioClamp`), with `ν`
the limit along `U` of the laws of `dPα/d(Pα + Qα)` under `(Pα + Qα)/2`. -/
theorem exists_pair_weakConv_likelihoodRatio_of_ultrafilter (U : Ultrafilter ι) :
    ∃ P' Q' : Measure ℝ, IsProbabilityMeasure P' ∧ IsProbabilityMeasure Q' ∧
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) U (P'.map (likelihoodRatio Q' P')) ∧
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) U (Q'.map (likelihoodRatio P' Q')) := by
  obtain ⟨ν, hν, hconv⟩ := exists_weakConv_ultrafilter (P := fun i => (2 : ℝ≥0∞)⁻¹ • (P i + Q i))
    (fun i => mixtureWeight (P i) (Q i)) (fun i => measurable_mixtureWeight _ _)
    mixtureWeight_tail U
  exact ⟨_, _, pair_weakConv_likelihoodRatio_of_weakConv_mixtureWeight hconv⟩

/-- **Problem 3.11.1, first assertion** (p. 558): for nets of probability measures `Pα, Qα`
along a nontrivial filter `l`, there are a nontrivial subnet `l' ≤ l` and probability measures
`P, Q` (on `ℝ`) such that `dQα/dPα ⇝ dQ/dP` under `Pα` and `dPα/dQα ⇝ dP/dQ` under `Qα` along
`l'`. -/
theorem exists_subnet_pair_weakConv_likelihoodRatio {l : Filter ι} [l.NeBot] :
    ∃ l' ≤ l, l'.NeBot ∧ ∃ P' Q' : Measure ℝ, IsProbabilityMeasure P' ∧
      IsProbabilityMeasure Q' ∧
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' (P'.map (likelihoodRatio Q' P')) ∧
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' (Q'.map (likelihoodRatio P' Q')) :=
  ⟨_, Ultrafilter.of_le l, inferInstance, exists_pair_weakConv_likelihoodRatio_of_ultrafilter _⟩

/-- **Problem 3.11.1, first assertion, for sequences** (p. 558, "for sequences this is already
true with subsequence replacing subnet"): for sequences of probability measures `Pₙ, Qₙ` there
are a subsequence `φ` and probability measures `P, Q` on `ℝ` with `dQ_{φ(k)}/dP_{φ(k)} ⇝ dQ/dP`
under `P_{φ(k)}` and `dP_{φ(k)}/dQ_{φ(k)} ⇝ dP/dQ` under `Q_{φ(k)}`. The subsequence comes from
the sequential compactness of the (metrizable) space of laws on `[0, 1]`. -/
theorem exists_subseq_pair_weakConv_likelihoodRatio {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P' Q' : Measure ℝ, IsProbabilityMeasure P' ∧
      IsProbabilityMeasure Q' ∧
      WeakConv (fun k => P (φ k)) (fun k => likelihoodRatio (Q (φ k)) (P (φ k))) atTop
        (P'.map (likelihoodRatio Q' P')) ∧
      WeakConv (fun k => Q (φ k)) (fun k => likelihoodRatio (P (φ k)) (Q (φ k))) atTop
        (Q'.map (likelihoodRatio P' Q')) := by
  let M : ∀ n, Measure (Ω n) := fun n => (2 : ℝ≥0∞)⁻¹ • (P n + Q n)
  let law : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(M n).map (mixtureWeight (P n) (Q n)), inferInstance⟩
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range law} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Icc 0 1, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    show (M n).map (mixtureWeight (P n) (Q n)) (Icc 0 1)ᶜ ≤ ε
    rw [Measure.map_apply (measurable_mixtureWeight _ _) measurableSet_Icc.compl]
    refine le_of_eq_of_le ?_ zero_le
    have hac : M n ≪ P n + Q n := (Measure.AbsolutelyContinuous.refl _).smul_left _
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hac (mixtureWeight_mem_Icc (P n) (Q n))] with ω hω
    simpa using hω
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := law) fun n => subset_closure ⟨n, rfl⟩
  have hconv : WeakConv (fun k => (2 : ℝ≥0∞)⁻¹ • (P (φ k) + Q (φ k)))
      (fun k => mixtureWeight (P (φ k)) (Q (φ k))) atTop (ν : Measure ℝ) := by
    intro f
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f).congr fun k => ?_
    show ∫ x, f x ∂((M (φ k)).map (mixtureWeight (P (φ k)) (Q (φ k)))) = _
    rw [outerExp_eq_integral (isBoundedMap_comp f _)
        (f.continuous.measurable.comp (measurable_mixtureWeight _ _)),
      integral_map (measurable_mixtureWeight _ _).aemeasurable f.continuous.aestronglyMeasurable]
  exact ⟨φ, hφ, _, _, pair_weakConv_likelihoodRatio_of_weakConv_mixtureWeight
    (P := fun k => P (φ k)) (Q := fun k => Q (φ k)) hconv⟩

end FirstAssertion

/-! ### Problem 3.11.1, second assertion -/

section SecondAssertion

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

/-- If `dQα/dPα ⇝ dQ/dP` under `Pα` along `l` for a pair with `Q ≪ P`, then `Qα ◁ Pα` along `l`
(every subnet has the same limit, with mean `E_P dQ/dP = 1`; Theorem 3.11.2 (iii)). -/
theorem contiguous_of_weakConv_likelihoodRatio_of_absolutelyContinuous {P' Q' : Measure ℝ}
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (hconv : WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l (P'.map (likelihoodRatio Q' P')))
    (hac : Q' ≪ P') : Contiguous Q P l := by
  refine contiguous_iff_lintegral_eq_one.2 fun l' hl' hne ν hν h => ?_
  have hm := measurable_likelihoodRatio Q' P'
  have : IsProbabilityMeasure (P'.map (likelihoodRatio Q' P')) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have heq : ν = P'.map (likelihoodRatio Q' P') :=
    WeakConv.unique h fun f => (hconv f).mono_left hl'
  rw [heq, lintegral_map ENNReal.measurable_ofReal hm,
    lintegral_congr_ae (ofReal_likelihoodRatio_ae_eq Q' P'), Measure.lintegral_rnDeriv hac,
    measure_univ]

/-- **Problem 3.11.1, second assertion** (p. 558), the book's form: `Qα ◁ Pα` iff for every
nontrivial subnet `l' ≤ l` and every pair of probability measures `(P, Q)` with
`dQα/dPα ⇝ dQ/dP` under `Pα` and `dPα/dQα ⇝ dP/dQ` under `Qα` along `l'`, `Q ≪ P`. The pairs
range over measures on `ℝ` (so the "if" half is stronger than the book's); the "only if" half
holds for pairs on any measurable space and with the first convergence alone
(`Contiguous.absolutelyContinuous_of_weakConv`). -/
theorem contiguous_iff_forall_pair_absolutelyContinuous :
    Contiguous Q P l ↔ ∀ l' ≤ l, l'.NeBot → ∀ P' Q' : Measure ℝ, IsProbabilityMeasure P' →
      IsProbabilityMeasure Q' →
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' (P'.map (likelihoodRatio Q' P')) →
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' (Q'.map (likelihoodRatio P' Q')) →
      Q' ≪ P' := by
  refine ⟨fun h _ hl' _ _ _ _ _ hconv _ => h.absolutelyContinuous_of_weakConv hl' hconv,
    fun h => ?_⟩
  refine contiguous_iff_lintegral_eq_one.2 fun l' hl' hne ν hν hconv => ?_
  obtain ⟨P', Q', hP', hQ', h1, h2⟩ :=
    exists_pair_weakConv_likelihoodRatio_of_ultrafilter (P := P) (Q := Q) (Ultrafilter.of l')
  have hU : ((Ultrafilter.of l' : Ultrafilter ι) : Filter ι) ≤ l' := Ultrafilter.of_le l'
  have hac := h _ (hU.trans hl') inferInstance P' Q' hP' hQ' h1 h2
  have hc := contiguous_of_weakConv_likelihoodRatio_of_absolutelyContinuous h1 hac
  exact (contiguous_iff_lintegral_eq_one.1 hc) _ le_rfl inferInstance ν hν
    fun f => (hconv f).mono_left hU

/-- **Problem 3.11.1, second assertion, for sequences** (p. 558): `Qₙ ◁ Pₙ` iff for every
subsequence `φ` and every pair of probability measures `(P, Q)` on `ℝ` with
`dQ_{φ(k)}/dP_{φ(k)} ⇝ dQ/dP` under `P_{φ(k)}` and `dP_{φ(k)}/dQ_{φ(k)} ⇝ dP/dQ` under
`Q_{φ(k)}`, `Q ≪ P`. -/
theorem contiguous_atTop_iff_forall_subseq_pair_absolutelyContinuous {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] :
    Contiguous Q P atTop ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∀ P' Q' : Measure ℝ,
      IsProbabilityMeasure P' → IsProbabilityMeasure Q' →
      WeakConv (fun k => P (φ k)) (fun k => likelihoodRatio (Q (φ k)) (P (φ k))) atTop
        (P'.map (likelihoodRatio Q' P')) →
      WeakConv (fun k => Q (φ k)) (fun k => likelihoodRatio (P (φ k)) (Q (φ k))) atTop
        (Q'.map (likelihoodRatio P' Q')) → Q' ≪ P' := by
  constructor
  · intro h φ hφ P' Q' _ _ hconv _
    exact h.absolutelyContinuous_of_weakConv (l' := map φ atTop) hφ.tendsto_atTop
      fun f => tendsto_map'_iff.2 (hconv f)
  · intro h
    by_contra hnc
    simp only [Contiguous, not_forall] at hnc
    obtain ⟨l', hl', A, hA, hPA, hQA⟩ := hnc
    obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ n in l', ε < Q n (A n) := by
      rw [ENNReal.tendsto_nhds_zero] at hQA
      simp only [not_forall, not_eventually, not_le] at hQA
      obtain ⟨ε, hε, hf⟩ := hQA
      exact ⟨ε, hε, hf⟩
    obtain ⟨φ, hφ, hφP⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k, ε < Q (φ k) (A (φ k)) ∧ P (φ k) (A (φ k)) < ((k : ℝ≥0∞) + 1)⁻¹ := by
      refine extraction_forall_of_frequently (P := fun k n =>
        ε < Q n (A n) ∧ P n (A n) < ((k : ℝ≥0∞) + 1)⁻¹) fun k => ?_
      refine (hfreq.and_eventually (hPA.eventually (gt_mem_nhds ?_))).filter_mono hl'
      exact ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨ψ, hψ, P', Q', hP', hQ', h1, h2⟩ :=
      exists_subseq_pair_weakConv_likelihoodRatio (fun k => P (φ k)) (fun k => Q (φ k))
    have hac := h (φ ∘ ψ) (hφ.comp hψ) P' Q' hP' hQ' h1 h2
    have hc := contiguous_of_weakConv_likelihoodRatio_of_absolutelyContinuous h1 hac
    have hPk : Tendsto (fun k => P (φ (ψ k)) (A (φ (ψ k)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        refine this.congr fun k => ?_
        simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0.comp
        hψ.tendsto_atTop) (fun _ => zero_le) fun k => (hφP (ψ k)).2.le
    have hQk := hc atTop le_rfl (fun k => A (φ (ψ k))) (fun k => hA _) hPk
    obtain ⟨k, hk⟩ := (hQk.eventually (gt_mem_nhds hε)).exists
    exact lt_asymm hk (hφP (ψ k)).1

end SecondAssertion

/-! ### Non-vacuity -/

section Examples

/-- The constant sequence `Pₙ = Qₙ = δ₀` has a limit pair along a subsequence. -/
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P' Q' : Measure ℝ, IsProbabilityMeasure P' ∧
    IsProbabilityMeasure Q' ∧
    WeakConv (fun _ : ℕ => Measure.dirac (0 : ℝ))
      (fun _ => likelihoodRatio (Measure.dirac 0) (Measure.dirac 0)) atTop
      (P'.map (likelihoodRatio Q' P')) ∧
    WeakConv (fun _ : ℕ => Measure.dirac (0 : ℝ))
      (fun _ => likelihoodRatio (Measure.dirac 0) (Measure.dirac 0)) atTop
      (Q'.map (likelihoodRatio P' Q')) := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_pair_weakConv_likelihoodRatio
    (fun _ : ℕ => Measure.dirac (0 : ℝ)) (fun _ => Measure.dirac (0 : ℝ))
  exact ⟨φ, hφ, h⟩

/-- `δ_true` is not contiguous with respect to `bernoulliNet n` along `atTop`. -/
theorem not_contiguous_dirac_bernoulliNet :
    ¬ Contiguous (fun _ : ℕ => Measure.dirac true) bernoulliNet atTop := by
  intro h
  have hP : Tendsto (fun i : ℕ => bernoulliNet i {true}) atTop (𝓝 0) := by
    simp only [bernoulliNet_true]
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have := h atTop le_rfl (fun _ => {true}) (fun _ => measurableSet_singleton _) hP
  simp only [Measure.dirac_apply_of_mem (mem_singleton true)] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-- Non-vacuity of the second assertion: for `Qₙ = δ_true`, `Pₙ = bernoulliNet n` (not
contiguous) there are a subsequence and a limit pair with both convergences for which `Q ≪ P`
fails. -/
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P' Q' : Measure ℝ, IsProbabilityMeasure P' ∧
    IsProbabilityMeasure Q' ∧
    WeakConv (fun k => bernoulliNet (φ k))
      (fun k => likelihoodRatio (Measure.dirac true) (bernoulliNet (φ k))) atTop
      (P'.map (likelihoodRatio Q' P')) ∧
    WeakConv (fun _ => Measure.dirac true)
      (fun k => likelihoodRatio (bernoulliNet (φ k)) (Measure.dirac true)) atTop
      (Q'.map (likelihoodRatio P' Q')) ∧ ¬ Q' ≪ P' := by
  by_contra hne
  refine not_contiguous_dirac_bernoulliNet
    (contiguous_atTop_iff_forall_subseq_pair_absolutelyContinuous.2 ?_)
  intro φ hφ P' Q' hP' hQ' h1 h2
  by_contra hac
  exact hne ⟨φ, hφ, P', Q', hP', hQ', h1, h2, hac⟩

end Examples

end EmpiricalProcess
