/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingEquicontinuity
import DependentEmpiricalProcess.MixingTail
import DependentEmpiricalProcess.FiniteDimensional
import DependentEmpiricalProcess.EmpiricalConvergence
import DependentEmpiricalProcess.MomentBrackets
import EmpiricalProcess.Symmetrization.Measurability
import EmpiricalProcess.VC.Hulls

/-!
# Donsker theorems for classes with uniform entropy in `L₁`, under absolute regularity

Let `X` be a strictly stationary absolutely regular sequence with coefficients `b`, and let `𝓕` be a pointwise measurable
class of functions with an envelope `F`.

* `exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy`: the general theorem, with a condition on the tail of the
  envelope under the mixing measure.
* `exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_bounded`: **uniformly bounded classes**, if `∑ k, b k < ∞`.
* `exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_memLp`: an envelope in `L_p`, `p > 2`, if
  `∑ k, k ^ s b k < ∞` for some `s > 2 / (p - 2)`.
* `exists_weakConv_empProcLInfOf_of_isVCSubgraph_of_bounded`, `exists_weakConv_empProcLInfOf_of_isVCSubgraph`: the same
  for **VC subgraph classes**.
* `exists_weakConv_empProcLInfOf_of_isVCClass`: classes of sets.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} {N : ℕ → ℕ}

/-- **The Donsker theorem for classes with uniform entropy in `L₁`, under absolute regularity.** The condition on the
envelope `F` is `∑ i, 2 ^ i √Q(F > 2 ^ i) < ∞`, where `Q` is the mixing measure. -/
theorem exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j))
    (htail : Summable fun i : ℕ => 2 ^ i * √((mixingMeasure μ X).real {x | 2 ^ i < F x}))
    (hfb : ∀ f ∈ 𝓕, betaNormSq (μ.map (X 0)) b f ≠ ∞) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  obtain ⟨N, hNm, hN, hsum⟩ := hN.exists_monotone hsum
  have hXm := hX.measurable
  have : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have : IsFiniteMeasure (mixingMeasure μ X) := isFiniteMeasure_mixingMeasure hX hst hb
  have : Nonempty 𝓕 := hne.to_subtype
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x)
  have hFi : Integrable F (μ.map (X 0)) := (integrable_mixingMeasure_of_summable hF hF0 htail).mono_measure map_le_mixingMeasure
  obtain ⟨hfm, 𝓖, h𝓖, h𝓖c, happrox⟩ := h𝓕
  have hfi : ∀ f ∈ 𝓕, Integrable f (μ.map (X 0)) := fun f hf =>
    hFi.mono' (hfm f hf).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF f hf x)
  have hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕 := fun x => ⟨F x + ∫ z, F z ∂μ.map (X 0), by
    rintro _ ⟨f, rfl⟩
    refine (abs_sub _ _).trans (add_le_add (hfF _ f.2 x) ?_)
    exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hFi (.of_forall (hfF _ f.2)))⟩
  refine ⟨hB, exists_weakConv_empProcLInfOf_of_centeredSum hXm (hst.isPairwiseStationary hXm).map_eq hfm hfi _
    (fun k φ => multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)))
    (fun k φ => tendstoInDistribution_empProc_of_isStronglyMixing hX.isStronglyMixing (hst.isPairwiseStationary hXm)
      (fun j => hfm _ (φ j).2) fun j => hfb _ (φ j).2) fun x hx η hη => ?_⟩
  have : Countable 𝓖 := h𝓖c.to_subtype
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  have : IsFiniteMeasure (lagSum μ X (lagMeasure μ X)) := isFiniteMeasure_mixingMeasure hX hst hb
  obtain ⟨m, cell, hcell⟩ := exists_cells_eventually_measure_le_of_hasUniformL1Entropy hXm (hst.map_eq hXm) (hasBlockCoupling_lagMeasure hXm hst)
    (f := fun g : 𝓖 => (g : 𝒳 → ℝ)) (fun g => hfm _ (h𝓖 g.2)) hF (fun g => hfF _ (h𝓖 g.2)) hF0 hFi hNm
    (hN.comp fun g : 𝓖 => (⟨g, h𝓖 g.2⟩ : 𝓕)) hsum htail hx hη
  obtain ⟨cell', hcell'⟩ := exists_cells_of_forall_tendsto hXm hst h𝓖 hfm hfF hFi happrox cell
  exact ⟨m, cell', hcell.mono fun n hn => (measure_mono fun ω => hcell' n _ ω).trans hn⟩

omit [StandardBorelSpace 𝒳] in
/-- The condition on the envelope holds for bounded envelopes. -/
theorem summable_two_pow_mul_sqrt_of_bounded (Q : Measure 𝒳) (M : ℝ) :
    Summable fun i : ℕ => 2 ^ i * √(Q.real {_x : 𝒳 | 2 ^ i < M}) := by
  obtain ⟨i₀, hi₀⟩ := pow_unbounded_of_one_lt M (one_lt_two (α := ℝ))
  refine summable_of_ne_finset_zero (s := Finset.range i₀) fun i hi => ?_
  have h1 : (2 : ℝ) ^ i₀ ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (by simpa using hi)
  have h2 : {x : 𝒳 | (2 : ℝ) ^ i < M} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith
  rw [h2]; simp

/-- **Uniformly bounded classes with uniform entropy in `L₁`**, for absolutely regular sequences with summable
coefficients. -/
theorem exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) (fun _ => M) N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  obtain ⟨C, -, hC⟩ := betaNorm_le_mul_eLpNorm_top (𝒳 := 𝒳) hX.rate_nonneg hb
  refine exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy hX hst hb hne h𝓕 measurable_const hfM hN hsum ?_ fun f hf => ?_
  · exact summable_two_pow_mul_sqrt_of_bounded _ M
  · have h1 : betaNorm (μ.map (X 0)) b f ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) (hC _ f (h𝓕.1 f hf))
      exact (memLp_top_of_bound (h𝓕.1 f hf).aestronglyMeasurable M (.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hfM f hf x)).eLpNorm_ne_top
    exact fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])

/-- **Classes with uniform entropy in `L₁` and an envelope in `L_p`, `p > 2`**, for absolutely regular sequences with
`∑ k, k ^ s b k < ∞` for some `s > 2 / (p - 2)`. -/
theorem exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_memLp (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕)
    (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0)))
    (hN : HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hp2 : 0 < 2 / (p - 2) := div_pos two_pos (by linarith)
  have hle : ∀ r ≤ s, Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * b k := fun r hr =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hX.rate_nonneg k)) (fun k =>
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hr)
        (hX.rate_nonneg k)) hb
  obtain ⟨C, -, hC⟩ := exists_betaNorm_le_mul_eLpNorm (𝒳 := 𝒳) hp hX.rate_nonneg (hle _ hs.le)
  refine exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy hX hst (by simpa using hle 0 (by linarith)) hne h𝓕 hF hfF hN hsum
    (summable_two_pow_mul_sqrt_mixingMeasure hX hst hF hp hs hFp hb) fun f hf => ?_
  have hfp : MemLp f (ENNReal.ofReal p) (μ.map (X 0)) := hFp.mono (h𝓕.1 f hf).aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hfF f hf x).trans (le_abs_self _))
  have h1 : betaNorm (μ.map (X 0)) b f ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfp.eLpNorm_ne_top) (hC _ f (h𝓕.1 f hf))
  exact fun h => h1 (by rw [betaNorm, h, ENNReal.top_rpow_of_pos (by norm_num)])

/-! ### VC subgraph classes -/

/-- Entropy numbers of polynomial size satisfy the entropy condition. -/
theorem summable_sqrt_entropyNumber_div {A : ℝ} (hA : 1 ≤ A) {V : ℕ} (hN : ∀ j, (N j : ℝ) ≤ A * (2 ^ j) ^ V) :
    Summable fun j => √(entropyNumber N j / 2 ^ j) := by
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  set K : ℝ := 2 + 2 * Real.log A + 2 * V with hK
  have h1 : ∀ j, entropyNumber N j ≤ K * (j + 1) := fun j => by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hV : (0 : ℝ) ≤ V := Nat.cast_nonneg V
    have hK0 : 1 ≤ K * (j + 1) := by
      have : 1 ≤ K := by rw [hK]; linarith
      nlinarith
    rcases Nat.eq_zero_or_pos (N j) with h | h
    · simpa [entropyNumber, h] using hK0
    have h2 : (0 : ℝ) < N j := by exact_mod_cast h
    have h3 : Real.log (N j) ≤ Real.log A + V * (j * Real.log 2) := by
      refine (Real.log_le_log h2 (hN j)).trans (le_of_eq ?_)
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [entropyNumber, Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    have h4 : (V : ℝ) * (j * Real.log 2) ≤ V * j := by
      have : (j : ℝ) * Real.log 2 ≤ j * 1 := by gcongr
      rw [mul_one] at this; gcongr
    rw [hK]
    nlinarith [mul_nonneg hlA hj, mul_nonneg hV hj]
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h2 : Summable fun j : ℕ => √K * (((j : ℝ) ^ 1 * (√2)⁻¹ ^ j) + (√2)⁻¹ ^ j) := by
    have h3 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
    have h4 : ‖(√2)⁻¹‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 1 h4).add (summable_geometric_of_lt_one (by positivity) h3)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) h2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h5 : √((j : ℝ) + 1) ≤ j + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  calc √(entropyNumber N j / 2 ^ j) ≤ √(K * (j + 1) / 2 ^ j) := Real.sqrt_le_sqrt (by gcongr; exact h1 j)
    _ = √K * (√((j : ℝ) + 1) * (√2)⁻¹ ^ j) := by
        have h6 : √((2 : ℝ) ^ j) = √2 ^ j := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt zero_le_two]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul hK0, h6, inv_pow]; ring
    _ ≤ √K * ((j + 1) * (√2)⁻¹ ^ j) := by gcongr
    _ = _ := by ring

omit [StandardBorelSpace 𝒳] in
/-- **VC subgraph classes have uniform entropy in `L₁`**, of polynomial size. -/
theorem exists_hasUniformL1Entropy_of_isVCSubgraph (hV : IsVCSubgraph 𝓕) (hfm : ∀ f ∈ 𝓕, Measurable f) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) :
    ∃ N : ℕ → ℕ, Monotone N ∧ HasUniformL1Entropy (fun f : 𝓕 => (f : 𝒳 → ℝ)) F N ∧
      Summable fun j => √(entropyNumber N j / 2 ^ j) := by
  obtain ⟨V', hV'⟩ := hV
  set V := max V' 1 with hVdef
  have hV1 : 1 ≤ V := le_max_right _ _
  set A : ℝ := 2 * V * (16 * Real.exp 1) ^ V * 2 ^ V with hA
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ V := by exact_mod_cast hV1
    have h2 : (1 : ℝ) ≤ (16 * Real.exp 1) ^ V := one_le_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have h3 : (1 : ℝ) ≤ 2 ^ V := one_le_pow₀ one_le_two
    have h4 : 1 ≤ 2 * (V : ℝ) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h2) h3
  have hA0 : 0 < A := by linarith
  refine ⟨fun j => ⌈A * (2 ^ j) ^ V⌉₊, fun i j hij => ?_, ?_, ?_⟩
  · refine Nat.ceil_mono ?_
    have : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hij
    gcongr
  · refine hasUniformL1Entropy_of_lpPackingNumber_le hfm hfF (fun j => Nat.one_le_ceil_iff.2 (by positivity)) fun j R _ hFR hpos => ?_
    have h1 := lpPackingNumber_one_le_of_vcSubgraph R 𝓕 F hF hF0 hfm hfF (V := V)
      (fun s hs => (hV' s hs).trans (le_max_left _ _)) hV1 hFR hpos (ε := 1 / 2 ^ (j + 1)) (by positivity)
      (by rw [div_lt_one (by positivity)]; exact one_lt_pow₀ one_lt_two (by omega))
    rw [one_div_mul_eq_div] at h1
    have h2 : 2 * (V : ℝ) * (16 * Real.exp 1) ^ V * (1 / (1 / 2 ^ (j + 1))) ^ V = A * (2 ^ j) ^ V := by
      rw [one_div_one_div, pow_succ, mul_pow, hA]; ring
    rw [h2] at h1
    have h3 : (lpPackingNumber 1 R (ENNReal.ofReal ((∫ x, F x ∂R) / 2 ^ (j + 1))) 𝓕 : ℝ≥0∞) ≤ (⌈A * (2 ^ j) ^ V⌉₊ : ℕ) := by
      refine h1.trans ?_
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    exact_mod_cast h3
  · refine summable_sqrt_entropyNumber_div (A := A + 1) (by linarith) (V := V) fun j => ?_
    have h1 : (1 : ℝ) ≤ (2 ^ j) ^ V := one_le_pow₀ (one_le_pow₀ one_le_two)
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ A * ((2 : ℝ) ^ j) ^ V by positivity)).le
    linarith

/-- **The Donsker theorem for uniformly bounded VC subgraph classes** under absolute regularity with summable
coefficients. -/
theorem exists_weakConv_empProcLInfOf_of_isVCSubgraph_of_bounded (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) (hb : Summable b) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕) {M : ℝ}
    (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  have hM : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hfM _ hne.some_mem (X 0 ω))
  obtain ⟨N, -, hN, hsum⟩ := exists_hasUniformL1Entropy_of_isVCSubgraph hV h𝓕.1 measurable_const (fun _ => hM) hfM
  exact exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_bounded hX hst hb hne h𝓕 hfM hN hsum

/-- **The Donsker theorem for VC subgraph classes with an envelope in `L_p`, `p > 2`**, for absolutely regular sequences
with `∑ k, k ^ s b k < ∞` for some `s > 2 / (p - 2)`. -/
theorem exists_weakConv_empProcLInfOf_of_isVCSubgraph (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b)
    (hst : IsStationary μ X) {p s : ℝ} (hp : 2 < p) (hs : 2 / (p - 2) < s)
    (hb : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * b k) (hne : 𝓕.Nonempty) (h𝓕 : IsPointwiseMeasurable 𝓕) (hV : IsVCSubgraph 𝓕)
    (hF : Measurable F) (hfF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x) (hFp : MemLp F (ENNReal.ofReal p) (μ.map (X 0))) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) := by
  obtain ⟨N, -, hN, hsum⟩ := exists_hasUniformL1Entropy_of_isVCSubgraph hV h𝓕.1 hF
    (fun x => (abs_nonneg _).trans (hfF _ hne.some_mem x)) hfF
  exact exists_weakConv_empProcLInfOf_of_hasUniformL1Entropy_of_memLp hX hst hp hs hb hne h𝓕 hF hfF hFp hN hsum

/-- **The Donsker theorem for VC classes of sets** under absolute regularity with summable coefficients. -/
theorem exists_weakConv_empProcLInfOf_of_isVCClass (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X)
    (hb : Summable b) {𝒞 : Set (Set 𝒳)} (hne : 𝒞.Nonempty) (hV : IsVCClass 𝒞) (h𝓕 : IsPointwiseMeasurable (indicatorClass 𝒞)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X 0)) (indicatorClass 𝒞)) (ν : Measure (LInf (indicatorClass 𝒞))),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (indicatorClass 𝒞)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X 0)) hB fun i : Fin n => X i ω) atTop ν ∧
      ∀ k (φ : Fin k → indicatorClass 𝒞), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ X fun j => (φ j).1)) :=
  exists_weakConv_empProcLInfOf_of_isVCSubgraph_of_bounded hX hst hb (hne.image _) h𝓕 (isVCSubgraph_indicatorClass hV) (M := 1) (by
    rintro _ ⟨C, -, rfl⟩ x
    by_cases hx : x ∈ C <;> simp [hx])

end DependentEmpiricalProcess
