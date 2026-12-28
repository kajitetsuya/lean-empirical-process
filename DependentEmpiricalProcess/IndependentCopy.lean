/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingBracketing

/-!
# The bracketing theorem with a copy that is independent of the past

Let `(X i)` be a strictly stationary sequence over the integers, and let `(X' i)` be a copy that is independent of the
variables up to time zero. Rio (2017), (8.32a), defines `Q = (1 + 4 ∑ₖ bₖ) P`, where `2 bₖ P` is the sum of the distributions of
`X k` and of `X' k` on the event `X k ≠ X' k`.

* `independentCopyMeasure μ X X'`: this measure `Q`.
* `hasBlockCoupling_independentCopyLag`: the copy gives the couplings of blocks that the chaining needs.
* `exists_weakConv_empProcLInfOf_of_lintegral_bracketing_independentCopyMeasure`: **the Donsker theorem** for uniformly
  bounded classes with an entropy condition for the bracketing numbers in `L₁(Q)` (Rio 2017, Theorem 8.3). The copy is a
  hypothesis, because `Q` depends on its choice.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess LongRunVariance StrongMixing
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X X' : ℤ → Ω → 𝒳}

/-- The distributions of `X (k + 1)` and `X' (k + 1)` on the event that they differ. This is `2 b P` at lag `k + 1`. -/
noncomputable def independentCopyLag (μ : Measure Ω) (X X' : ℤ → Ω → 𝒳) (k : ℕ) : Measure 𝒳 :=
  (μ.restrict {ω | X (k + 1) ω ≠ X' (k + 1) ω}).map (X (k + 1)) + (μ.restrict {ω | X (k + 1) ω ≠ X' (k + 1) ω}).map (X' (k + 1))

/-- **The measure of an independent copy**: `P` plus twice the measures of the lags. -/
noncomputable def independentCopyMeasure (μ : Measure Ω) (X X' : ℤ → Ω → 𝒳) : Measure 𝒳 :=
  μ.map (X 0) + (2 : ℝ≥0∞) • Measure.sum (independentCopyLag μ X X')

theorem lagSum_le_independentCopyMeasure : lagSum μ (fun n : ℕ => X n) (independentCopyLag μ X X') ≤ independentCopyMeasure μ X X' := by
  refine Measure.le_iff.2 fun s hs => ?_
  simp only [lagSum, independentCopyMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Nat.cast_zero]
  gcongr
  exact le_mul_of_one_le_left' one_le_two

theorem map_shift_int (hXm : ∀ i, Measurable (X i)) (hst : μ.map (fun ω i => X (i + 1) ω) = μ.map fun ω i => X i ω) (n : ℕ) :
    μ.map (fun ω i => X (i + n) ω) = μ.map fun ω i => X i ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Measurable fun (x : ℤ → 𝒳) i => x (i + n) := measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h := congrArg (Measure.map fun (x : ℤ → 𝒳) i => x (i + n)) hst
    rw [Measure.map_map hs (measurable_pi_iff.2 fun i => hXm _), Measure.map_map hs (measurable_pi_iff.2 fun i => hXm _)] at h
    refine Eq.trans ?_ (h.trans ih)
    congr 1; ext ω i
    simp only [Function.comp_apply]
    congr 1; push_cast; ring

variable [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳]

/-- A copy that is independent of the past gives the couplings of blocks. -/
theorem hasBlockCoupling_independentCopyLag (hXm : ∀ i, Measurable (X i)) (hXm' : ∀ i, Measurable (X' i))
    (hst : μ.map (fun ω i => X (i + 1) ω) = μ.map fun ω i => X i ω)
    (hlaw : μ.map (fun ω i => X' i ω) = μ.map fun ω i => X i ω)
    (hind : IndepFun (fun ω (i : {i : ℤ // i ≤ 0}) => X i ω) (fun ω i => X' i ω) μ) :
    HasBlockCoupling μ (fun n : ℕ => X n) (independentCopyLag μ X X') := fun t k m => by
  let past : Ω → Fin t → 𝒳 := fun ω j => X ((j : ℤ) - t + 1) ω
  let fut : (ℤ → Ω → 𝒳) → Ω → Fin m → 𝒳 := fun Z ω i => Z ((k + i : ℕ) + 1) ω
  have mp : Measurable past := measurable_pi_iff.2 fun j => hXm _
  have mf : Measurable (fut X) := measurable_pi_iff.2 fun j => hXm _
  have mf' : Measurable (fut X') := measurable_pi_iff.2 fun j => hXm' _
  have mall : Measurable fun ω => ((past ω, fut X ω), fut X' ω) := (mp.prodMk mf).prodMk mf'
  have hXa : Measurable fun ω (i : ℤ) => X i ω := measurable_pi_iff.2 hXm
  -- reading a window of the shifted path
  have read : ∀ {β : Type _} [MeasurableSpace β] (r : (ℤ → 𝒳) → β), Measurable r → ∀ n : ℕ,
      μ.map (fun ω => r fun i => X (i + n) ω) = μ.map fun ω => r fun i => X i ω := fun r hr n => by
    have h := congrArg (Measure.map r) (map_shift_int hXm hst n)
    rwa [Measure.map_map hr (measurable_pi_iff.2 fun i => hXm _), Measure.map_map hr hXa] at h
  refine ⟨μ.map fun ω => ((past ω, fut X ω), fut X' ω), (Measure.isProbabilityMeasure_map_iff mall.aemeasurable).2 inferInstance, ?_, ?_, fun i g hg => ?_⟩
  · rw [Measure.map_map measurable_fst mall]
    have h := read (fun x : ℤ → 𝒳 => ((fun j : Fin t => x ((j : ℤ) - t + 1), fun i : Fin m => x ((k + i : ℕ) + 1)) :
      (Fin t → 𝒳) × (Fin m → 𝒳))) (by fun_prop) t
    have h' := read (fun x : ℤ → 𝒳 => ((fun j : Fin t => x ((j : ℤ) - t), fun i : Fin m => x (k + i : ℕ)) :
      (Fin t → 𝒳) × (Fin m → 𝒳))) (by fun_prop) 1
    have h'' := read (fun x : ℤ → 𝒳 => ((fun j : Fin t => x ((j : ℤ) - t), fun i : Fin m => x (k + i : ℕ)) :
      (Fin t → 𝒳) × (Fin m → 𝒳))) (by fun_prop) t
    refine Eq.trans ?_ ((h'.trans h''.symm).trans ?_)
    · congr 1
    · congr 1; ext1 ω
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · simp [pastTuple]
      · simp only [blockTuple]; congr 1; push_cast; ring
  · rw [Measure.map_map (by fun_prop) mall]
    have hi : IndepFun past (fut X') μ := by
      have e1 : past = (fun (x : {i : ℤ // i ≤ 0} → 𝒳) (j : Fin t) => x ⟨(j : ℤ) - t + 1, by have := j.2; omega⟩) ∘
          fun ω (i : {i : ℤ // i ≤ 0}) => X i ω := rfl
      have e2 : fut X' = (fun (x : ℤ → 𝒳) (i : Fin m) => x ((k + i : ℕ) + 1)) ∘ fun ω i => X' i ω := rfl
      rw [e1, e2]
      exact hind.comp (by fun_prop) (by fun_prop)
    have h := (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable mf'.aemeasurable).1 hi
    refine h.trans ?_
    congr 1
    · have h1 := read (fun (x : ℤ → 𝒳) (j : Fin t) => x ((j : ℤ) - t)) (by fun_prop) 1
      have h2 := read (fun (x : ℤ → 𝒳) (j : Fin t) => x ((j : ℤ) - t)) (by fun_prop) t
      refine Eq.trans ?_ ((h1.trans h2.symm).trans ?_)
      · congr 1
      · congr 1; ext ω j; simp [pastTuple]
    · have h0 := congrArg (Measure.map fun (x : ℤ → 𝒳) (i : Fin m) => x ((k + i : ℕ) + 1)) hlaw
      rw [Measure.map_map (by fun_prop) (measurable_pi_iff.2 hXm'), Measure.map_map (by fun_prop) hXa] at h0
      refine h0.trans ?_
      have h1 := read (fun (x : ℤ → 𝒳) (i : Fin m) => x (i : ℕ)) (by fun_prop) (k + 1)
      have h2 := read (fun (x : ℤ → 𝒳) (i : Fin m) => x (i : ℕ)) (by fun_prop) (t + k)
      refine Eq.trans ?_ ((h1.trans h2.symm).trans ?_)
      · congr 1; ext ω i
        simp only [Function.comp_apply]; congr 1; push_cast; ring
      · congr 1; ext ω i
        simp only [blockTuple]; congr 1; push_cast; ring
  · have hN : MeasurableSet {p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) | p.1.2 i ≠ p.2 i} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    have hA : MeasurableSet {ω | X ((k + i : ℕ) + 1) ω ≠ X' ((k + i : ℕ) + 1) ω} := (measurableSet_eq_fun (hXm _) (hXm' _)).compl
    have m12 : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.1.2 i) + g (p.2 i) :=
      (hg.comp (by fun_prop : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.1.2 i)).add
        (hg.comp (by fun_prop : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.2 i))
    rw [setLIntegral_map hN m12 mall, independentCopyLag, lintegral_add_measure,
      lintegral_map hg (hXm _), lintegral_map hg (hXm' _)]
    exact (lintegral_add_left (hg.comp (hXm ((k + i : ℕ) + 1))) _).le

/-- The bracketing numbers in `L₁` are monotone in the measure. -/
theorem bracketingNumber_mono_measure {𝒴 : Type*} [MeasurableSpace 𝒴] {P Q : Measure 𝒴} (h : P ≤ Q) (ε : ℝ≥0∞) (𝓕 : Set (𝒴 → ℝ)) :
    bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 P) ε 𝓕 ≤
      bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q) ε 𝓕 := by
  by_cases htop : bracketingNumber MeasurableBracket (fun l u => eLpNorm (u - l) 1 Q) ε 𝓕 = ⊤
  · rw [htop]; exact le_top
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top htop
  have h1 : IsBracketCover MeasurableBracket (fun l u => eLpNorm (u - l) 1 P) ε 𝓕 b :=
    ⟨fun i => ⟨(hb.1 i).1, (hb.1 i).2.1, (eLpNorm_mono_measure _ h).trans_lt (hb.1 i).2.2⟩, hb.2⟩
  exact (iInf₂_le _ ⟨b, h1⟩).trans (ENat.natCast_toNat htop).le

/-- **The Donsker theorem with brackets in `L₁` of the measure of an independent copy.** The copy `X'` has the distribution of
the sequence, is independent of the variables up to time zero, and agrees with the sequence from time `k` on, except with
probability at most `b k`. -/
theorem exists_weakConv_empProcLInfOf_of_lintegral_bracketing_independentCopyMeasure {𝒢 ℱ : ℕ → MeasurableSpace Ω} {b : ℕ → ℝ}
    {𝓕 : Set (𝒳 → ℝ)} (hX : IsAbsolutelyRegular μ 𝒢 ℱ (fun n : ℕ => X n) b) (hb : Summable b)
    (hXm : ∀ i, Measurable (X i)) (hXm' : ∀ i, Measurable (X' i))
    (hst : μ.map (fun ω i => X (i + 1) ω) = μ.map fun ω i => X i ω)
    (hlaw : μ.map (fun ω i => X' i ω) = μ.map fun ω i => X i ω)
    (hind : IndepFun (fun ω (i : {i : ℤ // i ≤ 0}) => X i ω) (fun ω i => X' i ω) μ)
    (hcoup : ∀ k : ℕ, 1 ≤ k → μ {ω | ∃ i : ℕ, k ≤ i ∧ X i ω ≠ X' i ω} ≤ ENNReal.ofReal (b k))
    (hne : 𝓕.Nonempty) (hfm : ∀ f ∈ 𝓕, Measurable f) {M : ℝ} (hfM : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ M)
    (hJ : ∫⁻ ε in Ioc (0 : ℝ) 1, entropyIntegrand (bracketingNumber MeasurableBracket
      (fun l u => eLpNorm (u - l) 1 (independentCopyMeasure μ X X')) (ENNReal.ofReal ε) 𝓕) * ENNReal.ofReal (√ε)⁻¹ ≠ ∞) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (X (0 : ℕ))) 𝓕) (ν : Measure (LInf 𝓕)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (X (0 : ℕ))) hB fun i : Fin n => X (i : ℕ) ω) atTop ν ∧
      ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
        multivariateGaussian 0 (longRunCovariance (lagCovariance μ (fun n : ℕ => X n) fun j => (φ j).1)) := by
  have hstN : IsStationary μ fun n : ℕ => X n := by
    have hr : Measurable fun (x : ℤ → 𝒳) (n : ℕ) => x n := by fun_prop
    have h := congrArg (Measure.map fun (x : ℤ → 𝒳) (n : ℕ) => x n) hst
    rw [Measure.map_map hr (measurable_pi_iff.2 fun i => hXm _), Measure.map_map hr (measurable_pi_iff.2 fun i => hXm _)] at h
    exact h
  have hfin : IsFiniteMeasure (lagSum μ (fun n : ℕ => X n) (independentCopyLag μ X X')) := by
    refine ⟨?_⟩
    have h1 : ∀ k, independentCopyLag μ X X' k univ ≤ 2 * ENNReal.ofReal (b (k + 1)) := fun k => by
      rw [independentCopyLag, _root_.add_apply, Measure.map_apply (hXm _) .univ, Measure.map_apply (hXm' _) .univ, preimage_univ,
        preimage_univ, Measure.restrict_apply_univ, two_mul]
      have h2 : μ {ω | X (k + 1) ω ≠ X' (k + 1) ω} ≤ ENNReal.ofReal (b (k + 1)) :=
        (measure_mono (t := {ω | ∃ i : ℕ, k + 1 ≤ i ∧ X i ω ≠ X' i ω}) fun ω hω => ⟨k + 1, le_rfl, by simpa using hω⟩).trans
          (hcoup (k + 1) (by omega))
      exact add_le_add h2 h2
    rw [lagSum, _root_.add_apply, Measure.sum_apply _ .univ]
    refine ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, (tsum_le_tsum h1).trans_lt ?_⟩
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) ((summable_nat_add_iff 1).2 hb).tsum_ofReal_ne_top.lt_top
  obtain ⟨N, hN, hsum⟩ := exists_bracketingNumber_le_of_lintegral_ne_top hJ
  exact exists_weakConv_empProcLInfOf_of_bracketing_lagSum (hasBlockCoupling_independentCopyLag hXm hXm' hst hlaw hind) hX hstN hb hne hfm
    hfM (fun j => (bracketingNumber_mono_measure lagSum_le_independentCopyMeasure _ _).trans (hN j)) hsum

end DependentEmpiricalProcess
