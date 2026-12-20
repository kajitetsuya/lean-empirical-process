/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodUniform
import EmpiricalProcess.Weak.ConditionalWeakConvergence

/-!
# Conditional asymptotic measurability in the conditional delta method

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.3,
pp. 523–526: the second lines of displays (3.10.9)–(3.10.10), the conclusions accompanying
Theorems 3.10.11 (in outer probability) and 3.10.13 (outer almost surely). The first lines are in
`Statistics/DeltaMethod.lean`.

## The model

The data live on `(Ω_n, μ_n)` (on one probability space `(Ω, μ)` for the almost sure statements),
the weights on `(W_n, ξ_n)`, and the joint law is the product `μ_n ⊗ ξ_n` (the book's convention
for outer expectations of bootstrap quantities, §3.7, p. 493). For a map `T(ω, w)` the stars of
(3.10.9)–(3.10.10) are the minimal measurable majorant and the maximal measurable minorant with
respect to data and weights jointly (as in Theorem 3.7.2, p. 494), and `E_M` integrates over the
weights for fixed data: `condCoverGap μ ν T ω = E_M T*(ω) − E_M T_*(ω)`. Encoding: the covers are
the `[0, ∞]`-valued `measurableCover`, `measurableMinorant` of `T + 1`, as in
`ProdCondWeakConvOuterAS`; for `T = h(Y)` with `h ∈ BL₁` the shift cancels.

* `CondAsymptoticallyMeasurableOuterProb`: the second line in outer probability,
  `P*(E_M h(Ŷ_n)* − E_M h(Ŷ_n)_* > ε) → 0` for every `h ∈ BL₁` and `ε > 0`.
* `CondAsymptoticallyMeasurableAS`: the second line almost surely (equivalently outer almost
  surely: the gaps are measurable in the data for σ-finite weight laws,
  `measurable_condCoverGap`); `prodCondWeakConvOuterAS_iff` identifies it with
  the second clause of `ProdCondWeakConvOuterAS`.

## Main declarations

* `HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights`: Theorem 3.10.11,
  second line, for a directional derivative continuous on `D` and additive on `D₀`; the book's
  form `HadamardDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableOuterProb`.
* `UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights`: Theorem 3.10.13, second line,
  for a derivative continuous on `D`; the book's form
  `UniformHadamardDirDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableAS`.
* Tools: `condCoverGap_ae_le_of_sandwich` and `exists_sandwich_lintegral_le_condCoverGap`
  (measurable sandwiches and the gap), `condCoverGap_ae_eq_zero_of_measurable`,
  `condAsymptoticallyMeasurableOuterProb_of_measurable`,
  `condAsymptoticallyMeasurableAS_of_measurable` (jointly measurable maps),
  `exists_lipschitz_approx_of_isCompact` (Lipschitz approximation near a compact set by an
  infimal convolution), `truncInfDist_props`, `integral_truncInfDist_le`,
  `lintegral_ofReal_le_integral_add_dBL`, the transfer bound `condCoverGap_ae_le_of_approx`,
  `transferBound_le_ofReal`, and `HadamardDirDiff.exists_eventually_dist_le_of_additive` (the
  remainder bound of Theorem 3.10.11).

## Proof

The book's proofs bound only the first line of (3.10.10) (through (3.10.16), p. 525); the second
line is not argued there. It is proved here directly. For `h ∈ BL₁(E)` and a compact `K₀ ⊆ D₀`
carrying most of the mass of the limit, `h ∘ φ'` is approximated near `K₀` by a Lipschitz `G`;
outside a set of data points of small outer probability, `|h(r_n(φ(P̂_n) − φ(P_n))) − G(r_n(P̂_n −
P_n))| ≤ a + 2f(r_n(P̂_n − P_n))` with `f = min(1, d(·, K₀)/c)`. A measurable sandwich of
`h(r_n(φ(P̂_n) − φ(P_n)))` assembled from those of `G(r_n(P̂_n − P_n))` and `f(r_n(P̂_n − P_n))`
bounds the gap by the two gaps of the hypothesis, `2a`, `E_M f(r_n(P̂_n − P_n))`, which the first
line of (3.10.9) controls, and `4 · 1_B` for a measurable hull `B` of the bad data points. The
derivative need only be continuous on `D` (no Lipschitz or linearity condition).

## Deviations and limitations

* As for the first lines: general rates `r_n → ∞` and general weight laws; the derivative is a
  total map continuous on `D` (the book reduces to this case by Problem 3.10.18, which is not
  applied here); "`G` separable (tight) with values in `D₀`" is used as "`L` concentrated on
  compacts inside `D₀`" (stronger than the book's "separable" unless `D` is complete, where it
  follows by Ulam's theorem).
* The values `P_n(ω), P̂_n(ω, w) ∈ D_φ` for every `ω, w` are the book's hypothesis ("maps with
  values in `D_φ`"); here they are needed only for all large `n`. (The first-line theorems need
  them only almost everywhere; the second-line argument builds measurable majorants on the
  product, where a non-measurable exceptional set with null sections need not be null.)
* The sections `w ↦ P̂_n(ω, w)` are assumed `ξ_n`-a.e. measurable, so that the first line of
  (3.10.9) is a statement about the laws `ξ_n ∘ (r_n(P̂_n − P_n))⁻¹`.
* Comparison with joint asymptotic measurability on the product (`AsymptoticallyMeasurable` for
  `μ_n ⊗ ξ_n`, the form of Theorem 3.7.1 (iii)): the mean over the data of the conditional gap
  is at most the joint gap `E*h − E_*h` (`lintegral_condCoverGap_le`), so joint asymptotic
  measurability implies `CondAsymptoticallyMeasurableOuterProb`
  (`condAsymptoticallyMeasurableOuterProb_of_asymptoticallyMeasurable`,
  `ProdCondWeakConvOuterProb.condAsymptoticallyMeasurableOuterProb`). The converse, for `BL₁`
  test functions, and the characterization of `ProdCondWeakConvOuterProb` through the first line
  and the conditional second line, with a counterexample for bounded continuous test functions
  without the first line, are in `Statistics/DeltaMethodRateMeasurable.lean`.
* The second line of (3.10.10) for Theorem 3.10.15 (Fréchet differentiability with a rate) is in
  `Statistics/DeltaMethodRateMeasurable.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section Gap

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]

/-- The conditional cover gap `E_M T* − E_M T_*` at the data point `ω`, for a real map `T` of the
data `ω` and the weights `w` on the product space `(Ω × W, μ ⊗ ν)`: the stars are the minimal
measurable majorant and the maximal measurable minorant with respect to `μ ⊗ ν` (data and weights
jointly), and `E_M` is the integral over the weights for fixed data. Encoding: the covers are
those of the `[0, ∞]`-valued map `T + 1` (`measurableCover`, `measurableMinorant`), as in
`ProdCondWeakConvOuterAS`; for `−1 ≤ T ≤ 1` (the case `T = h(Y)` with `h ∈ BL₁`) the shift
cancels in the difference, and the truncated subtraction agrees with the real one
(`condCoverGap_eq_lintegral_sub`). -/
noncomputable def condCoverGap (μ : Measure Ω) (ν : Measure W) (T : Ω × W → ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  (∫⁻ w, measurableCover (μ.prod ν) (fun p => ENNReal.ofReal (T p + 1)) (ω, w) ∂ν) -
    ∫⁻ w, measurableMinorant (μ.prod ν) (fun p => ENNReal.ofReal (T p + 1)) (ω, w) ∂ν

variable {μ : Measure Ω} {ν : Measure W}

/-- The gap is the integral of the pointwise difference of the cover and the minorant, at every
data point (a finite weight measure). -/
theorem condCoverGap_eq_lintegral_sub [IsFiniteMeasure ν] {T : Ω × W → ℝ}
    (hT : ∀ p, T p ≤ 1) (ω : Ω) :
    condCoverGap μ ν T ω = ∫⁻ w, (measurableCover (μ.prod ν)
      (fun p => ENNReal.ofReal (T p + 1)) (ω, w) - measurableMinorant (μ.prod ν)
        (fun p => ENNReal.ofReal (T p + 1)) (ω, w)) ∂ν := by
  set T' : Ω × W → ℝ≥0∞ := fun p => ENNReal.ofReal (T p + 1)
  have hM := measurable_measurableMinorant (μ.prod ν) T'
  have hM2 : ∀ p, measurableMinorant (μ.prod ν) T' p ≤ 2 := fun p =>
    (measurableMinorant_le _ _ p).trans <| by
      simpa [T'] using ENNReal.ofReal_le_ofReal (show T p + 1 ≤ 2 by linarith [hT p])
  refine (lintegral_sub (hM.comp measurable_prodMk_left) ?_ (Eventually.of_forall fun w =>
    (measurableMinorant_le _ _ _).trans (le_measurableCover _ _ _))).symm
  refine ne_top_of_le_ne_top (b := ∫⁻ _w, (2 : ℝ≥0∞) ∂ν) ?_ (lintegral_mono fun w => hM2 _)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top ν univ)

/-- The gap is a measurable function of the data (an s-finite weight measure). -/
theorem measurable_condCoverGap [SFinite ν] (T : Ω × W → ℝ) :
    Measurable (condCoverGap μ ν T) :=
  ((measurable_measurableCover _ _).lintegral_prod_right').sub
    ((measurable_measurableMinorant _ _).lintegral_prod_right')

/-- **Measurable sandwiches bound the gap**: if `V ≤ T ≤ U` with `U, V` measurable on the product,
then `E_M T* − E_M T_* ≤ E_M (U − V)` for almost every data point. -/
theorem condCoverGap_ae_le_of_sandwich [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T U V : Ω × W → ℝ} (hU : Measurable U) (hV : Measurable V) (hVT : ∀ p, V p ≤ T p)
    (hTU : ∀ p, T p ≤ U p) :
    ∀ᵐ ω ∂μ, condCoverGap μ ν T ω ≤ ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν := by
  set T' : Ω × W → ℝ≥0∞ := fun p => ENNReal.ofReal (T p + 1)
  have h1 : measurableCover (μ.prod ν) T' ≤ᵐ[μ.prod ν] fun p => ENNReal.ofReal (U p + 1) :=
    measurableCover_ae_le (hU.add_const 1).ennreal_ofReal
      (Eventually.of_forall fun p => ENNReal.ofReal_le_ofReal (by linarith [hTU p]))
  have h2 : (fun p => ENNReal.ofReal (V p + 1)) ≤ᵐ[μ.prod ν]
      measurableMinorant (μ.prod ν) T' :=
    ae_le_measurableMinorant (hV.add_const 1).ennreal_ofReal
      (Eventually.of_forall fun p => ENNReal.ofReal_le_ofReal (by linarith [hVT p]))
  filter_upwards [Measure.ae_ae_of_ae_prod h1, Measure.ae_ae_of_ae_prod h2] with ω h1ω h2ω
  unfold condCoverGap
  rw [tsub_le_iff_right]
  have hUV : Measurable fun w => ENNReal.ofReal (U (ω, w) - V (ω, w)) :=
    ((hU.comp measurable_prodMk_left).sub (hV.comp measurable_prodMk_left)).ennreal_ofReal
  calc ∫⁻ w, measurableCover (μ.prod ν) T' (ω, w) ∂ν
      ≤ ∫⁻ w, ENNReal.ofReal (U (ω, w) + 1) ∂ν := lintegral_mono_ae h1ω
    _ ≤ ∫⁻ w, (ENNReal.ofReal (U (ω, w) - V (ω, w)) + ENNReal.ofReal (V (ω, w) + 1)) ∂ν :=
        lintegral_mono fun w => by
          calc ENNReal.ofReal (U (ω, w) + 1)
              = ENNReal.ofReal ((U (ω, w) - V (ω, w)) + (V (ω, w) + 1)) := by congr 1; ring
            _ ≤ _ := ENNReal.ofReal_add_le
    _ = ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν +
          ∫⁻ w, ENNReal.ofReal (V (ω, w) + 1) ∂ν := lintegral_add_left hUV _
    _ ≤ _ := add_le_add le_rfl (lintegral_mono_ae h2ω)

/-- **Measurable sandwiches attaining the gap**: for `|T| ≤ 1` there are measurable `V ≤ T ≤ U`
on the product with `E_M (U − V) ≤ E_M T* − E_M T_*` at every data point (the cover and the
minorant themselves, truncated and shifted back), with values in `[−1, 1]`. -/
theorem exists_sandwich_lintegral_le_condCoverGap [IsFiniteMeasure ν] (μ : Measure Ω)
    {T : Ω × W → ℝ} (hT : ∀ p, |T p| ≤ 1) :
    ∃ U V : Ω × W → ℝ, Measurable U ∧ Measurable V ∧ (∀ p, V p ≤ T p) ∧ (∀ p, T p ≤ U p) ∧
      (∀ p, |U p| ≤ 1) ∧ (∀ p, |V p| ≤ 1) ∧
      ∀ ω, ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν ≤ condCoverGap μ ν T ω := by
  set T' : Ω × W → ℝ≥0∞ := fun p => ENNReal.ofReal (T p + 1) with hT'
  set C := measurableCover (μ.prod ν) T' with hCdef
  set M := measurableMinorant (μ.prod ν) T' with hMdef
  have hC : Measurable C := measurable_measurableCover _ _
  have hM : Measurable M := measurable_measurableMinorant _ _
  have hT1 : ∀ p, 0 ≤ T p + 1 := fun p => by linarith [neg_abs_le (T p), hT p]
  have hT2 : ∀ p, T p + 1 ≤ 2 := fun p => by linarith [le_abs_self (T p), hT p]
  have hT'2 : ∀ p, T' p ≤ 2 := fun p => by
    simpa [hT'] using ENNReal.ofReal_le_ofReal (hT2 p)
  have hMle : ∀ p, M p ≤ T' p := measurableMinorant_le _ _
  have hCge : ∀ p, T' p ≤ C p := le_measurableCover _ _
  have hMt : ∀ p, M p ≠ ⊤ := fun p => ne_top_of_le_ne_top (by norm_num) ((hMle p).trans (hT'2 p))
  have hmint : ∀ p, min (C p) 2 ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top (by norm_num) (min_le_right _ _)
  refine ⟨fun p => (min (C p) 2).toReal - 1, fun p => (M p).toReal - 1,
    ((hC.min measurable_const).ennreal_toReal).sub_const 1, hM.ennreal_toReal.sub_const 1,
    fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun ω => ?_⟩
  · have := ENNReal.toReal_le_of_le_ofReal (hT1 p) (hMle p)
    linarith
  · have h : T' p ≤ min (C p) 2 := le_min (hCge p) (hT'2 p)
    have := ENNReal.toReal_mono (hmint p) h
    rw [hT', ENNReal.toReal_ofReal (hT1 p)] at this
    linarith
  · have h1 := ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((min_le_right (C p) 2).trans (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal 2 by simp))
    have h0 := (min (C p) 2).toReal_nonneg
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (((hMle p).trans (hT'2 p)).trans (show (2 : ℝ≥0∞) ≤ ENNReal.ofReal 2 by simp))
    have h0 := (M p).toReal_nonneg
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have hsub : ∀ w, ENNReal.ofReal ((min (C (ω, w)) 2).toReal - 1 - ((M (ω, w)).toReal - 1)) ≤
        C (ω, w) - M (ω, w) := by
      intro w
      rw [show (min (C (ω, w)) 2).toReal - 1 - ((M (ω, w)).toReal - 1) =
        (min (C (ω, w)) 2).toReal - (M (ω, w)).toReal by ring]
      rcases le_or_gt (M (ω, w)) (min (C (ω, w)) 2) with hle | hlt
      · rw [← ENNReal.toReal_sub_of_le hle (hmint _),
          ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hmint _) tsub_le_self)]
        exact tsub_le_tsub_right (min_le_left _ _) _
      · have : (min (C (ω, w)) 2).toReal ≤ (M (ω, w)).toReal :=
          ENNReal.toReal_mono (hMt _) hlt.le
        rw [ENNReal.ofReal_of_nonpos (by linarith)]
        exact zero_le
    calc ∫⁻ w, ENNReal.ofReal ((min (C (ω, w)) 2).toReal - 1 - ((M (ω, w)).toReal - 1)) ∂ν
        ≤ ∫⁻ w, (C (ω, w) - M (ω, w)) ∂ν := lintegral_mono hsub
      _ = condCoverGap μ ν T ω :=
          (condCoverGap_eq_lintegral_sub (fun p => by linarith [le_abs_self (T p), hT p]) ω).symm

/-- For a jointly measurable map the gap vanishes at almost every data point. -/
theorem condCoverGap_ae_eq_zero_of_measurable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : Ω × W → ℝ} (hT : Measurable T) : ∀ᵐ ω ∂μ, condCoverGap μ ν T ω = 0 := by
  filter_upwards [condCoverGap_ae_le_of_sandwich (ν := ν) hT hT (fun _ => le_rfl)
    (fun _ => le_rfl)] with ω hω
  simpa using hω

/-- **Tonelli for the gap**: the mean of the conditional gap over the data is at most the joint
gap `E*T − E_*T` of outer and inner expectations on the product (bounded `T`). -/
theorem lintegral_condCoverGap_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω × W → ℝ} (hT : IsBoundedMap T) :
    ∫⁻ ω, condCoverGap μ ν T ω ∂μ ≤
      ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  obtain ⟨M, hM⟩ := hT.le
  obtain ⟨M', hM'⟩ := hT.neg.le
  obtain ⟨_, ⟨U, ⟨hUm, hUi, hTU⟩, rfl⟩, hU⟩ := exists_lt_of_csInf_lt
    (majorants_nonempty (μ := μ.prod ν) hM)
    (lt_add_of_pos_right (outerExp (μ.prod ν) T) hε2)
  obtain ⟨_, ⟨U', ⟨hUm', hUi', hTU'⟩, rfl⟩, hU'⟩ := exists_lt_of_csInf_lt
    (majorants_nonempty (μ := μ.prod ν) hM')
    (lt_add_of_pos_right (outerExp (μ.prod ν) fun p => -T p) hε2)
  have hS := condCoverGap_ae_le_of_sandwich (μ := μ) (ν := ν) (T := T) hUm hUm'.neg
    (fun p => by show -U' p ≤ T p; have := hTU' p; dsimp only at this; linarith) hTU
  have hm : Measurable fun p : Ω × W => ENNReal.ofReal (U p - (-U') p) :=
    (hUm.sub hUm'.neg).ennreal_ofReal
  calc ∫⁻ ω, condCoverGap μ ν T ω ∂μ
      ≤ ∫⁻ ω, ∫⁻ w, ENNReal.ofReal (U (ω, w) - (-U') (ω, w)) ∂ν ∂μ := lintegral_mono_ae hS
    _ = ∫⁻ p, ENNReal.ofReal (U p - (-U') p) ∂(μ.prod ν) :=
        (lintegral_prod _ hm.aemeasurable).symm
    _ = ENNReal.ofReal (∫ p, (U p - (-U') p) ∂(μ.prod ν)) :=
        (ofReal_integral_eq_lintegral_ofReal (hUi.sub hUi'.neg) (Eventually.of_forall fun p => by
          have := hTU p; have := hTU' p; dsimp only at this
          show (0 : ℝ) ≤ U p - -U' p; linarith)).symm
    _ ≤ ENNReal.ofReal (outerExp (μ.prod ν) T - innerExp (μ.prod ν) T + ε) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub hUi hUi'.neg,
          show (∫ a, (-U') a ∂(μ.prod ν)) = -∫ a, U' a ∂(μ.prod ν) from integral_neg _]
        simp only [innerExp]
        linarith
    _ ≤ _ := by
        refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_coe_nnreal]

end Gap

/-! ### The second lines of (3.10.9)–(3.10.10) -/

section Defs

variable {ι : Type*} {W : ι → Type*} [∀ i, MeasurableSpace (W i)] {D : Type*}
  [PseudoMetricSpace D]

/-- **Conditional asymptotic measurability in outer probability**, the second line of displays
(3.10.9)–(3.10.10) of van der Vaart and Wellner (2023), p. 523, in outer probability: for every
`h ∈ BL₁`, `E_M h(Ŷᵢ)* − E_M h(Ŷᵢ)_* → 0` in outer probability, where the stars are the measurable
cover and minorant with respect to the data and the weights jointly, on the product of the data
space `(Ωᵢ, μᵢ)` and the weight space `(Wᵢ, ξᵢ)` (`condCoverGap`). Outer probabilities are
measures of arbitrary sets. -/
def CondAsymptoticallyMeasurableOuterProb {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (ξ : ∀ i, Measure (W i)) (Y : ∀ i, Ω i → W i → D)
    (l : Filter ι) : Prop :=
  ∀ h ∈ BL1 D, ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ENNReal.ofReal ε <
    condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω}) l (𝓝 0)

/-- **Conditional asymptotic measurability almost surely**, the second line of displays
(3.10.9)–(3.10.10) of van der Vaart and Wellner (2023), p. 523, outer almost surely, with the data
on one probability space `(Ω, μ)`: for every `h ∈ BL₁`, `E_M h(Ŷᵢ)* − E_M h(Ŷᵢ)_* → 0` almost
surely, the stars taken with respect to data and weights jointly (`condCoverGap`). The gap is a
measurable function of the data for σ-finite weight laws (`measurable_condCoverGap`), so
almost sure and outer almost sure convergence agree; `∀ᵐ` is used. This is the second clause of
`ProdCondWeakConvOuterAS` (`prodCondWeakConvOuterAS_iff`). For an uncountable index set the
statement depends on the chosen versions of the covers (the library's fixed `measurableCover`,
`measurableMinorant`), since an uncountable union of null sets need not be null; the book and the
theorems here use sequences. -/
def CondAsymptoticallyMeasurableAS {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : ∀ i, Measure (W i)) (Y : ∀ i, Ω → W i → D) (l : Filter ι) : Prop :=
  ∀ h ∈ BL1 D, ∀ᵐ ω ∂μ, Tendsto (fun i => condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω)
    l (𝓝 0)

theorem prodCondWeakConvOuterAS_iff {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {ξ : ∀ i, Measure (W i)} {Y : ∀ i, Ω → W i → D} {l : Filter ι}
    {L : Measure D} : ProdCondWeakConvOuterAS μ ξ Y l L ↔
      TendstoAlmostUniformly μ (fun i ω => condBLDist (ξ i) (Y i) L ω) l (fun _ => 0) ∧
        CondAsymptoticallyMeasurableAS μ ξ Y l :=
  Iff.rfl

/-- Jointly measurable maps are conditionally asymptotically measurable in outer probability
(the gaps vanish almost surely). -/
theorem condAsymptoticallyMeasurableOuterProb_of_measurable [MeasurableSpace D]
    [OpensMeasurableSpace D] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)] {ξ : ∀ i, Measure (W i)}
    [∀ i, IsFiniteMeasure (ξ i)] {Y : ∀ i, Ω i → W i → D}
    (hY : ∀ i, Measurable fun p : Ω i × W i => Y i p.1 p.2) {l : Filter ι} :
    CondAsymptoticallyMeasurableOuterProb μ ξ Y l := by
  intro h hh ε _
  have h0 : ∀ i, μ i {ω | ENNReal.ofReal ε <
      condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω} = 0 := fun i => by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1
      (condCoverGap_ae_eq_zero_of_measurable (μ := μ i) (ν := ξ i)
        (T := fun p => h (Y i p.1 p.2)) (hh.2.continuous.measurable.comp (hY i))))
    intro h0
    simp only [mem_ofPred_eq] at hω
    rw [h0] at hω
    exact ENNReal.not_lt_zero hω
  simp only [h0]
  exact tendsto_const_nhds

/-- Jointly measurable maps are conditionally asymptotically measurable almost surely. -/
theorem condAsymptoticallyMeasurableAS_of_measurable [MeasurableSpace D]
    [OpensMeasurableSpace D] [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : ∀ i, Measure (W i)} [∀ i, IsFiniteMeasure (ξ i)]
    {Y : ∀ i, Ω → W i → D} (hY : ∀ i, Measurable fun p : Ω × W i => Y i p.1 p.2)
    {l : Filter ι} : CondAsymptoticallyMeasurableAS μ ξ Y l := by
  intro h hh
  filter_upwards [ae_all_iff.2 fun i => condCoverGap_ae_eq_zero_of_measurable (μ := μ)
    (ν := ξ i) (T := fun p => h (Y i p.1 p.2)) (hh.2.continuous.measurable.comp (hY i))]
    with ω hω
  simp only [hω]
  exact tendsto_const_nhds

/-- **Joint asymptotic measurability gives the second line in outer probability**: if `Ŷᵢ` is
asymptotically measurable on the products `μᵢ ⊗ ξᵢ` (Definition 1.3.7; the second clause of
`ProdCondWeakConvOuterProb`, Theorem 3.7.1 (iii)), then it is conditionally asymptotically
measurable in outer probability: by `lintegral_condCoverGap_le` and Markov's inequality. -/
theorem condAsymptoticallyMeasurableOuterProb_of_asymptoticallyMeasurable [MeasurableSpace D]
    [OpensMeasurableSpace D] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {ξ : ∀ i, Measure (W i)}
    [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω i → W i → D} {l : Filter ι}
    (hY : AsymptoticallyMeasurable (Ω := fun i => Ω i × W i) (fun i => (μ i).prod (ξ i))
      (fun i p => Y i p.1 p.2) l) :
    CondAsymptoticallyMeasurableOuterProb μ ξ Y l := by
  intro h hh ε hε
  have hlim : Tendsto (fun i => outerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2)) -
      innerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2))) l (𝓝 0) := hY (BL1.toBCF hh)
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  have hb : ∀ i, μ i {ω | ENNReal.ofReal ε < condCoverGap (μ i) (ξ i)
      (fun p => h (Y i p.1 p.2)) ω} ≤ ENNReal.ofReal (outerExp ((μ i).prod (ξ i))
        (fun p => h (Y i p.1 p.2)) - innerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2))) /
          ENNReal.ofReal ε := fun i => by
    calc μ i {ω | ENNReal.ofReal ε < condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω}
        ≤ μ i {ω | ENNReal.ofReal ε ≤ condCoverGap (μ i) (ξ i)
          (fun p => h (Y i p.1 p.2)) ω} := measure_mono (by
          intro ω hω; simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω)
      _ ≤ (∫⁻ ω, condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω ∂μ i) /
          ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div (measurable_condCoverGap _).aemeasurable hε'
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (outerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2)) -
          innerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2))) / ENNReal.ofReal ε := by
        gcongr
        exact lintegral_condCoverGap_le ⟨1, fun p => hh.1 _⟩
  have ht : Tendsto (fun i => ENNReal.ofReal (outerExp ((μ i).prod (ξ i))
      (fun p => h (Y i p.1 p.2)) - innerExp ((μ i).prod (ξ i)) (fun p => h (Y i p.1 p.2))) /
        ENNReal.ofReal ε) l (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hlim) (Or.inr hε')
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

/-- The product-space conditional weak convergence of Theorems 2.9.6 and 3.7.1 (iii)
(`ProdCondWeakConvOuterProb`) gives the second line of (3.10.9) in outer probability. -/
theorem ProdCondWeakConvOuterProb.condAsymptoticallyMeasurableOuterProb [MeasurableSpace D]
    [OpensMeasurableSpace D] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)]
    {Y : ∀ i, Ω → W i → D} {l : Filter ι} {L : Measure D}
    (hY : ProdCondWeakConvOuterProb μ ξ Y l L) :
    CondAsymptoticallyMeasurableOuterProb (fun _ => μ) ξ Y l :=
  condAsymptoticallyMeasurableOuterProb_of_asymptoticallyMeasurable hY.2

/-- Maps uniformly close to (possibly moving) centres (`d(Ŷᵢ, yᵢ) ≤ δᵢ → 0` everywhere) are
conditionally asymptotically measurable in outer probability, with no measurability: constant
sandwiches `h(yᵢ) ± δᵢ` bound the gap by `2δᵢ`. -/
theorem condAsymptoticallyMeasurableOuterProb_of_dist_le {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {ξ : ∀ i, Measure (W i)} [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω i → W i → D}
    {l : Filter ι} {y : ι → D} {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0))
    (hY : ∀ i ω w, dist (Y i ω w) (y i) ≤ δ i) :
    CondAsymptoticallyMeasurableOuterProb μ ξ Y l := by
  intro h hh ε hε
  have hgap : ∀ i, ∀ᵐ ω ∂μ i, condCoverGap (μ i) (ξ i) (fun p => h (Y i p.1 p.2)) ω ≤
      ENNReal.ofReal (2 * δ i) := fun i => by
    have hd : ∀ p : Ω i × W i, |h (Y i p.1 p.2) - h (y i)| ≤ δ i := fun p => by
      have := hh.2.dist_le_mul (Y i p.1 p.2) (y i)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
      exact this.trans (hY i p.1 p.2)
    filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ i) (ν := ξ i)
      (T := fun p => h (Y i p.1 p.2)) (U := fun _ => h (y i) + δ i) (V := fun _ => h (y i) - δ i)
      measurable_const measurable_const (fun p => by linarith [(abs_le.1 (hd p)).1])
      (fun p => by linarith [(abs_le.1 (hd p)).2])] with ω hω
    refine hω.trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
    congr 1; ring
  have hev : ∀ᶠ i in l, 2 * δ i < ε :=
    (hδ.const_mul 2).eventually (gt_mem_nhds (show 2 * 0 < ε by linarith))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with i hi
  refine (measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hgap i))).symm
  intro hle
  exact absurd (lt_of_lt_of_le hω hle) (not_lt.2 (ENNReal.ofReal_le_ofReal hi.le))

/-- Maps uniformly close to (possibly moving) centres are conditionally asymptotically measurable
almost surely (countable index set). -/
theorem condAsymptoticallyMeasurableAS_of_dist_le [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ∀ i, Measure (W i)}
    [∀ i, IsProbabilityMeasure (ξ i)] {Y : ∀ i, Ω → W i → D} {l : Filter ι} {y : ι → D}
    {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝 0)) (hY : ∀ i ω w, dist (Y i ω w) (y i) ≤ δ i) :
    CondAsymptoticallyMeasurableAS μ ξ Y l := by
  intro h hh
  have hgap : ∀ i, ∀ᵐ ω ∂μ, condCoverGap μ (ξ i) (fun p => h (Y i p.1 p.2)) ω ≤
      ENNReal.ofReal (2 * δ i) := fun i => by
    have hd : ∀ p : Ω × W i, |h (Y i p.1 p.2) - h (y i)| ≤ δ i := fun p => by
      have := hh.2.dist_le_mul (Y i p.1 p.2) (y i)
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at this
      exact this.trans (hY i p.1 p.2)
    filter_upwards [condCoverGap_ae_le_of_sandwich (μ := μ) (ν := ξ i)
      (T := fun p => h (Y i p.1 p.2)) (U := fun _ => h (y i) + δ i) (V := fun _ => h (y i) - δ i)
      measurable_const measurable_const (fun p => by linarith [(abs_le.1 (hd p)).1])
      (fun p => by linarith [(abs_le.1 (hd p)).2])] with ω hω
    refine hω.trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
    congr 1; ring
  filter_upwards [ae_all_iff.2 hgap] with ω hω
  have h0 : Tendsto (fun i => ENNReal.ofReal (2 * δ i)) l (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hδ.const_mul 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hω

end Defs

/-! ### Tools -/

section Tools

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lipschitz approximation near a compact set** (by an infimal convolution
`G(x) = inf_y (g(y) + k d(x, y))`): a function `g` bounded by `1` and continuous at the points of
a compact `K` is approximated within `ε`, on an open enlargement `K^ρ`, by a `k`-Lipschitz
function `G` bounded by `1` (so `G / k ∈ BL₁`, `k ≥ 1`). -/
theorem exists_lipschitz_approx_of_isCompact {g : X → ℝ} (hg : ∀ x, |g x| ≤ 1) {K : Set X}
    (hK : IsCompact K) (hgc : ∀ k ∈ K, ContinuousAt g k) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ k : ℝ, 1 ≤ k ∧ ∃ G : X → ℝ, (fun x => G x / k) ∈ BL1 X ∧ (∀ x, |G x| ≤ 1) ∧
      ∀ x ∈ thickening ρ K, |g x - G x| ≤ ε := by
  obtain ⟨ρ₀, hρ₀, hUC⟩ := exists_pos_forall_dist_lt_of_isCompact hK hgc (half_pos hε)
  set k : ℝ := max 1 (4 / ρ₀) with hkdef
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
  set G : X → ℝ := fun x => ⨅ y, (g y + k * dist x y) with hGdef
  have hbdd : ∀ x, BddBelow (range fun y => g y + k * dist x y) := fun x =>
    ⟨-1, by
      rintro _ ⟨y, rfl⟩
      have := neg_abs_le (g y)
      have := hg y
      have : 0 ≤ k * dist x y := mul_nonneg hk0.le dist_nonneg
      linarith⟩
  have hGle : ∀ x, G x ≤ g x := fun x => by
    have := ciInf_le (hbdd x) x
    simpa using this
  have hGge : ∀ x, -1 ≤ G x := fun x => by
    have : Nonempty X := ⟨x⟩
    refine le_ciInf fun y => ?_
    have := neg_abs_le (g y)
    have := hg y
    have : 0 ≤ k * dist x y := mul_nonneg hk0.le dist_nonneg
    linarith
  have hGlip : ∀ x z, G x ≤ G z + k * dist x z := fun x z => by
    have : Nonempty X := ⟨x⟩
    have : G x - k * dist x z ≤ G z := le_ciInf fun y => by
      have h1 := ciInf_le (hbdd x) y
      have h2 := dist_triangle x z y
      have : k * dist x y ≤ k * dist x z + k * dist z y := by nlinarith
      linarith
    linarith
  refine ⟨ρ₀ / 2, half_pos hρ₀, k, hk1, G, ⟨fun x => ?_, ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · rw [abs_div, abs_of_pos hk0, div_le_one hk0]
    have := hGle x; have := hGge x; have := le_abs_self (g x); have := hg x
    exact (abs_le.2 ⟨by linarith, by linarith⟩).trans hk1
  · refine LipschitzWith.of_dist_le_mul fun x z => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hk0, NNReal.coe_one, one_mul,
      div_le_iff₀ hk0]
    have h1 := hGlip x z
    have h2 := hGlip z x
    rw [dist_comm] at h2
    rw [abs_le]
    constructor <;> nlinarith
  · have := hGle x; have := hGge x; have := le_abs_self (g x); have := hg x
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨k₀, hk₀, hxk⟩ := mem_thickening_iff.1 hx
    have : Nonempty X := ⟨x⟩
    have hlow : g x - ε ≤ G x := le_ciInf fun y => by
      rcases lt_or_ge (dist x y) (ρ₀ / 2) with hxy | hxy
      · have h1 := hUC k₀ hk₀ x (by rw [dist_comm]; linarith)
        have h2 := hUC k₀ hk₀ y (by
          have := dist_triangle k₀ x y
          rw [dist_comm k₀ x] at this
          linarith)
        rw [Real.dist_eq] at h1 h2
        have := (abs_lt.1 h1).1
        have := (abs_lt.1 h2).2
        have : 0 ≤ k * dist x y := mul_nonneg hk0.le dist_nonneg
        linarith
      · have hk4 : 4 / ρ₀ ≤ k := le_max_right _ _
        have : 2 ≤ k * dist x y := by
          calc (2 : ℝ) = 4 / ρ₀ * (ρ₀ / 2) := by field_simp; norm_num
            _ ≤ k * dist x y := mul_le_mul hk4 hxy (by positivity) hk0.le
        have := le_abs_self (g x); have := hg x; have := neg_abs_le (g y); have := hg y
        linarith
    have := hGle x
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The truncated distance `min(1, d(x, K)/c)`: zero on `K`, one off the open enlargement `K^c`,
and `max(1, 1/c)` times a member of `BL₁`. -/
theorem truncInfDist_props {K : Set X} (hK : K.Nonempty) {c : ℝ} (hc : 0 < c) :
    (fun x => min 1 (infDist x K / c) / max 1 (1 / c)) ∈ BL1 X ∧
      (∀ x, 0 ≤ min 1 (infDist x K / c)) ∧ (∀ x, min 1 (infDist x K / c) ≤ 1) ∧
      (∀ x ∈ K, min 1 (infDist x K / c) = 0) ∧
      ∀ x, x ∉ thickening c K → min 1 (infDist x K / c) = 1 := by
  set m : ℝ := max 1 (1 / c) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
  have hnn : ∀ x, 0 ≤ min 1 (infDist x K / c) := fun x =>
    le_min zero_le_one (div_nonneg infDist_nonneg hc.le)
  refine ⟨⟨fun x => ?_, ?_⟩, hnn, fun x => min_le_left _ _, fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_div, abs_of_pos hm0, abs_of_nonneg (hnn x), div_le_one hm0]
    exact (min_le_left _ _).trans hm1
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm0, NNReal.coe_one, one_mul,
      div_le_iff₀ hm0]
    have h1 := abs_min_sub_min_le_max 1 (infDist x K / c) 1 (infDist y K / c)
    rw [sub_self, abs_zero, ← sub_div, abs_div, abs_of_pos hc] at h1
    have h2 : |infDist x K - infDist y K| ≤ dist x y := by
      have := (lipschitz_infDist_pt (s := K)).dist_le_mul x y
      rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
    have h3 : |infDist x K - infDist y K| / c ≤ dist x y * m := by
      rw [div_le_iff₀ hc]
      have : 1 ≤ m * c := by
        have := le_max_right 1 (1 / c)
        rw [← hm] at this
        calc (1 : ℝ) = 1 / c * c := by field_simp
          _ ≤ m * c := mul_le_mul_of_nonneg_right this hc.le
      nlinarith [dist_nonneg (x := x) (y := y)]
    calc _ ≤ max 0 (|infDist x K - infDist y K| / c) := h1
      _ ≤ dist x y * m := max_le (by positivity) h3
  · rw [infDist_zero_of_mem hx, zero_div, min_eq_right zero_le_one]
  · rw [mem_thickening_iff_infDist_lt hK, not_lt] at hx
    exact min_eq_left ((one_le_div hc).2 hx)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The conditional mean of a nonnegative `k BL₁` function of a bootstrap quantity is bounded by
its mean under the limit plus `k d_BL`. -/
theorem lintegral_ofReal_le_integral_add_dBL {W : Type*} [MeasurableSpace W] {ν : Measure W}
    [IsProbabilityMeasure ν] {Z : W → X} (hZ : AEMeasurable Z ν) {L : Measure X}
    [IsProbabilityMeasure L] {f : X → ℝ} {k : ℝ} (hk : 0 < k) (hf : (fun x => f x / k) ∈ BL1 X)
    (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ w, ENNReal.ofReal (f (Z w)) ∂ν ≤ ENNReal.ofReal (∫ x, f x ∂L + k * dBL (ν.map Z) L) := by
  have he : f = fun x => k * (f x / k) := funext fun x => by field_simp
  have hfc : Continuous f := by rw [he]; exact continuous_const.mul hf.2.continuous
  have hint : ∀ ρ : Measure X, IsFiniteMeasure ρ → Integrable f ρ := fun ρ _ => by
    rw [he]; exact (integrable_of_mem_BL1 hf ρ).const_mul k
  rw [← lintegral_map' hfc.measurable.ennreal_ofReal.aemeasurable hZ,
    ← ofReal_integral_eq_lintegral_ofReal (hint _ inferInstance)
      (Eventually.of_forall fun x => hf0 x)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := abs_integral_sub_le_dBL (μ := ν.map Z) (ν := L) hf
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hk, div_le_iff₀ hk] at h
  have := le_abs_self (∫ x, f x ∂(ν.map Z) - ∫ x, f x ∂L)
  nlinarith

/-- The mean under `L` of the truncated distance to a closed `K` is at most `L(Kᶜ)`. -/
theorem integral_truncInfDist_le {L : Measure X} [IsProbabilityMeasure L] {K : Set X}
    (hK : IsClosed K) {c : ℝ} (hc : 0 < c) :
    ∫ x, min 1 (infDist x K / c) ∂L ≤ (L Kᶜ).toReal := by
  have hle : ∀ x, min 1 (infDist x K / c) ≤ Kᶜ.indicator 1 x := fun x => by
    by_cases hx : x ∈ K
    · rw [infDist_zero_of_mem hx, zero_div, min_eq_right zero_le_one,
        indicator_of_notMem (not_not.2 hx)]
    · rw [indicator_of_mem hx]; exact min_le_left _ _
  have hm : Measurable fun x => min 1 (infDist x K / c) :=
    measurable_const.min ((continuous_infDist_pt K).measurable.div_const c)
  calc ∫ x, min 1 (infDist x K / c) ∂L ≤ ∫ x, Kᶜ.indicator 1 x ∂L := by
        refine integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1
          (Eventually.of_forall fun x => ?_)) ((integrable_const (1 : ℝ)).indicator
            hK.measurableSet.compl) hle
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one
          (div_nonneg infDist_nonneg hc.le))]
        exact min_le_left _ _
    _ = (L Kᶜ).toReal := integral_indicator_one hK.measurableSet.compl

end Tools

/-! ### The transfer bound -/

section Transfer

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {μ : Measure Ω} {ν : Measure W}
  {X : Type*} [PseudoMetricSpace X]

/-- **The transfer bound for the gap** (one sample size). Let `Z` be a map of the data and the
weights into `X`, `T` a real map on the product, `G` and `f ≥ 0` functions on `X` that are
`k_G`, `k_f` times members of `BL₁`, `B` a measurable set of data points, `a ≥ 0`, and suppose
`|T − G(Z)| ≤ 2` everywhere and `|T(ω, w) − G(Z(ω, w))| ≤ a + 2 f(Z(ω, w))` for every `ω ∉ B` and
every `w`. Then for almost every `ω`,
`E_M T* − E_M T_* ≤ k_G Δ_G(ω) + 2a + 4 k_f Δ_f(ω) + 4 E_M f(Z(ω, ·)) + 4 · 1_B(ω)`, where
`Δ_G`, `Δ_f` are the gaps of `G(Z)/k_G` and `f(Z)/k_f`. The proof assembles a measurable
sandwich of `T` from the measurable sandwiches of `G(Z)/k_G` and `f(Z)/k_f`. -/
theorem condCoverGap_ae_le_of_approx [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Ω → W → X} {T : Ω × W → ℝ} {G f : X → ℝ} {kG kf a : ℝ} (hkG : 0 < kG)
    (hkf : 0 < kf) (ha : 0 ≤ a) (hG : (fun x => G x / kG) ∈ BL1 X)
    (hf : (fun x => f x / kf) ∈ BL1 X) (hf0 : ∀ x, 0 ≤ f x)
    (hT2 : ∀ ω w, |T (ω, w) - G (Z ω w)| ≤ 2) {B : Set Ω} (hB : MeasurableSet B)
    (hgood : ∀ ω ∉ B, ∀ w, |T (ω, w) - G (Z ω w)| ≤ a + 2 * f (Z ω w)) :
    ∀ᵐ ω ∂μ, condCoverGap μ ν T ω ≤
      ENNReal.ofReal kG * condCoverGap μ ν (fun p => G (Z p.1 p.2) / kG) ω +
        ENNReal.ofReal (2 * a) +
        4 * (ENNReal.ofReal kf * condCoverGap μ ν (fun p => f (Z p.1 p.2) / kf) ω) +
        4 * B.indicator 1 ω + 4 * ∫⁻ w, ENNReal.ofReal (f (Z ω w)) ∂ν := by
  obtain ⟨U₁, V₁, hU₁, hV₁, hV₁T, hTU₁, -, -, hI₁⟩ := exists_sandwich_lintegral_le_condCoverGap
    (ν := ν) μ (T := fun p => G (Z p.1 p.2) / kG) (fun p => hG.1 _)
  obtain ⟨U₂, V₂, hU₂, hV₂, hV₂T, hTU₂, -, -, hI₂⟩ := exists_sandwich_lintegral_le_condCoverGap
    (ν := ν) μ (T := fun p => f (Z p.1 p.2) / kf) (fun p => hf.1 _)
  set β : Ω × W → ℝ := fun p => B.indicator (fun _ => (1 : ℝ)) p.1 with hβ
  have hβm : Measurable β := (measurable_const.indicator hB).comp measurable_fst
  have hg1 : ∀ ω w, kG * V₁ (ω, w) ≤ G (Z ω w) := fun ω w => by
    have := hV₁T (ω, w); dsimp only at this; rw [le_div_iff₀ hkG] at this; linarith
  have hg2 : ∀ ω w, G (Z ω w) ≤ kG * U₁ (ω, w) := fun ω w => by
    have := hTU₁ (ω, w); dsimp only at this; rw [div_le_iff₀ hkG] at this; linarith
  have hf1 : ∀ ω w, kf * V₂ (ω, w) ≤ f (Z ω w) := fun ω w => by
    have := hV₂T (ω, w); dsimp only at this; rw [le_div_iff₀ hkf] at this; linarith
  have hf2 : ∀ ω w, f (Z ω w) ≤ kf * U₂ (ω, w) := fun ω w => by
    have := hTU₂ (ω, w); dsimp only at this; rw [div_le_iff₀ hkf] at this; linarith
  have hT : ∀ ω w, |T (ω, w) - G (Z ω w)| ≤ a + 2 * (kf * U₂ (ω, w)) + 2 * β (ω, w) := by
    intro ω w
    have h0 := hf0 (Z ω w)
    have h2 := hf2 ω w
    by_cases hω : ω ∈ B
    · have hb : β (ω, w) = 1 := by simp [hβ, hω]
      have := hT2 ω w
      rw [hb]; linarith
    · have hb : β (ω, w) = 0 := by simp [hβ, hω]
      have := hgood ω hω w
      rw [hb]; linarith
  set U : Ω × W → ℝ := fun p => kG * U₁ p + a + 2 * (kf * U₂ p) + 2 * β p with hUdef
  set V : Ω × W → ℝ := fun p => kG * V₁ p - a - 2 * (kf * U₂ p) - 2 * β p with hVdef
  have hU : Measurable U := by fun_prop
  have hV : Measurable V := by fun_prop
  have hVT : ∀ p, V p ≤ T p := by
    rintro ⟨ω, w⟩
    have := (abs_le.1 (hT ω w)).1
    have := hg1 ω w
    simp only [hVdef]; linarith
  have hTU : ∀ p, T p ≤ U p := by
    rintro ⟨ω, w⟩
    have := (abs_le.1 (hT ω w)).2
    have := hg2 ω w
    simp only [hUdef]; linarith
  filter_upwards [condCoverGap_ae_le_of_sandwich (ν := ν) hU hV hVT hTU] with ω hω
  refine hω.trans ?_
  set x₁ : W → ℝ≥0∞ := fun w => ENNReal.ofReal (U₁ (ω, w) - V₁ (ω, w)) with hx₁
  set x₂ : W → ℝ≥0∞ := fun w => ENNReal.ofReal (U₂ (ω, w) - V₂ (ω, w)) with hx₂
  have hx₁m : Measurable x₁ :=
    ((hU₁.comp measurable_prodMk_left).sub (hV₁.comp measurable_prodMk_left)).ennreal_ofReal
  have hx₂m : Measurable x₂ :=
    ((hU₂.comp measurable_prodMk_left).sub (hV₂.comp measurable_prodMk_left)).ennreal_ofReal
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * a) with hc
  set d : ℝ≥0∞ := 4 * B.indicator 1 ω with hd
  have hind : ∀ w, ENNReal.ofReal (4 * β (ω, w)) = d := fun w => by
    by_cases hω : ω ∈ B <;> simp [hβ, hd, hω]
  have hpt : ∀ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ≤ ENNReal.ofReal kG * x₁ w + c +
      4 * (ENNReal.ofReal kf * x₂ w) + d + 4 * ENNReal.ofReal (f (Z ω w)) := by
    intro w
    have h1 : U (ω, w) - V (ω, w) ≤ kG * (U₁ (ω, w) - V₁ (ω, w)) + 2 * a +
        4 * (kf * (U₂ (ω, w) - V₂ (ω, w))) + 4 * β (ω, w) + 4 * f (Z ω w) := by
      have := hf1 ω w; simp only [hUdef, hVdef]; linarith
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    refine (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))
        le_rfl)) le_rfl)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hkG.le, hind w, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_mul hkf.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat]
  calc ∫⁻ w, ENNReal.ofReal (U (ω, w) - V (ω, w)) ∂ν
      ≤ ∫⁻ w, (ENNReal.ofReal kG * x₁ w + c + 4 * (ENNReal.ofReal kf * x₂ w) + d +
          4 * ENNReal.ofReal (f (Z ω w))) ∂ν := lintegral_mono hpt
    _ = ENNReal.ofReal kG * ∫⁻ w, x₁ w ∂ν + c + 4 * (ENNReal.ofReal kf * ∫⁻ w, x₂ w ∂ν) + d +
          4 * ∫⁻ w, ENNReal.ofReal (f (Z ω w)) ∂ν := by
      rw [lintegral_add_left (by fun_prop), lintegral_add_right _ measurable_const,
        lintegral_add_right _ (by fun_prop), lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' 4 _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' 4 _ (by norm_num), lintegral_const, lintegral_const, measure_univ,
        mul_one, mul_one, lintegral_const_mul' 4 _ (by norm_num)]
    _ ≤ _ := by
      gcongr
      · exact hI₁ ω
      · exact hI₂ ω

/-- The arithmetic of the final step: the transfer bound is at most `ε₀` when the two gaps are
at most `ε₀/(5k)` and `ε₀/(20k_f)`, the conditional mean is at most `ε₀/20`, `a = ε₀/10`, and the
data point lies outside the bad set. -/
theorem transferBound_le_ofReal {ε₀ k kf : ℝ} (hε₀ : 0 < ε₀) (hk : 0 < k) (hkf : 0 < kf)
    {g₁ g₂ J : ℝ≥0∞} (hg₁ : g₁ ≤ ENNReal.ofReal (ε₀ / (5 * k)))
    (hg₂ : g₂ ≤ ENNReal.ofReal (ε₀ / (20 * kf))) (hJ : J ≤ ENNReal.ofReal (ε₀ / 20)) :
    ENNReal.ofReal k * g₁ + ENNReal.ofReal (2 * (ε₀ / 10)) + 4 * (ENNReal.ofReal kf * g₂) +
      4 * 0 + 4 * J ≤ ENNReal.ofReal ε₀ := by
  have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have t1 : ENNReal.ofReal k * g₁ ≤ ENNReal.ofReal (ε₀ / 5) := by
    calc ENNReal.ofReal k * g₁ ≤ ENNReal.ofReal k * ENNReal.ofReal (ε₀ / (5 * k)) := by gcongr
      _ = ENNReal.ofReal (ε₀ / 5) := by
        rw [← ENNReal.ofReal_mul hk.le]; congr 1; field_simp
  have t2 : 4 * (ENNReal.ofReal kf * g₂) ≤ ENNReal.ofReal (ε₀ / 5) := by
    calc 4 * (ENNReal.ofReal kf * g₂)
        ≤ 4 * (ENNReal.ofReal kf * ENNReal.ofReal (ε₀ / (20 * kf))) := by gcongr
      _ = ENNReal.ofReal (ε₀ / 5) := by
        rw [← ENNReal.ofReal_mul hkf.le, e4, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; field_simp; ring
  have t3 : 4 * J ≤ ENNReal.ofReal (ε₀ / 5) := by
    calc 4 * J ≤ 4 * ENNReal.ofReal (ε₀ / 20) := by gcongr
      _ = ENNReal.ofReal (ε₀ / 5) := by
        rw [e4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have t0 : ENNReal.ofReal (2 * (ε₀ / 10)) = ENNReal.ofReal (ε₀ / 5) := by congr 1; ring
  rw [mul_zero, add_zero, t0]
  calc ENNReal.ofReal k * g₁ + ENNReal.ofReal (ε₀ / 5) + 4 * (ENNReal.ofReal kf * g₂) + 4 * J
      ≤ ENNReal.ofReal (ε₀ / 5) + ENNReal.ofReal (ε₀ / 5) + ENNReal.ofReal (ε₀ / 5) +
          ENNReal.ofReal (ε₀ / 5) := by gcongr
    _ = ENNReal.ofReal (ε₀ / 5 + ε₀ / 5 + ε₀ / 5 + ε₀ / 5) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal (by linarith)

end Transfer

/-! ### Theorem 3.10.11: the second line in outer probability -/

section InProbability

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The remainder step of Theorem 3.10.11 (p. 526) for an additive directional derivative: for a
compact `K₀ ⊆ D₀` and `ε > 0` there is `c > 0` such that, for all large `n`,
`‖r_n(φ(R) − φ(Q)) − φ'(r_n(R − Q))‖ ≤ ε` whenever `Q, R ∈ D_φ` and both `r_n(Q − P)` and
`r_n(R − Q)` lie in the open enlargement `K₀^c`. -/
theorem HadamardDirDiff.exists_eventually_dist_le_of_additive {φ : D → E} {Dφ : Set D} {P : D}
    {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ') (hφ' : Continuous φ')
    (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {K₀ : Set D} (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ D₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ Q R : D, Q ∈ Dφ → R ∈ Dφ → r n • (Q - P) ∈ thickening c K₀ →
      r n • (R - Q) ∈ thickening c K₀ → dist (r n • (φ R - φ Q)) (φ' (r n • (R - Q))) ≤ ε := by
  set Kp : Set D := K₀ ∪ (fun p : D × D => p.1 + p.2) '' (K₀ ×ˢ K₀) with hKpdef
  have hKp : IsCompact Kp := hK₀.union ((hK₀.prod hK₀).image continuous_add)
  have hKpD : Kp ⊆ D₀ := by
    refine union_subset hK₀D ?_
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hadd _ (hK₀D ha) _ (hK₀D hb)
  have hK₀Kp : K₀ ⊆ Kp := subset_union_left
  set ε₁ : ℝ := ε / 5 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hev⟩ := hφ.exists_eventually_dist_lt hφ' hr hKp hKpD continuous_id hε₁0
  obtain ⟨ρ, hρ, hUC⟩ := exists_pos_forall_dist_lt_of_isCompact hKp
    (fun k _ => hφ'.continuousAt) hε₁0
  set c : ℝ := min (δ / 2) (ρ / 2) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcδ : 2 * c ≤ δ := by have := min_le_left (δ / 2) (ρ / 2); linarith
  have hcρ : 2 * c ≤ ρ := by have := min_le_right (δ / 2) (ρ / 2); linarith
  refine ⟨c, hc0, ?_⟩
  filter_upwards [hev, hr.eventually_gt_atTop 0] with n hn hrn
  intro Q R hQ hR hZ1 hZ2
  have hQ' : r n • (Q - P) ∈ thickening δ Kp :=
    thickening_subset_of_subset δ subset_union_left (thickening_mono (by linarith) _ hZ1)
  have hR' : r n • (R - P) ∈ thickening δ Kp := by
    have := add_mem_thickening_image_add hZ2 hZ1
    rw [← smul_add, sub_add_sub_cancel] at this
    exact thickening_subset_of_subset δ subset_union_right (thickening_mono hcδ _ this)
  have hrem := dist_smul_sub_sub_le_of_remainder φ' hrn.ne' hQ hR
    (fun x hx hxS => hn x hx hxS) hQ' hR'
  obtain ⟨k₁, hk₁, hd₁⟩ := mem_thickening_iff.1 hZ2
  obtain ⟨k₂, hk₂, hd₂⟩ := mem_thickening_iff.1 hZ1
  have hk12 : k₁ + k₂ ∈ Kp := mem_union_right _ ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, rfl⟩
  have u1 := hUC (k₁ + k₂) hk12 (r n • (R - Q) + r n • (Q - P)) (by
    rw [dist_comm]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith))
  have u2 := hUC k₂ (hK₀Kp hk₂) (r n • (Q - P)) (by rw [dist_comm]; linarith)
  have u3 := hUC k₁ (hK₀Kp hk₁) (r n • (R - Q)) (by rw [dist_comm]; linarith)
  have hl := hlin k₁ (hK₀D hk₁) k₂ (hK₀D hk₂)
  have hlin3 : dist (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P)))
      (φ' (r n • (R - Q))) ≤ 3 * ε₁ := by
    rw [dist_comm] at u1 u2 u3
    rw [dist_eq_norm] at u1 u2 u3 ⊢
    have he : φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P)) - φ' (r n • (R - Q)) =
        (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (k₁ + k₂)) -
        (φ' (r n • (Q - P)) - φ' k₂) - (φ' (r n • (R - Q)) - φ' k₁) := by
      rw [hl]; abel
    rw [he]
    have n1 := norm_sub_le
      (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (k₁ + k₂) - (φ' (r n • (Q - P)) - φ' k₂))
      (φ' (r n • (R - Q)) - φ' k₁)
    have n2 := norm_sub_le (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (k₁ + k₂))
      (φ' (r n • (Q - P)) - φ' k₂)
    linarith
  calc dist (r n • (φ R - φ Q)) (φ' (r n • (R - Q)))
      ≤ dist (r n • (φ R - φ Q)) (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P))) +
        dist (φ' (r n • (R - Q) + r n • (Q - P)) - φ' (r n • (Q - P))) (φ' (r n • (R - Q))) :=
        dist_triangle _ _ _
    _ ≤ 2 * ε₁ + 3 * ε₁ := add_le_add hrem hlin3
    _ = ε := by rw [hε₁]; ring

variable [MeasurableSpace D] [BorelSpace D]

/-- **Theorem 3.10.11, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 524, with
displays (3.10.9)–(3.10.10), p. 523), in general form, for general bootstrap weights (the model of
`HadamardDirDiff.standardBootstrap_of_additive_weights`: data on `(Ω_n, μ_n)`, weights on
`(W_n, ξ_n)`, joint law the product `μ_n ⊗ ξ_n`). If `φ` is Hadamard directionally differentiable
at `P` tangentially to `D₀` with a derivative `φ'` continuous on `D` and additive on `D₀`, where
`D₀ + D₀ ⊆ D₀`, `r_n → ∞`, for all large `n` `P_n(ω) ∈ D_φ` and `P̂_n(ω, w) ∈ D_φ` for all `ω, w`
and `w ↦ P̂_n(ω, w)` is `ξ_n`-a.e. measurable for every `ω`, `r_n(P_n − P) ⇝ L` with `L`
concentrated on compacts inside `D₀`, and both lines of (3.10.9) hold in outer probability for
`r_n(P̂_n − P_n)` (`P*(d_BL(ξ_n ∘ (r_n(P̂_n − P_n))⁻¹, L) > ε) → 0` and
`CondAsymptoticallyMeasurableOuterProb`), then the second line of (3.10.10) holds in outer
probability: `r_n(φ(P̂_n) − φ(P_n))` is conditionally asymptotically measurable in outer
probability. (The first line of (3.10.10) is
`HadamardDirDiff.standardBootstrap_of_additive_weights`.)

Generality and deviations. As in the first-line theorem: a directional derivative that is only
continuous on `D` and additive on `D₀` (the book: Hadamard differentiability tangentially to a
subspace, a continuous linear derivative after Problem 3.10.18, which is not applied here), general
rates `r_n → ∞`, and "`G` separable with values in `D₀`" used as "`L` concentrated on compacts
inside `D₀`" (stronger than the book's "separable" unless `D` is complete, where it follows by
Ulam's theorem). The values `P̂_n(ω, w) ∈ D_φ` are required for every `w` (the book's maps take
values in `D_φ`; the first-line theorem needs them only for `ξ_n`-almost every `w`), because the
argument builds measurable majorants on the product, where a non-measurable exceptional set
with null sections need not be null. No measurability of `w ↦ φ(P̂_n(ω, w))` is needed.

Proof. The book's proofs bound only the first line of (3.10.10) (through (3.10.16), p. 525);
the second line is not argued there. Here: for a compact
`K₀ ⊆ D₀` with `L(K₀ᶜ)` small, `h ∘ φ'` is approximated near `K₀` by a Lipschitz `G`
(`exists_lipschitz_approx_of_isCompact`, so continuity of `φ'` suffices); off the data points
where `r_n(P_n − P) ∉ K₀^c` (small outer probability, by the portmanteau theorem),
`|h(r_n(φ(P̂_n) − φ(P_n))) − G(r_n(P̂_n − P_n))| ≤ a + 2 f(r_n(P̂_n − P_n))` with
`f = min(1, d(·, K₀)/c)` (`HadamardDirDiff.exists_eventually_dist_le_of_additive`); the transfer
bound `condCoverGap_ae_le_of_approx` reduces the gap to the gaps of `G` and `f` (the hypothesis)
and to `E_M f(r_n(P̂_n − P_n)) ≤ L(K₀ᶜ) + k_f d_BL` (the first line of (3.10.9)), plus `4 · 1_B`
with `B` a measurable hull of the bad data points. -/
theorem HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Set D} {φ' : D → E} (hφ : HadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') (hadd : ∀ x ∈ D₀, ∀ y ∈ D₀, x + y ∈ D₀)
    (hlin : ∀ x ∈ D₀, ∀ y ∈ D₀, φ' (x + y) = φ' x + φ' y) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Ph n ω) (ξ n)) {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableOuterProb μ ξ
      (fun n ω w => r n • (Ph n ω w - Pn n ω)) atTop) :
    CondAsymptoticallyMeasurableOuterProb μ ξ
      (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω))) atTop := by
  have := WeakConv.isProbabilityMeasure hconv
  intro h hh ε₀ hε₀
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  set τ₄ : ℝ≥0∞ := τ / 2 / 2 with hτ₄
  have hτ₄0 : 0 < τ₄ :=
    ENNReal.div_pos (ENNReal.div_pos hτ.ne' (by norm_num)).ne' (by norm_num)
  have hτ₄t : τ₄ ≠ ∞ := (ENNReal.div_lt_top (ENNReal.div_lt_top hτt two_ne_zero).ne
    two_ne_zero).ne
  obtain ⟨η, hη0, hηa, hητ⟩ := exists_pos_le_ofReal_mul_le_of_ne_top hτ₄0 hτ₄t
    (a := ε₀ / 40) (by positivity) 2 two_pos
  obtain ⟨K₀, hK₀, hK₀D, hLK₀'⟩ := hcpt (min η (1 / 2)) (lt_min hη0 (by norm_num))
  have hLK₀ : L K₀ᶜ ≤ ENNReal.ofReal η :=
    hLK₀'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hKne : K₀.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, compl_empty, measure_univ] at hLK₀'
    have := ENNReal.one_le_ofReal.1 hLK₀'
    have := min_le_right η (1 / 2)
    linarith
  obtain ⟨ρ, hρ, k, hk1, G, hGBL, hG1, hGap⟩ := exists_lipschitz_approx_of_isCompact
    (g := fun y => h (φ' y)) (fun y => hh.1 _) hK₀
    (fun y _ => (hh.2.continuous.comp hφ').continuousAt) (ε := ε₀ / 20) (by positivity)
  have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
  obtain ⟨c₀, hc₀, hrem⟩ := hφ.exists_eventually_dist_le_of_additive hφ' hadd hlin hr hK₀ hK₀D
    (ε := ε₀ / 20) (by positivity)
  set c : ℝ := min c₀ ρ with hcdef
  have hc0 : 0 < c := lt_min hc₀ hρ
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hcρ : c ≤ ρ := min_le_right _ _
  set kf : ℝ := max 1 (1 / c) with hkfdef
  have hkf0 : 0 < kf := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨hfBL, hf0, -, -, hfK⟩ := truncInfDist_props hKne hc0
  set f : D → ℝ := fun x => min 1 (infDist x K₀ / c) with hfdef
  have hIf : ∫ x, f x ∂L ≤ ε₀ / 40 := (integral_truncInfDist_le hK₀.isClosed hc0).trans
    ((ENNReal.toReal_le_of_le_ofReal hη0.le hLK₀).trans hηa)
  have hm1 := (ENNReal.tendsto_nhds_zero.1
    (hmeas _ hGBL (ε₀ / (5 * k)) (by positivity))) τ₄ hτ₄0
  have hm2 := (ENNReal.tendsto_nhds_zero.1
    (hmeas _ hfBL (ε₀ / (20 * kf)) (by positivity))) τ₄ hτ₄0
  have hb := (ENNReal.tendsto_nhds_zero.1 (hboot (ε₀ / (40 * kf)) (by positivity))) τ₄ hτ₄0
  have hport := eventually_measure_not_mem_thickening_lt hconv hη0 hc0 hLK₀
  filter_upwards [hm1, hm2, hb, hport, hrem, hPn, hPh, hPhm] with n h1 h2 h3 h4 hn hPn' hPh' hPhm'
  set Z : Ω n → W n → D := fun ω w => r n • (Ph n ω w - Pn n ω) with hZdef
  set Bad : Set (Ω n) := {ω | r n • (Pn n ω - P) ∉ thickening c K₀} with hBad
  set B : Set (Ω n) := toMeasurable (μ n) Bad with hBdef
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hμB : μ n B = μ n Bad := measure_toMeasurable _
  have hT2 : ∀ ω w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - G (Z ω w)| ≤ 2 := fun ω w => by
    have := hh.1 (r n • (φ (Ph n ω w) - φ (Pn n ω))); have := hG1 (Z ω w)
    calc _ ≤ |h (r n • (φ (Ph n ω w) - φ (Pn n ω)))| + |G (Z ω w)| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hgood : ∀ ω ∉ B, ∀ w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - G (Z ω w)| ≤
      ε₀ / 10 + 2 * f (Z ω w) := by
    intro ω hω w
    have hω' : r n • (Pn n ω - P) ∈ thickening c K₀ := by
      by_contra hc; exact hω (subset_toMeasurable _ _ hc)
    by_cases hz : Z ω w ∈ thickening c K₀
    · have hd := hn (Pn n ω) (Ph n ω w) (hPn' ω) (hPh' ω w) (thickening_mono hcc₀ _ hω')
        (thickening_mono hcc₀ _ hz)
      have ha := hGap (Z ω w) (thickening_mono hcρ _ hz)
      have hl : |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z ω w))| ≤
          dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z ω w)) := by
        have := hh.2.dist_le_mul (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z ω w))
        rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
      have := hf0 (Z ω w)
      calc _ ≤ |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z ω w))| +
            |h (φ' (Z ω w)) - G (Z ω w)| := abs_sub_le _ _ _
        _ ≤ ε₀ / 20 + ε₀ / 20 := add_le_add (hl.trans hd) ha
        _ ≤ _ := by linarith
    · rw [show f (Z ω w) = 1 from hfK _ hz]
      have := hT2 ω w
      linarith
  have hcore := condCoverGap_ae_le_of_approx (μ := μ n) (ν := ξ n) (Z := Z)
    (T := fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) (G := G) (f := f) (kG := k)
    (kf := kf) (a := ε₀ / 10) hk0 hkf0 (by positivity) hGBL hfBL hf0 hT2 hB hgood
  have hsub : {ω | ENNReal.ofReal ε₀ < condCoverGap (μ n) (ξ n)
      (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω} ⊆
      {ω | ¬ (condCoverGap (μ n) (ξ n) (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω
        ≤ ENNReal.ofReal k * condCoverGap (μ n) (ξ n) (fun p => G (Z p.1 p.2) / k) ω +
          ENNReal.ofReal (2 * (ε₀ / 10)) +
          4 * (ENNReal.ofReal kf * condCoverGap (μ n) (ξ n) (fun p => f (Z p.1 p.2) / kf) ω) +
          4 * B.indicator 1 ω + 4 * ∫⁻ w, ENNReal.ofReal (f (Z ω w)) ∂ξ n)} ∪
        ((B ∪ {ω | ENNReal.ofReal (ε₀ / (5 * k)) <
          condCoverGap (μ n) (ξ n) (fun p => G (Z p.1 p.2) / k) ω}) ∪
        ({ω | ENNReal.ofReal (ε₀ / (20 * kf)) <
          condCoverGap (μ n) (ξ n) (fun p => f (Z p.1 p.2) / kf) ω} ∪
        {ω | ε₀ / (40 * kf) < dBL ((ξ n).map (Z ω)) L})) := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hcon
    obtain ⟨hA, ⟨hBω, hg₁⟩, hg₂, hd⟩ := hcon
    have hZm : AEMeasurable (Z ω) (ξ n) :=
      (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
        (hPhm' ω)
    have hJ : ∫⁻ w, ENNReal.ofReal (f (Z ω w)) ∂ξ n ≤ ENNReal.ofReal (ε₀ / 20) := by
      refine (lintegral_ofReal_le_integral_add_dBL (L := L) hZm hkf0 hfBL hf0).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have : kf * dBL ((ξ n).map (Z ω)) L ≤ ε₀ / 40 := by
        rw [div_mul_eq_div_div, le_div_iff₀ hkf0] at hd
        linarith
      linarith
    rw [indicator_of_notMem hBω] at hA
    exact absurd (hA.trans (transferBound_le_ofReal hε₀ hk0 hkf0 hg₁ hg₂ hJ)) (not_le.2 hω)
  have hnull : μ n {ω | ¬ (condCoverGap (μ n) (ξ n)
      (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω
        ≤ ENNReal.ofReal k * condCoverGap (μ n) (ξ n) (fun p => G (Z p.1 p.2) / k) ω +
          ENNReal.ofReal (2 * (ε₀ / 10)) +
          4 * (ENNReal.ofReal kf * condCoverGap (μ n) (ξ n) (fun p => f (Z p.1 p.2) / kf) ω) +
          4 * B.indicator 1 ω + 4 * ∫⁻ w, ENNReal.ofReal (f (Z ω w)) ∂ξ n)} = 0 :=
    ae_iff.1 hcore
  calc μ n _ ≤ _ := measure_mono hsub
    _ ≤ 0 + ((τ₄ + τ₄) + (τ₄ + τ₄)) := by
        refine (measure_union_le _ _).trans (add_le_add hnull.le ?_)
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (hμB.trans_le (h4.le.trans hητ)) h1)) ((measure_union_le _ _).trans
            (add_le_add h2 h3)))
    _ = τ := by rw [zero_add, hτ₄, ENNReal.add_halves, ENNReal.add_halves]

/-- **Theorem 3.10.11, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 524), in
the book's form: `φ` Hadamard differentiable at `P` tangentially to a subspace `D₀` with a
continuous linear derivative, `P_n, P̂_n ∈ D_φ`, `r_n(P_n − P) ⇝ L` with `L` concentrated on
compacts inside `D₀` (the book: `G` separable with values in `D₀`), and (3.10.9) in outer
probability for `r_n(P̂_n − P_n)`; then the second line of (3.10.10) holds in outer probability.
Deviations: general rates `r_n → ∞` and general weight laws `ξ_n` (the book: `√n`, the weights
`M_n` of §3.10.3), sections `w ↦ P̂_n(ω, w)` assumed `ξ_n`-a.e. measurable (so that the first line
of (3.10.9) is a statement about laws), and the derivative continuous linear on all of `D` (the
book reduces to this case by Problem 3.10.18, which is not applied here). The special case of
`HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights`. -/
theorem HadamardDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableOuterProb {φ : D → E}
    {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D →L[ℝ] E} (hφ : HadamardDiff φ Dφ P D₀ φ')
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ∀ n, Ω n → D} {Ph : ∀ n, Ω n → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) (hPhm : ∀ n ω, AEMeasurable (Ph n ω) (ξ n))
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (Pn n ω - P)) atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L}) atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableOuterProb μ ξ
      (fun n ω w => r n • (Ph n ω w - Pn n ω)) atTop) :
    CondAsymptoticallyMeasurableOuterProb μ ξ
      (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω))) atTop :=
  hφ.hadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights φ'.continuous
    (fun _ hx _ hy => D₀.add_mem hx hy) (fun x _ y _ => map_add φ' x y) hr
    (Eventually.of_forall hPn) (Eventually.of_forall hPh) (Eventually.of_forall hPhm) hconv hcpt
    hboot hmeas

end InProbability

/-! ### Theorem 3.10.13: the second line outer almost surely -/

section AlmostSure

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem 3.10.13, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 524, with
displays (3.10.9)–(3.10.10), p. 523), in general form, for general bootstrap weights, with the
data on one probability space `(Ω, μ)` and the weights on `(W_n, ξ_n)` (joint law `μ ⊗ ξ_n`). If
`φ` satisfies (3.10.12) at `P` tangentially to a set `D₀` with a derivative `φ'` continuous on
`D`, `r_n → ∞`, for all large `n` `P_n(ω) ∈ D_φ` and `P̂_n(ω, w) ∈ D_φ` for all `ω, w`, for almost
every `ω` the sections `w ↦ P̂_n(ω, w)` are `ξ_n`-a.e. measurable for all large `n`,
`P_n → P` outer almost surely (`TendstoOuterAS`, the book's hypothesis), `L` is concentrated on
compacts inside `D₀`, and for `r_n(P̂_n − P_n)` the first line of (3.10.9) holds almost surely
and the second line holds almost surely (`CondAsymptoticallyMeasurableAS`), then the second
line of (3.10.10) holds almost surely (equivalently outer almost surely, since the gaps are
measurable in the data): `r_n(φ(P̂_n) − φ(P_n))` is conditionally asymptotically measurable
almost surely. (The first line of (3.10.10) is
`UniformHadamardDirDiff.conditionalDeltaMethod_ae_weights`.)

Generality and deviations. As in the first-line theorem: no linearity of `φ'` and no structure
of `D₀` (the book: a subspace and a continuous linear derivative after Problem 3.10.18, not
applied here), general rates, "`G` tight with values in `D₀`" used as "`L` concentrated on compacts
inside `D₀`"; the hypothesis `√n(P_n − P) ⇝ G` is not used and is omitted; the first line of
(3.10.9) is needed only almost surely. The values `P_n(ω), P̂_n(ω, w) ∈ D_φ` are required for every
`ω, w` and all large `n` (the first-line theorem needs them only along almost every data
sequence), because the argument builds measurable majorants on the product; for the same reason
the convergence `P_n → P` is outer almost sure, as in the book (its measurable majorants define
the measurable sets of data points where the uniform expansion is not yet available).

Proof. The book's proofs bound only the first line of (3.10.10) (through (3.10.16), p. 525);
the second line is not argued there. As for
`HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights`, with the uniform
expansion `UniformHadamardDirDiff.exists_dist_lt` in place of the additive remainder bound, the
bad data points `{(‖P_n − P‖)* ≥ η'}`, and countably many test functions (one approximation per
`ε₀ = 1/(j + 1)`), so that the almost sure hypotheses can be combined. -/
theorem UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights {φ : D → E} {Dφ : Set D}
    {P : D} {D₀ : Set D} {φ' : D → E} (hU : UniformHadamardDirDiff φ Dφ P D₀ φ')
    (hφ' : Continuous φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D} (hPn : ∀ᶠ n in atTop, ∀ ω, Pn n ω ∈ Dφ)
    (hPh : ∀ᶠ n in atTop, ∀ ω w, Ph n ω w ∈ Dφ)
    (hPhm : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, AEMeasurable (Ph n ω) (ξ n)) {L : Measure D}
    [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hPas : TendstoOuterAS μ Pn atTop fun _ => P)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (Ph n ω w - Pn n ω))
      atTop) :
    CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      atTop := by
  intro h hh
  -- the bound for one tolerance `ε₀`
  have key : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, condCoverGap μ (ξ n)
      (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω ≤ ENNReal.ofReal ε₀ := by
    intro ε₀ hε₀
    set η : ℝ := ε₀ / 40 with hηdef
    have hη0 : 0 < η := by positivity
    obtain ⟨K₀, hK₀, hK₀D, hLK₀'⟩ := hcpt (min η (1 / 2)) (lt_min hη0 (by norm_num))
    have hLK₀ : L K₀ᶜ ≤ ENNReal.ofReal η :=
      hLK₀'.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hKne : K₀.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, compl_empty, measure_univ] at hLK₀'
      have := ENNReal.one_le_ofReal.1 hLK₀'
      have := min_le_right η (1 / 2)
      linarith
    obtain ⟨ρ, hρ, k, hk1, G, hGBL, hG1, hGap⟩ := exists_lipschitz_approx_of_isCompact
      (g := fun y => h (φ' y)) (fun y => hh.1 _) hK₀
      (fun y _ => (hh.2.continuous.comp hφ').continuousAt) (ε := ε₀ / 20) (by positivity)
    have hk0 : 0 < k := lt_of_lt_of_le one_pos hk1
    obtain ⟨δ, hδ, η', hη', hunif⟩ := hU.exists_dist_lt hφ' hK₀ hK₀D (ε := ε₀ / 20)
      (by positivity)
    set c : ℝ := min δ ρ with hcdef
    have hc0 : 0 < c := lt_min hδ hρ
    have hcδ : c ≤ δ := min_le_left _ _
    have hcρ : c ≤ ρ := min_le_right _ _
    set kf : ℝ := max 1 (1 / c) with hkfdef
    have hkf0 : 0 < kf := lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨hfBL, hf0, -, -, hfK⟩ := truncInfDist_props hKne hc0
    set f : D → ℝ := fun x => min 1 (infDist x K₀ / c) with hfdef
    have hIf : ∫ x, f x ∂L ≤ ε₀ / 40 := (integral_truncInfDist_le hK₀.isClosed hc0).trans
      (ENNReal.toReal_le_of_le_ofReal hη0.le hLK₀)
    set Cv : ℕ → Ω → ℝ≥0∞ := fun n => measurableCover μ (fun ω => edist (Pn n ω) P) with hCv
    set B : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal η' ≤ Cv n ω} with hBdef
    have hB : ∀ n, MeasurableSet (B n) := fun n =>
      measurableSet_le measurable_const (measurable_measurableCover _ _)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hPn.and hPh).and
      (((tendsto_inv_atTop_zero.comp hr).eventually (gt_mem_nhds hη')).and
        (hr.eventually_gt_atTop 0)))
    set Z : ∀ n, Ω → W n → D := fun n ω w => r n • (Ph n ω w - Pn n ω) with hZdef
    have hcoreAll : ∀ᵐ ω ∂μ, ∀ n, N ≤ n → condCoverGap μ (ξ n)
        (fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) ω ≤
        ENNReal.ofReal k * condCoverGap μ (ξ n) (fun p => G (Z n p.1 p.2) / k) ω +
          ENNReal.ofReal (2 * (ε₀ / 10)) +
          4 * (ENNReal.ofReal kf * condCoverGap μ (ξ n) (fun p => f (Z n p.1 p.2) / kf) ω) +
          4 * (B n).indicator 1 ω + 4 * ∫⁻ w, ENNReal.ofReal (f (Z n ω w)) ∂ξ n := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hnN : N ≤ n
      swap
      · exact Eventually.of_forall fun ω hn => absurd hn hnN
      obtain ⟨⟨hPn', hPh'⟩, hrn', hrn⟩ := hN n hnN
      have hT2 : ∀ ω w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - G (Z n ω w)| ≤ 2 :=
        fun ω w => by
          have := hh.1 (r n • (φ (Ph n ω w) - φ (Pn n ω))); have := hG1 (Z n ω w)
          calc _ ≤ |h (r n • (φ (Ph n ω w) - φ (Pn n ω)))| + |G (Z n ω w)| := abs_sub _ _
            _ ≤ 2 := by linarith
      have hgood : ∀ ω ∉ B n, ∀ w, |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - G (Z n ω w)| ≤
          ε₀ / 10 + 2 * f (Z n ω w) := by
        intro ω hω w
        have hdist : dist (Pn n ω) P < η' := by
          have h1 : Cv n ω < ENNReal.ofReal η' := not_le.1 hω
          exact edist_lt_ofReal.1 ((le_measurableCover μ _ ω).trans_lt h1)
        by_cases hz : Z n ω w ∈ thickening c K₀
        · have e : Pn n ω + (r n)⁻¹ • Z n ω w = Ph n ω w := by
            simp only [hZdef]
            rw [inv_smul_smul₀ hrn.ne', add_sub_cancel]
          have hd := hunif (Pn n ω) (hPn' ω) hdist (r n)⁻¹ (inv_pos.2 hrn) hrn' _
            (thickening_mono hcδ _ hz) (by rw [e]; exact hPh' ω w)
          rw [e, inv_inv] at hd
          have ha := hGap (Z n ω w) (thickening_mono hcρ _ hz)
          have hl : |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z n ω w))| ≤
              dist (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z n ω w)) := by
            have := hh.2.dist_le_mul (r n • (φ (Ph n ω w) - φ (Pn n ω))) (φ' (Z n ω w))
            rwa [Real.dist_eq, NNReal.coe_one, one_mul] at this
          have := hf0 (Z n ω w)
          calc _ ≤ |h (r n • (φ (Ph n ω w) - φ (Pn n ω))) - h (φ' (Z n ω w))| +
                |h (φ' (Z n ω w)) - G (Z n ω w)| := abs_sub_le _ _ _
            _ ≤ ε₀ / 20 + ε₀ / 20 := add_le_add (hl.trans hd.le) ha
            _ ≤ _ := by linarith
        · rw [show f (Z n ω w) = 1 from hfK _ hz]
          have := hT2 ω w
          linarith
      filter_upwards [condCoverGap_ae_le_of_approx (μ := μ) (ν := ξ n) (Z := Z n)
        (T := fun p => h (r n • (φ (Ph n p.1 p.2) - φ (Pn n p.1)))) (G := G) (f := f) (kG := k)
        (kf := kf) (a := ε₀ / 10) hk0 hkf0 (by positivity) hGBL hfBL hf0 hT2 (hB n) hgood]
        with ω hω _
      exact hω
    obtain ⟨V, hV, hVlim⟩ := hPas
    have hCvlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Cv n ω) atTop (𝓝 0) := by
      filter_upwards [hVlim, ae_all_iff.2 fun n => (hV n).2] with ω h1 h2
      exact h1.congr fun n => h2 n
    filter_upwards [hcoreAll, hCvlim, hboot, hmeas _ hGBL, hmeas _ hfBL, hPhm]
      with ω ha hb hc hd1 hd2 he
    filter_upwards [eventually_ge_atTop N,
      (ENNReal.tendsto_nhds_zero.1 hb) _ (ENNReal.half_pos (ENNReal.ofReal_pos.2 hη').ne'),
      (ENNReal.tendsto_nhds_zero.1 hd1) _ (ENNReal.ofReal_pos.2 (by positivity :
        0 < ε₀ / (5 * k))),
      (ENNReal.tendsto_nhds_zero.1 hd2) _ (ENNReal.ofReal_pos.2 (by positivity :
        0 < ε₀ / (20 * kf))),
      (Metric.tendsto_nhds.1 hc) (ε₀ / (40 * kf)) (by positivity), he]
      with n hnN hBn hg₁ hg₂ hdn hmn
    have hBω : ω ∉ B n := fun hmem =>
      absurd (hmem.trans hBn) (not_le.2 (ENNReal.half_lt_self
        (ENNReal.ofReal_pos.2 hη').ne' ENNReal.ofReal_ne_top))
    have hZm : AEMeasurable (Z n ω) (ξ n) :=
      (show Continuous fun x : D => r n • (x - Pn n ω) by fun_prop).measurable.comp_aemeasurable
        hmn
    have hJ : ∫⁻ w, ENNReal.ofReal (f (Z n ω w)) ∂ξ n ≤ ENNReal.ofReal (ε₀ / 20) := by
      refine (lintegral_ofReal_le_integral_add_dBL (L := L) hZm hkf0 hfBL hf0).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dBL_nonneg _ _)] at hdn
      have : kf * dBL ((ξ n).map (Z n ω)) L ≤ ε₀ / 40 := by
        have h' := hdn.le
        rw [div_mul_eq_div_div, le_div_iff₀ hkf0] at h'
        linarith
      linarith
    have hA := ha n hnN
    rw [indicator_of_notMem hBω] at hA
    exact hA.trans (transferBound_le_ofReal hε₀ hk0 hkf0 hg₁ hg₂ hJ)
  -- combine countably many tolerances
  filter_upwards [ae_all_iff.2 fun j : ℕ => key (1 / ((j : ℝ) + 1)) (by positivity)] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro τ hτ
  rcases eq_or_ne τ ∞ with rfl | hτt
  · exact Eventually.of_forall fun _ => le_top
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hτ.ne' hτt)
  refine (hω j).mono fun n hn => hn.trans ?_
  rw [← ENNReal.ofReal_toReal hτt]
  exact ENNReal.ofReal_le_ofReal hj.le

/-- **Theorem 3.10.13, second line of (3.10.10)** (van der Vaart and Wellner (2023), p. 524), in the
book's form: `φ` satisfies (3.10.12) at `P` tangentially to a subspace `D₀` with a continuous linear
derivative, `P_n, P̂_n ∈ D_φ`, the sections `w ↦ P̂_n(ω, w)` are `ξ_n`-a.e. measurable, `P_n → P`
outer almost surely, `L` is concentrated on compacts inside `D₀` (the book: `G` tight with values in
`D₀`), and (3.10.9) holds almost surely for `r_n(P̂_n − P_n)`; then the second line of (3.10.10)
holds almost surely. Deviations: general rates and weight laws, the derivative continuous linear on
all of `D` (Problem 3.10.18 not applied), the unused hypothesis `√n(P_n − P) ⇝ G` omitted. The
special case of `UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights`. -/
theorem UniformHadamardDirDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableAS
    {φ : D → E} {Dφ : Set D} {P : D} {D₀ : Submodule ℝ D} {φ' : D →L[ℝ] E}
    (hU : UniformHadamardDirDiff φ Dφ P D₀ φ') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Type*}
    [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)} [∀ n, IsProbabilityMeasure (ξ n)]
    {Pn : ℕ → Ω → D} {Ph : ∀ n, Ω → W n → D} (hPn : ∀ n ω, Pn n ω ∈ Dφ)
    (hPh : ∀ n ω w, Ph n ω w ∈ Dφ) (hPhm : ∀ n ω, AEMeasurable (Ph n ω) (ξ n))
    {L : Measure D} [IsProbabilityMeasure L]
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ (D₀ : Set D) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hPas : TendstoOuterAS μ Pn atTop fun _ => P)
    (hboot : ∀ᵐ ω ∂μ, Tendsto (fun n => dBL ((ξ n).map fun w => r n • (Ph n ω w - Pn n ω)) L)
      atTop (𝓝 0))
    (hmeas : CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (Ph n ω w - Pn n ω))
      atTop) :
    CondAsymptoticallyMeasurableAS μ ξ (fun n ω w => r n • (φ (Ph n ω w) - φ (Pn n ω)))
      atTop :=
  hU.condAsymptoticallyMeasurableAS_weights φ'.continuous hr (Eventually.of_forall hPn)
    (Eventually.of_forall hPh) (Eventually.of_forall fun ω => Eventually.of_forall fun n =>
      hPhm n ω) hcpt hPas hboot hmeas

end AlmostSure

/-! ### Non-vacuity -/

section NonVacuity

/-- The square map on `ℝ` is Fréchet differentiable at `1` with derivative `h ↦ 2h`. -/
private theorem hasFDerivWithinAt_sq_one :
    HasFDerivWithinAt (fun x : ℝ => x ^ 2) ((1 : ℝ →L[ℝ] ℝ).smulRight (2 * (1 : ℝ))) univ 1 :=
  (by simpa using hasDerivAt_pow 2 (1 : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * 1) 1).hasFDerivAt.hasFDerivWithinAt

/-- The constant sequence `(n + 1)(1 − 1) = 0` on a one-point space converges weakly to `δ₀`. -/
private theorem weakConv_dirac_unit_zero :
    WeakConv (fun _ : ℕ => Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => ((n : ℝ) + 1) • ((1 : ℝ) - 1)) atTop (Measure.dirac 0) := by
  intro f
  have e : ∀ n : ℕ, outerExp (Measure.dirac ())
      (fun _ : Unit => f (((n : ℝ) + 1) • ((1 : ℝ) - 1))) = ∫ x, f x ∂(Measure.dirac (0 : ℝ)) := by
    intro n
    rw [outerExp_eq_integral (isBoundedMap_comp f _) measurable_const, integral_const,
      integral_dirac]
    simp
  simp only [e]
  exact tendsto_const_nhds

/-- The law of the constant `0` under a one-point weight law is `δ₀`. -/
private theorem dBL_dirac_unit_zero (n : ℕ) :
    dBL ((Measure.dirac ()).map fun _ : Unit => ((n : ℝ) + 1) • ((1 : ℝ) - 1))
      (Measure.dirac 0) = 0 := by
  rw [Measure.map_const, measure_univ, one_smul]
  simp [dBL, Real.iSup_const_zero]

/-- Non-vacuity of `HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights`:
the square map at `P = 1` (derivative `h ↦ 2h`), `r_n = n + 1`, one-point data and weight spaces,
`P_n = P̂_n = 1`, limit `δ₀`. -/
example : CondAsymptoticallyMeasurableOuterProb (fun _ : ℕ => Measure.dirac ())
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (_ : Unit) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) 1 - (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.dirac () {_ω : Unit | ε <
      dBL ((Measure.dirac ()).map fun _ : Unit => ((n : ℝ) + 1) • ((1 : ℝ) - 1))
        (Measure.dirac 0)}) atTop (𝓝 0) := by
    intro ε hε
    simp only [dBL_dirac_unit_zero, not_lt.2 hε.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds
  exact HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := univ)
    (HasFDerivWithinAt.hadamardDiff hasFDerivWithinAt_sq_one univ).hadamardDirDiff
    (ContinuousLinearMap.continuous _) (fun _ _ _ _ => mem_univ _)
    (fun x _ y _ => map_add _ x y) hr (Ω := fun _ => Unit) (μ := fun _ => Measure.dirac ())
    (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1)
    (Ph := fun _ _ _ => 1) (Eventually.of_forall fun _ _ => mem_univ _)
    (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ _ => measurable_const.aemeasurable) weakConv_dirac_unit_zero
    (fun _ _ => ⟨{0}, isCompact_singleton, subset_univ _, by simp⟩) hboot
    (condAsymptoticallyMeasurableOuterProb_of_measurable fun _ => measurable_const)

/-- The square map satisfies (3.10.12) at `1` on `ℝ`. -/
private theorem uniformHadamardDirDiff_sq_one :
    UniformHadamardDirDiff (fun x : ℝ => x ^ 2) univ 1 univ (fun h => 2 * 1 * h) := by
  refine uniformHadamardDirDiff_of_dirDeriv (ψ := fun ϑ h => 2 * ϑ * h) convex_univ one_pos
    (fun ϑ _ k τ _ _ => ?_) (fun h _ => ?_)
  · have h1 : HasDerivAt (fun s : ℝ => ϑ + s * k) k 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const k).const_add ϑ
    have := h1.pow 2
    simp only [smul_eq_mul]
    convert this.hasDerivWithinAt using 1
    simp
  · exact ((show Continuous fun p : ℝ × ℝ => 2 * p.1 * p.2 by fun_prop).tendsto (1, h)).mono_left
      nhdsWithin_le_nhds

/-- Non-vacuity of `UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights`: the square map
at `P = 1`, `r_n = n + 1`, one-point data and weight spaces, `P_n = P̂_n = 1`, limit `δ₀`. -/
example : CondAsymptoticallyMeasurableAS (Measure.dirac ()) (fun _ : ℕ => Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) 1 - (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := univ) uniformHadamardDirDiff_sq_one
    (by fun_prop) hr (Ω := Unit) (μ := Measure.dirac ()) (W := fun _ => Unit)
    (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1) (Ph := fun _ _ _ => 1)
    (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => measurable_const.aemeasurable)
    (L := Measure.dirac 0) (fun _ _ => ⟨{0}, isCompact_singleton, subset_univ _, by simp⟩)
    (TendstoAS.tendstoOuterAS_of_measurable (Eventually.of_forall fun _ => tendsto_const_nhds)
      fun _ => measurable_const)
    (Eventually.of_forall fun _ => by simp only [dBL_dirac_unit_zero]; exact tendsto_const_nhds)
    (condAsymptoticallyMeasurableAS_of_measurable fun _ => measurable_const)

/-- Non-vacuity of `HadamardDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableOuterProb`, with
the data of the first example and `D₀ = ⊤`. -/
example : CondAsymptoticallyMeasurableOuterProb (fun _ : ℕ => Measure.dirac ())
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (_ : Unit) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) 1 - (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.dirac () {_ω : Unit | ε <
      dBL ((Measure.dirac ()).map fun _ : Unit => ((n : ℝ) + 1) • ((1 : ℝ) - 1))
        (Measure.dirac 0)}) atTop (𝓝 0) := by
    intro ε hε
    simp only [dBL_dirac_unit_zero, not_lt.2 hε.le, ofPred_false, measure_empty]
    exact tendsto_const_nhds
  exact HadamardDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableOuterProb
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := ⊤)
    (HasFDerivWithinAt.hadamardDiff hasFDerivWithinAt_sq_one _) hr (Ω := fun _ => Unit)
    (μ := fun _ => Measure.dirac ()) (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ())
    (Pn := fun _ _ => 1) (Ph := fun _ _ _ => 1) (fun _ _ => mem_univ _)
    (fun _ _ _ => mem_univ _) (fun _ _ => measurable_const.aemeasurable)
    weakConv_dirac_unit_zero
    (fun _ _ => ⟨{0}, isCompact_singleton, fun _ _ => Submodule.mem_top, by simp⟩) hboot
    (condAsymptoticallyMeasurableOuterProb_of_measurable fun _ => measurable_const)

/-- Non-vacuity of `UniformHadamardDirDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableAS`,
with the data of the second example and `D₀ = ⊤`. -/
example : CondAsymptoticallyMeasurableAS (Measure.dirac ()) (fun _ : ℕ => Measure.dirac ())
    (fun (n : ℕ) (_ : Unit) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) 1 - (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hU : UniformHadamardDirDiff (fun x : ℝ => x ^ 2) univ 1 ((⊤ : Submodule ℝ ℝ) : Set ℝ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (2 * (1 : ℝ))) := by
    convert uniformHadamardDirDiff_sq_one using 1
    funext h
    simp [mul_comm]
  exact UniformHadamardDirDiff.conditionalDeltaMethod_condAsymptoticallyMeasurableAS
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := ⊤) hU hr (Ω := Unit)
    (μ := Measure.dirac ()) (W := fun _ => Unit) (ξ := fun _ => Measure.dirac ())
    (Pn := fun _ _ => 1) (Ph := fun _ _ _ => 1) (fun _ _ => mem_univ _)
    (fun _ _ _ => mem_univ _) (fun _ _ => measurable_const.aemeasurable)
    (L := Measure.dirac 0)
    (fun _ _ => ⟨{0}, isCompact_singleton, fun _ _ => Submodule.mem_top, by simp⟩)
    (TendstoAS.tendstoOuterAS_of_measurable (Eventually.of_forall fun _ => tendsto_const_nhds)
      fun _ => measurable_const)
    (Eventually.of_forall fun _ => by simp only [dBL_dirac_unit_zero]; exact tendsto_const_nhds)
    (condAsymptoticallyMeasurableAS_of_measurable fun _ => measurable_const)

/-- A two-point data space with the trivial σ-algebra, on which every nonconstant map is
non-measurable. -/
private structure TrivBool where
  /-- The underlying point. -/
  b : Bool

private instance : MeasurableSpace TrivBool := ⊥

/-- The sign `±1` of a point of `TrivBool` (not measurable). -/
private def trivSign (ω : TrivBool) : ℝ := if ω.b then 1 else -1

private theorem abs_trivSign (ω : TrivBool) : |trivSign ω| = 1 := by
  unfold trivSign; split_ifs <;> simp

private theorem smul_trivSign (n : ℕ) (ω : TrivBool) :
    ((n : ℝ) + 1) • ((1 + trivSign ω / ((n : ℝ) + 1) ^ 2) - 1) = trivSign ω / ((n : ℝ) + 1) := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_eq_mul]; field_simp; ring

private theorem dist_trivSign_le (n : ℕ) (ω : TrivBool) :
    dist (trivSign ω / ((n : ℝ) + 1)) 0 ≤ 1 / ((n : ℝ) + 1) := by
  rw [Real.dist_eq, sub_zero, abs_div, abs_trivSign, abs_of_pos (by positivity)]

/-- The constant sequence `(n + 1)(1 − 1) = 0` converges weakly to `δ₀` on any probability
spaces. -/
private theorem weakConv_const_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] :
    WeakConv μ (fun (n : ℕ) (_ : Ω n) => ((n : ℝ) + 1) • ((1 : ℝ) - 1)) atTop
      (Measure.dirac 0) := by
  intro f
  have e : ∀ n : ℕ, outerExp (μ n) (fun _ : Ω n => f (((n : ℝ) + 1) • ((1 : ℝ) - 1))) =
      ∫ x, f x ∂(Measure.dirac (0 : ℝ)) := by
    intro n
    rw [outerExp_eq_integral (isBoundedMap_comp f _) measurable_const, integral_const,
      integral_dirac]
    simp
  simp only [e]
  exact tendsto_const_nhds

private theorem dBL_dirac_le (a b : ℝ) : dBL (Measure.dirac a) (Measure.dirac b) ≤ |a - b| := by
  refine Real.iSup_le (fun f => ?_) (abs_nonneg _)
  rw [integral_dirac, integral_dirac]
  have := f.2.2.dist_le_mul a b
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this

private theorem dBL_trivSign_le (n : ℕ) (ω : TrivBool) :
    dBL ((Measure.dirac ()).map fun _ : Unit =>
      ((n : ℝ) + 1) • ((1 + trivSign ω / ((n : ℝ) + 1) ^ 2) - 1)) (Measure.dirac 0) ≤
        1 / ((n : ℝ) + 1) := by
  rw [Measure.map_const, measure_univ, one_smul]
  refine (dBL_dirac_le _ _).trans ?_
  have := dist_trivSign_le n ω
  rw [Real.dist_eq] at this
  rwa [smul_trivSign]

/-- Non-vacuity of `HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights`
for a bootstrap quantity that is not jointly measurable (so that
`condAsymptoticallyMeasurableOuterProb_of_measurable` does not apply): data space `TrivBool`
(trivial σ-algebra, `μ = δ_true`), one-point weights, `P_n = 1`,
`P̂_n(ω) = 1 + s(ω)/(n + 1)²` with the non-measurable sign `s`, `r_n = n + 1`, the square map;
then `r_n(P̂_n − P_n) = s/(n + 1)`, and the second line of (3.10.9) holds by the constant
sandwiches `h(0) ± 1/(n + 1)` (`condAsymptoticallyMeasurableOuterProb_of_dist_le`). -/
example : CondAsymptoticallyMeasurableOuterProb (fun _ : ℕ => Measure.dirac (⟨true⟩ : TrivBool))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : TrivBool) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) (1 + trivSign ω / ((n : ℝ) + 1) ^ 2) -
        (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hboot : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.dirac (⟨true⟩ : TrivBool)
      {ω : TrivBool | ε < dBL ((Measure.dirac ()).map fun _ : Unit =>
        ((n : ℝ) + 1) • ((1 + trivSign ω / ((n : ℝ) + 1) ^ 2) - 1)) (Measure.dirac 0)})
      atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (ge_mem_nhds hε)] with n hn
    have : {ω : TrivBool | ε < dBL ((Measure.dirac ()).map fun _ : Unit =>
        ((n : ℝ) + 1) • ((1 + trivSign ω / ((n : ℝ) + 1) ^ 2) - 1)) (Measure.dirac 0)} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => absurd (lt_of_lt_of_le hω
        ((dBL_trivSign_le n ω).trans hn)) (lt_irrefl _)
    rw [this, measure_empty]
  exact HadamardDirDiff.condAsymptoticallyMeasurableOuterProb_of_additive_weights
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := univ)
    (HasFDerivWithinAt.hadamardDiff hasFDerivWithinAt_sq_one univ).hadamardDirDiff
    (ContinuousLinearMap.continuous _) (fun _ _ _ _ => mem_univ _)
    (fun x _ y _ => map_add _ x y) hr (Ω := fun _ => TrivBool)
    (μ := fun _ => Measure.dirac (⟨true⟩ : TrivBool)) (W := fun _ => Unit)
    (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1)
    (Ph := fun n ω _ => 1 + trivSign ω / ((n : ℝ) + 1) ^ 2)
    (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ _ => measurable_const.aemeasurable) (weakConv_const_zero _)
    (fun _ _ => ⟨{0}, isCompact_singleton, subset_univ _, by simp⟩) hboot
    (condAsymptoticallyMeasurableOuterProb_of_dist_le (y := fun _ => 0)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ω _ => by
        rw [smul_trivSign]; exact dist_trivSign_le n ω)

/-- Non-vacuity of `UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights` for the
non-measurable bootstrap quantity of the previous example. -/
example : CondAsymptoticallyMeasurableAS (Measure.dirac (⟨true⟩ : TrivBool))
    (fun _ : ℕ => Measure.dirac ()) (fun (n : ℕ) (ω : TrivBool) (_ : Unit) =>
      ((n : ℝ) + 1) • ((fun x : ℝ => x ^ 2) (1 + trivSign ω / ((n : ℝ) + 1) ^ 2) -
        (fun x : ℝ => x ^ 2) 1)) atTop := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact UniformHadamardDirDiff.condAsymptoticallyMeasurableAS_weights
    (φ := fun x : ℝ => x ^ 2) (Dφ := univ) (P := 1) (D₀ := univ) uniformHadamardDirDiff_sq_one
    (by fun_prop) hr (Ω := TrivBool) (μ := Measure.dirac ⟨true⟩) (W := fun _ => Unit)
    (ξ := fun _ => Measure.dirac ()) (Pn := fun _ _ => 1)
    (Ph := fun n ω _ => 1 + trivSign ω / ((n : ℝ) + 1) ^ 2)
    (Eventually.of_forall fun _ _ => mem_univ _) (Eventually.of_forall fun _ _ _ => mem_univ _)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => measurable_const.aemeasurable)
    (L := Measure.dirac 0) (fun _ _ => ⟨{0}, isCompact_singleton, subset_univ _, by simp⟩)
    (TendstoAS.tendstoOuterAS_of_measurable (Eventually.of_forall fun _ => tendsto_const_nhds)
      fun _ => measurable_const)
    (Eventually.of_forall fun ω => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ => dBL_nonneg _ _)
      fun n => dBL_trivSign_le n ω)
    (condAsymptoticallyMeasurableAS_of_dist_le (y := fun _ => 0)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ω _ => by
        rw [smul_trivSign]; exact dist_trivSign_le n ω)

end NonVacuity

end EmpiricalProcess
