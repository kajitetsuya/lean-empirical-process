/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.SeparableBanach
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope

/-!
# Moments from the central limit theorem in a separable Banach space

Giné and Zinn (1990), *Bootstrapping general empirical measures*, Ann. Probab. 18, Theorem 3.1
(p. 862), direction (a) ⇒ (b), applied to a countable norming class: the central limit theorem
alone, with no moment hypothesis, gives the bootstrap central limit theorem in probability.
The library's `tendsto_measure_dBL_banachBootLaw` assumes in addition `E‖Y₀‖ < ∞` and
`E (L Y₀)² < ∞` for every continuous linear functional `L`. Here both are derived from the
central limit theorem, so the theorem holds under the central limit theorem alone
(`tendsto_measure_dBL_banachBootLaw_of_clt`).

Let `Y₀, Y₁, …` be i.i.d. in a separable Banach space `E` and suppose that
`n^{-1/2} ∑_{i<n} (Yᵢ − m)` converges weakly to `ν` for some `m ∈ E`.

1. For every `L`, the real sums `n^{-1/2} ∑_{i<n} (L Yᵢ − L m)` are stochastically bounded, so
   the converse of the real central limit theorem (`memLp_two_of_stochBounded`,
   `integral_eq_zero_of_stochBounded`) gives `E (L Y₀)² < ∞` and `E L Y₀ = L m`
   (`memLp_two_and_integral_apply_of_weakConv_banachSum`).
2. For a norming sequence `b`, the class `{b_k}` (`dualClass`) has means `b_k m`, so it is
   pointwise centered bounded and its empirical process is the image of the normalized sum under
   the embedding `x ↦ (b_k x)_k` into `ℓ^∞`. With tightness of `ν` (`E` is Polish), the class is
   `P`-Donsker for the law `P` of `Y₀` (`isDonsker_dualClass_of_weakConv_banachSum`). A
   pointwise measurable Donsker class with bounded means has an integrable envelope `H`
   (`IsDonsker.exists_integrable_envelope`), and `‖z‖ = sup_k b_k z ≤ H z`, so `E‖Y₀‖ < ∞`;
   then `EY₀ = m` by step 1 and Hahn–Banach separation
   (`integrable_and_integral_eq_of_weakConv_banachSum`).

## Main results

* `memLp_two_and_integral_apply_of_weakConv_banachSum`: weak second moments and the weak mean.
* `isDonsker_dualClass_of_weakConv_banachSum`: the norming class is Donsker.
* `integrable_and_integral_eq_of_weakConv_banachSum`: `E‖Y₀‖ < ∞` and `EY₀ = m`.
* `tendsto_measure_dBL_banachBootLaw_of_clt`: the bootstrap central limit theorem in outer
  probability, under the central limit theorem alone.

## Deviations

* The centring `m` of the hypothesis is arbitrary; that it equals `EY₀` is a conclusion. The
  original theorem's centring at the Bochner integral is the case `m = ∫ Y₀`.
* Giné and Zinn's Theorem 3.1 is stated for classes in `M(P)`; the Banach-space form is that
  theorem for a countable norming class, as in `tendsto_measure_dBL_banachBootLaw`. Only the
  direction (a) ⇒ (b) is formalized.
* Integrability of `‖Y₀‖` is derived through the envelope theorem for Donsker classes (van der
  Vaart and Wellner (2023), Corollary 2.3.13, p. 179, in the weaker form "integrable"), not
  through the tail bound `t² P(‖Y₀‖ > t) → 0`.
* The almost sure form `ae_tendsto_dBL_banachBootLaw` (Remark 2.5, p. 860) keeps its hypothesis
  `E‖Y₀‖² < ∞`, which the central limit theorem need not imply in infinite dimension.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y : ℕ → Ω → E}

/-- **Weak second moments and the weak mean from the central limit theorem** (the converse of
the real central limit theorem, applied to each continuous linear functional): if
`n^{-1/2} ∑_{i<n} (Yᵢ − m)` converges weakly for i.i.d. `Yᵢ` in a normed space `E`, then for every
continuous linear functional `L`, `E (L Y₀)² < ∞` and `E L Y₀ = L m`. -/
theorem memLp_two_and_integral_apply_of_weakConv_banachSum (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {m : E} {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop
      ν) (L : StrongDual ℝ E) :
    MemLp (fun ω => L (Y 0 ω)) 2 μ ∧ ∫ ω, L (Y 0 ω) ∂μ = L m := by
  have := hclt.isProbabilityMeasure
  set X : ℕ → Ω → ℝ := fun k ω => L (Y k ω) - L m with hXdef
  have hg : Measurable fun y : E => L y - L m := L.continuous.measurable.sub_const _
  have hindX : iIndepFun X μ := hind.comp (fun _ y => L y - L m) fun _ => hg
  have hidX : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k => (hid k).comp hg
  have hsum : ∀ (n : ℕ) (ω : Ω),
      ∑ k ∈ Finset.range n, X k ω = L (∑ i : Fin n, (Y i ω - m)) := by
    intro n ω
    rw [map_sum]
    simp only [map_sub]
    exact (Fin.sum_univ_eq_sum_range (fun k => L (Y k ω) - L m) n).symm
  have hsb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      μ {ω | M * √(n : ℝ) < |∑ k ∈ Finset.range n, X k ω|} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hclt.exists_eventually_measure_lt_enorm_le hε
    refine ⟨‖L‖ * M, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    refine le_trans (measure_mono fun ω
      (hω : ‖L‖ * M * √(n : ℝ) < |∑ k ∈ Finset.range n, X k ω|) => ?_) hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
    show (M : ℝ≥0∞) < ‖banachSum m (fun i : Fin n => Y i ω)‖ₑ
    set s := banachSum m (fun i : Fin n => Y i ω) with hsdef
    have h1 : |∑ k ∈ Finset.range n, X k ω| ≤ ‖L‖ * (‖s‖ * √(n : ℝ)) := by
      rw [hsum, ← Real.norm_eq_abs]
      refine (L.le_opNorm _).trans_eq ?_
      congr 1
      rw [hsdef, banachSum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq]
      field_simp
    have h2 : ‖L‖ * ((M : ℝ) * √(n : ℝ)) < ‖L‖ * (‖s‖ * √(n : ℝ)) := by
      rw [← mul_assoc]
      exact hω.trans_le h1
    have h3 : (M : ℝ) < ‖s‖ :=
      lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left h2 (norm_nonneg L)) hsq.le
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg M.coe_nonneg).2 h3
  have h2 := memLp_two_of_stochBounded hindX hidX hsb
  have h0 := integral_eq_zero_of_stochBounded hindX hidX hsb
  have hL2 : MemLp (fun ω => L (Y 0 ω)) 2 μ := by
    convert h2.add (memLp_const (L m)) using 1
    funext ω
    simp [hXdef]
  refine ⟨hL2, ?_⟩
  have hint := hL2.integrable one_le_two
  have h0' : ∫ ω, (L (Y 0 ω) - L m) ∂μ = 0 := h0
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul] at h0'
  linarith

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

/-- **The CLT in `E` makes a norming class Donsker**: if `n^{-1/2} ∑_{i<n} (Yᵢ − m)` converges
weakly for i.i.d. `Yᵢ` in a separable Banach space with law `P`, then for any sequence of
functionals `b_k` of norm at most `1`, `{b_k}` (`dualClass b`) is `P`-Donsker. No moment
hypothesis: the means `P b_k = b_k m` come from
`memLp_two_and_integral_apply_of_weakConv_banachSum`. -/
theorem isDonsker_dualClass_of_weakConv_banachSum (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {P : Measure E}
    [IsProbabilityMeasure P] (hP : μ.map (Y 0) = P) {m : E} {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop
      ν) {b : ℕ → StrongDual ℝ E} (hb : ∀ k, ‖b k‖ ≤ 1) :
    IsDonsker P (dualClass b) := by
  have := hclt.isProbabilityMeasure
  have hPm : ∀ k, ∫ z, b k z ∂P = b k m := fun k => by
    rw [← hP, integral_map (hY 0).aemeasurable (b k).continuous.aestronglyMeasurable]
    exact (memLp_two_and_integral_apply_of_weakConv_banachSum hind hid hclt (b k)).2
  have hG := abs_le_norm_of_mem_dualClass hb
  have hB : IsPointwiseCenteredBounded P (dualClass b) := by
    intro x
    refine ⟨‖x - m‖, ?_⟩
    rintro _ ⟨⟨_, k, rfl⟩, rfl⟩
    show |b k x - ∫ z, b k z ∂P| ≤ ‖x - m‖
    rw [hPm, ← map_sub]
    exact hG _ ⟨k, rfl⟩ _
  have hemp : ∀ (n : ℕ) (y : Fin n → E),
      empProcLInfOf P hB y = dualEmbed hb (banachSum m y) := by
    intro n y
    refine lp.ext (funext fun f => ?_)
    obtain ⟨f, k, rfl⟩ := f
    show empProc P (b k) y = (b k) (banachSum m y)
    rw [empProc, banachSum, hPm, map_smul, map_sum, smul_eq_mul]
    simp only [map_sub]
  have hι := continuous_dualEmbed hb
  refine ⟨hB, ν.map (dualEmbed hb), inferInstance, fun ε hε => ?_, ?_⟩
  · rcases lt_or_ge ε 1 with hε1 | hε1
    · have hr : ENNReal.ofReal (1 - ε) < ν univ := by
        rw [measure_univ]
        exact ENNReal.ofReal_lt_one.2 (by linarith)
      obtain ⟨K, -, ⟨hK, -⟩, hνK⟩ :=
        innerRegular_isCompact_isClosed_measurableSet_of_finite ν MeasurableSet.univ _ hr
      refine ⟨dualEmbed hb '' K, hK.image hι, hνK.le.trans ?_⟩
      exact (measure_mono (subset_preimage_image _ K)).trans
        (Measure.le_map_apply hι.measurable.aemeasurable _)
    · refine ⟨∅, isCompact_empty, ?_⟩
      rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
      exact zero_le
  · have hc := (weakConv_canonLaw_banachSum hY hind hid hP hclt).map hι
    have heq : (fun n (ω : ℕ → E) => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) =
        fun n ω => dualEmbed hb (banachSum m (fun i : Fin n => canonSample i ω)) := by
      funext n ω
      exact hemp n _
    rw [heq]
    exact hc

/-- **Integrability and the mean from the central limit theorem in a separable Banach space**:
if `n^{-1/2} ∑_{i<n} (Yᵢ − m)` converges weakly for i.i.d. `Yᵢ` in a separable Banach space,
then `E‖Y₀‖ < ∞` and `EY₀ = m`. The norm is dominated by the integrable envelope of the Donsker
norming class (`isDonsker_dualClass_of_weakConv_banachSum`,
`IsDonsker.exists_integrable_envelope`). -/
theorem integrable_and_integral_eq_of_weakConv_banachSum (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {m : E} {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop
      ν) :
    Integrable (Y 0) μ ∧ ∫ ω, Y 0 ω ∂μ = m := by
  obtain ⟨b, hb, hn⟩ := exists_normingSeq (E := E)
  have h1 := memLp_two_and_integral_apply_of_weakConv_banachSum hind hid hclt
  have hD := isDonsker_dualClass_of_weakConv_banachSum hY hind hid rfl hclt hb
  have hG := abs_le_norm_of_mem_dualClass hb
  have hPm : ∀ k, ∫ z, b k z ∂(μ.map (Y 0)) = b k m := fun k => by
    rw [integral_map (hY 0).aemeasurable (b k).continuous.aestronglyMeasurable]
    exact (h1 (b k)).2
  obtain ⟨H, hHi, hH⟩ := hD.exists_integrable_envelope (isPointwiseMeasurable_dualClass b)
    (M := ‖m‖) (by
      rintro _ ⟨k, rfl⟩
      rw [hPm]
      exact hG _ ⟨k, rfl⟩ m)
  have hnorm : ∀ z, ‖z‖ ≤ H z := fun z => le_of_forall_pos_lt_add fun ε hε => by
    obtain ⟨k, hk⟩ := hn z ε hε
    have h2 := hH _ ⟨k, rfl⟩ z
    have h3 := le_abs_self (b k z)
    linarith
  have hPi : Integrable (fun z : E => z) (μ.map (Y 0)) :=
    hHi.mono' aestronglyMeasurable_id (ae_of_all _ hnorm)
  have hY1 : Integrable (Y 0) μ :=
    (integrable_map_measure aestronglyMeasurable_id (hY 0).aemeasurable).1 hPi
  refine ⟨hY1, ?_⟩
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  rw [← L.integral_comp_comm hY1]
  exact (h1 L).2

/-- **The bootstrap CLT in outer probability in a separable Banach space, without moment
hypotheses** (Giné and Zinn (1990), Theorem 3.1, p. 862, direction (a) ⇒ (b), applied to a
countable norming class, which is in `M(P)` (p. 854)): let `Y₀, Y₁, …` be i.i.d. in a separable
Banach space `E` whose normalized sums `n^{-1/2} ∑_{i<n} (Yᵢ − m)` converge weakly to `ν`. Then
`P*(d_BL(L*ₙ, ν) > ε) → 0` for every `ε > 0`, where `L*ₙ` is the conditional law of Efron's
bootstrap sum given `Y₀, …, Y_{n−1}`. The hypotheses `E‖Y₀‖ < ∞` and `E (L Y₀)² < ∞` of
`tendsto_measure_dBL_banachBootLaw` follow from the central limit theorem
(`integrable_and_integral_eq_of_weakConv_banachSum`,
`memLp_two_and_integral_apply_of_weakConv_banachSum`), and `m = EY₀`. -/
theorem tendsto_measure_dBL_banachBootLaw_of_clt (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) {m : E} {ν : Measure E}
    (hclt : WeakConv (fun _ : ℕ => μ) (fun n ω => banachSum m (fun i : Fin n => Y i ω)) atTop
      ν) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (banachBootLaw (fun i : Fin n => Y i ω)) ν})
      atTop (𝓝 0) := by
  obtain ⟨hY1, hm⟩ := integrable_and_integral_eq_of_weakConv_banachSum hY hind hid hclt
  refine tendsto_measure_dBL_banachBootLaw hY hind hid hY1
    (fun L => (memLp_two_and_integral_apply_of_weakConv_banachSum hind hid hclt L).1) ?_
  rwa [hm]

end Moments

end EmpiricalProcess
