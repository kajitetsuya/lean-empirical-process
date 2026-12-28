/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DirectionalDelta.Donsker
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelope
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse

/-!
# Fang and Santos (2019): the bootstrap for estimators linear in a Donsker empirical process

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Assumption 3 (p. 387; consistency of the bootstrap for the law of the
limit `G₀` of `r_n(θ̂_n − θ₀)`, in bounded Lipschitz distance and outer probability), for
estimators that are linear in the empirical process of a Donsker class; and the Assumption 3
part of Lemma S.4.4 (Supplementary Appendix, p. 30) in that general form.

## Setting

The bootstrap draws are `θ̂*_n(ω, w)` with `ω` the data (law `μ_n`) and `w` the bootstrap weights
(law `ξ_n` on any measurable space `W_n`); the conditional law of a bootstrap quantity given the
data is the push-forward `ξ_n ∘ T_n(ω, ·)⁻¹` (the model of `DirectionalDelta/Bootstrap.lean`
and `Statistics/DeltaMethod.lean`). The bootstrap empirical process is `𝔾*_n(ω, w) ∈ ℓ^∞(𝓕)`,
and the bootstrap estimator is assumed linear in it:

`r_n(θ̂*_n − θ̂_n) = A(𝔾*_n) + R*_n`, with `ξ_n(‖R*_n‖ > ε) → 0` in outer `μ_n`-probability.

## Main results

* `dBL_map_le_add_two_mul_measure`: `d_BL(ξ ∘ F⁻¹, ξ ∘ F'⁻¹) ≤ ε + 2 ξ(d(F, F') > ε)`.
* `tendsto_measure_dBL_map_of_lipschitzWith`: **Assumption 3 (ii) for linear bootstrap
  estimators, any weights**: if the bootstrap empirical process is consistent for `ν` in
  `d_BL` and outer probability, `A` is Lipschitz and the remainder is conditionally `o_P(1)` in
  outer probability, then `G*_n = r_n(θ̂*_n − θ̂_n)` is consistent for `ν ∘ A⁻¹`.
* `canonLaw_preimage_seqTake`: events of the first `n` coordinates have the same outer
  probability under `P^∞` and `Pⁿ`.
* `tendsto_measure_dBL_bootLawLInf_pi`: the Efron bootstrap empirical process on `(𝒳ⁿ, Pⁿ)` is
  consistent for the Donsker limit `ν` (Theorem 3.7.1 of van der Vaart and Wellner (2023),
  transported from `(𝒳^∞, P^∞)`).
* `tendsto_measure_dBL_efron_of_lipschitzWith`: **Assumption 3 (ii) (and the trivial (iv)) for
  the Efron bootstrap of an estimator linear in a Donsker empirical process** ((iii) is not
  addressed): for a pointwise measurable Donsker class
  with a finite envelope, `r_n(θ̂*_n − θ̂_n) = A(Ĝₙ) + o_P(1)` conditionally implies
  `d_BL(law(r_n(θ̂*_n − θ̂_n) | data), ν ∘ A⁻¹) → 0` in outer `Pⁿ`-probability. This is the
  hypothesis `hboot` of `HadamardDirDiff.rejection_local_of_qmdPath_of_empProcLInf` with the
  null limit `ν ∘ A⁻¹` of `weakConv_smul_sub_of_empProcLInf`.
* Non-vacuity: `tendsto_measure_dBL_efron_ratHalfLine` (the Efron bootstrap of the empirical
  distribution function on the rational half-lines, any law `P` on `ℝ`; remainder zero).

## Relation to Lemma S.4.4

Lemma S.4.4 asserts Assumption 3 for the bootstrap
`(√n(b̂*_n − b̂_n), √n(ψ̂*_n − ψ̂_n))` of Example 2.2 in `ℝ^{d_z} × ℓ^∞(B)`. The paper's proof
(Supplementary Appendix, pp. 32–33) applies the functional delta method and its bootstrap
version (van der Vaart and Wellner (1996), Theorems 3.6.13 and 3.9.11) to the map
`Υ(Σ, ψ) = (Σ⁻p, ψ)`, with `Σ⁻` the Moore–Penrose inverse, using the Donsker property of the
class `{z ↦ z_j z_k} ∪ {intervalRegIntegrand b : b ∈ B}` from van der Vaart (1998),
Example 19.7. `tendsto_measure_dBL_efron_of_lipschitzWith` covers the linear case of this
argument: a bootstrap estimator linear, up to a conditional `o_P(1)` remainder, in the Efron
bootstrap process of a Donsker class. The bootstrap delta method for nonlinear maps such as
`Υ` is in the library (`HadamardDirDiff.standardBootstrap_of_additive_efron`). For Example 2.2
the Donsker property of that class is `isDonsker_intervalRegClass`
(`DirectionalDelta/IntervalDonsker.lean`); the linearisation of `Σ ↦ Σ⁻¹p` at `E ZZ'` and
its bootstrap application, hence Assumption 3 (ii) for Example 2.2, are in
`DirectionalDelta/IntervalLinear.lean` (`tendsto_measure_dBL_intervalRegEstimator_efron`).

## Literature inputs

None: the bootstrap Donsker theorem is
`IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section BL

variable {W B : Type*} [MeasurableSpace W] [PseudoMetricSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B]

/-- **Bounded Lipschitz distance of push-forwards of maps close in probability**: for
a.e.-measurable `F, F'` and `ε ≥ 0`, `d_BL(ξ ∘ F⁻¹, ξ ∘ F'⁻¹) ≤ ε + 2 ξ*(d(F, F') > ε)` (outer
measure; the set need not be measurable). -/
theorem dBL_map_le_add_two_mul_measure (ξ : Measure W) [IsProbabilityMeasure ξ] {F F' : W → B}
    (hF : AEMeasurable F ξ) (hF' : AEMeasurable F' ξ) {ε : ℝ} (hε : 0 ≤ ε) :
    dBL (ξ.map F) (ξ.map F') ≤ ε + 2 * (ξ {w | ε < dist (F w) (F' w)}).toReal := by
  set S := {w | ε < dist (F w) (F' w)}
  set T := toMeasurable ξ S
  refine Real.iSup_le (fun h => ?_) (by positivity)
  obtain ⟨h, hh⟩ := h
  have hc : Continuous h := hh.2.continuous
  have hi : ∀ {G : W → B}, AEMeasurable G ξ → Integrable (fun w => h (G w)) ξ := fun hG =>
    Integrable.of_bound (hc.measurable.comp_aemeasurable hG).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hh.1 _)
  rw [integral_map hF hc.aestronglyMeasurable, integral_map hF' hc.aestronglyMeasurable,
    ← integral_sub (hi hF) (hi hF')]
  have hbd : ∀ w, |h (F w) - h (F' w)| ≤ ε + T.indicator (fun _ => (2 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ S
    · rw [indicator_of_mem (subset_toMeasurable ξ S hw)]
      have := hh.1 (F w); have := hh.1 (F' w)
      calc |h (F w) - h (F' w)| ≤ |h (F w)| + |h (F' w)| := abs_sub _ _
        _ ≤ ε + 2 := by linarith
    · have h1 : dist (F w) (F' w) ≤ ε := not_lt.1 hw
      have h2 : dist (h (F w)) (h (F' w)) ≤ 1 * dist (F w) (F' w) := by
        simpa using hh.2.dist_le_mul (F w) (F' w)
      rw [Real.dist_eq] at h2
      have h3 : 0 ≤ T.indicator (fun _ => (2 : ℝ)) w :=
        indicator_nonneg (fun _ _ => zero_le_two) w
      linarith
  have hTm : MeasurableSet T := measurableSet_toMeasurable ξ S
  have hint : Integrable (fun w => ε + T.indicator (fun _ => (2 : ℝ)) w) ξ :=
    (integrable_const ε).add ((integrable_const (2 : ℝ)).indicator hTm)
  calc |∫ w, (h (F w) - h (F' w)) ∂ξ| ≤ ∫ w, |h (F w) - h (F' w)| ∂ξ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, (ε + T.indicator (fun _ => (2 : ℝ)) w) ∂ξ :=
        integral_mono ((hi hF).sub (hi hF')).abs hint hbd
    _ = ε + 2 * (ξ S).toReal := by
        rw [integral_add (integrable_const ε) ((integrable_const (2 : ℝ)).indicator hTm),
          integral_const, integral_indicator_const _ hTm, Measure.real, Measure.real,
          measure_univ, show ξ T = ξ S from measure_toMeasurable S]
        simp only [ENNReal.toReal_one, smul_eq_mul, one_mul]
        ring

end BL

section General

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
  [∀ n, IsProbabilityMeasure (ξ n)]
  {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- **Assumption 3 (ii) of Fang and Santos (2019) for bootstrap estimators linear in a
bootstrap process** (p. 387), any bootstrap weights. Let `𝔾*_n(ω, ·)` (values in a pseudometric
space `T`, e.g. `ℓ^∞(𝓕)`) be consistent for `ν`: `d_BL(ξ_n ∘ 𝔾*_n(ω, ·)⁻¹, ν) → 0` in outer
`μ_n`-probability. Let `A : T → D` be `K`-Lipschitz, and let the bootstrap quantity `G*_n(ω, w)`
(in the application `r_n(θ̂*_n − θ̂_n)`) satisfy `d(G*_n, A(𝔾*_n)) → 0` in `ξ_n`-probability, in
outer `μ_n`-probability (`hrem`). Then `d_BL(ξ_n ∘ G*_n(ω, ·)⁻¹, ν ∘ A⁻¹) → 0` in outer
`μ_n`-probability. Measurability in the weights is assumed for each data point and all large
`n`; no measurability in the data and no i.i.d. structure is used. -/
theorem tendsto_measure_dBL_map_of_lipschitzWith {ν : Measure T} [IsProbabilityMeasure ν]
    {A : T → D} {K : ℝ≥0} (hA : LipschitzWith K A) {Gb : ∀ n, Ω n → W n → T}
    {Gs : ∀ n, Ω n → W n → D}
    (hGbm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gb n ω) (ξ n))
    (hGsm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gb n ω)) ν}) atTop (𝓝 0))
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n {ω | ENNReal.ofReal η <
      ξ n {w | ε < dist (Gs n ω w) (A (Gb n ω w))}}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) (ν.map A)}) atTop (𝓝 0) := by
  intro ε hε
  have hAm : Measurable A := hA.continuous.measurable
  set K' : ℝ := max (K : ℝ) 1 with hK'
  have hK'pos : 0 < K' := lt_max_of_lt_right one_pos
  have h0 := (hrem (ε / 4) (by positivity) (ε / 8) (by positivity)).add
    (hboot (ε / (4 * K')) (by positivity))
  rw [add_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hGbm, hGsm] with n hbn hsn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have : IsProbabilityMeasure ((ξ n).map (Gb n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hbn ω)).2 inferInstance
  have : IsProbabilityMeasure ((ξ n).map (Gs n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hsn ω)).2 inferInstance
  have : IsProbabilityMeasure ((ξ n).map (fun w => A (Gb n ω w))) :=
    (Measure.isProbabilityMeasure_map_iff (hAm.comp_aemeasurable (hbn ω))).2 inferInstance
  have : IsProbabilityMeasure (ν.map A) :=
    (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).2 inferInstance
  have hmap : (ξ n).map (fun w => A (Gb n ω w)) = ((ξ n).map (Gb n ω)).map A :=
    (AEMeasurable.map_map_of_aemeasurable hAm.aemeasurable (hbn ω)).symm
  have hd1 : dBL ((ξ n).map (Gs n ω)) ((ξ n).map fun w => A (Gb n ω w)) ≤
      ε / 4 + 2 * (ξ n {w | ε / 4 < dist (Gs n ω w) (A (Gb n ω w))}).toReal :=
    dBL_map_le_add_two_mul_measure (ξ n) (hsn ω) (hAm.comp_aemeasurable (hbn ω))
      (ε := ε / 4) (by positivity)
  have hd2 : dBL ((ξ n).map (fun w => A (Gb n ω w))) (ν.map A) ≤
      K' * dBL ((ξ n).map (Gb n ω)) ν := by
    rw [hmap]
    exact dBL_map_le_of_lipschitzWith hA hAm
  have hx : (ξ n {w | ε / 4 < dist (Gs n ω w) (A (Gb n ω w))}).toReal ≤ ε / 8 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hy : K' * dBL ((ξ n).map (Gb n ω)) ν ≤ ε / 4 := by
    calc K' * dBL ((ξ n).map (Gb n ω)) ν ≤ K' * (ε / (4 * K')) :=
          mul_le_mul_of_nonneg_left h2 hK'pos.le
      _ = ε / 4 := by field_simp
  have htri := dBL_triangle ((ξ n).map (Gs n ω)) ((ξ n).map (fun w => A (Gb n ω w))) (ν.map A)
  linarith

end General

section Efron

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **Events of the first `n` coordinates** have the same outer probability under `P^∞` and
under `Pⁿ` (the coordinate projection is perfect, Lemma 1.2.5 of van der Vaart and Wellner
(2023), p. 10; `outerExp_canonLaw_seqTake`). -/
theorem canonLaw_preimage_seqTake (n : ℕ) (S : Set (Fin n → 𝒳)) :
    canonLaw P {ω | seqTake n ω ∈ S} = (Measure.pi fun _ : Fin n => P) S := by
  have hb : IsBoundedMap (S.indicator fun _ => (1 : ℝ)) :=
    ⟨1, fun y => by by_cases h : y ∈ S <;> simp [h]⟩
  have h := outerExp_canonLaw_seqTake P hb
  have h1 : (fun ω => S.indicator (fun _ => (1 : ℝ)) (seqTake n ω)) =
      {ω | seqTake n ω ∈ S}.indicator fun _ => 1 := by
    funext ω
    by_cases hω : seqTake n ω ∈ S <;> simp [hω]
  rw [h1, outerExp_indicator, outerExp_indicator] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {P} {𝓕 : Set (𝒳 → ℝ)}

/-- **The Efron bootstrap empirical process on `(𝒳ⁿ, Pⁿ)`** (Theorem 3.7.1 of van der Vaart and
Wellner (2023), p. 494, (i) ⇒ (iii), for a nonempty pointwise measurable Donsker class with a
finite envelope `G`): if `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` under `Pⁿ`, the conditional law of the Efron
bootstrap process `Ĝₙ(y, I) = n^{-1/2} ∑ⱼ (δ_{y_{I j}} − ℙₙ)` (indices `I` uniform on
`Fin n → Fin n`) is consistent for `ν` in `d_BL` and outer `Pⁿ`-probability. -/
theorem tendsto_measure_dBL_bootLawLInf_pi [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map (bootProcLInf hG y)) ν}) atTop
      (𝓝 0) := by
  intro ε hε
  have hw := (weakConv_canonLaw_seqTake_iff P (X := fun n (y : Fin n → 𝒳) =>
    empProcLInfOf P hB y)).2 hν
  have hb := (hD.prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG hB hw).1 ε hε
  refine hb.congr fun n => ?_
  rw [← canonLaw_preimage_seqTake P n]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  rw [condBLDist_eq_dBL (measurable_of_countable _).aemeasurable, Real.dist_eq, sub_zero,
    abs_of_nonneg (dBL_nonneg _ _)]
  rfl

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- **Assumption 3 (ii) of Fang and Santos (2019) (and the trivial (iv)) for the Efron bootstrap
of an estimator linear in a Donsker empirical process** ((iii) is not addressed; p. 387; the
Assumption 3 part of Lemma S.4.4, Supplementary
Appendix p. 30, in general form). Let `𝓕` be a nonempty pointwise measurable `P`-Donsker class
with a finite envelope, `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` under `Pⁿ`, `A : ℓ^∞(𝓕) → D` Lipschitz, and let the
bootstrap quantity `G*_n(y, I)` (in the application `r_n(θ̂*_n − θ̂_n)` for resampling indices
`I`) satisfy `d(G*_n, A(Ĝₙ)) → 0` in conditional probability, in outer `Pⁿ`-probability
(`hrem`). Then the conditional law of `G*_n` is consistent for `ν ∘ A⁻¹`, the null limit of
`r_n(θ̂_n − θ₀)` when `r_n(θ̂_n − θ₀) = A(𝔾ₙ) + o_P(1)` (`weakConv_smul_sub_of_empProcLInf`). -/
theorem tendsto_measure_dBL_efron_of_lipschitzWith [Nonempty 𝓕] (hD : IsDonsker P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hB : IsPointwiseCenteredBounded P 𝓕) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hν : WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
      (fun n (y : Fin n → 𝒳) => empProcLInfOf P hB y) atTop ν)
    {A : LInf 𝓕 → D} {K : ℝ≥0} (hA : LipschitzWith K A)
    {Gs : ∀ n, (Fin n → 𝒳) → (Fin n → Fin n) → D}
    (hrem : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun n =>
      (Measure.pi fun _ : Fin n => P) {y | ENNReal.ofReal η <
        unifLaw (id : (Fin n → Fin n) → _) {I | ε < dist (Gs n y I) (A (bootProcLInf hG y I))}})
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map (Gs n y)) (ν.map A)}) atTop
      (𝓝 0) :=
  tendsto_measure_dBL_map_of_lipschitzWith (μ := fun n => Measure.pi fun _ : Fin n => P)
    (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _)) hA
    (Gb := fun _ y I => bootProcLInf hG y I)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (tendsto_measure_dBL_bootLawLInf_pi hD hpm hG hB hν) hrem

end Efron

section Example

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- **Non-vacuity of `tendsto_measure_dBL_efron_of_lipschitzWith`**: for any law `P` on `ℝ`,
the rational half-line indicators (a pointwise measurable Donsker class with envelope `1`), the
empirical distribution function `θ̂_n = θ₀ + n^{-1/2} 𝔾ₙ` and its Efron bootstrap
`θ̂*_n = θ̂_n + n^{-1/2} Ĝₙ` (so `θ̂*_n(f) = ℙ*_n f`), `A = id`, `r_n = √n`: the remainder is zero
and the conditional law of `√n(θ̂*_n − θ̂_n)` is consistent for the Donsker limit `ν`. -/
theorem tendsto_measure_dBL_efron_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ hB : IsPointwiseCenteredBounded P ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      WeakConv (fun n : ℕ => Measure.pi fun _ : Fin n => P)
        (fun n (y : Fin n → ℝ) => empProcLInfOf P hB y) atTop ν ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
        {y | ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          Real.sqrt n • (((ratHalfLineMean P + (Real.sqrt n)⁻¹ • empProcLInfOf P hB y) +
            (Real.sqrt n)⁻¹ • bootProcLInf ratHalfLineClass_le_one y I) -
            (ratHalfLineMean P + (Real.sqrt n)⁻¹ • empProcLInfOf P hB y))) ν}) atTop (𝓝 0) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker measurable_of_mem_ratHalfLineClass
      (integrable_const 1) ratHalfLineClass_le_one
  have hB : IsPointwiseCenteredBounded P ratHalfLineClass :=
    isPointwiseCenteredBounded_of_envelope (integrable_const 1) ratHalfLineClass_le_one
  obtain ⟨ν, hν, -, hw⟩ := hD.exists_weakConv_pi hB
  have := hν
  refine ⟨hB, ν, hν, hw, ?_⟩
  have h := tendsto_measure_dBL_efron_of_lipschitzWith hD
    (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1
    ratHalfLineClass_le_one hB hw LipschitzWith.id
    (Gs := fun n y I => Real.sqrt n • (((ratHalfLineMean P + (Real.sqrt n)⁻¹ •
      empProcLInfOf P hB y) + (Real.sqrt n)⁻¹ • bootProcLInf ratHalfLineClass_le_one y I) -
        (ratHalfLineMean P + (Real.sqrt n)⁻¹ • empProcLInfOf P hB y))) ?_
  · simpa using h
  · intro ε hε η hη
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    symm
    refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
      (measure_empty (μ := Measure.pi fun _ : Fin n => P))
    refine eq_empty_of_forall_notMem fun y hy => ?_
    simp only [mem_ofPred_eq, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs, one_smul,
      id, dist_self, not_lt.2 hε.le, ofPred_false, measure_empty] at hy
    exact absurd hy (not_lt.2 bot_le)

end Example

end EmpiricalProcess
