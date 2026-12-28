/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ChangingClasses
import EmpiricalProcess.Statistics.ArgmaxLimits
import EmpiricalProcess.Weak.BoundedFunctions

/-!
# Theorem 3.2.10 through Theorem 2.11.24 (localized criterion processes)

van der Vaart and Wellner (2023), §3.2.2, Theorem 3.2.10 (pp. 400–401), i.i.d. case under a
uniform entropy condition. The book obtains the convergence of the centered localized criterion
`h ↦ (rₙ²/√n)𝔾ₙ(m_{θ₀+h/rₙ} − m_{θ₀})` in `ℓ^∞(K)` from Theorems 2.11.24/2.11.25 (p. 400). Here
it is derived from Theorem 2.11.24 (`Donsker/ChangingClasses.lean`) and supplied as the
hypothesis `hconv` of `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`.

## Main declarations

* `localCritClass`, `localCrit_empirical_eq`: the localized classes
  `(aₙ/√n)(m_{θₙ+h/rₙ} − m_{θₙ})1{·}` of p. 400 and the identity
  `localCrit Θ aₙ rₙ θₙ (ℙₙ m − P m) = 𝔾ₙ(localCritClass …)`.
* `weakConv_localCrit_of_changingClass`: the hypothesis `hconv` for a compact `K`, from
  Theorem 2.11.24 for the localized classes and a candidate limit whose law on `ℓ^∞(K)` is tight
  with the Gaussian marginals (identified through Lemma 1.5.3).
* `weakConv_localCrit_argmax_of_changingClass`: **Theorem 3.2.10 (i.i.d., uniform entropy)** with
  `hconv` replaced by the hypotheses of Theorem 2.11.24 on the localized classes.

## Hypotheses compared with the book

* The book's (3.2.8), (3.2.11) and its moment conditions on `M_δ` through `φ` serve only to
  verify the hypotheses of Theorem 2.11.24 for the localized classes (the display in the proof,
  p. 401). Here those hypotheses (`ChangingClassUniformEntropy`) are assumed for every compact
  `K`; apart from the measurability replacement described in `Donsker/ChangingClasses.lean`
  (pointwise separability, which `P`-measurability does not imply), this is weaker.
* Scales `aₙ`, `rₙ`, centres `θₙ` and `Θ` are general, as in `ArgmaxLimits`; `m_θ` is integrable
  for `θ ∈ Θ` (integrability at the centres follows from that of the localized functions).

## Not formalized

* The bracketing route (Theorem 2.11.25, condition (3.2.9)) is not in this file: it is
  `EmpiricalProcess.Statistics.ArgmaxChangingClassesBracketing`.
* The derivation of the hypotheses of Theorem 2.11.24 for the localized classes from (3.2.8) and
  the conditions on `φ` and `M_δ` (rate algebra with `rₙ²φ(1/rₙ) = √n`) is not in this file: it
  is `exists_changingClassUniformEntropy_localCritClass` in
  `EmpiricalProcess.Statistics.ArgmaxChangingClassesLocalUniformEntropy`, where the measurability
  conditions remain hypotheses on the localized classes.
* The existence of a version of the Gaussian limit with bounded uniformly continuous paths on
  compacta and Proposition A.2.25 (inputs, as in `ArgmaxLimits`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### The localized criterion process of an M-estimator -/

section Localized

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The localized classes of §3.2.2 (p. 400), `(aₙ/√n)(m_{θₙ + h/rₙ} − m_{θₙ}) 1{θₙ + h/rₙ ∈ Θ}`
indexed by `h ∈ K`, whose empirical process is the centered localized criterion
`ArgmaxLimits.localCrit Θ aₙ rₙ θₙ (ℙₙ m − P m)` (`localCrit_empirical_eq`). The book: `aₙ = rₙ²`,
`θₙ = θ₀`, `Θ` open. -/
noncomputable def localCritClass (Θ : Set E) (a r : ℕ → ℝ) (θc : ℕ → E) (m : E → 𝒳 → ℝ)
    (K : Set E) (n : ℕ) (h : K) (z : 𝒳) : ℝ :=
  (Real.sqrt n)⁻¹ * Θ.indicator (fun θ => a n * (m θ z - m (θc n) z)) (θc n + (r n)⁻¹ • (h : E))

/-- **The centered localized criterion is an empirical process** (p. 400:
`(rₙ²/√n) 𝔾ₙ(m_{θ₀+h/rₙ} − m_{θ₀}) = rₙ² ℙₙ(m_{θ₀+h/rₙ} − m_{θ₀}) − rₙ² P(m_{θ₀+h/rₙ} − m_{θ₀})`):
for `n ≥ 1`, `localCrit Θ aₙ rₙ θₙ (ℙₙ m − P m)(h) = 𝔾ₙ (localCritClass … n h)`, when `m_θ` is
integrable for `θ ∈ Θ` and the localized function is integrable (which gives the integrability
of `m_{θₙ}` whenever it is needed). -/
theorem localCrit_empirical_eq (P : Measure 𝒳) {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E}
    {m : E → 𝒳 → ℝ} (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (K : Set E) {n : ℕ} (hn : 0 < n) (x : Fin n → 𝒳) (h : K)
    (hint : Integrable (localCritClass Θ a r θc m K n h) P) :
    ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h =
      (Real.sqrt n)⁻¹ * ∑ i, (localCritClass Θ a r θc m K n h (x i) -
        ∫ z, localCritClass Θ a r θc m K n h z ∂P) := by
  unfold ArgmaxLimits.localCrit
  by_cases hθ : θc n + (r n)⁻¹ • (h : E) ∈ Θ
  · by_cases ha : a n = 0
    · simp [localCritClass, ha]
    have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    have hdiff : Integrable (fun z => m (θc n + (r n)⁻¹ • (h : E)) z - m (θc n) z) P := by
      refine (hint.const_mul (Real.sqrt n * (a n)⁻¹)).congr (Eventually.of_forall fun z => ?_)
      simp only [localCritClass, indicator_of_mem hθ]
      field_simp
    have hmc : Integrable (m (θc n)) P := ((hmint _ hθ).sub hdiff).congr
      (Eventually.of_forall fun z => by simp)
    unfold localCritClass
    simp only [indicator_of_mem hθ, Pi.sub_apply, integral_const_mul]
    rw [integral_sub (hmint _ hθ) hmc, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    have hs2 : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    set s := Real.sqrt n with hsdef
    have hs : s ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [hs2]
    field_simp
    ring
  · simp [localCritClass, indicator_of_notMem hθ]

/-- **The convergence `hconv` of Theorem 3.2.10 from Theorem 2.11.24** (van der Vaart and Wellner
(2023), p. 400: "Theorems 2.11.24 and 2.11.25 give conditions for the convergence in
distribution of the centered processes"; proof of Theorem 3.2.10, p. 401). Let `X₁, X₂, …` be
i.i.d. `P`, let `m_θ` (`θ ∈ E`) be measurable criterion functions with `m_θ ∈ L₁(P)` for `θ ∈ Θ`
(integrability at the centres `θₙ` is not assumed), and let `K ⊆ E` be compact. If the localized
classes `localCritClass Θ a r θc m K` satisfy the hypotheses of Theorem 2.11.24
(`ChangingClassUniformEntropy`, with `ρ` the norm distance on `K`) and their covariances converge
to `Kc`, then the centered localized criterion
`h ↦ aₙ((ℙₙ − P)m_{θₙ+h/rₙ} − (ℙₙ − P)m_{θₙ}) 1{θₙ + h/rₙ ∈ Θ}` converges weakly in `ℓ^∞(K)` to
the law of any process `G'` whose law on `ℓ^∞(K)` is tight with marginals `N(0, Kc)`.

The conclusion is the hypothesis `hconv` of `ArgmaxLimits.weakConv_localCrit_argmax_add_drift`
(the general Theorem 3.2.10) for this `K`. The identification of the limit uses Lemma 1.5.3
(`measure_eq_of_map_coordVec_eq_of_isTight`); the existence of such a `G'` (a version of the
Gaussian process with bounded, uniformly continuous paths on compacta, p. 401) is not proved. -/
theorem weakConv_localCrit_of_changingClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    {K : Set E} (hK : IsCompact K)
    (hcond : ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : K → K → ℝ}
    (hcov : ∀ s t, Tendsto (fun n => ∫ z, (localCritClass Θ a r θc m K n s z -
      ∫ z', localCritClass Θ a r θc m K n s z' ∂P) * (localCritClass Θ a r θc m K n t z -
      ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P) atTop (𝓝 (Kc s t)))
    {GK : ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ n x (h : K), GK n x h = ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G' : Ω' → LInf K} (hG'm : AEMeasurable G' P')
    (hG'tight : ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K), IsCompact C ∧
      ENNReal.ofReal (1 - ε) ≤ P'.map G' C)
    (hG'marg : ∀ k (c : Fin k → K), (P'.map G').map (coordVec c) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l))) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) GK atTop (P'.map G') := by
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · -- `ℓ^∞(∅)` is a point
    subst hK0
    have hsub : ∀ z w : LInf (∅ : Set E), z = w := fun z w =>
      lp.ext (funext fun t => isEmptyElim t)
    intro g
    have h1 : ∀ n, outerExp (Measure.pi fun _ : Fin n => P) (fun x => g (GK n x)) = g 0 :=
      fun n => by
        rw [show (fun x => g (GK n x)) = fun _ => g 0 from funext fun x => by rw [hsub (GK n x) 0]]
        exact outerExp_const _
    have h2 : ∫ z, g z ∂(P'.map G') = g 0 := by
      calc ∫ z, g z ∂(P'.map G') = ∫ _z, g 0 ∂(P'.map G') :=
            integral_congr_ae (Eventually.of_forall fun z => by
              show g z = g 0
              rw [hsub z 0])
        _ = g 0 := by simp
    simp_rw [h1, h2]
    exact tendsto_const_nhds
  have : Nonempty K := hne.to_subtype
  have hT : TotallyBounded (univ : Set K) := (isCompact_iff_isCompact_univ.1 hK).totallyBounded
  obtain ⟨F, -, hfF, ⟨C, hFb⟩, -, -⟩ := hcond.exists_envelope
  have hint : ∀ n (h : K), Integrable (localCritClass Θ a r θc m K n h) P := fun n h =>
    (memLp_two_of_abs_le_envelope (fun t => hcond.measurable n t)
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)) (fun y t => hfF n t y) h).integrable one_le_two
  set X' : ∀ n, (Fin n → 𝒳) → LInf K := fun n x => if n = 0 then 0 else GK n x with hX'def
  have hX' : ∀ n x (h : K), X' n x h = (Real.sqrt n)⁻¹ *
      ∑ i, (localCritClass Θ a r θc m K n h (x i) -
        ∫ z, localCritClass Θ a r θc m K n h z ∂P) := by
    intro n x h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hX'def]
    · simp only [hX'def, hn.ne', ↓reduceIte]
      rw [hGK, localCrit_empirical_eq P hmint K hn x h (hint n h)]
  obtain ⟨ν, hν, hνt, hw, hνm, -⟩ := hcond.exists_weakConv hT hcov hX'
  have hνeq : ν = P'.map G' := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hνt hG'tight fun k c => ?_
    rw [hG'marg]
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact hνm k c g
  rw [← hνeq]
  intro g
  refine (hw g).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [hX'def, hn.ne', ↓reduceIte]

/-- **Theorem 3.2.10 with the convergence of the localized criterion derived from
Theorem 2.11.24** (van der Vaart and Wellner (2023), pp. 400–401, i.i.d. case, uniform entropy
form). For i.i.d. observations `X₁, X₂, …` with law `P`, the criterion `ℙₙ m_θ`, centring
criterion `P m_θ`, scales `aₙ, rₙ` and centres `θₙ`: if for every compact `K` the localized
classes `(aₙ/√n)(m_{θₙ+h/rₙ} − m_{θₙ})1{·}` (`localCritClass`) satisfy the hypotheses of
Theorem 2.11.24 with covariances converging to `Kc`, and `G` is a process whose restrictions to
compacta are tight in `ℓ^∞(K)` with marginals `N(0, Kc)`, then the remaining hypotheses of
`ArgmaxLimits.weakConv_localCrit_argmax_add_drift` (drift `q`, unique maximizer `ĥ` of `G + q`,
near maximization, tightness of `rₙ(θ̂ₙ − θₙ)`) give `rₙ(θ̂ₙ − θₙ) ⇝ ĥ`.

**Compared with the book.** The book's conditions (3.2.8), (3.2.11) and the moment conditions on
`M_δ` with the function `φ` are used in its proof only to verify the hypotheses of
Theorem 2.11.24 for the localized classes (the display in the proof, p. 401); here those
hypotheses are assumed directly (`hcond`), which is weaker. The derivation of `hcond` from
(3.2.8) and the `φ`-conditions, with the measurability conditions kept as hypotheses, is
`exists_changingClassUniformEntropy_localCritClass`, and the theorem in the book's form is
`weakConv_localCrit_argmax_of_normalizedLocalUniformEntropy`
(`Statistics/ArgmaxChangingClassesLocalUniformEntropy.lean`). The bracketing alternative (3.2.9),
through
Theorem 2.11.25, is `weakConv_localCrit_argmax_of_changingClassBracketing`
(`Statistics/ArgmaxChangingClassesBracketing.lean`). Proposition A.2.25 (unique maximizers) and
the existence of a
version of `G` with bounded uniformly continuous paths are hypotheses, as in
`weakConv_localCrit_argmax_add_drift`. -/
theorem weakConv_localCrit_argmax_of_changingClass [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    {Θ : Set E} {a r : ℕ → ℝ} {θc : ℕ → E} {m : E → 𝒳 → ℝ}
    (hmint : ∀ θ ∈ Θ, Integrable (m θ) P)
    (hθc : ∀ᶠ n in atTop, θc n ∈ Θ) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hcond : ∀ K : Set E, IsCompact K →
      ChangingClassUniformEntropy P (localCritClass Θ a r θc m K)) {Kc : E → E → ℝ}
    (hcov : ∀ K : Set E, IsCompact K → ∀ s t : K, Tendsto (fun n =>
      ∫ z, (localCritClass Θ a r θc m K n s z - ∫ z', localCritClass Θ a r θc m K n s z' ∂P) *
        (localCritClass Θ a r θc m K n t z - ∫ z', localCritClass Θ a r θc m K n t z' ∂P) ∂P)
      atTop (𝓝 (Kc s t)))
    {GK : ∀ K : Set E, ∀ n, (Fin n → 𝒳) → LInf K}
    (hGK : ∀ K : Set E, IsCompact K → ∀ n x (h : K), GK K n x h =
      ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) h)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω' → E → ℝ} {GK' : ∀ K : Set E, Ω' → LInf K}
    (hGK' : ∀ K : Set E, IsCompact K → ∀ ω (h : K), GK' K ω h = G ω h)
    (hGK'm : ∀ K, IsCompact K → AEMeasurable (GK' K) P')
    (hGK'tight : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ C : Set (LInf K),
      IsCompact C ∧ ENNReal.ofReal (1 - ε) ≤ P'.map (GK' K) C)
    (hGK'marg : ∀ K : Set E, IsCompact K → ∀ k (c : Fin k → K),
      (P'.map (GK' K)).map (coordVec c) =
        ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun j l => Kc (c j) (c l)))
    {q : E → ℝ}
    (hq'b : ∀ K : Set E, IsCompact K → BddAbove (range fun h : K => ‖q h‖))
    (hq : ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ h ∈ K, |ArgmaxLimits.localCrit Θ (a n) (r n) (θc n)
        (fun θ => ∫ z, m θ z ∂P) h - q h| ≤ ε)
    {θn : ∀ n, (Fin n → 𝒳) → E} (hθnΘ : ∀ᶠ n in atTop, ∀ x, θn n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P)
      {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, m (θn n x) (x i) + ε / a n <
        (n : ℝ)⁻¹ * ∑ i, m θ (x i)}) atTop (𝓝 0))
    (hntight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧
      limsup (fun n => Measure.pi (fun _ : Fin n => P)
        {x | r n • (θn n x - θc n) ∉ K}) atTop ≤ ENNReal.ofReal ε)
    {hl : Ω' → E} (hlm : Measurable hl)
    (hpath : ∀ᵐ ω ∂P', UpperSemicontinuous (fun h => G ω h + q h) ∧
      ∀ h, h ≠ hl ω → G ω h + q h < G ω (hl ω) + q (hl ω))
    (hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | hl ω ∉ K} ≤ ENNReal.ofReal ε) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n x => r n • (θn n x - θc n)) atTop
      (P'.map hl) :=
  ArgmaxLimits.weakConv_localCrit_argmax_add_drift (Ω := fun n => Fin n → 𝒳)
    (μ := fun n => Measure.pi fun _ : Fin n => P) hθc hr ha
    (M := fun n x θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) (Mbar := fun _ θ => ∫ z, m θ z ∂P)
    hGK hGK' hGK'm
    (fun K hK => by
      have hconv := weakConv_localCrit_of_changingClass P hmint hK (hcond K hK)
        (Kc := fun s t => Kc s t) (hcov K hK) (hGK K hK) (hGK'm K hK) (hGK'tight K hK)
        (hGK'marg K hK)
      exact hconv)
    hq'b hq hθnΘ hnear hntight hlm hpath hltight

end Localized

end EmpiricalProcess
