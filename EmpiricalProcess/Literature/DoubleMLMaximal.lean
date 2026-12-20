/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKUnboundedEnvelope
import EmpiricalProcess.Literature.DoubleMLNonlinear

/-!
# Double/debiased machine learning: the maximal inequality (Lemma 6.2) and Lemma 6.3

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

Lemma 6.2 (p. C50) is the maximal inequality of V. Chernozhukov, D. Chetverikov and K. Kato
(2014), *Gaussian approximation of suprema of empirical processes*, Ann. Statist. 42, 1564–1597
(Corollary 5.1 with Theorem 5.1), for a VC-type class `𝓕` with envelope `F ∈ L^q`. The paper
uses it, conditionally on the auxiliary sample, to bound the terms `I₂` (Step 1) and `I₅`
(Step 3, (A.36)–(A.37)) in the proof of Lemma 6.3 (pp. C60–C62). This file proves Lemma 6.2
from the library's tools, applies it conditionally on the nuisance estimate, and derives
Lemma 6.3 without the hypotheses `hI2`, `hI5`, `hΨ0` of
`EmpiricalProcess.Literature.DoubleMLNonlinear`. No literature result enters as a hypothesis.

## Main statements

* `integral_empProcNorm_le_vcMaximalMeanBound`: **Lemma 6.2, first display**,
  `E ‖𝔾ₙ‖_𝓕 ≤ 4Lσ + (64L² + 2) n^{1/q} ‖F‖_{P,q} / √n` (`vcMaximalMeanBound`), with
  `L ≍ √(v log (A ‖F‖_{P,2}/σ))` (`vcMaximalFactor`).
* `measureReal_empProcNorm_gt_vcMaximalDevBound_le`: **Lemma 6.2, second display** (and (A.1)),
  `Pⁿ(‖𝔾ₙ‖_𝓕 > vcMaximalDevBound …) ≤ e^{−t} + γ`.
* `measure_exists_lt_sqrt_mul_norm_empMoment_sub_le`: Lemma 6.2 applied **conditionally on an
  independent nuisance estimate** (Fubini on the product law), for a parametric score class
  `{gⱼ(·; θ, z) : θ ∈ U}` made countable by pointwise separability (`ScoreSeparable`,
  `scoreSeparable_of_continuousOn`).
* `tendsto_measure_exists_lt_norm_empMoment_sub_popMoment`,
  `tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub`: the bounds on `I₂` and `I₅` of
  the proof of Lemma 6.3, under `ScoreClassConditions` (Assumption 3.4(b)).
* `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal`: **Lemma 6.3** with these
  bounds and Chebyshev's inequality in place of the hypotheses `hI2`, `hI5`, `hΨ0`.
* Non-vacuity: `integral_empProcNorm_le_example`,
  `measureReal_empProcNorm_gt_vcMaximalDevBound_le_example` and
  `measure_exists_lt_sqrt_mul_norm_empMoment_sub_le_example` (standard Gaussian data, the
  unbounded envelope `|x|`, nontrivial left sides). The asymptotic statements (the `I₂` and
  `I₅` bounds, and Lemma 6.3 with the maximal inequality) are exercised with all hypotheses in
  `EmpiricalProcess.Literature.DoubleMLExample`
  (`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_example`): infinite classes
  `{w ↦ w − θ : |θ| ≤ 1}` and `{w ↦ −θ : |θ| ≤ τₙ}`, VC-type through
  `isVCType_of_lipschitz_param`, and explicit level sequences `tₙ, γₙ, ιₙ, Δₙ`.

## Deviations from the paper

* **Form of Lemma 6.2.** The term `‖M‖_{P,2}`, `M = max_{i ≤ n} F(Wᵢ)`, is replaced by its
  upper bound `n^{1/q} ‖F‖_{P,q}` (the form in which the paper uses the lemma); the deviation
  inequality has probability `e^{−t} + γ` (two parameters) in place of `t^{−q/2}`; constants are
  explicit; only `q ≥ 1` is needed; VC-type is in the library's packing form (`IsVCType`; a
  class with the paper's covering bound `(a/ε)^v` is VC-type with `(2a, v)`).
* **Measurability.** "Suitably measurable" is made precise as pointwise separability
  (`ScoreSeparable`), which holds when the score is continuous in `θ`.
* **Conditioning.** The conditional probability given the auxiliary sample is realized through
  the independence of the nuisance estimate and the main sample, as the `Pⁿ`-probability with
  the nuisance value frozen.
* **Rates.** The `I₂` and `I₅` bounds are stated with explicit levels (`vcMaximalDevBound`) and
  sequences `tₙ → ∞`, `γₙ → 0`, not with the paper's `≲`.
* **The difference class.** For `I₅` the entropy, envelope and variance conditions are imposed
  on the class `{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀)}` itself (`ScoreClassConditions`); the paper
  derives its entropy from (3.12). That derivation is `ScoreClassConditions.diffClass`
  (`EmpiricalProcess.Literature.DoubleMLDifferenceClass`), which needs only the variance bound
  and the pointwise separability of the difference class as extra hypotheses; these two are
  derived from Assumption 3.4(c) and the separability of the localized score class in
  `ScoreClassConditions.diffClass_of_rate`
  (`EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate`).

## Paper finding (a gap in the derivation, not in the conclusion)

Throughout, `q > 2` (implied by the conditions on `δ_N` in Theorem 3.3). The paper says only
that the bounds on `I₂` (Step 1) and `I₅` ((A.37), Step 3) follow by "applying Lemma 6.2".
The display (A.1) as stated does not yield these displays: it is obtained with the entropy
constant (the paper's `a`) at least `n` and `t = log n`, so it contains the term
`σ √(v log (a ‖F‖/σ)) ≥ σ √(v log n)` (for `‖F‖_{P,2} ≥ σ`). With (A.1), Step 1
(`σ ≍ ‖F_{1,η}‖`) gives only `I₂ ≲ n^{-1/2}(√(log n) + n^{-1/2+1/q} log n)`, not the displayed
`n^{-1/2}(1 + n^{-1/2+1/q} log n) ≲ n^{-1/2}`, and Step 3 (`σ = C r′_N`) gives an additional
term `r′_N √(log n)` in (A.37), which is not `O(r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n)`
in general (for example `r′_N = (log n)^{-1}`). The conclusions survive. First,
`n^{-1/2} √(log n) = o(τ_N)` for `τ_N ≥ N^{-1/2} log N`. Second, and more simply, both
displays follow as `O_P` bounds from the first display of Lemma 6.2 and Markov's inequality
(with `σ = max(C r′_N, n^{-1/2})` for `I₅`). The statements here carry the explicit level
`σ √(2t) + …`; an `O_P` rate is recovered from them only with `tₙ → ∞` arbitrarily slowly
(`X = O_P(ρ)` iff `P(X > ℓₙ ρ) → 0` for every `ℓₙ → ∞`). This is carried out for Theorem 3.3
in `EmpiricalProcess.Literature.DoubleMLNonlinearPaperRate`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open CCKModuli CCKConcentration CCKUnboundedEnvelope

/-! ### Enlarging the envelope of a VC-type class -/

section VCEnvelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

-- This lemma is general (not specific to double machine learning) and is a candidate for
-- relocation next to `IsVCType` in `EmpiricalProcess.Literature.CCKModuli`.
/-- A VC-type class stays VC-type, with the same constants, when its envelope is multiplied by
a constant `c ≥ 1` (packing numbers decrease in the radius). -/
theorem _root_.EmpiricalProcess.CCKModuli.IsVCType.const_mul_envelope {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} {A v : ℝ} (h : IsVCType 𝓕 F A v) {c : ℝ} (hc : 1 ≤ c) :
    IsVCType 𝓕 (fun x => c * F x) A v := by
  intro n y hy ε hε0 hε1
  have hnorm : eLpNorm (fun x => c * F x) 2 (empiricalMeasure y) =
      ‖c‖ₑ * eLpNorm F 2 (empiricalMeasure y) := by
    rw [show (fun x => c * F x) = c • F from rfl, eLpNorm_const_smul]
  have hy' : eLpNorm F 2 (empiricalMeasure y) ≠ 0 := by
    rw [hnorm] at hy
    exact right_ne_zero_of_mul hy
  refine le_trans (ENat.toENNReal_le.2 (lpPackingNumber_anti ?_)) (h n y hy' ε hε0 hε1)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hnorm, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by linarith)]
  have h0 : 0 ≤ ε * (eLpNorm F 2 (empiricalMeasure y)).toReal :=
    mul_nonneg hε0.le ENNReal.toReal_nonneg
  nlinarith

end VCEnvelope

/-! ### The mean of the supremum (first display of Lemma 6.2) -/

section MeanBound

/-- The factor `L = 1 + 2K (√(log (1 + A^v)) + √(v log (r ∨ 1)) + 2√v)` of the maximal
inequality, `K = rademacherConst`, `r = ‖F‖_{P,2}/σ`; it is of order `√(v log (A r))`. -/
noncomputable def vcMaximalFactor (A v r : ℝ) : ℝ :=
  1 + 2 * rademacherConst * (Real.sqrt (Real.log (1 + A ^ v)) +
    Real.sqrt (v * Real.log (max r 1)) + 2 * Real.sqrt v)

lemma one_le_vcMaximalFactor (A v r : ℝ) : 1 ≤ vcMaximalFactor A v r := by
  unfold vcMaximalFactor
  have : 0 ≤ (rademacherConst : ℝ) := NNReal.coe_nonneg _
  have : 0 ≤ 2 * (rademacherConst : ℝ) * (Real.sqrt (Real.log (1 + A ^ v)) +
    Real.sqrt (v * Real.log (max r 1)) + 2 * Real.sqrt v) := by positivity
  linarith

lemma vcMaximalFactor_mono (A : ℝ) {v : ℝ} (hv : 0 ≤ v) {r r' : ℝ} (h : r ≤ r') :
    vcMaximalFactor A v r ≤ vcMaximalFactor A v r' := by
  unfold vcMaximalFactor
  have hK : 0 ≤ (rademacherConst : ℝ) := NNReal.coe_nonneg _
  have hlog : Real.log (max r 1) ≤ Real.log (max r' 1) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max h le_rfl)
  have hs : Real.sqrt (v * Real.log (max r 1)) ≤ Real.sqrt (v * Real.log (max r' 1)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hv)
  gcongr

/-- The bound `4 L σ + (64 L² + 2) (n m_q)^{1/q} / √n` on `E ‖𝔾ₙ‖_𝓕` of
`integral_empProcNorm_le_vcMaximalMeanBound`, with `L = vcMaximalFactor A v (a/σ)`. -/
noncomputable def vcMaximalMeanBound (A v a σ mq q : ℝ) (n : ℕ) : ℝ :=
  4 * vcMaximalFactor A v (a / σ) * σ +
    (64 * vcMaximalFactor A v (a / σ) ^ 2 + 2) * (momentLevel n mq 1 q / Real.sqrt n)

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- If the envelope truncated at `M` vanishes in `L₂(μ)`, the empirical process of the truncated
class vanishes almost surely. -/
lemma integral_empProcNorm_trunc_eq_zero {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) {M : ℝ} (h0 : eLpNorm (envelopeTrunc F M F) 2 μ = 0) :
    ∫ y, empProcNorm μ (fun t => envelopeTrunc F M (f t)) y
      ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
  have hae : envelopeTrunc F M F =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).1 h0
  have hpt : ∀ t x, envelopeTrunc F M F x = 0 → envelopeTrunc F M (f t) x = 0 := fun t x hx => by
    have := abs_envelopeTrunc_le_envelopeTrunc (hfF t) M x
    rw [hx] at this
    exact abs_nonpos_iff.1 this
  have hint : ∀ t, ∫ x, envelopeTrunc F M (f t) x ∂μ = 0 := fun t =>
    integral_eq_zero_of_ae (hae.mono fun x hx => hpt t x hx)
  have hy : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => μ), ∀ i, envelopeTrunc F M F (y i) = 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hae
  rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hy.mono fun y hy => ?_), integral_zero]
  have he : ∀ t, empProc μ (envelopeTrunc F M (f t)) y = 0 := fun t => by
    simp only [empProc, hint t, sub_zero, hpt t _ (hy _), Finset.sum_const_zero, mul_zero]
  simp only [empProcNorm, he, abs_zero, Real.iSup_const_zero]

/-- **Lemma 6.2, first display** (p. C50; the maximal inequality of Chernozhukov, Chetverikov
and Kato (2014), Corollary 5.1), for a countable class `𝓕 = {f_t : t ∈ T}` of measurable
functions with measurable envelope `|f_t| ≤ F`, `F ∈ L₂(μ)`, `P|F|^q ≤ m_q` for some `q ≥ 1`,
`P f_t² ≤ σ²` (`σ > 0`), `‖F‖_{μ,2} ≤ a`, and VC-type with constants `A, v ≥ 0` (`IsVCType`):
for every `n ≥ 1`,
`E ‖𝔾ₙ‖_𝓕 ≤ 4 L σ + (64 L² + 2) (n m_q)^{1/q} / √n`, with
`L = 1 + 2K (√(log (1 + A^v)) + √(v log ((a/σ) ∨ 1)) + 2√v)` (`vcMaximalFactor`, `K` the
library's Rademacher chaining constant).

With `m_q = ‖F‖_{μ,q}^q`, `(n m_q)^{1/q} = n^{1/q} ‖F‖_{μ,q}`, and `L ≲ √(v log (A a/σ))`, so
the bound is of the order `σ √(v log (A ‖F‖/σ)) + v n^{1/q} ‖F‖_{μ,q} log (A ‖F‖/σ) / √n` of the
paper's (A.1). Notation: here `a` bounds `‖F‖_{μ,2}` and `A` is the VC constant; the paper's
entropy constant, also written `a` there, corresponds to `A` (up to the factor `2`).

Deviations from the paper's statement: (i) the term `v ‖M‖_{P,2} log(…)/√n` with
`M = max_{i ≤ n} F(Wᵢ)` is replaced by its upper bound `n^{1/q} ‖F‖_{P,q}` (`‖M‖_{P,2} ≤
‖M‖_{P,q} ≤ n^{1/q} ‖F‖_{P,q}` for `q ≥ 2`), the form in which the paper uses the lemma ((A.1)
and the proof of Lemma 6.3); (ii) `log (1 + A^v) + v log (a/σ)` replaces the paper's
`v log (a_paper ‖F‖/σ)`, and the constants are explicit; (iii) the class is countable (in
place of "suitably measurable"), VC-type in the library's packing form (a class with
`sup_Q N(ε‖F‖_{Q,2}, 𝓕, L₂(Q)) ≤ (a_paper/ε)^v` is VC-type here with `A = 2 a_paper`), `σ`
need not be at most `‖F‖_{P,2}`; only `q ≥ 1` is needed.

Proof: truncation at `M = (n m_q)^{1/q}` (the part above `M` contributes at most
`2√n P(F 1{F > M}) ≤ 2M/√n`), and the uniform-entropy maximal inequality with a variance bound
(van der Vaart and Wellner (2023), Theorem 2.14.2, p. 331, in the library's form) for the class
`(2M)⁻¹ f_t 1{F ≤ M}` with envelope `M⁻¹ F 1{F ≤ M} ≤ 1`, whose uniform entropy integral is
bounded through the VC-type property. Non-vacuity: `integral_empProcNorm_le_example`. -/
theorem integral_empProcNorm_le_vcMaximalMeanBound [Countable T] [Nonempty T] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 μ)
    (hfF : ∀ t x, |f t x| ≤ F x) {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) F A v) {a σ : ℝ} (hσ0 : 0 < σ)
    (ha : (eLpNorm F 2 μ).toReal ≤ a) (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ ^ 2)
    {q : ℝ} (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (hn : 0 < n) :
    ∫ y, empProcNorm μ f y ∂(Measure.pi fun _ : Fin n => μ) ≤
      vcMaximalMeanBound A v a σ mq q n := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set M := momentLevel n mq 1 q with hMdef
  obtain ⟨hM, -, he⟩ := moment_truncation_bounds (μ := μ) hFm hq hFq hmq0 hmq hn one_pos
  have hFi : Integrable F μ := hF2.integrable one_le_two
  set fM : T → S → ℝ := fun t => envelopeTrunc F M (f t) with hfMdef
  set FM : S → ℝ := envelopeTrunc F M F with hFMdef
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
  set L := vcMaximalFactor A v (a / σ) with hLdef
  have hL1 : 1 ≤ L := one_le_vcMaximalFactor _ _ _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hfMm : ∀ t, Measurable (fM t) := fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hfMF : ∀ t x, |fM t x| ≤ FM x := fun t => abs_envelopeTrunc_le_envelopeTrunc (hfF t) M
  -- Step 2: the truncated class
  have hstep2 : ∫ y, empProcNorm μ fM y ∂Pn ≤ 4 * L * σ + 64 * L ^ 2 * (M / Real.sqrt n) := by
    by_cases hFM0 : eLpNorm FM 2 μ = 0
    · rw [integral_empProcNorm_trunc_eq_zero hfF hFM0]
      have : 0 ≤ M / Real.sqrt n := by positivity
      nlinarith
    have hFMm : Measurable FM := measurable_envelopeTrunc hFm M hFm
    have hFMle : ∀ x, |FM x| ≤ M := abs_envelopeTrunc_self_le hF0 hM.le
    have hFMnn : ∀ x, 0 ≤ FM x := fun x => (abs_nonneg _).trans (hfMF (Classical.arbitrary T) x)
    have hFML2 : MemLp FM 2 μ := MemLp.of_bound hFMm.aestronglyMeasurable M
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFMle x)
    set a' := (eLpNorm FM 2 μ).toReal with ha'def
    have ha'0 : 0 < a' := ENNReal.toReal_pos hFM0 hFML2.eLpNorm_ne_top
    have hFMa : eLpNorm FM 2 μ = ENNReal.ofReal a' := (ENNReal.ofReal_toReal
      hFML2.eLpNorm_ne_top).symm
    have ha'a : a' ≤ a := by
      refine le_trans (ENNReal.toReal_mono hF2.eLpNorm_ne_top
        (eLpNorm_mono hFMm.aestronglyMeasurable fun x => ?_)) ha
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
      exact abs_envelopeTrunc_le (fun x => (abs_of_nonneg (hF0 x)).le) M x
    set m := min σ a' with hmdef
    have hm0 : 0 < m := lt_min hσ0 ha'0
    set δ := m / (2 * a') with hδdef
    have hδ0 : 0 < δ := by positivity
    have h2δ : 2 * δ = m / a' := by rw [hδdef]; field_simp
    have hδ2 : 2 * δ ≤ 1 := by rw [h2δ, div_le_one ha'0]; exact min_le_right _ _
    -- the rescaled class
    set c : ℝ := (2 * M)⁻¹ with hcdef
    have hc0 : 0 < c := by positivity
    set g : T → S → ℝ := fun t x => c * fM t x with hgdef
    set G : S → ℝ := fun x => c * (2 * FM x) with hGdef
    have hGeq : G = M⁻¹ • FM := by
      funext x; simp only [hGdef, hcdef, Pi.smul_apply, smul_eq_mul]; field_simp
    have hgm : ∀ t, Measurable (g t) := fun t => measurable_const.mul (hfMm t)
    have hGm : Measurable G := measurable_const.mul (measurable_const.mul hFMm)
    have hgG : ∀ t x, |g t x| ≤ G x := fun t x => by
      simp only [hgdef, hGdef, abs_mul, abs_of_pos hc0]
      have := hfMF t x
      have := hFMnn x
      nlinarith
    have hG1 : ∀ x, |G x| ≤ 1 := fun x => by
      rw [hGeq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hM),
        inv_mul_le_iff₀ hM, mul_one]
      exact hFMle x
    have hG2 : eLpNorm G 2 μ = ENNReal.ofReal (a' / M) := by
      rw [hGeq, eLpNorm_const_smul, hFMa, Real.eNorm_eq_ofReal (inv_pos.2 hM).le,
        ← ENNReal.ofReal_mul (inv_pos.2 hM).le, inv_mul_eq_div]
    have hG0 : eLpNorm G 2 μ ≠ 0 := by
      rw [hG2]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hfL2 : ∀ t, MemLp (f t) 2 μ := fun t => hF2.of_le (hfm t).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hfF t x)
    have hfML2 : ∀ t, MemLp (fM t) 2 μ := fun t => hFML2.of_le (hfMm t).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hFMnn x)]; exact hfMF t x)
    have hfMσ : ∀ t, eLpNorm (fM t) 2 μ ≤ ENNReal.ofReal σ := fun t => by
      rw [(hfML2 t).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : ∫ x, ‖fM t x‖ ^ (ENNReal.toReal 2) ∂μ = ∫ x, fM t x ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [heq, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      have hle : ∫ x, fM t x ^ 2 ∂μ ≤ σ ^ 2 := by
        refine le_trans (integral_mono (hfML2 t).integrable_sq (hfL2 t).integrable_sq
          fun x => ?_) (hσ t)
        simp only [hfMdef, envelopeTrunc]
        by_cases hx : F x ≤ M
        · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]
        · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx)]
          simpa using sq_nonneg (f t x)
      calc Real.sqrt (∫ x, fM t x ^ 2 ∂μ) ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hle
        _ = σ := Real.sqrt_sq hσ0.le
    have hfMa' : ∀ t, eLpNorm (fM t) 2 μ ≤ ENNReal.ofReal a' := fun t => by
      rw [← hFMa]
      refine eLpNorm_mono (hfMm t).aestronglyMeasurable fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hFMnn x)]
      exact hfMF t x
    have hvar : ∀ h ∈ range g, eLpNorm h 2 μ ≤ ENNReal.ofReal δ * eLpNorm G 2 μ := by
      rintro _ ⟨t, rfl⟩
      have hgt : g t = c • fM t := rfl
      have hm : eLpNorm (fM t) 2 μ ≤ ENNReal.ofReal m := by
        rcases min_cases σ a' with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [hmdef, h1]; exact hfMσ t
        · rw [hmdef, h1]; exact hfMa' t
      rw [hgt, eLpNorm_const_smul, hG2, Real.eNorm_eq_ofReal hc0.le,
        ← ENNReal.ofReal_mul hδ0.le]
      calc ENNReal.ofReal c * eLpNorm (fM t) 2 μ ≤ ENNReal.ofReal c * ENNReal.ofReal m := by
            gcongr
        _ = ENNReal.ofReal (δ * (a' / M)) := by
            rw [← ENNReal.ofReal_mul hc0.le]
            congr 1
            rw [hcdef, hδdef]
            field_simp
    have hmain := lintegral_empiricalSup_le_of_uniformEntropy_variance μ (countable_range g)
      (by rintro _ ⟨t, rfl⟩; exact hgm t) hGm (by rintro _ ⟨t, rfl⟩ x; exact hgG t x) hG1 hG0
      hδ0 hvar hn
    -- the entropy integral
    have hVCg : IsVCType (range g) G A v := by
      have h1 := hVC.image_envelopeTrunc hFm M
      have h2 := (h1.const_mul_envelope (c := 2) one_le_two).image_const_mul hc0.ne'
      have hr : (fun h x => c * h x) '' (envelopeTrunc F M '' range f) = range g := by
        rw [← range_comp, ← range_comp]; rfl
      rw [hr] at h2
      exact h2
    have hJ := uniformEntropyIntegral_le_of_isVCType hVCg hA hv (by positivity) hδ2
    have hlog : Real.log (1 / (2 * δ)) ≤ Real.log (max (a / σ) 1) := by
      have hpos : 0 < 1 / (2 * δ) := by positivity
      refine Real.log_le_log hpos ?_
      rw [h2δ, one_div_div]
      rcases min_cases σ a' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · rw [hmdef, h1]
        exact le_max_of_le_left (div_le_div_of_nonneg_right ha'a hσ0.le)
      · rw [hmdef, h1, div_self ha'0.ne']; exact le_max_right _ _
    have hvcb : vcEntropyBound A v (2 * δ) ≤ 2 * δ * (Real.sqrt (Real.log (1 + A ^ v)) +
        Real.sqrt (v * Real.log (max (a / σ) 1)) + 2 * Real.sqrt v) := by
      unfold vcEntropyBound
      gcongr
    have hΦ : ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral (range g) G (2 * δ) ≤
        ENNReal.ofReal (δ * L) := by
      have hK : 0 ≤ (rademacherConst : ℝ) := NNReal.coe_nonneg _
      calc ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral (range g) G (2 * δ)
          ≤ ENNReal.ofReal δ + rademacherConst *
              ENNReal.ofReal (vcEntropyBound A v (2 * δ)) := by gcongr; exact hJ
        _ = ENNReal.ofReal (δ + rademacherConst * vcEntropyBound A v (2 * δ)) := by
            rw [ENNReal.ofReal_add hδ0.le (mul_nonneg hK (vcEntropyBound_nonneg _ _
              (by positivity))), ENNReal.ofReal_mul hK, ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal (δ * L) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hLdef, vcMaximalFactor]
            nlinarith [mul_le_mul_of_nonneg_left hvcb hK]
    have hbound := four_mul_one_add_div_mul_le_ofReal (φ := δ * L) (d := δ ^ 2 * Real.sqrt n)
      (a := a' / M) (by positivity) (by positivity) (by positivity) hΦ
    rw [hG2] at hmain
    have hmain' := hmain.trans hbound
    set B1 := 4 * (δ * L) * (1 + 8 * (δ * L) / (δ ^ 2 * Real.sqrt n * (a' / M))) * (a' / M)
      with hB1
    have hB1eq : 2 * M * B1 = 4 * L * m + 64 * L ^ 2 * (M / Real.sqrt n) := by
      have hM0 : M ≠ 0 := hM.ne'
      have hs0 := hs.ne'
      have ha'0' := ha'0.ne'
      rw [hB1, hδdef]
      field_simp
      ring
    -- transfer to the truncated class
    have hpt : ∀ y : Fin n → S, ⨆ t, ‖empProc μ (fM t) y‖ₑ ≤ ENNReal.ofReal (2 * M) *
        (ENNReal.ofReal (Real.sqrt n) * empiricalSup μ (range g) n y) := fun y => by
      refine iSup_le fun t => ?_
      have hge : empProc μ (g t) y = c * empProc μ (fM t) y := empProc_const_mul c (fM t) y
      have habs : |empProc μ (fM t) y| = 2 * M * |empProc μ (g t) y| := by
        rw [hge, abs_mul, abs_of_pos hc0, ← mul_assoc, hcdef, mul_inv_cancel₀ (by positivity),
          one_mul]
      rw [Real.eNorm_eq_ofReal_abs, habs, ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact ofReal_abs_empProc_le_mul_empiricalSup (𝓗 := range g) hn (mem_range_self t) y
    have hlin : ∫⁻ y, ⨆ t, ‖empProc μ (fM t) y‖ₑ ∂Pn ≤ ENNReal.ofReal (2 * M * B1) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (2 * M) * ∫⁻ y, ENNReal.ofReal (Real.sqrt n) *
            empiricalSup μ (range g) n y ∂Pn ≤ ENNReal.ofReal (2 * M) * ENNReal.ofReal B1 := by
            gcongr
        _ = ENNReal.ofReal (2 * M * B1) := (ENNReal.ofReal_mul (by positivity)).symm
    have hB1nn : 0 ≤ 2 * M * B1 := by rw [hB1eq]; positivity
    have hint := integral_iSup_abs_le_of_lintegral_le (X := fun t => empProc μ (fM t))
      (fun t => (measurable_empProc (P := μ) (hfMm t) n).aemeasurable) hB1nn hlin
    change ∫ y, empProcNorm μ fM y ∂Pn ≤ 2 * M * B1 at hint
    refine hint.trans ?_
    rw [hB1eq]
    have : 4 * L * m ≤ 4 * L * σ := by
      have := min_le_left σ a'
      nlinarith
    linarith
  -- Step 1: the part above the truncation level
  have hfMF' : ∀ t x, |fM t x| ≤ F x := fun t x => (hfMF t x).trans
    ((le_abs_self _).trans (abs_envelopeTrunc_le (fun x => (abs_of_nonneg (hF0 x)).le) M x))
  have hstep1 : ∫ y, empProcNorm μ f y ∂Pn ≤
      ∫ y, empProcNorm μ fM y ∂Pn + 2 * (Real.sqrt n * envelopeTailMean μ F M) := by
    rw [← integral_remainderBound hFm hFi M, ← integral_add
      (integrable_empProcNorm hFi hfMm hfMF')
      (integrable_remainderBound hFm hFi M)]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => empProcNorm_nonneg f y)
      ((integrable_empProcNorm hFi hfMm hfMF').add
        (integrable_remainderBound hFm hFi M))
      (ae_of_all _ fun y => empProcNorm_le_trunc_add hFm hFi hfm hfF M y)
  unfold vcMaximalMeanBound
  rw [← hLdef, ← hMdef]
  linarith

end MeanBound

/-! ### The deviation inequality (second display of Lemma 6.2) -/

section Deviation

/-- The deviation level `2 B + σ √(2t) + ((8/3) t + 5γ) (n m_q/γ)^{1/q} / √n` of
`measureReal_empProcNorm_gt_vcMaximalDevBound_le`, `B = vcMaximalMeanBound A v a σ m_q q n`. -/
noncomputable def vcMaximalDevBound (A v a σ mq q : ℝ) (n : ℕ) (t γ : ℝ) : ℝ :=
  2 * vcMaximalMeanBound A v a σ mq q n + σ * Real.sqrt (2 * t) +
    ((8 / 3) * t + 5 * γ) * (momentLevel n mq γ q / Real.sqrt n)

lemma vcMaximalMeanBound_nonneg (A v a : ℝ) {σ mq : ℝ} (hσ : 0 ≤ σ) (hmq : 0 ≤ mq) (q : ℝ)
    (n : ℕ) : 0 ≤ vcMaximalMeanBound A v a σ mq q n := by
  unfold vcMaximalMeanBound momentLevel
  have := one_le_vcMaximalFactor A v (a / σ)
  have : 0 ≤ ((n : ℝ) * mq / 1) ^ (1 / q) := Real.rpow_nonneg (by positivity) _
  positivity

lemma vcMaximalDevBound_nonneg (A v a : ℝ) {σ mq : ℝ} (hσ : 0 ≤ σ) (hmq : 0 ≤ mq) (q : ℝ)
    (n : ℕ) {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 ≤ γ) : 0 ≤ vcMaximalDevBound A v a σ mq q n t γ := by
  unfold vcMaximalDevBound
  have := vcMaximalMeanBound_nonneg A v a hσ hmq q n
  have : 0 ≤ momentLevel n mq γ q := Real.rpow_nonneg (by positivity) _
  positivity

variable {S T : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {n : ℕ}

/-- **Lemma 6.2, second display** (p. C50; Chernozhukov, Chetverikov and Kato (2014),
Theorem 5.1 combined with Corollary 5.1): under the hypotheses of
`integral_empProcNorm_le_vcMaximalMeanBound`, for every `t ≥ 0` and `γ > 0`,
`Pⁿ(‖𝔾ₙ‖_𝓕 > 2B + σ √(2t) + ((8/3) t + 5γ) (n m_q/γ)^{1/q}/√n) ≤ e^{−t} + γ`, with
`B = vcMaximalMeanBound A v a σ m_q q n ≥ E ‖𝔾ₙ‖_𝓕`.

This is the paper's display "with probability `> 1 − t^{−q/2}`, `‖𝔾ₙ‖_𝓕 ≤ (1 + α) E ‖𝔾ₙ‖_𝓕 +
K(q)((σ + n^{-1/2} ‖M‖_{P,q}) √t + α⁻¹ n^{-1/2} ‖M‖_{P,2} t)`" at `α = 1`, in the form
proved in the library (`measureReal_empProcNorm_gt_le_of_moment`): the probability splits as
`e^{−t} + γ`, and `(n m_q/γ)^{1/q} = n^{1/q} γ^{-1/q} ‖F‖_{P,q}` (for `m_q = ‖F‖_{P,q}^q`)
replaces `‖M‖_{P,q}`. Taking `t = log n` and `γ = (log n)^{-1}` gives the paper's (A.1)
with probability at least `1 − 1/n − (log n)^{-1}`, up to the factor `(log n)^{1/q}` from
`γ^{-1/q}` (the paper absorbs `c` into `K(q, c)`).

Non-vacuity: `measureReal_empProcNorm_gt_vcMaximalDevBound_le_example`. -/
theorem measureReal_empProcNorm_gt_vcMaximalDevBound_le [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 μ) (hfF : ∀ t x, |f t x| ≤ F x) {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hVC : IsVCType (range f) F A v) {a σ : ℝ} (hσ0 : 0 < σ)
    (ha : (eLpNorm F 2 μ).toReal ≤ a) (hσ : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σ ^ 2)
    {q : ℝ} (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (hn : 0 < n) {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) :
    (Measure.pi fun _ : Fin n => μ).real
        {y | vcMaximalDevBound A v a σ mq q n t γ < empProcNorm μ f y} ≤
      Real.exp (-t) + γ := by
  have hE := integral_empProcNorm_le_vcMaximalMeanBound hfm hFm hF2 hfF hA hv hVC hσ0 ha hσ hq
    hFq hmq0 hmq hn
  have h := measureReal_empProcNorm_gt_le_of_moment hfm hFm hF2 hfF hσ0 hσ hq hFq hmq0 hmq hn
    hγ one_pos ht
  refine le_trans (measureReal_mono fun y hy => ?_) h
  simp only [Set.mem_ofPred_eq] at hy ⊢
  refine lt_of_le_of_lt ?_ hy
  unfold vcMaximalDevBound
  have : 0 ≤ momentLevel n mq γ q / Real.sqrt n := by
    have : 0 ≤ momentLevel n mq γ q := Real.rpow_nonneg (by positivity) _
    positivity
  nlinarith

end Deviation

/-! ### Separability of a parametric score class -/

section Separable

variable {d : ℕ} {𝒵 𝒲 : Type*}

/-- **Pointwise separability** of the class `{w ↦ g(w; θ, z) : θ ∈ U}`, uniformly in `z ∈ T`:
a countable `D ⊆ U` such that every `g(·; θ, z)` is the pointwise limit of a sequence
`g(·; θₖ, z)` with `θₖ ∈ D` (the "suitably measurable" condition of Assumption 3.4(b), in the
form of pointwise measurability, van der Vaart and Wellner (2023), Example 2.3.4, p. 174). It
holds whenever `θ ↦ g(w; θ, z)` is continuous on `U` (`scoreSeparable_of_continuousOn`). -/
def ScoreSeparable (g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (U : Set (Fin d → ℝ))
    (T : Set 𝒵) (D : Set (Fin d → ℝ)) : Prop :=
  D ⊆ U ∧ D.Countable ∧ ∀ z ∈ T, ∀ θ ∈ U, ∃ u : ℕ → Fin d → ℝ, (∀ k, u k ∈ D) ∧
    ∀ w, Tendsto (fun k => g (u k) z w) atTop (𝓝 (g θ z w))

/-- A score continuous in `θ` on `U` is pointwise separable over `U` (a countable dense subset
of `U` works). -/
theorem scoreSeparable_of_continuousOn {g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    {U : Set (Fin d → ℝ)} {T : Set 𝒵}
    (hg : ∀ z ∈ T, ∀ w, ContinuousOn (fun θ => g θ z w) U) :
    ∃ D, ScoreSeparable g U T D := by
  obtain ⟨D', hD'c, hD'd⟩ := TopologicalSpace.exists_countable_dense U
  refine ⟨Subtype.val '' D', fun _ ⟨x, _, hx⟩ => hx ▸ x.2, hD'c.image _, fun z hz θ hθ => ?_⟩
  obtain ⟨x, hxD, hx⟩ := mem_closure_iff_seq_limit.1 (hD'd.closure_eq ▸
    mem_univ (⟨θ, hθ⟩ : U))
  refine ⟨fun k => (x k).1, fun k => ⟨x k, hxD k, rfl⟩, fun w => ?_⟩
  have hx' : Tendsto (fun k => (x k).1) atTop (𝓝[U] θ) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_subtypeVal.tendsto _).comp hx,
      Eventually.of_forall fun k => (x k).2⟩
  exact ((hg z hz w) θ hθ).tendsto.comp hx'

end Separable

/-! ### Conditioning on the nuisance estimate -/

section CrossFit

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

omit [MeasurableSpace Ω] [MeasurableSpace 𝒵] in
/-- `√n (E_n g(W; θ, z) − P g(·; θ, z))ⱼ = 𝔾ₙ gⱼ(·; θ, z)`. -/
lemma sqrt_mul_empMoment_sub_popMoment_apply (P : Measure 𝒲) {n : ℕ} (hn : 0 < n)
    (g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin n → 𝒲) (θ : Fin d → ℝ) (z : 𝒵)
    (j : Fin d) :
    Real.sqrt n * (empMoment g y θ z - popMoment P g θ z) j =
      empProc P (fun w => g θ z w j) y := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hnr).ne'
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
  have key : ∀ a B : ℝ, Real.sqrt n * ((n : ℝ)⁻¹ * a - B) = (Real.sqrt n)⁻¹ * (a - n * B) :=
    fun a B => by
      field_simp
      rw [Real.sq_sqrt hnr.le]
  simp only [Pi.sub_apply, empMoment, popMoment, empProc, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact key _ _

omit [MeasurableSpace Ω] [MeasurableSpace 𝒵] in
/-- If `b ≥ 0` and `b < √n ‖E_n g(W; θ, z) − P g(·; θ, z)‖` (sup norm), some coordinate of the
empirical process exceeds `b`. -/
lemma exists_lt_abs_empProc_of_lt_sqrt_mul_norm (P : Measure 𝒲) {n : ℕ} (hn : 0 < n)
    (g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (y : Fin n → 𝒲) (θ : Fin d → ℝ) (z : 𝒵) {b : ℝ}
    (hb : 0 ≤ b) (h : b < Real.sqrt n * ‖empMoment g y θ z - popMoment P g θ z‖) :
    ∃ j, b < |empProc P (fun w => g θ z w j) y| := by
  by_contra hcon
  push Not at hcon
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have : Real.sqrt n * ‖empMoment g y θ z - popMoment P g θ z‖ ≤ b := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg hb).2 fun j => ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sqrt_mul_empMoment_sub_popMoment_apply P hn]
    exact hcon j
  linarith

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
lemma measurable_empMoment_uncurry {n : ℕ} {g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    (hgm : ∀ θ j, Measurable (Function.uncurry fun z w => g θ z w j)) (θ : Fin d → ℝ) :
    Measurable fun p : 𝒵 × (Fin n → 𝒲) => empMoment g p.2 θ p.1 := by
  refine measurable_pi_iff.2 fun j => ?_
  simp only [empMoment]
  exact measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (hgm θ j).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

omit [MeasurableSpace Ω] in
lemma measurable_popMoment {P : Measure 𝒲} [SFinite P] {g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    (hgm : ∀ θ j, Measurable (Function.uncurry fun z w => g θ z w j)) (θ : Fin d → ℝ) :
    Measurable fun z => popMoment P g θ z :=
  measurable_pi_iff.2 fun j =>
    ((hgm θ j).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

/-- **Lemma 6.2 applied conditionally on the auxiliary sample** (the step "applying Lemma 6.2 …
conditional on `(Wᵢ)_{i ∈ I^c}` and `I^c`, so that `η̂₀` is fixed after conditioning" in
Steps 1 and 3 of the proof of Lemma 6.3, pp. C60–C62), finite-`n` form. Let the main sample
`S` have law `Pⁿ`, let the nuisance estimate `Z = η̂` be independent of `S`, and let `T` be a
measurable set of nuisance values. Suppose that for every `z ∈ T` the class
`{gⱼ(·; θ, z) : θ ∈ U, j ≤ d}` has envelope `F_z` with `F_z ∈ L₂(P)`, `‖F_z‖_{P,2} ≤ a`,
`P|F_z|^q ≤ m_q`, `P gⱼ(·; θ, z)² ≤ σ²`, is VC-type with constants `(A, v)`, and is pointwise
separable through a countable `D ⊆ U` (`ScoreSeparable`). Then, with
`b = vcMaximalDevBound A v a σ m_q q n t γ`,
`Pr(∃ θ ∈ U, b < √n ‖E_n g(W; θ, η̂) − P g(·; θ, η̂)‖) ≤ Pr(η̂ ∉ T) + e^{−t} + γ`.

The conditional probability given `η̂ = z` is the `Pⁿ`-probability with `z` frozen (Fubini on
the product law); for `z ∈ T` it is bounded by
`measureReal_empProcNorm_gt_vcMaximalDevBound_le`.

Non-vacuity: `measure_exists_lt_sqrt_mul_norm_empMoment_sub_le_example`. -/
theorem measure_exists_lt_sqrt_mul_norm_empMoment_sub_le {P : Measure 𝒲}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {S : Ω → Fin n → 𝒲} (hS : Measurable S)
    (hlaw : μ.map S = Measure.pi fun _ => P) {Z : Ω → 𝒵} (hZ : Measurable Z)
    (hind : IndepFun Z S μ) {T : Set 𝒵} (hT : MeasurableSet T)
    {g : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ}
    (hgm : ∀ θ j, Measurable (Function.uncurry fun z w => g θ z w j))
    {U D : Set (Fin d → ℝ)} (hsep : ScoreSeparable g U T D)
    {F : 𝒵 → 𝒲 → ℝ} (hFm : ∀ z, Measurable (F z)) (hF2 : ∀ z ∈ T, MemLp (F z) 2 P)
    (hgF : ∀ z ∈ T, ∀ θ ∈ U, ∀ w j, |g θ z w j| ≤ F z w)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v)
    (hVC : ∀ z ∈ T, IsVCType {h | ∃ θ ∈ U, ∃ j, h = fun w => g θ z w j} (F z) A v)
    {a σ : ℝ} (hσ0 : 0 < σ) (ha : ∀ z ∈ T, (eLpNorm (F z) 2 P).toReal ≤ a)
    (hσ : ∀ z ∈ T, ∀ θ ∈ U, ∀ j, ∫ w, g θ z w j ^ 2 ∂P ≤ σ ^ 2)
    {q : ℝ} (hq : 1 ≤ q) (hFq : ∀ z ∈ T, Integrable (fun w => |F z w| ^ q) P) {mq : ℝ}
    (hmq0 : 0 < mq) (hmq : ∀ z ∈ T, ∫ w, |F z w| ^ q ∂P ≤ mq) {t γ : ℝ} (ht : 0 ≤ t)
    (hγ : 0 < γ) :
    μ {ω | ∃ θ ∈ U, vcMaximalDevBound A v a σ mq q n t γ <
        Real.sqrt n * ‖empMoment g (S ω) θ (Z ω) - popMoment P g θ (Z ω)‖} ≤
      μ {ω | Z ω ∉ T} + ENNReal.ofReal (Real.exp (-t) + γ) := by
  obtain ⟨hDU, hDc, hsq⟩ := hsep
  set b := vcMaximalDevBound A v a σ mq q n t γ with hbdef
  have hb0 : 0 ≤ b := vcMaximalDevBound_nonneg A v a hσ0.le hmq0.le q n ht hγ.le
  set e : (Fin d → ℝ) → 𝒵 → (Fin n → 𝒲) → Fin d → ℝ := fun θ z y =>
    empMoment g y θ z - popMoment P g θ z with hedef
  -- Step (i): reduction to the countable set `D`
  have hred : ∀ z ∈ T, ∀ y, ∀ θ ∈ U, b < Real.sqrt n * ‖e θ z y‖ →
      ∃ θ' ∈ D, b < Real.sqrt n * ‖e θ' z y‖ := by
    intro z hz y θ hθ hlt
    obtain ⟨u, huD, hu⟩ := hsq z hz θ hθ
    have hFi : Integrable (F z) P := (hF2 z hz).integrable one_le_two
    have hlim : Tendsto (fun k => e (u k) z y) atTop (𝓝 (e θ z y)) := by
      refine tendsto_pi_nhds.2 fun j => ?_
      simp only [hedef, Pi.sub_apply]
      refine Tendsto.sub ?_ ?_
      · simp only [empMoment]
        exact (tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.1 (hu (y i)) j).const_mul _
      · simp only [popMoment]
        refine tendsto_integral_of_dominated_convergence (F z)
          (fun k => ((hgm (u k) j).comp (measurable_const.prodMk
            measurable_id)).aestronglyMeasurable) hFi
          (fun k => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => tendsto_pi_nhds.1 (hu w) j)
        rw [Real.norm_eq_abs]
        exact hgF z hz (u k) (hDU (huD k)) w j
    have hev := ((continuous_norm.tendsto _).comp hlim).const_mul (Real.sqrt n)
    obtain ⟨k, hk⟩ := (hev.eventually (lt_mem_nhds hlt)).exists
    exact ⟨u k, huD k, hk⟩
  -- the measurable bad set
  set B : Set (𝒵 × (Fin n → 𝒲)) := {p | p.1 ∈ T ∧ ∃ θ ∈ D, b < Real.sqrt n * ‖e θ p.1 p.2‖}
    with hBdef
  have hBm : MeasurableSet B := by
    have h1 : B = (T ×ˢ univ) ∩ ⋃ θ ∈ D, {p | b < Real.sqrt n * ‖e θ p.1 p.2‖} := by
      ext p; simp [hBdef]
    rw [h1]
    refine (hT.prod MeasurableSet.univ).inter (MeasurableSet.biUnion hDc fun θ _ => ?_)
    have hme := (measurable_empMoment_uncurry (n := n) hgm θ).sub
      ((measurable_popMoment (P := P) hgm θ).comp measurable_fst)
    exact measurableSet_lt (measurable_const (a := b)) (hme.norm.const_mul (Real.sqrt n))
  -- each section of the bad set is small
  have hsec : ∀ z, (Measure.pi fun _ : Fin n => P) (Prod.mk z ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (-t) + γ) := by
    intro z
    by_cases hz : z ∈ T
    swap
    · have : Prod.mk z ⁻¹' B = ∅ := by
        ext y; simp [hBdef, hz]
      rw [this, measure_empty]; exact zero_le
    set I := Fin d × D
    set fz : I → 𝒲 → ℝ := fun p w => g p.2.1 z w p.1 with hfz
    by_cases hI : Nonempty I
    swap
    · have : Prod.mk z ⁻¹' B = ∅ := by
        ext y
        simp only [mem_preimage, hBdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
          not_exists]
        intro _ θ hθ hlt
        obtain ⟨j, -⟩ := exists_lt_abs_empProc_of_lt_sqrt_mul_norm P hn g y θ z hb0 hlt
        exact hI ⟨(j, ⟨θ, hθ⟩)⟩
      rw [this, measure_empty]; exact zero_le
    have : Countable D := hDc.to_subtype
    have hfzm : ∀ p, Measurable (fz p) := fun p =>
      (hgm p.2.1 p.1).comp (measurable_const.prodMk measurable_id)
    have hfzF : ∀ p w, |fz p w| ≤ F z w := fun p w => hgF z hz p.2.1 (hDU p.2.2) w p.1
    have hVCz : IsVCType (range fz) (F z) A v := (hVC z hz).mono (by
      rintro _ ⟨p, rfl⟩; exact ⟨p.2.1, hDU p.2.2, p.1, rfl⟩)
    have hdev := measureReal_empProcNorm_gt_vcMaximalDevBound_le hfzm (hFm z) (hF2 z hz) hfzF
      hA hv hVCz hσ0 (ha z hz) (fun p => hσ z hz p.2.1 (hDU p.2.2) p.1) hq (hFq z hz) hmq0
      (hmq z hz) hn ht hγ
    refine le_trans (measure_mono fun y hy => ?_) (le_trans (le_of_eq
      (ofReal_measureReal).symm) (ENNReal.ofReal_le_ofReal hdev))
    obtain ⟨-, θ, hθ, hlt⟩ := hy
    obtain ⟨j, hj⟩ := exists_lt_abs_empProc_of_lt_sqrt_mul_norm P hn g y θ z hb0 hlt
    have hFi : Integrable (F z) P := (hF2 z hz).integrable one_le_two
    exact lt_of_lt_of_le hj (abs_empProc_le_empProcNorm (f := fz) hFi hfzm hfzF y (j, ⟨θ, hθ⟩))
  -- Fubini on the product law
  have hjoint : μ.map (fun ω => (Z ω, S ω)) = (μ.map Z).prod (Measure.pi fun _ => P) := by
    rw [hind.map_prod_eq_prod_map_map hZ.aemeasurable hS.aemeasurable, hlaw]
  have hBμ : μ ((fun ω => (Z ω, S ω)) ⁻¹' B) ≤ ENNReal.ofReal (Real.exp (-t) + γ) := by
    rw [← Measure.map_apply (hZ.prodMk hS) hBm, hjoint, Measure.prod_apply hBm]
    calc ∫⁻ z, (Measure.pi fun _ : Fin n => P) (Prod.mk z ⁻¹' B) ∂(μ.map Z)
        ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (-t) + γ) ∂(μ.map Z) := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-t) + γ) := by
          rw [lintegral_const, measure_univ, mul_one]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    (add_le_add le_rfl hBμ))
  obtain ⟨θ, hθ, hlt⟩ := hω
  by_cases hz : Z ω ∈ T
  · obtain ⟨θ', hθ', hlt'⟩ := hred (Z ω) hz (S ω) θ hθ hlt
    exact Or.inr ⟨hz, θ', hθ', hlt'⟩
  · exact Or.inl hz

end CrossFit

/-! ### The asymptotic bounds `I₂` and `I₅` of Lemma 6.3 -/

section Asymptotic

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]

/-- **Conditions on a sequence of score classes** under which the maximal inequality
(Lemma 6.2) applies conditionally on the nuisance estimate: for every `n` and every nuisance
value `z ∈ Tₙ`, the class `{gₙⱼ(·; θ, z) : θ ∈ Uₙ, j ≤ d}` is jointly measurable in `(z, w)`,
pointwise separable (`ScoreSeparable`), has a measurable envelope `Fₙ(z, ·) ∈ L₂(Pₙ)` with
`‖Fₙ(z, ·)‖_{Pₙ,2} ≤ aₙ` and `Pₙ|Fₙ(z, ·)|^q ≤ m_q` (`q ≥ 1`), satisfies
`Pₙ gₙⱼ(·; θ, z)² ≤ σₙ²` (`σₙ > 0`), and is VC-type with constants `(A, v)` (`IsVCType`).

For the class `𝓕_{1,η}` of Assumption 3.4(b), p. C28, these are the paper's conditions:
(3.12) gives VC-type with `(2a, v)` (packing form), and `‖F_{1,η}‖_{P,q} ≤ c₁` gives
`m_q = c₁^q`; "suitably measurable" is made precise as pointwise separability. -/
structure ScoreClassConditions (P : ℕ → Measure 𝒲) (g : ℕ → (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ)
    (U : ℕ → Set (Fin d → ℝ)) (T : ℕ → Set 𝒵) (F : ℕ → 𝒵 → 𝒲 → ℝ) (A v q mq : ℝ)
    (a σ : ℕ → ℝ) : Prop where
  measurable_score : ∀ n θ j, Measurable (Function.uncurry fun z w => g n θ z w j)
  separable : ∀ n, ∃ D, ScoreSeparable (g n) (U n) (T n) D
  measurable_envelope : ∀ n z, Measurable (F n z)
  memLp_envelope : ∀ n, ∀ z ∈ T n, MemLp (F n z) 2 (P n)
  envelope : ∀ n, ∀ z ∈ T n, ∀ θ ∈ U n, ∀ w j, |g n θ z w j| ≤ F n z w
  A_nonneg : 0 ≤ A
  v_nonneg : 0 ≤ v
  vcType : ∀ n, ∀ z ∈ T n, IsVCType {h | ∃ θ ∈ U n, ∃ j, h = fun w => g n θ z w j} (F n z) A v
  σ_pos : ∀ n, 0 < σ n
  norm_envelope_le : ∀ n, ∀ z ∈ T n, (eLpNorm (F n z) 2 (P n)).toReal ≤ a n
  variance_le : ∀ n, ∀ z ∈ T n, ∀ θ ∈ U n, ∀ j, ∫ w, g n θ z w j ^ 2 ∂(P n) ≤ σ n ^ 2
  one_le_q : 1 ≤ q
  integrable_envelope_rpow : ∀ n, ∀ z ∈ T n, Integrable (fun w => |F n z w| ^ q) (P n)
  mq_pos : 0 < mq
  moment_envelope : ∀ n, ∀ z ∈ T n, ∫ w, |F n z w| ^ q ∂(P n) ≤ mq

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `e^{−tₙ} + γₙ → 0` in `ℝ≥0∞` when `tₙ → ∞` and `γₙ → 0`. -/
lemma tendsto_ofReal_exp_neg_add {t γ : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hγ : Tendsto γ atTop (𝓝 0)) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-t n) + γ n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.exp (-t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have h2 := ENNReal.tendsto_ofReal (h1.add hγ)
  rwa [add_zero, ENNReal.ofReal_zero] at h2

/-- **Lemma 6.2 conditionally on the nuisance estimate, asymptotic form**: under
`ScoreClassConditions`, with main samples `Sₙ ∼ Pₙⁿ`, nuisance estimates `Zₙ` independent of
`Sₙ` with `Pr(Zₙ ∉ Tₙ) → 0`, sequences `tₙ ≥ 0`, `tₙ → ∞`, `γₙ > 0`, `γₙ → 0`, and levels
`bₙ ≥ vcMaximalDevBound A v aₙ σₙ m_q q n tₙ γₙ` eventually,
`Pr(∃ θ ∈ Uₙ, bₙ < √n ‖E_n gₙ(W; θ, Zₙ) − Pₙ gₙ(·; θ, Zₙ)‖) → 0`.

Non-vacuity: through `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_example`
(`EmpiricalProcess.Literature.DoubleMLExample`); the finite-`n` form is exercised in
`measure_exists_lt_sqrt_mul_norm_empMoment_sub_le_example`. -/
theorem tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲} (hS : ∀ n, Measurable (S n))
    (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n) {Z : ℕ → Ω → 𝒵}
    (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ) {T : ℕ → Set 𝒵}
    (hT : ∀ n, MeasurableSet (T n)) (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {g : ℕ → (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {U : ℕ → Set (Fin d → ℝ)}
    {F : ℕ → 𝒵 → 𝒲 → ℝ} {A v q mq : ℝ} {a σ : ℕ → ℝ}
    (hC : ScoreClassConditions P g U T F A v q mq a σ) {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n) (hγ : Tendsto γ atTop (𝓝 0))
    {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, vcMaximalDevBound A v (a n) (σ n) mq q n (t n) (γ n) ≤ b n) :
    Tendsto (fun n => μ {ω | ∃ θ ∈ U n, b n <
      Real.sqrt n * ‖empMoment (g n) (S n ω) θ (Z n ω) - popMoment (P n) (g n) θ (Z n ω)‖})
      atTop (𝓝 0) := by
  have hsum := hZT.add (tendsto_ofReal_exp_neg_add ht hγ)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hb, eventually_gt_atTop 0] with n hbn hn
  obtain ⟨D, hD⟩ := hC.separable n
  refine le_trans (measure_mono fun ω hω => ?_) (measure_exists_lt_sqrt_mul_norm_empMoment_sub_le
    hn (hS n) (hlaw n) (hZ n) (hind n) (hT n) (hC.measurable_score n) hD
    (hC.measurable_envelope n) (hC.memLp_envelope n) (hC.envelope n) hC.A_nonneg hC.v_nonneg
    (hC.vcType n) (hC.σ_pos n) (hC.norm_envelope_le n) (hC.variance_le n) hC.one_le_q
    (hC.integrable_envelope_rpow n) hC.mq_pos (hC.moment_envelope n) (ht0 n) (hγ0 n))
  obtain ⟨θ, hθ, hlt⟩ := hω
  exact ⟨θ, hθ, lt_of_le_of_lt hbn hlt⟩

/-- **The bound on `I₂` in Step 1 of the proof of Lemma 6.3** (p. C60): under
`ScoreClassConditions` for the score class `{ψⱼ(·; θ, z) : θ ∈ Θₙ}` itself (the class `𝓕_{1,η}`
of Assumption 3.4(b)), cross-fitting independence, `Pr(η̂ₙ ∉ Tₙ) → 0`, and levels `ιₙ` with
`√n ιₙ ≥ vcMaximalDevBound A v aₙ σₙ m_q q n tₙ γₙ` eventually,
`Pr(∃ θ ∈ Θₙ, ιₙ < ‖E_n ψ(W; θ, η̂ₙ) − Pₙ ψ(·; θ, η̂ₙ)‖) → 0`. This is the hypothesis `hI2` of
`tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt`.

With `σₙ = c₁ ≥ ‖F‖_{P,2}`, `t = log n` and `γ = (log n)^{-1}`, the level includes
`σₙ √(2tₙ) = c₁ √(2 log n)` and is of order
`n^{-1/2}(√(log n) + n^{-1/2+1/q} (log n)^{1+1/q})` (the paper's display:
`n^{-1/2}(1 + n^{-1/2+1/q} log n)`; see the module docstring), so `ιₙ = o(τₙ)` still holds for
`τₙ ≥ n^{-1/2} log n`, `q > 2`. With `tₙ → ∞` arbitrarily slowly the first term is
`n^{-1/2} √tₙ`. Non-vacuity: as for `tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub`. -/
theorem tendsto_measure_exists_lt_norm_empMoment_sub_popMoment {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲} (hS : ∀ n, Measurable (S n))
    (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n) {Z : ℕ → Ω → 𝒵}
    (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ) {T : ℕ → Set 𝒵}
    (hT : ∀ n, MeasurableSet (T n)) (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {Θ : ℕ → Set (Fin d → ℝ)}
    {F : ℕ → 𝒵 → 𝒲 → ℝ} {A v q mq : ℝ} {a σ : ℕ → ℝ}
    (hC : ScoreClassConditions P (fun _ => ψ) Θ T F A v q mq a σ) {t γ : ℕ → ℝ}
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0)) {ι : ℕ → ℝ}
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A v (a n) (σ n) mq q n (t n) (γ n) ≤ Real.sqrt n * ι n) :
    Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n,
      ι n < ‖empMoment ψ (S n ω) θ (Z n ω) - popMoment (P n) ψ θ (Z n ω)‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub hS hlaw hZ hind hT hZT hC ht0
    ht hγ0 hγ hι
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  obtain ⟨θ, hθ, hlt⟩ := hω
  exact ⟨θ, hθ, mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.2 (by exact_mod_cast hn))⟩

omit [MeasurableSpace 𝒲] [MeasurableSpace 𝒵] in
lemma empMoment_sub_const {n : ℕ} (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) (θ₀ : Fin d → ℝ)
    (η₀ : 𝒵) (y : Fin n → 𝒲) (θ : Fin d → ℝ) (z : 𝒵) :
    empMoment (fun θ z w => ψ θ z w - ψ θ₀ η₀ w) y θ z =
      empMoment ψ y θ z - empMoment ψ y θ₀ η₀ := by
  funext j
  simp only [empMoment, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- **The bound on `I₅` in Step 3 of the proof of Lemma 6.3** ((A.36)–(A.37), p. C62): under
`ScoreClassConditions` for the class
`𝓕₂ = {ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀) : θ ∈ Θₙ, ‖θ − θ₀‖ ≤ τₙ}` with envelope `F₂` (the paper:
`F₂ = F_{1,η̂} + F_{1,η₀}` and `σₙ = C r′_N`, the definition of `r′_N` in Assumption 3.4(c)),
integrability of `ψⱼ(·; θ, z)` for `θ ∈ Θₙ`, `z ∈ Tₙ` and of `ψⱼ(·; θ₀, η₀)`,
`Pₙ ψ(·; θ₀, η₀) = 0` (2.1), and levels `Δₙ ≥ vcMaximalDevBound A v aₙ σₙ m_q q n tₙ γₙ`
eventually,
`Pr(∃ θ ∈ Θₙ, ‖θ − θ₀‖ ≤ τₙ, Δₙ < √n ‖E_n ψ(W; θ, η̂ₙ) − E_n ψ(W; θ₀, η₀) − Pₙ ψ(·; θ, η̂ₙ)‖)`
`→ 0`. This is the hypothesis `hI5` of `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt`.

With `σₙ = C r′_N`, `t = log n`, `γ = (log n)^{-1}`, the level is of order
`r′_N √(log (1/r′_N)) + C r′_N √(2 log n) + n^{-1/2+1/q} (log n)^{1/q} (log (1/r′_N) + log n)`;
the term `σₙ √(2tₙ) = C r′_N √(2 log n)` is not in the paper's (A.37),
`r′_N log^{1/2}(1/r′_N) + n^{-1/2+1/q} log n`. (A.37) as an `O_P` rate is recovered from this
theorem only with `tₙ → ∞` arbitrarily slowly (`X = O_P(ρ)` iff `P(X > ℓₙ ρ) → 0` for every
`ℓₙ → ∞`), with `σₙ = max(C r′_N, n^{-1/2})`. Non-vacuity: as for
`tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub`. -/
theorem tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲} (hS : ∀ n, Measurable (S n))
    (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n) {Z : ℕ → Ω → 𝒵}
    (hZ : ∀ n, Measurable (Z n)) (hind : ∀ n, IndepFun (Z n) (S n) μ) {T : ℕ → Set 𝒵}
    (hT : ∀ n, MeasurableSet (T n)) (hZT : Tendsto (fun n => μ {ω | Z n ω ∉ T n}) atTop (𝓝 0))
    {ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ} {Θ : ℕ → Set (Fin d → ℝ)} {θ₀ : ℕ → Fin d → ℝ}
    {η₀ : ℕ → 𝒵} {τ : ℕ → ℝ}
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hint : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, Integrable (fun w => ψ θ z w j) (P n))
    (hint0 : ∀ n j, Integrable (fun w => ψ (θ₀ n) (η₀ n) w j) (P n))
    {F : ℕ → 𝒵 → 𝒲 → ℝ} {A v q mq : ℝ} {a σ : ℕ → ℝ}
    (hC : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F A v q mq a σ) {t γ : ℕ → ℝ}
    (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0)) {Δ : ℕ → ℝ}
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A v (a n) (σ n) mq q n (t n) (γ n) ≤ Δ n) :
    Tendsto (fun n => μ {ω | ∃ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n ∧
      Δ n < Real.sqrt n * ‖empMoment ψ (S n ω) θ (Z n ω) -
        empMoment ψ (S n ω) (θ₀ n) (η₀ n) - popMoment (P n) ψ θ (Z n ω)‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub hS hlaw hZ hind hT hZT hC ht0
    ht hγ0 hγ hΔ
  have hsum := hZT.add h
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  obtain ⟨θ, hθ, hτ, hlt⟩ := hω
  by_cases hz : Z n ω ∈ T n
  · right
    refine ⟨θ, ⟨hθ, hτ⟩, ?_⟩
    have hpop : popMoment (P n) (fun θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w) θ (Z n ω) =
        popMoment (P n) ψ θ (Z n ω) := by
      funext j
      have h0 := congrFun (hm0 n) j
      simp only [popMoment, Pi.sub_apply, Pi.zero_apply] at h0 ⊢
      rw [integral_sub (hint n _ hz θ hθ j) (hint0 n j), h0, sub_zero]
    rw [empMoment_sub_const, hpop]
    exact hlt
  · exact Or.inl hz

end Asymptotic

/-! ### Lemma 6.3 from the maximal inequality -/

section Lemma63

open Matrix

variable {d : ℕ} {Ω 𝒲 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲] [MeasurableSpace 𝒵]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **Chebyshev's bound for a main sample with law `Pₙⁿ`**: if `fₙ ∈ L₂(Pₙ)` with
`Pₙ fₙ² ≤ C`, then `𝔾ₙ fₙ(Sₙ) = O_P(1)` (the bound "`E_P[‖√n E_n ψ(W; θ₀, η₀)‖]` is bounded"
in Step 4 of the proof of Lemma 6.3, p. C62). -/
theorem isBoundedInProbability_empProc_of_map_eq {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒲} (hS : ∀ n, Measurable (S n))
    (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n) {f : ℕ → 𝒲 → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (P n)) {C : ℝ} (hC : ∀ n, ∫ w, f n w ^ 2 ∂(P n) ≤ C) :
    IsBoundedInProbability μ (fun n ω => empProc (P n) (f n) (S n ω)) := by
  intro δ hδ
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (|C| / M ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℝ => |C| / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨M, hM, hMpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨M, Eventually.of_forall fun n => ?_⟩
  calc μ {ω | M ≤ |empProc (P n) (f n) (S n ω)|}
      ≤ (μ.map (S n)) {y | M ≤ |empProc (P n) (f n) y|} :=
        Measure.le_map_apply (hS n).aemeasurable {y | M ≤ |empProc (P n) (f n) y|}
    _ = (Measure.pi fun _ : Fin n => P n) {y | M ≤ |empProc (P n) (f n) y|} := by
        rw [hlaw n]
    _ ≤ ENNReal.ofReal ((∫ w, f n w ^ 2 ∂(P n)) / M ^ 2) :=
        measure_abs_empProc_ge_le (P n) (hf n) hMpos n
    _ ≤ ENNReal.ofReal (|C| / M ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((hC n).trans (le_abs_self _))
          (by positivity))
    _ ≤ δ := hM

omit [MeasurableSpace 𝒵] in
/-- `√n E_n ψ(W; θ₀, η₀)ⱼ = 𝔾ₙ ψⱼ(·; θ₀, η₀)` when `P ψ(·; θ₀, η₀) = 0`. -/
lemma sqrt_mul_empMoment_apply_of_popMoment_eq_zero (P : Measure 𝒲) {n : ℕ}
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {θ₀ : Fin d → ℝ} {η₀ : 𝒵}
    (hm0 : popMoment P ψ θ₀ η₀ = 0) (y : Fin n → 𝒲) (j : Fin d) :
    Real.sqrt n * empMoment ψ y θ₀ η₀ j = empProc P (fun w => ψ θ₀ η₀ w j) y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empMoment, empProc]
  have h := sqrt_mul_empMoment_sub_popMoment_apply P hn ψ y θ₀ η₀ j
  rwa [hm0, sub_zero] at h

/-- **Lemma 6.3** (p. C60; proof pp. C60–C62) **with the maximal inequality**: the conclusion
of `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt` without its hypotheses `hI2`, `hI5`
and `hΨ0`, which are derived here from Lemma 6.2 applied conditionally on the auxiliary sample
(`tendsto_measure_exists_lt_norm_empMoment_sub_popMoment`,
`tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub`) and from Chebyshev's inequality.

Hypotheses beyond the population-level ones of Lemma 6.3 (identification, `I₁` bound,
linearization (A.35), `ε_N`-minimization, `Pr(η̂ ∉ T_N) → 0`, `√n min(τ_N, R_N) → ∞`,
`2(ε_N + 2r_N + 2ι_N) ≤ c₀ τ_N`, `τ_N < 1`):

* sampling: the main sample `Sₙ` has law `Pₙⁿ`, the nuisance estimate `η̂ₙ` is independent of
  `Sₙ`, `T_N` is measurable and contains `η₀`, and `θ₀ ∈ Θ_N`;
* the score class `{ψⱼ(·; θ, z) : θ ∈ Θ_N}` satisfies `ScoreClassConditions` (Assumption
  3.4(b): envelope `F₁` in `L^q`, entropy (3.12), suitable measurability) and the difference
  class `{ψⱼ(·; θ, z) − ψⱼ(·; θ₀, η₀) : θ ∈ Θ_N, ‖θ − θ₀‖ ≤ τ_N}` satisfies them with an
  envelope `F₂` and variance bound `σ₂ₙ` (the paper: `F₂ = F_{1,η̂} + F_{1,η₀}`, entropy from
  (3.12) by the argument of Andrews (1994b), Theorem 3, and `σ₂ₙ = C r′_N`);
* `Pₙ ψⱼ(·; θ₀, η₀)² ≤ C` (implied by `‖F_{1,η₀}‖_{P,q} ≤ c₁`, `q ≥ 2`);
* levels: sequences `tₙ → ∞`, `γₙ → 0` with `vcMaximalDevBound` for the first class at most
  `√n ι_N` and for the second at most `Δ_N`, eventually (the rates `I₂ ≲ ι_N` and (A.37)).

Conclusion: with probability tending to one,
`√n ‖E_n ψ(W; θ₀, η₀) + J₀(θ̌ − θ₀)‖ ≤ 2Δ_N + √n (2(λ_N + λ′_N) + ε_N)`.

Non-vacuity: `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal_example`
(`EmpiricalProcess.Literature.DoubleMLExample`), with all hypotheses and explicit level
sequences `tₙ, γₙ, ιₙ, Δₙ`; the conditional maximal inequality is also exercised in
`measure_exists_lt_sqrt_mul_norm_empMoment_sub_le_example` and the population-level hypotheses
in `tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_example`. -/
theorem tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt_of_maximal {P : ℕ → Measure 𝒲}
    [∀ n, IsProbabilityMeasure (P n)]
    (ψ : (Fin d → ℝ) → 𝒵 → 𝒲 → Fin d → ℝ) {S : (n : ℕ) → Ω → Fin n → 𝒲}
    {Zh : ℕ → Ω → 𝒵} {θ₀ : ℕ → Fin d → ℝ} {η₀ : ℕ → 𝒵} {Θ : ℕ → Set (Fin d → ℝ)}
    {T : ℕ → Set 𝒵} {J : ℕ → Matrix (Fin d) (Fin d) ℝ} {c₀ : ℝ}
    {ε r ι τ lam lam' Δ R : ℕ → ℝ} {θc : ℕ → Ω → Fin d → ℝ}
    (hc₀ : 0 < c₀) (hJ : ∀ n v, c₀ * ‖v‖ ≤ ‖J n *ᵥ v‖)
    (hm0 : ∀ n, popMoment (P n) ψ (θ₀ n) (η₀ n) = 0)
    (hΘ : ∀ n θ, ‖θ - θ₀ n‖ ≤ R n → θ ∈ Θ n)
    (hident : ∀ n, ∀ θ ∈ Θ n,
      min ‖J n *ᵥ (θ - θ₀ n)‖ c₀ ≤ 2 * ‖popMoment (P n) ψ θ (η₀ n)‖)
    (hI1 : ∀ n, ∀ θ ∈ Θ n, ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - popMoment (P n) ψ θ (η₀ n)‖ ≤ r n)
    (hlin : ∀ n, ∀ θ ∈ Θ n, ‖θ - θ₀ n‖ ≤ τ n → ∀ z ∈ T n,
      ‖popMoment (P n) ψ θ z - J n *ᵥ (θ - θ₀ n)‖ ≤ lam n + lam' n)
    (hθc : ∀ n ω, θc n ω ∈ Θ n)
    (hopt : ∀ n ω, ∀ θ ∈ Θ n, ‖empMoment ψ (S n ω) (θc n ω) (Zh n ω)‖ ≤
      ‖empMoment ψ (S n ω) θ (Zh n ω)‖ + ε n)
    (hZT : Tendsto (fun n => μ {ω | Zh n ω ∉ T n}) atTop (𝓝 0))
    (hτR : Tendsto (fun n : ℕ => Real.sqrt n * min (τ n) (R n)) atTop atTop)
    (hsmall : ∀ᶠ n in atTop, 2 * (ε n + 2 * r n + 2 * ι n) ≤ c₀ * τ n)
    (hτ1 : ∀ᶠ n in atTop, τ n < 1)
    -- sampling
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    (hZh : ∀ n, Measurable (Zh n)) (hind : ∀ n, IndepFun (Zh n) (S n) μ)
    (hTm : ∀ n, MeasurableSet (T n)) (hη₀T : ∀ n, η₀ n ∈ T n) (hθ₀Θ : ∀ n, θ₀ n ∈ Θ n)
    -- the two score classes
    {F₁ : ℕ → 𝒵 → 𝒲 → ℝ} {A₁ v₁ q₁ m₁ : ℝ} {a₁ σ₁ : ℕ → ℝ}
    (hC₁ : ScoreClassConditions P (fun _ => ψ) Θ T F₁ A₁ v₁ q₁ m₁ a₁ σ₁)
    {F₂ : ℕ → 𝒵 → 𝒲 → ℝ} {A₂ v₂ q₂ m₂ : ℝ} {a₂ σ₂ : ℕ → ℝ}
    (hC₂ : ScoreClassConditions P (fun n θ z w => ψ θ z w - ψ (θ₀ n) (η₀ n) w)
      (fun n => Θ n ∩ {θ | ‖θ - θ₀ n‖ ≤ τ n}) T F₂ A₂ v₂ q₂ m₂ a₂ σ₂)
    {C : ℝ} (hψ0 : ∀ n j, ∫ w, ψ (θ₀ n) (η₀ n) w j ^ 2 ∂(P n) ≤ C)
    -- levels
    {t γ : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht : Tendsto t atTop atTop) (hγ0 : ∀ n, 0 < γ n)
    (hγ : Tendsto γ atTop (𝓝 0))
    (hι : ∀ᶠ n in atTop,
      vcMaximalDevBound A₁ v₁ (a₁ n) (σ₁ n) m₁ q₁ n (t n) (γ n) ≤ Real.sqrt n * ι n)
    (hΔ : ∀ᶠ n in atTop, vcMaximalDevBound A₂ v₂ (a₂ n) (σ₂ n) m₂ q₂ n (t n) (γ n) ≤ Δ n) :
    Tendsto (fun n => μ {ω | 2 * Δ n + Real.sqrt n * (2 * (lam n + lam' n) + ε n) <
      Real.sqrt n * ‖empMoment ψ (S n ω) (θ₀ n) (η₀ n) + J n *ᵥ (θc n ω - θ₀ n)‖})
      atTop (𝓝 0) := by
  have hmeas : ∀ n θ z j, Measurable fun w => ψ θ z w j := fun n θ z j =>
    (hC₁.measurable_score n θ j).comp (measurable_const.prodMk measurable_id)
  have hL2 : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, MemLp (fun w => ψ θ z w j) 2 (P n) :=
    fun n z hz θ hθ j => (hC₁.memLp_envelope n z hz).of_le (hmeas n θ z j).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (hC₁.envelope n z hz θ hθ w j).trans (le_abs_self _))
  have hint : ∀ n, ∀ z ∈ T n, ∀ θ ∈ Θ n, ∀ j, Integrable (fun w => ψ θ z w j) (P n) :=
    fun n z hz θ hθ j => (hL2 n z hz θ hθ j).integrable one_le_two
  have hI2 := tendsto_measure_exists_lt_norm_empMoment_sub_popMoment hS hlaw hZh hind hTm hZT
    hC₁ ht0 ht hγ0 hγ hι
  have hI5 := tendsto_measure_exists_lt_sqrt_mul_norm_empMoment_sub_sub hS hlaw hZh hind hTm hZT
    hm0 hint (fun n j => hint n _ (hη₀T n) _ (hθ₀Θ n) j) hC₂ ht0 ht hγ0 hγ hΔ
  have hΨ0 : ∀ j, IsBoundedInProbability μ (fun (n : ℕ) ω =>
      Real.sqrt n * empMoment ψ (S n ω) (θ₀ n) (η₀ n) j) := fun j => by
    have h := isBoundedInProbability_empProc_of_map_eq hS hlaw
      (fun n => hL2 n _ (hη₀T n) _ (hθ₀Θ n) j) (fun n => hψ0 n j)
    simpa only [sqrt_mul_empMoment_apply_of_popMoment_eq_zero _ ψ (hm0 _)] using h
  exact tendsto_measure_sqrt_mul_norm_empMoment_add_mulVec_gt ψ hc₀ hJ hm0 hΘ hident hI1 hlin
    hθc hopt hZT hI2 hI5 hΨ0 hτR hsmall hτ1

end Lemma63

/-! ### Non-vacuity -/

section Examples

lemma isVCType_range_unit_id :
    IsVCType (Set.range fun (_ : Unit) (x : ℝ) => x) (fun x : ℝ => |x|) 1 1 := by
  have h := isVCType_of_encard_le (𝓕 := Set.range fun (_ : Unit) (x : ℝ) => x) (k := 1)
    (by rw [Set.range_const, Set.encard_singleton]; norm_num) (fun x : ℝ => |x|)
  simpa using h

/-- **Non-vacuity of `integral_empProcNorm_le_vcMaximalMeanBound`** (Lemma 6.2, first display),
with an unbounded envelope and a nontrivial left side: for the standard Gaussian law, the class
`{x ↦ x}` with envelope `|x|`, `A = v = 1`, `σ = 1`, `q = 2`, `m_q = 1` and
`a = ‖|x|‖_{N(0,1),2}`, `E |n^{-1/2} ∑ᵢ Xᵢ| ≤ vcMaximalMeanBound 1 1 a 1 1 2 n` (the left side
is `√(2/π)`). -/
theorem integral_empProcNorm_le_example {n : ℕ} (hn : 0 < n) :
    ∫ y, empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ≤
      vcMaximalMeanBound 1 1 (eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1)).toReal 1 1 2 n :=
  integral_empProcNorm_le_vcMaximalMeanBound (fun _ => measurable_id') continuous_abs.measurable
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs (fun _ _ => le_rfl)
    zero_le_one zero_le_one isVCType_range_unit_id one_pos le_rfl
    (fun _ => by rw [one_pow, integral_sq_gaussianReal_zero_one]) one_le_two
    integrable_abs_rpow_two_gaussianReal one_pos integral_abs_rpow_two_gaussianReal.le hn

/-- **Non-vacuity of `measureReal_empProcNorm_gt_vcMaximalDevBound_le`** (Lemma 6.2, second
display), in the setting of `integral_empProcNorm_le_example`: for `n ≥ 1`, `t ≥ 0`, `γ > 0`,
`Pⁿ(|n^{-1/2} ∑ᵢ Xᵢ| > vcMaximalDevBound 1 1 a 1 1 2 n t γ) ≤ e^{−t} + γ`. -/
theorem measureReal_empProcNorm_gt_vcMaximalDevBound_le_example {n : ℕ} (hn : 0 < n)
    {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real {y |
        vcMaximalDevBound 1 1 (eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1)).toReal 1 1 2 n
          t γ < empProcNorm (gaussianReal 0 1) (fun (_ : Unit) (x : ℝ) => x) y} ≤
      Real.exp (-t) + γ :=
  measureReal_empProcNorm_gt_vcMaximalDevBound_le (fun _ => measurable_id')
    continuous_abs.measurable (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs
    (fun _ _ => le_rfl) zero_le_one zero_le_one isVCType_range_unit_id one_pos le_rfl
    (fun _ => by rw [one_pow, integral_sq_gaussianReal_zero_one]) one_le_two
    integrable_abs_rpow_two_gaussianReal one_pos integral_abs_rpow_two_gaussianReal.le hn ht hγ

/-- **Non-vacuity of `measure_exists_lt_sqrt_mul_norm_empMoment_sub_le`** (Lemma 6.2 applied
conditionally on the nuisance estimate), with a nontrivial left side: a standard Gaussian main
sample, a constant nuisance estimate, the score `ψ(w; θ, z) = w` on `ℝ¹` (so
`√n ‖E_n ψ − P ψ‖ = |n^{-1/2} ∑ᵢ Wᵢ|`), `U = ℝ¹`, `D = {0}`, envelope `|w|`. -/
theorem measure_exists_lt_sqrt_mul_norm_empMoment_sub_le_example {n : ℕ} (hn : 0 < n)
    {t γ : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y | ∃ θ ∈ (Set.univ : Set (Fin 1 → ℝ)),
        vcMaximalDevBound 1 1 (eLpNorm (fun x : ℝ => |x|) 2 (gaussianReal 0 1)).toReal 1 1 2 n
          t γ < Real.sqrt n * ‖empMoment (fun (_ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) _ => w) y θ ()
            - popMoment (gaussianReal 0 1) (fun (_ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) _ => w) θ ()‖}
      ≤ (Measure.pi fun _ : Fin n => gaussianReal 0 1) {_y | () ∉ (Set.univ : Set Unit)} +
        ENNReal.ofReal (Real.exp (-t) + γ) := by
  have hcls : {h : ℝ → ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → ℝ)), ∃ j : Fin 1,
      h = fun w => (fun (_ : Fin 1 → ℝ) (_ : Unit) (w : ℝ) (_ : Fin 1) => w) θ () w j} =
      Set.range fun (_ : Unit) (x : ℝ) => x := by
    ext h
    simp only [Set.mem_univ, true_and, exists_const, Set.mem_ofPred_eq, Set.range_const,
      Set.mem_singleton_iff]
  refine measure_exists_lt_sqrt_mul_norm_empMoment_sub_le (μ := Measure.pi fun _ : Fin n =>
      gaussianReal 0 1) (P := gaussianReal 0 1) hn measurable_id (by rw [Measure.map_id])
    measurable_const (indepFun_const_left () _) MeasurableSet.univ
    (fun _ _ => measurable_snd) (U := Set.univ) (D := {0}) ?_ (F := fun _ x => |x|)
    (fun _ => continuous_abs.measurable)
    (fun _ _ => (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs)
    (fun _ _ _ _ _ _ => le_rfl) zero_le_one zero_le_one
    (fun _ _ => by rw [hcls]; exact isVCType_range_unit_id) one_pos (fun _ _ => le_rfl)
    (fun _ _ _ _ _ => by simp only [one_pow]; rw [integral_sq_gaussianReal_zero_one])
    one_le_two (fun _ _ => integrable_abs_rpow_two_gaussianReal) one_pos
    (fun _ _ => integral_abs_rpow_two_gaussianReal.le) ht hγ
  exact ⟨by simp, Set.countable_singleton _, fun _ _ _ _ =>
    ⟨fun _ => 0, fun _ => rfl, fun _ => tendsto_const_nhds⟩⟩

end Examples

end EmpiricalProcess.DoubleML
