/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKEmpiricalBootstrapCoupling
import EmpiricalProcess.Literature.CCKUnboundedEnvelope

/-!
# Multiplier and empirical bootstrap couplings for VC-type classes with envelopes in `L^q`

Source:

* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: assumptions (A)–(C) (p. 3635); Theorems 2.2 and
  2.3 (p. 3637); Lemma 4.2, the proof of Theorem 2.2 with (15)–(21) and Steps 1–4
  (pp. 3641–3643); the proof of Theorem 2.3 with (22), (25)–(29) and Step 2
  (pp. 3644–3645).

## Main results

Data `y = (y₁, …, yₙ)` i.i.d. `μ`; a countable class `{f_t}` of measurable functions with a
measurable envelope `F ≥ 0`, `|f_t| ≤ F`, `F ∈ L²(μ)`, VC type with envelope `F` and constants
`(A, v)`, `A ≥ 1`, `v ≥ 0` (`CCKModuli.IsVCType`, the packing form of [CCK16], Definition 2.1);
a truncation level `M > 0`; the truncated family `f_t 1{F ≤ M}` (`envelopeTruncFamily`).

1. **Constant envelopes** (`isVCType_const_of_le`, `isVCType_envelopeTruncFamily`): a VC-type
   class with envelope `0 ≤ F ≤ b` is VC type with the constant envelope `b` (same constants,
   `A ≥ 1`); hence the truncated family is VC type with the constant envelope `M`.
2. **Covariance error of truncation** (`abs_cov_sub_cov_envelopeTrunc_le`): the covariances of
   a pair of members and of their truncations differ by at most
   `β_M = P(F² 1{F > M}) + 2 P F · P(F 1{F > M})` (`envelopeCovBias`), which is at most
   `m_q/M^{q−2} + 2 P F · m_q/M^{q−1}` for `P|F|^q ≤ m_q`, `q ≥ 2`
   (`envelopeCovBias_le_moment`).
3. **The data event of [CCK16], Theorem 2.2** (`measureReal_multiplierSup_fails_le_of_envelope`):
   the data on which the multiplier comparison (15) given the data fails (with the covariance
   error enlarged by `β_M`) have probability at most
   `μⁿ(max_i F(yᵢ) > M) + 2p² e^{−n u₁²/(2M⁴)} + 2p e^{−n u₂²/(2M²)} + e^{−s}`.
4. **[CCK16], Theorem 2.2, envelopes in `L²`/`L^q`** (`exists_multiplierSup_coupled_of_fails`,
   `exists_multiplierSup_coupled_of_envelope`, `exists_multiplierSup_coupled_of_envelope_moment`):
   a random variable `W` independent of the data with the law of `Z̃ = sup_t (c t + G t)` and an
   explicit bound on `P(|Zᵉ − W| > r)`.
5. **[CCK16], Theorem 2.3, envelopes in `L²`** (`exists_efronSup_coupled_of_envelope`): the same
   for the empirical bootstrap supremum `Z*`.
6. **Non-vacuity** (`exists_multiplierSup_coupled_of_envelope_example`,
   `exists_efronSup_coupled_of_envelope_example`): standard Gaussian data, the class `{x ↦ x}`
   with the unbounded envelope `|x|`, and the Gaussian limit `N(0, 1)`.

## Method and relation to [CCK16]

Every quantity given the data (the multiplier and bootstrap processes, the empirical covariance
of the net and the empirical radius of the net) evaluates the class only at the data points.
On the event `max_i F(yᵢ) ≤ M` these quantities coincide with those of the truncated family,
which is bounded by `M` and VC type with the constant envelope `M`, so the bounded-class
results of `CCKBootstrap`, `CCKBootstrapModulus`, `CCKDataEvents`, `CCKEmpiricalBootstrap` and
`CCKEmpiricalBootstrapCoupling` apply to it. The Gaussian process keeps the covariance of the
untruncated class; the price is the deterministic covariance error `β_M`. [CCK16] instead
control the events (16)–(18) and (25)–(29) for the class itself by their Lemmas 6.1–6.5
(Fuk–Nagaev-type and maximal inequalities for envelopes in `L^q`); here those lemmas are not
used, and nothing enters as a literature hypothesis. The truncation event is the form of
[CCK16], (29) (p. 3645), `max_i F(Xᵢ) ≲ γ^{-1/q} n^{1/q} b`, which [CCK16] use in Step 2 of
the proof of Theorem 2.3 to give the class a constant envelope on the sample. With
`M = (n m_q/γ)^{1/q}` the truncation event has probability at most `γ`, and `M` plays the role
of `b n^{1/q} γ^{-1/q}` in [CCK16]'s rates.

## Deviations and what is not formalized

* The class is countable (in place of assumption (A)), the data space is standard Borel (for the
  conditional Strassen theorem; in [CCK16], separable metric), and the net, its `L₂(μ)` radius
  and the Gaussian process with the net law are inputs (Step 1 of the proof of [CCK16],
  Theorem 2.1, is not formalized).
* `A ≥ 1` (in [CCK16], assumption (B), `A ≥ e`, `v ≥ 1`); moments: `F ∈ L²` for the theorems,
  `F ∈ L^q`, `q ≥ 2`, for the moment form (in [CCK16], assumption (C), `q ≥ 4` and
  `sup_f P|f|^k ≤ σ² b^{k−2}`).
* The error bounds are explicit in free parameters; the rates `δₙ⁽²⁾`, `δₙ⁽³⁾` of [CCK16], with
  their variance sensitivity (`σ < b`), are not derived here (`δₙ⁽²⁾` is derived in
  `EmpiricalProcess.Literature.CCKEnvelopeRates`, `δₙ⁽³⁾`, with one additional term, in
  `EmpiricalProcess.Literature.CCKEnvelopeEfronRates`). [CCK16],
  Lemma 6.2 (= [CCK14], Corollary 5.1) and Lemma 6.6 are not used here; they are proved in
  `EmpiricalProcess.Literature.CCKLocalMaximal`.
-/

namespace EmpiricalProcess
namespace CCKEnvelopeBootstrap

open MeasureTheory ProbabilityTheory Real Set Metric GaussianComparison GaussianApprox
  SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKBootstrap CCKBootstrapModulus
  StrassenCoupling CCKConditionalStrassen CCKMultiplierCoupling CCKDataEvents
  CCKUnboundedEnvelope
open scoped ENNReal NNReal Matrix unitInterval

/-! ### Truncation at the envelope, seen from the data -/

section TruncData

variable {S T : Type*} {n p : ℕ}

/-- The truncated family `t ↦ f_t 1{F ≤ M}`. -/
noncomputable def envelopeTruncFamily (F : S → ℝ) (M : ℝ) (f : T → S → ℝ) : T → S → ℝ :=
  fun t => envelopeTrunc F M (f t)

lemma envelopeTrunc_apply_of_le {F g : S → ℝ} {M : ℝ} {x : S} (hx : F x ≤ M) :
    envelopeTrunc F M g x = g x := by
  unfold envelopeTrunc
  exact indicator_of_mem (show x ∈ {x | F x ≤ M} from hx) g

/-- On data below the truncation level the multiplier process does not see the truncation. -/
lemma multiplierProc_envelopeTruncFamily {F : S → ℝ} {M : ℝ} {y : Fin n → S}
    (hy : ∀ i, F (y i) ≤ M) (f : T → S → ℝ) (t : T) (e : Fin n → ℝ) :
    multiplierProc y (envelopeTruncFamily F M f) t e = multiplierProc y f t e := by
  unfold multiplierProc envelopeTruncFamily
  simp only [envelopeTrunc_apply_of_le (hy _)]

/-- On data below the truncation level the centred net data do not see the truncation. -/
lemma multiplierNetData_envelopeTruncFamily {F : S → ℝ} {M : ℝ} {y : Fin n → S}
    (hy : ∀ i, F (y i) ≤ M) (f : T → S → ℝ) (τ : Fin p → T) :
    multiplierNetData y (envelopeTruncFamily F M f) τ = multiplierNetData y f τ := by
  unfold multiplierNetData envelopeTruncFamily
  simp only [envelopeTrunc_apply_of_le (hy _)]

end TruncData

/-! ### VC type with a constant envelope -/

section ConstEnvelope

variable {S : Type*} [MeasurableSpace S]

/-- **From a bounded envelope to a constant envelope.** If `𝓕` is VC type with envelope `F`
(`CCKModuli.IsVCType`) and constants `(A, v)`, `A ≥ 1`, `v ≥ 0`, its members are measurable and
dominated by `F`, and `0 ≤ F ≤ b`, then `𝓕` is VC type with the constant envelope `b` and the
same constants. For samples with `‖F‖_{ℙₙ,2} > 0` this is the monotonicity of packing numbers
in the radius; for samples with `‖F‖_{ℙₙ,2} = 0` every member vanishes in `L₂(ℙₙ)` and the
packing number is at most `1 ≤ (A/ε)^v`. -/
theorem isVCType_const_of_le {𝓕 : Set (S → ℝ)} {F : S → ℝ} {A v b : ℝ}
    (hVC : IsVCType 𝓕 F A v) (hm : ∀ g ∈ 𝓕, Measurable g) (hgF : ∀ g ∈ 𝓕, ∀ x, |g x| ≤ F x)
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFb : ∀ x, F x ≤ b) (hb : 0 < b) (hA : 1 ≤ A)
    (hv : 0 ≤ v) :
    IsVCType 𝓕 (fun _ => b) A v := by
  intro n y hy ε hε0 hε1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by rw [empiricalMeasure_zero, eLpNorm_measure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  set Q := empiricalMeasure y with hQ
  have hbn : eLpNorm (fun _ : S => b) 2 Q = ENNReal.ofReal b := by
    rw [eLpNorm_const_two_of_isProbabilityMeasure, Real.eNorm_eq_ofReal hb.le]
  rw [hbn, ENNReal.toReal_ofReal hb.le]
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hAε : A ≤ A / ε := le_div_self hA0 hε0 hε1
  by_cases hsF : eLpNorm F 2 Q = 0
  · -- every member vanishes in `L₂(ℙₙ)`
    have hzero : ∀ g ∈ 𝓕, eLpNorm g 2 Q = 0 := fun g hg =>
      le_antisymm ((eLpNorm_mono_real (hm g hg).aestronglyMeasurable fun x => by
        rw [Real.norm_eq_abs]; exact hgF g hg x).trans hsF.le) bot_le
    have hpack : lpPackingNumber 2 Q ((ε * b).toNNReal : ℝ≥0∞) 𝓕 ≤ 1 := by
      unfold lpPackingNumber
      refine iSup₂_le fun T hT => iSup_le fun hsep => ?_
      refine Set.encard_le_one_iff.2 fun g h hg hh => ?_
      by_contra hne
      have h1 := hsep hg hh hne
      have h2 : eLpNorm (g - h) 2 Q ≤ 0 := by
        calc eLpNorm (g - h) 2 Q ≤ eLpNorm g 2 Q + eLpNorm h 2 Q :=
              eLpNorm_sub_le one_le_two
          _ = 0 := by rw [hzero g (hT hg), hzero h (hT hh), add_zero]
      exact absurd (h1.trans_le h2) (not_lt_zero)
    refine (ENat.toENNReal_le.2 hpack).trans ?_
    rw [ENat.toENNReal_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (hA.trans hAε) hv)
  · -- monotonicity in the radius
    have hFle : eLpNorm F 2 Q ≤ ENNReal.ofReal b := by
      rw [← hbn]
      exact eLpNorm_mono_real hFm.aestronglyMeasurable fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hFb x
    have hFt : eLpNorm F 2 Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFle
    set sF := (eLpNorm F 2 Q).toReal with hsFdef
    have hsF0 : 0 < sF := ENNReal.toReal_pos hsF hFt
    have hsFb : sF ≤ b := by
      rw [hsFdef]; exact ENNReal.toReal_le_of_le_ofReal hb.le hFle
    set ε' := min 1 (ε * b / sF) with hε'
    have hεε' : ε ≤ ε' := by
      refine le_min hε1 ?_
      rw [le_div_iff₀ hsF0]
      exact mul_le_mul_of_nonneg_left hsFb hε0.le
    have hε'0 : 0 < ε' := hε0.trans_le hεε'
    have hrad : ε' * sF ≤ ε * b := by
      calc ε' * sF ≤ ε * b / sF * sF := mul_le_mul_of_nonneg_right (min_le_right _ _) hsF0.le
        _ = ε * b := div_mul_cancel₀ _ hsF0.ne'
    have h := hVC n y hsF ε' hε'0 (min_le_left _ _)
    rw [← hsFdef] at h
    have hanti := lpPackingNumber_anti (r := 2) (Q := Q) (𝓕 := 𝓕)
      (show ((ε' * sF).toNNReal : ℝ≥0∞) ≤ ((ε * b).toNNReal : ℝ≥0∞) from
        ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hrad))
    refine (ENat.toENNReal_le.2 hanti).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    exact Real.rpow_le_rpow (div_nonneg hA0 hε'0.le)
      (div_le_div_of_nonneg_left hA0 hε0 hεε') hv

/-- **The truncated family of a VC-type class is VC type with the constant envelope `M`**:
if `{f_t}` is VC type with envelope `F ≥ 0` and constants `(A, v)`, `A ≥ 1`, `v ≥ 0`, with
`|f_t| ≤ F`, then `{f_t 1{F ≤ M}}` is VC type with the constant envelope `M > 0` and the same
constants (`IsVCType.image_envelopeTrunc` and `isVCType_const_of_le`). -/
theorem isVCType_envelopeTruncFamily {T : Type*} {f : T → S → ℝ} {F : S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) {A v : ℝ} (hVC : IsVCType (range f) F A v) (hA : 1 ≤ A)
    (hv : 0 ≤ v) {M : ℝ} (hM : 0 < M) :
    IsVCType (range (envelopeTruncFamily F M f)) (fun _ => M) A v := by
  have hsub : range (envelopeTruncFamily F M f) ⊆ envelopeTrunc F M '' range f := by
    rintro _ ⟨t, rfl⟩; exact ⟨f t, ⟨t, rfl⟩, rfl⟩
  have hVC' := (hVC.image_envelopeTrunc hFm M).mono hsub
  refine isVCType_const_of_le hVC' ?_ ?_ (measurable_envelopeTrunc hFm M hFm) ?_ ?_ hM hA hv
  · rintro _ ⟨t, rfl⟩; exact measurable_envelopeTrunc hFm M (hfm t)
  · rintro _ ⟨t, rfl⟩ x; exact abs_envelopeTrunc_le_envelopeTrunc (hfF t) M x
  · intro x
    unfold envelopeTrunc
    by_cases hx : F x ≤ M
    · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx)]; exact hF0 x
    · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx)]
  · intro x
    exact (le_abs_self _).trans (abs_envelopeTrunc_self_le hF0 hM.le x)

end ConstEnvelope

/-! ### The covariance error of the truncation -/

section Bias

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- The second moment `P(F² 1{F > M})` of the tail of the envelope. -/
noncomputable def envelopeTailSqMean (μ : Measure S) (F : S → ℝ) (M : ℝ) : ℝ :=
  ∫ x, envelopeTail F M x ^ 2 ∂μ

omit [MeasurableSpace S] in
lemma abs_envelopeTail_le (F : S → ℝ) (M : ℝ) (x : S) : |envelopeTail F M x| ≤ |F x| := by
  unfold envelopeTail
  by_cases hx : M < F x
  · rw [indicator_of_mem (show x ∈ {x | M < F x} from hx)]
  · rw [indicator_of_notMem (show x ∉ {x | M < F x} from hx), abs_zero]; exact abs_nonneg _

lemma envelopeTailSqMean_nonneg (μ : Measure S) (F : S → ℝ) (M : ℝ) :
    0 ≤ envelopeTailSqMean μ F M :=
  integral_nonneg fun _ => sq_nonneg _

omit [MeasurableSpace S] in
/-- `|g h − g_M h_M| ≤ F² 1{F > M}` for `|g|, |h| ≤ F`, `g_M = g 1{F ≤ M}`. -/
lemma abs_mul_sub_envelopeTrunc_mul_le {F g h : S → ℝ} (hg : ∀ x, |g x| ≤ F x)
    (hh : ∀ x, |h x| ≤ F x) (M : ℝ) (x : S) :
    |g x * h x - envelopeTrunc F M g x * envelopeTrunc F M h x| ≤ envelopeTail F M x ^ 2 := by
  unfold envelopeTrunc envelopeTail
  by_cases hx : F x ≤ M
  · rw [indicator_of_mem (show x ∈ {x | F x ≤ M} from hx),
      indicator_of_mem (show x ∈ {x | F x ≤ M} from hx), sub_self, abs_zero]
    exact sq_nonneg _
  · rw [indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx),
      indicator_of_notMem (show x ∉ {x | F x ≤ M} from hx),
      indicator_of_mem (show x ∈ {x | M < F x} from lt_of_not_ge hx), mul_zero, sub_zero,
      abs_mul, sq]
    exact mul_le_mul (hg x) (hh x) (abs_nonneg _) ((abs_nonneg _).trans (hg x))

variable [IsProbabilityMeasure μ]

/-- **The covariance error of truncation at the envelope**: for measurable `g, h` with
`|g|, |h| ≤ F ∈ L²(μ)` and any level `M`, the covariances of `(g, h)` and of their truncations
`(g 1{F ≤ M}, h 1{F ≤ M})` under `μ` differ by at most
`P(F² 1{F > M}) + 2 P F · P(F 1{F > M})`. -/
theorem abs_cov_sub_cov_envelopeTrunc_le {F g h : S → ℝ} (hFm : Measurable F)
    (hF2 : MemLp F 2 μ) (hgm : Measurable g) (hhm : Measurable h) (hg : ∀ x, |g x| ≤ F x)
    (hh : ∀ x, |h x| ≤ F x) (M : ℝ) :
    |(∫ x, g x * h x ∂μ - (∫ x, g x ∂μ) * ∫ x, h x ∂μ)
        - (∫ x, envelopeTrunc F M g x * envelopeTrunc F M h x ∂μ
          - (∫ x, envelopeTrunc F M g x ∂μ) * ∫ x, envelopeTrunc F M h x ∂μ)|
      ≤ envelopeTailSqMean μ F M + 2 * (∫ x, F x ∂μ) * envelopeTailMean μ F M := by
  have hF1 : Integrable F μ := hF2.integrable one_le_two
  have hFsq : Integrable (fun x => F x ^ 2) μ := hF2.integrable_sq
  set gM := envelopeTrunc F M g with hgMdef
  set hM := envelopeTrunc F M h with hhMdef
  have hgMm : Measurable gM := measurable_envelopeTrunc hFm M hgm
  have hhMm : Measurable hM := measurable_envelopeTrunc hFm M hhm
  have hgM : ∀ x, |gM x| ≤ F x := abs_envelopeTrunc_le hg M
  have hhM : ∀ x, |hM x| ≤ F x := abs_envelopeTrunc_le hh M
  have hprod : ∀ {a b : S → ℝ}, Measurable a → Measurable b → (∀ x, |a x| ≤ F x) →
      (∀ x, |b x| ≤ F x) → Integrable (fun x => a x * b x) μ := by
    intro a b ha hb haF hbF
    refine hFsq.mono' (ha.mul hb).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (haF x) (hbF x) (abs_nonneg _) ((abs_nonneg _).trans (haF x))
  have hint : ∀ {a : S → ℝ}, Measurable a → (∀ x, |a x| ≤ F x) → Integrable a μ :=
    fun ha haF => integrable_of_abs_le_envelope hF1 ha.aestronglyMeasurable haF
  have htail2 : Integrable (fun x => envelopeTail F M x ^ 2) μ := by
    refine hFsq.mono' ((measurable_envelopeTail hFm M).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (abs_envelopeTail_le F M x)
  have htail1 : Integrable (envelopeTail F M) μ := integrable_envelopeTail hFm hF1 M
  -- the second moments
  have e1 : |∫ x, g x * h x ∂μ - ∫ x, gM x * hM x ∂μ| ≤ envelopeTailSqMean μ F M := by
    rw [← integral_sub (hprod hgm hhm hg hh) (hprod hgMm hhMm hgM hhM)]
    have := norm_integral_le_of_norm_le htail2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_mul_sub_envelopeTrunc_mul_le hg hh M x)
    rwa [Real.norm_eq_abs] at this
  -- the means
  have hmean : ∀ {a : S → ℝ}, Measurable a → (∀ x, |a x| ≤ F x) →
      |∫ x, a x ∂μ| ≤ ∫ x, F x ∂μ := by
    intro a ha haF
    have := norm_integral_le_of_norm_le hF1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact haF x)
    rwa [Real.norm_eq_abs] at this
  have hdiff : ∀ {a : S → ℝ}, Measurable a → (∀ x, |a x| ≤ F x) →
      |∫ x, a x ∂μ - ∫ x, envelopeTrunc F M a x ∂μ| ≤ envelopeTailMean μ F M := by
    intro a ha haF
    rw [← integral_sub (hint ha haF)
      (hint (measurable_envelopeTrunc hFm M ha) (abs_envelopeTrunc_le haF M))]
    have := norm_integral_le_of_norm_le htail1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_sub_envelopeTrunc_le haF M x)
    rwa [Real.norm_eq_abs] at this
  have e2 : |(∫ x, g x ∂μ) * ∫ x, h x ∂μ - (∫ x, gM x ∂μ) * ∫ x, hM x ∂μ|
      ≤ 2 * (∫ x, F x ∂μ) * envelopeTailMean μ F M := by
    have hsplit : (∫ x, g x ∂μ) * ∫ x, h x ∂μ - (∫ x, gM x ∂μ) * ∫ x, hM x ∂μ
        = (∫ x, g x ∂μ) * (∫ x, h x ∂μ - ∫ x, hM x ∂μ)
          + (∫ x, hM x ∂μ) * (∫ x, g x ∂μ - ∫ x, gM x ∂μ) := by ring
    rw [hsplit]
    have hT0 : 0 ≤ envelopeTailMean μ F M := (abs_nonneg _).trans (hdiff hgm hg)
    have hP0 : 0 ≤ ∫ x, F x ∂μ := (abs_nonneg _).trans (hmean hgm hg)
    calc _ ≤ |(∫ x, g x ∂μ) * (∫ x, h x ∂μ - ∫ x, hM x ∂μ)|
          + |(∫ x, hM x ∂μ) * (∫ x, g x ∂μ - ∫ x, gM x ∂μ)| := abs_add_le _ _
      _ ≤ (∫ x, F x ∂μ) * envelopeTailMean μ F M
          + (∫ x, F x ∂μ) * envelopeTailMean μ F M := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hmean hgm hg) (hdiff hhm hh) (abs_nonneg _) hP0)
            (mul_le_mul (hmean hhMm hhM) (hdiff hgm hg) (abs_nonneg _) hP0)
      _ = 2 * (∫ x, F x ∂μ) * envelopeTailMean μ F M := by ring
  have key : (∫ x, g x * h x ∂μ - (∫ x, g x ∂μ) * ∫ x, h x ∂μ)
        - (∫ x, gM x * hM x ∂μ - (∫ x, gM x ∂μ) * ∫ x, hM x ∂μ)
      = (∫ x, g x * h x ∂μ - ∫ x, gM x * hM x ∂μ)
        - ((∫ x, g x ∂μ) * ∫ x, h x ∂μ - (∫ x, gM x ∂μ) * ∫ x, hM x ∂μ) := by ring
  rw [key]
  exact (abs_sub _ _).trans (add_le_add e1 e2)

end Bias

/-! ### Moment bounds for the truncation terms -/

section MomentBounds

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- The covariance error of truncation at level `M`:
`P(F² 1{F > M}) + 2 P F · P(F 1{F > M})` (`abs_cov_sub_cov_envelopeTrunc_le`). -/
noncomputable def envelopeCovBias (μ : Measure S) (F : S → ℝ) (M : ℝ) : ℝ :=
  envelopeTailSqMean μ F M + 2 * (∫ x, F x ∂μ) * envelopeTailMean μ F M

lemma envelopeCovBias_nonneg {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ envelopeCovBias μ F M := by
  have h1 := envelopeTailSqMean_nonneg μ F M
  have h2 : 0 ≤ ∫ x, F x ∂μ := integral_nonneg hF0
  have h3 := envelopeTailMean_nonneg μ F hM
  unfold envelopeCovBias
  positivity

/-- `P(F² 1{F > M}) ≤ P|F|^q / M^{q−2}` for `q ≥ 2`, `M > 0`. -/
lemma envelopeTailSqMean_le_moment {F : S → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {M : ℝ} (hM : 0 < M) :
    envelopeTailSqMean μ F M ≤ (∫ x, |F x| ^ q ∂μ) / M ^ (q - 2) := by
  have hMq : 0 < M ^ (q - 2) := Real.rpow_pos_of_pos hM _
  rw [le_div_iff₀ hMq, envelopeTailSqMean, ← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hFq (ae_of_all _ fun x => ?_)
  · exact mul_nonneg (sq_nonneg _) hMq.le
  simp only [envelopeTail]
  by_cases hx : M < F x
  · rw [indicator_of_mem (show x ∈ {x | M < F x} from hx)]
    have hF0 : 0 < F x := hM.trans hx
    have h1 : M ^ (q - 2) ≤ F x ^ (q - 2) := Real.rpow_le_rpow hM.le hx.le (by linarith)
    rw [abs_of_pos hF0]
    calc F x ^ 2 * M ^ (q - 2) ≤ F x ^ 2 * F x ^ (q - 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = F x ^ q := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hF0]
          congr 1
          push_cast
          ring
  · rw [indicator_of_notMem (show x ∉ {x | M < F x} from hx)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- `envelopeCovBias μ F M ≤ m_q/M^{q−2} + 2 P F · m_q/M^{q−1}` for `P|F|^q ≤ m_q`, `q ≥ 2`,
`M > 0`, `F ≥ 0`. -/
lemma envelopeCovBias_le_moment {F : S → ℝ} (hF0 : ∀ x, 0 ≤ F x) {q : ℝ} (hq : 2 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ}
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {M : ℝ} (hM : 0 < M) :
    envelopeCovBias μ F M
      ≤ mq / M ^ (q - 2) + 2 * (∫ x, F x ∂μ) * (mq / M ^ (q - 1)) := by
  have h1 := envelopeTailSqMean_le_moment hq hFq hM
  have h2 := envelopeTailMean_le_moment (by linarith : (1 : ℝ) ≤ q) hFq hM
  have hP : 0 ≤ ∫ x, F x ∂μ := integral_nonneg hF0
  have e1 : (∫ x, |F x| ^ q ∂μ) / M ^ (q - 2) ≤ mq / M ^ (q - 2) :=
    div_le_div_of_nonneg_right hmq (Real.rpow_pos_of_pos hM _).le
  have e2 : (∫ x, |F x| ^ q ∂μ) / M ^ (q - 1) ≤ mq / M ^ (q - 1) :=
    div_le_div_of_nonneg_right hmq (Real.rpow_pos_of_pos hM _).le
  unfold envelopeCovBias
  have : 2 * (∫ x, F x ∂μ) * envelopeTailMean μ F M
      ≤ 2 * (∫ x, F x ∂μ) * (mq / M ^ (q - 1)) :=
    mul_le_mul_of_nonneg_left (h2.trans e2) (by positivity)
  linarith

/-- `Pⁿ(max_i F(Xᵢ) > M) ≤ n m_q / M^q` for `P|F|^q ≤ m_q`, `q > 0`, `M > 0`. -/
lemma measureReal_exists_lt_le_moment [IsProbabilityMeasure μ] {n : ℕ} {F : S → ℝ}
    (hFm : Measurable F) {q : ℝ} (hq : 0 < q) (hFq : Integrable (fun x => |F x| ^ q) μ)
    {mq : ℝ} (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {M : ℝ} (hM : 0 < M) :
    (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)} ≤ n * (mq / M ^ q) := by
  refine (measureReal_exists_lt_le hFm M).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact (measureReal_lt_le_moment hq hFq hM).trans
    (div_le_div_of_nonneg_right hmq (Real.rpow_pos_of_pos hM _).le)

end MomentBounds

/-! ### The multiplier bootstrap: data events for envelopes in `L^q` -/

section MultiplierFails

universe w

variable {S : Type*} [MeasurableSpace S] {T : Type w} [Countable T] {n p : ℕ}
  {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Gaussian multiplier bootstrap for suprema, envelopes in `L²`, data random** (the library's
form of [CCK16], Theorem 2.2, in the form "(15) holds on an event of high probability",
pp. 3641–3643, for VC-type classes with an unbounded envelope). Let `{f_t}` be a countable class
of measurable functions with `|f_t| ≤ F`, `F ≥ 0` measurable, `F ∈ L²(μ)`, VC type with
envelope `F` and constants `A ≥ 1`, `v ≥ 0`; let `M > 0` be a truncation level and let the net
`τ` (projection `pr`) have `L₂(μ)` radius `M η₀`, `0 < η₀ ≤ 1`. Let `G`, `B` (with `BBᵀ` the
covariance of `(f_{τ j})ⱼ` under `μ`), `D'`, `r₂`, `ρ₂` be as in
`CCKMultiplierCoupling.exists_multiplierSup_coupled`. For `0 < η ≤ M`, `s ≥ 0` with
`M² (η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s) ≤ η²`, `x, u₁, u₂ ≥ 0`, `δ > 0`,
the data on which the bootstrap inequality
`∀ Y, P_e(Zᵉ ∈ Y) ≤ Q(Z̃ ∈ Y^r) + C ℓ (u₁ + 2M u₂ + β_M)/δ² + exp(−x²/(2η²)) + ρ₂`,
`r = 2ε + K₀ η (√(log (1 + A^v)) + √(v log (M/η)) + 2√v) + x + r₂ + δ`,
`β_M = P(F² 1{F > M}) + 2 P F · P(F 1{F > M})` (`envelopeCovBias`),
fails have `μⁿ`-outer probability at most
`μⁿ(max_i F(yᵢ) > M) + 2p² exp(−n u₁²/(2M⁴)) + 2p exp(−n u₂²/(2M²)) + e^{−s}`.

Proof: on the data with `max_i F(yᵢ) ≤ M` every data quantity (the multiplier process, the
empirical covariance and the empirical net radius) of `{f_t}` coincides with that of the
truncated class `{f_t 1{F ≤ M}}`, which is bounded by `M` and VC type with the constant
envelope `M` (`isVCType_envelopeTruncFamily`); the covariance error of the truncated class is
bounded by Hoeffding's inequality (`CCKBootstrap.measureReal_exists_covariance_error_gt_le`),
the gap between the covariances of the class and of its truncation by `β_M`
(`abs_cov_sub_cov_envelopeTrunc_le`), the multiplier modulus given the data by
`CCKBootstrapModulus.measureReal_multiplierModulus_gt_le`, and the net-radius event of the
truncated class by `CCKDataEvents.measureReal_netRadius_gt_le_of_abs_le`. -/
theorem measureReal_multiplierSup_fails_le_of_envelope [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ}
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε
              + ((subGaussianConst.{0, w} : ℝ)
                * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
              + r₂ + δ) Y}
            + (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
                / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)}
      ≤ (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)}
        + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
          + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
        + Real.exp (-s) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have : Nonempty T := ⟨τ 0⟩
  have hgm : ∀ t, Measurable (envelopeTruncFamily F M f t) :=
    fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hgb : ∀ t x, |envelopeTruncFamily F M f t x| ≤ M :=
    fun t x => abs_envelopeTrunc_le_level (hfF t) hM.le x
  have hVCg := isVCType_envelopeTruncFamily hfm hFm hF0 hfF hVC hA hv hM
  have hnetg : ∀ t, eLpNorm (envelopeTruncFamily F M f t
      - envelopeTruncFamily F M f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀) :=
    fun t => (eLpNorm_envelopeTrunc_sub_le hFm M (f t) (f (τ (pr t)))).trans (hnet t)
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set r₁ := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x with hr₁def
  have hr₁ : 0 ≤ r₁ := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  set E0 : Set (Fin n → S) := {y | ∃ i, M < F (y i)} with hE0
  set E1 : Set (Fin n → S) := {y | ∃ j k, u₁ + 2 * M * u₂ <
      |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y (envelopeTruncFamily F M f) τ i j
          * multiplierNetData y (envelopeTruncFamily F M f) τ i k
        - (∫ x, envelopeTruncFamily F M f (τ j) x * envelopeTruncFamily F M f (τ k) x ∂μ
          - (∫ x, envelopeTruncFamily F M f (τ j) x ∂μ)
            * ∫ x, envelopeTruncFamily F M f (τ k) x ∂μ)|} with hE1
  set E2 : Set (Fin n → S) := {y | ¬ ∀ t, eLpNorm (envelopeTruncFamily F M f t
      - envelopeTruncFamily F M f (τ (pr t))) 2 (empiricalMeasure y) ≤ ENNReal.ofReal η}
    with hE2
  have hsub : {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + r₁ + r₂ + δ) Y}
            + (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
                / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)} ⊆ E0 ∪ E1 ∪ E2 := by
    intro y hy
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨h0, h1⟩, h2⟩ := hcon
    have hyM : ∀ i, F (y i) ≤ M := fun i => not_lt.1 fun hi => h0 ⟨i, hi⟩
    simp only [hE1, mem_ofPred_eq, not_exists, not_lt] at h1
    simp only [hE2, mem_ofPred_eq, not_not] at h2
    apply hy
    intro Y
    have hΔ : ∀ j k, |(n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
        - (B * B.transpose) j k| ≤ u₁ + 2 * M * u₂ + envelopeCovBias μ F M := by
      intro j k
      have hbias := abs_cov_sub_cov_envelopeTrunc_le hFm hF2 (hfm (τ j)) (hfm (τ k))
        (hfF (τ j)) (hfF (τ k)) M
      have h1jk := h1 j k
      rw [multiplierNetData_envelopeTruncFamily hyM] at h1jk
      rw [hB]
      set a := (n : ℝ)⁻¹ * ∑ i, multiplierNetData y f τ i j * multiplierNetData y f τ i k
      set cf := ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ
      set cg := ∫ x, envelopeTrunc F M (f (τ j)) x * envelopeTrunc F M (f (τ k)) x ∂μ
        - (∫ x, envelopeTrunc F M (f (τ j)) x ∂μ) * ∫ x, envelopeTrunc F M (f (τ k)) x ∂μ
      change |a - cg| ≤ u₁ + 2 * M * u₂ at h1jk
      change |cf - cg| ≤ envelopeCovBias μ F M at hbias
      calc |a - cf| ≤ |a - cg| + |cg - cf| := abs_sub_le _ _ _
        _ ≤ u₁ + 2 * M * u₂ + envelopeCovBias μ F M := by
          rw [abs_sub_comm cg cf]; linarith
    have hρ₁ := measureReal_multiplierModulus_gt_le y (f := envelopeTruncFamily F M f) hgm hη h2
      (Real.rpow_nonneg hA0 v) hv hηM
      (packing_le_of_isVCType_const hM hA0 hVCg hn y) hx
    rw [← hr₁def] at hρ₁
    have hD : ∀ e t, |multiplierProc y f t e - multiplierProc y f (τ (pr t)) e|
        ≤ ⨆ t, |multiplierProc y (envelopeTruncFamily F M f) t e
          - multiplierProc y (envelopeTruncFamily F M f) (τ (pr t)) e| := by
      intro e t
      rw [← multiplierProc_envelopeTruncFamily hyM f t e,
        ← multiplierProc_envelopeTruncFamily hyM f (τ (pr t)) e]
      exact le_ciSup (bddAbove_multiplierProc_sub y hgb τ pr e) t
    have := measureReal_multiplierSup_mem_le y f hc B hΔ hGm hGlaw hD hD' hr₁ hr₂ hρ₁ hρ₂ hδ Y
    linarith
  have hb1 := measureReal_exists_covariance_error_gt_le (μ := μ) hgm hM.le hgb τ hn hu₁ hu₂
  have hb2 := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hgm hM hgb hA0 hv hVCg hη₀ hη₀1
    hnetg hn hs hη.le hηs
  calc Pn.real _ ≤ Pn.real (E0 ∪ E1 ∪ E2) := measureReal_mono hsub
    _ ≤ Pn.real (E0 ∪ E1) + Pn.real E2 := measureReal_union_le _ _
    _ ≤ Pn.real E0 + Pn.real E1 + Pn.real E2 := by
        have := measureReal_union_le (μ := Pn) E0 E1; linarith
    _ ≤ _ := by
        have e1 : Pn.real E1
            ≤ (p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
            + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))) := hb1
        have e2 : Pn.real E2 ≤ Real.exp (-s) := hb2
        linarith

end MultiplierFails

/-! ### The multiplier bootstrap coupling for envelopes in `L^q` -/

section MultiplierCoupling

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Coupling from a bound on the exceptional data** (the step "(15) on an event of data, then
Lemma 4.2" of [CCK16], proof of Theorem 2.2, p. 3641, with the conditional Strassen theorem
`CCKConditionalStrassen.exists_conditional_coupling_off`). On `multiplierSpace μ n`, if the
data `y` on which `P_e(Zᵉ ∈ Y) ≤ Q(Z̃ ∈ Y^r) + E` fails for some `Y ⊆ ℝ` have `μⁿ`-outer
probability at most `β`, `r, E ≥ 0`, then there is a measurable `W` with
`(y, W) ∼ μⁿ ⊗ Law(Z̃)` and `P(|Zᵉ − W| > r) ≤ E + β`; no boundedness of the class is used. -/
theorem exists_multiplierSup_coupled_of_fails {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (c : T → ℝ) {G : Ω' → T → ℝ} (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {r E β : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hfail : (Measure.pi fun _ : Fin n => μ).real {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening r Y} + E} ≤ β) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | r <
          |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|} ≤ E + β := by
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set P := multiplierSpace μ n with hP
  set Zf : (Fin n → S) × (Fin n → ℝ) → ℝ :=
    fun q => shiftedSup c (fun t => multiplierProc q.1 f t q.2) with hZf
  have hZfm : Measurable Zf := measurable_multiplierSup hfm c
  set ν := Q.map fun ω' => shiftedSup c (G ω') with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  set K := sectionKernel (gaussPi (Fin n)) Zf with hK
  have hKm : IsMarkovKernel K := isMarkovKernel_sectionKernel _ hZfm
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses (Pn.prod (gaussPi (Fin n)))
  have hD₀ : Measurable (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) := measurable_fst.fst
  have hV : Measurable (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => Zf ω.1) :=
    hZfm.comp measurable_fst
  have hlawD : P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) = Pn := by
    have : (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hP, multiplierSpace, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hκ : P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
      = P.map (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => ω.1.1) ⊗ₘ K := by
    have : (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
        = (fun q : (Fin n → S) × (Fin n → ℝ) => (q.1, Zf q)) ∘ Prod.fst := rfl
    rw [hlawD, this, ← Measure.map_map (measurable_fst.prodMk hZfm) measurable_fst, hP,
      multiplierSpace, hfst, map_prodMk_eq_compProd _ _ hZfm]
  have hindDV : IndepFun (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I => (ω.1.1, Zf ω.1))
      Prod.snd P :=
    hind.comp (measurable_fst.prodMk hZfm) measurable_id
  set F : Set (Fin n → S) := {y | ¬ ∀ Y : Set ℝ,
        (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
          ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening r Y} + E} with hF
  have hcond : ∀ y ∉ F, StrassenCondition (K y) ((Kernel.const _ ν) y) r E := by
    intro y hy Y hY
    simp only [hF, mem_ofPred_eq, not_not] at hy
    rw [Kernel.const_apply, hK, sectionKernel_apply _ hZfm,
      map_measureReal_apply (f := fun e => Zf (y, e)) (hZfm.comp measurable_prodMk_left) hY, hν,
      map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    exact hy Y
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling_off hD₀ hV hU hUlaw hindDV
    hκ hr F hE hcond
  have hPdef : P = (Pn.prod (gaussPi (Fin n))).prod volume := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hPdef, hlaw, ← hPdef, hlawD, Measure.compProd_const]
  · rw [← hPdef, hlawD] at hbad
    have hset : {ω : ((Fin n → S) × (Fin n → ℝ)) × I | r <
        |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        = {ω | r < dist (Zf ω.1) (W ω)} := by
      ext ω; simp [hZf, Real.dist_eq]
    rw [hset]
    linarith

end MultiplierCoupling

section MultiplierCouplingEnvelope

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK16], Theorem 2.2, for VC-type classes with an unbounded envelope** (coupling for the
supremum of the multiplier bootstrap process, p. 3637; proof pp. 3641–3643). On the canonical
space `multiplierSpace μ n` (data `y ∼ μⁿ`, multipliers `e ∼ N(0, Iₙ)`, a uniform `U`,
independent), let `Zᵉ = sup_t (c t + 𝔾ₙᵉ f_t)` for a countable class of measurable functions
with `|f_t| ≤ F`, `F ≥ 0` measurable, `F ∈ L²(μ)`, VC type with envelope `F` and constants
`A ≥ 1`, `v ≥ 0`. Fix a truncation level `M > 0`; let the net `τ` (projection `pr`) have
`L₂(μ)` radius `M η₀`, `0 < η₀ ≤ 1`, `|c t − c (τ (pr t))| ≤ ε`, and `G`, `B`, `D'`, `r₂`,
`ρ₂` as in `CCKMultiplierCoupling.exists_multiplierSup_coupled` (`BBᵀ` the covariance of
`(f_{τ j})ⱼ` under `μ`). For `0 < η ≤ M`, `s ≥ 0` with
`M² (η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s) ≤ η²`, `x, u₁, u₂ ≥ 0`, `δ > 0`,
there is a measurable `W` such that `(y, W)` has law `μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`
(so `W` is independent of the data and `W =ᵈ|X₁ⁿ Z̃`), and
`P(|Zᵉ − W| > 2ε + K₀ η (√(log (1 + A^v)) + √(v log (M/η)) + 2√v) + x + r₂ + δ)`
`  ≤ C ℓ (u₁ + 2M u₂ + β_M)/δ² + exp(−x²/(2η²)) + ρ₂`
`    + μⁿ(max_i F(yᵢ) > M) + 2p² exp(−n u₁²/(2M⁴)) + 2p exp(−n u₂²/(2M²)) + e^{−s}`,
`β_M = P(F² 1{F > M}) + 2 P F · P(F 1{F > M})`, `C = gaussCompConst`, `K₀ = subGaussianConst`,
`ℓ = max(1, log p)`. No literature hypothesis is used.

For `F ∈ L^q` (`exists_multiplierSup_coupled_of_envelope_moment`) the level
`M = (n m_q/γ)^{1/q}` makes `μⁿ(max_i F(yᵢ) > M) ≤ γ` and `β_M ≤ M² γ/n + 2 P F · M γ/n`,
so `M` plays the role of `b n^{1/q} γ^{-1/q}` in [CCK16]'s `δₙ⁽²⁾`.

Deviations from [CCK16]: the class is truncated at the level `M` and the bounded-class bounds
are applied to the truncation (in [CCK16], the events (16)–(18) are controlled by Lemmas 6.1
and 6.2 for the class and for `𝓕 · 𝓕`); the probability terms are exponential in `u₁, u₂, s`
plus `μⁿ(max_i F(yᵢ) > M)` (in [CCK16], `γ + n⁻¹`); `A ≥ 1` (in [CCK16], `A ≥ e`); the net,
its radius and the Gaussian process are inputs; the rate `δₙ⁽²⁾` is not derived here (see
`CCKEnvelopeRates.exists_multiplierSup_coupled_envelope_rate`); `S` is
standard Borel and `T` countable. Non-vacuity, with the unbounded envelope `|x|` under the
standard Gaussian law: `exists_multiplierSup_coupled_of_envelope_example`. -/
theorem exists_multiplierSup_coupled_of_envelope [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε
          + ((subGaussianConst.{0, w} : ℝ)
            * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
          + r₂ + δ < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
              / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)
          + ((Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)}
            + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
              + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
            + Real.exp (-s)) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hr₁ : 0 ≤ (subGaussianConst.{0, w} : ℝ)
      * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  have hE : 0 ≤ gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
      / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂ := by
    have := gaussCompConst_nonneg
    have := envelopeCovBias_nonneg (μ := μ) hF0 hM.le
    have : (0 : ℝ) ≤ max 1 (Real.log p) := zero_le_one.trans (le_max_left _ _)
    have : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
    positivity
  exact exists_multiplierSup_coupled_of_fails hfm c hZ (by positivity) hE
    (measureReal_multiplierSup_fails_le_of_envelope hfm hFm hF0 hfF hF2 hA hv hVC hM hc B hB
      hGm hGlaw hD' hr₂ hρ₂ hη₀ hη₀1 hnet hs hη hηM hηs hx hn hu₁ hu₂ hδ)

/-- **[CCK16], Theorem 2.2, for VC-type classes with envelope `F ∈ L^q`**: the moment form of
`exists_multiplierSup_coupled_of_envelope`. Under its hypotheses, if moreover
`P|F|^q ≤ m_q` with `q ≥ 2`, then
`P(|Zᵉ − W| > 2ε + K₀ η (√(log (1 + A^v)) + √(v log (M/η)) + 2√v) + x + r₂ + δ)`
`  ≤ C ℓ (u₁ + 2M u₂ + m_q/M^{q−2} + 2 P F · m_q/M^{q−1})/δ² + exp(−x²/(2η²)) + ρ₂`
`    + n m_q/M^q + 2p² exp(−n u₁²/(2M⁴)) + 2p exp(−n u₂²/(2M²)) + e^{−s}`.
With `M = (n m_q/γ)^{1/q}` the term `n m_q/M^q` is `γ` and the truncation terms in the
comparison error are `M² γ/n + 2 P F · M γ/n`. Non-vacuity:
`exists_multiplierSup_coupled_of_envelope_example`. -/
theorem exists_multiplierSup_coupled_of_envelope_moment [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q : ℝ} (hq : 2 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
      (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (multiplierSpace μ n).real {ω | 2 * ε
          + ((subGaussianConst.{0, w} : ℝ)
            * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
          + r₂ + δ < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
        ≤ (gaussCompConst * max 1 (Real.log p)
              * (u₁ + 2 * M * u₂ + (mq / M ^ (q - 2) + 2 * (∫ x, F x ∂μ) * (mq / M ^ (q - 1))))
              / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)
          + (n * (mq / M ^ q)
            + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
              + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
            + Real.exp (-s)) := by
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_multiplierSup_coupled_of_envelope hfm hFm hF0 hfF hF2
    hA hv hVC hM hc B hB hGm hGlaw hZ hD' hr₂ hρ₂ hη₀ hη₀1 hnet hs hη hηM hηs hx hn hu₁ hu₂ hδ
  refine ⟨W, hW, hlaw, hbad.trans ?_⟩
  have h1 := envelopeCovBias_le_moment (μ := μ) hF0 hq hFq hmq hM
  have h2 := measureReal_exists_lt_le_moment (n := n) hFm (by linarith) hFq hmq hM
  have hC : 0 ≤ gaussCompConst * max 1 (Real.log p) := by
    have := gaussCompConst_nonneg
    have : (0 : ℝ) ≤ max 1 (Real.log p) := zero_le_one.trans (le_max_left _ _)
    positivity
  have h3 : gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
        / δ ^ 2
      ≤ gaussCompConst * max 1 (Real.log p)
          * (u₁ + 2 * M * u₂ + (mq / M ^ (q - 2) + 2 * (∫ x, F x ∂μ) * (mq / M ^ (q - 1))))
          / δ ^ 2 := by
    gcongr
  linarith

end MultiplierCouplingEnvelope


/-! ### The empirical bootstrap coupling for envelopes in `L^q` -/

section EfronCoupling

open CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling CCKStein

universe w

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {T : Type w} [Countable T]
  {n p : ℕ} {μ : Measure S} [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [MeasurableSpace S] [StandardBorelSpace S] [Countable T] in
/-- On data below the truncation level, the empirical bootstrap supremum (drawing from the
data through indices) does not see the truncation. -/
lemma efronSupMap_envelopeTruncFamily {F : S → ℝ} {M : ℝ} {y : Fin n → S}
    (hy : ∀ i, F (y i) ≤ M) (c : T → ℝ) (f : T → S → ℝ) (J : Fin n → Fin n) :
    efronSupMap c (envelopeTruncFamily F M f) (y, J) = efronSupMap c f (y, J) := by
  unfold efronSupMap efronBootProc envelopeTruncFamily
  simp only [envelopeTrunc_apply_of_le (hy _)]

/-- **[CCK16], Theorem 2.3, for VC-type classes with an unbounded envelope** (coupling for the
supremum of the empirical bootstrap process, p. 3637; proof through (22), (15) and Lemma 4.2,
pp. 3644–3646). On the canonical space `efronSpace μ n` (data `y ∼ μⁿ`, bootstrap indices
`J`, a uniform `U`, independent), let `Z* = sup_t (c t + 𝔾ₙ* f_t)` (`efronSupMap`,
`y*ᵢ = y_{Jᵢ}`) for a countable class with the hypotheses of
`exists_multiplierSup_coupled_of_envelope` (envelope `F ∈ L²(μ)`, VC type with constants
`A ≥ 1`, `v ≥ 0`, truncation level `M > 0`, a net of `L₂(μ)` radius `M η₀`, `0 < η ≤ M`, `s ≥ 0`
with `M² (η₀² + 4 n^{-1/2} vcModulusDeviation (2A) v η₀ 1 n s) ≤ η²`), and let `s', x, u₁,
u₂ ≥ 0`, `δ, δ' > 0`. Write `ℓ = max(1, log p)`, `T₀ = δ√n/(3ℓ)`,
`r_M = K₀ η (√(log (1 + A^v)) + √(v log (M/η)) + 2√v) + x`,
`r_B = 2M vcModulusDeviation A v (η/M) 1 n s'` and `β_M = envelopeCovBias μ F M`. Then there
is a measurable `W` with `(y, W) ∼ μⁿ ⊗ Law(Z̃)`, `Z̃ = sup_t (c t + G t)`, and
`P(|Z* − W| > (2ε + r_M + r₂ + δ') + (2ε + r_B + r_M + 4δ))`
`  ≤ C₈ ℓ²/(δ³√n) ((1 + 12√3)(2M)³ + (2M)³ + 2 (√6 (2M √(log p) + 2M))⁴/T₀) + e^{−s'}`
`    + e^{−x²/(2η²)} + (C ℓ (u₁ + 2M u₂ + β_M)/δ'² + e^{−x²/(2η²)} + ρ₂)`
`    + 2 μⁿ(max_i F(yᵢ) > M) + 2p² exp(−n u₁²/(2M⁴)) + 2p exp(−n u₂²/(2M²)) + 2 e^{−s}`,
`C₈ = steinConst`, `C = gaussCompConst`, `K₀ = subGaussianConst`. No literature hypothesis is
used.

Proof: on the data with `max_i F(yᵢ) ≤ M` and the net-radius event of the truncated class,
the bootstrap supremum, the multiplier supremum and their moduli coincide with those of the
truncated class, bounded by `M`, to which the comparison (22) given the data
(`CCKEmpiricalBootstrap.measureReal_efronSup_mem_le`), the data bounds of
`CCKEmpiricalBootstrapCoupling` and the bootstrap modulus (30) apply; the multiplier
comparison (15) for the class itself holds off the data set of
`measureReal_multiplierSup_fails_le_of_envelope`; the conditional Strassen theorem
(`CCKConditionalStrassen.exists_conditional_coupling_off`, [CCK16], Lemma 4.2) gives `W`.

Deviations from [CCK16]: the events (25)–(29) are replaced by the truncation event
`max_i F(yᵢ) ≤ M` (the form of (29)) and the net-radius event of the truncated class, on
which (28) holds with `L ≤ (2M)³` (in [CCK16], `σ²b + b³Kₙ/(γ^{3/q} n^{1−3/q})` through
Lemmas 6.4–6.5) and `M_X ≤ (2M)³` holds in place of `M_X = 0`; free parameters in place of
the rate `δₙ⁽³⁾`; the net, its radius and the Gaussian process are inputs; `S` standard Borel,
`T` countable. Moment form: with `P|F|^q ≤ m_q`, bound `μⁿ(max_i F(yᵢ) > M) ≤ n m_q/M^q`
and `β_M` by `measureReal_exists_lt_le_moment` and `envelopeCovBias_le_moment`. Non-vacuity:
`exists_efronSup_coupled_of_envelope_example`. -/
theorem exists_efronSup_coupled_of_envelope [NeZero n] [NeZero p] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {M : ℝ} (hM : 0 < M)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k
      = ∫ x, f (τ j) x * f (τ k) x ∂μ - (∫ x, f (τ j) x ∂μ) * ∫ x, f (τ k) x ∂μ)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (gaussPi κ).map (B *ᵥ ·))
    (hZ : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω')
    {r₂ ρ₂ : ℝ} (hr₂ : 0 ≤ r₂) (hρ₂ : Q.real {ω' | r₂ < D' ω'} ≤ ρ₂)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀1 : η₀ ≤ 1)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀))
    {s : ℝ} (hs : 0 ≤ s) {η : ℝ} (hη : 0 < η) (hηM : η ≤ M)
    (hηs : M ^ 2 * (η₀ ^ 2 + 4 * (√(n : ℝ))⁻¹ * vcModulusDeviation (2 * A) v η₀ 1 n s)
      ≤ η ^ 2)
    {x : ℝ} (hx : 0 ≤ x) {s' : ℝ} (hs' : 0 ≤ s') {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
      (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
        = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
      (efronSpace μ n).real {ω |
          (2 * ε + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
            + r₂ + δ')
          + (2 * ε + 2 * (M * vcModulusDeviation A v (η / M) 1 n s')
            + ((subGaussianConst.{0, w} : ℝ)
              * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x)
            + 4 * δ)
          < |efronSupMap c f ω.1 - W ω|}
        ≤ steinConst * max 1 (Real.log p) ^ 2 / (δ ^ 3 * √(n : ℝ))
              * ((1 + 12 * √3) * (2 * M) ^ 3 + (2 * M) ^ 3
                + 2 * (√(4 + 2) * (2 * M * √(Real.log p) + 2 * M)) ^ (4 : ℝ)
                  / (δ * √(n : ℝ) / (3 * max 1 (Real.log p))))
            + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2)))
            + (gaussCompConst * max 1 (Real.log p) * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M)
                / δ' ^ 2 + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂)
          + (2 * (Measure.pi fun _ : Fin n => μ).real {y | ∃ i, M < F (y i)}
            + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
              + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
            + 2 * Real.exp (-s)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : Nonempty T := ⟨τ 0⟩
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  set g := envelopeTruncFamily F M f with hgdef
  have hgm : ∀ t, Measurable (g t) := fun t => measurable_envelopeTrunc hFm M (hfm t)
  have hgb : ∀ t x, |g t x| ≤ M := fun t x => abs_envelopeTrunc_le_level (hfF t) hM.le x
  have hVCg : IsVCType (range g) (fun _ => M) A v :=
    isVCType_envelopeTruncFamily hfm hFm hF0 hfF hVC hA hv hM
  have hnetg : ∀ t, eLpNorm (g t - g (τ (pr t))) 2 μ ≤ ENNReal.ofReal (M * η₀) :=
    fun t => (eLpNorm_envelopeTrunc_sub_le hFm M (f t) (f (τ (pr t)))).trans (hnet t)
  set Pn := Measure.pi fun _ : Fin n => μ with hPn
  set P := efronSpace μ n with hP
  set Zf := efronSupMap (n := n) c f with hZf
  have hZfm : Measurable Zf := measurable_efronSupMap hfm c
  set ν := Q.map fun ω' => shiftedSup c (G ω') with hν
  have hνP : IsProbabilityMeasure ν := inferInstance
  set K := sectionKernel (efronIndexLaw n) Zf with hK
  have hKm : IsMarkovKernel K := isMarkovKernel_sectionKernel _ hZfm
  obtain ⟨-, hU, hUlaw, hind, hfst⟩ := randomization_hypotheses (Pn.prod (efronIndexLaw n))
  have hD₀ : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) :=
    measurable_fst.fst
  have hV : Measurable (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => Zf ω.1) :=
    hZfm.comp measurable_fst
  have hlawD : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Pn := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map measurable_fst measurable_fst, hP, efronSpace, hfst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hκ : P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      = P.map (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => ω.1.1) ⊗ₘ K := by
    have : (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
        = (fun q : (Fin n → S) × (Fin n → Fin n) => (q.1, Zf q)) ∘ Prod.fst := rfl
    rw [hlawD, this, ← Measure.map_map (measurable_fst.prodMk hZfm) measurable_fst, hP,
      efronSpace, hfst, map_prodMk_eq_compProd _ _ hZfm]
  have hindDV : IndepFun (fun ω : ((Fin n → S) × (Fin n → Fin n)) × I => (ω.1.1, Zf ω.1))
      Prod.snd P :=
    hind.comp (measurable_fst.prodMk hZfm) measurable_id
  -- the constants
  set ℓ := max 1 (Real.log p) with hℓ
  set rM := (subGaussianConst.{0, w} : ℝ)
    * (η * (√(Real.log (1 + A ^ v)) + √(v * Real.log (M / η)) + 2 * √v)) + x with hrM
  set rB := 2 * (M * vcModulusDeviation A v (η / M) 1 n s') with hrB
  set T₀ := δ * √(n : ℝ) / (3 * ℓ) with hT₀
  set Em := gaussCompConst * ℓ * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M) / δ' ^ 2
    + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + ρ₂ with hEm
  set Es := steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
    * ((1 + 12 * √3) * (2 * M) ^ 3 + (2 * M) ^ 3
      + 2 * (√(4 + 2) * (2 * M * √(Real.log p) + 2 * M)) ^ (4 : ℝ) / T₀) with hEs
  set E := Es + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * η ^ 2))) + Em with hE
  set R := (2 * ε + rM + r₂ + δ') + (2 * ε + rB + rM + 4 * δ) with hR
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hT₀0 : 0 < T₀ := by positivity
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hrM0 : 0 ≤ rM := by
    have : (0 : ℝ) ≤ subGaussianConst.{0, w} := NNReal.coe_nonneg _
    positivity
  have hrB0 : 0 ≤ rB := by
    have := vcModulusDeviation_nonneg A v (div_pos hη hM).le zero_le_one n hs'
    positivity
  have hρ₂0 : 0 ≤ ρ₂ := measureReal_nonneg.trans hρ₂
  have hEm0 : 0 ≤ Em := by
    have := gaussCompConst_nonneg
    have := envelopeCovBias_nonneg (μ := μ) hF0 hM.le
    have : 0 ≤ gaussCompConst * ℓ * (u₁ + 2 * M * u₂ + envelopeCovBias μ F M) / δ' ^ 2 := by
      positivity
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hEs0 : 0 ≤ Es := by
    have := steinConst_nonneg
    positivity
  have hE0 : 0 ≤ E := by
    have := Real.exp_nonneg (-s')
    have := Real.exp_nonneg (-(x ^ 2 / (2 * η ^ 2)))
    linarith
  have hRm0 : 0 ≤ 2 * ε + rM + r₂ + δ' := by linarith
  have hRe0 : 0 ≤ 2 * ε + rB + rM + 4 * δ := by linarith
  have hR0 : 0 ≤ R := by linarith
  -- the exceptional data
  set Fb : Set (Fin n → S) := {y | ¬ ∀ Y : Set ℝ, MeasurableSet Y →
      (efronIndexLaw n).real {J | Zf (y, J) ∈ Y}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R Y} + E} with hFb
  have hcond : ∀ y ∉ Fb, StrassenCondition (K y) ((Kernel.const _ ν) y) R E := by
    intro y hy Y hY
    simp only [hFb, mem_ofPred_eq, not_not] at hy
    rw [Kernel.const_apply, hK, sectionKernel_apply _ hZfm,
      map_measureReal_apply (f := fun J => Zf (y, J)) (hZfm.comp measurable_prodMk_left) hY, hν,
      map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    exact hy Y hY
  obtain ⟨W, hW, hlaw, hbad⟩ := exists_conditional_coupling_off hD₀ hV hU hUlaw hindDV
    hκ hR0 Fb hE0 hcond
  have hPdef : P = (Pn.prod (efronIndexLaw n)).prod volume := rfl
  refine ⟨W, hW, ?_, ?_⟩
  · rw [hPdef, hlaw, ← hPdef, hlawD, Measure.compProd_const]
  -- the data events
  set Fm : Set (Fin n → S) := {y | ¬ ∀ Y : Set ℝ,
      (gaussPi (Fin n)).real {e | shiftedSup c (fun t => multiplierProc y f t e) ∈ Y}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ') Y}
          + Em} with hFmdef
  set E0 : Set (Fin n → S) := {y | ∃ i, M < F (y i)} with hE0
  set N : Set (Fin n → S) := {y | ¬ ∀ t, eLpNorm (g t - g (τ (pr t))) 2 (empiricalMeasure y)
      ≤ ENNReal.ofReal η} with hN
  have hFsub : Fb ⊆ Fm ∪ E0 ∪ N := by
    intro y hy
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hm, h0⟩, hNy⟩ := hcon
    have hyM : ∀ i, F (y i) ≤ M := fun i => not_lt.1 fun hi => h0 ⟨i, hi⟩
    simp only [hFmdef, hN, mem_ofPred_eq, not_not] at hm hNy
    apply hy
    intro Y hY
    -- the bootstrap law of the class is that of its truncation
    have hZgm := measurable_efronSup y hgm c
    have hconv : (efronIndexLaw n).real {J | Zf (y, J) ∈ Y}
        = (efronLaw y).real {z | shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := by
      have hset : {J : Fin n → Fin n | Zf (y, J) ∈ Y} = (fun J i => y (J i)) ⁻¹'
          {z | shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := by
        ext J
        simp only [mem_ofPred_eq, mem_preimage, hZf]
        rw [← efronSupMap_envelopeTruncFamily hyM c f J]
        rfl
      have hms : MeasurableSet {z : Fin n → S |
          shiftedSup c (fun t => efronBootProc y g t z) ∈ Y} := hZgm hY
      rw [hset, ← map_measureReal_apply (measurable_of_countable _) hms,
        map_efronIndexLaw_eq_efronLaw]
    have hnetY : ∀ t, eLpNorm (g t - g (τ (pr t))) 2 (empiricalMeasure y)
        ≤ ENNReal.ofReal (M * (η / M)) := by
      rw [mul_div_cancel₀ η hM.ne']
      exact hNy
    have hρB := measureReal_efronModulus_gt_le y hgm hM hgb hA0 hv hVCg (div_pos hη hM)
      ((div_le_one hM).2 hηM) hnetY hn hs'
    have hρM := measureReal_multiplierModulus_gt_le y hgm hη hNy (Real.rpow_nonneg hA0 v) hv
      hηM (packing_le_of_isVCType_const hM hA0 hVCg hn y) hx
    have h1 := measureReal_efronSup_mem_le y hgm hc (L := (2 * M) ^ 3)
      (cube_mean_multiplierNetData_le hgb hn y τ) (D := efronModulus y g τ pr)
      (abs_efronBootProc_sub_le y hgm hM hgb hn)
      (D' := fun e => ⨆ t, |multiplierProc y g t e - multiplierProc y g (τ (pr t)) e|)
      (fun e t => le_ciSup (bddAbove_multiplierProc_sub y hgb τ pr e) t) hrB0 hrM0 hρB hρM hδ Y
    have hmg : {e | shiftedSup c (fun t => multiplierProc y g t e)
          ∈ cthickening (2 * ε + rB + rM + 4 * δ) Y}
        = {e | shiftedSup c (fun t => multiplierProc y f t e)
          ∈ cthickening (2 * ε + rB + rM + 4 * δ) Y} := by
      ext e
      simp only [mem_ofPred_eq, hgdef, multiplierProc_envelopeTruncFamily hyM]
    rw [hmg] at h1
    have h2 := hm (cthickening (2 * ε + rB + rM + 4 * δ) Y)
    have h3 : Q.real {ω' | shiftedSup c (G ω') ∈ cthickening (2 * ε + rM + r₂ + δ')
          (cthickening (2 * ε + rB + rM + 4 * δ) Y)}
        ≤ Q.real {ω' | shiftedSup c (G ω') ∈ cthickening R Y} :=
      measureReal_mono fun ω' hω' => cthickening_cthickening_subset hRm0 hRe0 Y hω'
    have hX := efronTailX_le hM.le hgb hn y τ T₀
    have hYt := efronTailY_le hM hgb hn y τ hT₀0
    have h4 : steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
          * ((1 + 12 * √3) * (2 * M) ^ 3 + efronTailX y g τ T₀ + efronTailY y g τ T₀) ≤ Es := by
      have hcoef : 0 ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) := by
        have := steinConst_nonneg
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    rw [hconv]
    linarith
  have hNb := measureReal_netRadius_gt_le_of_abs_le (μ := μ) hgm hM hgb hA0 hv hVCg hη₀ hη₀1
    hnetg hn hs hη.le hηs
  have hFmb := measureReal_multiplierSup_fails_le_of_envelope (μ := μ) hfm hFm hF0 hfF hF2 hA
    hv hVC hM hc B hB hGm hGlaw hD' hr₂ hρ₂ hη₀ hη₀1 hnet hs hη hηM hηs hx hn hu₁ hu₂ hδ'
  have hFbb : Pn.real Fb ≤ Pn.real Fm + Pn.real E0 + Pn.real N := by
    have := measureReal_union_le (μ := Pn) Fm E0
    have := measureReal_union_le (μ := Pn) (Fm ∪ E0) N
    have := measureReal_mono (μ := Pn) hFsub
    linarith
  rw [← hPdef, hlawD] at hbad
  have hset : {ω : ((Fin n → S) × (Fin n → Fin n)) × I | R < |efronSupMap c f ω.1 - W ω|}
      = {ω | R < dist (Zf ω.1) (W ω)} := by
    ext ω; simp [hZf, Real.dist_eq]
  rw [hset]
  have e1 : Pn.real Fm ≤ Pn.real E0
      + ((p : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
        + p * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2)))) + Real.exp (-s) := hFmb
  have e2 : Pn.real N ≤ Real.exp (-s) := hNb
  linarith

end EfronCoupling
/-! ### Non-vacuity with an unbounded envelope -/

section Examples

open CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling CCKStein

/-- The class `{x ↦ x}` on `ℝ`, indexed by `Unit`, is VC type with envelope `|x|` and constants
`(1, 1)`. -/
lemma isVCType_id_abs :
    IsVCType (range fun (_ : Unit) (x : ℝ) => x) (fun x : ℝ => |x|) 1 1 := by
  have h := CCKUnboundedEnvelope.isVCType_of_encard_le (k := 1)
    (𝓕 := range fun (_ : Unit) (x : ℝ) => x) (by rw [range_const, encard_singleton]; rfl)
    (fun x : ℝ => |x|)
  simpa using h

/-- The Gaussian process `G_t = ω' 0` under `gaussPi (Fin 1)` has net law `N(0, 1)`. -/
lemma map_gaussPi_fin_one_coord :
    (gaussPi (Fin 1)).map (fun (ω' : Fin 1 → ℝ) (_ : Fin 1) => ω' 0)
      = (gaussPi (Fin 1)).map ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ·) := by
  congr 1
  funext ω' j
  rw [Matrix.one_mulVec, Subsingleton.elim j 0]

/-- **Non-vacuity of `exists_multiplierSup_coupled_of_envelope_moment`, with an unbounded
envelope.** Data i.i.d. standard Gaussian on `ℝ`; the class `{x ↦ x}` (index `Unit`) with the
unbounded envelope `F = |x|`, VC type with constants `(1, 1)`; `G = ξ ∼ N(0, 1)`, which has the
covariance `Var(X) = 1` of the class; `c = 0`; `q = 4` and `m₄ = E|X|⁴`. Here
`Zᵉ = 𝔾ₙᵉ id = n^{-1/2} ∑ᵢ eᵢ (Xᵢ − X̄)` (given the data, `N(0, n⁻¹ ∑ᵢ (Xᵢ − X̄)²)`) and
`Z̃ = ξ`, so the conclusion couples the multiplier bootstrap with its standard Gaussian limit.
For every `θ ∈ (0, 1]` and `s ≥ 0`, for all large `n` (`exists_nat_netRadius_condition`, with
`η₀ = θ/2`, `η = Mθ`), every level `M > 0`, `x, u₁, u₂ ≥ 0` and `δ > 0` there is
`W ∼ N(0, 1)`, independent of the data, with
`P(|Zᵉ − W| > K₀ Mθ (√(log 2) + √(log (1/θ)) + 2) + x + δ)`
`  ≤ C (u₁ + 2M u₂ + m₄/M² + 2 E|X| · m₄/M³)/δ² + exp(−x²/(2M²θ²))`
`    + n m₄/M⁴ + 2 exp(−n u₁²/(2M⁴)) + 2 exp(−n u₂²/(2M²)) + e^{−s}`.
Every hypothesis is discharged and the right side is below `1` for suitable parameters (for
instance `M ≍ n^{1/4} λ`, `δ ≍ M`, `x ≍ Mθ`, `u₁ ≍ M²/√n`, `u₂ ≍ M/√n`, `s`, `λ` large). The
radius is of order `Mθ` for fixed `θ`: this example illustrates consistency of the hypotheses,
not the rate (a radius tending to `0` needs `θ = θₙ → 0` and `q > 4`, which is not formalized
here). -/
theorem exists_multiplierSup_coupled_of_envelope_example {θ s : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : 0 ≤ s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∀ {M x u₁ u₂ δ : ℝ}, 0 < M → 0 ≤ x → 0 ≤ u₁ → 0 ≤ u₂ →
      0 < δ →
      ∃ W : ((Fin n → ℝ) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
        (multiplierSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => shiftedSup (fun _ : Unit => (0 : ℝ))
                (fun _ => ω' 0)) ∧
        (multiplierSpace (gaussianReal 0 1) n).real {ω | 2 * 0
            + ((subGaussianConst.{0, 0} : ℝ)
              * (M * θ * (√(Real.log (1 + 1 ^ (1 : ℝ))) + √(1 * Real.log (M / (M * θ)))
                + 2 * √1)) + x)
            + 0 + δ < |shiftedSup (fun _ : Unit => (0 : ℝ))
              (fun t => multiplierProc ω.1.1 (fun (_ : Unit) (x : ℝ) => x) t ω.1.2) - W ω|}
          ≤ (gaussCompConst * max 1 (Real.log (1 : ℕ))
                * (u₁ + 2 * M * u₂ + ((∫ x, |(|x|)| ^ (4 : ℝ) ∂gaussianReal 0 1) / M ^ (4 - 2 : ℝ)
                  + 2 * (∫ x, |x| ∂gaussianReal 0 1)
                    * ((∫ x, |(|x|)| ^ (4 : ℝ) ∂gaussianReal 0 1) / M ^ (4 - 1 : ℝ))))
                / δ ^ 2 + Real.exp (-(x ^ 2 / (2 * (M * θ) ^ 2))) + 0)
            + (n * ((∫ x, |(|x|)| ^ (4 : ℝ) ∂gaussianReal 0 1) / M ^ (4 : ℝ))
              + (((1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
                + ((1 : ℕ) : ℝ) * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
              + Real.exp (-s)) := by
  obtain ⟨N, hN⟩ := exists_nat_netRadius_condition 1 1 (η₀ := θ / 2) (s := s) (η := θ)
    (by positivity) hs (by nlinarith)
  refine ⟨N, fun n hNn hn M x u₁ u₂ δ hM hx hu₁ hu₂ hδ => ?_⟩
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs
  have hL4 : Integrable (fun x : ℝ => |(|x|)| ^ (4 : ℝ)) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)).integrable_norm_rpow'
    simpa [Real.norm_eq_abs] using h
  have hcond := hN n hNn hn
  have hηs : M ^ 2 * ((θ / 2) ^ 2 + 4 * (√(n : ℝ))⁻¹
      * vcModulusDeviation (2 * 1) 1 (θ / 2) 1 n s) ≤ (M * θ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hcond (sq_nonneg M)
  have hηM : M * θ ≤ M := mul_le_of_le_one_right hM.le hθ1
  have hB : ∀ j k : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ)
      * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) j k
      = ∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) j) x
          * (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) k) x ∂gaussianReal 0 1
        - (∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) j) x ∂gaussianReal 0 1)
          * ∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) k) x
            ∂gaussianReal 0 1 := by
    intro j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    have h2 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
      simpa [sq] using CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply_eq, h2,
      integral_id_gaussianReal, mul_zero, sub_zero]
  have hZ : AEMeasurable (fun ω' : Fin 1 → ℝ => shiftedSup (fun _ : Unit => (0 : ℝ))
      ((fun (ω' : Fin 1 → ℝ) (_ : Unit) => ω' 0) ω')) (gaussPi (Fin 1)) := by
    unfold shiftedSup
    exact (Measurable.iSup fun _ => measurable_const.add (measurable_pi_apply 0)).aemeasurable
  exact exists_multiplierSup_coupled_of_envelope_moment (p := 1) (T := Unit) (κ := Fin 1)
    (Q := gaussPi (Fin 1)) (μ := gaussianReal 0 1) (f := fun (_ : Unit) (x : ℝ) => x)
    (fun _ => measurable_id) (F := fun x : ℝ => |x|) continuous_abs.measurable
    (fun x => abs_nonneg x) (fun _ _ => le_rfl) hL2 (q := 4) (by norm_num) hL4 le_rfl
    (by norm_num) zero_le_one isVCType_id_abs hM (c := fun _ => 0) (τ := fun _ => ())
    (pr := fun _ => 0) (ε := 0) (fun _ => by simp) 1 hB
    (G := fun (ω' : Fin 1 → ℝ) (_ : Unit) => ω' 0)
    (Measurable.of_eval fun _ => measurable_pi_apply 0).aemeasurable
    map_gaussPi_fin_one_coord hZ (D' := fun _ => 0) (fun _ _ => by simp) le_rfl (by simp)
    (η₀ := θ / 2) (by positivity) (by linarith) (fun _ => by simp) hs
    (mul_pos hM hθ) hηM hηs hx hn hu₁ hu₂ hδ


/-- **Non-vacuity of `exists_efronSup_coupled_of_envelope`, with an unbounded envelope**: the
setting of `exists_multiplierSup_coupled_of_envelope_example` (standard Gaussian data, the
class `{x ↦ x}` with envelope `|x|`, `G = ξ ∼ N(0, 1)`, `η₀ = θ/2`, `η = Mθ`). Here
`Z* = 𝔾ₙ* id = n^{-1/2} ∑ᵢ (X*ᵢ − X̄)` is the empirical bootstrap of the mean, and for every
`θ ∈ (0, 1]`, `s ≥ 0`, all large `n`, every level `M > 0` and `x, s', u₁, u₂ ≥ 0`,
`δ, δ' > 0` there is `W ∼ N(0, 1)`, independent of the data, satisfying the explicit bound of
the theorem. As there, every hypothesis is discharged. The terms left in the bound are
explicit: with `m₄ = E|X|⁴ = 3`, `μⁿ(max_i |yᵢ| > M) ≤ 3n/M⁴`
(`measureReal_exists_lt_le_moment`) and `envelopeCovBias ≤ 3/M² + 2 E|X| · 3/M³`
(`envelopeCovBias_le_moment`, `q = 4`). Hence the right side is below `1` for suitable
parameters (for instance `M ≍ n^{1/4} λ`, `δ, δ' ≍ M`, `x ≍ Mθ`, `u₁ ≍ M²/√n`, `u₂ ≍ M/√n`,
and `s, s', λ` large, with `n` large). The radius is of order `Mθ` for fixed `θ`, so the
example illustrates the consistency of the hypotheses, not the rate. -/
theorem exists_efronSup_coupled_of_envelope_example {θ s : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hs : 0 ≤ s) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (hn : 0 < n) {M x s' u₁ u₂ δ δ' : ℝ}, 0 < M → 0 ≤ x →
      0 ≤ s' → 0 ≤ u₁ → 0 ≤ u₂ → 0 < δ → 0 < δ' →
      haveI : NeZero n := ⟨hn.ne'⟩
      ∃ W : ((Fin n → ℝ) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
        (efronSpace (gaussianReal 0 1) n).map (fun ω => (ω.1.1, W ω))
          = (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
              ((gaussPi (Fin 1)).map fun ω' => shiftedSup (fun _ : Unit => (0 : ℝ))
                (fun _ => ω' 0)) ∧
        (efronSpace (gaussianReal 0 1) n).real {ω |
            (2 * 0 + ((subGaussianConst.{0, 0} : ℝ)
                * (M * θ * (√(Real.log (1 + 1 ^ (1 : ℝ))) + √(1 * Real.log (M / (M * θ)))
                  + 2 * √1)) + x) + 0 + δ')
            + (2 * 0 + 2 * (M * vcModulusDeviation 1 1 (M * θ / M) 1 n s')
              + ((subGaussianConst.{0, 0} : ℝ)
                * (M * θ * (√(Real.log (1 + 1 ^ (1 : ℝ))) + √(1 * Real.log (M / (M * θ)))
                  + 2 * √1)) + x)
              + 4 * δ)
            < |efronSupMap (fun _ : Unit => (0 : ℝ)) (fun (_ : Unit) (x : ℝ) => x) ω.1 - W ω|}
          ≤ steinConst * max 1 (Real.log (1 : ℕ)) ^ 2 / (δ ^ 3 * √(n : ℝ))
                * ((1 + 12 * √3) * (2 * M) ^ 3 + (2 * M) ^ 3
                  + 2 * (√(4 + 2) * (2 * M * √(Real.log (1 : ℕ)) + 2 * M)) ^ (4 : ℝ)
                    / (δ * √(n : ℝ) / (3 * max 1 (Real.log (1 : ℕ)))))
              + Real.exp (-s') + Real.exp (-(x ^ 2 / (2 * (M * θ) ^ 2)))
              + (gaussCompConst * max 1 (Real.log (1 : ℕ))
                  * (u₁ + 2 * M * u₂ + envelopeCovBias (gaussianReal 0 1) (fun x : ℝ => |x|) M)
                  / δ' ^ 2 + Real.exp (-(x ^ 2 / (2 * (M * θ) ^ 2))) + 0)
            + (2 * (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
                  {y | ∃ i, M < |y i|}
              + (((1 : ℕ) : ℝ) ^ 2 * (2 * Real.exp (-((n : ℝ) * u₁ ^ 2) / (2 * (M ^ 2) ^ 2)))
                + ((1 : ℕ) : ℝ) * (2 * Real.exp (-((n : ℝ) * u₂ ^ 2) / (2 * M ^ 2))))
              + 2 * Real.exp (-s)) := by
  obtain ⟨N, hN⟩ := exists_nat_netRadius_condition 1 1 (η₀ := θ / 2) (s := s) (η := θ)
    (by positivity) hs (by nlinarith)
  refine ⟨N, fun n hNn hn M x s' u₁ u₂ δ δ' hM hx hs' hu₁ hu₂ hδ hδ' => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hL2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).abs
  have hcond := hN n hNn hn
  have hηs : M ^ 2 * ((θ / 2) ^ 2 + 4 * (√(n : ℝ))⁻¹
      * vcModulusDeviation (2 * 1) 1 (θ / 2) 1 n s) ≤ (M * θ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hcond (sq_nonneg M)
  have hηM : M * θ ≤ M := mul_le_of_le_one_right hM.le hθ1
  have hB : ∀ j k : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ)
      * (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) j k
      = ∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) j) x
          * (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) k) x ∂gaussianReal 0 1
        - (∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) j) x ∂gaussianReal 0 1)
          * ∫ x, (fun (_ : Unit) (x : ℝ) => x) ((fun _ : Fin 1 => ()) k) x
            ∂gaussianReal 0 1 := by
    intro j k
    rw [Subsingleton.elim j 0, Subsingleton.elim k 0]
    have h2 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
      simpa [sq] using CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply_eq, h2,
      integral_id_gaussianReal, mul_zero, sub_zero]
  have hZ : AEMeasurable (fun ω' : Fin 1 → ℝ => shiftedSup (fun _ : Unit => (0 : ℝ))
      ((fun (ω' : Fin 1 → ℝ) (_ : Unit) => ω' 0) ω')) (gaussPi (Fin 1)) := by
    unfold shiftedSup
    exact (Measurable.iSup fun _ => measurable_const.add (measurable_pi_apply 0)).aemeasurable
  exact exists_efronSup_coupled_of_envelope (p := 1) (T := Unit) (κ := Fin 1)
    (Q := gaussPi (Fin 1)) (μ := gaussianReal 0 1) (f := fun (_ : Unit) (x : ℝ) => x)
    (fun _ => measurable_id) (F := fun x : ℝ => |x|) continuous_abs.measurable
    (fun x => abs_nonneg x) (fun _ _ => le_rfl) hL2
    (by norm_num) zero_le_one isVCType_id_abs hM (c := fun _ => 0) (τ := fun _ => ())
    (pr := fun _ => 0) (ε := 0) (fun _ => by simp) 1 hB
    (G := fun (ω' : Fin 1 → ℝ) (_ : Unit) => ω' 0)
    (Measurable.of_eval fun _ => measurable_pi_apply 0).aemeasurable
    map_gaussPi_fin_one_coord hZ (D' := fun _ => 0) (fun _ _ => by simp) le_rfl (by simp)
    (η₀ := θ / 2) (by positivity) (by linarith) (fun _ => by simp) hs
    (mul_pos hM hθ) hηM hηs hx hs' hu₁ hu₂ hδ hδ'

end Examples

end CCKEnvelopeBootstrap
end EmpiricalProcess
