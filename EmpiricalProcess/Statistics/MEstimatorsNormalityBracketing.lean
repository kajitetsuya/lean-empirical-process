/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormalityCLT
import EmpiricalProcess.Donsker.BracketingArrays
import EmpiricalProcess.Bracketing.MaximalEnvelope
import EmpiricalProcess.Donsker.SequentialArray

/-!
# Theorem 3.2.22 and Corollary 3.2.24 under the bracketing condition (3.2.9)

van der Vaart and Wellner (2023), §3.2.2 (pp. 399–400: the modulus bound before (3.2.7) and the
entropy conditions (3.2.8)/(3.2.9)) and §3.2.4.1 (pp. 411–413: Theorem 3.2.22 and
Corollary 3.2.24).

`Statistics/MEstimatorsNormalityLocal.lean` and `Statistics/MEstimatorsNormalityCLT.lean` prove
Theorem 3.2.22 and Corollary 3.2.24 with two hypotheses that the book derives:
(a) asymptotic uniform equicontinuity of `h ↦ 𝔾ₙ √n(m_{θ₀+h/√n} − m_θ₀)` on every ball, which
the book obtains from (3.2.8) or (3.2.9) and the first display of Theorem 3.2.22 through
Theorems 2.11.24/2.11.25 (p. 412), and (b) the rate `√n(θ̂ₙ − θ₀) = O*_P(1)`, which the book
obtains from Theorem 3.2.5 (p. 412) with the modulus bound `E*‖𝔾ₙ‖_{𝓜_δ} ≲ J_[](1, 𝓜_δ) ‖M_δ‖`
of Theorem 2.14.16 (p. 399). Here both are derived from the book's conditions in the bracketing
form (3.2.9).

## Main results

* `ChangingClassBracketing.asymptoticallyEquicontinuous`: **Theorem 2.11.25, asymptotic
  equicontinuity** (no total boundedness, no covariance condition).
* `asymptoticallyEquicontinuous_localDiff_of_bracketing`: (a) from (3.2.9), the Lindeberg
  condition on the envelopes `M_δ` and the first display of Theorem 3.2.22.
* `outerLIntegral_empProcSup_critDiffClass_le`: the modulus bound
  `E*‖𝔾ₙ‖_{𝓜_δ} ≤ C δ` (p. 399) from (3.2.9) and Theorem 2.14.16.
* `boundedOuterProb_sqrt_mul_of_bracketing`: (b), the `√n`-rate, by Corollary 3.2.6.
* `tendstoZero_localRem_of_bracketing`: **(3.2.21)** under the book's hypotheses of
  Theorem 3.2.22 (bracketing form).
* `tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`: **Theorem 3.2.22, second
  assertion**, under the book's hypotheses (bracketing form).
* `weakConv_sqrt_mul_sub_of_bracketing`, `weakConv_repr_sqrt_mul_sub_of_bracketing`:
  **Corollary 3.2.24** under the book's hypotheses (bracketing form).

## Encodings and deviations

* `critDiffClass m θ₀ δ` is the book's `𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}`.
* (3.2.9) is `UniformLocalBracketing P m θ₀ δ₀`:
  `∫₀¹ sup_{0<δ<δ₀} √(1 + log N_[](u δ, 𝓜_δ, L₂(P))) du < ∞`. The book normalizes the radius by
  `‖M_δ‖_{P,2}` instead of `δ` and uses `√log N` on `(0, ∞)`. Since `‖M_δ‖_{P,2} ≤ δ` in the
  book, its radius `u ‖M_δ‖_{P,2}` is at most `u δ`, so the book's condition implies this one
  (`uniformLocalBracketing_of_normalized`, in the library's `√(1 + log N)` form and on `(0, 1]`;
  the comparison `√(1 + log N) ≤ 1 + √log N` is not formalized). That implication uses
  `‖M_δ‖_{P,2} ≤ δ`, i.e. `A ≤ 1` in the notation below. The condition here is therefore
  weaker, and it does not degenerate when `‖M_δ‖_{P,2} = 0`.
* `P*M_δ² ≤ δ²` is generalized to `‖M_δ‖_{P,2} ≤ A δ` for a constant `A`, and it is used only
  for the rate (b); the equicontinuity (a) needs only `M_δ ∈ L₂(P)` (Theorem 2.11.25 as
  formalized needs no uniform bound on the envelopes). Envelopes are measurable (the book's
  outer expectations `P*` become integrals) and are required only for `0 < δ < δ₀`.
* `P*M_δ²{M_δ > η} = o(δ²)` is `hMLind` as in `Statistics/MEstimatorsNormalityCLT.lean`.
* The first display of Theorem 3.2.22 is written in `ε`-`δ` form (`hdisp`): for every `K` and
  `γ > 0` there are `ε, δ₁ > 0` with `P(m_{θ₀+δg} − m_{θ₀+δh})² ≤ γ δ²` whenever `0 < δ < δ₁`,
  `‖g‖, ‖h‖ ≤ K` and `‖g − h‖ < ε`; this unfolds `lim_{ε↓0} limsup_{δ↓0} sup … = 0`.
* No measurability of the classes is needed (bracketing route). The uniform entropy route
  (3.2.8) is not formalized here; (a) under the hypotheses of Theorem 2.11.24 on the localized
  classes is `tendstoZero_localRem_of_changingClassUniformEntropy`.
* As in the files cited above, the localized processes are supplied as `ℓ^∞`-valued maps `X K`
  with `X K n y h = 𝔾ₙ √n(m_{θ₀+h/√n} − m_θ₀)`, which presumes bounded paths for every `n`.
* Corollary 3.2.24 is stated with the envelope hypotheses of
  `Statistics/MEstimatorsNormalityCLT.lean` (envelopes for `0 < δ ≤ 2`).
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace EmpiricalProcess

/-! ### Asymptotic equicontinuity for changing classes under bracketing -/

section Equicontinuity

/-- Asymptotic equicontinuity depends only on the processes for large indices. -/
theorem AsymptoticallyEquicontinuous.congr_eventually {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {T : Type*}
    [PseudoMetricSpace T] {X Y : ∀ i, Ω i → LInf T} (h : AsymptoticallyEquicontinuous μ X l)
    (hXY : ∀ᶠ i in l, X i = Y i) : AsymptoticallyEquicontinuous μ Y l := by
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := h ε η hε hη
  refine ⟨δ, hδ, lt_of_eq_of_lt (limsup_congr ?_).symm hlim⟩
  filter_upwards [hXY] with i hi
  rw [hi]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- **Theorem 2.11.25, asymptotic equicontinuity** (van der Vaart and Wellner (2023), §2.11.3,
pp. 311–312): under the hypotheses of Theorem 2.11.25 (`ChangingClassBracketing`), the
empirical processes `𝔾ₙ f_{n,t}` are asymptotically uniformly `ρ`-equicontinuous in probability.
Neither total boundedness of `T` nor the covariance condition of Theorem 2.11.25 is needed for
this part. Proof: Theorem 2.11.9, asymptotic equicontinuity
(`asymptoticallyEquicontinuous_of_bracketing_of_tendsto`), for the array `f_{n,t}(Xᵢ)/√n`, as in
`exists_weakConv_changingClasses_of_bracketing`. -/
theorem ChangingClassBracketing.asymptoticallyEquicontinuous {P : Measure 𝒳}
    [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ} (hf : ChangingClassBracketing P f)
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) X atTop := by
  obtain ⟨F, hFm, hfF, hF2, hLind⟩ := hf.exists_envelope
  have hX' : ∀ n x t, X n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P) := fun n x t => by
    rw [hX, sum_changingClassArray_sub]
  have hf2 : ∀ n t, MemLp (f n t) 2 P := fun n t =>
    memLp_two_of_abs_le_envelope (W := fun y t => f n t y) (fun t => hf.measurable n t)
      (hF2 n) (fun y t => hfF n t y) t
  have hG2 : ∀ n (_ : Fin n), MemLp (fun y => (Real.sqrt n)⁻¹ * F n y) 2 P :=
    fun n _ => (hF2 n).const_mul _
  refine asymptoticallyEquicontinuous_of_bracketing_of_tendsto (𝒳 := fun _ => 𝒳)
    (m := fun n => n) (P := fun _ _ => P) (Z := changingClassArray f)
    (fun n i t => (hf.measurable n t).const_mul _)
    (Eventually.of_forall fun n i t => ((hf2 n t).const_mul _).integrable one_le_two) hX'
    (fun n _ y => (Real.sqrt n)⁻¹ * F n y) (fun n _ => (hFm n).const_mul _)
    (Eventually.of_forall fun n i => (hG2 n i).integrable one_le_two) (fun n i y t => ?_)
    (fun η hη => tendsto_sum_lintegral_indicator_of_sq (𝒳 := fun _ => 𝒳) (m := fun n => n)
      (P := fun _ _ => P) (fun n _ => (hFm n).const_mul _) hG2 (fun η' hη' => ?_) hη)
    (fun δ hδa hδp hδ0 => ?_) (fun δ hδa hδp hδ0 => ?_)
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · refine (hLind η' hη').congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_indicator_changingClassArray P F hn η').symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hf.L2 δ hδa hδp hδ0) (fun _ => zero_le) fun n => ?_
    refine iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ => ?_
    exact sum_lintegral_sq_changingClassArray_le P f n s t
      ((hf2 n s).sub (hf2 n t)).integrable_sq
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hf.bracketing δ hδa hδp hδ0) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact l2BracketingIntegral_arrayClass_changingClassArray_le hn P f _

end Equicontinuity

/-! ### Bracketing integrals of scaled classes -/

section BracketingFacts

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Bracketing integral of a scaled class**: for `a, c > 0` with `c / a = δ`,
`J̃_[](γ, a 𝓖, L₂(P)) ≤ c ∫₀^{γ/c} √(1 + log N_[](v δ, 𝓖, L₂(P))) dv`. -/
theorem l2BracketingIntegral_smul_image_le (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ)) {a c δ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hac : c / a = δ) (γ : ℝ) :
    l2BracketingIntegral P γ ((fun g => a • g) '' 𝓖) ≤
      ENNReal.ofReal c * ∫⁻ v in Ioc 0 (γ / c),
        entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (v * δ)) 𝓖) := by
  set g : ℝ → ℝ≥0∞ := fun ε => entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (ε / a)) 𝓖)
  have h1 : l2BracketingIntegral P γ ((fun g => a • g) '' 𝓖) ≤
      ∫⁻ ε in Ioc 0 (c * (γ / c)), g ε := by
    rw [mul_div_cancel₀ γ hc.ne']
    unfold l2BracketingIntegral bracketingIntegral
    refine setLIntegral_mono' measurableSet_Ioc fun ε _ => entropyIntegrand_mono ?_
    refine l2BracketingNumber_smul_image_le P ha (le_of_eq ?_) 𝓖
    rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ ε ha.ne']
  refine h1.trans (le_of_eq ?_)
  rw [setLIntegral_Ioc_mul g hc]
  congr 1
  refine lintegral_congr fun v => ?_
  simp only [g]
  rw [show c * v / a = v * δ by rw [← hac]; ring]

end BracketingFacts

end EmpiricalProcess

namespace EmpiricalProcess.MEstimators

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The classes `𝓜_δ` and the bracketing condition (3.2.9) -/

section Condition

omit [MeasurableSpace 𝒳] [InnerProductSpace ℝ E] in
/-- The class `𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` (van der Vaart and Wellner (2023), p. 398,
before Corollary 3.2.6). -/
def critDiffClass (m : E → 𝒳 → ℝ) (θ0 : E) (δ : ℝ) : Set (𝒳 → ℝ) :=
  (fun θ z => m θ z - m θ0 z) '' {θ | ‖θ - θ0‖ < δ}

omit [InnerProductSpace ℝ E] in
/-- The integrand `u ↦ sup_{0<δ<δ₀} √(1 + log N_[](u δ, 𝓜_δ, L₂(P)))` of the bracketing
condition (3.2.9) (p. 400), with the radius normalized by `δ`. -/
noncomputable def localBracketingIntegrand (P : Measure 𝒳) (m : E → 𝒳 → ℝ) (θ0 : E)
    (δ0 u : ℝ) : ℝ≥0∞ :=
  ⨆ δ ∈ Ioo 0 δ0,
    entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (u * δ)) (critDiffClass m θ0 δ))

omit [InnerProductSpace ℝ E] in
/-- **The bracketing condition (3.2.9)** (p. 400), in the form
`∫₀¹ sup_{0<δ<δ₀} √(1 + log N_[](u δ, 𝓜_δ, L₂(P))) du < ∞`. The book normalizes the radius by
`‖M_δ‖_{P,2}` (`≤ δ` in the book) instead of `δ`, so its condition implies this one
(`uniformLocalBracketing_of_normalized`). -/
def UniformLocalBracketing (P : Measure 𝒳) (m : E → 𝒳 → ℝ) (θ0 : E) (δ0 : ℝ) : Prop :=
  ∫⁻ u in Ioc 0 1, localBracketingIntegrand P m θ0 δ0 u ≠ ⊤

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure P] in
theorem entropyIntegrand_le_localBracketingIntegrand (m : E → 𝒳 → ℝ) (θ0 : E) {δ0 δ : ℝ}
    (hδ : 0 < δ) (hδ0 : δ < δ0) (u : ℝ) :
    entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (u * δ)) (critDiffClass m θ0 δ)) ≤
      localBracketingIntegrand P m θ0 δ0 u :=
  le_iSup₂_of_le (f := fun δ (_ : δ ∈ Ioo 0 δ0) =>
    entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (u * δ)) (critDiffClass m θ0 δ)))
    δ ⟨hδ, hδ0⟩ le_rfl

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure P] in
theorem UniformLocalBracketing.mono {m : E → 𝒳 → ℝ} {θ0 : E} {δ0 δ0' : ℝ}
    (h : UniformLocalBracketing P m θ0 δ0) (hle : δ0' ≤ δ0) :
    UniformLocalBracketing P m θ0 δ0' :=
  ne_top_of_le_ne_top h (lintegral_mono fun u => iSup₂_le fun _ hδ =>
    entropyIntegrand_le_localBracketingIntegrand m θ0 hδ.1 (hδ.2.trans_le hle) u)

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure P] in
/-- **The book's (3.2.9) implies `UniformLocalBracketing`** (p. 400): if `‖M_δ‖_{P,2} ≤ δ` (the
book's `P*M_δ² ≤ δ²`) and
`∫₀¹ sup_{0<δ<δ₀} √(1 + log N_[](u ‖M_δ‖_{P,2}, 𝓜_δ, L₂(P))) du < ∞`, then (3.2.9) holds in the
form of `UniformLocalBracketing`. The bound `‖M_δ‖_{P,2} ≤ δ` (that is, `A ≤ 1` in the
hypothesis `‖M_δ‖_{P,2} ≤ A δ` of the theorems below) is what makes the radius `u ‖M_δ‖_{P,2}`
at most `u δ`. The book's integrand is `√log N` over `(0, ∞)`; on `(0, 1]` it differs from
`√(1 + log N)` by at most `1` (not formalized), and the restriction to `(0, 1]` only weakens the
condition. -/
theorem uniformLocalBracketing_of_normalized (m : E → 𝒳 → ℝ) (θ0 : E) {δ0 : ℝ}
    (M : ℝ → 𝒳 → ℝ) (hML2 : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal δ)
    (h : ∫⁻ u in Ioc 0 1, ⨆ δ ∈ Ioo 0 δ0, entropyIntegrand (l2BracketingNumber P
      (ENNReal.ofReal u * eLpNorm (M δ) 2 P) (critDiffClass m θ0 δ)) ≠ ⊤) :
    UniformLocalBracketing P m θ0 δ0 := by
  refine ne_top_of_le_ne_top h (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_)
  refine iSup₂_mono fun δ hδ => entropyIntegrand_mono (bracketingNumber_antitone_radius ?_)
  rw [ENNReal.ofReal_mul hu.1.le]
  exact mul_le_mul_right (hML2 δ hδ.1 hδ.2) _

end Condition

/-! ### (a) Asymptotic equicontinuity of the localized processes -/

section Equicontinuity

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] in
/-- Square integrability of `m_θ − m_θ₀` near `θ₀` from square-integrable envelopes. -/
theorem memLp_sub_of_envelope_lt (m : E → 𝒳 → ℝ) (θ0 : E) (hm : ∀ θ, Measurable (m θ))
    {δ0 : ℝ} (hδ0 : 0 < δ0) (M : ℝ → 𝒳 → ℝ) (hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (θ : E) (hθ : ‖θ - θ0‖ < δ0 / 2) : MemLp (fun x => m θ x - m θ0 x) 2 P :=
  (hM2 (δ0 / 2) (half_pos hδ0) (half_lt_self hδ0)).of_le
    ((hm θ).sub (hm θ0)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hmM _ (half_pos hδ0) (half_lt_self hδ0) θ hθ x).trans (le_abs_self _))

/-- **(a): asymptotic equicontinuity of the localized processes from (3.2.9)** (van der Vaart
and Wellner (2023), proof of Theorem 3.2.22, p. 412: "can be shown to be asymptotically tight by
application of Theorem … 2.11.25"). Let `X₁, X₂, …` be i.i.d. `P`, `m_θ` measurable, and let
`M_δ` (`0 < δ < δ₀`) be measurable envelopes of `𝓜_δ = {m_θ − m_θ₀ : ‖θ − θ₀‖ < δ}` with
`M_δ ∈ L₂(P)` and `P M_δ² 1{M_δ > η} = o(δ²)` for every `η > 0`. Assume the bracketing
condition (3.2.9) (`UniformLocalBracketing`) and the first display of Theorem 3.2.22 in the
`ε`-`δ` form `hdisp`. Then for every `K` the processes `h ↦ 𝔾ₙ √n(m_{θ₀+h/√n} − m_θ₀)` on
`{‖h‖ ≤ K}` are asymptotically uniformly equicontinuous in probability.

Compared with the book: `P*M_δ² ≤ δ²` is not needed here; (3.2.9) is normalized by `δ` (weaker
than the book's normalization by `‖M_δ‖_{P,2} ≤ δ`); the outer expectations are integrals of
measurable envelopes. Proof: Theorem 2.11.25, equicontinuity part
(`ChangingClassBracketing.asymptoticallyEquicontinuous`), for the classes
`𝓕ₙ = {√n(m_{θ₀+h/√n} − m_θ₀) : ‖h‖ ≤ K} ⊆ √n 𝓜_{K'/√n}` (`K' = max K 0 + 1`) with envelopes
`√n M_{K'/√n}`, for the large `n` with `K'/√n < δ₀` (the classes are replaced by `0` for the
finitely many other `n`): the Lindeberg condition is `n P M_δ² 1{M_δ > η} = K'² o(1)` at
`δ = K'/√n`; the `L₂` condition is the first display at `δ = n^{-1/2}`; and the change of
variables `ε = K' v` gives `J_[](γ, 𝓕ₙ, L₂(P)) ≤ K' ∫₀^{γ/K'} sup_δ √(1 + log N_[](v δ, 𝓜_δ)) dv`,
which tends to `0` as `γ ↓ 0` by (3.2.9). -/
theorem asymptoticallyEquicontinuous_localDiff_of_bracketing (m : E → 𝒳 → ℝ) (θ0 : E)
    (hm : ∀ θ, Measurable (m θ)) {δ0 : ℝ} (hδ0 : 0 < δ0) (M : ℝ → 𝒳 → ℝ)
    (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2)
    (K : ℝ) (X : ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ n y (h : Metric.closedBall (0 : E) K), X n y h = empProc P (localDiff m θ0 n h) y) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) X atTop := by
  classical
  set K' : ℝ := max K 0 + 1 with hK'def
  have hK' : 0 < K' := by positivity
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  set δn : ℕ → ℝ := fun n => K' / Real.sqrt n with hδndef
  have hδn0 : Tendsto δn atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  set c : ℕ → Prop := fun n => 1 ≤ n ∧ δn n < δ0 with hcdef
  have hc : ∀ᶠ n in atTop, c n :=
    (eventually_ge_atTop 1).and (hδn0.eventually (gt_mem_nhds hδ0))
  have hsn : ∀ n, c n → 0 < Real.sqrt n := fun n hn =>
    Real.sqrt_pos.2 (by exact_mod_cast hn.1)
  have hδnpos : ∀ n, c n → 0 < δn n := fun n hn => div_pos hK' (hsn n hn)
  have hδnW : Tendsto δn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδn0, hc.mono fun n hn => hδnpos n hn⟩
  have hball : ∀ n, c n → ∀ t : Metric.closedBall (0 : E) K,
      ‖(θ0 + (Real.sqrt n)⁻¹ • (t : E)) - θ0‖ < δn n := by
    intro n hn t
    have ht : ‖(t : E)‖ ≤ K := mem_closedBall_zero_iff.1 t.2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hsn n hn),
      inv_mul_lt_iff₀ (hsn n hn), hδndef, mul_div_cancel₀ _ (hsn n hn).ne']
    linarith [le_max_left K 0]
  -- the modified classes and envelopes
  set f : ℕ → Metric.closedBall (0 : E) K → 𝒳 → ℝ :=
    fun n t => if c n then localDiff m θ0 n t else 0 with hfdef
  set F : ℕ → 𝒳 → ℝ := fun n => if c n then fun z => Real.sqrt n * M (δn n) z else 0
    with hFdef
  have hcb : ChangingClassBracketing P f := by
    refine ⟨fun n t => ?_, ⟨F, fun n => ?_, fun n t z => ?_, fun n => ?_, fun η hη => ?_⟩,
      fun δ hδa hδp hδ0' => ?_, fun δ hδa hδp hδ0' => ?_⟩
    · by_cases hn : c n
      · simp only [hfdef, hn, ↓reduceIte]
        exact measurable_const.mul ((hm _).sub (hm _))
      · simp only [hfdef, hn, ↓reduceIte]
        exact measurable_const
    · by_cases hn : c n
      · simp only [hFdef, hn, ↓reduceIte]
        exact measurable_const.mul (hMm _ (hδnpos n hn) hn.2)
      · simp only [hFdef, hn, ↓reduceIte]
        exact measurable_const
    · by_cases hn : c n
      · simp only [hfdef, hFdef, hn, ↓reduceIte, localDiff]
        rw [abs_mul, abs_of_pos (hsn n hn)]
        exact mul_le_mul_of_nonneg_left (hmM _ (hδnpos n hn) hn.2 _ (hball n hn t) z)
          (hsn n hn).le
      · simp [hfdef, hFdef, hn, ↓reduceIte]
    · by_cases hn : c n
      · simp only [hFdef, hn, ↓reduceIte]
        exact (hM2 _ (hδnpos n hn) hn.2).const_mul _
      · simp only [hFdef, hn, ↓reduceIte]
        exact MemLp.zero
    · -- the Lindeberg condition
      have hL := ((hMLind η hη).comp hδnW).const_mul (K' ^ 2)
      rw [mul_zero] at hL
      refine hL.congr' ?_
      filter_upwards [hc] with n hn
      have hs0 := hsn n hn
      have hpt : ∀ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) =
          (n : ℝ) * {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M (δn n) z) := by
        intro z
        simp only [hFdef, hn, ↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases h : η < M (δn n) z
        · have h' : η * Real.sqrt n < Real.sqrt n * M (δn n) z := by nlinarith
          simp only [h, h', ↓reduceIte]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · have h' : ¬ η * Real.sqrt n < Real.sqrt n * M (δn n) z := fun h'' =>
            h (by nlinarith)
          simp only [h, h', ↓reduceIte, mul_zero]
      simp_rw [hpt]
      rw [integral_const_mul]
      simp only [Function.comp_apply, hδndef]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
      field_simp
    · -- the `L₂` condition (the first display of Theorem 3.2.22)
      refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
      obtain ⟨γ, -, hγ, hγe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
      have hγpos : 0 < γ := ENNReal.ofReal_pos.1 hγ
      obtain ⟨ε, hε, δ1, hδ1, hd⟩ := hdisp K γ hγpos
      have hδ' : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
        simpa using (NNReal.tendsto_coe.2 hδ0')
      have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hs
      filter_upwards [hc, hδ'.eventually (gt_mem_nhds hε),
        hinv.eventually (gt_mem_nhds hδ1)] with n hn hδn hinvn
      refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => le_trans ?_ hγe.le
      refine ENNReal.ofReal_le_ofReal ?_
      have hs0 := hsn n hn
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have heq : ∀ z, (f n s z - f n t z) ^ 2 = (n : ℝ) *
          (m (θ0 + (Real.sqrt n)⁻¹ • (s : E)) z - m (θ0 + (Real.sqrt n)⁻¹ • (t : E)) z) ^ 2 := by
        intro z
        simp only [hfdef, hn, ↓reduceIte, localDiff]
        linear_combination
          (m (θ0 + (Real.sqrt n)⁻¹ • (s : E)) z - m (θ0 + (Real.sqrt n)⁻¹ • (t : E)) z) ^ 2 * hsq
      simp_rw [heq]
      rw [integral_const_mul]
      have hst' : ‖(s : E) - (t : E)‖ < ε := by
        rw [← dist_eq_norm, ← Subtype.dist_eq]
        exact hst.trans hδn
      have hb := hd (Real.sqrt n)⁻¹ (inv_pos.2 hs0) hinvn s t
        (mem_closedBall_zero_iff.1 s.2) (mem_closedBall_zero_iff.1 t.2) hst'
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
      calc (n : ℝ) * ∫ z, (m (θ0 + (Real.sqrt n)⁻¹ • (s : E)) z -
            m (θ0 + (Real.sqrt n)⁻¹ • (t : E)) z) ^ 2 ∂P ≤ n * (γ * (Real.sqrt n)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hb hn0.le
        _ = γ := by rw [inv_pow, hsq]; field_simp
    · -- the bracketing condition
      set H := localBracketingIntegrand P m θ0 δ0 with hHdef
      have hJ0 := tendsto_setLIntegral_Ioc_zero (φ := H) hbr
      have hδK : Tendsto (fun n => (δ n : ℝ) / K') atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · simpa using (NNReal.tendsto_coe.2 hδ0').div_const K'
        · exact div_pos (by exact_mod_cast hδp n) hK'
      have hup := ENNReal.Tendsto.const_mul (hJ0.comp hδK) (Or.inr ENNReal.ofReal_ne_top)
        (a := ENNReal.ofReal K')
      rw [mul_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hc] with n hn
      have hsub : range (f n) ⊆ (fun g => Real.sqrt n • g) '' critDiffClass m θ0 (δn n) := by
        rintro _ ⟨t, rfl⟩
        refine ⟨fun z => m (θ0 + (Real.sqrt n)⁻¹ • (t : E)) z - m θ0 z,
          ⟨_, hball n hn t, rfl⟩, ?_⟩
        funext z
        simp [hfdef, hn, ↓reduceIte, localDiff]
      calc l2BracketingIntegral P (δ n) (range (f n))
          ≤ l2BracketingIntegral P (δ n)
              ((fun g => Real.sqrt n • g) '' critDiffClass m θ0 (δn n)) :=
            bracketingIntegral_mono_set hsub
        _ ≤ ENNReal.ofReal K' * ∫⁻ v in Ioc 0 ((δ n : ℝ) / K'), entropyIntegrand
              (l2BracketingNumber P (ENNReal.ofReal (v * δn n)) (critDiffClass m θ0 (δn n))) :=
            l2BracketingIntegral_smul_image_le P _ (hsn n hn) hK' rfl _
        _ ≤ ENNReal.ofReal K' * ∫⁻ v in Ioc 0 ((δ n : ℝ) / K'), H v :=
            mul_le_mul_right (lintegral_mono fun v =>
              entropyIntegrand_le_localBracketingIntegrand m θ0 (hδnpos n hn) hn.2 v) _
  -- the processes
  set X' : ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K) :=
    fun n y => if c n then X n y else 0 with hX'def
  have hae := hcb.asymptoticallyEquicontinuous (X := X') fun n y t => by
    by_cases hn : c n
    · simp only [hX'def, hn, ↓reduceIte, hX, hfdef, empProc]
    · simp [hX'def, hn, ↓reduceIte, hfdef]
  refine hae.congr_eventually ?_
  filter_upwards [hc] with n hn
  funext y
  simp only [hX'def, hn, ↓reduceIte]

end Equicontinuity

/-! ### (b) The modulus of continuity and the `√n`-rate -/

section Rate

omit [InnerProductSpace ℝ E] in
/-- **The modulus bound before (3.2.7)** (van der Vaart and Wellner (2023), p. 399:
`E*‖𝔾ₙ‖_{𝓜_δ} ≲ J_[](1, 𝓜_δ, L₂(P)) (P*M_δ²)^{1/2}`, by Theorem 2.14.16), under (3.2.9): if
`G` is a measurable envelope of `𝓜_δ` with `‖G‖_{P,2} ≤ A δ` (`0 < δ < δ₀`), then
`E*‖𝔾ₙ‖_{𝓜_δ} ≤ 195 max(A, 1) B δ` with `B = ∫₀¹ sup_{δ'<δ₀} √(1 + log N_[](u δ', 𝓜_δ')) du`.
So the modulus `φ(δ) = δ` of Corollary 3.2.6 holds with a constant independent of `n` and `δ`.
Proof: the third inequality of Theorem 2.14.16
(`outerLIntegral_empProcSup_le_l2Bracketing_envelope_one`) at radius `max(A, 1) δ` and the
change of variables `ε = max(A, 1) δ u`. -/
theorem outerLIntegral_empProcSup_critDiffClass_le (m : E → 𝒳 → ℝ) (θ0 : E)
    (hm : ∀ θ, Measurable (m θ)) {δ0 : ℝ} (hbr : UniformLocalBracketing P m θ0 δ0) {A δ : ℝ}
    (hδ : 0 < δ) (hδ0 : δ < δ0) {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hmG : ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ G x)
    (hG2 : eLpNorm G 2 P ≤ ENNReal.ofReal (A * δ)) {n : ℕ} (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (critDiffClass m θ0 δ)) ≤
      ENNReal.ofReal (195 * max A 1 *
        (∫⁻ u in Ioc 0 1, localBracketingIntegrand P m θ0 δ0 u).toReal * δ) := by
  set A' := max A 1 with hA'def
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hAδ : 0 < A' * δ := by positivity
  set B := ∫⁻ u in Ioc 0 1, localBracketingIntegrand P m θ0 δ0 u with hBdef
  have hBt : B ≠ ⊤ := hbr
  have h1 := outerLIntegral_empProcSup_le_l2Bracketing_envelope_one P (critDiffClass m θ0 δ)
    hGm hn hAδ
    (hG2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)))
    (by rintro _ ⟨θ, hθ, rfl⟩; exact ⟨(hm θ).sub (hm θ0), hmG θ hθ⟩)
  have h2 : l2BracketingIntegral P (A' * δ) (critDiffClass m θ0 δ) ≤
      ENNReal.ofReal (A' * δ) * B := by
    unfold l2BracketingIntegral bracketingIntegral
    have hcv := setLIntegral_Ioc_mul (fun ε => entropyIntegrand (bracketingNumber
      (L2Admissible P) (l2BracketSize P) (ENNReal.ofReal ε) (critDiffClass m θ0 δ))) hAδ 1
    rw [mul_one] at hcv
    rw [hcv]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu => ?_) _
    refine le_trans (entropyIntegrand_mono (bracketingNumber_antitone_radius
      (ENNReal.ofReal_le_ofReal ?_))) (entropyIntegrand_le_localBracketingIntegrand m θ0 hδ hδ0 u)
    have hu0 : 0 ≤ u := hu.1.le
    nlinarith [mul_nonneg hu0 hδ.le]
  calc _ ≤ 195 * l2BracketingIntegral P (A' * δ) (critDiffClass m θ0 δ) := h1
    _ ≤ 195 * (ENNReal.ofReal (A' * δ) * B) := mul_le_mul_right h2 _
    _ = ENNReal.ofReal (195 * A' * B.toReal * δ) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hBt]
        rw [← ENNReal.ofReal_mul hAδ.le, ← ENNReal.ofReal_ofNat 195,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **(b): the `√n`-rate from (3.2.9)** (van der Vaart and Wellner (2023), p. 412: "the rate of
convergence of `θ̂ₙ` is `√n` by Theorem 3.2.5"; p. 399: the modulus bound and (3.2.7)). Let
`X₁, …, Xₙ` be i.i.d. `P`, `m_θ` measurable and `P`-integrable, with measurable envelopes `M_δ`
of `𝓜_δ` satisfying `‖M_δ‖_{P,2} ≤ A δ` (`0 < δ < δ₀`; the book: `P*M_δ² ≤ δ²`), the bracketing
condition (3.2.9) (`UniformLocalBracketing`), and the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` with `h'Vh ≤ −c‖h‖²`. If
`ℙₙ m_θ̂ₙ ≥ ℙₙ m_θ₀ − O_P(n⁻¹)` and `θ̂ₙ → θ₀` in outer probability, then
`√n ‖θ̂ₙ − θ₀‖ = O*_P(1)`.

Proof: Corollary 3.2.6 (`boundedOuterProb_rate_mul_dist_iid`) with `φ(δ) = δ`, `α = 1`,
`rₙ = √n` (so `rₙ² φ(1/rₙ) = √n`, the book's (3.2.7)), the modulus bound
`outerLIntegral_empProcSup_critDiffClass_le`, and `P(m_θ − m_θ₀) ≤ −(c/4)‖θ − θ₀‖²` near `θ₀`
from the expansion. The symmetry of `V` and the nonsingularity are not used. -/
theorem boundedOuterProb_sqrt_mul_of_bracketing (m : E → 𝒳 → ℝ) (θ0 : E)
    (hint : ∀ θ, Integrable (m θ) P) (hm : ∀ θ, Measurable (m θ)) {δ0 A : ℝ} (hδ0 : 0 < δ0)
    (M : ℝ → 𝒳 → ℝ) (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hML2 : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (A * δ))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (V : E →L[ℝ] E) {c : ℝ} (hc : 0 < c) (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E)
    (hnear : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      max 0 ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i))))
    (hcons : TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => ‖θh n y - θ0‖) :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θh n y - θ0‖ := by
  obtain ⟨δT, hδT, hT⟩ := hTaylor (c / 4) (by positivity)
  set η := min δT δ0 with hηdef
  have hη0 : 0 < η := lt_min hδT hδ0
  set r : ℕ → ℝ := fun n => Real.sqrt (max (n : ℝ) 1) with hrdef
  have hr : ∀ n, 0 < r n := fun n =>
    Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hreq : ∀ n : ℕ, 1 ≤ n → r n = Real.sqrt n := fun n hn => by
    simp only [hrdef, max_eq_left (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  set C := 195 * max A 1 * (∫⁻ u in Ioc 0 1, localBracketingIntegrand P m θ0 δ0 u).toReal
    with hCdef
  have hC : 0 ≤ C := by positivity
  have hM : ∀ θ, ‖θ - θ0‖ < η →
      ∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P ≤ -(c / 4) * ‖θ - θ0‖ ^ 2 := by
    intro θ hθ
    have h1 := hT (θ - θ0) (hθ.trans_le (min_le_left _ _))
    have e : θ0 + (θ - θ0) = θ := by abel
    rw [e] at h1
    have h2 := hVneg (θ - θ0)
    have h3 := le_abs_self (∫ x, m θ x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V (θ - θ0), θ - θ0⟫)
    nlinarith
  have hmod : ∀ n, 1 ≤ n → ∀ δ, 0 < δ → δ < η →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun ω => empProcSup P
        ((fun θ z => m θ z - m θ0 z) '' {θ | ‖θ - θ0‖ < δ}) ω) ≤
        ENNReal.ofReal (C * δ) := by
    intro n hn δ hδ hδη
    have hδ0' : δ < δ0 := hδη.trans_le (min_le_right _ _)
    exact outerLIntegral_empProcSup_critDiffClass_le m θ0 hm hbr hδ hδ0' (hMm δ hδ hδ0')
      (hmM δ hδ hδ0') (hML2 δ hδ hδ0') hn
  have hφ : ∀ δ δ' : ℝ, 0 < δ → δ ≤ δ' → δ' / δ' ^ (1 : ℝ) ≤ δ / δ ^ (1 : ℝ) := by
    intro δ δ' hδ hδδ'
    rw [Real.rpow_one, Real.rpow_one, div_self hδ.ne', div_self (hδ.trans_le hδδ').ne']
  have hrate : ∀ n, 1 ≤ n → r n ^ 2 * (1 / r n) ≤ Real.sqrt n := by
    intro n hn
    rw [hreq n hn, sq, mul_assoc, mul_one_div_cancel
      (Real.sqrt_pos.2 (by exact_mod_cast hn : (0 : ℝ) < n)).ne', mul_one]
  have hnear' : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      max 0 (r n ^ 2 * ((n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i))) := by
    refine hnear.congr_eventually ?_
    filter_upwards [eventually_ge_atTop 1] with n hn y
    rw [hreq n hn, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := boundedOuterProb_rate_mul_dist_iid (fun n => Measure.pi fun _ : Fin n => P) P
    (fun _ y => y) m hint θ0 (fun θ => ‖θ - θ0‖) (fun θ => norm_nonneg _) θh r hr
    (fun δ => δ) (α := 1) (c := c / 4) (C := C) (η := η) (by norm_num) (by positivity) hC hη0
    hM hmod hφ hrate hnear' hcons
  refine h.congr_eventually ?_
  filter_upwards [eventually_ge_atTop 1] with n hn y
  rw [hreq n hn]

omit [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Near-maximization `ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)` with `θ₀ ∈ Θ` gives
`ℙₙ m_θ̂ₙ ≥ ℙₙ m_θ₀ − O_P(n⁻¹)`, the hypothesis of Corollary 3.2.6 (p. 399). -/
theorem boundedOuterProb_max_zero_of_nearMax {Θ : Set E} {θ0 : E} (h0 : θ0 ∈ Θ)
    (m : E → 𝒳 → ℝ) (θh : ∀ n, (Fin n → 𝒳) → E)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      max 0 ((n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i))) := by
  intro ε hε
  refine ⟨1, ?_⟩
  filter_upwards [eventually_le_ofReal_of_tendsto (hnear 1 one_pos) hε,
    eventually_ge_atTop 1] with n hn hn1
  refine le_trans (measure_mono fun y hy => ?_) hn
  simp only [mem_ofPred_eq] at hy ⊢
  refine ⟨θ0, h0, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [abs_of_nonneg (le_max_left _ _), lt_max_iff] at hy
  rcases hy with hy | hy
  · linarith
  · have : 1 / (n : ℝ) < (n : ℝ)⁻¹ * ∑ i, m θ0 (y i) - (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) := by
      rw [div_lt_iff₀ hn0]
      linarith
    linarith

end Rate

/-! ### Theorem 3.2.22 and Corollary 3.2.24 under (3.2.9) -/

section Theorem3222

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]

/-- **Theorem 3.2.22, (3.2.21), under the bracketing condition (3.2.9)** (van der Vaart and
Wellner (2023), pp. 411–412). Let `X₁, …, Xₙ` be i.i.d. `P`, `E` finite-dimensional with
orthonormal basis `b`, `m_θ` measurable, and let `M_δ` (`0 < δ < δ₀`) be measurable envelopes
of `𝓜_δ` with `M_δ ∈ L₂(P)` and `P M_δ² 1{M_δ > η} = o(δ²)`. Assume (3.2.9)
(`UniformLocalBracketing`), the first display of Theorem 3.2.22 (`hdisp`), and the second
display along `δ = n^{-1/2}` for a linear zero-mean Gaussian `G` with covariance operator `Σ`
(`hcov`). Then (3.2.21) holds with `(ṁ_{n,θ₀})ᵢ = √n(m_{θ₀+bᵢ/√n} − m_θ₀)` for every
`θ̃ₙ = θ₀ + O*_P(n^{-1/2})`. `P*M_δ² ≤ δ²` is not needed for this assertion. Proof:
`tendstoZero_localRem` with the equicontinuity from
`asymptoticallyEquicontinuous_localDiff_of_bracketing`. -/
theorem tendstoZero_localRem_of_bracketing (m : E → 𝒳 → ℝ) (θ0 : E)
    (b : OrthonormalBasis ι ℝ E) (hm : ∀ θ, Measurable (m θ)) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (M : ℝ → 𝒳 → ℝ) (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (θt : ∀ n, (Fin n → 𝒳) → E)
    (hθt : BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => Real.sqrt n * ‖θt n y - θ0‖) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      empProc P (fun x => Real.sqrt n * (m (θt n y) x - m θ0 x)) y -
        ⟪Real.sqrt n • (θt n y - θ0), localScore P m θ0 b y⟫ :=
  tendstoZero_localRem m θ0 b (half_pos hδ0) (memLp_sub_of_envelope_lt m θ0 hm hδ0 M hM2 hmM)
    S hcov X hX (fun K => asymptoticallyEquicontinuous_localDiff_of_bracketing m θ0 hm hδ0 M
      hMm hM2 hmM hMLind hbr hdisp K (X K) (hX K)) θt hθt

/-- **Theorem 3.2.22, second assertion, under the bracketing condition (3.2.9)** (van der Vaart
and Wellner (2023), pp. 411–412). Under the hypotheses of `tendstoZero_localRem_of_bracketing`,
with moreover `m_θ ∈ L₁(P)`, `‖M_δ‖_{P,2} ≤ A δ` for `0 < δ < δ₀` (the book: `P*M_δ² ≤ δ²`;
it makes `M_δ ∈ L₂(P)` automatic), `Θ`
a neighbourhood of `θ₀`, and the two-term expansion `P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)`
(`V` symmetric, `h'Vh ≤ −c‖h‖²`, right inverse `V⁻¹`): every `θ̂ₙ ∈ Θ` with `θ̂ₙ = θ₀ + o*_P(1)`
and `ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)` satisfies `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ_{n,θ₀} + o*_P(1)`.

Unlike `tendstoZero_sqrt_mul_sub_add_localScore`, neither the `√n`-rate nor the asymptotic
equicontinuity is assumed: the rate comes from Theorem 3.2.5 through
`boundedOuterProb_sqrt_mul_of_bracketing`, the equicontinuity from Theorem 2.11.25 through
`asymptoticallyEquicontinuous_localDiff_of_bracketing`, as in the book's proof (p. 412). -/
theorem tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing (Θ : Set E) (θ0 : E)
    (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P)
    (hm : ∀ θ, Measurable (m θ)) (b : OrthonormalBasis ι ℝ E) {δ0 A : ℝ} (hδ0 : 0 < δ0)
    (M : ℝ → 𝒳 → ℝ) (hMm : ∀ δ, 0 < δ → δ < δ0 → Measurable (M δ))
    (hmM : ∀ δ, 0 < δ → δ < δ0 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hML2 : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (A * δ))
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      ‖Real.sqrt n • (θh n y - θ0) + Vinv (localScore P m θ0 b y)‖ :=
  have hM2 : ∀ δ, 0 < δ → δ < δ0 → MemLp (M δ) 2 P := fun δ hδ hδ0' =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hML2 δ hδ hδ0') ENNReal.ofReal_lt_top)
  tendstoZero_sqrt_mul_sub_add_localScore Θ θ0 hΘ m hint b (half_pos hδ0)
    (memLp_sub_of_envelope_lt m θ0 hm hδ0 M hM2 hmM) S hcov X hX
    (fun K => asymptoticallyEquicontinuous_localDiff_of_bracketing m θ0 hm hδ0 M hMm hM2 hmM
      hMLind hbr hdisp K (X K) (hX K)) V hV hc hVneg Vinv hVinv hTaylor θh hθhΘ
    (boundedOuterProb_sqrt_mul_of_bracketing m θ0 hint hm hδ0 M hMm hmM hML2 hbr V hc hVneg
      hTaylor θh (boundedOuterProb_max_zero_of_nearMax (mem_of_mem_nhds hΘ) m θh hnear) hcons)
    hnear

/-- **Corollary 3.2.24 under the bracketing condition (3.2.9)** (van der Vaart and Wellner
(2023), p. 413). Hypotheses: `m_θ` measurable and `P`-integrable; the two-term expansion of
`P m_θ` at `θ₀` (`V` symmetric, `h'Vh ≤ −c‖h‖²`, `W` a right inverse of `V`); (3.2.23) in the
two forms `hdisp` (first display of Theorem 3.2.22) and `hcov` (second display along
`δ = n^{-1/2}`, covariance operator `Σ` of the linear Gaussian `G`); measurable envelopes
`M_δ ∈ L₂(P)` of `𝓜_δ` for `0 < δ ≤ 2` with `P M_δ² 1{M_δ > η} = o(δ²)` and
`‖M_δ‖_{P,2} ≤ A δ` for `0 < δ < δ₀`; and (3.2.9). If `θ̂ₙ ∈ Θ` (a neighbourhood of `θ₀`),
`θ̂ₙ = θ₀ + o*_P(1)` and `ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)`, then `√n(θ̂ₙ − θ₀)` converges
weakly to the image of `N(0, (E G(bⱼ)G(bₗ))ⱼₗ)` under `v ↦ −W(∑ⱼ vⱼ bⱼ)`.

Compared with `weakConv_sqrt_mul_sub`, the `√n`-rate and the asymptotic equicontinuity are
derived (from Theorem 3.2.5 and Theorem 2.11.25) instead of assumed. The envelopes for
`0 < δ ≤ 2` are those of `weakConv_localScoreCoords`; the book's (3.2.23) is used only through
its two consequences `hdisp` and `hcov`. -/
theorem weakConv_sqrt_mul_sub_of_bracketing {d : ℕ} [NeZero d] [MeasurableSpace E]
    [BorelSpace E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (hm : ∀ θ, Measurable (m θ))
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℝ → 𝒳 → ℝ)
    (hMm : ∀ δ, 0 < δ → δ ≤ 2 → Measurable (M δ))
    (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    {δ0 A : ℝ} (hδ0 : 0 < δ0)
    (hML2 : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (A * δ))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (W : E →L[ℝ] E) (hW : ∀ z, V (W z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n y => Real.sqrt n • (θh n y - θ0))
      atTop ((multivariateGaussian 0
        (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2)).map
          fun v => -W (b.repr.symm v)) := by
  set δ1 : ℝ := min δ0 2 with hδ1def
  have hδ1 : 0 < δ1 := lt_min hδ0 two_pos
  have hle2 : ∀ δ, δ < δ1 → δ ≤ 2 := fun δ hδ => (hδ.trans_le (min_le_right _ _)).le
  have hle0 : ∀ δ, δ < δ1 → δ < δ0 := fun δ hδ => hδ.trans_le (min_le_left _ _)
  exact weakConv_sqrt_mul_sub Θ θ0 hΘ m hint hm b M hM2 hmM hMLind S hcov X hX
    (fun K => asymptoticallyEquicontinuous_localDiff_of_bracketing m θ0 hm hδ1 M
      (fun δ hδ h1 => hMm δ hδ (hle2 δ h1)) (fun δ hδ h1 => hM2 δ hδ (hle2 δ h1))
      (fun δ _ h1 => hmM δ (hle2 δ h1)) hMLind (hbr.mono (min_le_left _ _)) hdisp K (X K)
      (hX K))
    V hV hc hVneg W hW hTaylor θh hθhΘ
    (boundedOuterProb_sqrt_mul_of_bracketing m θ0 hint hm hδ1 M
      (fun δ hδ h1 => hMm δ hδ (hle2 δ h1)) (fun δ _ h1 => hmM δ (hle2 δ h1))
      (fun δ hδ h1 => hML2 δ hδ (hle0 δ h1)) (hbr.mono (min_le_left _ _)) V hc hVneg hTaylor
      θh (boundedOuterProb_max_zero_of_nearMax (mem_of_mem_nhds hΘ) m θh hnear) hcons)
    hnear

/-- **Corollary 3.2.24 in the coordinates of `b`, under (3.2.9)** (p. 413): under the hypotheses
of `weakConv_sqrt_mul_sub_of_bracketing`, the coordinate vector of `√n(θ̂ₙ − θ₀)` converges
weakly to the book's `N(0, W Σ_G Wᵀ)`, with `W_{ij} = ⟪bᵢ, W bⱼ⟫` and
`(Σ_G)ⱼₗ = E G(bⱼ)G(bₗ)`. Proof: `weakConv_repr_sqrt_mul_sub` with the rate and the
equicontinuity derived as in `weakConv_sqrt_mul_sub_of_bracketing`. -/
theorem weakConv_repr_sqrt_mul_sub_of_bracketing {d : ℕ} [NeZero d] [MeasurableSpace E]
    [BorelSpace E] (Θ : Set E) (θ0 : E) (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ)
    (hint : ∀ θ, Integrable (m θ) P) (hm : ∀ θ, Measurable (m θ))
    (b : OrthonormalBasis (Fin d) ℝ E) (M : ℝ → 𝒳 → ℝ)
    (hMm : ∀ δ, 0 < δ → δ ≤ 2 → Measurable (M δ))
    (hM2 : ∀ δ, 0 < δ → δ ≤ 2 → MemLp (M δ) 2 P)
    (hmM : ∀ δ, δ ≤ 2 → ∀ θ, ‖θ - θ0‖ < δ → ∀ x, |m θ x - m θ0 x| ≤ M δ x)
    (hMLind : ∀ η : ℝ, 0 < η → Tendsto (fun δ =>
      (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) (M δ x) ∂P) / δ ^ 2) (𝓝[>] 0) (𝓝 0))
    {δ0 A : ℝ} (hδ0 : 0 < δ0)
    (hML2 : ∀ δ, 0 < δ → δ < δ0 → eLpNorm (M δ) 2 P ≤ ENNReal.ofReal (A * δ))
    (hbr : UniformLocalBracketing P m θ0 δ0)
    (hdisp : ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (W : E →L[ℝ] E) (hW : ∀ z, V (W z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (b.repr (Real.sqrt n • (θh n y - θ0)) : EuclideanSpace ℝ (Fin d))) atTop
      (multivariateGaussian 0 ((Matrix.of fun i j => ⟪b i, W (b j)⟫) *
        (Matrix.of fun j l => (⟪S (b j), b l⟫ + ⟪S (b l), b j⟫) / 2) *
          (Matrix.of fun i j => ⟪b i, W (b j)⟫)ᵀ)) := by
  set δ1 : ℝ := min δ0 2 with hδ1def
  have hδ1 : 0 < δ1 := lt_min hδ0 two_pos
  have hle2 : ∀ δ, δ < δ1 → δ ≤ 2 := fun δ hδ => (hδ.trans_le (min_le_right _ _)).le
  have hle0 : ∀ δ, δ < δ1 → δ < δ0 := fun δ hδ => hδ.trans_le (min_le_left _ _)
  exact weakConv_repr_sqrt_mul_sub Θ θ0 hΘ m hint hm b M hM2 hmM hMLind S hcov X hX
    (fun K => asymptoticallyEquicontinuous_localDiff_of_bracketing m θ0 hm hδ1 M
      (fun δ hδ h1 => hMm δ hδ (hle2 δ h1)) (fun δ hδ h1 => hM2 δ hδ (hle2 δ h1))
      (fun δ _ h1 => hmM δ (hle2 δ h1)) hMLind (hbr.mono (min_le_left _ _)) hdisp K (X K)
      (hX K))
    V hV hc hVneg W hW hTaylor θh hθhΘ
    (boundedOuterProb_sqrt_mul_of_bracketing m θ0 hint hm hδ1 M
      (fun δ hδ h1 => hMm δ hδ (hle2 δ h1)) (fun δ _ h1 => hmM δ (hle2 δ h1))
      (fun δ hδ h1 => hML2 δ hδ (hle0 δ h1)) (hbr.mono (min_le_left _ _)) V hc hVneg hTaylor
      θh (boundedOuterProb_max_zero_of_nearMax (mem_of_mem_nhds hΘ) m θh hnear) hcons)
    hnear

end Theorem3222

end EmpiricalProcess.MEstimators
