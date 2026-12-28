/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Desymmetrization
import EmpiricalProcess.Symmetrization.Measurability
import EmpiricalProcess.Donsker.Rademacher

/-!
# Multiplier inequalities and the equicontinuity transfer of the multiplier CLT

van der Vaart and Wellner (2023), §2.9: Lemma 2.9.1 (multiplier inequalities, pp. 267–268) and
the core of the proof of Theorem 2.9.2 (unconditional multiplier CLT, p. 269).

## Setting (the library's own encoding)

The data `X₁, …, Xₙ` are i.i.d. `P` on `𝒳`, and `Zᵢ(h) = h(Xᵢ)` for `h` in a class `𝓗`. This
covers the empirical process (`𝓗 = {f − Pf}`) and i.i.d. processes indexed by a countable set
`T` (take `𝒳 = ℝ^T` and `𝓗` the coordinate maps), or by any `T` whose coordinate class is
pointwise measurable; the book's i.i.d. processes with an arbitrary index set and outer
expectations are not covered. The multipliers `ξᵢ` are i.i.d. with law `Q` on `ℝ`, on their own
factor `(ℝⁿ, Qⁿ)`; Rademacher signs are paired with the data, `(Xᵢ, εᵢ) ∼ P ⊗ boolUniform`.
All expectations are `[0, ∞]`-valued and unnormalized (multiply by `n^{-1/2}` for the book's
displays): `weightedMean P 𝓗 w = E‖∑ wᵢ Zᵢ‖_𝓗`, `signedMean P 𝓗 w = E‖∑ εᵢ wᵢ Zᵢ‖_𝓗`,
`radMean P 𝓗 k = E‖∑_{i ≤ k} εᵢ Zᵢ‖_𝓗`, `envMean P 𝓗 = E‖Z₁‖_𝓗`; `E‖∑ ξᵢ Zᵢ‖_𝓗` is the
iterated integral `∫⁻ ξ, weightedMean P 𝓗 ξ ∂Qⁿ` (the book's `E_ξ E*_Z`, Lemma 1.2.7).
`lorentzNorm Q p = ∫₀^∞ Q(|ξ| > t)^{1/p} dt` is the book's `‖ξ‖_{p,1}` (p. 267).

The class `𝓗` is countable with measurable members; `IsPointwiseMeasurable.exists_countable_wSup_eq`
reduces pointwise measurable classes (Example 2.3.4) to this case, since every quantity here is
an integral of `wSup 𝓗`.

## Main results

* `lintegral_signedMean_le`: for **arbitrary** i.i.d. multipliers (no symmetry, centring or
  moments) and every `n₀`, `E‖∑ εᵢ ξᵢ Zᵢ‖ ≤ (n₀ − 1) E‖Z₁‖ E maxᵢ|ξᵢ| +
  √n ‖ξ‖_{2,1} max_{n₀ ≤ k ≤ n} E‖k^{-1/2} ∑_{i = n₀}^{k} εᵢ Zᵢ‖` (the book's form; the sum
  from `n₀` to `k` is written `radMean P 𝓗 (k − (n₀ − 1))`, by exchangeability), and
  `lintegral_signedMean_le_prefix` with the larger sums `∑_{i ≤ k}`.
* `radMean_le_add`, `radMean_mono`: subadditivity and monotonicity of the Rademacher means.
* `lintegral_enorm_mul_radMean_le`: `‖ξ‖₁ E‖∑ εᵢ Zᵢ‖ ≤ E‖∑ εᵢ ξᵢ Zᵢ‖` for integrable `ξ`.
* `multiplier_inequalities_of_symmetric`: **Lemma 2.9.1** for symmetric `ξ`, constants `1, 1, 1`.
* `multiplier_inequalities`: **Lemma 2.9.1** for centered `ξ`, constants `1/2, 2, 2`.
* `limsup_signedMean_le`, `tendsto_signedMean_iff`, `tendsto_weightedMean_iff`: the transfer of
  asymptotic equicontinuity in mean between multiplier and Rademacher processes (proof of
  Theorem 2.9.2), with `tendsto_lintegral_iSup_enorm_div_sqrt` (`E maxᵢ|ξᵢ| = o(√n)` under
  `‖ξ‖_{2,1} < ∞`).
* `radLaw_hypotheses`: Rademacher multipliers satisfy all hypotheses on `Q` (non-vacuity).

## Deviations from the book

* **Proof of the upper bound.** In place of the order statistics and Abel summation of p. 268,
  the weights are written in layer-cake form, `∑ wᵢ aᵢ = ∫₀^∞ ∑_{i : |wᵢ| > t} aᵢ dt`, and the
  exchangeability of the sample identifies `E‖∑_{i ∈ S} εᵢ Zᵢ‖` with `E‖∑_{i ≤ #S} εᵢ Zᵢ‖`. The
  weight factor is then `E ∫₀^∞ √#{i : |ξᵢ| > t} dt ≤ √n ‖ξ‖_{2,1}` exactly as in the book.
* **The first `n₀ − 1` terms.** The book bounds the `n₀ − 1` largest multipliers by the
  maximum; here, in each layer, the Rademacher sum of `k ≥ n₀` terms is split by subadditivity
  (`radMean_le_add`) into `n₀ − 1` terms, bounded by `(n₀ − 1) E‖Z₁‖`, and `k − n₀ + 1` terms.
* **Centred multipliers.** The book reduces to symmetric multipliers through `ξᵢ − ηᵢ` and the
  corrected triangle inequality of Problem 2.9.2, obtaining `2√2`. Here the pairs `(ξᵢ, Xᵢ)`
  are treated as an i.i.d. sample indexed by `{(t, x) ↦ t h(x)}`, whose members are centered, and
  the library's Lemma 2.3.1 and Lemma 2.3.6 (left inequality) give the constant `2` in place of
  `2√2`. This needs `E|ξ| < ∞`, `E ξ = 0` and `P`-integrable members (the book's `E*‖Z‖ < ∞`).
* **`E maxᵢ |ξᵢ| = o(√n)`** is derived directly from `‖ξ‖_{2,1} < ∞` by dominated
  convergence, rather than from the second moment.
* Measurability: the book allows arbitrary classes with outer expectations; here `𝓗` is
  countable (or pointwise measurable), so all expectations are ordinary integrals.

## Formalized elsewhere

* Theorem 2.9.2 (p. 269): `Symmetrization.MultiplierCLT` ("if") and
  `Symmetrization.MultiplierCLTConverse` ("only if", and the equivalence).
* Corollaries 2.9.3–2.9.4 (p. 270): `Symmetrization.MultiplierCorollaries`.
* Lemma 2.9.5 (p. 270) and the first clause of Theorem 2.9.6 (p. 271): `Bootstrap.Exchangeable`
  (`ae_tendsto_multMeanLaw`, `tendsto_measure_dBL_multCondLaw`); Lemma 2.9.5 with `E ξ² = 1`:
  `ae_tendsto_multMeanLaw_of_integral_sq_eq_one` (`Bootstrap.MultiplierAlmostSure`).
* Theorem 2.9.6, both clauses and both directions: `Bootstrap.DonskerBookMultiplier`,
  `Bootstrap.DonskerBookConverse`, `Bootstrap.DonskerBookFinite`.
* Theorem 2.9.7 (p. 273), both clauses and both directions: `Bootstrap.MultiplierAlmostSure`
  ((i) ⇒ (ii)) and `Bootstrap.MultiplierAlmostSureConverse` ((ii) ⇒ (i) and the equivalence).
* Lemma 2.9.11 (p. 275), partial: the i.i.d. and Rademacher-signed cases are in
  `Symmetrization.MultiplierConcave`; the constant `2` for dependent `ξ` and the constant `4` for
  exchangeable processes are not formalized.

## Not formalized

* Lemma 2.9.8 (p. 274, proved by isoperimetric methods) and Corollary 2.9.9 (p. 274) for general
  multipliers; a Rademacher version of Corollary 2.9.9 is `Bootstrap.RademacherLimsup`.
  Theorem 2.9.7 is proved without them, by comparison with the exchangeable bootstrap.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The quantities -/

/-- `‖∑ᵢ cᵢ δ_{yᵢ}‖_𝓗 = sup_{h ∈ 𝓗} |∑ᵢ cᵢ h(yᵢ)|` for coefficients `c` and points `y`. -/
noncomputable def wSup {ι : Type*} [Fintype ι] (𝓗 : Set (𝒳 → ℝ)) (c : ι → ℝ) (y : ι → 𝒳) :
    ℝ≥0∞ :=
  ⨆ h ∈ 𝓗, ‖∑ i, c i * h (y i)‖ₑ

/-- `E‖∑ᵢ wᵢ Zᵢ‖_𝓗` for fixed weights `w`, with `Zᵢ(h) = h(Xᵢ)` and `X₁, …, Xₙ` i.i.d. `P`. -/
noncomputable def weightedMean (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (w : Fin n → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ x, wSup 𝓗 w x ∂Measure.pi fun _ : Fin n => P

/-- `E‖∑ᵢ εᵢ wᵢ Zᵢ‖_𝓗` for fixed weights `w`, with Rademacher signs `εᵢ` independent of the
i.i.d. sample; the pairs `(Xᵢ, εᵢ)` are i.i.d. `P ⊗ boolUniform`. -/
noncomputable def signedMean (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (w : Fin n → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ z, wSup 𝓗 (fun i => w i * boolSign (z i).2) (fun i => (z i).1)
    ∂Measure.pi fun _ : Fin n => P.prod boolUniform

/-- The unnormalized Rademacher mean `E‖∑_{i ≤ k} εᵢ Zᵢ‖_𝓗`. -/
noncomputable def radMean (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) (k : ℕ) : ℝ≥0∞ :=
  signedMean P 𝓗 (fun _ : Fin k => 1)

/-- `E*‖Z₁‖_𝓗 = E sup_{h ∈ 𝓗} |h(X₁)|`. -/
noncomputable def envMean (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ h ∈ 𝓗, ‖h x‖ₑ ∂P

/-- The Lorentz quantity `‖ξ‖_{p,1} = ∫₀^∞ P(|ξ| > t)^{1/p} dt` of a law `Q` on `ℝ`, for
`p ≥ 1` (p. 267); only `p = 2` is used here. -/
noncomputable def lorentzNorm (Q : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, Q {x | t < |x|} ^ p⁻¹

/-! ### Measurability -/

section Measurability

variable {𝓗 : Set (𝒳 → ℝ)}

omit [MeasurableSpace 𝒳] in
theorem measurable_biSup_enorm {Ω : Type*} [MeasurableSpace Ω] (hc : 𝓗.Countable)
    {F : (𝒳 → ℝ) → Ω → ℝ} (hF : ∀ h ∈ 𝓗, Measurable (F h)) :
    Measurable fun ω => ⨆ h ∈ 𝓗, ‖F h ω‖ₑ :=
  Measurable.biSup _ hc fun h hh => (hF h hh).eNorm

theorem measurable_wSup {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {c : Ω → ι → ℝ} {y : Ω → ι → 𝒳}
    (hcm : ∀ i, Measurable fun ω => c ω i) (hym : ∀ i, Measurable fun ω => y ω i) :
    Measurable fun ω => wSup 𝓗 (c ω) (y ω) :=
  measurable_biSup_enorm hc fun h hh =>
    Finset.measurable_sum _ fun i _ => (hcm i).mul ((hm h hh).comp (hym i))

end Measurability

/-! ### Exchangeability and sign flips -/

section Exchange

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- Selecting the coordinates in `S` (in increasing order) maps `μⁿ` to `μ^{#S}`. -/
theorem measurePreserving_comp_orderIsoOfFin {n : ℕ} (S : Finset (Fin n)) :
    MeasurePreserving (fun (z : Fin n → α) (j : Fin S.card) => z (S.orderIsoOfFin rfl j))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) (· ∈ S)
  have h2 : MeasurePreserving
      (Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => α) (· ∈ S))
      (Measure.pi fun _ => μ) (Measure.pi fun _ : {i // i ∈ S} => μ) := by
    convert measurePreserving_fst.comp h1
  have h3 := (measurePreserving_piCongrLeft (fun _ : {i // i ∈ S} => μ)
    (S.orderIsoOfFin rfl).toEquiv).symm
  convert h3.comp h2 using 1
  funext z j
  rfl

variable {μ} in
/-- Restricting a sum to the coordinates in `S`: the mean of `‖∑_{i ∈ S} c(zᵢ) δ_{y(zᵢ)}‖_𝓗`
under `μⁿ` equals that of `‖∑_{j < #S} c(zⱼ) δ_{y(zⱼ)}‖_𝓗` under `μ^{#S}`. -/
theorem lintegral_biSup_sum_finset {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) {c : α → ℝ} {y : α → 𝒳} (hcm : Measurable c)
    (hym : Measurable y) {n : ℕ} (S : Finset (Fin n)) :
    ∫⁻ z, ⨆ h ∈ 𝓗, ‖∑ i ∈ S, c (z i) * h (y (z i))‖ₑ ∂Measure.pi (fun _ : Fin n => μ) =
      ∫⁻ z, wSup 𝓗 (fun j => c (z j)) (fun j => y (z j))
        ∂Measure.pi (fun _ : Fin S.card => μ) := by
  have hg : Measurable fun z : Fin S.card → α => wSup 𝓗 (fun j => c (z j)) (fun j => y (z j)) :=
    measurable_wSup hc hm (fun j => hcm.comp (measurable_pi_apply j))
      (fun j => hym.comp (measurable_pi_apply j))
  rw [← (measurePreserving_comp_orderIsoOfFin μ S).lintegral_comp hg]
  refine lintegral_congr fun z => ?_
  have hsum : ∀ g : Fin n → ℝ, ∑ j : Fin S.card, g (S.orderIsoOfFin rfl j) = ∑ i ∈ S, g i := by
    intro g
    rw [← Finset.sum_coe_sort S g]
    exact Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun i : S => g i)
  simp only [wSup]
  refine iSup_congr fun h => iSup_congr fun _ => ?_
  rw [hsum fun i => c (z i) * h (y (z i))]

/-- Flipping a sign is measure preserving for the uniform law on `Bool`. -/
theorem measurePreserving_xor (c : Bool) :
    MeasurePreserving (fun b => xor b c) boolUniform boolUniform := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  cases c <;> cases b <;> simp [boolUniform, Set.preimage]

theorem mul_boolSign_xor (a : ℝ) (b : Bool) :
    a * boolSign (xor b (decide (a < 0))) = |a| * boolSign b := by
  by_cases ha : a < 0
  · rw [abs_of_neg ha]
    cases b <;> simp [ha, boolSign]
  · rw [abs_of_nonneg (not_lt.1 ha)]
    cases b <;> simp [ha, boolSign]

theorem enorm_boolSign_mul (b : Bool) (a : ℝ) : ‖boolSign b * a‖ₑ = ‖a‖ₑ := by
  cases b <;> simp [boolSign]

end Exchange

/-! ### The layer-cake representation of a weighted sum -/

/-- `∑ᵢ wᵢ aᵢ = ∫₀^∞ ∑_{i : wᵢ > t} aᵢ dt` for nonnegative weights. -/
theorem sum_mul_eq_setIntegral {ι : Type*} [Fintype ι] (w a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * a i = ∫ t in Ioi (0 : ℝ), ∑ i, if t < w i then a i else 0 := by
  have hind : ∀ i, (fun t : ℝ => if t < w i then a i else 0) = (Iio (w i)).indicator
      fun _ => a i := by
    intro i
    funext t
    simp [Set.indicator, Set.mem_Iio]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hind i, integral_indicator_const _ measurableSet_Iio, Measure.real,
      Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · rw [hind i, integrable_indicator_iff measurableSet_Iio]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
      Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top

omit [MeasurableSpace 𝒳] in
/-- The pointwise layer-cake bound: for nonnegative weights `w`,
`‖∑ᵢ wᵢ sᵢ δ_{yᵢ}‖_𝓗 ≤ ∫₀^∞ ‖∑_{i : wᵢ > t} sᵢ δ_{yᵢ}‖_𝓗 dt`. -/
theorem wSup_mul_le_lintegral {ι : Type*} [Fintype ι] (𝓗 : Set (𝒳 → ℝ)) (w s : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (y : ι → 𝒳) :
    wSup 𝓗 (fun i => w i * s i) y ≤
      ∫⁻ t in Ioi 0, wSup 𝓗 (fun i => if t < w i then s i else 0) y := by
  simp only [wSup]
  refine iSup₂_le fun h hh => ?_
  have h1 := sum_mul_eq_setIntegral w (fun i => s i * h (y i)) hw
  have h2 : ∀ t : ℝ, (∑ i, if t < w i then s i * h (y i) else 0) =
      ∑ i, (if t < w i then s i else 0) * h (y i) := fun t =>
    Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h3 : ∑ i, w i * s i * h (y i) = ∑ i, w i * (s i * h (y i)) :=
    Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp only [h2] at h1
  rw [h3, h1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  exact le_iSup₂_of_le h hh le_rfl

/-- `#{i : |wᵢ| > t}`. -/
noncomputable def levelCount {ι : Type*} [Fintype ι] (w : ι → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t < |w i|).card

/-- The layer weight `∫₀^∞ √#{i : |wᵢ| > t} dt`. -/
noncomputable def layerWeight {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ENNReal.ofReal √(levelCount w t : ℝ)

theorem measurable_levelCount {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Measurable (levelCount w) := by
  have : levelCount w = fun t => ∑ i, if t < |w i| then 1 else 0 := by
    funext t
    rw [levelCount, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const

theorem levelCount_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (t : ℝ) :
    levelCount w t ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-! ### The multiplier inequality for fixed weights -/

section Fixed

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

theorem boolSign_measurable : Measurable boolSign := measurable_of_countable _

/-- Only `|wᵢ|` matters in `E‖∑ εᵢ wᵢ Zᵢ‖_𝓗`. -/
theorem signedMean_abs (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) : signedMean P 𝓗 (fun i => |w i|) = signedMean P 𝓗 w := by
  set T : (Fin n → 𝒳 × Bool) → (Fin n → 𝒳 × Bool) :=
    fun z i => ((z i).1, xor (z i).2 (decide (w i < 0))) with hT
  have hTm : MeasurePreserving T (Measure.pi fun _ : Fin n => P.prod boolUniform)
      (Measure.pi fun _ : Fin n => P.prod boolUniform) :=
    measurePreserving_pi _ _ fun i => (MeasurePreserving.id P).prod (measurePreserving_xor _)
  have hF : Measurable fun z : Fin n → 𝒳 × Bool =>
      wSup 𝓗 (fun i => w i * boolSign (z i).2) (fun i => (z i).1) :=
    measurable_wSup hc hm (fun i => measurable_const.mul
      (boolSign_measurable.comp (measurable_snd.comp (measurable_pi_apply i))))
      (fun i => measurable_fst.comp (measurable_pi_apply i))
  rw [signedMean, signedMean, ← hTm.lintegral_comp hF]
  refine lintegral_congr fun z => ?_
  simp only [hT, mul_boolSign_xor]

omit [IsProbabilityMeasure P] in
theorem radMean_eq (k : ℕ) : radMean P 𝓗 k = ∫⁻ z, wSup 𝓗 (fun j => boolSign (z j).2)
    (fun j => (z j).1) ∂Measure.pi fun _ : Fin k => P.prod boolUniform := by
  simp [radMean, signedMean]

omit [IsProbabilityMeasure P] in
@[simp] theorem radMean_zero : radMean P 𝓗 0 = 0 := by
  simp [radMean, signedMean, wSup]

/-- `E‖∑_{i ≤ k} εᵢ Zᵢ‖_𝓗 ≤ k E‖Z₁‖_𝓗`. -/
theorem radMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (k : ℕ) :
    radMean P 𝓗 k ≤ k * envMean P 𝓗 := by
  have hφ : Measurable fun x : 𝒳 => ⨆ h ∈ 𝓗, ‖h x‖ₑ := measurable_biSup_enorm hc hm
  rw [radMean_eq]
  calc _ ≤ ∫⁻ z, ∑ j, (fun x : 𝒳 => ⨆ h ∈ 𝓗, ‖h x‖ₑ) (z j).1
          ∂Measure.pi fun _ : Fin k => P.prod boolUniform := by
        refine lintegral_mono fun z => iSup₂_le fun h hh => ?_
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [enorm_boolSign_mul]
        exact le_iSup₂_of_le (f := fun h _ => ‖h (z j).1‖ₑ) h hh le_rfl
    _ = ∑ j : Fin k, envMean P 𝓗 := by
        rw [lintegral_finsetSum (f := fun j (z : Fin k → 𝒳 × Bool) =>
          (fun x : 𝒳 => ⨆ h ∈ 𝓗, ‖h x‖ₑ) (z j).1) Finset.univ
          fun j _ => hφ.comp (measurable_fst.comp (measurable_pi_apply j))]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact ((measurePreserving_eval (fun _ : Fin k => P.prod boolUniform) j).lintegral_comp
          (hφ.comp measurable_fst)).trans
          ((measurePreserving_fst (μ := P) (ν := boolUniform)).lintegral_comp hφ)
    _ = k * envMean P 𝓗 := by simp

/-- Measurability of a Rademacher sum over a subset of the coordinates. -/
theorem measurable_biSup_finset_sign (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {k : ℕ}
    (S : Finset (Fin k)) :
    Measurable fun z : Fin k → 𝒳 × Bool => ⨆ h ∈ 𝓗, ‖∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ :=
  measurable_biSup_enorm hc fun h hh => Finset.measurable_sum _ fun i _ =>
    (boolSign_measurable.comp (measurable_snd.comp (measurable_pi_apply i))).mul
      ((hm h hh).comp (measurable_fst.comp (measurable_pi_apply i)))

/-- Exchangeability: `E‖∑_{i ∈ S} εᵢ Zᵢ‖_𝓗 = E‖∑_{i ≤ #S} εᵢ Zᵢ‖_𝓗`. -/
theorem lintegral_biSup_sum_finset_sign (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {k : ℕ} (S : Finset (Fin k)) :
    ∫⁻ z, ⨆ h ∈ 𝓗, ‖∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ
        ∂Measure.pi (fun _ : Fin k => P.prod boolUniform) = radMean P 𝓗 S.card := by
  rw [radMean_eq]
  exact lintegral_biSup_sum_finset (μ := P.prod boolUniform) hc hm (c := fun p => boolSign p.2)
    (y := Prod.fst) (boolSign_measurable.comp measurable_snd) measurable_fst S

/-- **Subadditivity of the Rademacher means**: for `S ⊆ {1, …, k}`,
`E‖∑_{i ≤ k} εᵢ Zᵢ‖ ≤ E‖∑_{i ≤ #S} εᵢ Zᵢ‖ + E‖∑_{i ≤ k − #S} εᵢ Zᵢ‖`. -/
theorem radMean_le_add (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {k : ℕ}
    (S : Finset (Fin k)) : radMean P 𝓗 k ≤ radMean P 𝓗 S.card + radMean P 𝓗 Sᶜ.card := by
  have hA := measurable_biSup_finset_sign hc hm S
  calc radMean P 𝓗 k = ∫⁻ z, wSup 𝓗 (fun j => boolSign (z j).2) (fun j => (z j).1)
        ∂Measure.pi (fun _ : Fin k => P.prod boolUniform) := radMean_eq k
    _ ≤ ∫⁻ z, ((⨆ h ∈ 𝓗, ‖∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ) +
          ⨆ h ∈ 𝓗, ‖∑ i ∈ Sᶜ, boolSign (z i).2 * h (z i).1‖ₑ)
        ∂Measure.pi (fun _ : Fin k => P.prod boolUniform) := by
        refine lintegral_mono fun z => ?_
        simp only [wSup]
        refine iSup₂_le fun h hh => ?_
        rw [← Finset.sum_add_sum_compl S]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_) <;> exact le_iSup₂_of_le h hh le_rfl
    _ = _ := by
        rw [lintegral_add_left hA, lintegral_biSup_sum_finset_sign hc hm S,
          lintegral_biSup_sum_finset_sign hc hm Sᶜ]

/-- Adding Rademacher terms does not decrease the mean (Jensen's inequality over the added
signs, which are symmetric): `E‖∑_{i ∈ S} εᵢ Zᵢ‖ ≤ E‖∑_{i ≤ k} εᵢ Zᵢ‖`. -/
theorem radMean_card_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {k : ℕ}
    (S : Finset (Fin k)) : radMean P 𝓗 S.card ≤ radMean P 𝓗 k := by
  set μ := Measure.pi fun _ : Fin k => P.prod boolUniform
  set T : (Fin k → 𝒳 × Bool) → (Fin k → 𝒳 × Bool) :=
    fun z i => ((z i).1, xor (z i).2 (decide (i ∉ S))) with hT
  have hTm : MeasurePreserving T μ μ :=
    measurePreserving_pi _ _ fun i => (MeasurePreserving.id P).prod (measurePreserving_xor _)
  set G : (Fin k → 𝒳 × Bool) → ℝ≥0∞ :=
    fun z => wSup 𝓗 (fun j => boolSign (z j).2) (fun j => (z j).1) with hG
  have hGm : Measurable G := measurable_wSup hc hm
    (fun i => boolSign_measurable.comp (measurable_snd.comp (measurable_pi_apply i)))
    (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hpt : ∀ z, 2 * ⨆ h ∈ 𝓗, ‖∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ ≤ G z + G (T z) := by
    intro z
    simp only [ENNReal.mul_iSup]
    refine iSup₂_le fun h hh => ?_
    have h1 : ∀ i ∈ S, boolSign (T z i).2 * h (T z i).1 = boolSign (z i).2 * h (z i).1 :=
      fun i hi => by simp [hT, hi]
    have h2 : ∀ i ∈ Sᶜ, boolSign (T z i).2 * h (T z i).1 = -(boolSign (z i).2 * h (z i).1) := by
      intro i hi
      rw [Finset.mem_compl] at hi
      cases hz : (z i).2 <;> simp [hT, hi, hz, boolSign]
    have hsplit : 2 * ∑ i ∈ S, boolSign (z i).2 * h (z i).1 =
        (∑ i, boolSign (z i).2 * h (z i).1) + ∑ i, boolSign (T z i).2 * h (T z i).1 := by
      rw [← Finset.sum_add_sum_compl S (fun i => boolSign (z i).2 * h (z i).1),
        ← Finset.sum_add_sum_compl S (fun i => boolSign (T z i).2 * h (T z i).1),
        Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib]
      ring
    calc 2 * ‖∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ
        = ‖2 * ∑ i ∈ S, boolSign (z i).2 * h (z i).1‖ₑ := by
          rw [eNorm_mul, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = ‖(∑ i, boolSign (z i).2 * h (z i).1) + ∑ i, boolSign (T z i).2 * h (T z i).1‖ₑ := by
          rw [hsplit]
      _ ≤ _ := eNorm_add_le _ _
      _ ≤ G z + G (T z) := by
          refine add_le_add ?_ ?_ <;> simp only [hG, wSup] <;> exact le_iSup₂_of_le h hh le_rfl
  have h2 : 2 * radMean P 𝓗 S.card ≤ 2 * radMean P 𝓗 k := by
    rw [← lintegral_biSup_sum_finset_sign hc hm S,
      ← lintegral_const_mul _ (measurable_biSup_finset_sign hc hm S)]
    calc _ ≤ ∫⁻ z, (G z + G (T z)) ∂μ := lintegral_mono hpt
      _ = 2 * radMean P 𝓗 k := by
          rw [lintegral_add_left hGm, hTm.lintegral_comp hGm, radMean_eq, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- Monotonicity of the Rademacher means in the number of terms. -/
theorem radMean_mono (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {m k : ℕ} (hmk : m ≤ k) :
    radMean P 𝓗 m ≤ radMean P 𝓗 k := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
    (n := m) (by rw [Finset.card_univ, Fintype.card_fin]; exact hmk)
  rw [← hS]
  exact radMean_card_le hc hm S

/-- **The multiplier inequality for fixed weights** (the core of the proof of Lemma 2.9.1,
p. 268, in the layer-cake form): for every `n₀`,
`E‖∑ᵢ εᵢ wᵢ Zᵢ‖_𝓗 ≤ (n₀ − 1) E‖Z₁‖_𝓗 maxᵢ |wᵢ| +
  (∫₀^∞ √#{i : |wᵢ| > t} dt) max_{n₀ ≤ k ≤ n} k^{-1/2} E‖∑_{i ≤ k − n₀ + 1} εᵢ Zᵢ‖_𝓗`.
For `n₀ ≥ 1`, `E‖∑_{i ≤ k − n₀ + 1} εᵢ Zᵢ‖` is the book's `E‖∑_{i = n₀}^{k} εᵢ Zᵢ‖` (the same
law, by exchangeability); in Lean the count is `k − (n₀ − 1)`. -/
theorem signedMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) (n₀ : ℕ) :
    signedMean P 𝓗 w ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 *
        ((Finset.univ.sup fun i => ‖w i‖₊ : ℝ≥0) : ℝ≥0∞) +
      layerWeight w * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
        (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1)) := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
    (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1)) with hR
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 with hC
  set M : ℝ≥0 := Finset.univ.sup fun i => ‖w i‖₊ with hM
  set N := levelCount w with hN
  have hNm : Measurable N := measurable_levelCount w
  -- the bound for each sample size
  have key : ∀ k, k ≤ n → radMean P 𝓗 k ≤ (if 1 ≤ k then C else 0) +
      ENNReal.ofReal √(k : ℝ) * R := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    by_cases hkn : n₀ ≤ k
    · have hs0 : ENNReal.ofReal √(k : ℝ) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.sqrt_pos.2 (by exact_mod_cast hk1)
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
        (n := n₀ - 1) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have hsplit := radMean_le_add (P := P) hc hm S
      rw [Finset.card_compl, Fintype.card_fin, hS] at hsplit
      rw [ite_eq_left_iff.2 fun h => absurd (show 1 ≤ k from hk1) h]
      refine hsplit.trans (add_le_add (radMean_le hc hm _) ?_)
      calc radMean P 𝓗 (k - (n₀ - 1)) = ENNReal.ofReal √(k : ℝ) *
            ((ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1))) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right (le_iSup₂_of_le (f := fun (k : ℕ) _ =>
            (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1))) k
            (Finset.mem_Icc.2 ⟨hkn, hk⟩) le_rfl) _
    · refine le_add_right ?_
      rw [ite_eq_left_iff.2 fun h => absurd (show 1 ≤ k from hk1) h]
      refine (radMean_le hc hm k).trans (mul_le_mul_left ?_ _)
      exact_mod_cast (by omega : k ≤ n₀ - 1)
  -- the joint integrand
  set F : (Fin n → 𝒳 × Bool) → ℝ → ℝ≥0∞ := fun z t =>
    wSup 𝓗 (fun i => if t < |w i| then boolSign (z i).2 else 0) (fun i => (z i).1) with hF
  have hFm : Measurable (Function.uncurry F) :=
    measurable_wSup hc hm (fun i => Measurable.ite
      (measurableSet_lt measurable_snd measurable_const)
      (boolSign_measurable.comp (measurable_snd.comp ((measurable_pi_apply i).comp
        measurable_fst))) measurable_const)
      (fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hFt : ∀ t, ∫⁻ z, F z t ∂Measure.pi (fun _ : Fin n => P.prod boolUniform) =
      radMean P 𝓗 (N t) := by
    intro t
    have := lintegral_biSup_sum_finset (μ := P.prod boolUniform) hc hm
      (c := fun p => boolSign p.2) (y := Prod.fst) (boolSign_measurable.comp measurable_snd)
      measurable_fst (Finset.univ.filter fun i => t < |w i|)
    rw [radMean_eq]
    refine (lintegral_congr fun z => ?_).trans this
    simp only [hF, wSup]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  calc signedMean P 𝓗 w = signedMean P 𝓗 (fun i => |w i|) := (signedMean_abs hc hm w).symm
    _ ≤ ∫⁻ z, (∫⁻ t in Ioi 0, F z t) ∂Measure.pi (fun _ : Fin n => P.prod boolUniform) :=
        lintegral_mono fun z => wSup_mul_le_lintegral 𝓗 (fun i => |w i|) _
          (fun i => abs_nonneg _) _
    _ = ∫⁻ t in Ioi 0, radMean P 𝓗 (N t) := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
        exact lintegral_congr fun t => hFt t
    _ ≤ ∫⁻ t in Ioi 0, ((if 1 ≤ N t then C else 0) + ENNReal.ofReal √(N t : ℝ) * R) :=
        lintegral_mono fun t => key _ (levelCount_le w t |>.trans (by simp))
    _ = (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0)) + layerWeight w * R := by
        have hs : Measurable fun t => ENNReal.ofReal √(N t : ℝ) :=
          (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp hNm
        rw [lintegral_add_right _ (hs.mul_const R), lintegral_mul_const _ hs]
        rfl
    _ ≤ C * M + layerWeight w * R := by
        refine add_le_add ?_ le_rfl
        calc (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0))
            ≤ ∫⁻ t in Ioi 0, (Iio (M : ℝ)).indicator (fun _ => C) t := by
              refine lintegral_mono fun t => ?_
              split_ifs with h1
              · obtain ⟨i, hi⟩ : ∃ i, t < |w i| := by
                  by_contra hcon
                  push Not at hcon
                  have : N t = 0 := by
                    simp only [hN, levelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    exact fun i _ => not_lt.2 (hcon i)
                  omega
                have hiM : |w i| ≤ (M : ℝ) := by
                  have := Finset.le_sup (f := fun i => ‖w i‖₊) (Finset.mem_univ i)
                  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at this
                  exact this
                rw [Set.indicator_of_mem (show t ∈ Iio (M : ℝ) from hi.trans_le hiM)]
              · exact bot_le
          _ = C * M := by
              rw [lintegral_indicator_const measurableSet_Iio,
                Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
                Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

end Fixed

/-! ### Integrating over the multipliers -/

section Multipliers

/-- Jensen's inequality for `t ↦ t^{1/2}` under a probability measure. -/
theorem lintegral_rpow_inv_two_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ^ (2⁻¹ : ℝ) ∂μ ≤ (∫⁻ ω, f ω ∂μ) ^ (2⁻¹ : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun ω => f ω ^ (2⁻¹ : ℝ)) (g := 1) (hf.pow_const _) aemeasurable_const
  have h2 : ∀ ω, (f ω ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = f ω := fun ω => by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ, h2] at h
  convert h using 2
  norm_num

theorem ofReal_sqrt_natCast (k : ℕ) :
    ENNReal.ofReal √(k : ℝ) = (k : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
    ENNReal.ofReal_natCast]
  norm_num

theorem measurable_levelCount_uncurry {n : ℕ} :
    Measurable fun p : (Fin n → ℝ) × ℝ => levelCount p.1 p.2 := by
  have : (fun p : (Fin n → ℝ) × ℝ => levelCount p.1 p.2) =
      fun p => ∑ i, if p.2 < |p.1 i| then 1 else 0 := by
    funext p
    rw [levelCount, Finset.card_filter]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt measurable_snd
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_fst)))
    measurable_const measurable_const

theorem measurable_layerWeight {n : ℕ} : Measurable (layerWeight (ι := Fin n)) :=
  ((measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp
    measurable_levelCount_uncurry).lintegral_prod_right'

/-- **The weight factor** (proof of Lemma 2.9.1, p. 268): for i.i.d. multipliers with law `Q`,
`E ∫₀^∞ √#{i ≤ n : |ξᵢ| > t} dt ≤ √n ‖ξ‖_{2,1}`, by Jensen's inequality. -/
theorem lintegral_layerWeight_le (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) :
    ∫⁻ ξ, layerWeight ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      ENNReal.ofReal √(n : ℝ) * lorentzNorm Q 2 := by
  set Qn := Measure.pi fun _ : Fin n => Q
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => ENNReal.ofReal √(levelCount p.1 p.2 : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp
      measurable_levelCount_uncurry
  simp only [layerWeight]
  rw [lintegral_lintegral_swap hm.aemeasurable, lorentzNorm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  have hcount : ∫⁻ ξ, (levelCount ξ t : ℝ≥0∞) ∂Qn = n * Q {x | t < |x|} := by
    have hc : ∀ ξ : Fin n → ℝ, (levelCount ξ t : ℝ≥0∞) =
        ∑ i, {x : ℝ | t < |x|}.indicator 1 (ξ i) := by
      intro ξ
      rw [levelCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : t < |ξ i| <;> simp [h, Set.indicator]
    have hs : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    simp_rw [hc]
    rw [lintegral_finsetSum (f := fun i (ξ : Fin n → ℝ) => {x : ℝ | t < |x|}.indicator 1 (ξ i))
      Finset.univ fun i _ => (measurable_one.indicator hs).comp (measurable_pi_apply i)]
    have : ∀ i : Fin n, ∫⁻ ξ, {x : ℝ | t < |x|}.indicator 1 (ξ i) ∂Qn = Q {x | t < |x|} := by
      intro i
      exact ((measurePreserving_eval (fun _ : Fin n => Q) i).lintegral_comp
        (measurable_one.indicator hs)).trans (lintegral_indicator_one hs)
    simp [this]
  calc ∫⁻ ξ, ENNReal.ofReal √(levelCount ξ t : ℝ) ∂Qn
      = ∫⁻ ξ, (levelCount ξ t : ℝ≥0∞) ^ (2⁻¹ : ℝ) ∂Qn := by simp_rw [ofReal_sqrt_natCast]
    _ ≤ (∫⁻ ξ, (levelCount ξ t : ℝ≥0∞) ∂Qn) ^ (2⁻¹ : ℝ) :=
        lintegral_rpow_inv_two_le Qn ((measurable_from_nat.comp
          (measurable_levelCount_uncurry.comp
            (measurable_id.prodMk measurable_const))).aemeasurable)
    _ = ENNReal.ofReal √(n : ℝ) * Q {x | t < |x|} ^ (2⁻¹ : ℝ) := by
        rw [hcount, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_natCast]

theorem coe_finset_sup_nnnorm {n : ℕ} (ξ : Fin n → ℝ) :
    ((Finset.univ.sup fun i => ‖ξ i‖₊ : ℝ≥0) : ℝ≥0∞) = ⨆ i, ‖ξ i‖ₑ := by
  rw [ENNReal.coe_finset_sup, Finset.sup_univ_eq_iSup]
  rfl

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

/-- **Lemma 2.9.1, right inequality, for Rademacher-signed multipliers** (pp. 267–268), for
arbitrary i.i.d. multipliers `ξᵢ ∼ Q` (no symmetry, centring or moment assumption) independent
of the data, and every `n₀`:
`E‖∑ᵢ εᵢ ξᵢ Zᵢ‖_𝓗 ≤ (n₀ − 1) E‖Z₁‖_𝓗 E maxᵢ |ξᵢ| +
  √n ‖ξ‖_{2,1} max_{n₀ ≤ k ≤ n} E‖k^{-1/2} ∑_{i = n₀}^{k} εᵢ Zᵢ‖_𝓗`,
the book's form; the sum from `n₀` to `k` is `radMean P 𝓗 (k − (n₀ − 1))` by exchangeability. -/
theorem lintegral_signedMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (n n₀ : ℕ) :
    ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
      ENNReal.ofReal √(n : ℝ) * lorentzNorm Q 2 *
        ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
          (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1)) := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
    (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1))
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗
  have hmax : Measurable fun ξ : Fin n → ℝ => ⨆ i, ‖ξ i‖ₑ :=
    Measurable.iSup fun i => (measurable_pi_apply i).eNorm
  calc ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)
      ≤ ∫⁻ ξ, (C * (⨆ i, ‖ξ i‖ₑ) + layerWeight ξ * R) ∂Measure.pi (fun _ : Fin n => Q) := by
        refine lintegral_mono fun ξ => ?_
        have := signedMean_le (P := P) hc hm ξ n₀
        rwa [coe_finset_sup_nnnorm] at this
    _ = C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
        (∫⁻ ξ, layerWeight ξ ∂Measure.pi (fun _ : Fin n => Q)) * R := by
        rw [lintegral_add_left (hmax.const_mul C), lintegral_const_mul _ hmax,
          lintegral_mul_const _ measurable_layerWeight]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_left (lintegral_layerWeight_le Q n) _)

/-- The upper bound of `lintegral_signedMean_le` with the larger sums `∑_{i ≤ k}` in place of
`∑_{i = n₀}^{k}` (by `radMean_mono`); this is the form used in the proof of Theorem 2.9.2. -/
theorem lintegral_signedMean_le_prefix (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (n n₀ : ℕ) :
    ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
      ENNReal.ofReal √(n : ℝ) * lorentzNorm Q 2 *
        ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k :=
  (lintegral_signedMean_le hc hm Q n n₀).trans (add_le_add le_rfl (mul_le_mul_right
    (iSup₂_mono fun _ _ => mul_le_mul_right (radMean_mono hc hm (Nat.sub_le _ _)) _) _))

end Multipliers

/-! ### The lower bound and symmetric multipliers -/

section LowerSymmetric

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

theorem measurable_signedIntegrand (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ} :
    Measurable fun p : (Fin n → ℝ) × (Fin n → 𝒳 × Bool) =>
      wSup 𝓗 (fun i => p.1 i * boolSign (p.2 i).2) (fun i => (p.2 i).1) :=
  measurable_wSup hc hm (fun i => ((measurable_pi_apply i).comp measurable_fst).mul
      (boolSign_measurable.comp (measurable_snd.comp ((measurable_pi_apply i).comp
        measurable_snd))))
    (fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))

private theorem integral_abs_of_map {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Q : Measure ℝ} {f : α → ℝ} (hf : MeasurePreserving f μ Q) :
    ∫ x, |f x| ∂μ = ∫ x, |x| ∂Q := by
  have h := integral_map (μ := μ) (f := fun x : ℝ => |x|) hf.measurable.aemeasurable
    continuous_abs.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm

private theorem integral_abs_eval (Q : Measure ℝ) [IsProbabilityMeasure Q] {n : ℕ}
    (i : Fin n) : ∫ ξ : Fin n → ℝ, |ξ i| ∂(Measure.pi fun _ => Q) = ∫ x, |x| ∂Q := by
  exact integral_abs_of_map (measurePreserving_eval (fun _ : Fin n => Q) i)

/-- **Lemma 2.9.1, left inequality, for Rademacher-signed multipliers** (p. 267, first display
of the proof): for arbitrary integrable i.i.d. multipliers `ξᵢ ∼ Q` independent of the data,
`‖ξ‖₁ E‖∑ᵢ εᵢ Zᵢ‖_𝓗 ≤ E‖∑ᵢ εᵢ ξᵢ Zᵢ‖_𝓗` (Jensen's inequality over `ξ` given the data and
signs, after replacing `ξᵢ` by `|ξᵢ|`). -/
theorem lintegral_enorm_mul_radMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Integrable id Q) (n : ℕ) :
    (∫⁻ x, ‖x‖ₑ ∂Q) * radMean P 𝓗 n ≤ ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  set Qn := Measure.pi fun _ : Fin n => Q
  set μ := Measure.pi fun _ : Fin n => P.prod boolUniform
  set c := ∫ x, |x| ∂Q with hcdef
  have hc0 : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  have hm1 : ∫⁻ x, ‖x‖ₑ ∂Q = ENNReal.ofReal c := by
    have := ofReal_integral_norm_eq_lintegral_eNorm hQ
    simp only [id, Real.norm_eq_abs] at this
    rw [hcdef, this]
  have hGa : Measurable fun p : (Fin n → 𝒳 × Bool) × (Fin n → ℝ) =>
      wSup 𝓗 (fun i => |p.2 i| * boolSign (p.1 i).2) (fun i => (p.1 i).1) :=
    measurable_wSup hc hm (fun i => Measurable.mul
      (f := fun ω : (Fin n → 𝒳 × Bool) × (Fin n → ℝ) => |ω.2 i|)
      (g := fun ω : (Fin n → 𝒳 × Bool) × (Fin n → ℝ) => boolSign (ω.1 i).2)
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
      (boolSign_measurable.comp (measurable_snd.comp ((measurable_pi_apply i).comp
        measurable_fst))))
      (fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hR : Measurable fun z : Fin n → 𝒳 × Bool =>
      wSup 𝓗 (fun j => boolSign (z j).2) (fun j => (z j).1) :=
    measurable_wSup hc hm (fun i => boolSign_measurable.comp (measurable_snd.comp
      (measurable_pi_apply i))) (fun i => measurable_fst.comp (measurable_pi_apply i))
  have hint : ∀ i : Fin n, ∫ ξ, |ξ i| ∂Qn = c := by
    intro i
    exact integral_abs_eval Q i
  have hpt : ∀ z : Fin n → 𝒳 × Bool, ENNReal.ofReal c *
      wSup 𝓗 (fun j => boolSign (z j).2) (fun j => (z j).1) ≤
      ∫⁻ ξ, wSup 𝓗 (fun i => |ξ i| * boolSign (z i).2) (fun i => (z i).1) ∂Qn := by
    intro z
    simp only [wSup, ENNReal.mul_iSup]
    refine iSup₂_le fun h hh => ?_
    have hI : ∀ i, Integrable (fun ξ : Fin n → ℝ => |ξ i| * boolSign (z i).2 * h (z i).1) Qn := by
      intro i
      have h0 : Integrable (fun ξ : Fin n → ℝ => |ξ i|) Qn :=
        (measurePreserving_eval (fun _ : Fin n => Q) i).integrable_comp_of_integrable hQ.abs
      exact (h0.mul_const _).mul_const _
    have heq : c * ∑ i, boolSign (z i).2 * h (z i).1 =
        ∫ ξ, ∑ i, |ξ i| * boolSign (z i).2 * h (z i).1 ∂Qn := by
      rw [integral_finsetSum _ fun i _ => hI i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_mul_const, hint i, mul_assoc]
    calc ENNReal.ofReal c * ‖∑ i, boolSign (z i).2 * h (z i).1‖ₑ
        = ‖c * ∑ i, boolSign (z i).2 * h (z i).1‖ₑ := by
          rw [eNorm_mul, Real.eNorm_eq_ofReal hc0]
      _ ≤ ∫⁻ ξ, ‖∑ i, |ξ i| * boolSign (z i).2 * h (z i).1‖ₑ ∂Qn := by
          rw [heq]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ _ := by
          refine lintegral_mono fun ξ => ?_
          exact le_iSup₂_of_le h hh le_rfl
  calc (∫⁻ x, ‖x‖ₑ ∂Q) * radMean P 𝓗 n
      = ∫⁻ z, ENNReal.ofReal c * wSup 𝓗 (fun j => boolSign (z j).2) (fun j => (z j).1) ∂μ := by
        rw [hm1, radMean_eq, lintegral_const_mul _ hR]
    _ ≤ ∫⁻ z, ∫⁻ ξ, wSup 𝓗 (fun i => |ξ i| * boolSign (z i).2) (fun i => (z i).1) ∂Qn ∂μ :=
        lintegral_mono hpt
    _ = ∫⁻ ξ, signedMean P 𝓗 (fun i => |ξ i|) ∂Qn := by
        have hGa' : AEMeasurable (Function.uncurry fun (z : Fin n → 𝒳 × Bool)
            (ξ : Fin n → ℝ) => wSup 𝓗 (fun i => |ξ i| * boolSign (z i).2) (fun i => (z i).1))
            (μ.prod Qn) := hGa.aemeasurable
        exact (lintegral_lintegral_swap hGa').trans (lintegral_congr fun ξ => rfl)
    _ = _ := lintegral_congr fun ξ => signedMean_abs hc hm ξ

/-- Under a symmetric law, multiplying by a fixed sign is measure preserving. -/
theorem measurePreserving_mul_boolSign {Q : Measure ℝ} (hQ : Q.map Neg.neg = Q) (b : Bool) :
    MeasurePreserving (fun x : ℝ => x * boolSign b) Q Q := by
  cases b
  · have : (fun x : ℝ => x * boolSign false) = Neg.neg := by
      funext x
      simp [boolSign]
    rw [this]
    exact ⟨measurable_neg, hQ⟩
  · have : (fun x : ℝ => x * boolSign true) = id := by
      funext x
      simp [boolSign]
    rw [this]
    exact MeasurePreserving.id Q

theorem measurable_weightedMean (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ} :
    Measurable (weightedMean P 𝓗 (n := n)) :=
  (measurable_wSup (Ω := (Fin n → ℝ) × (Fin n → 𝒳)) hc hm
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd)).lintegral_prod_right'

/-- `E‖∑ εᵢ wᵢ Zᵢ‖_𝓗 = E_ε E‖∑ (εᵢ wᵢ) Zᵢ‖_𝓗`: splitting the signed sample. -/
theorem signedMean_eq_lintegral (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) :
    signedMean P 𝓗 w = ∫⁻ e, weightedMean P 𝓗 (fun i => w i * boolSign (e i))
      ∂Measure.pi (fun _ : Fin n => boolUniform) := by
  have hpres := measurePreserving_arrowProdEquivProdArrow 𝒳 Bool (Fin n) (fun _ => P)
    (fun _ => boolUniform)
  have hF : Measurable fun q : (Fin n → 𝒳) × (Fin n → Bool) =>
      wSup 𝓗 (fun i => w i * boolSign (q.2 i)) q.1 :=
    measurable_wSup hc hm (fun i => measurable_const.mul (boolSign_measurable.comp
      ((measurable_pi_apply i).comp measurable_snd)))
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  rw [signedMean]
  refine (hpres.lintegral_comp hF).trans ?_
  rw [lintegral_prod_symm _ hF.aemeasurable]
  rfl

/-- **Symmetric multipliers** (proof of Lemma 2.9.1, p. 267): if `Q` is symmetric, then
`E‖∑ ξᵢ Zᵢ‖_𝓗 = E‖∑ εᵢ ξᵢ Zᵢ‖_𝓗`, since `εᵢ ξᵢ` has the law of `ξᵢ`. -/
theorem lintegral_weightedMean_eq (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hQ : Q.map Neg.neg = Q) (n : ℕ) :
    ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) =
      ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  set Qn := Measure.pi fun _ : Fin n => Q
  set β := Measure.pi fun _ : Fin n => boolUniform
  have hW := measurable_weightedMean (P := P) hc hm (n := n)
  have hJ : Measurable fun p : (Fin n → ℝ) × (Fin n → Bool) =>
      weightedMean P 𝓗 (fun i => p.1 i * boolSign (p.2 i)) :=
    hW.comp (measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).mul
      (boolSign_measurable.comp ((measurable_pi_apply i).comp measurable_snd)))
  simp_rw [signedMean_eq_lintegral (P := P) hc hm]
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  have : ∀ e : Fin n → Bool, ∫⁻ ξ, weightedMean P 𝓗 (fun i => ξ i * boolSign (e i)) ∂Qn =
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Qn := fun e =>
    (measurePreserving_pi (fun _ => Q) (fun _ => Q)
      fun i => measurePreserving_mul_boolSign hQ (e i)).lintegral_comp hW
  simp_rw [this, lintegral_const, measure_univ, mul_one]

end LowerSymmetric

/-! ### Asymptotics: the equicontinuity transfer -/

section Asymptotic

/-- `‖ξ‖₁ ≤ ‖ξ‖_{2,1}` for a probability law (layer-cake formula and `p ≤ p^{1/2}`). -/
theorem lintegral_enorm_le_lorentzNorm (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    ∫⁻ x, ‖x‖ₑ ∂Q ≤ lorentzNorm Q 2 := by
  have h := lintegral_eq_lintegral_meas_lt Q (f := fun x => |x|)
    (Eventually.of_forall fun x => abs_nonneg x) continuous_abs.measurable.aemeasurable
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [h, lorentzNorm]
  refine lintegral_mono fun t => ?_
  calc Q {x | t < |x|} = Q {x | t < |x|} ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ ≤ Q {x | t < |x|} ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one (by norm_num)

/-- `‖ξ‖_{2,1} < ∞` implies `E|ξ| < ∞`. -/
theorem integrable_of_lorentzNorm_ne_top (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hL : lorentzNorm Q 2 ≠ ∞) : Integrable id Q :=
  ⟨measurable_id.aestronglyMeasurable,
    (lintegral_enorm_le_lorentzNorm Q).trans_lt hL.lt_top⟩

/-- `E‖Z₁‖_𝓗 < ∞` makes every member of `𝓗` integrable. -/
theorem integrable_of_envMean_ne_top {P : Measure 𝒳} {𝓗 : Set (𝒳 → ℝ)}
    (hm : ∀ h ∈ 𝓗, Measurable h) (hE : envMean P 𝓗 ≠ ∞) : ∀ h ∈ 𝓗, Integrable h P :=
  fun h hh => by
    refine ⟨(hm h hh).aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖h x‖ₑ ∂P) < ⊤
    refine lt_of_le_of_lt ?_ hE.lt_top
    exact lintegral_mono fun x => le_iSup₂_of_le h hh le_rfl

theorem min_one_le_rpow_inv_two (x : ℝ≥0∞) : min 1 x ≤ x ^ (2⁻¹ : ℝ) := by
  rcases le_total x 1 with hx | hx
  · refine (min_le_right _ _).trans ?_
    calc x = x ^ (1 : ℝ) := (ENNReal.rpow_one x).symm
      _ ≤ x ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hx (by norm_num)
  · exact (min_le_left _ _).trans (ENNReal.one_le_rpow hx (by norm_num))

/-- `E maxᵢ |ξᵢ| ≤ ∫₀^∞ min(1, n P(|ξ| > t)) dt`. -/
theorem lintegral_iSup_enorm_le (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) :
    ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) ≤
      ∫⁻ t in Ioi 0, min 1 (n * Q {x | t < |x|}) := by
  set Qn := Measure.pi fun _ : Fin n => Q
  set A : Set ((Fin n → ℝ) × ℝ) := ⋃ i, {p | p.2 < |p.1 i|} with hA
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_snd
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
  have hpt : ∀ ξ : Fin n → ℝ, ⨆ i, ‖ξ i‖ₑ ≤ ∫⁻ t in Ioi 0, A.indicator 1 (ξ, t) := by
    intro ξ
    refine iSup_le fun i => ?_
    have hmeas : MeasurableSet {t : ℝ | (ξ, t) ∈ A} :=
      measurable_prodMk_left hAm
    have : ∫⁻ t in Ioi 0, A.indicator 1 (ξ, t) = volume ({t : ℝ | (ξ, t) ∈ A} ∩ Ioi 0) := by
      rw [← Measure.restrict_apply hmeas, ← lintegral_indicator_one hmeas]
      rfl
    rw [this, Real.eNorm_eq_ofReal_abs, ← sub_zero |ξ i|, ← Real.volume_Ioo]
    refine measure_mono fun t ht => ⟨?_, ht.1⟩
    exact Set.mem_iUnion.2 ⟨i, ht.2⟩
  calc ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Qn ≤ ∫⁻ ξ, (∫⁻ t in Ioi 0, A.indicator 1 (ξ, t)) ∂Qn :=
        lintegral_mono hpt
    _ = ∫⁻ t in Ioi 0, ∫⁻ ξ, A.indicator 1 (ξ, t) ∂Qn := lintegral_lintegral_swap
        (f := fun ξ t => A.indicator (1 : (Fin n → ℝ) × ℝ → ℝ≥0∞) (ξ, t))
        (measurable_one.indicator hAm).aemeasurable
    _ ≤ _ := by
        refine lintegral_mono fun t => ?_
        have hmeas : MeasurableSet {ξ : Fin n → ℝ | (ξ, t) ∈ A} := measurable_prodMk_right hAm
        have : ∫⁻ ξ, A.indicator 1 (ξ, t) ∂Qn = Qn {ξ | (ξ, t) ∈ A} := by
          rw [← lintegral_indicator_one hmeas]
          rfl
        rw [this]
        refine le_min (prob_le_one) ?_
        calc Qn {ξ | (ξ, t) ∈ A} = Qn (⋃ i, {ξ : Fin n → ℝ | t < |ξ i|}) := by
              congr 1
              ext ξ
              simp [hA]
          _ ≤ ∑ i, Qn {ξ : Fin n → ℝ | t < |ξ i|} := measure_iUnion_fintype_le _ _
          _ = ∑ _i : Fin n, Q {x | t < |x|} := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (measurePreserving_eval (fun _ : Fin n => Q) i).measure_preimage
                (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
          _ = n * Q {x | t < |x|} := by simp

theorem tendsto_ofReal_sqrt_inv :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹) atTop (𝓝 0) := by
  rw [← ENNReal.inv_top]
  refine tendsto_inv_iff.2 ?_
  exact ENNReal.tendsto_ofReal_atTop.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **`E maxᵢ |ξᵢ| = o(√n)`** under `‖ξ‖_{2,1} < ∞` (used in the proof of Theorem 2.9.2,
p. 269, where the book derives it from the second moment implied by `‖ξ‖_{2,1} < ∞`). Here it
follows by dominated convergence from `n^{-1/2} min(1, n p) ≤ p^{1/2}`. -/
theorem tendsto_lintegral_iSup_enorm_div_sqrt (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hL : lorentzNorm Q 2 ≠ ∞) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q)) atTop (𝓝 0) := by
  set q : ℝ → ℝ≥0∞ := fun t => Q {x | t < |x|} with hq
  have hqm : Measurable q := by
    refine Antitone.measurable fun s t hst => measure_mono fun x hx => ?_
    exact lt_of_le_of_lt hst hx
  set F : ℕ → ℝ → ℝ≥0∞ := fun n t => (ENNReal.ofReal √(n : ℝ))⁻¹ * min 1 (n * q t) with hF
  have hbound : ∀ n t, F n t ≤ q t ^ (2⁻¹ : ℝ) := by
    intro n t
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF]
    have ha0 : ENNReal.ofReal √(n : ℝ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.sqrt_pos.2 (by exact_mod_cast hn)
    calc F n t ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * (n * q t) ^ (2⁻¹ : ℝ) :=
          mul_le_mul_right (min_one_le_rpow_inv_two _) _
      _ = q t ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_sqrt_natCast, ← mul_assoc,
            ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
  have hlim : Tendsto (fun n => ∫⁻ t in Ioi (0 : ℝ), F n t) atTop
      (𝓝 (∫⁻ t in Ioi (0 : ℝ), (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_of_dominated_convergence (F := F) (f := fun _ => 0)
      (fun t => q t ^ (2⁻¹ : ℝ))
      (fun n => ((measurable_const.min (hqm.const_mul _)).const_mul _))
      (fun n => Eventually.of_forall (hbound n)) hL (Eventually.of_forall fun t => ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_sqrt_inv
      (fun n => bot_le) (fun n => ?_)
    calc F n t ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * 1 := mul_le_mul_right (min_le_left _ _) _
      _ = _ := mul_one _
  rw [lintegral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => bot_le) (fun n => ?_)
  calc _ ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ t in Ioi 0, min 1 (n * q t) :=
        mul_le_mul_right (lintegral_iSup_enorm_le Q n) _
    _ = ∫⁻ t in Ioi 0, F n t := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hF]
        have ha : ENNReal.ofReal √(n : ℝ) ≠ 0 := by
          rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact Real.sqrt_pos.2 (by exact_mod_cast hn)
        rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha)]

theorem inv_mul_self_le_one (a : ℝ≥0∞) : a⁻¹ * a ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ht
  · simp
  rw [ENNReal.inv_mul_cancel h0 ht]

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

/-- **The equicontinuity transfer, upper half** (proof of Theorem 2.9.2, p. 269): if
`‖ξ‖_{2,1} < ∞` and `E‖Z₁‖_𝓗 < ∞`, then
`limsupₙ E‖n^{-1/2} ∑ εᵢ ξᵢ Zᵢ‖_𝓗 ≤ ‖ξ‖_{2,1} limsupₖ E‖k^{-1/2} ∑_{i ≤ k} εᵢ Zᵢ‖_𝓗`. -/
theorem limsup_signedMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hL : lorentzNorm Q 2 ≠ ∞)
    (hE : envMean P 𝓗 ≠ ∞) :
    limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop ≤
      lorentzNorm Q 2 *
        limsup (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop := by
  set r : ℕ → ℝ≥0∞ := fun k => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k with hr
  set L := lorentzNorm Q 2
  have hstep : ∀ n₀ : ℕ, limsup (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop ≤
      L * ⨆ k ≥ n₀, r k := by
    intro n₀
    set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗
    have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hE
    have hlim := ENNReal.Tendsto.const_mul (tendsto_lintegral_iSup_enorm_div_sqrt Q hL)
      (Or.inr hC)
    rw [mul_zero] at hlim
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev := (ENNReal.tendsto_nhds_zero.1 hlim) ε (by exact_mod_cast hε)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with n hn
    set a := ENNReal.ofReal √(n : ℝ)
    have hR : ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), r k ≤ ⨆ k ≥ n₀, r k :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k ≥ n₀) => r k) k
        (Finset.mem_Icc.1 hk).1 le_rfl
    calc a⁻¹ * ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)
        ≤ a⁻¹ * (C * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
          a * L * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), r k) :=
          mul_le_mul_right (lintegral_signedMean_le_prefix hc hm Q n n₀) _
      _ = C * (a⁻¹ * ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q)) +
          (a⁻¹ * a) * L * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), r k := by ring
      _ ≤ ε + 1 * L * (⨆ k ≥ n₀, r k) := by
          gcongr
          · exact inv_mul_self_le_one a
      _ = L * (⨆ k ≥ n₀, r k) + ε := by rw [one_mul, add_comm]
  have hlimsup : limsup r atTop = ⨅ n₀ : ℕ, ⨆ k ≥ n₀, r k := limsup_eq_iInf_iSup_of_nat
  rw [hlimsup]
  rcases eq_or_ne L 0 with h0 | h0
  · have := hstep 0
    rw [h0, zero_mul] at this ⊢
    exact this
  rw [ENNReal.mul_iInf_of_ne h0 hL]
  exact le_iInf hstep

/-- **The equicontinuity transfer, lower half** (Lemma 2.9.1, left inequality, normalized):
`‖ξ‖₁ E‖k^{-1/2} ∑_{i ≤ k} εᵢ Zᵢ‖_𝓗 ≤ E‖k^{-1/2} ∑ εᵢ ξᵢ Zᵢ‖_𝓗` for every `k`. -/
theorem enorm_mul_radMean_div_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Integrable id Q) (n : ℕ) :
    (∫⁻ x, ‖x‖ₑ ∂Q) * ((ENNReal.ofReal √(n : ℝ))⁻¹ * radMean P 𝓗 n) ≤
      (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  rw [mul_left_comm]
  exact mul_le_mul_right (lintegral_enorm_mul_radMean_le hc hm Q hQ n) _

/-- **Equicontinuity transfer** (the core of the proof of Theorem 2.9.2, p. 269): for a
countable class of measurable functions with `E‖Z₁‖_𝓗 < ∞`, and multipliers with
`0 < ‖ξ‖₁` and `‖ξ‖_{2,1} < ∞` (which implies `E|ξ| < ∞`), the normalized multiplier means
`E‖n^{-1/2} ∑ εᵢ ξᵢ Zᵢ‖_𝓗` tend to zero if and only if the Rademacher means
`E‖n^{-1/2} ∑ εᵢ Zᵢ‖_𝓗` do. Applied to the classes `𝓕_δ` this transfers asymptotic
equicontinuity in mean between the two processes. -/
theorem tendsto_signedMean_iff (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ0 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0) (hL : lorentzNorm Q 2 ≠ ∞) (hE : envMean P 𝓗 ≠ ∞) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop (𝓝 0) := by
  have hQ := integrable_of_lorentzNorm_ne_top Q hL
  have hm1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ ∞ := hQ.2.ne
  constructor
  · intro h
    have h2 := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 hQ0))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => bot_le) (fun n => ?_)
    calc _ = (∫⁻ x, ‖x‖ₑ ∂Q)⁻¹ * ((∫⁻ x, ‖x‖ₑ ∂Q) *
          ((ENNReal.ofReal √(n : ℝ))⁻¹ * radMean P 𝓗 n)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hQ0 hm1, one_mul]
      _ ≤ _ := mul_le_mul_right (enorm_mul_radMean_div_le hc hm Q hQ n) _
  · intro h
    have hls := limsup_signedMean_le (P := P) hc hm Q hL hE
    rw [h.limsup_eq, mul_zero] at hls
    exact tendsto_of_le_liminf_of_limsup_le (by simp) hls (by isBoundedDefault)
      (by isBoundedDefault)

end Asymptotic

/-! ### Centred multipliers -/

section Centred

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

/-- The class `{(t, x) ↦ t h(x) : h ∈ 𝓗}` on `ℝ × 𝒳`: the multiplier processes `ξᵢ h(Xᵢ)` are
the empirical process of the pairs `(ξᵢ, Xᵢ)` indexed by this class. -/
def multClass (𝓗 : Set (𝒳 → ℝ)) : Set (ℝ × 𝒳 → ℝ) := (fun h y => y.1 * h y.2) '' 𝓗

omit [MeasurableSpace 𝒳] in
theorem iSup_multClass {F : (ℝ × 𝒳 → ℝ) → ℝ≥0∞} :
    ⨆ f ∈ multClass 𝓗, F f = ⨆ h ∈ 𝓗, F fun y => y.1 * h y.2 := by
  rw [multClass, iSup_image]

/-- `E‖∑ ξᵢ Zᵢ‖_𝓗 = E_ξ E_X ‖∑ ξᵢ h(Xᵢ)‖_𝓗` as one integral over the i.i.d. pairs `(ξᵢ, Xᵢ)`. -/
theorem lintegral_pairs_eq (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) :
    ∫⁻ y, wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2)
        ∂Measure.pi (fun _ : Fin n => Q.prod P) =
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  have hpres := measurePreserving_arrowProdEquivProdArrow ℝ 𝒳 (Fin n) (fun _ => Q) (fun _ => P)
  have hF : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) => wSup 𝓗 q.1 q.2 :=
    measurable_wSup hc hm (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd)
  refine (hpres.lintegral_comp hF).trans ?_
  rw [lintegral_prod _ hF.aemeasurable]
  rfl

/-- The signed version of `lintegral_pairs_eq`. -/
theorem lintegral_pairs_signed_eq (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (n : ℕ) :
    ∫⁻ p, wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2)
        ∂(Measure.pi (fun _ : Fin n => Q.prod P)).prod (rademacherMeasure n) =
      ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  set β := Measure.pi fun _ : Fin n => boolUniform
  have hpres := measurePreserving_arrowProdEquivProdArrow ℝ 𝒳 (Fin n) (fun _ => Q) (fun _ => P)
  have hH : Measurable fun p : ((Fin n → ℝ) × (Fin n → 𝒳)) × (Fin n → Bool) =>
      wSup 𝓗 (fun i => p.1.1 i * boolSign (p.2 i)) p.1.2 :=
    measurable_wSup hc hm (fun i => ((measurable_pi_apply i).comp (measurable_fst.comp
      measurable_fst)).mul (boolSign_measurable.comp ((measurable_pi_apply i).comp
        measurable_snd))) (fun i => (measurable_pi_apply i).comp (measurable_snd.comp
          measurable_fst))
  have hI : Measurable fun q : (Fin n → ℝ) × (Fin n → 𝒳) =>
      ∫⁻ e, wSup 𝓗 (fun i => q.1 i * boolSign (e i)) q.2 ∂β := hH.lintegral_prod_right'
  have h1 : ∫⁻ p, wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2)
      ∂(Measure.pi (fun _ : Fin n => Q.prod P)).prod (rademacherMeasure n) =
      ∫⁻ y, ∫⁻ e, wSup 𝓗 (fun i => (y i).1 * boolSign (e i)) (fun i => (y i).2) ∂β
        ∂Measure.pi (fun _ : Fin n => Q.prod P) := by
    rw [rademacherMeasure_eq_pi, lintegral_prod _ ?_]
    · simp_rw [mul_comm (boolSign _)]
      rfl
    · exact (measurable_wSup hc hm (fun i => (boolSign_measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)).mul
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))
        (fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).aemeasurable
  rw [h1]
  refine (hpres.lintegral_comp hI).trans ?_
  rw [lintegral_prod _ hI.aemeasurable]
  refine lintegral_congr fun ξ => ?_
  rw [signedMean_eq_lintegral hc hm, lintegral_lintegral_swap]
  · rfl
  · exact (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → Bool)) hc hm
      (c := fun ω i => ξ i * boolSign (ω.2 i)) (y := fun ω => ω.1)
      (fun i => measurable_const.mul (boolSign_measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)))
      (fun i => (measurable_pi_apply i).comp measurable_fst)).aemeasurable

/-- Centring of the product class: `E ξ h(X) = E ξ · P h = 0`. -/
theorem integral_multClass_eq_zero {Q : Measure ℝ} [SFinite Q] (hQ0 : ∫ x, x ∂Q = 0) {f : ℝ × 𝒳 → ℝ}
    (hf : f ∈ multClass 𝓗) : ∫ y, f y ∂Q.prod P = 0 := by
  obtain ⟨h, -, rfl⟩ := hf
  rw [integral_prod_mul (fun t : ℝ => t) h, hQ0, zero_mul]

/-- **Lemma 2.9.1 for centered multipliers, symmetrization** (p. 267, the reduction of the
general case): if `E ξ = 0`, `E|ξ| < ∞` and every `h ∈ 𝓗` is `P`-integrable, then
`E‖∑ ξᵢ Zᵢ‖_𝓗 ≤ 2 E‖∑ εᵢ ξᵢ Zᵢ‖_𝓗` (Lemma 2.3.1, p. 172, for the pairs `(ξᵢ, Xᵢ)`). -/
theorem lintegral_weightedMean_le_two_mul (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (hi : ∀ h ∈ 𝓗, Integrable h P) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable id Q) (hQ0 : ∫ x, x ∂Q = 0) (n : ℕ) :
    ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      2 * ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [weightedMean, wSup]
  have hFm : ∀ f ∈ multClass 𝓗, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩
    exact measurable_fst.mul ((hm h hh).comp measurable_snd)
  have hFi : ∀ f ∈ multClass 𝓗, Integrable f (Q.prod P) := by
    rintro _ ⟨h, hh, rfl⟩
    exact hQ.mul_prod (hi h hh)
  have h := outerLIntegral_empiricalSup_le (Q.prod P) hFm hFi n
  set c := ENNReal.ofReal (n : ℝ)⁻¹
  have hc0 : c ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (by exact_mod_cast hn)
  have hE : empiricalSup (Q.prod P) (multClass 𝓗) n =
      fun y => c * wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2) := by
    funext y
    rw [empiricalSup, iSup_multClass, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun g => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hg => ?_
    rw [integral_multClass_eq_zero hQ0 ⟨g, hg, rfl⟩, eNorm_mul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp
    rfl
  have hS : symmetrizedSup (multClass 𝓗) n =
      fun p => c * wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2) := by
    funext p
    rw [symmetrizedSup, iSup_multClass, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun g => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hg => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp [mul_assoc]
    rfl
  have hWm : Measurable fun y : Fin n → ℝ × 𝒳 =>
      wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2) :=
    measurable_wSup hc hm (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hSm : Measurable fun p : (Fin n → ℝ × 𝒳) × (Fin n → Bool) =>
      wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2) :=
    measurable_wSup hc hm (fun i => (boolSign_measurable.comp ((measurable_pi_apply i).comp
      measurable_snd)).mul (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))
      (fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [hE, hS, outerLIntegral_of_measurable (hWm.const_mul c),
    outerLIntegral_of_measurable (hSm.const_mul c), lintegral_const_mul _ hWm,
    lintegral_const_mul _ hSm, lintegral_pairs_eq hc hm, lintegral_pairs_signed_eq hc hm,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h

/-- **Lemma 2.9.1 for centered multipliers, desymmetrization** (p. 267): under the hypotheses of
`lintegral_weightedMean_le_two_mul`, `E‖∑ εᵢ ξᵢ Zᵢ‖_𝓗 ≤ 2 E‖∑ ξᵢ Zᵢ‖_𝓗` (Lemma 2.3.6, p. 175,
left inequality, for the pairs `(ξᵢ, Xᵢ)`). -/
theorem lintegral_signedMean_le_two_mul (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (hi : ∀ h ∈ 𝓗, Integrable h P) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable id Q) (hQ0 : ∫ x, x ∂Q = 0) (n : ℕ) :
    ∫⁻ ξ, signedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
      2 * ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [signedMean, wSup]
  have hFm : ∀ f ∈ multClass 𝓗, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩
    exact measurable_fst.mul ((hm h hh).comp measurable_snd)
  have hFi : ∀ f ∈ multClass 𝓗, Integrable f (Q.prod P) := by
    rintro _ ⟨h, hh, rfl⟩
    exact hQ.mul_prod (hi h hh)
  have h := outerLIntegral_symmetrizedSupCentered_le (Q.prod P) hFm hFi n
  set c := ENNReal.ofReal (n : ℝ)⁻¹
  have hc0 : c ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (by exact_mod_cast hn)
  have hE : empiricalSup (Q.prod P) (multClass 𝓗) n =
      fun y => c * wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2) := by
    funext y
    rw [empiricalSup, iSup_multClass, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun g => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hg => ?_
    rw [integral_multClass_eq_zero hQ0 ⟨g, hg, rfl⟩, eNorm_mul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp
    rfl
  have hS : symmetrizedSupCentered (multClass 𝓗) n (fun _ f => ∫ y, f y ∂Q.prod P) =
      fun p => c * wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2) := by
    funext p
    rw [symmetrizedSupCentered, iSup_multClass, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun g => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun hg => ?_
    rw [integral_multClass_eq_zero hQ0 ⟨g, hg, rfl⟩, eNorm_mul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 (Nat.cast_nonneg n))]
    simp [mul_assoc]
    rfl
  have hWm : Measurable fun y : Fin n → ℝ × 𝒳 =>
      wSup 𝓗 (fun i => (y i).1) (fun i => (y i).2) :=
    measurable_wSup hc hm (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i))
  have hSm : Measurable fun p : (Fin n → ℝ × 𝒳) × (Fin n → Bool) =>
      wSup 𝓗 (fun i => boolSign (p.2 i) * (p.1 i).1) (fun i => (p.1 i).2) :=
    measurable_wSup hc hm (fun i => (boolSign_measurable.comp ((measurable_pi_apply i).comp
      measurable_snd)).mul (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))
      (fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))
  rw [hE, hS, outerLIntegral_of_measurable (hWm.const_mul c),
    outerLIntegral_of_measurable (hSm.const_mul c), lintegral_const_mul _ hWm,
    lintegral_const_mul _ hSm, lintegral_pairs_eq hc hm, lintegral_pairs_signed_eq hc hm,
    mul_left_comm] at h
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).1 h

end Centred

/-! ### Lemma 2.9.1 and the transfer in the book's form -/

section BookForm

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓗 : Set (𝒳 → ℝ)}

/-- **Lemma 2.9.1** (pp. 267–268), **symmetric multipliers**, with the constants `1, 1, 1` of
the book's last sentence (unnormalized: multiply by `n^{-1/2}` for the book's display):
`‖ξ‖₁ E‖∑ εᵢ Zᵢ‖ ≤ E‖∑ ξᵢ Zᵢ‖ ≤ (n₀ − 1) E‖Z₁‖ E maxᵢ |ξᵢ| +
  √n ‖ξ‖_{2,1} max_{n₀ ≤ k ≤ n} E‖k^{-1/2} ∑_{i = n₀}^{k} εᵢ Zᵢ‖`. -/
theorem multiplier_inequalities_of_symmetric (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQs : Q.map Neg.neg = Q) (hQ : Integrable id Q) (n n₀ : ℕ) :
    (∫⁻ x, ‖x‖ₑ ∂Q) * radMean P 𝓗 n ≤
        ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ∧
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
        ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 *
          ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
        ENNReal.ofReal √(n : ℝ) * lorentzNorm Q 2 *
          ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
            (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 (k - (n₀ - 1)) := by
  rw [lintegral_weightedMean_eq hc hm hQs n]
  exact ⟨lintegral_enorm_mul_radMean_le hc hm Q hQ n, lintegral_signedMean_le hc hm Q n n₀⟩

/-- **Lemma 2.9.1** (pp. 267–268), **centered multipliers**, for i.i.d. `ξᵢ` with `E ξ = 0`
independent of the data and `P`-integrable members of `𝓗`:
`½ ‖ξ‖₁ E‖∑ εᵢ Zᵢ‖ ≤ E‖∑ ξᵢ Zᵢ‖ ≤ 2 (n₀ − 1) E‖Z₁‖ E maxᵢ |ξᵢ| +
  2 √n ‖ξ‖_{2,1} max_{n₀ ≤ k ≤ n} E‖k^{-1/2} ∑_{i = n₀}^{k} εᵢ Zᵢ‖`.
The constants `1/2` and `2` are the book's; the last constant `2` improves the book's `2√2`,
because the symmetrization is done by Lemma 2.3.1 for the pairs `(ξᵢ, Xᵢ)` rather than through
`ξᵢ − ηᵢ` and Problem 2.9.2. -/
theorem multiplier_inequalities (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (hi : ∀ h ∈ 𝓗, Integrable h P) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable id Q) (hQ0 : ∫ x, x ∂Q = 0) (n n₀ : ℕ) :
    (∫⁻ x, ‖x‖ₑ ∂Q) * radMean P 𝓗 n ≤
        2 * ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ∧
      ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q) ≤
        2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 *
          ∫⁻ ξ, ⨆ i, ‖ξ i‖ₑ ∂Measure.pi (fun _ : Fin n => Q) +
        ENNReal.ofReal √(n : ℝ) * lorentzNorm Q 2 *
          ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), (ENNReal.ofReal √(k : ℝ))⁻¹ *
            radMean P 𝓗 (k - (n₀ - 1))) :=
  ⟨(lintegral_enorm_mul_radMean_le hc hm Q hQ n).trans
      (lintegral_signedMean_le_two_mul hc hm hi Q hQ hQ0 n),
    (lintegral_weightedMean_le_two_mul hc hm hi Q hQ hQ0 n).trans
      (mul_le_mul_right (lintegral_signedMean_le hc hm Q n n₀) 2)⟩

/-- **The equicontinuity transfer of Theorem 2.9.2** (p. 269), in mean, for centered
multipliers with `‖ξ‖_{2,1} < ∞` and `ξ ≠ 0`: for a countable class of `P`-integrable measurable
functions with `E‖Z₁‖_𝓗 < ∞`, `E‖n^{-1/2} ∑ ξᵢ Zᵢ‖_𝓗 → 0` if and only if
`E‖n^{-1/2} ∑ εᵢ Zᵢ‖_𝓗 → 0`. Applied to `𝓕_δ` (or `𝓕_{δₙ}`) this is the equivalence of the
mean versions of the asymptotic equicontinuity conditions in the proof of Theorem 2.9.2. -/
theorem tendsto_weightedMean_iff (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ0 : ∫ x, x ∂Q = 0) (hQ1 : ∫⁻ x, ‖x‖ₑ ∂Q ≠ 0)
    (hL : lorentzNorm Q 2 ≠ ∞) (hE : envMean P 𝓗 ≠ ∞) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
        ∫⁻ ξ, weightedMean P 𝓗 ξ ∂Measure.pi (fun _ : Fin n => Q)) atTop (𝓝 0) ↔
      Tendsto (fun k : ℕ => (ENNReal.ofReal √(k : ℝ))⁻¹ * radMean P 𝓗 k) atTop (𝓝 0) := by
  have hQ := integrable_of_lorentzNorm_ne_top Q hL
  have hi := integrable_of_envMean_ne_top hm hE
  rw [← tendsto_signedMean_iff hc hm Q hQ1 hL hE]
  constructor
  · intro h
    have h2 := ENNReal.Tendsto.const_mul h (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => bot_le) (fun n => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_right (lintegral_signedMean_le_two_mul hc hm hi Q hQ hQ0 n) _
  · intro h
    have h2 := ENNReal.Tendsto.const_mul h (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => bot_le) (fun n => ?_)
    rw [mul_left_comm]
    exact mul_le_mul_right (lintegral_weightedMean_le_two_mul hc hm hi Q hQ hQ0 n) _

/-- **Pointwise measurable classes** (Example 2.3.4, p. 174): every quantity of this file for
`𝓕` equals that for a countable subclass `𝓖`, so the results above apply to `𝓕` through `𝓖`:
`wSup 𝓕 = wSup 𝓖` for all coefficients and points, and every quantity here is an integral of
`wSup` (`envMean` is the case `n = 1`, `c = 1`). -/
theorem IsPointwiseMeasurable.exists_countable_wSup_eq {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) :
    ∃ 𝓖 ⊆ 𝓕, 𝓖.Countable ∧ (∀ g ∈ 𝓖, Measurable g) ∧
      ∀ (n : ℕ) (c : Fin n → ℝ) (y : Fin n → 𝒳), wSup 𝓕 c y = wSup 𝓖 c y := by
  obtain ⟨h𝓕m, 𝓖, h𝓖, hcount, happrox⟩ := h
  exact ⟨𝓖, h𝓖, hcount, fun g hg => h𝓕m g (h𝓖 hg), fun n c y =>
    IsPointwiseMeasurable.iSup_eq h𝓖 happrox c y⟩

end BookForm

/-! ### Non-vacuity: Rademacher multipliers -/

section Example

/-- The law of a Rademacher multiplier, `P(ξ = ±1) = 1/2`. -/
noncomputable def radLaw : Measure ℝ := boolUniform.map boolSign

instance : IsProbabilityMeasure radLaw :=
  ⟨by rw [radLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem radLaw_symm : radLaw.map Neg.neg = radLaw := by
  rw [radLaw, Measure.map_map measurable_neg (measurable_of_countable _)]
  have : Neg.neg ∘ boolSign = boolSign ∘ fun b => xor b true := by
    funext b
    cases b <;> simp [boolSign]
  rw [this, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    (measurePreserving_xor true).map_eq]

theorem radLaw_abs_eq_one : ∀ᵐ x ∂radLaw, |x| = 1 := by
  rw [radLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (measurableSet_eq_fun continuous_abs.measurable measurable_const)]
  exact Eventually.of_forall fun b => by cases b <;> simp [boolSign]

theorem integrable_radLaw : Integrable id radLaw :=
  Integrable.of_bound (C := 1) measurable_id.aestronglyMeasurable
    (radLaw_abs_eq_one.mono fun x hx => by simp [hx])

theorem lintegral_enorm_radLaw : ∫⁻ x, ‖x‖ₑ ∂radLaw = 1 := by
  rw [lintegral_congr_ae (radLaw_abs_eq_one.mono fun x hx => by
    rw [Real.eNorm_eq_ofReal_abs, hx, ENNReal.ofReal_one])]
  simp

theorem integral_radLaw : ∫ x, x ∂radLaw = 0 := by
  have h := integral_map_equiv (μ := radLaw) (MeasurableEquiv.neg ℝ) id
  change ∫ y, id y ∂(radLaw.map Neg.neg) = ∫ x, id (-x) ∂radLaw at h
  rw [radLaw_symm] at h
  simp only [id] at h
  rw [integral_neg] at h
  linarith

/-- A law supported in `[−1, 1]` has `‖ξ‖_{2,1} ≤ 1`. -/
theorem lorentzNorm_le_one {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, |x| ≤ 1) : lorentzNorm Q 2 ≤ 1 := by
  calc lorentzNorm Q 2 ≤ ∫⁻ t in Ioi 0, (Iio (1 : ℝ)).indicator 1 t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : t < 1
        · rw [Set.indicator_of_mem (show t ∈ Iio (1 : ℝ) from ht), Pi.one_apply]
          exact ENNReal.rpow_le_one prob_le_one (by norm_num)
        · rw [Set.indicator_of_notMem (show t ∉ Iio (1 : ℝ) from ht)]
          have : Q {x | t < |x|} = 0 := measure_mono_null (fun x hx => ?_)
            (ae_iff.1 (hQ.mono fun x hx => not_lt.2 hx))
          · rw [this, ENNReal.zero_rpow_of_pos (by norm_num)]
          · exact not_not.2 (lt_of_le_of_lt (not_lt.1 ht) hx)
    _ = 1 := by
        rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- **Non-vacuity of the transfer**: Rademacher multipliers satisfy all hypotheses on `Q` of
`multiplier_inequalities_of_symmetric`, `multiplier_inequalities` and
`tendsto_weightedMean_iff`. -/
theorem radLaw_hypotheses :
    radLaw.map Neg.neg = radLaw ∧ Integrable id radLaw ∧ ∫ x, x ∂radLaw = 0 ∧
      ∫⁻ x, ‖x‖ₑ ∂radLaw ≠ 0 ∧ lorentzNorm radLaw 2 ≠ ∞ :=
  ⟨radLaw_symm, integrable_radLaw, integral_radLaw, by simp [lintegral_enorm_radLaw],
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (lorentzNorm_le_one (radLaw_abs_eq_one.mono fun x hx => hx.le))⟩

end Example

end EmpiricalProcess
