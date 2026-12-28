/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.VC.HullsEntropy
import EmpiricalProcess.VC.Examples

/-!
# VC-hull classes are Donsker (the remark on p. 211)

van der Vaart and Wellner (2023), §2.6.4 (VC-major classes), p. 211. Having noted that bounded
VC-major classes are scalar multiples of VC-hull classes, the book remarks that Corollary 2.6.12
(p. 210) bounds their entropy and concludes that suitably measurable bounded VC-hull classes are
universally Donsker. It gives no further argument. This file proves the remark, in a more
general form.

## Setting

A VC-hull class (p. 207) is a class `𝓕` each member of which is the pointwise limit of a
sequence in the symmetric convex hull `sconv 𝓖` of a VC-subgraph class `𝓖`. The library states
this through the hypothesis

`∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧ ∀ x, u m x → f x`,

with `𝓖` explicit (the predicates `IsVCHull`, `IsVCHullForSets` hide `𝓖`, whose measurability
and envelope enter the theorems). "Suitably measurable" is read as the library's pointwise
separability (`IsPointwiseSeparable`, §2.3.3, p. 180), a sufficient condition (stronger than the
`P`-measurability in the book's Theorem 2.5.2) and the measurability hypothesis of the library's
Theorem 2.5.2 (`isDonsker_of_uniformEntropy`).

## Main results

* `uniformEntropyIntegral_le_of_tendsto_sconv`: for `𝓖` with measurable members, a measurable
  envelope `G ≥ 0` and subgraphs shattering no set of more than `V ≥ 1` points,
  `J(θ, 𝓕 | G) ≤ √(log 2) θ + √K (V + 1) θ^{1/(V+1)}` for `0 ≤ θ ≤ 1`, with `K` the constant
  of Corollary 2.6.12 (`vcHullEntropyConst V`), uniformly over the empirical measures.
* `isDonskerL2_of_tendsto_sconv`, `isDonsker_of_tendsto_sconv`: **the p. 211 remark, general
  form**: if moreover `P G² < ∞` and `𝓕` is pointwise separable, `𝓕` is `P`-Donsker.
* `isDonskerL2_of_tendsto_sconv_indicator`, `isDonsker_of_tendsto_sconv_indicator`: **the p. 211
  remark for VC-hull classes for sets**: with `𝓖` the indicators of a VC-class `𝒞` of measurable
  sets (envelope `1`), a pointwise separable `𝓕` is `P`-Donsker for every probability
  measure `P` (universally Donsker).
* `isDonsker_of_tendsto_sconv_bounded`: the same for a VC-subgraph class `𝓖` of measurable
  functions with `|g| ≤ M` (the remark's "bounded").

## Deviations from the book

* "Bounded" is read as a bound on the generating class `𝓖` (`|g| ≤ M`), and more generally as
  a square-integrable envelope: the envelope `G` of `𝓖` need not be bounded, `P G² < ∞`
  suffices. The members of `𝓕` are then bounded by `G` and measurable, which is derived, not
  assumed. A bounded class `𝓕` whose generating class `𝓖` has no such envelope is not covered
  (truncating the members of `𝓖` does not preserve membership in `sconv`); the book's route
  through Corollary 2.6.12 also needs an envelope of `𝓖`.
* The members of `𝓖` and the envelope `G` are assumed measurable (the book asks only that `𝓕`
  consist of measurable functions); hulls over generating classes with nonmeasurable members are
  not covered.
* The entropy exponent is `2V/(V+1)`, from the library's Corollary 2.6.12
  (`lpPackingNumber_le_of_tendsto_sconv`), where the printed exponent `2V/(2V+1)` is shown to be
  false. Any exponent below `2` gives the conclusion.
* "Universally Donsker" is proved for every `P` for which `𝓕` is pointwise separable; pointwise
  separability under `P` is the library's measurability hypothesis and is not implied by the
  other hypotheses in general.

## Non-vacuity

`isDonsker_seriesIicClass`: for every probability measure `P` on `ℝ`, the countable class of the
functions `x ↦ ∑ₖ 2^{-(k+1)} 1{x ≤ q + 1/(k+1)}`, `q ∈ ℚ`, is `P`-Donsker by
`isDonsker_of_tendsto_sconv_indicator`, so its hypotheses can hold. Each member is the pointwise
limit of its partial sums, which lie in `sconv` of the half-line indicators, and is itself not in
that `sconv` (`seriesIic_notMem_sconv`: members of `sconv` of indicators take finitely many
values). The class consists of translates of one nonincreasing function, so it is itself a
VC-subgraph class, already covered by Theorem 2.6.8; the example does not show that the
sequential closure is needed in general.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Members of a VC-hull class over `𝓖` inherit measurability and the envelope of `𝓖`: a
pointwise limit of members of `sconv 𝓖` is measurable when the members of `𝓖` are, and is
bounded by a nonnegative envelope `G` of `𝓖`. -/
theorem measurable_and_abs_le_of_tendsto_sconv {𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG0 : ∀ x, 0 ≤ G x) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x)
    {f : 𝒳 → ℝ} {u : ℕ → 𝒳 → ℝ} (hu : ∀ m, u m ∈ sconv 𝓖)
    (hlim : ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x))) :
    Measurable f ∧ ∀ x, |f x| ≤ G x := by
  have hum : ∀ m, Measurable (u m) := fun m => measurable_of_mem_sconv h𝓖m (hu m)
  refine ⟨measurable_of_tendsto_metrizable hum (tendsto_pi_nhds.2 hlim), fun x => ?_⟩
  exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hlim x)) fun m =>
    abs_le_of_mem_sconv hG0 h𝓖G (hu m) x

/-- **The uniform entropy integral of a VC-hull class** (Corollary 2.6.12, p. 210, at the
empirical measures; the entropy step of the remark on p. 211). Let `𝓖` be a class of measurable
functions with measurable envelope `G ≥ 0` (`|g| ≤ G`) whose subgraphs shatter no set of more
than `V ≥ 1` points, and let every member of `𝓕` be the pointwise limit of a sequence in
`sconv 𝓖`. With `K = vcHullEntropyConst V`, for `0 ≤ θ ≤ 1`,
`J(θ, 𝓕 | G) ≤ √(log 2) θ + √K (V + 1) θ^{1/(V+1)}`.
The entropy `log D(u ‖G‖_Q, 𝓕, L₂(Q)) ≤ K u^{-2V/(V+1)}` of Corollary 2.6.12 has exponent
below `2`, so `ψ₂⁻¹` of it is integrable at `0`. The constants are the library's. -/
theorem uniformEntropyIntegral_le_of_tendsto_sconv {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) {V : ℕ} (hV0 : 0 < V)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    uniformEntropyIntegral 𝓕 G θ ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2) * θ +
        Real.sqrt (vcHullEntropyConst V) * ((V : ℝ) + 1) * θ ^ (1 / ((V : ℝ) + 1))) := by
  set K := vcHullEntropyConst V with hKdef
  have hK0 : 0 ≤ K := vcHullEntropyConst_nonneg hV0
  have hV1 : (0 : ℝ) < (V : ℝ) + 1 := by positivity
  set p : ℝ := 2 * V / (V + 1 : ℝ) with hpdef
  have hq : 1 - p / 2 = 1 / ((V : ℝ) + 1) := by
    rw [hpdef]; field_simp; ring
  have hs : p / 2 < 1 := by
    have : 0 < 1 / ((V : ℝ) + 1) := by positivity
    linarith
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  set Q := empiricalMeasure y
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (by simp [Q, empiricalMeasure_zero]) hy
    · exact h
  have := isProbabilityMeasure_empiricalMeasure y hn
  have hint : Integrable (fun x => G x ^ 2) Q := integrable_empiricalMeasure y (hGm.pow_const 2)
  have hmem : MemLp G 2 Q := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).2 hint
  have hpt : ∀ u ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (lpPackingNumber 2 Q
      ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2)) +
        ENNReal.ofReal (Real.sqrt K) * ENNReal.ofReal (u ^ (-(p / 2))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2.trans hθ1
    obtain ⟨M, hM, hlog⟩ := lpPackingNumber_le_of_tendsto_sconv (Q := Q) hGm hG0 hmem h𝓖m h𝓖G
      hV0 hV h𝓕 hu0 hu1
    have hM' : (lpPackingNumber 2 Q ((u * (eLpNorm G 2 Q).toReal).toNNReal : ℝ≥0∞) 𝓕 : ℝ≥0∞)
        ≤ (M : ℝ≥0∞) := by
      have h := ENat.toENNReal_le.2 hM
      rw [ENat.toENNReal_coe] at h
      exact h
    refine (youngInv_mono _ hM').trans ?_
    rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top M), ENNReal.toReal_natCast,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hupow : u ^ (-(p / 2)) = Real.sqrt (u ^ (-p)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
      congr 1
      ring
    have hupow' : (1 / u) ^ p = u ^ (-p) := by
      rw [one_div, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le]
    rw [hupow, ← Real.sqrt_mul hK0, ← Real.sqrt_eq_rpow]
    rw [hupow'] at hlog
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hKu : 0 ≤ K * u ^ (-p) := mul_nonneg hK0 (Real.rpow_nonneg hu0.le _)
    have hkey : Real.log (1 + (M : ℝ)) ≤ Real.log 2 + K * u ^ (-p) := by
      rcases Nat.eq_zero_or_pos M with hM0 | hM0
      · rw [hM0]
        simp only [Nat.cast_zero, add_zero, Real.log_one]
        linarith
      · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
        have h1 : Real.log (1 + (M : ℝ)) ≤ Real.log (2 * M) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity)] at h1
        linarith
    calc Real.sqrt (Real.log (1 + (M : ℝ))) ≤ Real.sqrt (Real.log 2 + K * u ^ (-p)) :=
          Real.sqrt_le_sqrt hkey
      _ ≤ Real.sqrt (Real.log 2) + Real.sqrt (K * u ^ (-p)) :=
          sqrt_add_le_add_sqrt hlog2 hKu
  have hmeas : Measurable fun u : ℝ => ENNReal.ofReal (u ^ (-(p / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  calc sampleEntropyIntegral 𝓕 G y θ
      ≤ ∫⁻ u in Ioc (0 : ℝ) θ, (ENNReal.ofReal (Real.sqrt (Real.log 2)) +
          ENNReal.ofReal (Real.sqrt K) * ENNReal.ofReal (u ^ (-(p / 2)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2)) * ENNReal.ofReal θ +
          ENNReal.ofReal (Real.sqrt K) *
            ENNReal.ofReal (θ ^ (1 - p / 2) / (1 - p / 2)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ hmeas, lintegral_Ioc_rpow_neg hs hθ0]
    _ = ENNReal.ofReal (Real.sqrt (Real.log 2) * θ +
          Real.sqrt K * ((V : ℝ) + 1) * θ ^ (1 / ((V : ℝ) + 1))) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by rw [hq]; positivity), hq]
        congr 1
        field_simp

/-- **A VC-hull class satisfies the uniform entropy condition**: under the hypotheses of
`uniformEntropyIntegral_le_of_tendsto_sconv`, `J(τ, 𝓕 | G) → 0` as `τ ↓ 0`. -/
theorem tendsto_uniformEntropyIntegral_of_tendsto_sconv {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) {V : ℕ} (hV0 : 0 < V)
    (hV : ∀ s : Finset (𝒳 × ℝ), Shatters (subgraph '' 𝓖) s → s.card ≤ V)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x))) :
    Tendsto (uniformEntropyIntegral 𝓕 G) (𝓝[>] 0) (𝓝 0) := by
  set a := Real.sqrt (Real.log 2)
  set b := Real.sqrt (vcHullEntropyConst V) * ((V : ℝ) + 1)
  set q : ℝ := 1 / ((V : ℝ) + 1) with hqdef
  have hq : 0 < q := by positivity
  have hc : Tendsto (fun θ : ℝ => ENNReal.ofReal (a * θ + b * θ ^ q)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun θ : ℝ => a * θ + b * θ ^ q) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun θ : ℝ => a * θ + b * θ ^ q :=
        (continuous_const.mul continuous_id).add
          (continuous_const.mul (Real.continuous_rpow_const hq.le))
      simpa [Real.zero_rpow hq.ne'] using hcont.tendsto (0 : ℝ)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
  exact uniformEntropyIntegral_le_of_tendsto_sconv hGm hG0 h𝓖m h𝓖G hV0 hV h𝓕 hθ.1.le hθ.2.le

/-- A shatter bound for a VC-class, raised to be positive. -/
theorem IsVCClass.exists_pos_bound {α : Type*} {C : Set (Set α)} (h : IsVCClass C) :
    ∃ V : ℕ, 0 < V ∧ ∀ s : Finset α, Shatters C s → s.card ≤ V := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V + 1, Nat.succ_pos V, fun s hs => (hV s hs).trans (Nat.le_succ V)⟩

/-- **The remark on p. 211, `L₂(P)` form, general envelope** (van der Vaart and Wellner 2023,
§2.6.4; the book gives no proof beyond a reference to Corollary 2.6.12). Let `P` be a
probability measure, `𝓖` a VC-subgraph class of measurable functions with measurable envelope
`G ≥ 0`, `P G² < ∞`, and `𝓕` a class each member of which is the pointwise limit of a sequence
in `sconv 𝓖` (a VC-hull class over `𝓖`, p. 207). If `𝓕` is pointwise separable, it satisfies
`IsDonskerL2 P`.

Deviations. The book's remark concerns bounded classes; here `P G² < ∞` for an envelope of the
generating class `𝓖` suffices, and the members of `𝓖` and `G` are assumed measurable. "Suitably
measurable" is the library's pointwise separability, a sufficient condition (stronger than the
`P`-measurability in the book's Theorem 2.5.2). The members of `𝓕` are measurable and
bounded by `G` (`measurable_and_abs_le_of_tendsto_sconv`), so `G` is an envelope of `𝓕`. Proof:
Corollary 2.6.12 (`lpPackingNumber_le_of_tendsto_sconv`) at the empirical measures gives the
uniform entropy condition (`tendsto_uniformEntropyIntegral_of_tendsto_sconv`), and Theorem 2.5.2
(`isDonskerL2_of_uniformEntropy`) applies. -/
theorem isDonskerL2_of_tendsto_sconv {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : IsVCSubgraph 𝓖) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x)
    (hG2 : MemLp G 2 P)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓗) : IsDonskerL2 P 𝓕 := by
  obtain ⟨V, hV0, hV⟩ := IsVCClass.exists_pos_bound h𝓖
  have hfacts : ∀ f ∈ 𝓕, Measurable f ∧ ∀ x, |f x| ≤ G x := fun f hf => by
    obtain ⟨u, hu, hlim⟩ := h𝓕 f hf
    exact measurable_and_abs_le_of_tendsto_sconv hG0 h𝓖m h𝓖G hu hlim
  exact isDonskerL2_of_uniformEntropy (fun f hf => (hfacts f hf).1) hGm
    (fun f hf => (hfacts f hf).2) hG2
    (tendsto_uniformEntropyIntegral_of_tendsto_sconv hGm hG0 h𝓖m h𝓖G hV0 hV h𝓕) hsep

/-- **The remark on p. 211, general envelope** (van der Vaart and Wellner 2023, §2.6.4): under
the hypotheses of `isDonskerL2_of_tendsto_sconv`, a nonempty pointwise separable VC-hull class
`𝓕` over a VC-subgraph class `𝓖` of measurable functions with envelope `G`, `P G² < ∞`, is
`P`-Donsker. See `isDonskerL2_of_tendsto_sconv` for the deviations from the book. -/
theorem isDonsker_of_tendsto_sconv {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (h𝓖 : IsVCSubgraph 𝓖) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {G : 𝒳 → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (h𝓖G : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ G x) (hG2 : MemLp G 2 P)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓗) : IsDonsker P 𝓕 := by
  have hfacts : ∀ f ∈ 𝓕, Measurable f ∧ ∀ x, |f x| ≤ G x := fun f hf => by
    obtain ⟨u, hu, hlim⟩ := h𝓕 f hf
    exact measurable_and_abs_le_of_tendsto_sconv hG0 h𝓖m h𝓖G hu hlim
  exact (isDonskerL2_of_tendsto_sconv h𝓖 h𝓖m hGm hG0 h𝓖G hG2 h𝓕 hsep).isDonsker
    (fun f hf => (hfacts f hf).1) (hG2.integrable one_le_two) (fun f hf => (hfacts f hf).2)

/-- **The remark on p. 211 for bounded VC-hull classes** (van der Vaart and Wellner 2023,
§2.6.4): if `𝓖` is a VC-subgraph class of measurable functions with `|g| ≤ M`, every nonempty
class `𝓕` of pointwise limits of sequences in `sconv 𝓖` that is pointwise separable under `P`
is `P`-Donsker, for every probability measure `P`. This is `isDonsker_of_tendsto_sconv` with the
constant envelope `M`; "suitably measurable" is the library's pointwise separability. -/
theorem isDonsker_of_tendsto_sconv_bounded {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (h𝓖 : IsVCSubgraph 𝓖) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {M : ℝ} (hb : ∀ g ∈ 𝓖, ∀ x, |g x| ≤ M)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv 𝓖) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓗) : IsDonsker P 𝓕 := by
  have hM : 0 ≤ max M 0 := le_max_right _ _
  exact isDonsker_of_tendsto_sconv h𝓖 h𝓖m (G := fun _ => max M 0) measurable_const
    (fun _ => hM) (fun g hg x => (hb g hg x).trans (le_max_left _ _)) (memLp_const _) h𝓕 hsep

/-- The indicators of a class of measurable sets: measurable, with envelope `1`. -/
theorem measurable_and_abs_le_one_of_mem_indicatorClass {𝒞 : Set (Set 𝒳)}
    (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C) {g : 𝒳 → ℝ} (hg : g ∈ indicatorClass 𝒞) :
    Measurable g ∧ ∀ x, |g x| ≤ 1 := by
  obtain ⟨C, hC, rfl⟩ := hg
  refine ⟨measurable_one.indicator (h𝒞m C hC), fun x => ?_⟩
  by_cases hx : x ∈ C <;> simp [hx]

/-- **The remark on p. 211 for VC-hull classes for sets, `L₂(P)` form** (van der Vaart and
Wellner 2023, §2.6.4): let `𝒞` be a VC-class of measurable sets and `𝓕` a class each member of
which is the pointwise limit of a sequence in `sconv {1_C : C ∈ 𝒞}` (`IsVCHullForSets`, with
`𝒞` explicit). If `𝓕` is pointwise separable under `P`, it satisfies `IsDonskerL2 P`, for every
probability measure `P`. The members of `𝓕` take values in `[−1, 1]`. -/
theorem isDonskerL2_of_tendsto_sconv_indicator {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {𝒞 : Set (Set 𝒳)} (h𝒞 : IsVCClass 𝒞) (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv (indicatorClass 𝒞)) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓗) : IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_tendsto_sconv (isVCSubgraph_indicatorClass h𝒞)
    (fun _ hg => (measurable_and_abs_le_one_of_mem_indicatorClass h𝒞m hg).1) measurable_const
    (fun _ => zero_le_one) (fun _ hg => (measurable_and_abs_le_one_of_mem_indicatorClass h𝒞m hg).2)
    (memLp_const 1) h𝓕 hsep

/-- **The remark on p. 211 for VC-hull classes for sets** (van der Vaart and Wellner 2023,
§2.6.4): a nonempty class `𝓕` of pointwise limits of sequences in `sconv {1_C : C ∈ 𝒞}`, `𝒞` a
VC-class of measurable sets, is `P`-Donsker for every probability measure `P` under which it is
pointwise separable (universally Donsker when it is pointwise separable under every `P`, for
example when it is countable). -/
theorem isDonsker_of_tendsto_sconv_indicator {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] {𝒞 : Set (Set 𝒳)} (h𝒞 : IsVCClass 𝒞)
    (h𝒞m : ∀ C ∈ 𝒞, MeasurableSet C)
    (h𝓕 : ∀ f ∈ 𝓕, ∃ u : ℕ → 𝒳 → ℝ, (∀ m, u m ∈ sconv (indicatorClass 𝒞)) ∧
      ∀ x, Tendsto (fun m => u m x) atTop (𝓝 (f x)))
    {𝓗 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P 𝓕 𝓗) : IsDonsker P 𝓕 :=
  isDonsker_of_tendsto_sconv_bounded (M := 1) (isVCSubgraph_indicatorClass h𝒞)
    (fun _ hg => (measurable_and_abs_le_one_of_mem_indicatorClass h𝒞m hg).1)
    (fun _ hg => (measurable_and_abs_le_one_of_mem_indicatorClass h𝒞m hg).2) h𝓕 hsep

/-! ### Non-vacuity: a countable VC-hull class of series of half-line indicators -/

/-- The function `x ↦ ∑ₖ 2^{-(k+1)} 1{x ≤ q + 1/(k+1)}`: the right-continuous nonincreasing step
function with jumps of size `2^{-(k+1)}` at the points `q + 1/(k+1)`. -/
noncomputable def seriesIic (q : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * (Iic (q + 1 / ((k : ℝ) + 1))).indicator 1 x

/-- The partial sums of `seriesIic q` converge to it at every point. -/
theorem tendsto_sum_range_seriesIic (q x : ℝ) :
    Tendsto (fun m => ∑ k ∈ Finset.range m,
      (1 / 2 : ℝ) ^ (k + 1) * (Iic (q + 1 / ((k : ℝ) + 1))).indicator 1 x) atTop
      (𝓝 (seriesIic q x)) := by
  have hs : Summable fun k : ℕ =>
      (1 / 2 : ℝ) ^ (k + 1) * (Iic (q + 1 / ((k : ℝ) + 1))).indicator 1 x := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      ((summable_geometric_two).mul_left (1 / 2))
    · exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    · have hI : (Iic (q + 1 / ((k : ℝ) + 1))).indicator (1 : ℝ → ℝ) x ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => zero_le_one) x
      calc (1 / 2 : ℝ) ^ (k + 1) * (Iic (q + 1 / ((k : ℝ) + 1))).indicator 1 x
          ≤ (1 / 2 : ℝ) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hI (by positivity)
        _ = 1 / 2 * (1 / 2) ^ k := by ring
  exact hs.hasSum.tendsto_sum_nat

/-- The partial sums of `seriesIic q` lie in `sconv` of the half-line indicators: the weights
`2^{-(k+1)}`, `k < m`, sum to at most `1`. -/
theorem sum_range_seriesIic_mem_sconv (q : ℝ) (m : ℕ) :
    (fun x => ∑ k ∈ Finset.range m,
      (1 / 2 : ℝ) ^ (k + 1) * (Iic (q + 1 / ((k : ℝ) + 1))).indicator 1 x) ∈
      sconv (indicatorClass (Set.range (Set.Iic : ℝ → Set ℝ))) := by
  refine ⟨m, fun i => (1 / 2 : ℝ) ^ ((i : ℕ) + 1),
    fun i => (Iic (q + 1 / (((i : ℕ) : ℝ) + 1))).indicator 1,
    fun i => ⟨_, ⟨_, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp_rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ _)]
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1)) m]
    have h := sum_geometric_two_le m
    have he : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) =
        1 / 2 * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    linarith
  · funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ (i + 1) *
      (Iic (q + 1 / ((i : ℝ) + 1))).indicator 1 x) m).symm

omit [MeasurableSpace 𝒳] in
/-- A member of `sconv` of a class of indicators takes finitely many values: at each point it is
the sum of the weights over the sets containing that point. -/
theorem finite_range_of_mem_sconv_indicatorClass {𝒞 : Set (Set 𝒳)} {f : 𝒳 → ℝ}
    (hf : f ∈ sconv (indicatorClass 𝒞)) : (Set.range f).Finite := by
  classical
  obtain ⟨m, a, g, hg, -, rfl⟩ := hf
  choose C _ hCg using hg
  refine ((Finset.univ.powerset.image fun S : Finset (Fin m) => ∑ i ∈ S, a i).finite_toSet).subset
    ?_
  rintro _ ⟨x, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨Finset.univ.filter fun i => x ∈ C i,
    Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩)
  rw [Finset.sum_filter, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hCg i]
  by_cases hx : x ∈ C i <;> simp [hx]

/-- `∑_{k<n} 2^{-(k+1)} = 1 − 2^{-n}`. -/
theorem sum_range_half_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The value of `seriesIic q` at the jump point `q + 1/(n+1)`: `1 − 2^{-(n+1)}`. -/
theorem seriesIic_apply_add (q : ℝ) (n : ℕ) :
    seriesIic q (q + 1 / ((n : ℝ) + 1)) = 1 - (1 / 2) ^ (n + 1) := by
  have hind : ∀ k : ℕ, (Iic (q + 1 / ((k : ℝ) + 1))).indicator (1 : ℝ → ℝ)
      (q + 1 / ((n : ℝ) + 1)) = if k ≤ n then 1 else 0 := by
    intro k
    have hiff : q + 1 / ((n : ℝ) + 1) ≤ q + 1 / ((k : ℝ) + 1) ↔ k ≤ n := by
      rw [add_le_add_iff_left, one_div_le_one_div (by positivity) (by positivity),
        add_le_add_iff_right, Nat.cast_le]
    by_cases hk : k ≤ n
    · rw [Set.indicator_of_mem (show _ ∈ Iic _ from hiff.2 hk), ite_eq_left hk, Pi.one_apply]
    · rw [Set.indicator_of_notMem (show _ ∉ Iic _ from fun h => hk (hiff.1 h)), ite_eq_right hk]
  unfold seriesIic
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
      rw [hind, ite_eq_right (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk), mul_zero],
    ← sum_range_half_pow_succ]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hind, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), mul_one]

/-- `seriesIic q` is not in `sconv` of the half-line indicators: it takes the infinitely many
values `1 − 2^{-(n+1)}`, while members of that `sconv` take finitely many values
(`finite_range_of_mem_sconv_indicatorClass`). -/
theorem seriesIic_notMem_sconv (q : ℝ) :
    seriesIic q ∉ sconv (indicatorClass (Set.range (Set.Iic : ℝ → Set ℝ))) := by
  intro h
  have hinj : Function.Injective fun n : ℕ => (1 : ℝ) - (1 / 2) ^ (n + 1) := by
    intro m n hmn
    have he : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ (n + 1) := by
      have := hmn
      simp only at this
      linarith
    have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) he
    omega
  refine Set.infinite_range_of_injective hinj
    ((finite_range_of_mem_sconv_indicatorClass h).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨q + 1 / ((n : ℝ) + 1), seriesIic_apply_add q n⟩

/-- **Non-vacuity of the p. 211 remark.** For every probability measure `P` on `ℝ`, the countable
class of the functions `x ↦ ∑ₖ 2^{-(k+1)} 1{x ≤ q + 1/(k+1)}`, `q ∈ ℚ`, is `P`-Donsker, through
`isDonsker_of_tendsto_sconv_indicator`: the hypotheses of the remark hold. Each member is the
pointwise limit of its partial sums, which lie in `sconv` of the indicators of the VC-class of
half-lines `(−∞, t]`, and is itself not in that `sconv` (`seriesIic_notMem_sconv`); the class is
countable, hence pointwise separable under every `P`. The class consists of translates of one
nonincreasing function, so its subgraphs form a chain and it is itself a VC-subgraph class,
covered by Theorem 2.6.8; it does not show that the sequential closure is needed in general. -/
theorem isDonsker_seriesIicClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonsker P (Set.range fun q : ℚ => seriesIic (q : ℝ)) := by
  set 𝓕 := Set.range fun q : ℚ => seriesIic (q : ℝ) with h𝓕
  have : Nonempty 𝓕 := ⟨⟨_, 0, rfl⟩⟩
  have hsep : IsPointwiseSeparable P 𝓕 𝓕 :=
    isPointwiseSeparable_of_forall subset_rfl (Set.countable_range _) fun f hf =>
      ⟨fun _ => f, fun _ => hf, by simp, fun _ => tendsto_const_nhds⟩
  refine isDonsker_of_tendsto_sconv_indicator isVCClass_Iic ?_ ?_ hsep
  · rintro _ ⟨t, rfl⟩
    exact measurableSet_Iic
  · rintro _ ⟨q, rfl⟩
    exact ⟨fun m x => ∑ k ∈ Finset.range m,
        (1 / 2 : ℝ) ^ (k + 1) * (Iic ((q : ℝ) + 1 / ((k : ℝ) + 1))).indicator 1 x,
      fun m => sum_range_seriesIic_mem_sconv (q : ℝ) m,
      fun x => tendsto_sum_range_seriesIic (q : ℝ) x⟩

end EmpiricalProcess
