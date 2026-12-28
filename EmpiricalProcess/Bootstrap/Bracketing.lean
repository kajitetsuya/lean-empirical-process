/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.AlmostSure
import EmpiricalProcess.Bracketing.L2Donsker
import EmpiricalProcess.Donsker.Rademacher
import EmpiricalProcess.Symmetrization.Desymmetrization

/-!
# The empirical bootstrap for classes with finite bracketing integral

van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494 (first clause), and
Theorem 3.7.2, (i) ⇒ (iii), p. 494 (first clause, in the weaker almost sure form of
`Bootstrap/AlmostSure.lean`), for pointwise measurable classes (Example 2.3.4, p. 174) with
finite `L₂(P)` bracketing integral `J_[](1, 𝓕, L₂(P)) < ∞`, which are Donsker by Theorem 2.5.6
(p. 194); the bracketing condition (2.5.5) of Theorem 2.5.6 implies `J_[](1, 𝓕, L₂(P)) < ∞`
(`l2BracketingIntegral_one_ne_top_of_sqrtLog`). Here `J_[](1, 𝓕, L₂(P))` denotes the library's
`l2BracketingIntegral P 1 𝓕 = ∫₀¹ √(1 + log N_[](ε, 𝓕, L₂(P))) dε`, the nonstandardized integral
written `J̃_[]` on p. 338 (the book's `J_[]` is normalized by the envelope); finiteness is
equivalent when `‖F‖_{P,2} > 0`. Condition (i) of the theorems is replaced by this sufficient
condition. This is the bracketing counterpart of
`Bootstrap/VC.lean`. As there, the second clause of (iii) (asymptotic measurability of `Ĝₙ`
jointly in the data and the weights, resp. the outer-cover statement of Theorem 3.7.2) is not
formalized; only the conditional law of `Ĝₙ` given the data is modelled.

The bootstrap theorems `tendsto_measure_dBL_bootLawLInf` and `ae_tendsto_dBL_bootLawLInf` take
finite `L₂(P)` nets (`hnet`), a square-integrable envelope and the Rademacher asymptotic
equicontinuity in mean `hrad`; their `exists_weakConv_…` forms take in addition the asymptotic
equicontinuity of `𝔾ₙ` in probability (`haec`) and produce the limit `ν`. Under the bracketing
condition all of these are discharged: the envelope and `hnet` by
`exists_envelope_of_l2BracketingIntegral_ne_top` and
`exists_finite_net_of_l2BracketingIntegral_ne_top`, `haec` by
`eventually_measure_empProc_le_of_l2Bracketing_sample` (so `ν` is supplied by the library's
Donsker theorem `exists_weakConv_empProcLInf`), and `hrad` here. Pointwise measurability of `𝓕`
remains a hypothesis; it is not implied by the bracketing condition, and the book assumes only
that the members of `𝓕` are measurable (no measurability of the class) in Theorems 2.5.6, 3.7.1
and 3.7.2.

## The Rademacher hypothesis

The route to `hrad` is not taken from the book, whose proof of Theorem 3.7.1 works from the
Donsker property through the multiplier inequalities of §2.9. With `𝓕_δ = {f − g : f, g ∈ 𝓕,
‖f − g‖_{P,2} < δ}`:
1. *Mean bound* (`exists_eventually_outerLIntegral_empProcSup_closeDiffs_le`): for every `ε > 0`
   there is `δ > 0` with `E*‖𝔾ₙ‖_{𝓕_δ} ≤ ε` for all large `n`. This is the mean bound inside
   the library's proof of Theorem 2.5.6 (`eventually_measure_empProc_le_of_l2Bracketing`, which
   only exports the probability form obtained by Markov's inequality): truncation of `𝓕_δ` at
   `a√n` and Theorem 2.14.17′ (p. 338) for the truncated, uniformly bounded part, as derived in
   the library from Theorem 2.14.18′ (p. 339)
   (`outerLIntegral_empProcSup_le_l2Bracketing_of_bounded`), plus a tail term. The proof is
   repeated here, with the same constants, up to that point.
2. *Desymmetrization* (Lemma 2.3.6, p. 175, left inequality, `Φ(x) = x`;
   `outerLIntegral_symmetrizedSupCentered_le`):
   `E* sup_{𝓕_δ} |k⁻¹ ∑ eᵢ (h(Xᵢ) − P h)| ≤ 2 E*‖ℙₖ − P‖_{𝓕_δ}`.
3. *Centering* (the library's own step): `|P h| ≤ ‖h‖_{P,2} < δ` on `𝓕_δ` and
   `E_e |k^{-1/2} ∑ eᵢ| ≤ 1`, so the uncentred Rademacher average of `radSupMean` exceeds
   `√k` times the centered one by at most `δ`
   (`lintegral_radSupMean_pairDiff_le_two_mul_outerLIntegral`:
   `E E_e sup_{𝓕_δ} |k^{-1/2} ∑ eᵢ h(Xᵢ)| ≤ 2 E*‖𝔾ₖ‖_{𝓕_δ} + δ` on `(𝒳ᵏ, Pᵏ)`).
4. *Transfer* to an i.i.d. sequence on `Ω` through the countable subclass of a pointwise
   measurable class, as in `Bootstrap/VC.lean`.

The constants (`ε/4`, `δ ≤ ε/2`, and the constants `480` and `120` of step 1) are the
library's own.

## Main results

* `exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing_pi`: `hrad` on the product space,
  for any class of measurable functions with `J_[](1, 𝓕, L₂(P)) < ∞`.
* `exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing`: `hrad` for an i.i.d. sequence and
  a pointwise measurable class.
* `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_l2Bracketing`,
  `exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_l2Bracketing`: Donsker theorem and
  bootstrap in probability, resp. almost surely, with a given square-integrable envelope; the
  `exists_envelope_…` forms need no envelope hypothesis.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The empirical process in mean -/

/-- **Asymptotic equicontinuity in mean under the bracketing condition** (the mean bound in
the library's proof of Theorem 2.5.6, p. 194, via Theorem 2.14.17′, p. 338): if `𝓕` consists
of measurable functions and `J_[](1, 𝓕, L₂(P)) < ∞`, then for every `ε > 0` there is `δ > 0`
with `E*‖𝔾ₙ‖_{𝓕_δ} ≤ ε` for all large `n`, where `𝓕_δ = closeDiffs P 𝓕 δ` and `E*` is the
outer integral on `(𝒳ⁿ, Pⁿ)`. The proof repeats that of
`eventually_measure_empProc_le_of_l2Bracketing` up to its final Markov step (truncation at
`a√n` with the library's constants). -/
theorem exists_eventually_outerLIntegral_empProcSup_closeDiffs_le (P : Measure 𝒳)
    [IsProbabilityMeasure P] {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    (hJ : l2BracketingIntegral P 1 F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (closeDiffs P F δ)) ≤
        ENNReal.ofReal ε := by
  -- the envelope
  obtain ⟨G, hGm, hG0, hG2, hFG⟩ := exists_envelope_of_l2BracketingNumber_ne_top (P := P)
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) one_pos hJ one_pos)
  have hdiff : ∀ f ∈ F, ∀ g ∈ F, ∀ z, |(f - g) z| ≤ 2 * G z := fun f hf g hg z => by
    have h1 := hFG f hf z
    have h2 := hFG g hg z
    calc |(f - g) z| = |f z - g z| := rfl
      _ ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  set k : ℝ := 2 * Real.sqrt 2 with hkdef
  have hk : 0 < k := by positivity
  -- the radius `δ`
  have hlim := tendsto_bracketingIntegral_zero (adm := L2Admissible P) (size := l2BracketSize P)
    hJ one_pos
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (480 * k)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ, hJδ, hδ0⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
    self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  set J := l2BracketingIntegral P δ F with hJdef
  have hJδ' : J < ENNReal.ofReal (ε / (480 * k)) := hJδ
  have hJne : J ≠ ⊤ := ne_top_of_lt hJδ'
  set Jr := J.toReal with hJrdef
  have hJr0 : 0 ≤ Jr := ENNReal.toReal_nonneg
  have hJeq : J = ENNReal.ofReal Jr := (ENNReal.ofReal_toReal hJne).symm
  have hJr : Jr ≤ ε / (480 * k) := by
    have := hJδ'.le
    rw [hJeq] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  set a : ℝ := δ ^ 2 / (2 * k * (Jr + 1)) with hadef
  have ha : 0 < a := by positivity
  refine ⟨δ, hδ0, ?_⟩
  have htail := tendsto_sqrt_mul_lintegral_tail (P := P) (hGm.const_mul 2) (hG2.const_mul 2) ha
  beta_reduce at htail
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity)), eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  set K := a * Real.sqrt n with hKdef
  have hK : 0 < K := mul_pos ha hsn
  set c := (2 * K)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  set H := truncLow G K '' closeDiffs P F δ with hHdef
  have hsetm : MeasurableSet {z | K < 2 * G z} := measurableSet_lt measurable_const
    (hGm.const_mul 2)
  set qE : 𝒳 → ℝ≥0∞ := {z | K < 2 * G z}.indicator (fun z => ENNReal.ofReal (2 * G z))
    with hqEdef
  have hqEm : Measurable qE :=
    (ENNReal.measurable_ofReal.comp (hGm.const_mul 2)).indicator hsetm
  set Bd : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt n) *
    ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) + ∫⁻ z, qE z ∂P) with hBddef
  set M : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ h ∈ closeDiffs P F δ,
    ENNReal.ofReal |empProc P h y| with hMdef
  have hmemCD : ∀ h ∈ closeDiffs P F δ, Measurable h ∧ (∀ z, |h z| ≤ 2 * G z) ∧
      eLpNorm h 2 P < ENNReal.ofReal δ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    exact ⟨(hFm _ hp1).sub (hFm _ hp2), hdiff _ hp1 _ hp2, hp3⟩
  have hG1 : Integrable (fun z => 2 * G z) P := (hG2.const_mul 2).integrable one_le_two
  have hqI : Integrable ({z | K < 2 * G z}.indicator (fun z => 2 * G z)) P :=
    hG1.indicator hsetm
  -- the pointwise decomposition
  have hMle : ∀ y, M y ≤ ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y := by
    intro y
    refine iSup₂_le fun h hh => ?_
    obtain ⟨hhm, hhb, -⟩ := hmemCD h hh
    have hlow_i : Integrable (truncLow G K h) P :=
      (integrable_const (1 / 2 : ℝ)).mono' (measurable_truncLow hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncLow_le hK hhb z)
    have hhigh_i : Integrable (truncHigh G K h) P :=
      hqI.mono' (measurable_truncHigh hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncHigh_le hhb z)
    have hsplit : empProc P h y =
        2 * K * empProc P (truncLow G K h) y + empProc P (truncHigh G K h) y := by
      have : h = (fun z => 2 * K * truncLow G K h z) + truncHigh G K h := by
        funext z
        simp only [Pi.add_apply]
        exact (truncLow_add_truncHigh G hK h z).symm
      rw [empProc_congr P this y, empProc_add P (hlow_i.const_mul _) hhigh_i,
        empProc_const_mul]
    have hlow : ENNReal.ofReal |empProc P (truncLow G K h) y| ≤ empProcSup P H y :=
      le_iSup₂_of_le (truncLow G K h) (mem_image_of_mem _ hh) le_rfl
    have hhigh : ENNReal.ofReal |empProc P (truncHigh G K h) y| ≤ Bd y := by
      refine (ofReal_abs_empProc_le hhigh_i hqI (fun z => abs_truncHigh_le hhb z) y).trans
        (le_of_eq ?_)
      simp only [hBddef, hqEdef, ofReal_indicator_two_mul]
    rw [hsplit]
    calc ENNReal.ofReal |2 * K * empProc P (truncLow G K h) y + empProc P (truncHigh G K h) y|
        ≤ ENNReal.ofReal (2 * K * |empProc P (truncLow G K h) y| +
            |empProc P (truncHigh G K h) y|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (le_of_eq ?_))
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
      _ = ENNReal.ofReal (2 * K) * ENNReal.ofReal |empProc P (truncLow G K h) y| +
            ENNReal.ofReal |empProc P (truncHigh G K h) y| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y :=
          add_le_add (mul_le_mul_of_nonneg_left hlow zero_le) hhigh
  -- the truncated part
  have hHb : ∀ h' ∈ H, Measurable h' ∧ (∀ z, |h' z| ≤ 1 / 2) ∧
      eLpNorm h' 2 P ≤ ENNReal.ofReal (c * δ) := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hhm, hhb, hhδ⟩ := hmemCD h hh
    refine ⟨measurable_truncLow hGm K hhm, abs_truncLow_le hK hhb, ?_⟩
    calc eLpNorm (truncLow G K h) 2 P ≤ ENNReal.ofReal c * eLpNorm h 2 P :=
          eLpNorm_truncLow_le hGm hK hhm
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal δ := mul_le_mul_of_nonneg_left hhδ.le zero_le
      _ = ENNReal.ofReal (c * δ) := (ENNReal.ofReal_mul hc.le).symm
  have hA := outerLIntegral_empProcSup_le_l2Bracketing_of_bounded P H hn0 (mul_pos hc hδ0) hHb
  have hsub : H ⊆ truncDiffs G K F := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hp1, hp2, -⟩ := hp
    exact ⟨p, Set.mem_prod.2 ⟨hp1, hp2⟩, rfl⟩
  have hJH : l2BracketingIntegral P (c * δ) H ≤ ENNReal.ofReal (k * c * Jr) := by
    calc l2BracketingIntegral P (c * δ) H ≤ l2BracketingIntegral P (c * δ) (truncDiffs G K F) :=
          bracketingIntegral_mono_set (adm := L2Admissible P) (size := l2BracketSize P) hsub
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * c) * J :=
          l2BracketingIntegral_truncDiffs_le hGm hK F hδ0
      _ = ENNReal.ofReal (k * c * Jr) := by
          rw [hJeq, ← ENNReal.ofReal_mul (by positivity)]
  set A := k * c * Jr with hAdef
  set D := (c * δ) ^ 2 * Real.sqrt n with hDdef
  have hD : 0 < D := by positivity
  have hSH : outerLIntegral Pn (empProcSup P H) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal A * (1 + ENNReal.ofReal A / ENNReal.ofReal D) :=
    hA.trans (by gcongr)
  have h120 : ((120 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 120 := by norm_num
  have hreal : 2 * K * (120 * A * (1 + A / D)) ≤ ε / 2 := by
    have e1 : 2 * K * A = k * Jr := by
      rw [hAdef, hcdef]; field_simp
    have e2 : A / D = Jr / (Jr + 1) := by
      rw [hAdef, hDdef, hcdef, hKdef, hadef]
      have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp
    have e3 : Jr / (Jr + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have : 2 * K * (120 * A * (1 + A / D)) = 120 * (k * Jr) * (1 + Jr / (Jr + 1)) := by
      rw [← e1, e2]; ring
    rw [this]
    have h4 : Jr * (480 * k) ≤ ε := (le_div_iff₀ (by positivity)).1 hJr
    have h5 : 120 * (k * Jr) * (1 + Jr / (Jr + 1)) ≤ 120 * (k * Jr) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmain : ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup P H) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hSH zero_le).trans (le_of_eq_of_le ?_
      (ENNReal.ofReal_le_ofReal hreal))
    rw [h120, ← ENNReal.ofReal_div_of_pos hD, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- the tail
  have hBdm : Measurable Bd :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hqEm.comp (measurable_pi_apply i))).add measurable_const)
  have hBd : ∫⁻ y, Bd y ∂Pn ≤ ENNReal.ofReal (ε / 2) := by
    have hm : Measurable fun y : Fin n → 𝒳 => (n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => hqEm.comp (measurable_pi_apply i))
    have hcalc : ∫⁻ y, Bd y ∂Pn = 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂P) := by
      show ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) +
          ∫⁻ z, qE z ∂P) ∂Pn = _
      rw [lintegral_const_mul _ (hm.add_const _),
        lintegral_add_right _ measurable_const, lintegral_pi_mean P hqEm hn0, lintegral_const,
        measure_univ, mul_one]
      ring
    rw [hcalc]
    calc 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂P) ≤ 2 * ENNReal.ofReal (ε / 4) :=
          mul_le_mul_of_nonneg_left hn zero_le
      _ = ENNReal.ofReal (ε / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
          ring_nf
  calc outerLIntegral Pn M
      ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y) :=
        outerLIntegral_mono hMle
    _ ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup P H y) +
          outerLIntegral Pn Bd := outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup P H) + ∫⁻ y, Bd y ∂Pn :=
        add_le_add (outerLIntegral_const_mul_le _ _)
          (le_of_eq (outerLIntegral_of_measurable hBdm))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hmain hBd
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-! ### Outer integrals of sections -/

/-- On a product of finite measures, the outer integral of the integrated sections is at most
the outer integral on the product: a measurable majorant on the product integrates sectionwise
to a measurable majorant on the first factor (Tonelli's theorem). -/
theorem outerLIntegral_lintegral_le_outerLIntegral_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : α × β → ℝ≥0∞) :
    outerLIntegral μ (fun a => ∫⁻ b, T (a, b) ∂ν) ≤ outerLIntegral (μ.prod ν) T := by
  set U := measurableCover (μ.prod ν) T
  have hUm : Measurable U := measurable_measurableCover _ T
  calc outerLIntegral μ (fun a => ∫⁻ b, T (a, b) ∂ν)
      ≤ ∫⁻ a, ∫⁻ b, U (a, b) ∂ν ∂μ :=
        outerLIntegral_le_lintegral hUm.lintegral_prod_right' fun a =>
          lintegral_mono fun b => le_measurableCover _ T (a, b)
    _ = ∫⁻ p, U p ∂(μ.prod ν) := (lintegral_prod U hUm.aemeasurable).symm
    _ = outerLIntegral (μ.prod ν) T := (outerLIntegral_eq_lintegral_measurableCover T).symm

/-! ### The Rademacher average and the centered symmetrized supremum -/

/-- `E_e |k^{-1/2} ∑_{i<k} eᵢ| ≤ 1`, from `E_e |∑ eᵢ aᵢ| ≤ ‖a‖` with `a = (1, …, 1)`. -/
theorem lintegral_ofReal_abs_sum_boolSign_le (k : ℕ) :
    ∫⁻ e, ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i)| ∂(rademacherMeasure k) ≤ 1 := by
  set a : EuclideanSpace ℝ (Fin k) := (WithLp.equiv 2 (Fin k → ℝ)).symm fun _ => 1
  have hai : ∀ i, a i = 1 := fun i => rfl
  have ha : ‖a‖ = √(k : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    simp [hai]
  have hc : 0 ≤ (√(k : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  calc ∫⁻ e, ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i)| ∂(rademacherMeasure k)
      = ∫⁻ e, ENNReal.ofReal (√(k : ℝ))⁻¹ * ‖∑ i, boolSign (e i) * a i‖ₑ
          ∂(rademacherMeasure k) := lintegral_congr fun e => by
        simp only [hai, mul_one]
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc, abs_mul, abs_of_nonneg hc]
    _ = ENNReal.ofReal (√(k : ℝ))⁻¹ * ∫⁻ e, ‖∑ i, boolSign (e i) * a i‖ₑ
          ∂(rademacherMeasure k) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (√(k : ℝ))⁻¹ * ‖a‖ₑ := by gcongr; exact lintegral_enorm_sum_boolSign_le a
    _ = ENNReal.ofReal ((√(k : ℝ))⁻¹ * √(k : ℝ)) := by
        rw [← ofReal_norm, ha, ← ENNReal.ofReal_mul hc]
    _ ≤ 1 := by
        refine ENNReal.ofReal_le_one.2 ?_
        by_cases h0 : √(k : ℝ) = 0
        · simp [h0]
        · rw [inv_mul_cancel₀ h0]

/-- **Removing the centering from the symmetrized supremum**: if `|P h| ≤ c` for every
`h ∈ 𝓗`, then at every sample `y` of size `k`,
`E_e sup_{h ∈ 𝓗} |k^{-1/2} ∑ eᵢ h(yᵢ)| ≤ √k E_e sup_{h ∈ 𝓗} |k⁻¹ ∑ eᵢ (h(yᵢ) − P h)| + c`,
since `E_e |k^{-1/2} ∑ eᵢ| ≤ 1`. -/
theorem radSupMean_le_symmetrizedSupCentered (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) {c : ℝ≥0∞}
    (hc : ∀ h ∈ 𝓗, ENNReal.ofReal |∫ z, h z ∂P| ≤ c) {k : ℕ} (y : Fin k → 𝒳) :
    radSupMean 𝓗 y ≤ ENNReal.ofReal (√(k : ℝ)) * ∫⁻ e,
        symmetrizedSupCentered 𝓗 k (fun _ f => ∫ z, f z ∂P) (y, e) ∂(rademacherMeasure k) +
      c := by
  set ρ := rademacherMeasure k
  set S := fun e : Fin k → Bool =>
    symmetrizedSupCentered 𝓗 k (fun _ f => ∫ z, f z ∂P) (y, e)
  set R := fun e : Fin k → Bool => ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i)|
  have hpt : ∀ e : Fin k → Bool, (⨆ h ∈ 𝓗,
      ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i)|) ≤
        ENNReal.ofReal (√(k : ℝ)) * S e + c * R e := by
    intro e
    refine iSup₂_le fun h hh => ?_
    set m := ∫ z, h z ∂P
    set A := ∑ i, boolSign (e i) * h (y i)
    set B := ∑ i, boolSign (e i)
    have hid : (√(k : ℝ))⁻¹ * A =
        √(k : ℝ) * ((k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (h (y i) - m)) +
          m * ((√(k : ℝ))⁻¹ * B) := by
      have h1 : ∑ i, boolSign (e i) * (h (y i) - m) = A - m * B := by
        simp only [A, B, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : √(k : ℝ) * (k : ℝ)⁻¹ = (√(k : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
      rw [h1, ← mul_assoc, h2]
      ring
    have hS : ‖(k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (h (y i) - m)‖ₑ ≤ S e :=
      le_iSup₂_of_le (f := fun (f : 𝒳 → ℝ) _ =>
        ‖(k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (f (y i) - ∫ z, f z ∂P)‖ₑ) h hh le_rfl
    rw [hid]
    calc ENNReal.ofReal |√(k : ℝ) * ((k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (h (y i) - m)) +
          m * ((√(k : ℝ))⁻¹ * B)|
        ≤ ENNReal.ofReal (√(k : ℝ) * |(k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (h (y i) - m)| +
            |m| * |(√(k : ℝ))⁻¹ * B|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (le_of_eq ?_))
          rw [abs_mul, abs_mul m, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal (√(k : ℝ)) *
            ‖(k : ℝ)⁻¹ * ∑ i, boolSign (e i) * (h (y i) - m)‖ₑ +
            ENNReal.ofReal |m| * R e := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
            Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (√(k : ℝ)) * S e + c * R e := by
          gcongr
          exact hc h hh
  have hR : ∫⁻ e, R e ∂ρ ≤ 1 := lintegral_ofReal_abs_sum_boolSign_le k
  have hSm : Measurable S := measurable_of_countable _
  rw [radSupMean, ← lintegral_rademacherMeasure_eq_unifAvg]
  calc ∫⁻ e, (⨆ h ∈ 𝓗,
        ENNReal.ofReal |(√(k : ℝ))⁻¹ * ∑ i, boolSign (e i) * h (y i)|) ∂ρ
      ≤ ∫⁻ e, (ENNReal.ofReal (√(k : ℝ)) * S e + c * R e) ∂ρ := lintegral_mono hpt
    _ = ENNReal.ofReal (√(k : ℝ)) * ∫⁻ e, S e ∂ρ + c * ∫⁻ e, R e ∂ρ := by
        rw [lintegral_add_left (hSm.const_mul _), lintegral_const_mul _ hSm,
          lintegral_const_mul _ (measurable_of_countable _)]
    _ ≤ ENNReal.ofReal (√(k : ℝ)) * ∫⁻ e, S e ∂ρ + c := by
        gcongr
        calc c * ∫⁻ e, R e ∂ρ ≤ c * 1 := by gcongr
          _ = c := mul_one c

/-- `‖𝔾ₖ‖_𝓗 = √k ‖ℙₖ − P‖_𝓗`. -/
theorem empProcSup_eq_ofReal_sqrt_mul_empiricalSup (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) {k : ℕ}
    (y : Fin k → 𝒳) :
    empProcSup P 𝓗 y = ENNReal.ofReal (√(k : ℝ)) * empiricalSup P 𝓗 k y := by
  simp only [empProcSup, empiricalSup, ENNReal.mul_iSup]
  refine iSup_congr fun h => iSup_congr fun _ => ?_
  have h2 : √(k : ℝ) * (k : ℝ)⁻¹ = (√(k : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ←
    abs_of_nonneg (Real.sqrt_nonneg (k : ℝ)), ← abs_mul, ← mul_assoc, h2, empProc]

/-- `pairDiff 𝓕 P δ` is the class `𝓕_δ = closeDiffs P 𝓕 δ`. -/
theorem pairDiff_eq_closeDiffs (𝓕 : Set (𝒳 → ℝ)) (P : Measure 𝒳) (δ : ℝ) :
    pairDiff 𝓕 P δ = closeDiffs P 𝓕 δ := by
  ext h
  constructor
  · rintro ⟨f, hf, g, hg, hfg, rfl⟩
    exact ⟨(f, g), ⟨hf, hg, hfg⟩, rfl⟩
  · rintro ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    exact ⟨p.1, hp1, p.2, hp2, hp3, rfl⟩

/-- `|P h| ≤ ‖h‖_{P,1} ≤ ‖h‖_{P,2}` for a probability measure. -/
theorem ofReal_abs_integral_le_eLpNorm_two (P : Measure 𝒳) [IsProbabilityMeasure P]
    {h : 𝒳 → ℝ} (hh : AEStronglyMeasurable h P) :
    ENNReal.ofReal |∫ z, h z ∂P| ≤ eLpNorm h 2 P := by
  rw [← Real.eNorm_eq_ofReal_abs]
  calc ‖∫ z, h z ∂P‖ₑ ≤ ∫⁻ z, ‖h z‖ₑ ∂P := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm h 1 P := (eLpNorm_one_eq_lintegral_eNorm hh).symm
    _ ≤ eLpNorm h 2 P := eLpNorm_le_eLpNorm_of_exponent_le one_le_two

/-- **The Rademacher average of `𝓕_δ` in mean is controlled by the empirical process**
(desymmetrization, Lemma 2.3.6, p. 175, left inequality with `Φ(x) = x`): on the product space
`(𝒳ᵏ, Pᵏ)`, for a class of measurable functions in `L₂(P)`,
`E E_e sup_{𝓕_δ} |k^{-1/2} ∑ eᵢ h(yᵢ)| ≤ 2 E*‖𝔾ₖ‖_{𝓕_δ} + δ`. The term `δ` bounds the
centering, `|P h| ≤ ‖h‖_{P,2} < δ` on `𝓕_δ`, with `E_e |k^{-1/2} ∑ eᵢ| ≤ 1`. The lower
integral on the left is the ordinary integral when the integrand is measurable. -/
theorem lintegral_radSupMean_pairDiff_le_two_mul_outerLIntegral (P : Measure 𝒳)
    [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ)
    (k : ℕ) :
    ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
      2 * outerLIntegral (Measure.pi fun _ : Fin k => P) (empProcSup P (closeDiffs P 𝓕 δ)) +
        ENNReal.ofReal δ := by
  set Pk := Measure.pi fun _ : Fin k => P
  set 𝓗 := pairDiff 𝓕 P δ
  set S := symmetrizedSupCentered 𝓗 k (fun _ f => ∫ z, f z ∂P)
  have h𝓗m : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓕m f hf).sub (h𝓕m g hg)
  have h𝓗i : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact ((h𝓕2 f hf).sub (h𝓕2 g hg)).integrable one_le_two
  have hc : ∀ h ∈ 𝓗, ENNReal.ofReal |∫ z, h z ∂P| ≤ ENNReal.ofReal δ := by
    rintro _ ⟨f, hf, g, hg, hfg, rfl⟩
    exact (ofReal_abs_integral_le_eLpNorm_two P
      ((h𝓕m f hf).sub (h𝓕m g hg)).aestronglyMeasurable).trans hfg.le
  have hsq : ENNReal.ofReal (√(k : ℝ)) = ((Real.toNNReal (√(k : ℝ)) : ℝ≥0) : ℝ≥0∞) := rfl
  calc ∫⁻ y, radSupMean 𝓗 y ∂Pk
      ≤ outerLIntegral Pk (fun y => radSupMean 𝓗 y) := lintegral_le_outerLIntegral _ _
    _ ≤ outerLIntegral Pk (fun y => ENNReal.ofReal (√(k : ℝ)) *
          ∫⁻ e, S (y, e) ∂(rademacherMeasure k) + ENNReal.ofReal δ) :=
        outerLIntegral_mono fun y => radSupMean_le_symmetrizedSupCentered P 𝓗 hc y
    _ ≤ outerLIntegral Pk (fun y => ENNReal.ofReal (√(k : ℝ)) *
          ∫⁻ e, S (y, e) ∂(rademacherMeasure k)) +
          outerLIntegral Pk (fun _ => ENNReal.ofReal δ) := outerLIntegral_add_le _ _
    _ ≤ ENNReal.ofReal (√(k : ℝ)) *
          outerLIntegral Pk (fun y => ∫⁻ e, S (y, e) ∂(rademacherMeasure k)) +
          ENNReal.ofReal δ := by
        refine add_le_add (outerLIntegral_const_mul_le _ _) (le_of_eq ?_)
        rw [outerLIntegral_of_measurable measurable_const, lintegral_const, measure_univ,
          mul_one]
    _ ≤ ENNReal.ofReal (√(k : ℝ)) * outerLIntegral (Pk.prod (rademacherMeasure k)) S +
          ENNReal.ofReal δ := by
        gcongr
        exact outerLIntegral_lintegral_le_outerLIntegral_prod S
    _ ≤ ENNReal.ofReal (√(k : ℝ)) * (2 * outerLIntegral Pk (empiricalSup P 𝓗 k)) +
          ENNReal.ofReal δ := by
        gcongr
        exact outerLIntegral_symmetrizedSupCentered_le P h𝓗m h𝓗i k
    _ = 2 * outerLIntegral Pk (empProcSup P 𝓗) + ENNReal.ofReal δ := by
        congr 1
        rw [mul_left_comm, hsq, ← outerLIntegral_const_mul, ← hsq]
        congr 2
        funext y
        exact (empProcSup_eq_ofReal_sqrt_mul_empiricalSup P 𝓗 y).symm
    _ = 2 * outerLIntegral Pk (empProcSup P (closeDiffs P 𝓕 δ)) + ENNReal.ofReal δ := by
        rw [show 𝓗 = closeDiffs P 𝓕 δ from pairDiff_eq_closeDiffs 𝓕 P δ]

/-! ### The Rademacher hypothesis from the bracketing condition -/

/-- **Rademacher asymptotic equicontinuity in mean under the bracketing condition**, on the
product space `(𝒳ᵏ, Pᵏ)`: if `𝓕` consists of measurable functions and
`J_[](1, 𝓕, L₂(P)) < ∞`, then for every `ε > 0` there are `δ > 0` and `K₀` with
`∫ E_e sup_{𝓕_δ} |k^{-1/2} ∑ eᵢ h(yᵢ)| dPᵏ(y) ≤ ε` for `k ≥ K₀`. The integral is the lower
integral; no measurability of the class beyond that of its members is needed. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing_pi (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε := by
  obtain ⟨G, -, -, hG2, hFG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  have h𝓕2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (h𝓕m f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hFG f hf z).trans (le_abs_self _))
  obtain ⟨δ₀, hδ₀, hev⟩ :=
    exists_eventually_outerLIntegral_empProcSup_closeDiffs_le P h𝓕m hJ (ε := ε / 4)
      (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
  set δ := min δ₀ (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, K₀, fun k hk => ?_⟩
  have hsub : closeDiffs P 𝓕 δ ⊆ closeDiffs P 𝓕 δ₀ := by
    rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨p, ⟨h1, h2, h3.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩, rfl⟩
  have hmono : ∀ y : Fin k → 𝒳,
      empProcSup P (closeDiffs P 𝓕 δ) y ≤ empProcSup P (closeDiffs P 𝓕 δ₀) y := fun y =>
    iSup₂_mono' fun h hh => ⟨h, hsub hh, le_rfl⟩
  calc ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P)
      ≤ 2 * outerLIntegral (Measure.pi fun _ : Fin k => P) (empProcSup P (closeDiffs P 𝓕 δ)) +
          ENNReal.ofReal δ :=
        lintegral_radSupMean_pairDiff_le_two_mul_outerLIntegral P h𝓕m h𝓕2 δ k
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) := by
        gcongr
        · exact (outerLIntegral_mono hmono).trans (hK₀ k hk)
        · exact min_le_right _ _
    _ = ENNReal.ofReal ε := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **The hypothesis `hrad` of the bootstrap theorems under the bracketing condition**: for an
i.i.d. sequence with law `P` and a pointwise measurable class `𝓕` (Example 2.3.4, p. 174) with
`J_[](1, 𝓕, L₂(P)) < ∞`, for every `ε > 0` there are `δ > 0` and `K₀` with
`E E_e sup_{f, g ∈ 𝓕, ‖f − g‖_{P,2} < δ} |k^{-1/2} ∑_{i<k} eᵢ (f − g)(Xᵢ)| ≤ ε` for `k ≥ K₀`. -/
theorem exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) :
    ∀ ε > 0, ∃ δ > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ ω, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) (fun i : Fin k => X i ω) ∂μ ≤
        ENNReal.ofReal ε := by
  intro ε hε
  set P := μ.map (X 0)
  have : IsProbabilityMeasure P := inferInstance
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  obtain ⟨G, -, -, hG2, hFG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  obtain ⟨δ, hδ, K₀, hK₀⟩ := exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing_pi P h𝓕m hJ hε
  refine ⟨δ, hδ, K₀, fun k hk => ?_⟩
  have hmap : Measurable fun ω (i : Fin k) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hΦ := measurable_radSupMean_pairDiff (P := P) h𝓖c (fun f hf => h𝓕m f (h𝓖𝓕 hf)) δ k
  have heq : ∀ y : Fin k → 𝒳,
      radSupMean (pairDiff 𝓕 P δ) y = radSupMean (pairDiff 𝓖 P δ) y := fun y =>
    radSupMean_pairDiff_eq hG2 h𝓕m hFG h𝓖𝓕 happrox δ y
  calc ∫⁻ ω, radSupMean (pairDiff 𝓕 P δ) (fun i : Fin k => X i ω) ∂μ
      = ∫⁻ ω, radSupMean (pairDiff 𝓖 P δ) (fun i : Fin k => X i ω) ∂μ :=
        lintegral_congr fun ω => heq _
    _ = ∫⁻ y, radSupMean (pairDiff 𝓖 P δ) y ∂(Measure.pi fun _ : Fin k => P) := by
        rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective,
          lintegral_map hΦ hmap]
    _ = ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) :=
        lintegral_congr fun y => (heq y).symm
    _ ≤ ENNReal.ofReal ε := hK₀ k hk

/-! ### The bootstrap under the bracketing condition -/

/-- **Bootstrap in probability under the bracketing condition, with the limit given**
(van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause, for classes
that are Donsker by Theorem 2.5.6, p. 194): `tendsto_measure_dBL_bootLawLInf` with `hnet` and
`hrad` discharged by the bracketing condition `J_[](1, 𝓕, L₂(P)) < ∞`; the limit `ν` is given
through its Gaussian marginals and uniformly continuous paths. Pointwise measurability (Example
2.3.4, p. 174) and the envelope `G ∈ L₂(P)` are hypotheses (an envelope in `L₂(P)` always exists
under the bracketing condition). -/
theorem tendsto_measure_dBL_bootLawLInf_of_l2Bracketing (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
      atTop (𝓝 0) :=
  tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top hpm.1 hJ hε)
    (exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing hX hind hid hpm hJ) hνm hνc

/-- **Donsker theorem and bootstrap in probability under the bracketing condition**
(van der Vaart and Wellner (2023), Theorem 2.5.6, p. 194, and Theorem 3.7.1, (i) ⇒ (iii),
p. 494, first clause; the second clause of (iii) is not formalized): let `X₀, X₁, …` be i.i.d.
with law `P` and let `𝓕` be a nonempty pointwise measurable class (Example 2.3.4, p. 174) with
`J_[](1, 𝓕, L₂(P)) < ∞` and an envelope `G ∈ L₂(P)`. Then the empirical process converges weakly
in `ℓ^∞(𝓕)` to a Borel probability measure `ν`, and the conditional law of the Efron bootstrap
process given the data converges to `ν` in the bounded Lipschitz distance (§1.12, p. 72) in
outer probability. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_l2Bracketing
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_bootLawLInf hX hind hid hpm hG2 hG
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top hpm.1 hJ hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid
      hpm.1 hJ hx hη)
    (exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing hX hind hid hpm hJ)

/-- **Bootstrap almost surely under the bracketing condition, with the limit given**
(van der Vaart and Wellner (2023), Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause only, in
the weaker form of `ae_tendsto_dBL_bootLawLInf`: the set of sample sequences on which
convergence fails is `μ`-null, without the measurability needed for →as*):
`ae_tendsto_dBL_bootLawLInf` with `hnet` and `hrad` discharged by the bracketing condition
`J_[](1, 𝓕, L₂(P)) < ∞` (the book's moment condition `P*‖f − Pf‖²_𝓕 < ∞` follows from the
square-integrable envelope `G`; one always exists under the bracketing condition). -/
theorem ae_tendsto_dBL_bootLawLInf_of_l2Bracketing (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) =
      multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
      (𝓝 0) :=
  ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top hpm.1 hJ hε)
    (exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing hX hind hid hpm hJ) hνm hνc

/-- **Donsker theorem and bootstrap almost surely under the bracketing condition**
(van der Vaart and Wellner (2023), Theorem 2.5.6, p. 194, and Theorem 3.7.2, (i) ⇒ (iii),
p. 494, first clause only, in the weaker form of `ae_tendsto_dBL_bootLawLInf`; the second clause
of (iii) is not formalized): for i.i.d. `X₀, X₁, …` with law `P`, a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with `J_[](1, 𝓕, L₂(P)) < ∞` and an envelope
`G ∈ L₂(P)`, the empirical process converges weakly in `ℓ^∞(𝓕)` to a Borel probability measure
`ν`, and almost surely the conditional law of the bootstrap process given the data converges to
`ν` in the bounded Lipschitz distance. -/
theorem exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_l2Bracketing
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
        (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
        (𝓝 0) :=
  exists_weakConv_and_ae_tendsto_dBL_bootLawLInf hX hind hid hpm hG2 hG
    (fun _ hε => exists_finite_net_of_l2BracketingIntegral_ne_top hpm.1 hJ hε)
    (fun _ hx _ hη => eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid
      hpm.1 hJ hx hη)
    (exists_lintegral_radSupMean_pairDiff_le_of_l2Bracketing hX hind hid hpm hJ)

/-- **Donsker theorem and bootstrap in probability under the bracketing condition alone**
(Theorem 2.5.6, p. 194, and Theorem 3.7.1, (i) ⇒ (iii), p. 494, first clause): as
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_l2Bracketing`, with a square-integrable
envelope supplied by the bracketing condition; the only hypotheses beyond i.i.d. sampling and
`J_[](1, 𝓕, L₂(P)) < ∞` are nonemptiness and pointwise measurability of `𝓕` (which includes
measurability of each member, as the book also requires). -/
theorem exists_envelope_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_l2Bracketing
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) :
    ∃ (G : 𝒳 → ℝ) (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z),
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
          (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
        ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
          atTop (𝓝 0) := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  exact ⟨G, hG2, hG,
    exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_l2Bracketing hX hind hid hpm hJ hG2 hG⟩

/-- **Donsker theorem and bootstrap almost surely under the bracketing condition alone**
(Theorem 2.5.6, p. 194, and Theorem 3.7.2, (i) ⇒ (iii), p. 494, first clause only, in the weaker
almost sure form of `ae_tendsto_dBL_bootLawLInf`): as
`exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_l2Bracketing`, with a square-integrable
envelope supplied by the bracketing condition. -/
theorem exists_envelope_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_l2Bracketing
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤) :
    ∃ (G : 𝒳 → ℝ) (hG2 : MemLp G 2 (μ.map (X 0))) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z),
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0))
          (hG2.integrable one_le_two) hG (fun i : Fin n => X i ω)) atTop ν ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν) atTop
          (𝓝 0) := by
  obtain ⟨G, -, -, hG2, hG⟩ := exists_envelope_of_l2BracketingIntegral_ne_top hJ
  exact ⟨G, hG2, hG,
    exists_weakConv_and_ae_tendsto_dBL_bootLawLInf_of_l2Bracketing hX hind hid hpm hJ hG2 hG⟩

end EmpiricalProcess
