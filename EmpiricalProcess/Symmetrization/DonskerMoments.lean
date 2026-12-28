/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.FiniteEnvelope
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Donsker.Permanence
import EmpiricalProcess.Statistics.Poissonization

/-!
# Lemma 2.3.11: (ii) ⇔ (iii), uniform mean bounds, and weak second moments from the envelope

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.2
(pp. 176–179) and Example 2.3.4 (p. 174). The library already has Lemma 2.3.11, (ii) ⇒ (iii)
(`exists_eventually_lintegral_empProcSup_le_of_weak`,
`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment`) and the second assertion of
Lemma 2.3.9 (`tendsto_sq_mul_measure_lt_supNorm_centeredEval`). This file adds:

* **Lemma 2.3.11, (iii) ⇒ (ii)** by Markov's inequality
  (`exists_eventually_measure_lt_empProcSup_le_of_lintegral`) and the equivalence (ii) ⇔ (iii)
  under a weak second moment of the dominating variables
  (`forall_measure_lt_empProcSup_iff_lintegral`).
* **`sup_n E‖𝔾ₙ‖_𝓕 < ∞`** (the case `r = 1` of the uniform moment bound in the remark after
  Lemma 2.3.9, p. 178): in general form from (iii) at one radius and one finite net
  (`exists_lintegral_empProcSup_le_of_mean`; for a non-measurable class the integral is the
  lower integral `E₊`), and for Donsker
  classes (`exists_lintegral_empProcSup_le_of_weakMoment`). Consequently the hypothesis
  `hC : E*‖Sₘ‖_𝓕 ≤ C √m` of the Poissonization rate (Theorem 3.6.6, p. 491,
  `measure_lt_kacEmpirical_sub_le`) holds for Donsker classes
  (`exists_piSumOuterMean_centered_le_of_weakMoment`, `_of_weakConv`,
  `IsDonskerL2.exists_piSumOuterMean_centered_le`), giving the Kac rate
  `IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le`.
* **The hypothesis `hwm`** (`t² P*(‖f − Pf‖_𝓕 > t) → 0`) from the envelope condition of
  Corollary 2.3.13 (p. 179), `t² P(G > t) → 0`
  (`tendsto_sq_mul_measure_lt_iSup_centered_of_envelope`), from `G ∈ L₂(P)`
  (`tendsto_sq_mul_measure_lt_iSup_centered_of_memLp`), and from weak convergence with
  `E_ν‖z‖² < ∞` for a pointwise measurable class
  (`tendsto_sq_mul_measure_lt_iSup_centered_of_weakConv`); hence the bootstrap theorem
  `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_envelope`.
* Example 2.3.4 for the centered process: `‖𝔾ₙ‖_𝓕 = ‖𝔾ₙ‖_𝓖` under an integrable envelope
  (`empProcSup_eq_of_pointwise`, `iSup_enorm_sub_integral_eq_of_pointwise`,
  `measurable_empProcSup_of_pointwise`, with the dominated-convergence step
  `tendsto_integral_of_tendsto_of_envelope`).

## Conventions and deviations (the library's own)

* As elsewhere in the library, conditions (ii) and (iii) are in the `ε`-`δ` form with the
  uncentred `L₂(P)` distance (`pairDiff`), not "for every `δₙ ↓ 0`" with `ρ_P`; classes are
  pointwise measurable (or countable) instead of using outer expectations; an integrable
  envelope is assumed (the book's envelope need only be finite).
* The uniform mean bound is proved directly: `‖𝔾ₙ‖_𝓖 ≤ ‖𝔾ₙ‖_{𝓖_δ} + ∑_{g ∈ S} |𝔾ₙ g|` for a
  finite `δ`-net `S`, `E|𝔾ₙ g| ≤ (P g²)^{1/2}`, and the envelope for the finitely many small
  `n`. The book obtains the bounds on `E*‖𝔾ₙ‖^r_𝓕`, `0 < r < 2`, from the first assertion of
  Lemma 2.3.9 instead. The constant is the library's and is not explicit for small `n`.
* The envelope tail condition in `IsDonskerL2.exists_piSumOuterMean_centered_le` is a hypothesis
  here; the book derives it (Corollary 2.3.13) from the Donsker property through Lemma 2.3.9 and
  the Gaussian moment bound of Proposition A.2.3 (p. 605). Likewise `hν2` stands for
  Proposition A.2.3. Both are derived in `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`
  (`lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`,
  `IsDonskerL2.exists_envelope_tendsto_sq_mul_measure_lt`,
  `IsDonskerL2.exists_piSumOuterMean_centered_le_of_integrable`).

## Not formalized

* The uniform bounds on `E*‖𝔾ₙ‖^r_𝓕` for `1 < r < 2` (the first assertion of Lemma 2.3.9,
  `x² sup_n P*(‖𝔾ₙ‖_𝓕 > x) → 0`, is in `EmpiricalProcess.Symmetrization.UniformTail`). The uniform
  first-moment bound from stochastic boundedness (no moment condition beyond an integrable
  envelope; pointwise measurable class) is
  `exists_lintegral_empProcSup_le_of_stochBounded`
  (`EmpiricalProcess.Symmetrization.MomentConvergence`).
* Theorem 3.7.1, (iii) ⇒ (i), and the asymptotic-measurability clause of (iii); Theorem 3.7.2
  under the book's conditions.
* Lemma 2.3.11, the **last assertion** `E*‖𝔾ₙ‖^r_𝓕 → E‖𝔾‖^r_𝓕`, `0 < r < 2`, without a moment
  condition on the envelope. The tail bound it needs (the first assertion of Lemma 2.3.9) is
  in `EmpiricalProcess.Symmetrization.UniformTail`; what remains is integrating the tails.
  Under `P G^p < ∞` with `p ≥ 2`, the convergence for `0 < r ≤ p` is
  `tendsto_lintegral_enorm_empProcLInf_rpow`
  (`EmpiricalProcess.Symmetrization.MomentConvergence`). For the empirical process,
  (i) ⇒ (ii) is `IsDonsker.isDonskerL2` (`EmpiricalProcess.Donsker.Characterization`), and
  (i) ⇒ (iii) and Corollary 2.3.13 for pointwise measurable classes with an integrable envelope
  are in `EmpiricalProcess.Symmetrization.DonskerEnvelopeTail`.
* Corollary 2.3.12 as an iff; Corollary 2.3.13 without pointwise measurability (for the possibly
  non-measurable `‖Z₁‖*_𝓕`).
* §2.3.3: separable versions, Lemma 2.3.14, Theorems 2.3.15–2.3.16 and the lifting
  Proposition 2.3.17. The library's substitute is the pointwise separable / pointwise
  measurable framework (Example 2.3.4; `IsPointwiseSeparable` in `EmpiricalProcess.Donsker`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Weak second moments from the envelope -/

section Envelope

/-- **A square-integrable function has a weak second moment**: `G ∈ L₂(P)` gives
`t² P(|G| > t) → 0` (Problems and Complements 2.3.3, p. 183, the trivial direction; Markov's
inequality on `G² 1{|G| ≥ t}` and dominated convergence). No finiteness of `P` is needed. -/
theorem tendsto_sq_mul_measure_lt_enorm_of_memLp_two {P : Measure 𝒳} {G : 𝒳 → ℝ}
    (hG : MemLp G 2 P) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ‖G z‖ₑ}) atTop (𝓝 0) := by
  have hGm : AEMeasurable G P := hG.aestronglyMeasurable.aemeasurable
  set ν := P.map G
  have hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤ := by
    rw [lintegral_map' (measurable_eNorm.pow_const 2).aemeasurable hGm]
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hG.eLpNorm_lt_top
    simpa [ENNReal.rpow_two] using h.ne
  have hlim := tendsto_sq_mul_measure_le_enorm (ν := ν) hν2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun t => mul_le_mul_right ?_ _
  rw [Measure.map_apply_of_aemeasurable hGm (measurableSet_le measurable_const measurable_eNorm)]
  exact measure_mono fun z (hz : (t : ℝ≥0∞) < ‖G z‖ₑ) =>
    (show (t : ℝ≥0∞) ≤ ‖G z‖ₑ from hz.le)

/-- **The weak second moment of `‖f − Pf‖_𝓕` from the envelope** (the hypothesis `hwm` of
`exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment`): if `|f| ≤ G` on
`𝓕` with `G ∈ L₁(P)` and `t² P(G > t) → 0` (the envelope condition of Corollary 2.3.13, p. 179),
then `t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`, `P = law(X₀)`; the measure of a possibly non-measurable
set is its outer measure, the book's `P*`. The proof: `‖f − Pf‖_𝓕 ≤ G + PG`. -/
theorem tendsto_sq_mul_measure_lt_iSup_centered_of_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X₀ : Ω → 𝒳} (hX₀ : AEMeasurable X₀ μ) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hGi : Integrable G (μ.map X₀)) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      (μ.map X₀) {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)}) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X₀ ω) - ∫ y, f y ∂(μ.map X₀)‖ₑ}) atTop (𝓝 0) := by
  set P := μ.map X₀
  set r : ℝ≥0 := Real.toNNReal (∫ y, G y ∂P)
  have h2 := tendsto_sq_mul_measure_lt_two_mul (μ := P) (V := fun z => ENNReal.ofReal (G z)) hGt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (2 * r)] with t ht
  refine mul_le_mul_right ?_ _
  refine (measure_mono fun ω hω => ?_).trans (Measure.le_map_apply hX₀ _)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  rw [not_lt] at hle
  have hr : (r : ℝ≥0∞) ≤ (t : ℝ≥0∞) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact_mod_cast ht
  have hG2 : ENNReal.ofReal (G (X₀ ω)) ≤ (t : ℝ≥0∞) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact hle
  refine absurd hω (not_lt.2 (iSup₂_le fun f hf => ?_))
  refine (enorm_sub_integral_le hGi (hG f hf) (X₀ ω)).trans ?_
  refine (ENNReal.ofReal_add_le).trans ?_
  calc ENNReal.ofReal (G (X₀ ω)) + ENNReal.ofReal (∫ y, G y ∂P)
      ≤ (t : ℝ≥0∞) / 2 + (t : ℝ≥0∞) / 2 := add_le_add hG2 hr
    _ = t := ENNReal.add_halves _

/-- `hwm` under a square-integrable envelope: `tendsto_sq_mul_measure_lt_iSup_centered_of_envelope`
with `t² P(G > t) → 0` from `G ∈ L₂(P)`. -/
theorem tendsto_sq_mul_measure_lt_iSup_centered_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X₀ : Ω → 𝒳} (hX₀ : AEMeasurable X₀ μ) {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 (μ.map X₀)) [IsFiniteMeasure (μ.map X₀)]
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X₀ ω) - ∫ y, f y ∂(μ.map X₀)‖ₑ}) atTop (𝓝 0) := by
  refine tendsto_sq_mul_measure_lt_iSup_centered_of_envelope hX₀ (hG2.integrable one_le_two) hG ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sq_mul_measure_lt_enorm_of_memLp_two hG2) (fun _ => zero_le)
    fun t => mul_le_mul_right (measure_mono fun z hz => ?_) _
  simp only [Set.mem_ofPred_eq] at hz ⊢
  refine hz.trans_le ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

end Envelope

/-! ### Reduction to a countable subclass and finite nets inside it -/

section Pointwise

variable {P : Measure 𝒳}

/-- Dominated convergence for a class with an integrable envelope: if `gₘ ∈ 𝓕` converge
pointwise to `f`, then `P gₘ → P f`. -/
theorem tendsto_integral_of_tendsto_of_envelope {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {g : ℕ → 𝒳 → ℝ} (hg : ∀ m, g m ∈ 𝓕) {f : 𝒳 → ℝ}
    (hgf : ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => ∫ y, g m y ∂P) atTop (𝓝 (∫ y, f y ∂P)) :=
  tendsto_integral_of_dominated_convergence G (fun m => h𝓕m _ (hg m)) hGi
    (fun m => Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hG _ (hg m) y)
    (Eventually.of_forall hgf)

/-- **`‖𝔾ₙ‖_𝓕 = ‖𝔾ₙ‖_𝓖` for a pointwise measurable class with an integrable envelope**
(Example 2.3.4, p. 174, for the centered process `𝔾ₙ`): at every sample, when every `f ∈ 𝓕` is
a pointwise limit of members of `𝓖 ⊆ 𝓕` and `|f| ≤ G ∈ L₁(P)` on `𝓕`. -/
theorem empProcSup_eq_of_pointwise {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {n : ℕ} (x : Fin n → 𝒳) :
    empProcSup P 𝓕 x = empProcSup P 𝓖 x := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_mono' fun g hg => ⟨g, h𝓖 hg, le_rfl⟩)
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  have hint := tendsto_integral_of_tendsto_of_envelope h𝓕m hGi hG (fun m => h𝓖 (hg𝓖 m)) hgf
  have hlim : Tendsto (fun m => ENNReal.ofReal |empProc P (g m) x|) atTop
      (𝓝 (ENNReal.ofReal |empProc P f x|)) := by
    refine (ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp ?_
    simp only [empProc]
    exact (tendsto_finsetSum _ fun i _ => (hgf (x i)).sub hint).const_mul _
  exact le_of_tendsto' hlim fun m => le_iSup₂_of_le (g m) (hg𝓖 m) le_rfl

/-- `sup_{f ∈ 𝓕} |f(z) − P f| = sup_{g ∈ 𝓖} |g(z) − P g|` under the hypotheses of
`empProcSup_eq_of_pointwise`: its case `n = 1` (Example 2.3.4, p. 174). -/
theorem iSup_enorm_sub_integral_eq_of_pointwise {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (z : 𝒳) :
    (⨆ f ∈ 𝓕, ‖f z - ∫ y, f y ∂P‖ₑ) = ⨆ g ∈ 𝓖, ‖g z - ∫ y, g y ∂P‖ₑ := by
  have h1 : ∀ 𝓗 : Set (𝒳 → ℝ), (⨆ f ∈ 𝓗, ‖f z - ∫ y, f y ∂P‖ₑ) =
      empProcSup P 𝓗 (fun _ : Fin 1 => z) := fun 𝓗 => by
    simp only [empProcSup, empProc, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
      Finset.univ_unique, Finset.sum_singleton, Real.eNorm_eq_ofReal_abs]
  rw [h1, h1]
  exact empProcSup_eq_of_pointwise h𝓖 h𝓕m happrox hGi hG _

/-- For a pointwise measurable class with an integrable envelope, `y ↦ ‖𝔾ₙ‖_𝓕(y)` is
measurable (it equals the supremum over the countable subclass). -/
theorem measurable_empProcSup_of_pointwise {𝓕 : Set (𝒳 → ℝ)} (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (n : ℕ) :
    Measurable fun y : Fin n → 𝒳 => empProcSup P 𝓕 y := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have heq : (fun y : Fin n → 𝒳 => empProcSup P 𝓕 y) = fun y => empProcSup P 𝓖 y :=
    funext fun y => empProcSup_eq_of_pointwise h𝓖𝓕
      (fun f hf => (h𝓕m f hf).aestronglyMeasurable) happrox hGi hG y
  rw [heq]
  exact measurable_empProcSup h𝓖c (fun f hf => h𝓕m f (h𝓖𝓕 hf)) n

/-- **The net decomposition** `‖𝔾ₙ‖_𝓖 ≤ ‖𝔾ₙ‖_{𝓖_δ} + ∑_{g ∈ S} |𝔾ₙ g|` for a `δ`-net `S ⊆ 𝓖`
(`𝓖_δ = pairDiff 𝓖 P δ`), at every sample; members of `𝓖` need only be integrable. This is the
deterministic step behind "`(𝓕, ρ)` totally bounded and (iii)" giving a bound on `E‖𝔾ₙ‖_𝓕`. -/
theorem empProcSup_le_pairDiff_add_sum {𝓖 : Set (𝒳 → ℝ)} (hi : ∀ f ∈ 𝓖, Integrable f P)
    {S : Finset (𝒳 → ℝ)} (hS : (S : Set (𝒳 → ℝ)) ⊆ 𝓖) {δ : ℝ}
    (hnet : ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) {n : ℕ}
    (x : Fin n → 𝒳) :
    empProcSup P 𝓖 x ≤
      empProcSup P (pairDiff 𝓖 P δ) x + ∑ g ∈ S, ENNReal.ofReal |empProc P g x| := by
  refine iSup₂_le fun f hf => ?_
  obtain ⟨g, hgS, hfg⟩ := hnet f hf
  have hg := hS hgS
  have hsplit : empProc P f x = empProc P (f - g) x + empProc P g x := by
    rw [← empProc_add P ((hi f hf).sub (hi g hg)) (hi g hg), sub_add_cancel]
  rw [hsplit]
  calc ENNReal.ofReal |empProc P (f - g) x + empProc P g x|
      ≤ ENNReal.ofReal |empProc P (f - g) x| + ENNReal.ofReal |empProc P g x| :=
        (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_iSup₂_of_le (f - g) ⟨f, hf, g, hg, hfg, rfl⟩ le_rfl)
        (Finset.single_le_sum (f := fun g => ENNReal.ofReal |empProc P g x|)
          (fun _ _ => zero_le) hgS)

end Pointwise

/-! ### Uniform mean bounds: `sup_n E‖𝔾ₙ‖_𝓕 < ∞` -/

section MeanBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

/-- `E|𝔾ₙ g| ≤ (P g²)^{1/2}` for `g ∈ L₂(P)` and an i.i.d. sample with law `P`. -/
theorem lintegral_ofReal_abs_empProc_le (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {g : 𝒳 → ℝ} (hg : MemLp g 2 P) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |empProc P g (fun i : Fin n => X i ω)| ∂μ ≤
      ENNReal.ofReal √(∫ x, g x ^ 2 ∂P) := by
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  have hY := memLp_empProc_two hg n
  have hXn : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hmap := map_sample_eq_pi hX hind hlaw n
  have hF : AEMeasurable (fun y => ‖empProc P g y‖ₑ) (μ.map fun ω (i : Fin n) => X i ω) := by
    rw [hmap]
    exact hY.aestronglyMeasurable.aemeasurable.eNorm
  have heq : ∫⁻ y, ‖empProc P g y‖ₑ ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ ω, ENNReal.ofReal |empProc P g (fun i : Fin n => X i ω)| ∂μ := by
    rw [← hmap, lintegral_map' hF hXn.aemeasurable]
    simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← heq, ← eLpNorm_one_eq_lintegral_eNorm]
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
  rw [eLpNorm_two_eq_ofReal_sqrt hY]
  · exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (integral_empProc_sq_le hg n))
  · exact hY.aestronglyMeasurable

/-- Under an integrable envelope, `E‖𝔾ₙ‖_𝓖 < ∞` for each fixed `n`. No measurability of the
class is needed: `∫⁻` of a possibly non-measurable function is the lower (inner) integral `E₊`,
which equals the book's `E*` only when the supremum is measurable (as in
`piSumOuterMean_centered_le_of_lintegral`). -/
theorem lintegral_empProcSup_ne_top_of_envelope (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = P) {𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) (n : ℕ) :
    ∫⁻ ω, empProcSup P 𝓖 (fun i : Fin n => X i ω) ∂μ ≠ ⊤ := by
  set c : ℝ≥0∞ := ‖∫ z, G z ∂P‖ₑ
  have hpt : ∀ ω, empProcSup P 𝓖 (fun i : Fin n => X i ω) ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ * ∑ i : Fin n, (‖G (X i ω)‖ₑ + c) := by
    intro ω
    refine iSup₂_le fun f hf => ?_
    refine (ENNReal.ofReal_le_ofReal (abs_empProc_le_envelope hGi (hG f hf) _)).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]
    refine mul_le_mul_right ?_ _
    refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
      add_le_add (le_abs_self (G (X i ω))) (le_abs_self (∫ z, G z ∂P)))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs,
      ← Real.eNorm_eq_ofReal_abs]
  have hGm : ∀ i : Fin n, AEMeasurable (fun ω => ‖G (X i ω)‖ₑ + c) μ := fun i => by
    have h : AEStronglyMeasurable G (μ.map (X i)) := by rw [hlaw i]; exact hGi.1
    exact (h.comp_aemeasurable (hX i).aemeasurable).aemeasurable.eNorm.add_const c
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => hGm i]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun i _ => ?_)
  rw [lintegral_add_right' _ aemeasurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.add_ne_top.2 ⟨?_, eNorm_ne_top⟩
  have h : AEMeasurable (fun z => ‖G z‖ₑ) (μ.map (X i)) := by
    rw [hlaw i]; exact hGi.1.aemeasurable.eNorm
  rw [← lintegral_map' h (hX i).aemeasurable, hlaw i]
  exact hGi.2.ne

/-- **A uniform bound on `E‖𝔾ₙ‖_𝓖` from asymptotic equicontinuity in mean** (van der Vaart and
Wellner (2023), Lemma 2.3.11, p. 178: condition (iii) with total boundedness gives
`sup_n E*‖n^{-1/2} ∑ Zᵢ‖_𝓕 < ∞`, the case `r = 1` of the uniform moment bounds in the remark
after Lemma 2.3.9, p. 178), in a general form: for an i.i.d. sequence with law `P`, any class
`𝓖` of `P`-integrable functions with an integrable envelope `G`, one radius `δ` with a finite
`δ`-net `S ⊆ 𝓖` of square-integrable functions, and `E‖𝔾ₙ‖_{𝓖_δ} ≤ B < ∞` eventually,
there is `C` with `E‖𝔾ₙ‖_𝓖 ≤ C` for every `n`. No measurability or countability of `𝓖` is
assumed; then `∫⁻` is the lower (inner) integral `E₊`, not the book's outer `E*`, and the two
agree only when the supremum is measurable (as in `piSumOuterMean_centered_le_of_lintegral`, for
pointwise measurable classes). The constant is the library's: for large `n` it is
`B + ∑_{g ∈ S} (P g²)^{1/2}`; small `n` are covered by the envelope. The book's route, through
the first assertion of Lemma 2.3.9 and uniform integrability, is not used. -/
theorem exists_lintegral_empProcSup_le_of_mean (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓖 : Set (𝒳 → ℝ)}
    (hi : ∀ f ∈ 𝓖, Integrable f P) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓖, ∀ z, |f z| ≤ G z) {δ : ℝ} {S : Finset (𝒳 → ℝ)}
    (hS : (S : Set (𝒳 → ℝ)) ⊆ 𝓖) (hS2 : ∀ g ∈ S, MemLp g 2 P)
    (hnet : ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal δ) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hmean : ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) ∂μ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup P 𝓖 (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal C := by
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmean
  set K : ℝ≥0∞ := B + ∑ g ∈ S, ENNReal.ofReal √(∫ x, g x ^ 2 ∂P)
  have hK : K ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hB, ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top⟩
  set v : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, empProcSup P 𝓖 (fun i : Fin n => X i ω) ∂μ
  refine ⟨K.toReal + ∑ n ∈ Finset.range N, (v n).toReal, by positivity, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hv := lintegral_empProcSup_ne_top_of_envelope hX hlaw hGi hG n
    calc v n = ENNReal.ofReal (v n).toReal := (ENNReal.ofReal_toReal hv).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((Finset.single_le_sum
          (f := fun n => (v n).toReal) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_range.2 hn)).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  have hXn : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hgm : ∀ g ∈ S, AEMeasurable
      (fun ω => ENNReal.ofReal |empProc P g (fun i : Fin n => X i ω)|) μ := by
    intro g hg
    have h : AEMeasurable (fun y => ENNReal.ofReal |empProc P g y|)
        (μ.map fun ω (i : Fin n) => X i ω) := by
      rw [map_sample_eq_pi hX hind hlaw n]
      exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
        (memLp_empProc_two (hS2 g hg) n).aestronglyMeasurable.aemeasurable
    exact h.comp_aemeasurable hXn.aemeasurable
  calc v n ≤ ∫⁻ ω, (empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) +
        ∑ g ∈ S, ENNReal.ofReal |empProc P g (fun i : Fin n => X i ω)|) ∂μ :=
        lintegral_mono fun ω => empProcSup_le_pairDiff_add_sum hi hS hnet _
    _ = ∫⁻ ω, empProcSup P (pairDiff 𝓖 P δ) (fun i : Fin n => X i ω) ∂μ +
        ∑ g ∈ S, ∫⁻ ω, ENNReal.ofReal |empProc P g (fun i : Fin n => X i ω)| ∂μ := by
        rw [lintegral_add_right' _ (Finset.aemeasurable_fun_sum S hgm), lintegral_finsetSum' _ hgm]
    _ ≤ K := add_le_add (hN n hn) (Finset.sum_le_sum fun g hg =>
        lintegral_ofReal_abs_empProc_le hX hind hlaw (hS2 g hg) n)
    _ = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))

/-- **From the uniform mean bound to `hC`**: for a pointwise measurable class with an integrable
envelope, `E‖𝔾ₙ‖_𝓕 ≤ C` for all `n` gives `E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`, the
hypothesis `hC` of `measure_lt_kacEmpirical_sub_le` (`piSumOuterMean` on `Pᵐ`). -/
theorem piSumOuterMean_centered_le_of_lintegral (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {C : ℝ}
    (hC : ∀ n : ℕ, ∫⁻ ω, empProcSup P 𝓕 (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal C)
    (m : ℕ) :
    piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
      ENNReal.ofReal (C * Real.sqrt m) := by
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [piSumOuterMean_centered_fin_zero]
    exact bot_le
  have hF := measurable_empProcSup_of_pointwise hpm hGi hG m (P := P)
  rw [piSumOuterMean]
  simp_rw [iSup_enorm_sum_centered_eq_empProcSup P hm]
  rw [outerLIntegral_of_measurable (hF.const_mul _), lintegral_const_mul _ hF,
    ← map_sample_eq_pi hX hind hlaw m, lintegral_map hF (measurable_pi_iff.2 fun i => hX i),
    mul_comm C, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_right (hC m) _

end MeanBound

/-! ### Donsker classes: Lemma 2.3.11 and the mean bound `E*‖Sₘ‖_𝓕 ≤ C √m` -/

section Donsker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳}

/-- **Lemma 2.3.9 (second assertion) for a pointwise measurable class**: the hypothesis `hwm`
(`t² P*(‖f(X₀) − Pf‖_𝓕 > t) → 0`, over the whole class) from weak convergence of `𝔾ₙ` in
`ℓ^∞(𝓕)` to a law `ν` with `E_ν‖z‖² < ∞` (`hν2`, what the book takes from Proposition A.2.3,
p. 605; for a tight limit it is `lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`). This is
`tendsto_sq_mul_measure_lt_supNorm_centeredEval` (for a countable subclass) transferred to `𝓕` by
Example 2.3.4 (p. 174). -/
theorem tendsto_sq_mul_measure_lt_iSup_centered_of_weakConv (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0) := by
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h := tendsto_sq_mul_measure_lt_supNorm_centeredEval hX hind hid h𝓖𝓕 h𝓖c
    (fun f hf => h𝓕m f (h𝓖𝓕 hf)) hGi hG hw hν2
  refine h.congr fun t => ?_
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [iSup_enorm_sub_integral_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable)
    happrox hGi hG, supNorm, iSup_subtype']
  rfl

/-- **`sup_n E‖𝔾ₙ‖_𝓕 < ∞` for Donsker classes** (van der Vaart and Wellner (2023), Lemma 2.3.11,
p. 178, with the remark after Lemma 2.3.9, p. 178, case `r = 1`): for an i.i.d. sequence and a
pointwise measurable class (Example 2.3.4, p. 174) with an integrable envelope, square-integrable
members, finite `L₂(P)`-nets, asymptotic `L₂(P)`-equicontinuity in probability (`haec`, the
library's form of the Donsker property (ii)) and the weak second moment `hwm` (the conclusion
of Lemma 2.3.9), there is `C` with `E‖𝔾ₙ‖_𝓕 ≤ C` for all `n`. The route: Lemma 2.3.11,
(ii) ⇒ (iii) (`exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment`) at one radius,
a finite net inside the countable subclass (`exists_finset_net_subset_of_net`), and
`exists_lintegral_empProcSup_le_of_mean`. -/
theorem exists_lintegral_empProcSup_le_of_weakMoment (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫⁻ ω, empProcSup (μ.map (X 0)) 𝓕 (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal C := by
  set P := μ.map (X 0)
  have hlaw : ∀ i, μ.map (X i) = P := fun i => (hid i).map_eq
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  obtain ⟨δ, hδ, hev⟩ := exists_eventually_lintegral_empProcSup_pairDiff_le_of_weakMoment hX
    hind hid h𝓖𝓕 h𝓖c h𝓖m hGi hG hwm haec one_pos
  obtain ⟨T, -, hT⟩ := hnet (δ / 2) (half_pos hδ)
  obtain ⟨S, hS𝓖, hSnet⟩ := exists_finset_net_subset_of_net one_le_two h𝓖𝓕 T hT
  replace hSnet : ∀ f ∈ 𝓖, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal δ := fun f hf => by
    obtain ⟨g, hg, hfg⟩ := hSnet f hf
    exact ⟨g, hg, hfg.trans_le (ofReal_half_add_half hδ).le⟩
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_empProcSup_le_of_mean hX hind hlaw
    (fun f hf => hi f (h𝓖𝓕 hf)) hGi (fun f hf => hG f (h𝓖𝓕 hf)) hS𝓖
    (fun g hg => hf2 g (h𝓖𝓕 (hS𝓖 hg))) hSnet ENNReal.ofReal_ne_top hev
  refine ⟨C, hC0, fun n => ?_⟩
  simp_rw [empProcSup_eq_of_pointwise h𝓖𝓕 (fun f hf => (h𝓕m f hf).aestronglyMeasurable)
    happrox hGi hG]
  exact hC n

/-- **The hypothesis `hC` of Theorem 3.6.6 for Donsker classes** (`measure_lt_kacEmpirical_sub_le`;
the book derives `E*‖Sₘ‖_𝓕 ≤ C √m` from the Donsker property by Lemmas 2.3.9 and 2.3.11,
pp. 177–178): under the hypotheses of `exists_lintegral_empProcSup_le_of_weakMoment`. -/
theorem exists_piSumOuterMean_centered_le_of_weakMoment (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (hwm : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) <
      ⨆ f ∈ 𝓕, ‖f (X 0 ω) - ∫ y, f y ∂(μ.map (X 0))‖ₑ}) atTop (𝓝 0))
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean (μ.map (X 0))
        (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂(μ.map (X 0))) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_empProcSup_le_of_weakMoment hX hind hid hpm hGi hG
    hf2 hnet hwm haec
  exact ⟨C, hC0, piSumOuterMean_centered_le_of_lintegral hX hind (fun i => (hid i).map_eq) hpm
    hGi hG hC⟩

/-- **`hC` for Donsker classes from weak convergence** (Lemmas 2.3.9 and 2.3.11, pp. 177–178):
`exists_piSumOuterMean_centered_le_of_weakMoment` with `hwm` derived from weak convergence of
`𝔾ₙ` to `ν` and `E_ν‖z‖² < ∞` (`hν2`, Proposition A.2.3, p. 605; for a tight limit it is
`lintegral_enorm_sq_ne_top_of_weakConv_empProcLInf`). -/
theorem exists_piSumOuterMean_centered_le_of_weakConv (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
      (fun i : Fin n => X i ω)) atTop ν)
    (hν2 : ∫⁻ z, ‖z‖ₑ ^ 2 ∂ν ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean (μ.map (X 0))
        (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂(μ.map (X 0))) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) :=
  exists_piSumOuterMean_centered_le_of_weakMoment hX hind hid hpm hGi hG hf2 hnet
    (tendsto_sq_mul_measure_lt_iSup_centered_of_weakConv hX hind hid hpm hGi hG hw hν2) haec

/-- **Bootstrap in probability for Donsker classes under the envelope condition of
Corollary 2.3.13** (van der Vaart and Wellner (2023), Theorem 3.7.1, (i) ⇒ (iii), p. 494, first
clause only): `exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment` with
`hwm` replaced by `t² P(G > t) → 0` for the integrable envelope `G`
(`tendsto_sq_mul_measure_lt_iSup_centered_of_envelope`). The hypothesis `hGt` is extra: the book
derives it from (i) by Corollary 2.3.13 (p. 179) when `‖P f‖_𝓕 < ∞`. Only the bounded Lipschitz
convergence of (iii) is proved; the asymptotic-measurability clause of (iii) and the converse
(iii) ⇒ (i) are not formalized, nor is Theorem 3.7.2. -/
theorem exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_envelope
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G (μ.map (X 0)))
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)))
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 *
      (μ.map (X 0)) {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf (μ.map (X 0)) hGi hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (bootLawLInf hG (fun i : Fin n => X i ω)) ν})
        atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_bootLawLInf_of_donsker_weakMoment hX hind hid hpm hGi
    hG hf2 hnet haec
    (tendsto_sq_mul_measure_lt_iSup_centered_of_envelope (hX 0).aemeasurable hGi hG hGt)

end Donsker

/-! ### The canonical model: `IsDonskerL2` classes -/

section Canonical

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **`hC` for `IsDonskerL2` classes** (Lemmas 2.3.9 and 2.3.11, pp. 177–178, with
Corollary 2.3.13, p. 179): a pointwise measurable class (Example 2.3.4, p. 174) satisfying the
library's `L₂(P)` Donsker property, with an integrable envelope `G` such that
`t² P(G > t) → 0`, has `E*‖∑_{i<m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`. The envelope condition
is the conclusion of Corollary 2.3.13 for a Donsker class with `‖P f‖_𝓕 < ∞` (here a hypothesis:
the book's derivation of it goes through Lemma 2.3.9 and Proposition A.2.3). The variants
`IsDonskerL2.exists_piSumOuterMean_centered_le_of_integrable` and
`IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le_of_integrable` discharge it. -/
theorem IsDonskerL2.exists_piSumOuterMean_centered_le {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕)
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)})
      atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  obtain ⟨hf2, hnet, haec⟩ := hD
  have hmap := map_canonSample P 0
  have h := exists_piSumOuterMean_centered_le_of_weakMoment (μ := canonLaw P) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) hpm
    (G := G) (by rw [hmap]; exact hGi) hG (by rw [hmap]; exact hf2) (by rw [hmap]; exact hnet)
    (tendsto_sq_mul_measure_lt_iSup_centered_of_envelope (measurable_canonSample 0).aemeasurable
      (by rw [hmap]; exact hGi) hG (by rw [hmap]; exact hGt))
    (by rw [hmap]; exact haec)
  rwa [hmap] at h

/-- **Theorem 3.6.6, rate part, for `IsDonskerL2` classes** (p. 491): under the hypotheses of
`IsDonskerL2.exists_piSumOuterMean_centered_le`, with `Nₙ ~ Po(n)` independent of the data,
there is `C ≥ 0` such that for all `n ≥ 1` and `M, K > 0`,
`P*(‖∑_{i<Nₙ} (δ_{Xᵢ} − P) − ∑_{i<n} (δ_{Xᵢ} − P)‖_𝓕 > K n^{1/4}) ≤ M⁻² + C √M / K`. -/
theorem IsDonskerL2.exists_measure_lt_kacEmpirical_sub_le {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hGi : Integrable G P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGt : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * P {z | (t : ℝ≥0∞) < ENNReal.ofReal (G z)})
      atTop (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖∑ i ∈ Finset.range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            ∑ i ∈ Finset.range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  obtain ⟨C, hC0, hC⟩ := hD.exists_piSumOuterMean_centered_le hpm hGi hG hGt
  have hi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hGi.mono' (hpm.1 f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG f hf z)
  exact ⟨C, hC0, fun n hn M K hM hK => measure_lt_kacEmpirical_sub_le P hi hC0 hC hn hM hK⟩

end Canonical

/-! ### Lemma 2.3.11, (ii) ⇔ (iii) -/

section Equivalence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

omit [IsProbabilityMeasure μ] in
/-- **Lemma 2.3.11, (iii) ⇒ (ii)** (van der Vaart and Wellner (2023), p. 178: "Condition (iii)
implies (ii) by Markov's inequality"), for a family `𝓗 δ` of countable classes of measurable
functions (in the applications `𝓗 δ = pairDiff 𝓖 P δ`), in the library's `ε`-`δ` forms. -/
theorem exists_eventually_measure_lt_empProcSup_le_of_lintegral (hX : ∀ i, Measurable (X i))
    {𝓗 : ℝ → Set (𝒳 → ℝ)} (hc : ∀ δ, (𝓗 δ).Countable) (hm : ∀ δ, ∀ h ∈ 𝓗 δ, Measurable h)
    (hmean : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal ε) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ENNReal.ofReal x < empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ η := by
  intro x hx η hη
  rcases eq_or_ne η ⊤ with rfl | hηt
  · exact ⟨1, one_pos, Eventually.of_forall fun _ => le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  obtain ⟨δ, hδ, hev⟩ := hmean (x * η.toReal) (mul_pos hx hηr)
  refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
  have hF : Measurable fun ω => empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) :=
    (measurable_empProcSup (hc δ) (hm δ) n).comp (measurable_pi_iff.2 fun i => hX i)
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  calc μ {ω | ENNReal.ofReal x < empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)}
      ≤ μ {ω | ENNReal.ofReal x ≤ empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} :=
        measure_mono fun ω hω =>
          (show ENNReal.ofReal x ≤ empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) from le_of_lt hω)
    _ ≤ (∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ) / ENNReal.ofReal x :=
        meas_ge_le_lintegral_div hF.aemeasurable hx0 ENNReal.ofReal_ne_top
    _ ≤ η := by
        refine ENNReal.div_le_of_le_mul (hn.trans_eq ?_)
        rw [ENNReal.ofReal_mul hx.le, ENNReal.ofReal_toReal hηt, mul_comm]

/-- **Lemma 2.3.11, (ii) ⇔ (iii)** (van der Vaart and Wellner (2023), p. 178), for the empirical
process indexed by a family `𝓗 δ` of countable classes of measurable integrable functions whose
centered evaluations are dominated by identically distributed `W k` with a weak second moment
`t² P(W₀ > t) → 0` (what Lemma 2.3.9 provides for a Donsker class): asymptotic equicontinuity
in probability is equivalent to asymptotic equicontinuity in mean, both in the library's `ε`-`δ`
form. (ii) ⇒ (iii) is `exists_eventually_lintegral_empProcSup_le_of_weak` (Hoffmann-Jørgensen's
inequality and Problem 2.3.3), (iii) ⇒ (ii) is Markov's inequality.

The book's (ii) and (iii) are limits along every `δₙ ↓ 0` together with total boundedness of
`(𝓕, ρ_Z)`. The `ε`-`δ` form here is equivalent to the sequential one when `δ ↦ 𝓗 δ` is
monotone (as `pairDiff 𝓖 P δ` is); total boundedness is not part of either side. With
`𝓗 δ = pairDiff 𝓖 P δ` the closeness is the uncentred `L₂(P)` distance, which dominates `ρ_P`,
so the library's (iii) is weaker than the book's. -/
theorem forall_measure_lt_empProcSup_iff_lintegral (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : ℝ → Set (𝒳 → ℝ)}
    (hc : ∀ δ, (𝓗 δ).Countable) (hm : ∀ δ, ∀ h ∈ 𝓗 δ, Measurable h)
    (hi : ∀ δ, ∀ h ∈ 𝓗 δ, Integrable h P) {W : ℕ → Ω → ℝ≥0∞} (hWm : ∀ k, Measurable (W k))
    (hWid : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hWw : Tendsto (fun t : ℝ≥0 => (t : ℝ≥0∞) ^ 2 * μ {ω | (t : ℝ≥0∞) < W 0 ω}) atTop (𝓝 0))
    (hW : ∀ δ k ω, supNorm (centeredEval P (𝓗 δ) X k ω) ≤ W k ω) :
    (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ENNReal.ofReal x < empProcSup P (𝓗 δ) (fun i : Fin n => X i ω)} ≤ η) ↔
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∫⁻ ω, empProcSup P (𝓗 δ) (fun i : Fin n => X i ω) ∂μ ≤ ENNReal.ofReal ε) :=
  ⟨fun h _ hε => exists_eventually_lintegral_empProcSup_le_of_weak hX hind hlaw hc hm hi hWm
    hWid hWw hW h hε, exists_eventually_measure_lt_empProcSup_le_of_lintegral hX hc hm⟩

end Equivalence

/-! ### Non-vacuity -/

/-- The Kac rate for a countably infinite class reached only through this file:
`{2^{-i} 1_{(−∞, i]} : i ∈ ℕ}` under any law `P` on `ℝ` is `IsDonskerL2` by Theorem 2.13.1
(`isDonskerL2_range_of_summable`, `∑ P fᵢ² ≤ ∑ 2^{-i} < ∞`), countable (hence pointwise
measurable) with envelope `1`; no VC or bracketing hypothesis is used. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : range (fun i : ℕ => (Iic (i : ℝ)).indicator (fun _ => (1 / 2 : ℝ) ^ i)),
            ‖∑ i ∈ Finset.range p.2, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P) -
              ∑ i ∈ Finset.range n, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  set f : ℕ → ℝ → ℝ := fun i => (Iic (i : ℝ)).indicator (fun _ => (1 / 2 : ℝ) ^ i)
  have hc0 : ∀ i : ℕ, (0 : ℝ) ≤ (1 / 2) ^ i := fun i => by positivity
  have hc1 : ∀ i : ℕ, (1 / 2 : ℝ) ^ i ≤ 1 := fun i => pow_le_one₀ (by norm_num) (by norm_num)
  have hm : ∀ i, Measurable (f i) := fun i => measurable_const.indicator measurableSet_Iic
  have habs : ∀ i x, |f i x| ≤ (1 / 2) ^ i := fun i x => by
    have h := norm_indicator_le_norm_self (s := Iic (i : ℝ)) (fun _ => (1 / 2 : ℝ) ^ i) x
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc0 i)] at h
  have h2 : ∀ i, MemLp (f i) 2 P := fun i =>
    (memLp_const ((1 / 2 : ℝ) ^ i)).of_le (hm i).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hc0 i)]; exact habs i x)
  have hsq : ∀ i x, f i x ^ 2 ≤ (1 / 2) ^ i := fun i x => by
    calc f i x ^ 2 = |f i x| * |f i x| := by rw [sq, abs_mul_abs_self]
      _ ≤ (1 / 2) ^ i * 1 :=
        mul_le_mul (habs i x) ((habs i x).trans (hc1 i)) (abs_nonneg _) (hc0 i)
      _ = (1 / 2) ^ i := mul_one _
  have hs : Summable fun i => ∫ x, f i x ^ 2 ∂P := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => sq_nonneg _)
      (fun i => ?_) summable_geometric_two
    calc ∫ x, f i x ^ 2 ∂P ≤ ∫ _, (1 / 2 : ℝ) ^ i ∂P :=
          integral_mono (h2 i).integrable_sq (integrable_const _) (hsq i)
      _ = (1 / 2) ^ i := by simp
  have hD : IsDonskerL2 P (range f) := isDonskerL2_range_of_summable h2 hs
  have hG : ∀ g ∈ range f, ∀ z, |g z| ≤ (fun _ => (1 : ℝ)) z := by
    rintro _ ⟨i, rfl⟩ z
    exact (habs i z).trans (hc1 i)
  have hpm : IsPointwiseMeasurable (range f) :=
    ⟨by rintro _ ⟨i, rfl⟩; exact hm i, range f, subset_rfl, countable_range f,
      fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩⟩
  refine hD.exists_measure_lt_kacEmpirical_sub_le hpm (integrable_const 1) hG ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hempty : {z : ℝ | (t : ℝ≥0∞) < ENNReal.ofReal 1} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_one, Set.mem_empty_iff_false, iff_false,
      not_lt]
    exact_mod_cast ht
  rw [hempty, measure_empty, mul_zero]

end EmpiricalProcess
