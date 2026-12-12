/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliSeparable

/-!
# Permanence of the Glivenko–Cantelli property for general classes (Theorem 2.10.5)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.2,
Theorem 2.10.5 (p. 282) and the extension of its proof to general Glivenko–Cantelli classes
(p. 283): if `𝓕₁, …, 𝓕ₖ` are `P`-Glivenko–Cantelli classes with integrable envelopes and
`φ : ℝᵏ → ℝ` is continuous, then `φ ∘ (𝓕₁, …, 𝓕ₖ)` is `P`-Glivenko–Cantelli provided it has an
integrable envelope.

The book proves the theorem first for "appropriately measurable" classes and then passes to
general classes through separable versions: a Glivenko–Cantelli class with an integrable
envelope is separable in `L₁(P)` (Problem 2.4.11), so it has a pointwise separable version
(Theorem 2.3.18, from a consistent lifting, Proposition 2.3.17), and Theorem 2.3.16 transfers
the Glivenko–Cantelli property between the class and its version.

## Main results

* `ae_sum_abs_le_two_mul_of_measurableSet`, `ae_sum_abs_le_two_mul_of_le`: **the key step of
  Theorems 2.3.15–2.3.16** (pp. 180–181) almost surely: for a class `𝓓` of functions vanishing
  `P`-almost everywhere, if `|∑_{i<n} d(Xᵢ)| ≤ Eₙ` for all `d ∈ 𝓓` with measurable `Eₙ`, then
  `∑_{i<n} |d(Xᵢ)| ≤ 2 Eₙ` for all `n` and `d`, almost surely.
* `exists_abs_sub_le_add_mul_sum`: the form of Lemma 2.10.6 (p. 283) used here: on a cube,
  `|φ(a) − φ(b)| ≤ ε + C ∑ⱼ |aⱼ − bⱼ|`.
* `tendsto_eLpNorm_indicator_comp_sub`: `L₁(P)` convergence of `1_A φ(g⁽ᵐ⁾)` from that of the
  coordinates, on a set `A` where all coordinates are bounded.
* `IsLifting.abs_apply_arctan_le`: `|ρ(arctan ∘ f)| ≤ ρ(arctan ∘ F)` for an envelope `F`.
* `isGlivenkoCantelli_compClass_of_hasConsistentLifting`: **Theorem 2.10.5** for general
  Glivenko–Cantelli classes, for every probability measure admitting a consistent lifting.
* `isGlivenkoCantelli_compClass_general`: **Theorem 2.10.5** for general classes, with the
  existence of consistent liftings (Talagrand 1982) as the explicit hypothesis
  `ConsistentLiftingExistence`.

## The proof

Let `F = ∑ⱼ Fⱼ⁺`, `A_k = {F ≤ k + 1}`, and let `ρ` be a consistent lifting of `L_∞(P)`.
1. Each `𝓕ⱼ` is separable in `L₁(P)` (Problem 2.4.11, `IsGlivenkoCantelli.isSeparableLp_one`),
   so Theorem 2.3.18 (`IsConsistentLifting.exists_countable_forall_tendsto`, with
   `T f = arctan ∘ f`) gives a countable `𝓖ⱼ ⊆ 𝓕ⱼ` such that, off `Pⁿ`-null sets, every
   `f ∈ 𝓕ⱼ` is the `L₁(P)` limit of `gₘ ∈ 𝓖ⱼ` with `ρ(arctan ∘ gₘ)(xᵢ) → ρ(arctan ∘ f)(xᵢ)`.
2. The version is `f̃ = tan ∘ ρ(arctan ∘ f)` (`liftingVersion`). Because `|f| ≤ Fⱼ`,
   `|ρ(arctan ∘ f)| ≤ ρ(arctan ∘ Fⱼ)`, which is `< π/2` off a `P`-null set that does not depend on
   `f`; so almost surely `gₘ(Xᵢ) = g̃ₘ(Xᵢ) → f̃(Xᵢ)` in `ℝ` for every `f` and `i`.
3. Measurable modifications `𝓖ⱼ'` of the countable classes `𝓖ⱼ` are Glivenko–Cantelli
   (`IsGlivenkoCantelli.image_of_ae_eq`), and the truncated composed classes
   `𝓒_k = {1_{A_k} φ(g) : g ∈ ∏ 𝓖ⱼ'}` converge almost surely by the countable case of the theorem
   (Theorem 2.4.3 in both directions and the entropy step of Lemma 2.10.6).
4. From step 2, `|(ℙₙ − P) f̃| ≤ ‖ℙₙ − P‖_{𝓕ⱼ}`, so `|ℙₙ(f − f̃)| ≤ 2 ‖ℙₙ − P‖*_{𝓕ⱼ}`, and the key
   step gives `sup_f ℙₙ|f − f̃| ≤ 4 ‖ℙₙ − P‖*_{𝓕ⱼ} → 0` almost surely.
5. For `f ∈ ∏ 𝓕ⱼ`, `(ℙₙ − P) 1_{A_k} φ(f)` is at most `‖ℙₙ − P‖_{𝓒_k}` (approximating
   `1_{A_k} φ(f̃)` at the sample) plus `ε + C ∑ⱼ ℙₙ|fⱼ − f̃ⱼ|`, and `‖ℙₙ − P‖_{φ ∘ 𝓕}` is at most
   that plus `ℙₙ(H 1_{A_kᶜ}) + P(H 1_{A_kᶜ})`. The infimum over `k` and `ε` of these measurable
   bounds is a measurable majorant tending to zero almost surely.

## Deviations from the book

* **Liftings.** The existence of consistent liftings (Proposition 2.3.17, Talagrand 1982) is
  not proved; `isGlivenkoCantelli_compClass_of_hasConsistentLifting` assumes that `P` has one,
  and `isGlivenkoCantelli_compClass_general` assumes `ConsistentLiftingExistence` (true; see its
  docstring). For measures charging every point the identity is a consistent lifting
  (`hasConsistentLifting_of_measure_singleton_ne_zero`), which gives an unconditional example.
* **Envelopes.** The envelopes `Fⱼ` of the `𝓕ⱼ` and `H` of `φ ∘ 𝓕` are measurable (the book:
  integrable, which for outer integrals allows non-measurable envelopes).
* **Route.** The book reduces to uniformly bounded classes, applies the measurable case to the
  separable versions `𝓕̃ⱼ` and transfers back with Theorem 2.3.16, which concerns convergence in
  outer probability; the upgrade of the weak Glivenko–Cantelli property of `φ ∘ 𝓕` to outer
  almost sure convergence ("it suffices to show weak Glivenko–Cantelli", p. 283) needs Lemma 2.4.6
  in the book's generality (measurable covers), which is formalized here only for pointwise
  separable classes. Here the argument stays almost sure throughout: the key
  step of Theorem 2.3.15 is proved pathwise for all `n` at once off one null set, and the
  measurable case is applied only to countable classes. The book's reduction to bounded classes
  ("not a loss of generality", p. 283) leaves a gap in justification for general classes, easily
  repaired; here it is replaced by truncation of the composed class at `A_k`, as in the first
  part of the proof.
* **Unbounded classes.** The book's version for unbounded classes, `ψ⁻¹ ∘ ρ(ψ ∘ f)`, may take
  infinite values (see `EmpiricalProcess.Donsker.SeparableVersion`). With an envelope `Fⱼ` this
  happens only on a `P`-null set common to all members (step 2), which the observations avoid
  almost surely, so real values suffice here.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### The key step of Theorem 2.3.15, almost surely -/

section KeyStep

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **The key step of Theorem 2.3.15 on a measurable set** (pp. 180–181): let every `d ∈ 𝓓`
vanish `P`-almost everywhere, and let `U` be a measurable set of sequences on which
`|∑_{i<n} d(ωᵢ)| ≤ c` for all `d ∈ 𝓓`. Then almost every `ω ∈ U` satisfies
`∑_{i<n} |d(ωᵢ)| ≤ 2c` for all `d ∈ 𝓓`. The proof is that of `measure_two_mul_lt_sum_abs_le`. -/
theorem ae_sum_abs_le_two_mul_of_measurableSet {𝓓 : Set (𝒳 → ℝ)} (h0 : ∀ d ∈ 𝓓, d =ᵐ[P] 0)
    (n : ℕ) (c : ℝ) {U : Set (ℕ → 𝒳)} (hU : MeasurableSet U)
    (hUb : ∀ ω ∈ U, ∀ d ∈ 𝓓, |∑ i ∈ Finset.range n, d (ω i)| ≤ c) :
    ∀ᵐ ω ∂canonLaw P, ω ∈ U → ∀ d ∈ 𝓓, ∑ i ∈ Finset.range n, |d (ω i)| ≤ 2 * c := by
  classical
  set ν := canonLaw P with hν
  set S : Finset ℕ → Set ((ℕ → 𝒳) × (ℕ → 𝒳)) := fun I =>
    (fun q => piMix (· ∈ I) q.1 q.2) ⁻¹' U with hSdef
  have hS : ∀ I, MeasurableSet (S I) := fun I => measurable_piMix _ hU
  set g : Finset ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun I ω => ν (Prod.mk ω ⁻¹' S I) with hgdef
  have hg : ∀ I, Measurable (g I) := fun I => measurable_measure_prodMk_left (hS I)
  have hgmix : ∀ I ω ω', g I (piMix (· ∈ I) ω ω') = g I ω := fun I ω ω' => by
    simp only [hgdef, hSdef, Set.preimage, Set.mem_ofPred_eq, piMix_piMix]
  set V : Finset ℕ → Set (ℕ → 𝒳) := fun I => U ∩ {ω | g I ω = 0} with hVdef
  have hV : ∀ I, ν (V I) = 0 := by
    intro I
    have hVm : MeasurableSet (V I) := hU.inter (measurableSet_eq_fun (hg I) measurable_const)
    have hmap : (ν.prod ν).map (fun q => piMix (· ∈ I) q.1 q.2) = ν :=
      map_piMix_infinitePi (fun _ : ℕ => P) (· ∈ I)
    rw [← hmap, Measure.map_apply (measurable_piMix _) hVm,
      Measure.prod_apply ((measurable_piMix _) hVm)]
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero
    by_cases hω : g I ω = 0
    · refine measure_mono_null (fun ω' hω' => ?_) hω
      exact hω'.1
    · convert measure_empty (μ := ν)
      ext ω'
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h2⟩
      exact hω ((hgmix I ω ω').symm.trans h2)
  have hnull : ν (⋃ I ∈ (Finset.range n).powerset, V I) = 0 :=
    le_antisymm ((measure_biUnion_finset_le _ _).trans (by simp [hV])) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω hωU d hd
  refine sum_abs_le_two_mul_of_forall_subset fun I hI => ?_
  have hgI : g I ω ≠ 0 := fun h =>
    hω (mem_iUnion₂.2 ⟨I, Finset.mem_powerset.2 hI, hωU, h⟩)
  have hae : ∀ᵐ ω' ∂ν, ∀ j : ℕ, d (ω' j) = 0 :=
    ae_forall_coord_of_ae (p := fun x => d x = 0) (h0 d hd)
  obtain ⟨ω', hω'S, hω'0⟩ : ∃ ω' ∈ Prod.mk ω ⁻¹' S I, ∀ j : ℕ, d (ω' j) = 0 := by
    by_contra hcon
    push Not at hcon
    refine hgI (measure_mono_null (fun ω' hω' => ?_) (ae_iff.1 hae))
    obtain ⟨j, hj⟩ := hcon ω' hω'
    exact fun h => hj (h j)
  have hb := hUb _ hω'S d hd
  have hsum : ∑ i ∈ Finset.range n, d (piMix (· ∈ I) ω ω' i) = ∑ i ∈ I, d (ω i) := by
    rw [← Finset.sum_subset hI (fun i _ hi => by simp [piMix, hi, hω'0 i])]
    exact Finset.sum_congr rfl fun i hi => by simp [piMix, hi]
  rwa [hsum] at hb

/-- **The key step of Theorems 2.3.15–2.3.16, almost surely** (pp. 180–181): let every `d ∈ 𝓓`
vanish `P`-almost everywhere, and let `Eₙ` be measurable with `|∑_{i<n} d(ωᵢ)| ≤ Eₙ(ω)` for all
`n` and `d ∈ 𝓓`, almost surely. Then almost surely `∑_{i<n} |d(ωᵢ)| ≤ 2 Eₙ(ω)` for all `n` and
`d ∈ 𝓓`. The book proves the corresponding inequality between outer probabilities at a fixed
`n` (`measure_two_mul_lt_sum_abs_le`). The hypotheses hold, with `𝓓 = {f − f̃}` for a lifting
version `f̃`, in the proof of `isGlivenkoCantelli_compClass_of_hasConsistentLifting`. -/
theorem ae_sum_abs_le_two_mul_of_le {𝓓 : Set (𝒳 → ℝ)} (h0 : ∀ d ∈ 𝓓, d =ᵐ[P] 0)
    {E : ℕ → (ℕ → 𝒳) → ℝ≥0∞} (hEm : ∀ n, Measurable (E n))
    (hE : ∀ᵐ ω ∂canonLaw P, ∀ n, ∀ d ∈ 𝓓,
      ENNReal.ofReal |∑ i ∈ Finset.range n, d (ω i)| ≤ E n ω) :
    ∀ᵐ ω ∂canonLaw P, ∀ n, ∀ d ∈ 𝓓,
      ENNReal.ofReal (∑ i ∈ Finset.range n, |d (ω i)|) ≤ 2 * E n ω := by
  set ν := canonLaw P with hν
  set B := {ω : ℕ → 𝒳 | ¬ ∀ n, ∀ d ∈ 𝓓,
    ENNReal.ofReal |∑ i ∈ Finset.range n, d (ω i)| ≤ E n ω} with hBdef
  set G := toMeasurable ν B with hGdef
  have hG0 : ν G = 0 := by rw [hGdef, measure_toMeasurable]; exact ae_iff.1 hE
  have hGm : MeasurableSet G := measurableSet_toMeasurable _ _
  have key : ∀ (n : ℕ) (q : ℚ), ∀ᵐ ω ∂ν, ω ∈ {ω | E n ω < ENNReal.ofReal q} ∩ Gᶜ →
      ∀ d ∈ 𝓓, ∑ i ∈ Finset.range n, |d (ω i)| ≤ 2 * q := by
    intro n q
    refine ae_sum_abs_le_two_mul_of_measurableSet h0 n q
      ((measurableSet_lt (hEm n) measurable_const).inter hGm.compl) fun ω hω d hd => ?_
    have hωB : ω ∉ B := fun h => hω.2 (subset_toMeasurable _ _ h)
    simp only [hBdef, Set.mem_ofPred_eq, not_not] at hωB
    have h1 := (hωB n d hd).trans_lt hω.1
    exact ((ENNReal.ofReal_lt_ofReal_iff'.1 h1).1).le
  have hall : ∀ᵐ ω ∂ν, ∀ (n : ℕ) (q : ℚ), ω ∈ {ω | E n ω < ENNReal.ofReal q} ∩ Gᶜ →
      ∀ d ∈ 𝓓, ∑ i ∈ Finset.range n, |d (ω i)| ≤ 2 * q :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun q => key n q
  filter_upwards [hall, measure_eq_zero_iff_ae_notMem.1 hG0] with ω hω hωG n d hd
  rcases eq_top_or_lt_top (E n ω) with htop | hlt
  · rw [htop, ENNReal.mul_top two_ne_zero]; exact le_top
  set t := (E n ω).toReal with htdef
  have hEt : E n ω = ENNReal.ofReal t := (ENNReal.ofReal_toReal hlt.ne).symm
  have hle : ∑ i ∈ Finset.range n, |d (ω i)| ≤ 2 * t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show t < (∑ i ∈ Finset.range n, |d (ω i)|) / 2 by linarith)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt ENNReal.toReal_nonneg hq1
    have hmem : ω ∈ {ω | E n ω < ENNReal.ofReal q} ∩ Gᶜ := by
      refine ⟨?_, hωG⟩
      simp only [Set.mem_ofPred_eq]
      rw [hEt]
      exact (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1
    have := hω n q hmem d hd
    linarith
  rw [hEt, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hle

end KeyStep

/-! ### Continuity estimates -/

section Continuity

variable {ι : Type*} [Fintype ι]

/-- **Lemma 2.10.6 in the form used here** (p. 283): for continuous `φ : ℝ^ι → ℝ`, `K ∈ ℝ` and
`ε > 0` there is `C ≥ 0` with `|φ(a) − φ(b)| ≤ ε + C ∑ⱼ |aⱼ − bⱼ|` for all `a, b` in the cube
`[−K, K]^ι` (uniform continuity on the cube where `a` and `b` are close, boundedness elsewhere).
Averaging over the observations gives the book's lemma with an explicit modulus. -/
theorem exists_abs_sub_le_add_mul_sum {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) (K : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ι → ℝ, (∀ j, |a j| ≤ K) → (∀ j, |b j| ≤ K) →
      |φ a - φ b| ≤ ε + C * ∑ j, |a j - b j| := by
  set Q : Set (ι → ℝ) := Set.pi univ fun _ => Icc (-K) K with hQdef
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
    (hQ.uniformContinuousOn_of_continuous hφ.continuousOn) ε hε
  refine ⟨2 * max B 0 / δ, by positivity, fun a b ha hb => ?_⟩
  have haQ : a ∈ Q := mem_univ_pi.2 fun j => abs_le.1 (ha j)
  have hbQ : b ∈ Q := mem_univ_pi.2 fun j => abs_le.1 (hb j)
  have hsum0 : 0 ≤ ∑ j, |a j - b j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  by_cases h : ∀ j, |a j - b j| < δ
  · have hd : dist a b < δ := (dist_pi_lt_iff hδ).2 fun j => by rw [Real.dist_eq]; exact h j
    have := hδφ a haQ b hbQ hd
    rw [Real.dist_eq] at this
    exact this.le.trans (le_add_of_nonneg_right (by positivity))
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have ha' := hB a haQ
    have hb' := hB b hbQ
    rw [Real.norm_eq_abs] at ha' hb'
    have h1 : |φ a - φ b| ≤ 2 * max B 0 := by
      have := abs_sub (φ a) (φ b)
      linarith [le_max_left B 0]
    have hs : δ ≤ ∑ j, |a j - b j| := hj.trans (Finset.single_le_sum
      (f := fun j => |a j - b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    have h2 : 2 * max B 0 ≤ 2 * max B 0 / δ * ∑ j, |a j - b j| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    linarith

theorem aestronglyMeasurable_comp_pi {μ : Measure 𝒳} {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ)
    {f : ι → 𝒳 → ℝ} (hf : ∀ j, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (fun z => φ fun j => f j z) μ :=
  (hφ.measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun j => (hf j).aemeasurable)).aestronglyMeasurable

/-- **`L₁(P)` convergence of compositions on a truncation set**: if `g⁽ᵐ⁾ⱼ → fⱼ` in `L₁(P)` for
every `j`, and all coordinates are bounded by `K` on a measurable set `A`, then
`1_A φ(g⁽ᵐ⁾) → 1_A φ(f)` in `L₁(P)`, for continuous `φ`. -/
theorem tendsto_eLpNorm_indicator_comp_sub {P : Measure 𝒳} [IsProbabilityMeasure P]
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {K : ℝ} {A : Set 𝒳} (hAm : MeasurableSet A)
    {f : ι → 𝒳 → ℝ} {g : ℕ → ι → 𝒳 → ℝ} (hfm : ∀ j, AEStronglyMeasurable (f j) P)
    (hgm : ∀ m j, AEStronglyMeasurable (g m j) P) (hf : ∀ z ∈ A, ∀ j, |f j z| ≤ K)
    (hg : ∀ m, ∀ z ∈ A, ∀ j, |g m j z| ≤ K)
    (hL : ∀ j, Tendsto (fun m => eLpNorm (g m j - f j) 1 P) atTop (𝓝 0)) :
    Tendsto (fun m => eLpNorm (A.indicator (fun z => φ fun j => g m j z) -
      A.indicator (fun z => φ fun j => f j z)) 1 P) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  obtain ⟨C, hC0, hC⟩ := exists_abs_sub_le_add_mul_sum hφ K (half_pos hr)
  have hbound : ∀ m, eLpNorm (A.indicator (fun z => φ fun j => g m j z) -
      A.indicator (fun z => φ fun j => f j z)) 1 P ≤
      ENNReal.ofReal (r / 2) + ENNReal.ofReal C * ∑ j, eLpNorm (g m j - f j) 1 P := by
    intro m
    have hmeas : AEStronglyMeasurable (A.indicator (fun z => φ fun j => g m j z) -
        A.indicator (fun z => φ fun j => f j z)) P :=
      ((aestronglyMeasurable_comp_pi hφ (hgm m)).indicator hAm).sub
        ((aestronglyMeasurable_comp_pi hφ hfm).indicator hAm)
    have hdm : ∀ j, AEMeasurable (fun z => ‖(g m j - f j) z‖ₑ) P := fun j =>
      ((hgm m j).sub (hfm j)).enorm
    rw [eLpNorm_one_eq_lintegral_enorm hmeas]
    calc ∫⁻ z, ‖(A.indicator (fun z => φ fun j => g m j z) -
          A.indicator (fun z => φ fun j => f j z)) z‖ₑ ∂P
        ≤ ∫⁻ z, (ENNReal.ofReal (r / 2) + ENNReal.ofReal C * ∑ j, ‖(g m j - f j) z‖ₑ) ∂P := by
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ A
          · simp only [Pi.sub_apply, indicator_of_mem hz]
            rw [Real.enorm_eq_ofReal_abs]
            refine (ENNReal.ofReal_le_ofReal
              (hC _ _ (fun j => hg m z hz j) (fun j => hf z hz j))).trans_eq ?_
            rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hC0,
              ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
            simp only [Real.enorm_eq_ofReal_abs]
          · simp only [Pi.sub_apply, indicator_of_notMem hz, sub_zero, enorm_zero]
            exact zero_le
      _ = ENNReal.ofReal (r / 2) + ENNReal.ofReal C * ∑ j, eLpNorm (g m j - f j) 1 P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun j _ => hdm j),
            lintegral_finsetSum' _ fun j _ => hdm j]
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [eLpNorm_one_eq_lintegral_enorm ((hgm m j).sub (hfm j))]
  have hlim : Tendsto (fun m => ENNReal.ofReal (r / 2) + ENNReal.ofReal C *
      ∑ j, eLpNorm (g m j - f j) 1 P) atTop (𝓝 (ENNReal.ofReal (r / 2))) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hL j
    simp only [Finset.sum_const_zero] at h
    have := (tendsto_const_nhds (x := ENNReal.ofReal (r / 2))).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top))
    simpa using this
  have hlt : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with m hm
  exact (hbound m).trans (hm.le.trans hrη.le)

end Continuity

/-! ### Sample-level bounds -/

section Sample

variable {P : Measure 𝒳}

omit [MeasurableSpace 𝒳] in
/-- The suprema over a class at `n > 0` on the canonical space and at the first `n`
observations agree. -/
theorem canonEmpiricalSup_eq_empiricalSup [MeasurableSpace 𝒳] (P : Measure 𝒳)
    (𝓗 : Set (𝒳 → ℝ)) {n : ℕ} (hn : 0 < n) (ω : ℕ → 𝒳) :
    canonEmpiricalSup P 𝓗 n ω = empiricalSup P 𝓗 n (fun i : Fin n => ω i) := by
  simp only [canonEmpiricalSup, empiricalSup, ofReal_abs_empDev_eq P hn]

/-- At a sample `y`, if `h'` is a limit at `y₁, …, yₙ` and in mean of members of `𝓒`, and
`P h = P h'`, then `|(ℙₙ − P) h| ≤ ‖ℙₙ − P‖_𝓒 + ℙₙ|h − h'|`. -/
theorem enorm_mean_le_empiricalSup_add {𝓒 : Set (𝒳 → ℝ)} {n : ℕ} (y : Fin n → 𝒳)
    {h h' : 𝒳 → ℝ} (hint : ∫ z, h z ∂P = ∫ z, h' z ∂P) {c : ℕ → 𝒳 → ℝ} (hc : ∀ m, c m ∈ 𝓒)
    (hcy : ∀ i, Tendsto (fun m => c m (y i)) atTop (𝓝 (h' (y i))))
    (hcint : Tendsto (fun m => ∫ z, c m z ∂P) atTop (𝓝 (∫ z, h' z ∂P))) :
    ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)‖ₑ ≤
      empiricalSup P 𝓒 n y + ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |h (y i) - h' (y i)|) := by
  have hsplit : (n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P) =
      (n : ℝ)⁻¹ * ∑ i, (h' (y i) - ∫ z, h' z ∂P) + (n : ℝ)⁻¹ * ∑ i, (h (y i) - h' (y i)) := by
    rw [hint, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · have ht : Tendsto (fun m => ‖(n : ℝ)⁻¹ * ∑ i, (c m (y i) - ∫ z, c m z ∂P)‖ₑ) atTop
        (𝓝 ‖(n : ℝ)⁻¹ * ∑ i, (h' (y i) - ∫ z, h' z ∂P)‖ₑ) :=
      (continuous_enorm.tendsto _).comp (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun i _ => (hcy i).sub hcint))
    exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓒) =>
      ‖(n : ℝ)⁻¹ * ∑ i, (g (y i) - ∫ z, g z ∂P)‖ₑ) (c m) (hc m) le_rfl
  · rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

variable {ι : Type*} [Fintype ι]

/-- **The comparison step of the proof of Theorem 2.10.5** (p. 283) at a sample: if
`1_A φ(f')` is a limit at the sample points and in mean of members of `𝓒`, the coordinates of
`f` and `f'` lie in `[−K, K]` at the sample points in `A`, and
`|φ(a) − φ(b)| ≤ ε + C ∑ⱼ |aⱼ − bⱼ|` on that cube, then
`|(ℙₙ − P) 1_A φ(f)| ≤ ‖ℙₙ − P‖_𝓒 + ε + C ∑ⱼ ℙₙ|fⱼ − f'ⱼ|`. -/
theorem enorm_mean_indicator_comp_le {φ : (ι → ℝ) → ℝ} {A : Set 𝒳} {K C ε : ℝ} (hC0 : 0 ≤ C)
    (hε : 0 ≤ ε)
    (hC : ∀ a b : ι → ℝ, (∀ j, |a j| ≤ K) → (∀ j, |b j| ≤ K) →
      |φ a - φ b| ≤ ε + C * ∑ j, |a j - b j|)
    {𝓒 : Set (𝒳 → ℝ)} {n : ℕ} (hn : 0 < n) (y : Fin n → 𝒳) {f f' : ι → 𝒳 → ℝ}
    (hfK : ∀ i, y i ∈ A → ∀ j, |f j (y i)| ≤ K) (hf'K : ∀ i, y i ∈ A → ∀ j, |f' j (y i)| ≤ K)
    (hint : ∫ z, A.indicator (fun z => φ fun j => f j z) z ∂P =
      ∫ z, A.indicator (fun z => φ fun j => f' j z) z ∂P)
    {c : ℕ → 𝒳 → ℝ} (hc : ∀ m, c m ∈ 𝓒)
    (hcy : ∀ i, Tendsto (fun m => c m (y i)) atTop
      (𝓝 (A.indicator (fun z => φ fun j => f' j z) (y i))))
    (hcint : Tendsto (fun m => ∫ z, c m z ∂P) atTop
      (𝓝 (∫ z, A.indicator (fun z => φ fun j => f' j z) z ∂P))) :
    ‖(n : ℝ)⁻¹ * ∑ i, (A.indicator (fun z => φ fun j => f j z) (y i) -
        ∫ z, A.indicator (fun z => φ fun j => f j z) z ∂P)‖ₑ ≤
      empiricalSup P 𝓒 n y + (ENNReal.ofReal ε + ENNReal.ofReal C *
        ∑ j, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |f j (y i) - f' j (y i)|)) := by
  refine (enorm_mean_le_empiricalSup_add y hint hc hcy hcint).trans (add_le_add le_rfl ?_)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ i, |A.indicator (fun z => φ fun j => f j z) (y i) -
      A.indicator (fun z => φ fun j => f' j z) (y i)| ≤
      ε + C * ∑ j, |f j (y i) - f' j (y i)| := fun i => by
    by_cases hy : y i ∈ A
    · simp only [indicator_of_mem hy]
      exact hC _ _ (hfK i hy) (hf'K i hy)
    · simp only [indicator_of_notMem hy, sub_zero, abs_zero]
      exact add_nonneg hε (mul_nonneg hC0 (Finset.sum_nonneg fun j _ => abs_nonneg _))
  have e1 : ∑ i, (ε + C * ∑ j, |f j (y i) - f' j (y i)|) =
      n * ε + C * ∑ j, ∑ i, |f j (y i) - f' j (y i)| := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
  have e2 : ∑ j, (n : ℝ)⁻¹ * ∑ i, |f j (y i) - f' j (y i)| =
      (n : ℝ)⁻¹ * ∑ j, ∑ i, |f j (y i) - f' j (y i)| := by
    rw [Finset.mul_sum]
  calc ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |A.indicator (fun z => φ fun j => f j z) (y i) -
        A.indicator (fun z => φ fun j => f' j z) (y i)|)
      ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (ε + C * ∑ j, |f j (y i) - f' j (y i)|)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => hpt i) (by positivity))
    _ = ENNReal.ofReal (ε + C * ∑ j, (n : ℝ)⁻¹ * ∑ i, |f j (y i) - f' j (y i)|) := by
        congr 1
        rw [e1, e2, mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
        ring
    _ = ENNReal.ofReal ε + ENNReal.ofReal C *
          ∑ j, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, |f j (y i) - f' j (y i)|) := by
        rw [ENNReal.ofReal_add hε (mul_nonneg hC0 (Finset.sum_nonneg fun j _ => by positivity)),
          ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]

end Sample

/-! ### Liftings and envelopes -/

/-- For an envelope `F` of `f` (`|f| ≤ F` everywhere), `|ρ(arctan ∘ f)| ≤ ρ(arctan ∘ F)`
everywhere, for a lifting `ρ` (monotonicity and linearity, p. 181). -/
theorem IsLifting.abs_apply_arctan_le {P : Measure 𝒳} {ρ : (𝒳 → ℝ) → 𝒳 → ℝ}
    (hρ : IsLifting P ρ) {f F : 𝒳 → ℝ} (hf : AEStronglyMeasurable f P)
    (hF : AEStronglyMeasurable F P) (hfF : ∀ z, |f z| ≤ F z) (z : 𝒳) :
    |ρ (fun y => Real.arctan (f y)) z| ≤ ρ (fun y => Real.arctan (F y)) z := by
  have h1 := hρ.mono (memLp_top_arctan_comp hf) (memLp_top_arctan_comp hF)
    (Eventually.of_forall fun y => Real.arctan_strictMono.monotone (le_of_abs_le (hfF y)))
  have h2 := hρ.mono (memLp_top_arctan_comp hF.neg) (memLp_top_arctan_comp hf)
    (Eventually.of_forall fun y => Real.arctan_strictMono.monotone (neg_le_of_abs_le (hfF y)))
  have h3 : ρ (fun y => Real.arctan ((-F) y)) = -ρ (fun y => Real.arctan (F y)) := by
    rw [show (fun y => Real.arctan ((-F) y)) = -(fun y => Real.arctan (F y)) from
      funext fun y => by simp [Real.arctan_neg]]
    exact hρ.map_neg (memLp_top_arctan_comp hF)
  rw [h3] at h2
  have h2z := h2 z
  have h1z := h1 z
  simp only [Pi.neg_apply] at h2z
  exact abs_le.2 ⟨by linarith, h1z⟩

omit [MeasurableSpace 𝒳] in
/-- At a point where `|ρ(arctan ∘ f)| < π/2`, convergence of `ρ(arctan ∘ gₘ)` to
`ρ(arctan ∘ f)` gives convergence of the versions `tan ∘ ρ(arctan ∘ gₘ)` to `tan ∘ ρ(arctan ∘ f)`
in `ℝ`. -/
theorem tendsto_liftingVersion_of_tendsto {ρ : (𝒳 → ℝ) → 𝒳 → ℝ} {f : 𝒳 → ℝ}
    {g : ℕ → 𝒳 → ℝ} {x : 𝒳}
    (hconv : Tendsto (fun m => ρ (fun z => Real.arctan (g m z)) x) atTop
      (𝓝 (ρ (fun z => Real.arctan (f z)) x)))
    (hx : |ρ (fun z => Real.arctan (f z)) x| < Real.pi / 2) :
    Tendsto (fun m => liftingVersion ρ (g m) x) atTop (𝓝 (liftingVersion ρ f x)) := by
  have hcos : Real.cos (ρ (fun z => Real.arctan (f z)) x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hx).1], (abs_lt.1 hx).2⟩).ne'
  exact (Real.continuousAt_tan.2 hcos).tendsto.comp hconv

/-- A sequence in `[0, ∞]` that is eventually below each member of a family of sequences, whose
limits have infimum `0`, tends to `0`. -/
theorem tendsto_zero_of_forall_le_of_tendsto {κ : Type*} {u : ℕ → ℝ≥0∞} {w : κ → ℕ → ℝ≥0∞}
    {c : κ → ℝ≥0∞} (hle : ∀ i, ∀ᶠ n in atTop, u n ≤ w i n)
    (hw : ∀ i, Tendsto (w i) atTop (𝓝 (c i))) (hc : ∀ η : ℝ≥0∞, 0 < η → ∃ i, c i < η) :
    Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨i, hi⟩ := hc η hη
  filter_upwards [hle i, (hw i).eventually (gt_mem_nhds hi)] with n h1 h2
  exact h1.trans h2.le

/-! ### Theorem 2.10.5 for general Glivenko–Cantelli classes -/

section General

variable {ι : Type*} [Fintype ι]

/-- **Theorem 2.10.5** (permanence of the Glivenko–Cantelli property, p. 282) for general
Glivenko–Cantelli classes, as in the extension on p. 283: let `P` admit a consistent lifting
(Proposition 2.3.17), `ι` be finite, `φ : ℝ^ι → ℝ` continuous, and for each `j` let `𝓕ⱼ` be
`P`-Glivenko–Cantelli with a measurable envelope `Fⱼ`, `P Fⱼ < ∞`. If `φ ∘ (𝓕ⱼ)ⱼ` has a
measurable envelope `H` with `P H < ∞`, it is `P`-Glivenko–Cantelli. No measurability of the
members of the `𝓕ⱼ` is assumed beyond the integrability that the Glivenko–Cantelli property
includes. The deviations from the book (measurable envelopes, the lifting hypothesis, an almost
sure route instead of the reduction to bounded classes and the weak Glivenko–Cantelli property)
are listed in the module docstring, which also outlines the proof. -/
theorem isGlivenkoCantelli_compClass_of_hasConsistentLifting (P : Measure 𝒳)
    [IsProbabilityMeasure P] (hlift : HasConsistentLifting P) {𝓕 : ι → Set (𝒳 → ℝ)}
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) P)
    (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z) (hGC : ∀ j, IsGlivenkoCantelli P (𝓕 j))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) := by
  classical
  obtain ⟨ρ, ρn, hρ⟩ := hlift
  -- nonnegative envelopes
  set E : ι → 𝒳 → ℝ := fun j z => max (F j z) 0 with hEdef
  have hEm : ∀ j, Measurable (E j) := fun j => (hFm j).max measurable_const
  have hEi : ∀ j, Integrable (E j) P := fun j => (hFi j).sup (integrable_const 0)
  have hE0 : ∀ j z, 0 ≤ E j z := fun j z => le_max_right _ _
  have hFE : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ E j z := fun j f hf z =>
    (hF j f hf z).trans (le_max_left _ _)
  have h𝓕ae : ∀ j, ∀ f ∈ 𝓕 j, AEStronglyMeasurable f P := fun j f hf =>
    ((hGC j).1 f hf).aestronglyMeasurable
  have h𝓗i : ∀ h ∈ compClass φ 𝓕, Integrable h P := by
    rintro _ ⟨f, hf, rfl⟩
    exact hHi.mono' (aestronglyMeasurable_comp_pi hφ fun j => h𝓕ae j (f j) (hf j (mem_univ j)))
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hH _ ⟨f, hf, rfl⟩ z)
  -- Step 1: countable subclasses (Problem 2.4.11 and Theorem 2.3.18)
  have hT : ∀ j, ∀ f ∈ 𝓕 j, MemLp (fun z => Real.arctan (f z)) ∞ P := fun j f hf =>
    memLp_top_arctan_comp (h𝓕ae j f hf)
  choose 𝓖 h𝓖𝓕 h𝓖c h𝓖ae using fun j => hρ.exists_countable_forall_tendsto
    ((hGC j).isSeparableLp_one (hFi j) (hF j)) (T := fun f z => Real.arctan (f z)) (hT j)
  -- Step 2: the versions and the common envelope of `ρ(arctan ∘ f)`
  have hver : ∀ j, ∀ f ∈ 𝓕 j, liftingVersion ρ f =ᵐ[P] f := fun j f hf => by
    filter_upwards [hρ.isLifting.ae_eq (hT j f hf)] with z hz
    simp only [liftingVersion, hz, Real.tan_arctan]
  have habsu : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |ρ (fun y => Real.arctan (f y)) z| ≤
      ρ (fun y => Real.arctan (E j y)) z := fun j f hf z =>
    hρ.isLifting.abs_apply_arctan_le (h𝓕ae j f hf) (hEm j).aestronglyMeasurable (hFE j f hf) z
  have hvlt : ∀ j, ∀ᵐ z ∂P, ρ (fun y => Real.arctan (E j y)) z < Real.pi / 2 := fun j => by
    filter_upwards [hρ.isLifting.ae_eq (memLp_top_arctan_comp (hEm j).aestronglyMeasurable)]
      with z hz
    rw [hz]
    exact Real.arctan_lt_pi_div_two _
  -- Step 3: measurable modifications of the countable subclasses
  set σ : ι → (𝒳 → ℝ) → 𝒳 → ℝ := fun j => boundedModification P (E j) with hσdef
  have h𝓖ae' : ∀ j, ∀ g ∈ 𝓖 j, AEMeasurable g P := fun j g hg =>
    (h𝓕ae j g (h𝓖𝓕 j hg)).aemeasurable
  have hσm : ∀ j, ∀ g ∈ 𝓖 j, Measurable (σ j g) := fun j g hg =>
    measurable_boundedModification (hEm j) (h𝓖ae' j g hg)
  have hσae : ∀ j, ∀ g ∈ 𝓖 j, σ j g =ᵐ[P] g := fun j g hg =>
    boundedModification_ae_eq (h𝓖ae' j g hg) (Eventually.of_forall (hFE j g (h𝓖𝓕 j hg)))
  have hσE : ∀ j, ∀ g ∈ 𝓖 j, ∀ z, |σ j g z| ≤ E j z := fun j g hg =>
    abs_boundedModification_le (h𝓖ae' j g hg) (hE0 j)
  set 𝓖' : ι → Set (𝒳 → ℝ) := fun j => σ j '' 𝓖 j with h𝓖'def
  have h𝓖'c : ∀ j, (𝓖' j).Countable := fun j => (h𝓖c j).image _
  have h𝓖'm : ∀ j, ∀ g ∈ 𝓖' j, Measurable g := by
    rintro j _ ⟨g, hg, rfl⟩; exact hσm j g hg
  have h𝓖'E : ∀ j, ∀ g ∈ 𝓖' j, ∀ z, |g z| ≤ E j z := by
    rintro j _ ⟨g, hg, rfl⟩; exact hσE j g hg
  have h𝓖'GC : ∀ j, IsGlivenkoCantelli P (𝓖' j) := fun j =>
    (hGC j).image_of_ae_eq (h𝓖𝓕 j) (h𝓖c j) (hσae j)
  -- Step 4: truncation sets and the countable composed classes
  set G : 𝒳 → ℝ := fun z => ∑ j, E j z with hGdef
  have hGm : Measurable G := Finset.measurable_sum _ fun j _ => hEm j
  set A : ℕ → Set 𝒳 := fun k => {z | G z ≤ (k : ℝ) + 1} with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le hGm measurable_const
  have hA : ∀ k, ∀ z ∈ A k, ∀ j, E j z ≤ (k : ℝ) + 1 := fun k z hz j =>
    (Finset.single_le_sum (f := fun j => E j z) (fun j _ => hE0 j z) (Finset.mem_univ j)).trans hz
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  set 𝓒 : ℕ → Set (𝒳 → ℝ) := fun k => (fun h => (A k).indicator h) '' compClass φ 𝓖'
    with h𝓒def
  have h𝓒c : ∀ k, (𝓒 k).Countable := fun k => ((countable_univ_pi h𝓖'c).image _).image _
  have h𝓒m : ∀ k, ∀ h ∈ 𝓒 k, Measurable h := by
    rintro k _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact (hφ.measurable.comp (measurable_pi_iff.2 fun j =>
      h𝓖'm j (g j) (hg j (mem_univ j)))).indicator (hAm k)
  have hbound : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ h ∈ 𝓒 k, ∀ z, |h z| ≤ B := by
    intro k
    obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : ι => isCompact_Icc
      (a := -((k : ℝ) + 1)) (b := (k : ℝ) + 1)).exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ z
    by_cases hz : z ∈ A k
    · simp only [indicator_of_mem hz]
      refine le_trans ?_ (le_max_left _ _)
      rw [← Real.norm_eq_abs]
      refine hC _ (mem_univ_pi.2 fun j => abs_le.1 ?_)
      exact (h𝓖'E j (g j) (hg j (mem_univ j)) z).trans (hA k z hz j)
    · simp only [indicator_of_notMem hz, abs_zero]
      exact (zero_le_one).trans (le_max_right _ _)
  choose B hB hBb using hbound
  have hent_k : ∀ k : ℕ, HasRandomL1Entropy P (𝓒 k) := fun k =>
    HasRandomL1Entropy.indicator_compClass h𝓖'm hEm h𝓖'E hφ (hk1 k).le (hAm k) (hA k)
      fun j => (h𝓖'GC j).hasRandomL1Entropy_truncClass P subset_rfl (h𝓖'c j) (h𝓖'm j)
        (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) (hEm j) (hEi j)
        (h𝓖'E j) _
  have hmean_k : ∀ k, Tendsto (fun n => ∫⁻ y, empiricalSup P (𝓒 k) n y
      ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := fun k =>
    tendsto_lintegral_empiricalSup_of_bounded P (h𝓒c k) (h𝓒m k) (hB k) (hBb k) (hent_k k)
  have hae_k : ∀ k, ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P (𝓒 k) n
      (fun i : Fin n => ω i)) atTop (𝓝 0) := fun k =>
    ae_tendsto_empiricalSup_of_bounded P (h𝓒c k) (h𝓒m k) (hB k) (hBb k) (hmean_k k)
  -- Step 5: majorants for the `𝓕ⱼ` and the good samples
  choose Δ hΔm hΔ hΔae using fun j => (hGC j).2
  set Good : (ℕ → 𝒳) → Prop := fun ω =>
    (∀ j n, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
      Tendsto (fun m => eLpNorm (g m - f) 1 P) atTop (𝓝 0) ∧
      ∀ k : Fin n, Tendsto (fun m => ρ (fun z => Real.arctan (g m z)) (ω k)) atTop
        (𝓝 (ρ (fun z => Real.arctan (f z)) (ω k)))) ∧
    (∀ j, ∀ i : ℕ, ρ (fun y => Real.arctan (E j y)) (ω i) < Real.pi / 2) ∧
    (∀ j, ∀ g : 𝓖 j, ∀ i : ℕ,
      σ j g (ω i) = (g : 𝒳 → ℝ) (ω i) ∧ liftingVersion ρ g (ω i) = (g : 𝒳 → ℝ) (ω i))
    with hGooddef
  have hS : ∀ᵐ ω ∂canonLaw P, Good ω := by
    have hS1 : ∀ᵐ ω ∂canonLaw P, ∀ j n, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
        Tendsto (fun m => eLpNorm (g m - f) 1 P) atTop (𝓝 0) ∧
        ∀ k : Fin n, Tendsto (fun m => ρ (fun z => Real.arctan (g m z)) (ω k)) atTop
          (𝓝 (ρ (fun z => Real.arctan (f z)) (ω k))) :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_canonLaw_of_ae_pi (h𝓖ae j n)
    have hS2 : ∀ᵐ ω ∂canonLaw P, ∀ j, ∀ i : ℕ,
        ρ (fun y => Real.arctan (E j y)) (ω i) < Real.pi / 2 :=
      ae_all_iff.2 fun j => ae_forall_coord_of_ae (hvlt j)
    have hS3 : ∀ᵐ ω ∂canonLaw P, ∀ j, ∀ g : 𝓖 j, ∀ i : ℕ,
        σ j g (ω i) = (g : 𝒳 → ℝ) (ω i) ∧ liftingVersion ρ g (ω i) = (g : 𝒳 → ℝ) (ω i) := by
      refine ae_all_iff.2 fun j => ?_
      have : Countable (𝓖 j) := (h𝓖c j).to_subtype
      exact ae_all_iff.2 fun g => ae_forall_coord_of_ae
        ((hσae j g g.2).and (hver j g (h𝓖𝓕 j g.2)))
    filter_upwards [hS1, hS2, hS3] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- at a good sample, members of `𝓕ⱼ` are approximated at the observations by the version
  have happrox : ∀ ω, Good ω → ∀ j n, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
      Tendsto (fun m => eLpNorm (g m - f) 1 P) atTop (𝓝 0) ∧
      ∀ k : Fin n, Tendsto (fun m => g m (ω k)) atTop (𝓝 (liftingVersion ρ f (ω k))) ∧
        |liftingVersion ρ f (ω k)| ≤ E j (ω k) := by
    intro ω hω j n f hf
    obtain ⟨h1, h2, h3⟩ := hω
    obtain ⟨g, hg, hgL, hgc⟩ := h1 j n f hf
    refine ⟨g, hg, hgL, fun k => ?_⟩
    have hk : |ρ (fun z => Real.arctan (f z)) (ω k)| < Real.pi / 2 :=
      (habsu j f hf _).trans_lt (h2 j k)
    have ht : Tendsto (fun m => g m (ω k)) atTop (𝓝 (liftingVersion ρ f (ω k))) :=
      (tendsto_liftingVersion_of_tendsto (hgc k) hk).congr fun m => (h3 j ⟨g m, hg m⟩ k).2
    exact ⟨ht, le_of_tendsto' ((continuous_abs.tendsto _).comp ht) fun m =>
      hFE j _ (h𝓖𝓕 j (hg m)) _⟩
  -- the version is controlled by the majorants of `𝓕ⱼ`
  have hver_bound : ∀ ω, Good ω → ∀ j n, ∀ f ∈ 𝓕 j,
      ENNReal.ofReal |empDev P canonSample n (liftingVersion ρ f) ω| ≤ Δ j n ω := by
    intro ω hω j n f hf
    obtain ⟨g, hg, hgL, hgc⟩ := happrox ω hω j n f hf
    have hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop
        (𝓝 (∫ z, liftingVersion ρ f z ∂P)) := by
      rw [integral_congr_ae (hver j f hf)]
      exact tendsto_integral_of_L1' f
        (Eventually.of_forall fun m => (hGC j).1 _ (h𝓖𝓕 j (hg m))) hgL
    have ht : Tendsto (fun m => ENNReal.ofReal |empDev P canonSample n (g m) ω|) atTop
        (𝓝 (ENNReal.ofReal |empDev P canonSample n (liftingVersion ρ f) ω|)) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp ?_)
      unfold empDev
      simp only [Finset.sum_range]
      exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (hgc i).1)).sub hint
    exact le_of_tendsto' ht fun m => (le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓕 j) =>
      ENNReal.ofReal |empDev P canonSample n h ω|) (g m) (h𝓖𝓕 j (hg m)) le_rfl).trans
        (hΔ j n ω)
  -- Step 6: the key step for `f − f̃`
  set 𝓓 : ι → Set (𝒳 → ℝ) := fun j => (fun f => f - liftingVersion ρ f) '' 𝓕 j with h𝓓def
  have h𝓓0 : ∀ j, ∀ d ∈ 𝓓 j, d =ᵐ[P] 0 := by
    rintro j _ ⟨f, hf, rfl⟩
    filter_upwards [hver j f hf] with z hz
    simp [hz]
  have hkey : ∀ j, ∀ᵐ ω ∂canonLaw P, ∀ n, ∀ d ∈ 𝓓 j,
      ENNReal.ofReal (∑ i ∈ Finset.range n, |d (ω i)|) ≤
        2 * (ENNReal.ofReal n * (Δ j n ω + Δ j n ω)) := by
    intro j
    refine ae_sum_abs_le_two_mul_of_le (h𝓓0 j)
      (fun n => measurable_const.mul ((hΔm j n).add (hΔm j n))) ?_
    filter_upwards [hS] with ω hω n
    rintro _ ⟨f, hf, rfl⟩
    have hI : ∫ z, f z ∂P = ∫ z, liftingVersion ρ f z ∂P :=
      (integral_congr_ae (hver j f hf)).symm
    have hid : ∑ i ∈ Finset.range n, (f - liftingVersion ρ f) (ω i) =
        n * (empDev P canonSample n f ω - empDev P canonSample n (liftingVersion ρ f) ω) := by
      simp only [Pi.sub_apply, empDev, canonSample, hI]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [Finset.sum_sub_distrib]
        field_simp
        ring
    rw [hid, abs_mul, Nat.abs_cast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact add_le_add ((le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓕 j) =>
      ENNReal.ofReal |empDev P canonSample n h ω|) f hf le_rfl).trans (hΔ j n ω))
      (hver_bound ω hω j n f hf)
  have hkeyf : ∀ᵐ ω ∂canonLaw P, ∀ j, ∀ n : ℕ, 0 < n → ∀ f ∈ 𝓕 j,
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : Fin n, |f (ω i) - liftingVersion ρ f (ω i)|) ≤
        4 * Δ j n ω := by
    filter_upwards [ae_all_iff.2 hkey] with ω hω j n hn f hf
    have h := hω j n (f - liftingVersion ρ f) ⟨f, hf, rfl⟩
    simp only [Pi.sub_apply] at h
    rw [← Fin.sum_univ_eq_sum_range (fun i => |f (ω i) - liftingVersion ρ f (ω i)|) n] at h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (n : ℝ)⁻¹ *
          ENNReal.ofReal (∑ i : Fin n, |f (ω i) - liftingVersion ρ f (ω i)|)
        ≤ ENNReal.ofReal (n : ℝ)⁻¹ * (2 * (ENNReal.ofReal n * (Δ j n ω + Δ j n ω))) :=
          mul_le_mul_of_nonneg_left h zero_le
      _ = (ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal n) * (4 * Δ j n ω) := by ring
      _ = 4 * Δ j n ω := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hnR.ne', ENNReal.ofReal_one,
            one_mul]
  -- Step 7: the measurable majorants
  choose C hC0 hC using fun k m : ℕ =>
    exists_abs_sub_le_add_mul_sum hφ ((k : ℝ) + 1) (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  set W : ℕ → ℕ → ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun k m n ω =>
    canonEmpiricalSup P (𝓒 k) n ω + (ENNReal.ofReal (1 / ((m : ℝ) + 1)) +
      ENNReal.ofReal (C k m) * ∑ j, 4 * Δ j n ω) +
      ENNReal.ofReal (empDev P canonSample n ((A k)ᶜ.indicator H) ω +
        2 * ∫ z, (A k)ᶜ.indicator H z ∂P) with hWdef
  have hWm : ∀ k m n, Measurable (W k m n) := fun k m n =>
    ((measurable_canonEmpiricalSup P (h𝓒c k) (h𝓒m k) n).add (measurable_const.add
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (hΔm j n))))).add
      (ENNReal.measurable_ofReal.comp ((measurable_empDev P measurable_canonSample n
        (hHm.indicator (hAm k).compl)).add_const _))
  set D : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun n ω =>
    if n = 0 then ⊤ else ⨅ p : ℕ × ℕ, W p.1 p.2 n ω with hDdef
  have hDm : ∀ n, Measurable (D n) := fun n => by
    by_cases hn : n = 0
    · simp only [hDdef, hn, ↓reduceIte]; exact measurable_const
    · simp only [hDdef, hn, ↓reduceIte]; exact Measurable.iInf fun p => hWm p.1 p.2 n
  -- Step 8: the bound at good samples
  have hmain : ∀ᵐ ω ∂canonLaw P, ∀ n, canonEmpiricalSup P (compClass φ 𝓕) n ω ≤ D n ω := by
    filter_upwards [hS, hkeyf] with ω hω hωk n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hDdef, ↓reduceIte]; exact le_top
    simp only [hDdef, hn.ne', ↓reduceIte]
    refine le_iInf fun p => ?_
    obtain ⟨k, m⟩ := p
    show canonEmpiricalSup P (compClass φ 𝓕) n ω ≤ canonEmpiricalSup P (𝓒 k) n ω +
      (ENNReal.ofReal (1 / ((m : ℝ) + 1)) + ENNReal.ofReal (C k m) * ∑ j, 4 * Δ j n ω) +
      ENNReal.ofReal (empDev P canonSample n ((A k)ᶜ.indicator H) ω +
        2 * ∫ z, (A k)ᶜ.indicator H z ∂P)
    rw [canonEmpiricalSup_eq_empiricalSup P _ hn, canonEmpiricalSup_eq_empiricalSup P _ hn]
    have htrunc := empiricalSup_le_indicator_add P h𝓗i hHi hH (hAm k) n (fun i : Fin n => ω i)
    have hTe : (n : ℝ)⁻¹ * ∑ i : Fin n, (A k)ᶜ.indicator H (ω i) +
        ∫ z, (A k)ᶜ.indicator H z ∂P = empDev P canonSample n ((A k)ᶜ.indicator H) ω +
          2 * ∫ z, (A k)ᶜ.indicator H z ∂P := by
      unfold empDev canonSample
      rw [Fin.sum_univ_eq_sum_range (fun i => (A k)ᶜ.indicator H (ω i)) n]
      ring
    rw [hTe] at htrunc
    refine htrunc.trans (add_le_add ?_ le_rfl)
    refine iSup₂_le fun h' hh' => ?_
    obtain ⟨_, ⟨f, hf, rfl⟩, rfl⟩ := hh'
    have hf' : ∀ j, f j ∈ 𝓕 j := fun j => hf j (mem_univ j)
    obtain ⟨hω1, hω2, hω3⟩ := hω
    choose g hg𝓖 hgL hgc using fun j => happrox ω ⟨hω1, hω2, hω3⟩ j n (f j) (hf' j)
    have hint : ∫ z, (A k).indicator (fun z => φ fun j => f j z) z ∂P =
        ∫ z, (A k).indicator (fun z => φ fun j => liftingVersion ρ (f j) z) z ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun j => hver j (f j) (hf' j)] with z hz
      simp only [Set.indicator_apply, hz]
    have hcmem : ∀ m', (A k).indicator (fun z => φ fun j => σ j (g j m') z) ∈ 𝓒 k := fun m' =>
      ⟨_, ⟨fun j => σ j (g j m'), fun j _ => ⟨g j m', hg𝓖 j m', rfl⟩, rfl⟩, rfl⟩
    have hcy : ∀ i : Fin n, Tendsto (fun m' => (A k).indicator
        (fun z => φ fun j => σ j (g j m') z) (ω i)) atTop
        (𝓝 ((A k).indicator (fun z => φ fun j => liftingVersion ρ (f j) z) (ω i))) := by
      intro i
      by_cases hyi : (ω i) ∈ A k
      · simp only [indicator_of_mem hyi]
        refine ((hφ.tendsto _).comp (tendsto_pi_nhds.2 fun j => (hgc j i).1)).congr
          fun m' => ?_
        simp only [Function.comp_apply]
        congr 1
        funext j
        exact ((hω3 j ⟨g j m', hg𝓖 j m'⟩ i).1).symm
      · simp only [indicator_of_notMem hyi]
        exact tendsto_const_nhds
    have hcint : Tendsto (fun m' => ∫ z, (A k).indicator
        (fun z => φ fun j => σ j (g j m') z) z ∂P) atTop
        (𝓝 (∫ z, (A k).indicator (fun z => φ fun j => liftingVersion ρ (f j) z) z ∂P)) := by
      rw [← hint]
      have hL := tendsto_eLpNorm_indicator_comp_sub hφ (hAm k) (f := f)
        (g := fun m' j => g j m') (fun j => h𝓕ae j (f j) (hf' j))
        (fun m' j => h𝓕ae j _ (h𝓖𝓕 j (hg𝓖 j m')))
        (fun z hz j => (hFE j (f j) (hf' j) z).trans (hA k z hz j))
        (fun m' z hz j => (hFE j _ (h𝓖𝓕 j (hg𝓖 j m')) z).trans (hA k z hz j))
        (fun j => hgL j)
      have h1 := tendsto_integral_of_L1' _ (Eventually.of_forall fun m' =>
        (h𝓗i _ ⟨fun j => g j m', fun j _ => h𝓖𝓕 j (hg𝓖 j m'), rfl⟩).indicator (hAm k)) hL
      refine h1.congr fun m' => integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 fun j => hσae j (g j m') (hg𝓖 j m')] with z hz
      simp only [Set.indicator_apply, hz]
    have hbd := enorm_mean_indicator_comp_le (P := P) (𝓒 := 𝓒 k) (φ := φ) (A := A k)
      (hC0 k m) (by positivity) (hC k m) hn (fun i : Fin n => ω i) (f := f)
      (f' := fun j => liftingVersion ρ (f j))
      (fun i hi j => (hFE j (f j) (hf' j) _).trans (hA k _ hi j))
      (fun i hi j => ((hgc j i).2).trans (hA k _ hi j)) hint hcmem hcy hcint
    refine hbd.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => hωk j n hn (f j) (hf' j)) zero_le)))
  -- Step 9: the majorants tend to zero
  have hAt := tendsto_integral_indicator_compl_le P hGm hHm hHi
  have hSLLN : ∀ k, ∀ᵐ ω ∂canonLaw P,
      Tendsto (fun n => empDev P canonSample n ((A k)ᶜ.indicator H) ω) atTop (𝓝 0) := by
    intro k
    have h := ae_tendsto_empDev (μ := canonLaw P) measurable_canonSample
      (fun i j hij => (iIndepFun_canonSample P).indepFun hij) (identDistrib_canonSample P)
      (hHm.indicator (hAm k).compl) (by rw [map_canonSample]; exact hHi.indicator (hAm k).compl)
    rwa [map_canonSample] at h
  have hconv : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 hae_k, ae_all_iff.2 hΔae, ae_all_iff.2 hSLLN] with ω h𝓒ω hΔω hSω
    refine tendsto_zero_of_forall_le_of_tendsto (w := fun p : ℕ × ℕ => fun n => W p.1 p.2 n ω)
      (c := fun p => ENNReal.ofReal (1 / ((p.2 : ℝ) + 1)) +
        ENNReal.ofReal (2 * ∫ z, (A p.1)ᶜ.indicator H z ∂P)) (fun p => ?_) (fun p => ?_) ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hDdef, hn.ne', ↓reduceIte]
      exact iInf_le (fun p : ℕ × ℕ => W p.1 p.2 n ω) p
    · obtain ⟨k, m⟩ := p
      have h1 : Tendsto (fun n => canonEmpiricalSup P (𝓒 k) n ω) atTop (𝓝 0) :=
        (h𝓒ω k).congr' (by
          filter_upwards [eventually_gt_atTop 0] with n hn
          exact (canonEmpiricalSup_eq_empiricalSup P _ hn ω).symm)
      have h2 : Tendsto (fun n => ∑ j, 4 * Δ j n ω) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ =>
          ENNReal.Tendsto.const_mul (a := 4) (hΔω j) (Or.inr (by norm_num))
        simpa using this
      have h3 : Tendsto (fun n => ENNReal.ofReal (empDev P canonSample n ((A k)ᶜ.indicator H) ω +
          2 * ∫ z, (A k)ᶜ.indicator H z ∂P)) atTop
          (𝓝 (ENNReal.ofReal (2 * ∫ z, (A k)ᶜ.indicator H z ∂P))) := by
        have := ENNReal.tendsto_ofReal ((hSω k).add_const (2 * ∫ z, (A k)ᶜ.indicator H z ∂P))
        rwa [zero_add] at this
      have := (h1.add ((tendsto_const_nhds (x := ENNReal.ofReal (1 / ((m : ℝ) + 1)))).add
        (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C k m)) h2
          (Or.inr ENNReal.ofReal_ne_top)))).add h3
      simpa [hWdef] using this
    · intro η hη
      have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
      have hm : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at this
      have hk : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * ∫ z, (A k)ᶜ.indicator H z ∂P)) atTop
          (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hAt.const_mul 2)
        rwa [mul_zero, ENNReal.ofReal_zero] at this
      obtain ⟨m, hm'⟩ := (hm.eventually (gt_mem_nhds hη2)).exists
      obtain ⟨k, hk'⟩ := (hk.eventually (gt_mem_nhds hη2)).exists
      exact ⟨(k, m), (ENNReal.add_lt_add hm' hk').trans_le (ENNReal.add_halves η).le⟩
  exact isGlivenkoCantelli_of_ae_le h𝓗i hDm hmain hconv

end General

universe u

/-- **Theorem 2.10.5** (p. 282) for general Glivenko–Cantelli classes (extension on p. 283):
`isGlivenkoCantelli_compClass_of_hasConsistentLifting` with the existence of consistent liftings
(Proposition 2.3.17, p. 182; Talagrand 1982, *Ann. Inst. Fourier* 32, 39–69) entered as the
explicit hypothesis `ConsistentLiftingExistence`, which holds for every probability measure
(see its docstring). Let `ι` be finite, `φ : ℝ^ι → ℝ` continuous, and each `𝓕ⱼ`
`P`-Glivenko–Cantelli with a measurable envelope `Fⱼ`, `P Fⱼ < ∞`; if `φ ∘ (𝓕ⱼ)ⱼ` has a measurable
envelope `H` with `P H < ∞`, it is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_compClass_general {𝒳 : Type u} [MeasurableSpace 𝒳] {ι : Type*}
    [Fintype ι] (hT : ConsistentLiftingExistence.{u}) (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : ι → Set (𝒳 → ℝ)} {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j))
    (hFi : ∀ j, Integrable (F j) P) (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z)
    (hGC : ∀ j, IsGlivenkoCantelli P (𝓕 j)) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ)
    {H : 𝒳 → ℝ} (hHm : Measurable H) (hHi : Integrable H P)
    (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) :=
  isGlivenkoCantelli_compClass_of_hasConsistentLifting P (hT 𝒳 P) hFm hFi hF hGC hφ hHm hHi hH

/-! ### Non-vacuity -/

/-- Under the point mass on `Unit`, every class of functions is Glivenko–Cantelli: `ℙₙ = P` for
`n > 0`. -/
theorem isGlivenkoCantelli_dirac_unit (𝓕 : Set (Unit → ℝ)) :
    IsGlivenkoCantelli (Measure.dirac ()) 𝓕 := by
  refine ⟨fun f _ => Integrable.of_finite, fun n _ => if n = 0 then ⊤ else 0,
    fun n => measurable_const, fun n ω => ?_, ae_of_all _ fun ω => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [hn.ne', ↓reduceIte]
      refine iSup₂_le fun f _ => ?_
      have hω : ∀ i, f (ω i) = f () := fun i => rfl
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h0 : empDev (Measure.dirac ()) canonSample n f ω = 0 := by
        unfold empDev canonSample
        rw [integral_dirac, Finset.sum_congr rfl fun i _ => hω i, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul, sub_self]
      rw [h0, abs_zero, ENNReal.ofReal_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']

/-- **Non-vacuity of `isGlivenkoCantelli_compClass_of_hasConsistentLifting`**: under the point
mass on `Unit`, which charges every point so that the identity is a consistent lifting
(`hasConsistentLifting_of_measure_singleton_ne_zero`), the hypotheses hold for the uncountable
classes of constants in `[0, 1]` and `φ(a, b) = a b`. The conclusion is also immediate under
this measure (`isGlivenkoCantelli_dirac_unit`). On countable spaces every class is pointwise
measurable, so such examples are already covered by `isGlivenkoCantelli_compClass`; the new
content needs an atomless `P`, where a consistent lifting is available only through
`ConsistentLiftingExistence`. -/
example : IsGlivenkoCantelli (Measure.dirac ())
    (compClass (fun a : Fin 2 → ℝ => a 0 * a 1)
      fun _ => Set.range fun t : Icc (0 : ℝ) 1 => fun _ : Unit => (t : ℝ)) := by
  refine isGlivenkoCantelli_compClass_of_hasConsistentLifting _
    (hasConsistentLifting_of_measure_singleton_ne_zero dirac_unit_singleton_ne_zero)
    (F := fun _ _ => 1) (fun _ => measurable_const) (fun _ => integrable_const 1) ?_
    (fun _ => isGlivenkoCantelli_dirac_unit _) (by fun_prop) (H := fun _ => 1)
    measurable_const (integrable_const 1) ?_
  · rintro j _ ⟨t, rfl⟩ z
    exact abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩
  · rintro _ ⟨f, hf, rfl⟩ z
    obtain ⟨s, hs⟩ := hf 0 (mem_univ _)
    obtain ⟨t, ht⟩ := hf 1 (mem_univ _)
    show |f 0 z * f 1 z| ≤ 1
    rw [← hs, ← ht, abs_of_nonneg (mul_nonneg s.2.1 t.2.1)]
    nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]

/-- **Non-vacuity of `isGlivenkoCantelli_compClass_general`**: apart from the cited existence
of consistent liftings, its hypotheses hold for the half-lines `{1_{(−∞, t]}}` on `ℝ`
(`isGlivenkoCantelli_Iic`) and `φ(a, b) = a b`, for every probability measure on `ℝ`. -/
example (hT : ConsistentLiftingExistence.{0}) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsGlivenkoCantelli P (compClass (fun a : Fin 2 → ℝ => a 0 * a 1)
      fun _ => range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  have hb : ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∀ z, |f z| ≤ 1 := by
    rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  refine isGlivenkoCantelli_compClass_general hT P (F := fun _ _ => 1)
    (fun _ => measurable_const) (fun _ => integrable_const 1) (fun _ => hb)
    (fun _ => isGlivenkoCantelli_Iic P) (by fun_prop) (H := fun _ => 1) measurable_const
    (integrable_const 1) ?_
  rintro _ ⟨f, hf, rfl⟩ z
  show |f 0 z * f 1 z| ≤ 1
  rw [abs_mul]
  have h0 := hb _ (hf 0 (mem_univ _)) z
  have h1 := hb _ (hf 1 (mem_univ _)) z
  nlinarith [abs_nonneg (f 0 z), abs_nonneg (f 1 z)]

end EmpiricalProcess
