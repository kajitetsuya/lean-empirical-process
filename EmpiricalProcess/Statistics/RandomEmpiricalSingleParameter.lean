/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Random empirical processes: Problems 3.13.3–3.13.4 and Lemma 3.13.16 for a single `θ`

van der Vaart and Wellner (2023), §3.13, Problems and Complements (pp. 583–584).

## Main results

* `exists_eventually_setLIntegral_le_of_forall_tendsto`: **Problem 3.13.3** (p. 584), both
  assertions. Let `Jₙ(δ) = ∫_{(0, δ]} jₙ(ε) dε` for nonincreasing `jₙ : (0, ∞) → [0, ∞]`. If
  `Jₙ(δₙ) → 0` for every nonincreasing sequence `δₙ ↓ 0` of positive numbers, then for every
  fixed `δ > 0` both `Jₙ(δ)` and `jₙ(δ)` are bounded for all large `n`. The intermediate step
  (some `δ₀ > 0` with `Jₙ(δ₀) ≤ 1` eventually) is
  `exists_pos_eventually_setLIntegral_le_one`.
* `tendsto_meanAbsDev_ae`: **Problem 3.13.4 (i)** (p. 584), and the almost-sure part of
  (iii): for pairwise independent, identically distributed, integrable `X₁, X₂, …` with values
  in a Banach space `E`, the mean absolute deviation `Dₙ = n⁻¹ ∑ᵢ ‖Xᵢ − X̄ₙ‖` converges almost
  surely to `E‖X₁ − EX₁‖`. In part (iii) `p` is the index of the `ℓ_p` norm on `ℝ^d`; taking
  `E = PiLp p (fun _ : Fin d => ℝ)` gives the almost-sure statement for every `d` and every
  `p ≥ 1` (also `p = ∞`).

* `tendsto_diffQuot_comp_of_hasFDerivAt`: **Lemma 3.13.16 for a single function `θ`**
  (p. 576), the setting of Problem 3.13.5: Hadamard differentiability of `η ↦ Pθ∘η`
  tangentially to `L₁(P)` for differentiable `θ` with `‖θ̇‖ ≤ 1` (no continuity of `θ̇`). The
  lemma uniformly in `θ` is false (the library's `sin_class_counterexample`), and the same
  class refutes the uniform reading of Problem 3.13.5.

## Deviations from the book

* Problem 3.13.3: the functions `jₙ` take values in `[0, ∞]` (the book: `(0, ∞)`); positivity
  is not needed. The hypothesis is required only along nonincreasing sequences `δₙ ↓ 0`, as in
  the book (this is weaker than requiring it along all sequences `δₙ → 0`). "Bounded" holds
  only for all large `n`: for a single `n` the integral `Jₙ(δ)` may be infinite (for instance
  `j₀(ε) = 1/ε` and `jₙ ≡ 1` for `n ≥ 1`, all with values in `(0, ∞)` as the book requires,
  satisfy the hypothesis, since `Jₙ(δₙ) = δₙ → 0` for `n ≥ 1`, while `J₀(δ) = ∞` for every
  `δ > 0`), so the book's "bounded" is to be read as "bounded for all large `n`". This is
  exactly what its hint proves and what the proof of Theorem 3.13.5 (p. 571) uses.
* Problem 3.13.4: only pairwise independence is used (Etemadi's strong law), and the space is
  any Banach space with its Borel σ-algebra. Of part (iii), the almost-sure statement is
  formalized here for every `d` and every `ℓ_p` norm (through `E = PiLp p`). Part (ii) and the
  normal-limit analogue in (iii) are in `EmpiricalProcess.Statistics.RandomEmpiricalMeanAbsDev`
  (finite-dimensional normed spaces, under almost sure differentiability of the norm at
  `X₁ − EX₁`; on `ℝ`, no atom at the mean).
* Problem 3.13.5: the scalar `C1` frontend from the local RAW outer moment
  `E* sup_η ‖θ̇(η)‖^q`, over ACTUAL measurable profiles in the true function `L_p(P)` ball,
  is in `EmpiricalProcess.Statistics.RandomEmpiricalLocalGradientMoments`, including
  `p = ∞, q = 1`. It derives base/local properness and the actual scalar mean derivative.
  Raw representative suprema, AE essential order and suprema of expectations remain
  different; the frontend asserts no interchange or identification. Raw representative
  changes can make the condition strong on atomless spaces. The uniform-in-`θ` failure
  above is unchanged. This file's bounded-derivative case remains
  `tendsto_diffQuot_comp_of_hasFDerivAt`; the GLOBAL polynomial-growth alternative is
  `tendsto_diffQuot_comp_of_growth` in `EmpiricalProcess.Statistics.RandomEmpiricalGrowth`.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set ProbabilityTheory Function
open scoped ENNReal

/-! ### Problem 3.13.3 -/

/-- For a function `j` nonincreasing on `(0, ∞)` and `a > 0`, `a · j(a) ≤ ∫_{(0, a]} j`. -/
theorem ofReal_mul_le_setLIntegral_Ioc {j : ℝ → ℝ≥0∞} (hj : AntitoneOn j (Ioi 0)) {a : ℝ}
    (ha : 0 < a) : ENNReal.ofReal a * j a ≤ ∫⁻ ε in Ioc 0 a, j ε := by
  calc ENNReal.ofReal a * j a = ∫⁻ _ in Ioc 0 a, j a := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ ε in Ioc 0 a, j ε :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε => hj hε.1 ha hε.2

/-- For a function `j` nonincreasing on `(0, ∞)` and `0 < a ≤ b`,
`∫_{(0, b]} j ≤ ∫_{(0, a]} j + (b − a) · j(a)`. -/
theorem setLIntegral_Ioc_le_add {j : ℝ → ℝ≥0∞} (hj : AntitoneOn j (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ ε in Ioc 0 b, j ε ≤ (∫⁻ ε in Ioc 0 a, j ε) + ENNReal.ofReal (b - a) * j a := by
  rw [← Ioc_union_Ioc_eq_Ioc ha.le hab,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  refine add_le_add (le_refl (∫⁻ ε in Ioc 0 a, j ε)) ?_
  calc ∫⁻ ε in Ioc a b, j ε ≤ ∫⁻ _ in Ioc a b, j a :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε => hj ha (ha.trans hε.1) hε.1.le
    _ = ENNReal.ofReal (b - a) * j a := by rw [setLIntegral_const, Real.volume_Ioc, mul_comm]

/-- **The first step of Problem 3.13.3** (p. 584, the hint): if
`Jₙ(δₙ) = ∫_{(0, δₙ]} jₙ → 0` along every nonincreasing sequence `δₙ ↓ 0` of positive numbers,
then `Jₙ(δ₀) ≤ 1` for all large `n`, for some fixed `δ₀ > 0`. Monotonicity of `jₙ` is not
needed for this step. Compared with the library's `exists_pos_eventually_of_forall_tendsto_zero`
(applied with `Q n δ := Jₙ(δ) ≤ 1`), the hypothesis here is weaker: it is assumed only along
nonincreasing sequences, as in the book. -/
theorem exists_pos_eventually_setLIntegral_le_one {j : ℕ → ℝ → ℝ≥0∞}
    (h : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Antitone δs → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δs n), j n ε) atTop (𝓝 0)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ n in atTop, ∫⁻ ε in Ioc 0 δ₀, j n ε ≤ 1 := by
  classical
  by_contra hne
  push Not at hne
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ ∫⁻ ε in Ioc 0 (1 / ((k : ℝ) + 1)), j n ε ≤ 1 :=
    fun k => (hne (1 / ((k : ℝ) + 1)) (by positivity)).mono fun _ hn => not_le.2 hn
  obtain ⟨φ, hφ, hφJ⟩ := extraction_forall_of_frequently hfreq
  set g : ℕ → ℕ := fun m => Nat.findGreatest (fun k => φ k ≤ m) m with hg
  set δs : ℕ → ℝ := fun m => 1 / ((g m : ℝ) + 1) with hδs
  have hgφ : ∀ k, g (φ k) = k := by
    intro k
    refine le_antisymm ?_
      (Nat.le_findGreatest (P := fun k' => φ k' ≤ φ k) (hφ.id_le k) le_rfl)
    have hspec : φ (g (φ k)) ≤ φ k :=
      Nat.findGreatest_spec (P := fun k' => φ k' ≤ φ k) (m := k) (hφ.id_le k) le_rfl
    exact hφ.le_iff_le.1 hspec
  have hgmono : Monotone g := fun m m' hmm' =>
    Nat.findGreatest_mono (fun k hk => hk.trans hmm') hmm'
  have hgtop : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [eventually_ge_atTop (φ K)] with m hm
    exact Nat.le_findGreatest (P := fun k' => φ k' ≤ m) ((hφ.id_le K).trans hm) hm
  have hpos : ∀ m, 0 < δs m := fun m => by positivity
  have hanti : Antitone δs := by
    intro m m' hmm'
    simp only [hδs]
    gcongr
    exact hgmono hmm'
  have hlim : Tendsto δs atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hgtop
  have hev := (h δs hpos hanti hlim).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨k, hk⟩ := (hφ.tendsto_atTop.eventually hev).exists
  have hk' : ∫⁻ ε in Ioc 0 (1 / ((k : ℝ) + 1)), j (φ k) ε < 1 := by
    simpa only [hδs, hgφ] using hk
  exact hφJ k hk'.le

/-- **Problem 3.13.3** (p. 584). Let `jₙ : ℝ → [0, ∞]` be nonincreasing on `(0, ∞)` and
`Jₙ(δ) = ∫_{(0, δ]} jₙ(ε) dε`. If `Jₙ(δₙ) → 0` for every nonincreasing sequence `δₙ ↓ 0` of
positive numbers, then for every fixed `δ > 0` there is a finite `C` with `Jₙ(δ) ≤ C` and
`jₙ(δ) ≤ C` for all large `n` (both assertions of the problem).

The proof follows the book's hint: the first step gives `Jₙ(δ₀) ≤ 1` eventually for some
`δ₀ > 0` (`exists_pos_eventually_setLIntegral_le_one`); then `δ₀ jₙ(δ₀) ≤ Jₙ(δ₀)` and
`Jₙ(δ) ≤ Jₙ(δ₀) + (δ − δ₀) jₙ(δ₀)` for `δ ≥ δ₀` (in place of the hint's `Jₙ(kδ) ≤ kJₙ(δ)`),
and finally `δ jₙ(δ) ≤ Jₙ(δ)`. The bound holds only for large `n`, which is the correct reading
of the book's "bounded" (a single `Jₙ(δ)` may be infinite). -/
theorem exists_eventually_setLIntegral_le_of_forall_tendsto {j : ℕ → ℝ → ℝ≥0∞}
    (hj : ∀ n, AntitoneOn (j n) (Ioi 0))
    (h : ∀ δs : ℕ → ℝ, (∀ n, 0 < δs n) → Antitone δs → Tendsto δs atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ ε in Ioc 0 (δs n), j n ε) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, (∫⁻ ε in Ioc 0 δ, j n ε) ≤ C ∧ j n δ ≤ C := by
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_pos_eventually_setLIntegral_le_one h
  set A : ℝ≥0∞ := 1 + ENNReal.ofReal δ * (ENNReal.ofReal δ₀)⁻¹ with hA
  have hδ₀ne : ENNReal.ofReal δ₀ ≠ 0 := (ENNReal.ofReal_pos.2 hδ₀).ne'
  have hδne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have hAtop : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hδ₀ne)⟩
  refine ⟨max A (A / ENNReal.ofReal δ),
    max_ne_top hAtop (ENNReal.div_ne_top hAtop hδne), ?_⟩
  filter_upwards [hev] with n hn
  have hJ : ∫⁻ ε in Ioc 0 δ, j n ε ≤ A := by
    rcases le_total δ δ₀ with hle | hle
    · exact (lintegral_mono_set (Ioc_subset_Ioc_right hle)).trans
        (hn.trans le_self_add)
    · have hj₀ : j n δ₀ ≤ (ENNReal.ofReal δ₀)⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]
        exact (ofReal_mul_le_setLIntegral_Ioc (hj n) hδ₀).trans hn
      calc ∫⁻ ε in Ioc 0 δ, j n ε
          ≤ (∫⁻ ε in Ioc 0 δ₀, j n ε) + ENNReal.ofReal (δ - δ₀) * j n δ₀ :=
            setLIntegral_Ioc_le_add (hj n) hδ₀ hle
        _ ≤ 1 + ENNReal.ofReal δ * (ENNReal.ofReal δ₀)⁻¹ :=
            add_le_add hn (mul_le_mul' (ENNReal.ofReal_le_ofReal (show δ - δ₀ ≤ δ by linarith)) hj₀)
  refine ⟨hJ.trans (le_max_left _ _), ?_⟩
  have hjδ : j n δ ≤ A / ENNReal.ofReal δ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (ofReal_mul_le_setLIntegral_Ioc (hj n) hδ).trans hJ
  exact hjδ.trans (le_max_right _ _)

/-! ### Problem 3.13.4 -/

/-- **Problem 3.13.4 (i)** (p. 584), and the almost-sure part of (iii): let `X₁, X₂, …` be
pairwise independent, identically distributed and integrable random elements of a Banach space
`E` (with its Borel σ-algebra; the book: `ℝ`, and in part (iii) `ℝ^d` with the `ℓ_p` norm, which
is `E = PiLp p (fun _ : Fin d => ℝ)`, any `p ≥ 1`). Then the mean absolute deviation
`Dₙ = n⁻¹ ∑_{i < n} ‖Xᵢ − X̄ₙ‖`, `X̄ₙ = n⁻¹ ∑_{i < n} Xᵢ`, converges almost surely to
`E‖X₁ − EX₁‖`.

The proof is the elementary route of the book's hint: `|Dₙ − n⁻¹ ∑ᵢ ‖Xᵢ − EX₁‖| ≤ ‖X̄ₙ − EX₁‖`
by the triangle inequality, and both `X̄ₙ → EX₁` and `n⁻¹ ∑ᵢ ‖Xᵢ − EX₁‖ → E‖X₁ − EX₁‖` almost
surely by the strong law of large numbers (Etemadi's form, for pairwise independent
variables). -/
theorem tendsto_meanAbsDev_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] (X : ℕ → Ω → E) (hint : Integrable (X 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X)) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      ‖X i ω - (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖) atTop
        (𝓝 (μ[fun ω => ‖X 0 ω - μ[X 0]‖])) := by
  set m := μ[X 0] with hm
  have hYm : Measurable fun x : E => ‖x - m‖ :=
    (continuous_id.sub continuous_const).norm.measurable
  have h1 := strong_law_ae X hint hindep hident
  have h2 := strong_law_ae (fun i ω => ‖X i ω - m‖) (hint.sub (integrable_const m)).norm
    (fun i j hij => (hindep hij).comp hYm hYm) (fun i => (hident i).comp hYm)
  filter_upwards [h1, h2] with ω h1 h2
  set xbar : ℕ → E := fun n => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω with hxbar
  have hd : ∀ n : ℕ, ‖(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω - xbar n‖ -
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ‖X i ω - m‖‖ ≤ ‖xbar n - m‖ := by
    intro n
    rw [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Real.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, (‖X i ω - xbar n‖ - ‖X i ω - m‖)‖
        ≤ (n : ℝ)⁻¹ * ∑ _i ∈ Finset.range n, ‖xbar n - m‖ := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Real.norm_eq_abs]
          refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
          rw [sub_sub_sub_cancel_left, norm_sub_rev]
      _ = ‖xbar n - m‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
  have h3 : Tendsto (fun n => ‖xbar n - m‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero).1 h1
  have h4 := squeeze_zero_norm hd h3
  have h5 := h2.add h4
  simp only [add_sub_cancel, add_zero] at h5
  exact h5

/-! ### Lemma 3.13.16 for a single `θ` (the setting of Problem 3.13.5) -/

/-- **Lemma 3.13.16 for a single function** (p. 576; the setting of Problem 3.13.5, p. 584).
Let `θ : V → ℝ` on a normed space `V` (the book: `ℝ^d`) be differentiable with `‖θ̇(u)‖ ≤ 1`
everywhere (continuity of `θ̇` is not needed). Let `η₀ : 𝒳 → V` be `P`-measurable,
`h ∈ L₁(P; V)`, `tₙ → 0` with `tₙ ≠ 0`, and `hₙ → h` in `L₁(P)`. Then
`P(θ(η₀ + tₙhₙ) − θ(η₀))/tₙ → P θ̇(η₀)h`: the map `η ↦ Pθ∘η` is Hadamard differentiable at
`η₀` tangentially to `L₁(P)^d` (in sequential form), with the derivative of the lemma. Only
increments are integrated, so `Pθ∘η₀` itself need not exist.

The book's proof applies dominated convergence to `θ̇(η₀ + s tₙhₙ) − θ̇(η₀)`, which needs
either almost sure convergence along subsequences or a generalized (Pratt or Vitali) dominated
convergence theorem, since `hₙ → h` only in `L₁(P)`; here `hₙ` is first replaced by `h` at
cost `P‖hₙ − h‖` (`θ` is `1`-Lipschitz), and dominated convergence is applied to the
difference quotients in the fixed direction `h`, dominated by `2‖h‖`. The lemma as stated in
the book (uniformly in `θ ∈ Θ`, into `ℓ^∞(Θ)`) is false; see the library's
`sin_class_counterexample`. The same class, with `η₀ = 0` and `h = 1 ∈ L_p(P)`, satisfies the
hypotheses of Problem 3.13.5 for every `p ∈ (1, ∞)` (and `p = 1` with `‖θ̇‖_∞ ≤ 1`; its
derivatives are bounded by `1`), so the problem's conclusion also fails uniformly in `θ`; for a
single `θ` with bounded derivative it follows from this theorem, since `L_p(P)` convergence
implies `L₁(P)` convergence for a probability measure `P`. -/
theorem tendsto_diffQuot_comp_of_hasFDerivAt {𝒳 V : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Measure 𝒳} {θ : V → ℝ}
    {Dθ : V → V →L[ℝ] ℝ} (hd : ∀ u, HasFDerivAt θ (Dθ u) u) (hb : ∀ u, ‖Dθ u‖ ≤ 1)
    {η₀ h : 𝒳 → V} (hη₀ : AEStronglyMeasurable η₀ P) (hh : Integrable h P)
    {t : ℕ → ℝ} (ht : ∀ n, t n ≠ 0) (ht0 : Tendsto t atTop (𝓝 0))
    {hs : ℕ → 𝒳 → V} (hhs : ∀ n, Integrable (hs n) P)
    (hL1 : Tendsto (fun n => ∫ x, ‖hs n x - h x‖ ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, (θ (η₀ x + t n • hs n x) - θ (η₀ x)) ∂P) / t n) atTop
      (𝓝 (∫ x, Dθ (η₀ x) (h x) ∂P)) := by
  have hlip : ∀ u v, |θ u - θ v| ≤ ‖u - v‖ := by
    intro u v
    have := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hd x).hasFDerivWithinAt) (fun x _ => hb x) (mem_univ v) (mem_univ u)
    rwa [Real.norm_eq_abs, one_mul] at this
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  -- the difference quotients in the fixed direction `h`
  set s : ℕ → 𝒳 → ℝ := fun n x => (θ (η₀ x + t n • h x) - θ (η₀ x)) / t n with hsdef
  set L : 𝒳 → ℝ := fun x => Dθ (η₀ x) (h x) with hLdef
  have hsm : ∀ n, AEStronglyMeasurable (s n) P := fun n =>
    (AEMeasurable.div_const ((hθc.comp_aestronglyMeasurable
      (hη₀.add (hh.aestronglyMeasurable.const_smul (t n)))).sub
      (hθc.comp_aestronglyMeasurable hη₀)).aemeasurable _).aestronglyMeasurable
  have hslim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (L x)) := by
    intro x
    have hline : HasDerivAt (fun r : ℝ => η₀ x + r • h x) (h x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (η₀ x)
    have hder : HasDerivAt (fun r : ℝ => θ (η₀ x + r • h x)) (Dθ (η₀ x) (h x)) 0 :=
      (hd (η₀ x)).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hder).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht⟩)
    refine hsl.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, hsdef]
    rw [div_eq_inv_mul]
  have hLm : AEStronglyMeasurable L P :=
    aestronglyMeasurable_of_tendsto_ae atTop hsm (Eventually.of_forall hslim)
  have hsb : ∀ n x, ‖s n x‖ ≤ ‖h x‖ := by
    intro n x
    rw [Real.norm_eq_abs, abs_div]
    refine (div_le_iff₀ (abs_pos.2 (ht n))).2 ((hlip _ _).trans (le_of_eq ?_))
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]
  have hLb : ∀ x, ‖L x‖ ≤ ‖h x‖ := fun x =>
    ((Dθ (η₀ x)).le_opNorm (h x)).trans (mul_le_of_le_one_left (norm_nonneg _) (hb _))
  have hsi : ∀ n, Integrable (s n) P := fun n =>
    hh.norm.mono' (hsm n) (Eventually.of_forall (hsb n))
  have hLi : Integrable L P := hh.norm.mono' hLm (Eventually.of_forall hLb)
  -- dominated convergence in the fixed direction
  have hdom : Tendsto (fun n => ∫ x, s n x ∂P) atTop (𝓝 (∫ x, L x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖h x‖) hsm hh.norm
      (fun n => Eventually.of_forall (hsb n)) (Eventually.of_forall hslim)
  -- replacing `hₙ` by `h`
  set e : ℕ → 𝒳 → ℝ := fun n x => (θ (η₀ x + t n • hs n x) - θ (η₀ x + t n • h x)) / t n
    with hedef
  have hem : ∀ n, AEStronglyMeasurable (e n) P := fun n =>
    (AEMeasurable.div_const ((hθc.comp_aestronglyMeasurable
      (hη₀.add ((hhs n).aestronglyMeasurable.const_smul (t n)))).sub
      (hθc.comp_aestronglyMeasurable
        (hη₀.add (hh.aestronglyMeasurable.const_smul (t n))))).aemeasurable _).aestronglyMeasurable
  have heb : ∀ n x, ‖e n x‖ ≤ ‖hs n x - h x‖ := by
    intro n x
    rw [Real.norm_eq_abs, abs_div]
    refine (div_le_iff₀ (abs_pos.2 (ht n))).2 ((hlip _ _).trans (le_of_eq ?_))
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
  have hei : ∀ n, Integrable (e n) P := fun n =>
    ((hhs n).sub hh).norm.mono' (hem n) (Eventually.of_forall (heb n))
  have he0 : Tendsto (fun n => ∫ x, e n x ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hL1
    exact norm_integral_le_of_norm_le ((hhs n).sub hh).norm (Eventually.of_forall (heb n))
  have hsum := he0.add hdom
  rw [zero_add] at hsum
  refine hsum.congr fun n => ?_
  rw [← integral_add (hei n) (hsi n), eq_div_iff (ht n), mul_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hedef, hsdef]
  field_simp [ht n]
  ring

end RandomEmpirical

end EmpiricalProcess
