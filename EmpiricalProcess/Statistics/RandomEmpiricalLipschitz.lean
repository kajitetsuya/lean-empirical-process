/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalUniform

/-!
# Random empirical processes: Lemma 3.13.15 in full

van der Vaart and Wellner (2023), §3.13.3.1, Lemma 3.13.15 (p. 576). For uniformly bounded,
uniformly Lipschitz functions `θ : V → ℝ` and local parameters `ĥₙ = √n(η̂ₙ − η₀)` that are
asymptotically tight, the random empirical process satisfies (3.13.2):

  `sup_θ |𝔾ₙ(θ(η̂ₙ) − θ(η₀))| → 0` in outer probability.

The book's proof checks conditions (ii)–(iii) of Theorem 3.13.9 with the constant envelopes
`δ/√n` (the library's `tendsto_measure_sup_empProc_comp`), and condition (i) through Lemma 3.13.14
applied to the restrictions of `Θ` to a compact set containing the ranges of `η₀ + n^{-1/2}h₀`
(the library's `tendsto_measure_sup_empProc_comp_of_uniformEntropy`). Both steps are combined
here.

## Main results

* `tendsto_measure_sup_empProc_comp_of_lipschitz`: **Lemma 3.13.15** for an i.i.d. sample.
* `tendsto_measure_sup_empProc_comp_sinCosMixture`: non-vacuity, with every hypothesis on the
  class discharged: `Θ = {η(θ sin + (1 − θ) cos) : θ, η ∈ [0, 1] ∩ ℚ}`, `η₀ = sin`, directions
  `h ↦ h · cos`, any asymptotically tight `ĥₙ` in `ℝ`; and
  `tendsto_measure_sup_empProc_comp_sinCosMixture_canon`, which also discharges the sample (the
  canonical i.i.d. space `(ℝ^ℕ, P^∞)`, any `P`) and the tightness (`ĥₙ(ω) = sin(ω₀)`).

## Deviations from the book

* `V` is any second-countable normed space with its Borel σ-algebra (the book: `ℝ^d`), the
  Lipschitz constant is any `L ≥ 0` (the book: `1`), and the bound `B ≥ 0` is explicit.
* The book's entropy hypothesis `J(1, Θ_K | 1, L₂) < ∞` for compact `K ⊂ ℝ^d` is replaced by
  `J(τ, Θ_R | B, L₂) → 0` as `τ ↓ 0` for the restrictions `Θ_R` of `Θ` to the closed balls of
  radius `R`, for this file's `uniformEntropyIntegral` interface. For a fixed class and
  measurable normalizer, finite library `J(1)` implies small-radius continuity, as proved in
  `RandomEmpiricalFiniteEntropy`. The native compact covering-entropy hypothesis, with the
  original arbitrary index family, is handled by
  `tendsto_measure_sup_empProc_comp_of_lipschitz_coveringEntropy` in
  `Statistics.RandomEmpiricalLipschitzCovering`. That frontend derives actual difference/square
  measurability from the original Lipschitz class and compares unit normalization with the
  positive bounded envelope `max 1 B`, including the zero-bound case.
  In `ℝ^d` the hypothesis on all compact sets and the hypothesis on all closed balls are
  equivalent (closed balls are compact and every compact set lies in one). For an
  infinite-dimensional `V` the ball condition is strictly stronger than the compact-set reading;
  it is used because the ranges of `η₀ + n^{-1/2} ev h₀` are only known to be bounded.
* "Suitably measurable" is replaced by countability of the index set of `Θ` in this file's
  theorem. The source frontend above retains the arbitrary original family.
* The local parameters lie in a pseudometric space `H` acting through `ev h : 𝒳 → V` with
  `‖ev h z − ev h' z‖ ≤ d(h, h')` (for `H = ℓ^∞(𝒳, ℝ^d)`, evaluation); this file requires
  each `ev h` to be measurable, and `ev h₀` is bounded for `h₀` in the sets carrying the
  asymptotic mass. This file also requires `η₀` to be measurable and bounded.
  The source's plain `ℓ^∞(𝒳, ℝ^d)` specifies bounded profiles. Individual scalar-composition
  measurability can hold without raw-profile measurability when `Θ` does not separate points.
* Weak convergence of `√n(η̂ₙ − η₀)` to a tight limit enters, as in Theorem 3.13.9 and its
  Addendum 3.13.10, through asymptotic concentration on a family `𝒦` of compact sets.
-/

namespace EmpiricalProcess

namespace RandomEmpirical

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- `n^{-1/2} ≤ 1` for every natural `n` (with `0^{-1/2} = 0` in Lean). -/
theorem inv_sqrt_natCast_le_one (n : ℕ) : (Real.sqrt n)⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))

/-- **Lemma 3.13.15** (p. 576), for an i.i.d. sample with law `P = μ ∘ X₀⁻¹`. Let `θ_t : V → ℝ`
(`t` in a countable index set) be uniformly bounded by `B` and uniformly `L`-Lipschitz, and let
the restrictions of `{θ_t}` to every closed ball of `V` have uniform entropy integrals
`J(τ, Θ_R | B, L₂) → 0` as `τ ↓ 0`. Let `η₀ : 𝒳 → V` be measurable and bounded and let the
local parameters `ĥₙ` (the book's `√n(η̂ₙ − η₀)`, acting through `ev`) be asymptotically
concentrated on the compact sets of `𝒦`. Then
`sup_t |𝔾ₙ(θ_t(η₀ + n^{-1/2} ev ĥₙ) − θ_t(η₀))| → 0` in outer probability.

Condition (i) of Theorem 3.13.9 is obtained from Lemma 3.13.14
(`tendsto_measure_sup_empProc_comp_of_uniformEntropy`) on the closed ball of radius
`sup ‖η₀‖ + sup ‖ev h₀‖`, which contains the ranges of `η₀ + n^{-1/2} ev h₀` for every `n`, with
the constant envelope `B` (Lindeberg trivially) and the `L₂(P)` bound
`‖θ_t(η₀ + n^{-1/2} ev h₀) − θ_t(η₀)‖ ≤ L n^{-1/2} sup ‖ev h₀‖`. Conditions (ii)–(iii) hold
with the constant envelopes `Lδ/√n` (`tendsto_measure_sup_empProc_comp`). The deviations from
the book are listed in the module docstring. -/
theorem tendsto_measure_sup_empProc_comp_of_lipschitz [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    {T H V : Type*} [Countable T] [PseudoMetricSpace H] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {θ : T → V → ℝ} {L B : ℝ} (hL : 0 ≤ L) (hθ : ∀ t u v, |θ t u - θ t v| ≤ L * ‖u - v‖)
    (hB : 0 ≤ B) (hθB : ∀ t u, |θ t u| ≤ B)
    (hJ : ∀ R : ℝ, Tendsto (uniformEntropyIntegral
      (range fun t => fun u : closedBall (0 : V) R => θ t u) fun _ => B) (𝓝[>] 0) (𝓝 0))
    {η₀ : 𝒳 → V} (hη₀ : Measurable η₀) (hη₀b : ∃ R, ∀ z, ‖η₀ z‖ ≤ R)
    {ev : H → 𝒳 → V} (hev : ∀ h h' z, ‖ev h z - ev h' z‖ ≤ dist h h')
    (hevm : ∀ h, Measurable (ev h))
    {𝒦 : Set (Set H)} (h𝒦 : ∀ K ∈ 𝒦, IsCompact K)
    (hevb : ∀ h ∈ ⋃₀ 𝒦, ∃ R, ∀ z, ‖ev h z‖ ≤ R) {hh : ℕ → Ω → H}
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K ∈ 𝒦, ∀ δ : ℝ, 0 < δ →
      limsup (fun n => μ {ω | hh n ω ∉ thickening δ K}) atTop ≤ ENNReal.ofReal ε)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ t,
      x < |empProc (μ.map (X 0)) ((fun z => θ t (η₀ z + (Real.sqrt n)⁻¹ • ev (hh n ω) z)) -
        fun z => θ t (η₀ z)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hθc : ∀ t, Continuous (θ t) := fun t =>
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hθ t u v).continuous
  have hgm : ∀ (n : ℕ) h, Measurable fun z => η₀ z + (Real.sqrt n)⁻¹ • ev h z :=
    fun n h => hη₀.add ((hevm h).const_smul _)
  have hint : ∀ (g : 𝒳 → V), Measurable g → ∀ t, Integrable (fun z => θ t (g z)) P :=
    fun g hg t => Integrable.of_bound ((hθc t).measurable.comp hg).aestronglyMeasurable B
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hθB t _)
  refine tendsto_measure_sup_empProc_comp (P := P) hL hθ hev (fun n t h => hint _ (hgm n h) t)
    (fun t => hint _ hη₀ t) h𝒦 htight ?_ hx
  intro h₀ hh₀ y hy
  obtain ⟨R₀, hR₀⟩ := hη₀b
  obtain ⟨R₁, hR₁⟩ := hevb h₀ hh₀
  set R := |R₀| + |R₁| with hR
  have hmem₀ : ∀ z, η₀ z ∈ closedBall (0 : V) R := fun z => by
    rw [mem_closedBall, dist_zero_right]
    exact (hR₀ z).trans ((le_abs_self R₀).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hmem : ∀ (n : ℕ) z, η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z ∈ closedBall (0 : V) R := by
    intro n z
    rw [mem_closedBall, dist_zero_right]
    have hs0 : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc ‖η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z‖ ≤ ‖η₀ z‖ + (Real.sqrt n)⁻¹ * ‖ev h₀ z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ |R₀| + 1 * |R₁| := by
          gcongr
          · exact (hR₀ z).trans (le_abs_self _)
          · exact inv_sqrt_natCast_le_one n
          · exact (hR₁ z).trans (le_abs_self _)
      _ = R := by rw [one_mul]
  set g₀ : 𝒳 → closedBall (0 : V) R := fun z => ⟨η₀ z, hmem₀ z⟩ with hg₀
  set g : ℕ → 𝒳 → closedBall (0 : V) R := fun n z =>
    ⟨η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z, hmem n z⟩ with hg
  have hone : ∀ c : ℝ, 0 ≤ c → eLpNorm (fun _ : 𝒳 => c) 2 P = ENNReal.ofReal c := by
    intro c hc
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]
    simp [Real.eNorm_eq_ofReal hc]
  have hrate : Tendsto (fun n : ℕ => L * |R₁| * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (L * |R₁|)
  have key := tendsto_measure_sup_empProc_comp_of_uniformEntropy hX hind hid
    (Φ := range fun t => fun u : closedBall (0 : V) R => θ t u) (countable_range _)
    (by rintro _ ⟨t, rfl⟩; exact (hθc t).measurable.comp measurable_subtypeVal)
    (env := fun _ => B) measurable_const (fun _ => hB) (by rintro _ ⟨t, rfl⟩ u; exact hθB t u)
    (hJ R) (g₀ := g₀) (g := g) (hη₀.subtype_mk) (fun n => (hgm n h₀).subtype_mk)
    (show eLpNorm (fun _ : 𝒳 => B) 2 P ≠ ⊤ by rw [hone B hB]; exact ENNReal.ofReal_ne_top)
    (C := B) (fun n => show eLpNorm (fun _ : 𝒳 => B) 2 P ≤ ENNReal.ofReal B by rw [hone B hB])
    (fun ε hε => tendsto_lintegral_indicator_sq measurable_const (by simp) hε) ?_ hy
  · refine key.congr fun n => ?_
    congr 1
    ext ω
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨t, rfl⟩, ht⟩
  · intro ε hε
    filter_upwards [(tendsto_order.1 hrate).2 ε hε] with n hn φ hφ
    obtain ⟨t, rfl⟩ := hφ
    have hs0 : (0 : ℝ) ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have hc0 : 0 ≤ L * |R₁| * (Real.sqrt n)⁻¹ := by positivity
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).2 hn)
    rw [← hone _ hc0]
    refine eLpNorm_mono_real ((((hθc t).measurable.comp (hgm n h₀)).sub
      ((hθc t).measurable.comp hη₀)).aestronglyMeasurable) fun z => ?_
    show ‖θ t (η₀ z + (Real.sqrt n)⁻¹ • ev h₀ z) - θ t (η₀ z)‖ ≤ L * |R₁| * (Real.sqrt n)⁻¹
    rw [Real.norm_eq_abs]
    refine (hθ t _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc L * ((Real.sqrt n)⁻¹ * ‖ev h₀ z‖) = L * ‖ev h₀ z‖ * (Real.sqrt n)⁻¹ := by ring
      _ ≤ L * |R₁| * (Real.sqrt n)⁻¹ := by
          gcongr
          exact (hR₁ z).trans (le_abs_self _)

/-! ### Non-vacuity -/

/-- The class `{η(θ sin + (1 − θ) cos) : θ, η ∈ [0, 1] ∩ ℚ}` of the example, indexed by pairs. -/
noncomputable def sinCosMixture (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) : ℝ → ℝ :=
  rationalMixture Real.sin Real.cos p.1 p.2

theorem sinCosMixture_mem (p : Icc (0 : ℚ) 1 × Icc (0 : ℚ) 1) :
    sinCosMixture p ∈ rationalMixtureClass Real.sin Real.cos :=
  ⟨p.1, p.2, p.2.2, rfl⟩

/-- **Non-vacuity of Lemma 3.13.15** (`tendsto_measure_sup_empProc_comp_of_lipschitz`), with
every hypothesis on the class, on `η₀` and on the directions discharged: for an i.i.d. real
sample with any law `P = μ ∘ X₀⁻¹`, the class
`Θ = {η(θ sin + (1 − θ) cos) : θ, η ∈ [0, 1] ∩ ℚ}` (bounded by `1`, `1`-Lipschitz, inside the
span of `sin` and `cos`, hence VC-subgraph on every ball), `η₀ = sin`, local parameters `h ∈ ℝ`
acting as `h · cos`, and any asymptotically tight `ĥₙ` in `ℝ` (for instance
`ĥₙ = √n(η̂ₙ − η₀)` for a `√n`-consistent estimator of the coefficient `c` in
`η = sin + c cos`),
`sup_{θ ∈ Θ} |𝔾ₙ(θ(sin + n^{-1/2} ĥₙ cos) − θ(sin))| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_comp_sinCosMixture [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ) {hh : ℕ → Ω → ℝ}
    (htight : AsymptoticallyTight (fun _ : ℕ => μ) hh atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ p,
      x < |empProc (μ.map (X 0)) ((fun z => sinCosMixture p
          (Real.sin z + (Real.sqrt n)⁻¹ • (hh n ω * Real.cos z))) -
        fun z => sinCosMixture p (Real.sin z)) (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hb₁ : ∀ u, |Real.sin u| ≤ 1 := Real.abs_sin_le_one
  have hb₂ : ∀ u, |Real.cos u| ≤ 1 := Real.abs_cos_le_one
  refine tendsto_measure_sup_empProc_comp_of_lipschitz hX hind hid (θ := sinCosMixture)
    (L := 1) (B := 1) zero_le_one (fun p u v => ?_) zero_le_one
    (fun p u => (abs_rationalMixture_le hb₁ hb₂ p.1 p.2.2 u).trans
      (by exact_mod_cast p.2.2.2)) (fun R => ?_) Real.measurable_sin ⟨1, hb₁⟩
    (ev := fun h z => h * Real.cos z) (fun h h' z => ?_)
    (fun h => measurable_const.mul Real.measurable_cos) (𝒦 := {K | IsCompact K})
    (fun K hK => hK) (fun h _ => ⟨|h|, fun z => ?_⟩) (fun ε hε => htight ε hε) hx
  · rw [one_mul, Real.norm_eq_abs]
    exact abs_rationalMixture_sub_le Real.lipschitzWith_sin Real.lipschitzWith_cos
      (sinCosMixture_mem p) u v
  · have heq : (range fun p => fun u : closedBall (0 : ℝ) R => sinCosMixture p u) =
        rationalMixtureClass (Real.sin ∘ Subtype.val) (Real.cos ∘ Subtype.val) := by
      ext f
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, p.2.2, rfl⟩
      · rintro ⟨θ, η, hη, rfl⟩
        exact ⟨(θ, ⟨η, hη⟩), rfl⟩
    rw [heq]
    have hm : ∀ f ∈ rationalMixtureClass (Real.sin ∘ Subtype.val : closedBall (0 : ℝ) R → ℝ)
        (Real.cos ∘ Subtype.val), Measurable f := by
      rintro _ ⟨θ, η, -, rfl⟩
      exact measurable_rationalMixture (Real.measurable_sin.comp measurable_subtypeVal)
        (Real.measurable_cos.comp measurable_subtypeVal) θ η
    have hb : ∀ f ∈ rationalMixtureClass (Real.sin ∘ Subtype.val : closedBall (0 : ℝ) R → ℝ)
        (Real.cos ∘ Subtype.val), ∀ u, |f u| ≤ (fun _ => (1 : ℝ)) u := by
      rintro _ ⟨θ, η, hη, rfl⟩ u
      exact (abs_rationalMixture_le (fun u => hb₁ _) (fun u => hb₂ _) θ hη u).trans
        (by show (η : ℝ) ≤ 1; exact_mod_cast hη.2)
    exact tendsto_uniformEntropyIntegral_of_isVCClass (isVCSubgraph_rationalMixtureClass _ _)
      hm measurable_const hb
  · rw [dist_eq_norm, ← sub_mul, norm_mul, Real.norm_eq_abs (Real.cos z), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb₂ z)
  · rw [norm_mul, Real.norm_eq_abs (Real.cos z), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb₂ z)

/-- **Non-vacuity of Lemma 3.13.15 with every hypothesis discharged**: on the canonical space
`(ℝ^ℕ, P^∞)` of an i.i.d. sample with any law `P` on `ℝ`, with the class, `η₀ = sin` and the
directions of `tendsto_measure_sup_empProc_comp_sinCosMixture`, and the sample-dependent local
parameter `ĥₙ(ω) = sin(ω₀)` (tight, with values in the compact `[−1, 1]`),
`sup_{θ ∈ Θ} |𝔾ₙ(θ(sin + n^{-1/2} sin(X₁) cos) − θ(sin))| → 0` in outer probability. -/
theorem tendsto_measure_sup_empProc_comp_sinCosMixture_canon (P : Measure ℝ)
    [IsProbabilityMeasure P] {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => canonLaw P {ω | ∃ p,
      x < |empProc P ((fun z => sinCosMixture p
          (Real.sin z + (Real.sqrt n)⁻¹ • (Real.sin (ω 0) * Real.cos z))) -
        fun z => sinCosMixture p (Real.sin z)) (fun i : Fin n => ω i)|}) atTop (𝓝 0) := by
  have htight : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun (_ : ℕ) (ω : ℕ → ℝ) => Real.sin (ω 0)) atTop := by
    intro ε _
    refine ⟨Icc (-1) 1, isCompact_Icc, fun δ hδ => ?_⟩
    have h0 : (fun n : ℕ => canonLaw P {ω : ℕ → ℝ |
        (fun (_ : ℕ) (ω : ℕ → ℝ) => Real.sin (ω 0)) n ω ∉ thickening δ (Icc (-1) 1)}) =
        fun _ => 0 := by
      funext n
      refine Eq.trans ?_ (measure_empty (μ := canonLaw P))
      apply congrArg (fun s => (canonLaw P) s)
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact self_subset_thickening hδ _ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    rw [h0, limsup_const]
    exact zero_le
  have h := tendsto_measure_sup_empProc_comp_sinCosMixture (μ := canonLaw P)
    (X := canonSample) measurable_canonSample (iIndepFun_canonSample P)
    (identDistrib_canonSample P) htight hx
  rw [map_canonSample] at h
  exact h

end RandomEmpirical

end EmpiricalProcess
