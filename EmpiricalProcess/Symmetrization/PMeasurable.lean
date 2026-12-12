/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.Measurability
import EmpiricalProcess.Donsker.Reduction

/-!
# `P`-measurable classes and pointwise separability

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.1,
Definition 2.3.3 (p. 173) and Example 2.3.4 (p. 174), and §2.3.3, pointwise separable classes
(p. 180).

Definition 2.3.3 is `IsPMeasurableClass` and Example 2.3.4 is
`IsPointwiseMeasurable.isPMeasurableClass`. This file adds the following.

## Main results

* `outerLIntegral_eq_lintegral_of_aemeasurable`: the outer integral of an almost everywhere
  measurable map is its integral.
* `isPMeasurableClass_of_ae_tendsto`: a class of measurable functions with a countable subclass
  approximating every member at the sample points, off a `Pⁿ`-null set of samples that may
  depend on `n` (with sequences that may depend on the sample), is `P`-measurable. This
  generalizes Example 2.3.4, whose approximation is at every point.
* `IsPointwiseSeparableLp P p 𝓕 𝓖`: pointwise separability relative to the `Lₚ(P)` norm (p. 180;
  the book's cases are `p = 1` in Theorem 2.3.16, `p = 2` in Theorem 2.3.15 and general `r` in
  Theorem 2.3.18). For `p = 2` it is the library's `IsPointwiseSeparable`
  (`isPointwiseSeparableLp_two_iff`); it is antitone in `p` for probability measures
  (`IsPointwiseSeparableLp.of_le`).
* `IsPointwiseSeparableLp.isPMeasurableClass`, `IsPointwiseSeparable.isPMeasurableClass`:
  a pointwise separable class of measurable functions is `P`-measurable. In particular every
  pointwise separable version relative to an `Lₚ(P)` norm, the object that Theorem 2.3.18
  constructs, is `P`-measurable.
* `IsPMeasurableClass.aemeasurable_symmetrizedSup` and
  `IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq_lintegral_prod`: the use of
  Definition 2.3.3 described on p. 173. For a `P`-measurable class the symmetrized supremum
  `‖ℙₙ°‖_𝓕` is measurable for the completion of `Pⁿ × (uniform signs)`, so its outer
  expectation is the repeated integral `E_X E_ε ‖ℙₙ°‖_𝓕`, the signs integrated first, in the
  book's order (Fubini's theorem). `IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq` gives
  the reverse order `E_ε E_X`.
* `IsPMeasurableClass.outerLIntegral_empiricalSup_le`: **Lemma 2.3.1** with `Φ(x) = x` for a
  `P`-measurable class, with the right side as a repeated integral:
  `E*‖ℙₙ − P‖_𝓕 ≤ 2 E_ε E_X ‖ℙₙ°‖_𝓕`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Outer integrals of almost everywhere measurable maps -/

section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → ℝ≥0∞}

/-- The outer integral of an almost everywhere measurable map is its integral (§1.2, p. 6: such
a map is measurable for the completion, and the completion does not change integrals). -/
theorem outerLIntegral_eq_lintegral_of_aemeasurable (hT : AEMeasurable T μ) :
    outerLIntegral μ T = ∫⁻ ω, T ω ∂μ := by
  refine le_antisymm ?_ (lintegral_le_outerLIntegral μ T)
  rw [outerLIntegral_eq_lintegral_measurableCover]
  calc ∫⁻ ω, measurableCover μ T ω ∂μ ≤ ∫⁻ ω, hT.mk T ω ∂μ :=
        lintegral_mono_ae (measurableCover_ae_le hT.measurable_mk hT.ae_eq_mk.le)
    _ = ∫⁻ ω, T ω ∂μ := (lintegral_congr_ae hT.ae_eq_mk).symm

end Outer

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Countable approximation at the sample points -/

omit [MeasurableSpace 𝒳] in
/-- If a subclass `𝓖 ⊆ 𝓕` approximates every member of `𝓕` at the sample points `x₁, …, xₙ`, the
suprema of `|∑ eᵢ f(xᵢ)|` over `𝓕` and over `𝓖` coincide. -/
theorem iSup_enorm_sum_eq_of_tendsto {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖 : 𝓖 ⊆ 𝓕) {n : ℕ}
    {x : Fin n → 𝒳}
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ i, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))))
    (e : Fin n → ℝ) :
    (⨆ f ∈ 𝓕, ‖∑ i, e i * f (x i)‖ₑ) = ⨆ g ∈ 𝓖, ‖∑ i, e i * g (x i)‖ₑ := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_mono' fun g hg => ⟨g, h𝓖 hg, le_rfl⟩)
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  have hlim : Tendsto (fun m => ‖∑ i, e i * g m (x i)‖ₑ) atTop (𝓝 ‖∑ i, e i * f (x i)‖ₑ) := by
    refine (continuous_enorm.tendsto _).comp ?_
    exact tendsto_finsetSum _ fun i _ => (hgf i).const_mul (e i)
  exact le_of_tendsto' hlim fun m => le_iSup₂_of_le (g m) (hg𝓖 m) le_rfl

/-- **Generalization of Example 2.3.4** (p. 174): let `𝓕` consist of measurable functions and let
`𝓖 ⊆ 𝓕` be countable. If for every `n` there is a `Pⁿ`-null set `N` such that at every sample
`x ∉ N` each `f ∈ 𝓕` is a limit of a sequence in `𝓖` at the points `x₁, …, xₙ` (the sequence may
depend on the sample), then `𝓕` is `P`-measurable (Definition 2.3.3, p. 173). The book's
Example 2.3.4 is the case of approximation at every point with `N = ∅`. -/
theorem isPMeasurableClass_of_ae_tendsto {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (happrox : ∀ n : ℕ, ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧
      ∀ x ∉ N, ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
        ∀ i, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i)))) :
    IsPMeasurableClass P 𝓕 := by
  refine ⟨h𝓕m, fun n e => ?_⟩
  obtain ⟨N, hN0, hN⟩ := happrox n
  have hmeas : Measurable fun x : Fin n → 𝒳 => ⨆ g ∈ 𝓖, ‖∑ i, e i * g (x i)‖ₑ := by
    refine Measurable.biSup _ h𝓖c fun g hg => ?_
    refine (Finset.measurable_sum _ fun i _ => ?_).enorm
    exact measurable_const.mul ((h𝓕m g (h𝓖 hg)).comp (measurable_pi_apply i))
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
  exact (iSup_enorm_sum_eq_of_tendsto h𝓖 (hN x hx) e).symm

/-! ### Pointwise separability relative to `Lₚ(P)` -/

/-- **Pointwise separability** relative to the `Lₚ(P)` norm (van der Vaart and Wellner 2023,
§2.3.3, p. 180): `𝓖 ⊆ 𝓕` is countable and for each `n` there is a `Pⁿ`-null set `Nₙ` such that
for every sample `y ∉ Nₙ` and every `f ∈ 𝓕` some sequence in `𝓖` converges to `f` in `Lₚ(P)`
and at the sample points `y₁, …, yₙ`. The sequence may depend on the sample. The book uses
`p = 1` (Theorem 2.3.16, p. 181), `p = 2` (Theorem 2.3.15, p. 180) and `p = r`
(Theorem 2.3.18, p. 182). For functions that are not almost everywhere measurable, `eLpNorm` is a
lower integral rather than a semimetric. -/
def IsPointwiseSeparableLp (P : Measure 𝒳) (p : ℝ≥0∞) (𝓕 𝓖 : Set (𝒳 → ℝ)) : Prop :=
  𝓖 ⊆ 𝓕 ∧ 𝓖.Countable ∧ ∀ n : ℕ, ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧
    ∀ y ∉ N, ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) p P) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => g m (y i)) atTop (𝓝 (f (y i)))

/-- For `p = 2`, `IsPointwiseSeparableLp` is the library's `IsPointwiseSeparable`. -/
theorem isPointwiseSeparableLp_two_iff {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} :
    IsPointwiseSeparableLp P 2 𝓕 𝓖 ↔ IsPointwiseSeparable P 𝓕 𝓖 := Iff.rfl

/-- Pointwise separability relative to `L_q(P)` implies it relative to `Lₚ(P)` for `p ≤ q`, for
a probability measure. -/
theorem IsPointwiseSeparableLp.of_le {P : Measure 𝒳} [IsProbabilityMeasure P] {p q : ℝ≥0∞}
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : IsPointwiseSeparableLp P q 𝓕 𝓖) (hpq : p ≤ q) :
    IsPointwiseSeparableLp P p 𝓕 𝓖 := by
  obtain ⟨h𝓖, h𝓖c, hN⟩ := h
  refine ⟨h𝓖, h𝓖c, fun n => ?_⟩
  obtain ⟨N, hN0, hNp⟩ := hN n
  refine ⟨N, hN0, fun y hy f hf => ?_⟩
  obtain ⟨g, hg𝓖, hgL, hgp⟩ := hNp y hy f hf
  refine ⟨g, hg𝓖, ?_, hgp⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgL (fun _ => zero_le)
    fun m => eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- A pointwise separable class (relative to any `Lₚ(P)`) of measurable functions is
`P`-measurable (Definition 2.3.3, p. 173): only the convergence at the sample points is used.
In particular every pointwise separable version relative to an `Lₚ(P)` norm (p. 180) is
`P`-measurable. -/
theorem IsPointwiseSeparableLp.isPMeasurableClass {P : Measure 𝒳} {p : ℝ≥0∞}
    {𝓕 𝓖 : Set (𝒳 → ℝ)} (h : IsPointwiseSeparableLp P p 𝓕 𝓖)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) : IsPMeasurableClass P 𝓕 := by
  obtain ⟨h𝓖, h𝓖c, hN⟩ := h
  refine isPMeasurableClass_of_ae_tendsto h𝓕m h𝓖 h𝓖c fun n => ?_
  obtain ⟨N, hN0, hNp⟩ := hN n
  refine ⟨N, hN0, fun y hy f hf => ?_⟩
  obtain ⟨g, hg𝓖, -, hgp⟩ := hNp y hy f hf
  exact ⟨g, hg𝓖, hgp⟩

/-- A class of measurable functions that is pointwise separable relative to `L₂(P)` (p. 180) is
`P`-measurable (Definition 2.3.3, p. 173). -/
theorem IsPointwiseSeparable.isPMeasurableClass {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}
    (h : IsPointwiseSeparable P 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) :
    IsPMeasurableClass P 𝓕 :=
  IsPointwiseSeparableLp.isPMeasurableClass (p := 2) h h𝓕m

/-! ### Fubini's theorem for the symmetrized supremum -/

section Fubini

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [MeasurableSpace 𝒳] in
/-- The symmetrized supremum at fixed signs `e` is the supremum in Definition 2.3.3 with the
coefficients `n⁻¹ eᵢ`. -/
theorem symmetrizedSup_eq_iSup (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) (x : Fin n → 𝒳)
    (e : Fin n → Bool) :
    symmetrizedSup 𝓕 n (x, e) =
      ⨆ f ∈ 𝓕, ‖∑ i, ((n : ℝ)⁻¹ * boolSign (e i)) * f (x i)‖ₑ := by
  unfold symmetrizedSup
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  rw [Finset.mul_sum]
  simp only [mul_assoc]

omit [IsProbabilityMeasure P] in
/-- **The use of Definition 2.3.3** (p. 173): for a `P`-measurable class, the symmetrized
supremum `‖ℙₙ°‖_𝓕` is almost everywhere measurable (equivalently, measurable for the completion)
on `(𝒳ⁿ, Pⁿ) × ({±1}ⁿ, uniform)`. -/
theorem IsPMeasurableClass.aemeasurable_symmetrizedSup {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPMeasurableClass P 𝓕) (n : ℕ) :
    AEMeasurable (symmetrizedSup 𝓕 n)
      ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)) := by
  set Pn := Measure.pi fun _ : Fin n => P
  have hF : ∀ e : Fin n → Bool, AEMeasurable (fun x => symmetrizedSup 𝓕 n (x, e)) Pn :=
    fun e => by
      simp_rw [symmetrizedSup_eq_iSup]
      exact h.2 n fun i => (n : ℝ)⁻¹ * boolSign (e i)
  set G : (Fin n → 𝒳) × (Fin n → Bool) → ℝ≥0∞ := fun q => (hF q.2).mk _ q.1
  have hG : Measurable G := measurable_from_prod_countable_left fun e => (hF e).measurable_mk
  refine ⟨G, hG, ?_⟩
  have hsub : {q : (Fin n → 𝒳) × (Fin n → Bool) | symmetrizedSup 𝓕 n q ≠ G q} ⊆
      ⋃ e : Fin n → Bool,
        {x | symmetrizedSup 𝓕 n (x, e) ≠ (hF e).mk _ x} ×ˢ (univ : Set (Fin n → Bool)) := by
    rintro ⟨x, e⟩ hq
    exact mem_iUnion.2 ⟨e, hq, mem_univ _⟩
  refine measure_mono_null hsub (measure_iUnion_null fun e => ?_)
  rw [Measure.prod_prod]
  exact mul_eq_zero.2 (Or.inl (ae_iff.1 (hF e).ae_eq_mk))

/-- **Fubini's theorem for `P`-measurable classes** (p. 173): the outer expectation of
`‖ℙₙ°‖_𝓕` on `(𝒳ⁿ, Pⁿ) × ({±1}ⁿ, uniform)` is the repeated expectation `E_X E_ε ‖ℙₙ°‖_𝓕`,
with the signs integrated first, as on p. 173. -/
theorem IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq_lintegral_prod {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPMeasurableClass P 𝓕) (n : ℕ) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (symmetrizedSup 𝓕 n) =
      ∫⁻ x, ∫⁻ e, symmetrizedSup 𝓕 n (x, e) ∂(rademacherMeasure n)
        ∂(Measure.pi fun _ : Fin n => P) := by
  rw [outerLIntegral_eq_lintegral_of_aemeasurable (h.aemeasurable_symmetrizedSup n),
    lintegral_prod _ (h.aemeasurable_symmetrizedSup n)]

/-- **Fubini's theorem for `P`-measurable classes, reverse order**: the outer expectation of
`‖ℙₙ°‖_𝓕` on `(𝒳ⁿ, Pⁿ) × ({±1}ⁿ, uniform)` is also the repeated expectation
`E_ε E_X ‖ℙₙ°‖_𝓕`, the sample integrated first. The book's order (p. 173) is
`IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq_lintegral_prod`. -/
theorem IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPMeasurableClass P 𝓕) (n : ℕ) :
    outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
        (symmetrizedSup 𝓕 n) =
      ∫⁻ e, ∫⁻ x, symmetrizedSup 𝓕 n (x, e) ∂(Measure.pi fun _ : Fin n => P)
        ∂(rademacherMeasure n) := by
  rw [outerLIntegral_eq_lintegral_of_aemeasurable (h.aemeasurable_symmetrizedSup n),
    lintegral_prod_symm _ (h.aemeasurable_symmetrizedSup n)]

/-- **Lemma 2.3.1** (symmetrization, p. 172) with `Φ(x) = x`, for a `P`-measurable class
(Definition 2.3.3, p. 173): `E*‖ℙₙ − P‖_𝓕 ≤ 2 E_ε E_X ‖ℙₙ°‖_𝓕`, the right side a repeated
integral over the sample and then over the signs; by
`IsPMeasurableClass.outerLIntegral_symmetrizedSup_eq_lintegral_prod` it equals the book's
order `2 E_X E_ε ‖ℙₙ°‖_𝓕` (p. 173). The members are assumed `P`-integrable (the
book's `Pf` presupposes it). -/
theorem IsPMeasurableClass.outerLIntegral_empiricalSup_le {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPMeasurableClass P 𝓕) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) ≤
      2 * ∫⁻ e, ∫⁻ x, symmetrizedSup 𝓕 n (x, e) ∂(Measure.pi fun _ : Fin n => P)
        ∂(rademacherMeasure n) := by
  rw [← h.outerLIntegral_symmetrizedSup_eq n]
  exact EmpiricalProcess.outerLIntegral_empiricalSup_le P h.1 h𝓕i n

/-- **Non-vacuity** of the Fubini form of Lemma 2.3.1: every pointwise measurable class of
integrable functions (Example 2.3.4, p. 174) satisfies its hypotheses. -/
example {𝓕 : Set (𝒳 → ℝ)} (h : IsPointwiseMeasurable 𝓕) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P)
    (n : ℕ) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P 𝓕 n) ≤
      2 * ∫⁻ e, ∫⁻ x, symmetrizedSup 𝓕 n (x, e) ∂(Measure.pi fun _ : Fin n => P)
        ∂(rademacherMeasure n) :=
  (h.isPMeasurableClass P).outerLIntegral_empiricalSup_le h𝓕i n

end Fubini

/-- **Non-vacuity** of `isPMeasurableClass_of_ae_tendsto`, exercising the exceptional null
sets: for a point `x₀` with `P{x₀} = 0`, the class `{c 1_{x₀} : c ∈ ℝ}` is `P`-measurable with
the subclass `{0}`, which approximates every member at every sample avoiding `x₀`. (This class
is also pointwise measurable, through rational `c`.) -/
example {P : Measure 𝒳} [IsProbabilityMeasure P] [MeasurableSingletonClass 𝒳] {x₀ : 𝒳}
    (hx₀ : P {x₀} = 0) :
    IsPMeasurableClass P (range fun c : ℝ => ({x₀} : Set 𝒳).indicator fun _ => c) := by
  classical
  refine isPMeasurableClass_of_ae_tendsto (𝓖 := {0}) ?_ ?_ (countable_singleton _) fun n => ?_
  · rintro _ ⟨c, rfl⟩
    exact measurable_const.indicator (measurableSet_singleton x₀)
  · rintro _ rfl
    exact ⟨0, funext fun _ => by simp⟩
  · refine ⟨{x | ∃ i, x i = x₀}, ?_, fun x hx f hf => ?_⟩
    · have : {x : Fin n → 𝒳 | ∃ i, x i = x₀} = ⋃ i, (fun x : Fin n → 𝒳 => x i) ⁻¹' {x₀} := by
        ext x; simp
      rw [this]
      refine measure_iUnion_null fun i => ?_
      rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton x₀),
        (measurePreserving_eval (μ := fun _ : Fin n => P) i).map_eq, hx₀]
    · obtain ⟨c, rfl⟩ := hf
      refine ⟨fun _ => 0, fun _ => rfl, fun i => ?_⟩
      have hi : x i ≠ x₀ := fun h => hx ⟨i, h⟩
      simp [Set.indicator_of_notMem (show x i ∉ ({x₀} : Set 𝒳) from hi)]

end EmpiricalProcess
