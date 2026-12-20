/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.PMeasurable
import EmpiricalProcess.Symmetrization.SeparableVersions

/-!
# Separable versions and the weak Glivenko–Cantelli property: Theorem 2.3.16

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.3,
Theorem 2.3.16 (p. 181), with pointwise separable versions (p. 180).

A class `𝓕̃` is a *version* of `𝓕` if there is a correspondence `f ↦ f̃` with `f̃ = f`
`P`-almost surely. As in `EmpiricalProcess.Symmetrization.SeparableVersions`, the
correspondence is a map `φ` and `𝓕̃ = φ '' 𝓕`.

## Main definitions

* `IsWeakGlivenkoCantelli P 𝓕`: the members are `P`-integrable and `‖ℙₙ − P‖_𝓕 → 0` in outer
  probability on the canonical space `(𝒳^∞, P^∞)` (pp. 129–130; the name "weak" as in
  Theorem 2.3.16, p. 181).
* `versionMeanGap φ n ω f = ℙₙ|f − f̃| = n⁻¹ ∑_{i<n} |f(Xᵢ) − f̃(Xᵢ)|`.

## Main results

* `IsGlivenkoCantelli.isWeakGlivenkoCantelli`: outer almost sure convergence implies
  convergence in outer probability.
* `isWeakGlivenkoCantelli_of_image`: if `𝓕̃` is weak Glivenko–Cantelli and
  `sup_f ℙₙ|f − f̃| → 0` in outer probability, then `𝓕` is weak Glivenko–Cantelli (no
  separability or measurability is needed).
* `IsWeakGlivenkoCantelli.image_of_isPointwiseSeparableLp`: if `𝓕` is weak Glivenko–Cantelli
  and `𝓕̃` is pointwise separable relative to `L₁(P)`, then `𝓕̃` is weak Glivenko–Cantelli.
* `tendsto_measure_lt_versionMeanGap`: if `𝓕` and `𝓕̃` are both weak Glivenko–Cantelli, then
  `sup_f ℙₙ|f − f̃| → 0` in outer probability (the key step of Theorem 2.3.15 with the
  scaling `1/n`, `tendsto_measure_lt_mul_sum_abs_iff`).
* `isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp`: **Theorem 2.3.16**.
* `IsPointwiseMeasurable.isPointwiseSeparableLp_one`: a pointwise measurable class with an
  integrable envelope is a pointwise separable version of itself relative to `L₁(P)`.
* Illustration: `isWeakGlivenkoCantelli_atomlessSpikes`, the class `{c 1_{x₀} : c ∈ ℝ}` for
  `P{x₀} = 0`, through Theorem 2.3.16 with the version `{0}`.

## Deviations from the book

* The correspondence `f ↦ f̃` need not be a bijection, and the members of `𝓕` and of `𝓕̃`
  need not be measurable; only the integrability that the weak Glivenko–Cantelli property
  includes is used. Separability enters only in the "only if" direction. Each relaxation only
  removes a hypothesis, so the result is at least as strong as the book's.
* The book's convergence in outer probability of `‖ℙₙ − P‖_𝓕` is written with the outer
  measure of `{∃ f ∈ 𝓕, x < |(ℙₙ − P) f|} = {‖ℙₙ − P‖_𝓕 > x}`.

## Existence of separable versions

Theorem 2.3.16 assumes a pointwise separable version. Its existence for a class `𝓕` that is
separable in `L_r(P)` is Theorem 2.3.18 (p. 182), whose proof defines
`f̃ = Φ⁻¹ ∘ ρ(Φ ∘ f)` for a *consistent lifting* `ρ` of `L_∞(𝒳, 𝒜, P)` (Proposition 2.3.17,
p. 182, Talagrand (1982)), and uses three properties of liftings: that `ρ g` is a
representative of `g` (so `f̃ = f` almost surely), the inequality
`ρₙ h(g₁, …, gₙ) ≥ h(ρₙ g₁, …, ρₙ gₙ)` for lower semicontinuous `h` (Problem 2.3.8, p. 183,
applied to the indicator of an open set `G ⊆ ℝⁿ`), and multiplicativity on the lifting `ρₙ` of
`L_∞(𝒳ⁿ, Pⁿ)` (images of indicators are indicators), on top of the existence of a lifting of
`L_∞` of a complete probability space (von Neumann–Maharam). Mathlib has none of these. The
properties of liftings and Theorem 2.3.18 are in `EmpiricalProcess.Donsker.Lifting` and
`EmpiricalProcess.Donsker.SeparableVersion`, with the existence of consistent liftings as the
explicit hypothesis `ConsistentLiftingExistence`; the extension of Theorem 2.10.5 to general
Glivenko–Cantelli classes (p. 283) is in
`EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Weak Glivenko–Cantelli class** (pp. 129–130; the name "weak" as in Theorem 2.3.16,
p. 181): the members are `P`-integrable and
`‖ℙₙ − P‖_𝓕 → 0` in outer probability on `(𝒳^∞, P^∞)`, i.e. for every `x > 0` the outer
probability of `{∃ f ∈ 𝓕, |(ℙₙ − P) f| > x}` tends to `0`. -/
def IsWeakGlivenkoCantelli (P : Measure 𝒳) [IsProbabilityMeasure P] (𝓕 : Set (𝒳 → ℝ)) :
    Prop :=
  (∀ f ∈ 𝓕, Integrable f P) ∧ ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
    {ω | ∃ f ∈ 𝓕, x < |empDev P canonSample n f ω|}) atTop (𝓝 0)

/-- The discrepancy `ℙₙ|f − f̃| = n⁻¹ ∑_{i<n} |f(Xᵢ) − f̃(Xᵢ)|` on the canonical space, for the
version `f̃ = φ f`. -/
noncomputable def versionMeanGap (φ : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) (ω : ℕ → 𝒳) (f : 𝒳 → ℝ) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, |f (ω i) - φ f (ω i)|

omit [IsProbabilityMeasure P] in
/-- `|(ℙₙ − P) u| ≤ |(ℙₙ − P) v| + n⁻¹ ∑_{i<n} |u(Xᵢ) − v(Xᵢ)|` when `Pu = Pv`. -/
theorem abs_empDev_le_of_integral_eq {Ω : Type*} (X : ℕ → Ω → 𝒳) {u v : 𝒳 → ℝ}
    (huv : ∫ z, u z ∂P = ∫ z, v z ∂P) (n : ℕ) (ω : Ω) :
    |empDev P X n u ω| ≤
      |empDev P X n v ω| + (n : ℝ)⁻¹ * ∑ i ∈ range n, |u (X i ω) - v (X i ω)| := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 n.cast_nonneg
  have h : empDev P X n u ω =
      empDev P X n v ω + (n : ℝ)⁻¹ * ∑ i ∈ range n, (u (X i ω) - v (X i ω)) := by
    simp only [empDev, huv, Finset.sum_sub_distrib]
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hn

/-- Convergence in outer probability from a cover by two sequences of sets whose outer
probabilities tend to `0`. -/
theorem tendsto_measure_of_subset_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C : ℕ → Set Ω} (hABC : ∀ n, A n ⊆ B n ∪ C n)
    (hB : Tendsto (fun n => μ (B n)) atTop (𝓝 0)) (hC : Tendsto (fun n => μ (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hB.add hC) (fun _ => zero_le) fun n => ?_
  exact (measure_mono (hABC n)).trans (measure_union_le _ _)

/-- **Outer almost sure convergence implies convergence in outer probability**: a
Glivenko–Cantelli class is weak Glivenko–Cantelli (pp. 129–130). -/
theorem IsGlivenkoCantelli.isWeakGlivenkoCantelli {𝓕 : Set (𝒳 → ℝ)}
    (h : IsGlivenkoCantelli P 𝓕) : IsWeakGlivenkoCantelli P 𝓕 := by
  obtain ⟨hint, Δ, hΔm, hΔ, hae⟩ := h
  refine ⟨hint, fun x hx => ?_⟩
  set A : ℕ → Set (ℕ → 𝒳) := fun n => ⋃ m ≥ n, {ω | ENNReal.ofReal x < Δ m ω}
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    MeasurableSet.biUnion (Set.to_countable _) fun m _ => measurableSet_lt measurable_const (hΔm m)
  have hAanti : Antitone A := fun n k hnk ω hω => by
    simp only [A, Set.mem_iUnion] at hω ⊢
    obtain ⟨m, hm, h⟩ := hω
    exact ⟨m, hnk.trans hm, h⟩
  have hlim := tendsto_measure_iInter_atTop (μ := canonLaw P)
    (fun n => (hAm n).nullMeasurableSet) hAanti ⟨0, measure_ne_top _ _⟩
  have hnull : canonLaw P (⋂ n, A n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hae)
    intro ω hω htend
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hx)))
    have hωN := Set.mem_iInter.1 hω N
    simp only [A, Set.mem_iUnion] at hωN
    obtain ⟨m, hm, hlt⟩ := hωN
    exact absurd (hN m hm) (not_lt.2 hlt.le)
  rw [hnull] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  obtain ⟨f, hf, hlt⟩ := hω
  refine Set.mem_iUnion₂.2 ⟨n, le_rfl, ?_⟩
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).2 hlt).trans_le ?_
  exact (le_iSup₂_of_le f hf le_rfl).trans (hΔ n ω)

/-- **Theorem 2.3.16, "if" direction** (p. 181): let `f ↦ f̃ = φ f` with `f̃ = f` `P`-almost
surely for `f ∈ 𝓕`. If `𝓕̃ = φ '' 𝓕` is weak Glivenko–Cantelli and `sup_f ℙₙ|f − f̃| → 0` in outer
probability, then `𝓕` is weak Glivenko–Cantelli. No separability, (Borel) measurability or
bijectivity is needed. -/
theorem isWeakGlivenkoCantelli_of_image {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f) (hW : IsWeakGlivenkoCantelli P (φ '' 𝓕))
    (hsmall : ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionMeanGap φ n ω f}) atTop (𝓝 0)) :
    IsWeakGlivenkoCantelli P 𝓕 := by
  refine ⟨fun f hf => (integrable_congr (hφ f hf)).1 (hW.1 _ (Set.mem_image_of_mem φ hf)),
    fun x hx => ?_⟩
  refine tendsto_measure_of_subset_union (fun n ω hω => ?_) (hW.2 (x / 2) (by positivity))
    (hsmall (x / 2) (by positivity))
  obtain ⟨f, hf, hlt⟩ := hω
  have hkey := abs_empDev_le_of_integral_eq (P := P) canonSample
    (integral_congr_ae (hφ f hf)).symm n ω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
  have c1 := hcon.1 (φ f) (Set.mem_image_of_mem φ hf)
  have c2 := hcon.2 f hf
  simp only [versionMeanGap, canonSample] at c2 hkey
  linarith

/-- **Theorem 2.3.16, first step of the "only if" direction** (p. 181): if `𝓕` is weak
Glivenko–Cantelli and its version `𝓕̃ = φ '' 𝓕` is pointwise separable relative to `L₁(P)`,
then `𝓕̃` is weak Glivenko–Cantelli. At a sample outside the null sets of the separability,
`(ℙₙ − P) f̃` is a limit of `(ℙₙ − P) g` with `g` in the countable separant, and each such `g`
agrees with a member of `𝓕` at all the observations, almost surely. -/
theorem IsWeakGlivenkoCantelli.image_of_isPointwiseSeparableLp {𝓕 : Set (𝒳 → ℝ)}
    {φ : (𝒳 → ℝ) → (𝒳 → ℝ)} (hW : IsWeakGlivenkoCantelli P 𝓕) (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparableLp P 1 (φ '' 𝓕) 𝓖) :
    IsWeakGlivenkoCantelli P (φ '' 𝓕) := by
  obtain ⟨hint, hconv⟩ := hW
  obtain ⟨h𝓖, h𝓖c, hN⟩ := hsep
  choose N hN0 hNprop using hN
  set ψ := preimageChoice 𝓕 φ
  have hψ : ∀ a ∈ φ '' 𝓕, ψ a ∈ 𝓕 ∧ φ (ψ a) = a := fun a ha => preimageChoice_spec ha
  have : Countable 𝓖 := h𝓖c.to_subtype
  have hint' : ∀ a ∈ φ '' 𝓕, Integrable a P := by
    rintro _ ⟨f, hf, rfl⟩
    exact (integrable_congr (hφ f hf)).2 (hint f hf)
  -- the coordinates where some `ψ s` and `s ∈ 𝓖` differ form a null set
  have hae : ∀ᵐ ω ∂canonLaw P, ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j) := by
    refine ae_all_iff.2 fun s =>
      ae_forall_coord_of_ae (p := fun z => ψ (s : 𝒳 → ℝ) z = (s : 𝒳 → ℝ) z) ?_
    obtain ⟨hψs, hφψs⟩ := hψ s (h𝓖 s.2)
    have := hφ _ hψs
    rw [hφψs] at this
    filter_upwards [this] with z hz using hz.symm
  refine ⟨hint', fun x hx => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv x hx)
    (fun _ => zero_le) fun n => ?_
  set B := {ω : ℕ → 𝒳 | (fun i : Fin n => canonSample i ω) ∈ N n} ∪
    {ω | ¬ ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j)}
  have hB : canonLaw P B = 0 := by
    refine measure_union_null ?_ (ae_iff.1 hae)
    refine le_antisymm ((measure_sample_preimage_le (canonLaw P) canonSample
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) n
      (N n)).trans ?_) zero_le
    rw [map_canonSample P 0, hN0 n]
  refine le_trans (measure_mono (t := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕,
      x < |empDev P canonSample n f ω|} ∪ B) fun ω hω => ?_)
    ((measure_union_le _ B).trans (by rw [hB, add_zero]))
  obtain ⟨a, ha, hlt⟩ := hω
  by_cases hωB : ω ∈ B
  · exact Or.inr hωB
  left
  have hy : (fun i : Fin n => canonSample i ω) ∉ N n := fun h => hωB (Or.inl h)
  have hgood : ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j) := by
    by_contra h; exact hωB (Or.inr h)
  obtain ⟨g, hg𝓖, hgL, hgp⟩ := hNprop n _ hy a ha
  have hgF : ∀ m, g m ∈ φ '' 𝓕 := fun m => h𝓖 (hg𝓖 m)
  have hmean : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, a z ∂P)) :=
    tendsto_integral_of_L1' a (Eventually.of_forall fun m => hint' _ (hgF m)) hgL
  have hconv' : Tendsto (fun m => empDev P canonSample n (g m) ω) atTop
      (𝓝 (empDev P canonSample n a ω)) := by
    unfold empDev
    simp only [Finset.sum_range]
    exact (Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => hgp i)).sub hmean
  have hrepl : ∀ m, empDev P canonSample n (ψ (g m)) ω = empDev P canonSample n (g m) ω :=
    fun m => by
      obtain ⟨hψg, hφψg⟩ := hψ _ (hgF m)
      have hae' : ψ (g m) =ᵐ[P] g m := by
        have := hφ _ hψg
        rw [hφψg] at this
        exact this.symm
      unfold empDev
      rw [integral_congr_ae hae']
      congr 2
      exact Finset.sum_congr rfl fun i _ => hgood ⟨g m, hg𝓖 m⟩ i
  obtain ⟨m, hm⟩ := (((continuous_abs.tendsto _).comp hconv').eventually
    (lt_mem_nhds hlt)).exists
  exact ⟨ψ (g m), (hψ _ (hgF m)).1, by rw [hrepl]; exact hm⟩

/-- **Theorem 2.3.16, second step of the "only if" direction** (p. 181): if `𝓕` and its version
`𝓕̃ = φ '' 𝓕` are both weak Glivenko–Cantelli, then `sup_f ℙₙ|f − f̃| → 0` in outer probability.
First `sup_f |ℙₙ(f − f̃)| → 0`; then the key step of the proof of Theorem 2.3.15 for the class
`{f − f̃}` of almost surely vanishing functions, with the scaling `1/n`. -/
theorem tendsto_measure_lt_versionMeanGap {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f) (hW : IsWeakGlivenkoCantelli P 𝓕)
    (hW' : IsWeakGlivenkoCantelli P (φ '' 𝓕)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionMeanGap φ n ω f}) atTop (𝓝 0) := by
  set 𝓓 := (fun f => f - φ f) '' 𝓕
  have h0 : ∀ d ∈ 𝓓, d =ᵐ[P] 0 := by
    rintro _ ⟨f, hf, rfl⟩
    filter_upwards [hφ f hf] with z hz
    simp [hz]
  have ha : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun n => inv_nonneg.2 n.cast_nonneg
  have hiff := (tendsto_measure_lt_mul_sum_abs_iff h0 ha).1
  have hkey : ∀ f ∈ 𝓕, ∀ (n : ℕ) (ω : ℕ → 𝒳),
      (n : ℝ)⁻¹ * |∑ i ∈ range n, (f - φ f) (ω i)| ≤
        |empDev P canonSample n f ω| + |empDev P canonSample n (φ f) ω| := by
    intro f hf n ω
    have hI : ∫ z, φ f z ∂P = ∫ z, f z ∂P := integral_congr_ae (hφ f hf)
    have h : (n : ℝ)⁻¹ * ∑ i ∈ range n, (f - φ f) (ω i) =
        empDev P canonSample n f ω - empDev P canonSample n (φ f) ω := by
      simp only [empDev, canonSample, hI, Pi.sub_apply, Finset.sum_sub_distrib]
      ring
    rw [← abs_of_nonneg (ha n), ← abs_mul, h]
    exact abs_sub _ _
  have hstart : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => canonLaw P
      {ω | ∃ d ∈ 𝓓, x < (n : ℝ)⁻¹ * |∑ i ∈ range n, d (ω i)|}) atTop (𝓝 0) := by
    intro x hx
    refine tendsto_measure_of_subset_union (fun n ω hω => ?_) (hW.2 (x / 2) (by positivity))
      (hW'.2 (x / 2) (by positivity))
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := hω
    have := hkey f hf n ω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hcon
    have c1 := hcon.1 f hf
    have c2 := hcon.2 (φ f) (Set.mem_image_of_mem φ hf)
    linarith
  intro x hx
  refine (hiff hstart x hx).congr fun n => ?_
  congr 1
  ext ω
  simp only [𝓓, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq, versionMeanGap,
    Pi.sub_apply]

/-- **Theorem 2.3.16** (van der Vaart and Wellner (2023), p. 181): let `𝓕̃ = φ '' 𝓕` be a
pointwise separable version of `𝓕` relative to the `L₁(P)` norm (`φ f = f` `P`-almost surely for
`f ∈ 𝓕`, and `IsPointwiseSeparableLp P 1 𝓕̃ 𝓖`). Then `𝓕` is weak Glivenko–Cantelli if and only
if `𝓕̃` is weak Glivenko–Cantelli and `sup_{f ∈ 𝓕} ℙₙ|f − f̃| → 0` in outer probability.

Deviations: the correspondence `f ↦ f̃` need not be a bijection and the members of `𝓕` and of
`𝓕̃` need not be measurable; each relaxation only removes a hypothesis, so the result is at
least as strong as the book's. The book's integrability of `𝓕` is part of the weak Glivenko–Cantelli
property. Separability relative to any `Lₚ(P)`, `p ≥ 1`, implies the `L₁(P)` form
(`IsPointwiseSeparableLp.of_le`). The existence of such versions (Theorem 2.3.18) is not
formalized; see the module docstring. -/
theorem isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp {𝓕 : Set (𝒳 → ℝ)}
    {φ : (𝒳 → ℝ) → (𝒳 → ℝ)} (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparableLp P 1 (φ '' 𝓕) 𝓖) :
    IsWeakGlivenkoCantelli P 𝓕 ↔ IsWeakGlivenkoCantelli P (φ '' 𝓕) ∧
      ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
        {ω | ∃ f ∈ 𝓕, x < versionMeanGap φ n ω f}) atTop (𝓝 0) := by
  constructor
  · intro hW
    have hW' := hW.image_of_isPointwiseSeparableLp hφ hsep
    exact ⟨hW', tendsto_measure_lt_versionMeanGap hφ hW hW'⟩
  · rintro ⟨hW', hsmall⟩
    exact isWeakGlivenkoCantelli_of_image hφ hW' hsmall

omit [IsProbabilityMeasure P] in
/-- **A class is its own separable version** under pointwise measurability (Example 2.3.4,
p. 174) and an integrable envelope: the countable subclass approximates every member at every
point and, by dominated convergence, in `L₁(P)`, so `𝓕` is pointwise separable relative to
`L₁(P)` with empty exceptional sets. With `φ = id`, Theorem 2.3.16 then applies to `𝓕` itself. -/
theorem IsPointwiseMeasurable.isPointwiseSeparableLp_one {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPointwiseMeasurable 𝓕) {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) : ∃ 𝓖, IsPointwiseSeparableLp P 1 𝓕 𝓖 := by
  obtain ⟨h𝓕m, 𝓖, h𝓖, h𝓖c, happrox⟩ := h
  refine ⟨𝓖, h𝓖, h𝓖c, fun n => ⟨∅, measure_empty, fun y _ f hf => ?_⟩⟩
  obtain ⟨g, hg𝓖, hgp⟩ := happrox f hf
  refine ⟨g, hg𝓖, ?_, fun i => hgp (y i)⟩
  have heq : ∀ m, eLpNorm (g m - f) 1 P = ∫⁻ z, ‖(g m - f) z‖ₑ ∂P := fun m =>
    eLpNorm_one_eq_lintegral_eNorm ((h𝓕m _ (h𝓖 (hg𝓖 m))).sub (h𝓕m f hf)).aestronglyMeasurable
  simp_rw [heq]
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun m z => ‖(g m - f) z‖ₑ) (f := fun _ => 0) (fun z => 2 * ‖F z‖ₑ)
    (fun m => ((h𝓕m _ (h𝓖 (hg𝓖 m))).sub (h𝓕m f hf)).eNorm)
    (fun m => Eventually.of_forall fun z => ?_) ?_ (Eventually.of_forall fun z => ?_)
  · simpa using hlim
  · have h1 : ‖g m z‖ₑ ≤ ‖F z‖ₑ := enorm_le_iff_norm_le.2
      ((hF _ (h𝓖 (hg𝓖 m)) z).trans (le_abs_self _))
    have h2 : ‖f z‖ₑ ≤ ‖F z‖ₑ := enorm_le_iff_norm_le.2 ((hF f hf z).trans (le_abs_self _))
    calc ‖(g m - f) z‖ₑ ≤ ‖g m z‖ₑ + ‖f z‖ₑ := eNorm_sub_le
      _ ≤ ‖F z‖ₑ + ‖F z‖ₑ := add_le_add h1 h2
      _ = 2 * ‖F z‖ₑ := (two_mul _).symm
  · rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hFi.hasFiniteIntegral.ne
  · have : Tendsto (fun m => (g m - f) z) atTop (𝓝 0) := by
      simpa using (hgp z).sub (tendsto_const_nhds (x := f z))
    simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : ℝ)).comp this

/-! ### Illustration -/

/-- **Illustration of Theorem 2.3.16**: if `P{x₀} = 0`, the class `{c 1_{x₀} : c ∈ ℝ}` is weak
Glivenko–Cantelli, through `isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp` with the
pointwise separable version `{0}` (`f̃ = 0`). The supremum `‖ℙₙ − P‖_𝓕` is infinite on the null
event that some observation equals `x₀`. -/
theorem isWeakGlivenkoCantelli_atomlessSpikes {x₀ : 𝒳} (hx₀ : P {x₀} = 0) :
    IsWeakGlivenkoCantelli P (atomlessSpikes x₀) := by
  set φ : (𝒳 → ℝ) → (𝒳 → ℝ) := fun _ => 0
  have hne : ∀ᵐ z ∂P, z ≠ x₀ := ae_iff.2 (by simpa using hx₀)
  have hφ : ∀ f ∈ atomlessSpikes x₀, φ f =ᵐ[P] f := by
    rintro _ ⟨c, rfl⟩
    filter_upwards [hne] with z hz
    simp [φ, Set.indicator_of_notMem (show z ∉ ({x₀} : Set 𝒳) from hz)]
  have himage : φ '' atomlessSpikes x₀ = {0} := (Set.range_nonempty _).image_const 0
  have hsep : IsPointwiseSeparableLp P 1 (φ '' atomlessSpikes x₀) {0} := by
    rw [himage]
    refine ⟨subset_rfl, Set.countable_singleton _, fun n => ⟨∅, measure_empty, ?_⟩⟩
    rintro y - _ rfl
    exact ⟨fun _ => 0, fun _ => rfl, by simp, fun _ => tendsto_const_nhds⟩
  refine (isWeakGlivenkoCantelli_iff_of_isPointwiseSeparableLp hφ hsep).2 ⟨?_, fun x hx => ?_⟩
  · rw [himage]
    refine ⟨fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact integrable_zero _ _ _,
      fun x hx => tendsto_const_nhds.congr fun n => ?_⟩
    have hempty : {ω : ℕ → 𝒳 | ∃ f ∈ ({0} : Set (𝒳 → ℝ)),
        x < |empDev P canonSample n f ω|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨f, hf, hlt⟩ => ?_
      rw [Set.mem_singleton_iff.1 hf] at hlt
      simp [empDev] at hlt
      linarith
    rw [hempty, measure_empty]
  · have hcoord := ae_forall_coord_of_ae (P := P) hne
    refine tendsto_const_nhds.congr fun n => (le_antisymm ?_ zero_le).symm
    refine (measure_mono_null ?_ (ae_iff.1 hcoord)).le
    intro ω hω hgood
    obtain ⟨_, ⟨c, rfl⟩, hlt⟩ := hω
    have h0 : versionMeanGap φ n ω (({x₀} : Set 𝒳).indicator fun _ => c) = 0 := by
      simp only [versionMeanGap, φ, Pi.zero_apply, sub_zero]
      rw [Finset.sum_eq_zero fun i _ => by
        simp [Set.indicator_of_notMem (show ω i ∉ ({x₀} : Set 𝒳) from hgood i)], mul_zero]
    linarith

end EmpiricalProcess
