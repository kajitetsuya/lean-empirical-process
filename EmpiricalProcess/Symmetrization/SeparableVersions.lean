/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Donsker.Reduction

/-!
# Separable versions of the empirical process: Theorem 2.3.15

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.3.3
(pp. 179–183): pointwise separable versions (p. 180), Theorem 2.3.15 (p. 180) and the
argument of its proof (pp. 180–181), which Theorem 2.3.16 (p. 181) reuses.

A class `𝓕̃` of measurable functions is a *version* of `𝓕` if there is a correspondence
`f ↦ f̃` with `f̃ = f` almost surely. Here the correspondence is a map `φ` and `𝓕̃ = φ '' 𝓕`.

## Main results

* `map_piMix_infinitePi`: if `ω, ω'` are independent with law `∏ᵢ μᵢ`, then the sequence that
  takes the coordinates `i` with `p i` from `ω` and the others from `ω'` has law `∏ᵢ μᵢ`.
* `measure_two_mul_lt_sum_abs_le` (**the key step of the proof of Theorem 2.3.15**, pp.
  180–181): for a class `𝓕` of functions each equal to `0` `P`-almost surely,
  `P*(sup_f ∑_{i<n} |f(Xᵢ)| > 2c) ≤ P*(sup_f |∑_{i<n} f(Xᵢ)| > c)`. Consequently
  `a_n ‖∑_{i<n} f(Xᵢ)‖_𝓕 → 0` in outer probability if and only if
  `a_n ‖∑_{i<n} |f(Xᵢ)|‖_𝓕 → 0`, for any scaling `a_n ≥ 0`
  (`tendsto_measure_lt_mul_sum_abs_iff`); `a_n = n^{-1/2}` is the step in Theorem 2.3.15 and
  `a_n = n^{-1}` the step in Theorem 2.3.16.
* `isDonskerL2_image_iff_of_tendsto`: if `sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer probability,
  then `𝓕` satisfies `IsDonskerL2` if and only if `𝓕̃` does (the "if" direction of
  Theorem 2.3.15 and half of the "only if" direction; no separability is needed).
* `tendsto_measure_lt_abs_empProc_sub_of_isDonskerL2`: if `𝓕` satisfies `IsDonskerL2` and `𝓕̃`
  is pointwise separable relative to `L₂(P)` (`IsPointwiseSeparable`), then
  `sup_f |𝔾ₙ(f − f̃)| → 0` in outer probability; `tendsto_measure_lt_versionGap_of_isDonskerL2`:
  under the same hypotheses, `sup_f √n ℙₙ|f − f̃| → 0` in outer probability.
* `isDonskerL2_iff_of_isPointwiseSeparable` (**Theorem 2.3.15**, `L₂(P)` form): for a
  pointwise separable version `𝓕̃`, `𝓕` satisfies `IsDonskerL2` if and only if `𝓕̃` does and
  `sup_f √n ℙₙ|f − f̃| → 0` in outer probability.
* Illustration: `isDonskerL2_atomlessSpikes` — for a point `x₀` with `P{x₀} = 0`, the class
  `{c 1_{x₀} : c ∈ ℝ}` satisfies `IsDonskerL2` through its version `{0}` (transfer lemma), while
  `not_isDonsker_atomlessSpikes` shows it is not `P`-Donsker in the book's sense;
  `tendsto_versionGap_atomlessSpikes` applies `isDonskerL2_iff_of_isPointwiseSeparable`.

## Deviations from the book

* The book states Theorem 2.3.15 for its Donsker property (weak convergence in `ℓ^∞(𝓕)`) and
  derives it from Lemma 2.3.14 on separable versions of general processes. Here the Donsker
  property is the library's `L₂(P)` form `IsDonskerL2` (total boundedness and asymptotic
  equicontinuity, p. 139), and the argument is direct: the triangle inequality for the
  transfer, and, for the "only if" direction, the countable separant of `𝓕̃` at the sample
  (the role of the separable version in Lemma 2.3.14). The correspondence `f ↦ f̃` need not be
  a bijection, and the members need not be (Borel) measurable; the key step needs no
  integrability either.
* The key step is proved on the canonical space `(𝒳^∞, P^∞)` with the book's measurable-kernel
  argument recast: the book removes from the measurable kernel `U` of `{‖ℙₙ‖_𝓕 ≤ ε}` the
  union of the sections with null projections (Fubini). Here, for each `I ⊆ {0, …, n − 1}`, the
  exceptional set is `{ω ∈ U : P^∞(ω' : ω_I ⊕ ω'_{Iᶜ} ∈ U) = 0}`, shown null by the
  invariance of `P^∞` under the mixing map (`map_piMix_infinitePi`). The scaling `1/n` of the
  book is replaced by an arbitrary threshold `c`.

## Not formalized

* Lemma 2.3.14 (separable versions of general processes and weak convergence in `ℓ^∞(𝓕)`), and
  Theorem 2.3.15 for the book's Donsker property `IsDonsker`.
* Theorem 2.3.16 is in `EmpiricalProcess.Symmetrization.SeparableModification`; liftings,
  Problem 2.3.8 and Theorem 2.3.18 are in `EmpiricalProcess.Donsker.Lifting` and
  `EmpiricalProcess.Donsker.SeparableVersion`. The existence of liftings (von Neumann–Maharam)
  and of consistent liftings (Proposition 2.3.17, Talagrand) is not proved; it enters as
  explicit hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace EmpiricalProcess

/-! ### Mixing coordinates of two product sequences -/

section Mix

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The sequence taking the coordinates `i` with `p i` from `x` and the others from `y`. -/
def piMix (p : ι → Prop) [DecidablePred p] (x y : (i : ι) → X i) : (i : ι) → X i :=
  fun i => if p i then x i else y i

omit [∀ i, MeasurableSpace (X i)] in
theorem piMix_piMix (p : ι → Prop) [DecidablePred p] (x y z : (i : ι) → X i) :
    piMix p (piMix p x y) z = piMix p x z := by
  funext i
  by_cases hi : p i <;> simp [piMix, hi]

theorem measurable_piMix (p : ι → Prop) [DecidablePred p] :
    Measurable fun q : ((i : ι) → X i) × ((i : ι) → X i) => piMix p q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : p i
  · simp only [piMix, hi, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [piMix, hi, ite_false]; exact (measurable_pi_apply i).comp measurable_snd

/-- **Mixing preserves the product law**: for independent `ω, ω'` with law `∏ᵢ μᵢ`, the
sequence `piMix p ω ω'` has law `∏ᵢ μᵢ` (the library's device for the Fubini step in the proof
of Theorem 2.3.15, p. 180). -/
theorem map_piMix_infinitePi (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map
      (fun q => piMix p q.1 q.2) = Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply (measurable_piMix p) (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  have hpre : (fun q : ((i : ι) → X i) × ((i : ι) → X i) => piMix p q.1 q.2) ⁻¹'
      Set.pi (s : Set ι) t =
      Set.pi ((s.filter p : Finset ι) : Set ι) t ×ˢ
        Set.pi ((s.filter fun i => ¬ p i : Finset ι) : Set ι) t := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Finset.mem_filter, piMix]
    constructor
    · intro h
      exact ⟨fun i ⟨hi, hp⟩ => by simpa [hp] using h i hi,
        fun i ⟨hi, hp⟩ => by simpa [hp] using h i hi⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hp : p i
      · simpa [hp] using h1 i ⟨hi, hp⟩
      · simpa [hp] using h2 i ⟨hi, hp⟩
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi μ (fun i hi => ht i (Finset.mem_filter.mp hi).1),
    Measure.infinitePi_pi μ (fun i hi => ht i (Finset.mem_filter.mp hi).1), Finset.prod_filter_mul_prod_filter_not]

end Mix

/-! ### The key step of Theorem 2.3.15 -/

section KeyStep

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `∑_{i<n} |aᵢ| ≤ 2c` when every partial sum `∑_{i ∈ I} aᵢ`, `I ⊆ {0, …, n − 1}`, is at most
`c` in absolute value (split by the sign of `aᵢ`). -/
theorem sum_abs_le_two_mul_of_forall_subset {n : ℕ} {a : ℕ → ℝ} {c : ℝ}
    (h : ∀ I ⊆ range n, |∑ i ∈ I, a i| ≤ c) : ∑ i ∈ range n, |a i| ≤ 2 * c := by
  classical
  have h1 := h ((range n).filter fun i => 0 ≤ a i) (filter_subset _ _)
  have h2 := h ((range n).filter fun i => ¬ 0 ≤ a i) (filter_subset _ _)
  rw [← sum_filter_add_sum_filter_not (range n) (fun i => 0 ≤ a i)]
  have e1 : ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), |a i| =
      ∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.1 hi).2
  have e2 : ∑ i ∈ (range n).filter (fun i => ¬ 0 ≤ a i), |a i| =
      -∑ i ∈ (range n).filter (fun i => ¬ 0 ≤ a i), a i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_neg (not_le.1 (mem_filter.1 hi).2)
  rw [e1, e2]
  linarith [le_abs_self (∑ i ∈ (range n).filter (fun i => 0 ≤ a i), a i),
    neg_le_abs (∑ i ∈ (range n).filter (fun i => ¬ 0 ≤ a i), a i)]

/-- **The key step in the proof of Theorem 2.3.15** (van der Vaart and Wellner (2023),
pp. 180–181): for a class `𝓕` of functions each equal to `0` `P`-almost surely (no
measurability is needed), every `n` and `c`,
`P*(sup_{f ∈ 𝓕} ∑_{i<n} |f(Xᵢ)| > 2c) ≤ P*(sup_{f ∈ 𝓕} |∑_{i<n} f(Xᵢ)| > c)`, on the canonical
space (outer measures). The book's threshold is `nε` (`‖ℙₙ‖`); its measurable kernel `U` is
here the complement of a measurable hull of the right-hand event. -/
theorem measure_two_mul_lt_sum_abs_le {𝓕 : Set (𝒳 → ℝ)} (h0 : ∀ f ∈ 𝓕, f =ᵐ[P] 0) (n : ℕ)
    (c : ℝ) :
    canonLaw P {ω | ∃ f ∈ 𝓕, 2 * c < ∑ i ∈ range n, |f (ω i)|} ≤
      canonLaw P {ω | ∃ f ∈ 𝓕, c < |∑ i ∈ range n, f (ω i)|} := by
  classical
  set ν := canonLaw P with hν
  set A := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, c < |∑ i ∈ range n, f (ω i)|}
  set M := toMeasurable ν A
  set U := Mᶜ
  have hU : MeasurableSet U := (measurableSet_toMeasurable ν A).compl
  have hUA : ∀ ω ∈ U, ∀ f ∈ 𝓕, |∑ i ∈ range n, f (ω i)| ≤ c := fun ω hω f hf => by
    by_contra hlt
    exact hω (subset_toMeasurable ν A ⟨f, hf, not_le.1 hlt⟩)
  -- the sections
  set S : Finset ℕ → Set ((ℕ → 𝒳) × (ℕ → 𝒳)) := fun I =>
    (fun q => piMix (· ∈ I) q.1 q.2) ⁻¹' U
  have hS : ∀ I, MeasurableSet (S I) := fun I => measurable_piMix _ hU
  set g : Finset ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun I ω => ν (Prod.mk ω ⁻¹' S I)
  have hg : ∀ I, Measurable (g I) := fun I => measurable_measure_prodMk_left (hS I)
  have hgmix : ∀ I ω ω', g I (piMix (· ∈ I) ω ω') = g I ω := fun I ω ω' => by
    simp only [g, S, Set.preimage, Set.mem_ofPred_eq, piMix_piMix]
  set V : Finset ℕ → Set (ℕ → 𝒳) := fun I => U ∩ {ω | g I ω = 0}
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
  -- off the exceptional sets, all partial sums are bounded
  have hgood : ∀ ω, ω ∉ M → (∀ I ∈ (range n).powerset, ω ∉ V I) →
      ∀ f ∈ 𝓕, ∑ i ∈ range n, |f (ω i)| ≤ 2 * c := by
    intro ω hωM hωV f hf
    refine sum_abs_le_two_mul_of_forall_subset fun I hI => ?_
    have hgI : g I ω ≠ 0 := fun h => hωV I (mem_powerset.2 hI) ⟨hωM, h⟩
    have hae : ∀ᵐ ω' ∂ν, ∀ j : ℕ, f (ω' j) = 0 := by
      refine ae_all_iff.2 fun j => ?_
      have hmapj : ν.map (fun ω' : ℕ → 𝒳 => ω' j) = P := map_canonSample P j
      have h0' : ∀ᵐ x ∂(ν.map fun ω' : ℕ → 𝒳 => ω' j), f x = 0 := by
        rw [hmapj]; exact h0 f hf
      exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h0'
    obtain ⟨ω', hω'S, hω'0⟩ : ∃ ω' ∈ Prod.mk ω ⁻¹' S I, ∀ j : ℕ, f (ω' j) = 0 := by
      by_contra hcon
      push Not at hcon
      refine hgI (measure_mono_null (fun ω' hω' => ?_) (ae_iff.1 hae))
      obtain ⟨j, hj⟩ := hcon ω' hω'
      exact fun h => hj (h j)
    have hb := hUA _ hω'S f hf
    have hsum : ∑ i ∈ range n, f (piMix (· ∈ I) ω ω' i) = ∑ i ∈ I, f (ω i) := by
      rw [← sum_subset hI (fun i _ hi => by simp [piMix, hi, hω'0 i])]
      exact sum_congr rfl fun i hi => by simp [piMix, hi]
    rwa [hsum] at hb
  calc ν {ω | ∃ f ∈ 𝓕, 2 * c < ∑ i ∈ range n, |f (ω i)|}
      ≤ ν (M ∪ ⋃ I ∈ (range n).powerset, V I) := by
        refine measure_mono fun ω ⟨f, hf, hlt⟩ => ?_
        by_contra hω
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
        exact absurd (hgood ω hω.1 (fun I hI => hω.2 I hI) f hf) (not_le.2 hlt)
    _ ≤ ν M + ν (⋃ I ∈ (range n).powerset, V I) := measure_union_le _ _
    _ = ν A := by
        have hnull : ν (⋃ I ∈ (range n).powerset, V I) = 0 :=
          le_antisymm ((measure_biUnion_finset_le _ _).trans (by simp [hV])) zero_le
        rw [hnull, add_zero, measure_toMeasurable]

/-- **Theorem 2.3.15, key step, in convergence form** (pp. 180–181; the same step in the proof
of Theorem 2.3.16, p. 181): for a class of functions each equal to `0` `P`-almost surely and any
scaling `a_n ≥ 0`, `a_n sup_f |∑_{i<n} f(Xᵢ)| → 0` in outer probability if and only if
`a_n sup_f ∑_{i<n} |f(Xᵢ)| → 0` in outer probability. The book's cases are `a_n = n^{-1/2}`
(Theorem 2.3.15) and `a_n = n^{-1}` (Theorem 2.3.16). -/
theorem tendsto_measure_lt_mul_sum_abs_iff {𝓕 : Set (𝒳 → ℝ)} (h0 : ∀ f ∈ 𝓕, f =ᵐ[P] 0)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    (∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < a n * |∑ i ∈ range n, f (ω i)|}) atTop (𝓝 0)) ↔
    (∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < a n * ∑ i ∈ range n, |f (ω i)|}) atTop (𝓝 0)) := by
  constructor
  · intro h x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (x / 2) (by positivity)) (fun _ => zero_le) fun n => ?_
    rcases (ha n).eq_or_lt with han | han
    · have hempty : {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, x < a n * ∑ i ∈ range n, |f (ω i)|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨f, -, hlt⟩ := hω
        rw [← han, zero_mul] at hlt
        exact absurd hlt (not_lt.2 hx.le)
      rw [hempty, measure_empty]
      exact zero_le
    have key := measure_two_mul_lt_sum_abs_le h0 n (x / 2 / a n)
    calc canonLaw P {ω | ∃ f ∈ 𝓕, x < a n * ∑ i ∈ range n, |f (ω i)|}
        ≤ canonLaw P {ω | ∃ f ∈ 𝓕, 2 * (x / 2 / a n) < ∑ i ∈ range n, |f (ω i)|} := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨f, hf, hlt⟩ := hω
          refine ⟨f, hf, ?_⟩
          rw [show 2 * (x / 2 / a n) = x / a n by ring, div_lt_iff₀ han]
          linarith
      _ ≤ _ := key
      _ ≤ canonLaw P {ω | ∃ f ∈ 𝓕, x / 2 < a n * |∑ i ∈ range n, f (ω i)|} := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨f, hf, hlt⟩ := hω
          refine ⟨f, hf, ?_⟩
          rwa [div_lt_iff₀ han, mul_comm] at hlt
  · intro h x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h x hx)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    obtain ⟨f, hf, hlt⟩ := hω
    exact ⟨f, hf, hlt.trans_le (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (ha n))⟩

end KeyStep

/-! ### Theorem 2.3.15 in the `L₂(P)` form -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- `|𝔾ₙ u| ≤ |𝔾ₙ v| + n^{-1/2} ∑ᵢ |u(yᵢ) − v(yᵢ)|` when `Pu = Pv`. -/
theorem abs_empProc_le_of_integral_eq {u v : 𝒳 → ℝ} (huv : ∫ z, u z ∂P = ∫ z, v z ∂P)
    {n : ℕ} (y : Fin n → 𝒳) :
    |empProc P u y| ≤ |empProc P v y| + (√(n : ℝ))⁻¹ * ∑ i, |u (y i) - v (y i)| := by
  have h : empProc P u y = empProc P v y + (√(n : ℝ))⁻¹ * ∑ i, (u (y i) - v (y i)) := by
    simp only [empProc, huv]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- **Transfer of asymptotic equicontinuity** (the library's step behind Theorem 2.3.15): if
every pair `a, b ∈ 𝓑` is matched by a pair `f, g ∈ 𝓐` at the same `L₂(P)` distance with
`|𝔾ₙ(a − b)| ≤ |𝔾ₙ(f − g)| + Eₙ(h) + Eₙ(k)` for some `h, k ∈ 𝓒`, and `sup_{h ∈ 𝓒} Eₙ(h) → 0`
in outer probability, then asymptotic `L₂(P)`-equicontinuity passes from `𝓐` to `𝓑`. -/
theorem asymptoticEquicontinuity_of_match {𝓐 𝓑 𝓒 : Set (𝒳 → ℝ)} {E : ℕ → (ℕ → 𝒳) → (𝒳 → ℝ) → ℝ}
    (hE : ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P {ω | ∃ h ∈ 𝓒, x < E n ω h}) atTop
      (𝓝 0))
    (hmatch : ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, ∃ f ∈ 𝓐, ∃ g ∈ 𝓐, ∃ h ∈ 𝓒, ∃ k ∈ 𝓒,
      eLpNorm (f - g) 2 P = eLpNorm (a - b) 2 P ∧ ∀ n (ω : ℕ → 𝒳),
        |empProc P (a - b) (fun i : Fin n => canonSample i ω)| ≤
          |empProc P (f - g) (fun i : Fin n => canonSample i ω)| + E n ω h + E n ω k)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ f ∈ 𝓐, ∃ g ∈ 𝓐, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ≤ η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      canonLaw P {ω | ∃ a ∈ 𝓑, ∃ b ∈ 𝓑, eLpNorm (a - b) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (a - b) (fun i : Fin n => canonSample i ω)|} ≤ η := by
  intro x hx η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hev⟩ := haec (x / 2) (by positivity) (η / 2) hη2
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, (ENNReal.tendsto_nhds_zero.1 (hE (x / 4) (by positivity))) _ hη2]
    with n h1 h2
  calc canonLaw P {ω | ∃ a ∈ 𝓑, ∃ b ∈ 𝓑, eLpNorm (a - b) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (a - b) (fun i : Fin n => canonSample i ω)|}
      ≤ canonLaw P ({ω | ∃ f ∈ 𝓐, ∃ g ∈ 𝓐, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
          x / 2 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ∪
          {ω | ∃ h ∈ 𝓒, x / 4 < E n ω h}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨a, ha, b, hb, hab, hlt⟩ := hω
        obtain ⟨f, hf, g, hg, h, hh, k, hk, hfg, hle⟩ := hmatch a ha b hb
        have hle' := hle n ω
        by_cases hc : x / 2 < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|
        · exact Or.inl ⟨f, hf, g, hg, hfg ▸ hab, hc⟩
        · refine Or.inr ?_
          by_cases hh' : x / 4 < E n ω h
          · exact ⟨h, hh, hh'⟩
          · refine ⟨k, hk, ?_⟩
            push Not at hc hh'
            linarith
    _ ≤ _ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add h1 h2
    _ = η := ENNReal.add_halves η

/-- A choice of preimage under `φ` for members of `φ '' 𝓕`. -/
noncomputable def preimageChoice (𝓕 : Set (𝒳 → ℝ)) (φ : (𝒳 → ℝ) → (𝒳 → ℝ)) (a : 𝒳 → ℝ) :
    𝒳 → ℝ :=
  open Classical in if h : a ∈ φ '' 𝓕 then h.choose else a

omit [MeasurableSpace 𝒳] in
theorem preimageChoice_spec {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)} {a : 𝒳 → ℝ}
    (ha : a ∈ φ '' 𝓕) : preimageChoice 𝓕 φ a ∈ 𝓕 ∧ φ (preimageChoice 𝓕 φ a) = a := by
  simp only [preimageChoice, dite_eq_left ha]
  exact ha.choose_spec

/-- The discrepancy `√n ℙₙ|f − f̃| = n^{-1/2} ∑_{i<n} |f(Xᵢ) − f̃(Xᵢ)|` on the canonical
space, for the version `f̃ = φ f`. -/
noncomputable def versionGap (φ : (𝒳 → ℝ) → (𝒳 → ℝ)) (n : ℕ) (ω : ℕ → 𝒳) (f : 𝒳 → ℝ) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i : Fin n, |f (canonSample i ω) - φ f (canonSample i ω)|

/-- **Theorem 2.3.15, transfer part** (van der Vaart and Wellner (2023), p. 180), `L₂(P)`
form: let `f ↦ f̃ = φ f` with `f̃ = f` `P`-almost surely for `f ∈ 𝓕`. If
`sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer probability, then `𝓕̃ = φ '' 𝓕` satisfies
`IsDonskerL2` if and only if `𝓕` does. No separability, (Borel) measurability or bijectivity
is needed. -/
theorem isDonskerL2_image_iff_of_tendsto {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f)
    (hsmall : ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionGap φ n ω f}) atTop (𝓝 0)) :
    IsDonskerL2 P (φ '' 𝓕) ↔ IsDonskerL2 P 𝓕 := by
  set ψ := preimageChoice 𝓕 φ
  have hψ : ∀ a ∈ φ '' 𝓕, ψ a ∈ 𝓕 ∧ φ (ψ a) = a := fun a ha => preimageChoice_spec ha
  have hdist : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, eLpNorm (φ f - φ g) 2 P = eLpNorm (f - g) 2 P :=
    fun f hf g hg => eLpNorm_congr_ae ((hφ f hf).sub (hφ g hg))
  have hint : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, ∫ z, (φ f - φ g) z ∂P = ∫ z, (f - g) z ∂P :=
    fun f hf g hg => integral_congr_ae ((hφ f hf).sub (hφ g hg))
  have hpt : ∀ f g : 𝒳 → ℝ, ∀ z,
      |(φ f - φ g) z - (f - g) z| ≤ |f z - φ f z| + |g z - φ g z| := fun f g z => by
    simp only [Pi.sub_apply]
    calc |φ f z - φ g z - (f z - g z)| = |(g z - φ g z) - (f z - φ f z)| := by ring_nf
      _ ≤ |g z - φ g z| + |f z - φ f z| := abs_sub _ _
      _ = _ := add_comm _ _
  have hsum : ∀ (f g : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳),
      (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        |(φ f - φ g) (canonSample i ω) - (f - g) (canonSample i ω)| ≤
        versionGap φ n ω f + versionGap φ n ω g := fun f g n ω => by
    simp only [versionGap, ← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpt f g _)
      (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hsum' : ∀ (f g : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳),
      (√(n : ℝ))⁻¹ * ∑ i : Fin n,
        |(f - g) (canonSample i ω) - (φ f - φ g) (canonSample i ω)| ≤
        versionGap φ n ω f + versionGap φ n ω g := fun f g n ω => by
    refine le_trans (le_of_eq ?_) (hsum f g n ω)
    exact congrArg _ (sum_congr rfl fun i _ => abs_sub_comm _ _)
  constructor
  · rintro ⟨h2, hnet, haec⟩
    refine ⟨fun f hf => (memLp_congr_ae (hφ f hf)).1 (h2 _ (Set.mem_image_of_mem φ hf)),
      fun ε hε => ?_, ?_⟩
    · classical
      obtain ⟨S, hS, hSnet⟩ := hnet ε hε
      refine ⟨S.image ψ, fun a ha => ?_, fun f hf => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
        exact (hψ b (hS hb)).1
      · obtain ⟨b, hb, hfb⟩ := hSnet (φ f) (Set.mem_image_of_mem φ hf)
        refine ⟨ψ b, Finset.mem_image_of_mem ψ hb, ?_⟩
        obtain ⟨hψb, hφψb⟩ := hψ b (hS hb)
        rw [← hdist f hf _ hψb, hφψb]
        exact hfb
    · refine asymptoticEquicontinuity_of_match (𝓒 := 𝓕)
        (E := fun n ω h => versionGap φ n ω h) hsmall ?_ haec
      intro a ha b hb
      refine ⟨φ a, Set.mem_image_of_mem φ ha, φ b, Set.mem_image_of_mem φ hb, a, ha, b, hb,
        hdist a ha b hb, fun n ω => ?_⟩
      have h1 := abs_empProc_le_of_integral_eq (hint a ha b hb).symm
        (fun i : Fin n => canonSample i ω)
      have h2 := hsum' a b n ω
      linarith
  · rintro ⟨h2, hnet, haec⟩
    refine ⟨fun a ha => ?_, fun ε hε => ?_, ?_⟩
    · obtain ⟨f, hf, rfl⟩ := ha
      exact (memLp_congr_ae (hφ f hf)).2 (h2 f hf)
    · classical
      obtain ⟨S, hS, hSnet⟩ := hnet ε hε
      refine ⟨S.image φ, fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
        exact Set.mem_image_of_mem φ (hS hb)
      · obtain ⟨f, hf, rfl⟩ := ha
        obtain ⟨b, hb, hfb⟩ := hSnet f hf
        exact ⟨φ b, Finset.mem_image_of_mem φ hb, (hdist f hf b (hS hb)).symm ▸ hfb⟩
    · refine asymptoticEquicontinuity_of_match (𝓒 := 𝓕)
        (E := fun n ω h => versionGap φ n ω h) hsmall ?_ haec
      intro a ha b hb
      obtain ⟨hfa, hφa⟩ := hψ a ha
      obtain ⟨hfb, hφb⟩ := hψ b hb
      refine ⟨ψ a, hfa, ψ b, hfb, ψ a, hfa, ψ b, hfb, ?_, fun n ω => ?_⟩
      · rw [← hdist _ hfa _ hfb, hφa, hφb]
      · have h1 := abs_empProc_le_of_integral_eq (hint _ hfa _ hfb)
          (fun i : Fin n => canonSample i ω)
        have h2 := hsum (ψ a) (ψ b) n ω
        rw [hφa, hφb] at h1 h2
        linarith

/-- A property holding `P`-almost surely holds at every coordinate of the canonical sequence,
`P^∞`-almost surely. -/
theorem ae_forall_coord_of_ae {p : 𝒳 → Prop} (h : ∀ᵐ x ∂P, p x) :
    ∀ᵐ ω ∂canonLaw P, ∀ j : ℕ, p (ω j) := by
  refine ae_all_iff.2 fun j => ?_
  have h' : ∀ᵐ x ∂((canonLaw P).map fun ω : ℕ → 𝒳 => ω j), p x := by
    rw [show ((canonLaw P).map fun ω : ℕ → 𝒳 => ω j) = P from map_canonSample P j]
    exact h
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h'

/-- **The separable version has the smaller modulus** (§2.3.3, p. 179, and the proof of
Theorem 2.3.15, p. 180), in the form used here: if `𝓕` satisfies `IsDonskerL2` and its version
`𝓕̃ = φ '' 𝓕` is pointwise separable relative to `L₂(P)`, then
`sup_{f ∈ 𝓕} |𝔾ₙ(f − f̃)| → 0` in outer probability. At a sample outside the null sets of the
separability, each `𝔾ₙ(f − f̃)` is a limit of `𝔾ₙ(f − g)` with `g ∈ 𝓕` arbitrarily
`L₂(P)`-close to `f`. -/
theorem tendsto_measure_lt_abs_empProc_sub_of_isDonskerL2 {𝓕 : Set (𝒳 → ℝ)}
    {φ : (𝒳 → ℝ) → (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕) (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (φ '' 𝓕) 𝓖) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => canonLaw P {ω | ∃ f ∈ 𝓕,
      x < |empProc P (f - φ f) (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 0) := by
  obtain ⟨h2, -, haec⟩ := hD
  obtain ⟨h𝓖, h𝓖c, hN⟩ := hsep
  choose N hN0 hNprop using hN
  set ψ := preimageChoice 𝓕 φ
  have hψ : ∀ a ∈ φ '' 𝓕, ψ a ∈ 𝓕 ∧ φ (ψ a) = a := fun a ha => preimageChoice_spec ha
  have : Countable 𝓖 := h𝓖c.to_subtype
  -- the coordinates where some `ψ s` and `s ∈ 𝓖` differ form a null set
  have hae : ∀ᵐ ω ∂canonLaw P, ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j) := by
    refine ae_all_iff.2 fun s =>
      ae_forall_coord_of_ae (p := fun z => ψ (s : 𝒳 → ℝ) z = (s : 𝒳 → ℝ) z) ?_
    obtain ⟨hψs, hφψs⟩ := hψ s (h𝓖 s.2)
    have := hφ _ hψs
    rw [hφψs] at this
    filter_upwards [this] with z hz using hz.symm
  have hmem2 : ∀ a ∈ φ '' 𝓕, MemLp a 2 P := by
    rintro _ ⟨f, hf, rfl⟩
    exact (memLp_congr_ae (hφ f hf)).2 (h2 f hf)
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, hev⟩ := haec x hx η hη
  filter_upwards [hev] with n hn
  set B := {ω : ℕ → 𝒳 | (fun i : Fin n => canonSample i ω) ∈ N n} ∪
    {ω | ¬ ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j)}
  have hB : canonLaw P B = 0 := by
    refine measure_union_null ?_ (ae_iff.1 hae)
    refine le_antisymm ((measure_sample_preimage_le (canonLaw P) canonSample
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P) n
      (N n)).trans ?_) zero_le
    rw [map_canonSample P 0, hN0 n]
  refine le_trans (measure_mono (t := {ω : ℕ → 𝒳 | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕,
      eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} ∪ B) fun ω hω => ?_)
    ((measure_union_le _ B).trans (by rw [hB, add_zero]; exact hn))
  obtain ⟨f, hf, hlt⟩ := hω
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  have hy : (fun i : Fin n => canonSample i ω) ∉ N n := fun h => hcon2 (Or.inl h)
  have hgood : ∀ s : 𝓖, ∀ j : ℕ, ψ s (ω j) = (s : 𝒳 → ℝ) (ω j) := by
    by_contra h; exact hcon2 (Or.inr h)
  obtain ⟨g, hg𝓖, hgL, hgp⟩ := hNprop n _ hy (φ f) (Set.mem_image_of_mem φ hf)
  have hgF : ∀ m, g m ∈ φ '' 𝓕 := fun m => h𝓖 (hg𝓖 m)
  have hφf2 : MemLp (φ f) 2 P := hmem2 _ (Set.mem_image_of_mem φ hf)
  -- `𝔾ₙ(f − g m) → 𝔾ₙ(f − φ f)` at the sample
  have hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, φ f z ∂P)) :=
    tendsto_integral_of_eLpNorm_two (fun m => hmem2 _ (hgF m)) hφf2 hgL
  have hf1 : Integrable f P := (h2 f hf).integrable one_le_two
  have hconv : Tendsto (fun m => empProc P (f - g m) (fun i : Fin n => canonSample i ω)) atTop
      (𝓝 (empProc P (f - φ f) (fun i : Fin n => canonSample i ω))) := by
    simp only [empProc, Pi.sub_apply]
    rw [integral_sub hf1 (hφf2.integrable one_le_two)]
    have heq : ∀ m, ∫ z, (f z - g m z) ∂P = ∫ z, f z ∂P - ∫ z, g m z ∂P := fun m =>
      integral_sub hf1 ((hmem2 _ (hgF m)).integrable one_le_two)
    simp_rw [heq]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
    exact (tendsto_const_nhds.sub (hgp i)).sub (tendsto_const_nhds.sub hint)
  -- replace `g m` by its preimage `ψ (g m) ∈ 𝓕`
  have hrepl : ∀ m, empProc P (f - ψ (g m)) (fun i : Fin n => canonSample i ω) =
      empProc P (f - g m) (fun i : Fin n => canonSample i ω) := fun m => by
    obtain ⟨hψg, hφψg⟩ := hψ _ (hgF m)
    have hae' : f - ψ (g m) =ᵐ[P] f - g m := by
      have := hφ _ hψg
      rw [hφψg] at this
      exact (EventuallyEq.refl _ f).sub this.symm
    have hI : ∫ z, (f - ψ (g m)) z ∂P = ∫ z, (f - g m) z ∂P := integral_congr_ae hae'
    unfold empProc
    rw [hI]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, canonSample]
    rw [hgood ⟨g m, hg𝓖 m⟩ (i : ℕ)]
  have hdist : ∀ m, eLpNorm (f - ψ (g m)) 2 P = eLpNorm (g m - φ f) 2 P := fun m => by
    obtain ⟨hψg, hφψg⟩ := hψ _ (hgF m)
    have := hφ _ hψg
    rw [hφψg] at this
    rw [eLpNorm_sub_comm]
    exact eLpNorm_congr_ae (this.symm.sub (hφ f hf).symm)
  have hev1 : ∀ᶠ m in atTop, eLpNorm (f - ψ (g m)) 2 P < ENNReal.ofReal δ := by
    simp_rw [hdist]
    exact hgL.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  have hev2 : ∀ᶠ m in atTop, x < |empProc P (f - ψ (g m)) (fun i : Fin n => canonSample i ω)| :=
    by
    simp_rw [hrepl]
    exact (continuous_abs.tendsto _ |>.comp hconv).eventually (lt_mem_nhds hlt)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  exact hcon1 ⟨f, hf, ψ (g m), (hψ _ (hgF m)).1, hm1, hm2⟩

/-- **Theorem 2.3.15, "only if" step** (pp. 180–181): if `𝓕` satisfies `IsDonskerL2` and
`𝓕̃ = φ '' 𝓕` is a pointwise separable version relative to `L₂(P)`, then
`sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer probability. -/
theorem tendsto_measure_lt_versionGap_of_isDonskerL2 {𝓕 : Set (𝒳 → ℝ)}
    {φ : (𝒳 → ℝ) → (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕) (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f)
    {𝓖 : Set (𝒳 → ℝ)} (hsep : IsPointwiseSeparable P (φ '' 𝓕) 𝓖) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionGap φ n ω f}) atTop (𝓝 0) := by
  set 𝓓 := (fun f => f - φ f) '' 𝓕
  have h0 : ∀ d ∈ 𝓓, d =ᵐ[P] 0 := by
    rintro _ ⟨f, hf, rfl⟩
    filter_upwards [hφ f hf] with z hz
    simp [hz]
  have ha : ∀ n : ℕ, 0 ≤ (√(n : ℝ))⁻¹ := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hiff := (tendsto_measure_lt_mul_sum_abs_iff h0 ha).1
  -- the empirical process of `f − φ f` is the normalized sum
  have hemp : ∀ f ∈ 𝓕, ∀ (n : ℕ) (ω : ℕ → 𝒳),
      |empProc P (f - φ f) (fun i : Fin n => canonSample i ω)| =
        (√(n : ℝ))⁻¹ * |∑ i ∈ range n, (f - φ f) (ω i)| := fun f hf n ω => by
    have hz : ∫ z, (f - φ f) z ∂P = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hφ f hf] with z hz; simp [hz])
    simp only [empProc, hz, sub_zero, abs_mul, abs_of_nonneg (ha n)]
    congr 2
    exact Fin.sum_univ_eq_sum_range (fun i => (f - φ f) (ω i)) n
  have hstart : ∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => canonLaw P
      {ω | ∃ d ∈ 𝓓, x < (√(n : ℝ))⁻¹ * |∑ i ∈ range n, d (ω i)|}) atTop (𝓝 0) := by
    intro x hx
    refine (tendsto_measure_lt_abs_empProc_sub_of_isDonskerL2 hD hφ hsep hx).congr fun n => ?_
    congr 1
    ext ω
    simp only [𝓓, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq]
    exact exists_congr fun f => and_congr_right fun hf => by rw [hemp f hf]
  intro x hx
  refine (hiff hstart x hx).congr fun n => ?_
  congr 1
  ext ω
  have hs : ∀ f : 𝒳 → ℝ, ∑ i : Fin n, |f (canonSample i ω) - φ f (canonSample i ω)| =
      ∑ i ∈ range n, |(f - φ f) (ω i)| := fun f =>
    Fin.sum_univ_eq_sum_range (fun i => |(f - φ f) (ω i)|) n
  simp only [𝓓, Set.mem_image, exists_exists_and_eq_and, Set.mem_ofPred_eq, versionGap, hs]

/-- **Theorem 2.3.15** (van der Vaart and Wellner (2023), p. 180), `L₂(P)` form: let
`𝓕̃ = φ '' 𝓕` be a pointwise separable version of `𝓕` relative to the `L₂(P)` norm
(`φ f = f` `P`-almost surely for `f ∈ 𝓕`, and `IsPointwiseSeparable P 𝓕̃ 𝓖`). Then `𝓕`
satisfies `IsDonskerL2` if and only if `𝓕̃` does and `sup_{f ∈ 𝓕} √n ℙₙ|f − f̃| → 0` in outer
probability.

Deviations: the Donsker property is the library's `IsDonskerL2` (the book's is weak convergence
in `ℓ^∞(𝓕)`); the correspondence `f ↦ f̃` need not be a bijection; the members of `𝓕` need not
be (Borel) measurable. The book's square-integrability of `𝓕` is part of `IsDonskerL2`. -/
theorem isDonskerL2_iff_of_isPointwiseSeparable {𝓕 : Set (𝒳 → ℝ)} {φ : (𝒳 → ℝ) → (𝒳 → ℝ)}
    (hφ : ∀ f ∈ 𝓕, φ f =ᵐ[P] f) {𝓖 : Set (𝒳 → ℝ)}
    (hsep : IsPointwiseSeparable P (φ '' 𝓕) 𝓖) :
    IsDonskerL2 P 𝓕 ↔ IsDonskerL2 P (φ '' 𝓕) ∧ ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ 𝓕, x < versionGap φ n ω f}) atTop (𝓝 0) := by
  constructor
  · intro hD
    have hsmall := tendsto_measure_lt_versionGap_of_isDonskerL2 hD hφ hsep
    exact ⟨(isDonskerL2_image_iff_of_tendsto hφ hsmall).2 hD, hsmall⟩
  · rintro ⟨hD, hsmall⟩
    exact (isDonskerL2_image_iff_of_tendsto hφ hsmall).1 hD

/-! ### Illustration -/

/-- The class `{c 1_{x₀} : c ∈ ℝ}` at a point with `P{x₀} = 0`. -/
noncomputable def atomlessSpikes (x₀ : 𝒳) : Set (𝒳 → ℝ) :=
  Set.range fun c : ℝ => ({x₀} : Set 𝒳).indicator fun _ => c

/-- **An illustration of the transfer lemma** (`isDonskerL2_image_iff_of_tendsto`, the transfer
part of Theorem 2.3.15): if `P{x₀} = 0`, the
class `{c 1_{x₀} : c ∈ ℝ}` satisfies `IsDonskerL2`, through its version `{0}` (`f̃ = 0`); the
gap `sup_c √n ℙₙ|c 1_{x₀}|` vanishes unless some observation equals `x₀`, a null event. The class
is not `P`-Donsker in the book's sense (`not_isDonsker_atomlessSpikes`). -/
theorem isDonskerL2_atomlessSpikes {x₀ : 𝒳} (hx₀ : P {x₀} = 0) :
    IsDonskerL2 P (atomlessSpikes x₀) := by
  set φ : (𝒳 → ℝ) → (𝒳 → ℝ) := fun _ => 0
  have hae : ∀ c : ℝ, ({x₀} : Set 𝒳).indicator (fun _ => c) =ᵐ[P] 0 := fun c => by
    refine (ae_iff.2 ?_ : ∀ᵐ z ∂P, z ≠ x₀).mono fun z hz => ?_
    · simpa using hx₀
    · simp [Set.indicator_of_notMem (show z ∉ ({x₀} : Set 𝒳) from hz)]
  have hφ : ∀ f ∈ atomlessSpikes x₀, φ f =ᵐ[P] f := by
    rintro _ ⟨c, rfl⟩
    exact (hae c).symm
  have himage : φ '' atomlessSpikes x₀ = {0} :=
    (Set.range_nonempty _).image_const 0
  have hsmall : ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ atomlessSpikes x₀, x < versionGap φ n ω f}) atTop (𝓝 0) := by
    intro x hx
    refine tendsto_const_nhds.congr fun n => (le_antisymm ?_ zero_le).symm
    have hnull : canonLaw P (⋃ i : Fin n, {ω : ℕ → 𝒳 | ω i = x₀}) = 0 :=
      measure_iUnion_null fun i => le_antisymm (by
        calc canonLaw P {ω : ℕ → 𝒳 | ω i = x₀}
            = canonLaw P ((fun ω : ℕ → 𝒳 => ω i) ⁻¹' {x₀}) := rfl
          _ ≤ ((canonLaw P).map fun ω : ℕ → 𝒳 => ω i) {x₀} :=
              Measure.le_map_apply (measurable_pi_apply _).aemeasurable _
          _ = 0 := by rw [show ((canonLaw P).map fun ω : ℕ → 𝒳 => ω i) = P from
                map_canonSample P i, hx₀]) zero_le
    refine (measure_mono fun ω hω => ?_).trans hnull.le
    · obtain ⟨_, ⟨c, rfl⟩, hlt⟩ := hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      by_contra hne
      push Not at hne
      refine absurd hlt (not_lt.2 (le_of_eq_of_le ?_ hx.le))
      simp only [versionGap, φ, Pi.zero_apply, sub_zero]
      rw [sum_eq_zero fun i _ => by
        simp [canonSample, Set.indicator_of_notMem (show ω i ∉ ({x₀} : Set 𝒳) from hne i)],
        mul_zero]
  refine (isDonskerL2_image_iff_of_tendsto hφ hsmall).1 ?_
  rw [himage]
  refine ⟨fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact MemLp.zero, fun ε hε => ?_,
    fun x hx η _ => ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩⟩
  · refine ⟨{0}, by simp, fun f hf => ⟨0, by simp, ?_⟩⟩
    rw [Set.mem_singleton_iff.1 hf, sub_zero, eLpNorm_zero]
    exact ENNReal.ofReal_pos.2 hε
  · have hempty : {ω : ℕ → 𝒳 | ∃ f ∈ ({0} : Set (𝒳 → ℝ)), ∃ g ∈ ({0} : Set (𝒳 → ℝ)),
        eLpNorm (f - g) 2 P < ENNReal.ofReal 1 ∧
          x < |empProc P (f - g) (fun i : Fin n => canonSample i ω)|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨f, hf, g, hg, -, hlt⟩ := hω
      rw [Set.mem_singleton_iff.1 hf, Set.mem_singleton_iff.1 hg, sub_zero] at hlt
      simp only [empProc, Pi.zero_apply, integral_zero, sub_zero, Finset.sum_const_zero,
        mul_zero, abs_zero] at hlt
      linarith
    rw [hempty, measure_empty]
    exact zero_le

/-- The class `{c 1_{x₀} : c ∈ ℝ}` is not `P`-Donsker in the book's sense when `P{x₀} = 0`:
`sup_c |c 1_{x₀}(x₀) − P(c 1_{x₀})| = sup_c |c| = ∞` violates the pointwise finiteness of
p. 130. -/
theorem not_isDonsker_atomlessSpikes {x₀ : 𝒳} (hx₀ : P {x₀} = 0) :
    ¬ IsDonsker P (atomlessSpikes x₀) := by
  rintro ⟨hB, -⟩
  obtain ⟨M, hM⟩ := hB x₀
  have hint : ∀ c : ℝ, ∫ z, ({x₀} : Set 𝒳).indicator (fun _ => c) z ∂P = 0 := fun c => by
    refine integral_eq_zero_of_ae ((ae_iff.2 ?_ : ∀ᵐ z ∂P, z ≠ x₀).mono fun z hz => ?_)
    · simpa using hx₀
    · simp [Set.indicator_of_notMem (show z ∉ ({x₀} : Set 𝒳) from hz)]
  have := hM ⟨⟨_, ⟨M + 1, rfl⟩⟩, rfl⟩
  simp only [Set.indicator_of_mem (Set.mem_singleton x₀), hint, sub_zero] at this
  linarith [le_abs_self (M + 1)]

/-- **Theorem 2.3.15 applied** (`isDonskerL2_iff_of_isPointwiseSeparable`, "only if"): for a
point `x₀` with `P{x₀} = 0`, the version `{0}` of `{c 1_{x₀} : c ∈ ℝ}` is pointwise separable
(with separant `{0}`), so the gap `sup_c √n ℙₙ|c 1_{x₀}|` tends to `0` in outer probability. -/
theorem tendsto_versionGap_atomlessSpikes {x₀ : 𝒳} (hx₀ : P {x₀} = 0) :
    ∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw P
      {ω | ∃ f ∈ atomlessSpikes x₀, x < versionGap (fun _ => 0) n ω f}) atTop (𝓝 0) := by
  have hφ : ∀ f ∈ atomlessSpikes x₀, (fun _ => (0 : 𝒳 → ℝ)) f =ᵐ[P] f := by
    rintro _ ⟨c, rfl⟩
    refine ((ae_iff.2 ?_ : ∀ᵐ z ∂P, z ≠ x₀).mono fun z hz => ?_)
    · simpa using hx₀
    · simp [Set.indicator_of_notMem (show z ∉ ({x₀} : Set 𝒳) from hz)]
  have himage : (fun _ => (0 : 𝒳 → ℝ)) '' atomlessSpikes x₀ = {0} :=
    (Set.range_nonempty _).image_const 0
  have hsep : IsPointwiseSeparable P ((fun _ => (0 : 𝒳 → ℝ)) '' atomlessSpikes x₀) {0} := by
    rw [himage]
    refine isPointwiseSeparable_of_forall subset_rfl (Set.countable_singleton 0)
      fun f hf => ⟨fun _ => 0, fun _ => rfl, ?_, fun z => ?_⟩
    · rw [Set.mem_singleton_iff.1 hf]; simp
    · rw [Set.mem_singleton_iff.1 hf]; exact tendsto_const_nhds
  exact ((isDonskerL2_iff_of_isPointwiseSeparable hφ hsep).1 (isDonskerL2_atomlessSpikes hx₀)).2

end Donsker

end EmpiricalProcess
