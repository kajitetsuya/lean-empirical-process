/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity
import EmpiricalProcess.Bracketing.Monotone

/-!
# Universal Glivenko–Cantelli classes (Theorem 2.4.7); Lemma 2.4.6 with `P* F < ∞`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Theorem 2.4.7 (p. 189): let `(𝒳, 𝒜)` be a Polish space with its Borel σ-field and `𝓕` a
uniformly bounded class of measurable functions containing a countable subset that is dense for
the topology of pointwise convergence. Then the following are equivalent:

* (i) `𝓕` is universally Glivenko–Cantelli (`P`-Glivenko–Cantelli for every probability `P`);
* (ii) `N_[](ε, 𝓕, L₁(P)) < ∞` for every `ε > 0` and every probability `P`;
* (iii) `N(ε, 𝓕, L₁(P)) < ∞` for every `ε > 0` and every probability `P`.

Furthermore, under these conditions `‖ℙₙ − P‖_𝓕` is measurable. The book gives no proof and
refers to van Handel (2013), *The universal Glivenko–Cantelli property*, Probab. Theory Related
Fields 155, 911–934.

## Main definitions

* `IsUniversalGlivenkoCantelli 𝓕`, `HasUniversalL1Bracketing 𝓕`,
  `IsUniversallyL1TotallyBounded 𝓕`: conditions (i), (ii), (iii).
* `UniversalBracketingCriterion 𝒳`: the implication (iii) ⇒ (ii) for every uniformly bounded,
  pointwise separable class of measurable functions on `𝒳`, a cited result (see below).

## Main results

* `HasUniversalL1Bracketing.isUniversalGlivenkoCantelli`: (ii) ⇒ (i), from Theorem 2.4.1, on
  any measurable space.
* `HasUniversalL1Bracketing.isUniversallyL1TotallyBounded`: (ii) ⇒ (iii), for measurable members.
* `IsUniversalGlivenkoCantelli.isUniversallyL1TotallyBounded`: (i) ⇒ (iii), for any class with
  an envelope that is integrable for every probability measure (Problem 2.4.11, p. 191).
* `HasUniversalL1Bracketing.empiricalSup_eq`, `HasUniversalL1Bracketing.canonEmpiricalSup_eq`,
  `HasUniversalL1Bracketing.measurable_empiricalSup`,
  `HasUniversalL1Bracketing.measurable_canonEmpiricalSup`: **the measurability assertion**,
  under (ii) and separability only: at every sample, `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓓` for the countable
  dense subset `𝓓`.
* `isUniversalGlivenkoCantelli_tfae`: **Theorem 2.4.7**, the equivalence, under the cited
  `UniversalBracketingCriterion 𝒳`; `IsUniversalGlivenkoCantelli.measurable_canonEmpiricalSup`:
  its last assertion under (i).
* `IsPointwiseMeasurable.exists_countable_subset_closure`: pointwise measurable classes
  (Example 2.3.4, p. 174) are separable in the sense of Theorem 2.4.7.
* `ae_le_condExp_of_ae_eq_measurableCover_of_outerLIntegral_ne_top`: **Lemma 2.4.6** (p. 188),
  the reverse submartingale inequality for any versions of the measurable covers, under the
  book's envelope hypothesis `P* F < ∞`.
* Non-vacuity: the monotone functions `ℝ → [0, 1]` satisfy (ii), hence (i) and (iii)
  (`isUniversalGlivenkoCantelli_monotoneUnitClass`,
  `isUniversallyL1TotallyBounded_monotoneUnitClass`); the half-lines satisfy every hypothesis of
  Theorem 2.4.7 and all three conditions (`universal_conditions_Iic`,
  `measurable_canonEmpiricalSup_Iic`).

## Deviations from the book

* **The cited implication.** Of the equivalence, (ii) ⇒ (i), (ii) ⇒ (iii) and (i) ⇒ (iii) are
  proved here; (iii) ⇒ (ii) is not formalized. It enters as the explicit hypothesis
  `UniversalBracketingCriterion 𝒳`, a statement about the measurable space `𝒳` alone. It is
  the implication 3 ⇒ 2 of van Handel (loc. cit.), Theorem 1.3 (p. 913): for a separable,
  uniformly bounded family of measurable functions on a standard measurable space, (1) universal
  Glivenko–Cantelli, (2) `N_[](𝓕, ε, μ) < ∞` and (3) `N(𝓕, ε, μ) < ∞` for every `ε > 0` and every
  probability `μ`, and (4) no Boolean σ-independent sequence, are equivalent. There (p. 912),
  `(𝒳, 𝒜)` is standard if it is Borel-isomorphic to a Polish space, so the book's setting (a
  Polish space with its Borel σ-field) is standard, and `𝓕` is separable if it contains a
  countable dense subset for the topology of pointwise convergence in `ℝ^𝒳` (pp. 912–913, with
  footnote 2: weaker than pointwise measurability), which is the hypothesis used here. Brackets
  (Definition 1.2, p. 912) are pairs of measurable `f⁻ ≤ f⁺` with `μ(f⁺ − f⁻) ≤ ε`; for a class
  bounded by `C` they may be truncated at `±C`, which gives the integrable endpoints and (with
  `ε/2`) the strict size bound of `l1BracketingNumber`. A finite `ε`-net with centres in `𝓕` is an
  `ε`-ball cover, so `IsUniversallyL1TotallyBounded` implies condition 3. Hence the criterion holds
  on every standard measurable space. The theorem here is stated for every measurable space
  satisfying the criterion, and the topology of `𝒳` is not otherwise used.
* **The criterion reduces to countable classes.** As stated (closure in the topology of
  pointwise convergence), it suffices to know it for countable classes: if `𝓓 ⊆ 𝓕` is countable
  and dense, then `𝓓` is totally bounded in `L₁(P)` whenever `𝓕` is (every member of `𝓓` lies
  within `ε` of a member of `𝓕`, which lies within `ε` of a net point, so `𝓓` has a finite
  `2ε`-net in `L₁(P)`; centres can be moved into `𝓓` at the cost of another factor 2). Brackets
  are closed in the pointwise topology, so finitely many brackets covering `𝓓` also cover
  `closure 𝓓 ⊇ 𝓕` (compare `exists_mem_common_bracket`).
* **Which hypotheses are used where.** (ii) ⇒ (i) and (ii) ⇒ (iii) use only measurability of
  the members; (i) ⇒ (iii) uses only an envelope integrable for every probability
  measure (uniform boundedness gives a constant one); separability is used only in the
  measurability assertion and through the cited criterion.
* **Measurability.** The book attributes it to van Handel's theorem. Here it is proved directly
  from (ii) and separability, without the Polish assumption or uniform boundedness: given a
  sample `x₁, …, xₙ` and `f ∈ 𝓕`, brackets for the probability measure
  `(n + 1)⁻¹ (P + ∑ᵢ δ_{xᵢ})` control `P|f − d|` and `|f(xᵢ) − d(xᵢ)|` simultaneously, and a
  finite union of closed brackets and the density of `𝓓` give `d ∈ 𝓓` in a bracket that also
  contains `f`. Thus `‖ℙₙ − P‖_𝓕` equals the supremum over `𝓓` at every sample, on `(𝒳ⁿ, Pⁿ)`
  and on `(𝒳^∞, P^∞)`.
* **Covering numbers.** (iii) is stated as total boundedness with centres in `𝓕`: a finite
  `ε`-net `S ⊆ 𝓕` for every `ε > 0`. This is equivalent to `N(ε, 𝓕, L₁(P)) < ∞` for every
  `ε > 0` (centres anywhere, Definition 2.1.5, p. 132), since an `ε`-cover with arbitrary
  centres gives a `2ε`-net inside `𝓕`.
* **Lemma 2.4.6.** The book assumes measurable members and `P* F < ∞`. The members need not be
  measurable here; the envelope is the book's, possibly non-measurable, with `P* F < ∞`. The
  inequality holds for every sequence of versions of the measurable covers, adapted or not;
  adapted versions exist (`measurable_symmCover_permInvariantSigma`). The earlier forms with an
  integrable envelope are `ae_le_condExp_canonEmpiricalSupCover` and, for pointwise measurable
  classes, `ae_le_condExp_canonEmpiricalSup`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- **Condition (i) of Theorem 2.4.7** (van der Vaart and Wellner (2023), p. 189): `𝓕` is
`P`-Glivenko–Cantelli for every probability measure `P` on `𝒳`. -/
def IsUniversalGlivenkoCantelli {𝒳 : Type*} [MeasurableSpace 𝒳] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ (P : Measure 𝒳) [IsProbabilityMeasure P], IsGlivenkoCantelli P 𝓕

/-- **Condition (ii) of Theorem 2.4.7** (p. 189): `N_[](ε, 𝓕, L₁(P)) < ∞` for every `ε > 0`
and every probability measure `P` on `𝒳`. -/
def HasUniversalL1Bracketing {𝒳 : Type*} [MeasurableSpace 𝒳] (𝓕 : Set (𝒳 → ℝ)) : Prop :=
  ∀ (P : Measure 𝒳) [IsProbabilityMeasure P], ∀ ε : ℝ, 0 < ε →
    l1BracketingNumber P (ENNReal.ofReal ε) 𝓕 ≠ ⊤

/-- **Condition (iii) of Theorem 2.4.7** (p. 189), in the form of total boundedness: for every
probability measure `P` on `𝒳` and every `ε > 0` there is a finite `ε`-net of `𝓕` in `L₁(P)`
with centres in `𝓕`. This is equivalent to `N(ε, 𝓕, L₁(P)) < ∞` for every `ε > 0`. -/
def IsUniversallyL1TotallyBounded {𝒳 : Type*} [MeasurableSpace 𝒳] (𝓕 : Set (𝒳 → ℝ)) :
    Prop :=
  ∀ (P : Measure 𝒳) [IsProbabilityMeasure P], ∀ ε : ℝ, 0 < ε →
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 1 P < ENNReal.ofReal ε

/-- **The universal bracketing criterion** (the implication (iii) ⇒ (ii) of Theorem 2.4.7,
van der Vaart and Wellner (2023), p. 189): on the measurable space `𝒳`, every class `𝓕` of
measurable functions that is uniformly bounded and contains a countable subset dense for the
topology of pointwise convergence, and that is totally bounded in `L₁(P)` for every probability
measure `P`, has finite `L₁(P)` bracketing numbers for every `P`. The book does not prove this.
It is the implication 3 ⇒ 2 of van Handel (2013), *The universal Glivenko–Cantelli property*,
Probab. Theory Related Fields 155, 911–934, Theorem 1.3 (p. 913), whose hypotheses are a
separable (countable dense subset for the topology of pointwise convergence, pp. 912–913),
uniformly bounded family of measurable functions on a standard measurable space (Borel-isomorphic
to a Polish space, p. 912). The criterion therefore holds when `𝒳` is a standard measurable space,
in particular a Polish space with its Borel σ-field: total boundedness with centres in `𝓕` gives
the paper's finite covering numbers, and the paper's brackets (Definition 1.2, p. 912, measurable
`f⁻ ≤ f⁺` with `μ(f⁺ − f⁻) ≤ ε`), truncated at `±C` and taken at `ε/2`, are brackets in the sense
of `l1BracketingNumber`. As stated, the criterion also reduces to countable classes: apply it to
the countable dense subset `𝓓`, and note that closed brackets covering `𝓓` also cover
`closure 𝓓 ⊇ 𝓕`. It is taken here as an explicit hypothesis. -/
def UniversalBracketingCriterion (𝒳 : Type*) [MeasurableSpace 𝒳] : Prop :=
  ∀ 𝓕 : Set (𝒳 → ℝ), (∀ f ∈ 𝓕, Measurable f) → (∃ C : ℝ, ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C) →
    (∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓) →
    IsUniversallyL1TotallyBounded 𝓕 → HasUniversalL1Bracketing 𝓕

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Elementary bounds -/

omit [MeasurableSpace 𝒳] in
/-- Two functions in the same bracket `[l, u]` differ by at most `u − l`. -/
theorem abs_sub_le_width_of_mem_bracket {l u f g : 𝒳 → ℝ} (hf : l ≤ f ∧ f ≤ u) (hg : l ≤ g ∧ g ≤ u)
    (z : 𝒳) : |f z - g z| ≤ u z - l z := by
  rw [abs_le]
  constructor <;> linarith [hf.1 z, hf.2 z, hg.1 z, hg.2 z]

/-- An average of numbers bounded by `δ ≥ 0` in absolute value is bounded by `δ`. -/
theorem abs_inv_card_mul_sum_le {ι : Type*} (s : Finset ι) {c : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i ∈ s, |c i| ≤ δ) : |(s.card : ℝ)⁻¹ * ∑ i ∈ s, c i| ≤ δ := by
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos s.card with hs | hs
  · simp [hs, hδ]
  have hsR : (0 : ℝ) < s.card := by exact_mod_cast hs
  calc (s.card : ℝ)⁻¹ * |∑ i ∈ s, c i| ≤ (s.card : ℝ)⁻¹ * (s.card * δ) := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ δ hc
    _ = δ := by field_simp

/-! ### (ii) implies (i) and (iii); (i) implies (iii) -/

section Implications

variable {𝓕 : Set (𝒳 → ℝ)}

/-- A bracket cover gives a net with centres in the class: if the brackets `[lᵢ, uᵢ]` cover `𝓕`
and `‖uᵢ − lᵢ‖_{L₁(P)} < ε`, then a class of `P`-a.e. strongly measurable functions `𝓕` has a
finite `ε`-net `S ⊆ 𝓕` in `L₁(P)`. -/
theorem exists_finset_l1Net_of_bracket_cover {P : Measure 𝒳} {ε : ℝ≥0∞}
    (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P) {N : ℕ} (b : Fin N → (𝒳 → ℝ) × (𝒳 → ℝ))
    (hb : ∀ f ∈ 𝓕, ∃ i, (b i).1 ≤ f ∧ f ≤ (b i).2)
    (hsize : ∀ i, eLpNorm ((b i).2 - (b i).1) 1 P < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 1 P < ε := by
  classical
  let A : Fin N → Prop := fun i => ∃ f ∈ 𝓕, (b i).1 ≤ f ∧ f ≤ (b i).2
  let pick : Fin N → 𝒳 → ℝ := fun i => if hi : A i then hi.choose else 0
  have hpick : ∀ i, A i → pick i ∈ 𝓕 ∧ (b i).1 ≤ pick i ∧ pick i ≤ (b i).2 := fun i hi => by
    simp only [pick, hi, ↓reduceDIte]
    exact hi.choose_spec
  refine ⟨(Finset.univ.filter A).image pick, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    exact (hpick i (Finset.mem_filter.1 hi).2).1
  · intro f hf
    obtain ⟨i, hl, hu⟩ := hb f hf
    have hi : A i := ⟨f, hf, hl, hu⟩
    refine ⟨pick i, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      lt_of_le_of_lt ?_ (hsize i)⟩
    obtain ⟨hp𝓕, hpl, hpu⟩ := hpick i hi
    refine eLpNorm_mono_real ((h𝓕m f hf).sub (h𝓕m _ hp𝓕)) fun z => ?_
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
    exact abs_sub_le_width_of_mem_bracket ⟨hl, hu⟩ ⟨hpl, hpu⟩ z

/-- Finite `L₁(P)` bracketing numbers give a finite `ε`-net with centres in the class
(`N(ε, 𝓕, L₁(P)) ≤ N_[](ε, 𝓕, L₁(P))`, p. 132, with centres in `𝓕`), for a class of `P`-a.e.
strongly measurable functions. -/
theorem exists_finset_l1Net_of_l1BracketingNumber_ne_top {P : Measure 𝒳}
    {ε : ℝ≥0∞} (h𝓕m : ∀ f ∈ 𝓕, AEStronglyMeasurable f P) (h : l1BracketingNumber P ε 𝓕 ≠ ⊤) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 1 P < ε := by
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top h
  exact exists_finset_l1Net_of_bracket_cover h𝓕m b hb.2 fun i => (hb.1 i).2.2

/-- **Theorem 2.4.7, (ii) ⇒ (iii)** (p. 189), for any class of measurable functions on any
measurable space. -/
theorem HasUniversalL1Bracketing.isUniversallyL1TotallyBounded (h : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) : IsUniversallyL1TotallyBounded 𝓕 := by
  intro P _ ε hε
  exact exists_finset_l1Net_of_l1BracketingNumber_ne_top
    (fun f hf => (h𝓕m f hf).aestronglyMeasurable) (h P ε hε)

/-- **Theorem 2.4.7, (ii) ⇒ (i)** (p. 189), by Theorem 2.4.1 (p. 185): a class of measurable
functions with finite `L₁(P)` bracketing numbers for every probability `P` is universally
Glivenko–Cantelli. No topology, boundedness or separability is needed. -/
theorem HasUniversalL1Bracketing.isUniversalGlivenkoCantelli (h : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) : IsUniversalGlivenkoCantelli 𝓕 := by
  intro P _
  exact isGlivenkoCantelli_of_l1Bracketing h𝓕m (h P)

/-- **Theorem 2.4.7, (i) ⇒ (iii)** (p. 189), by Problem 2.4.11 (p. 191): a universally
Glivenko–Cantelli class with an envelope `F` that is integrable for every probability measure
(for instance a constant, for a uniformly bounded class) is totally bounded in `L₁(P)` for every
`P`. -/
theorem IsUniversalGlivenkoCantelli.isUniversallyL1TotallyBounded
    (h : IsUniversalGlivenkoCantelli 𝓕) {F : 𝒳 → ℝ}
    (hFi : ∀ (P : Measure 𝒳) [IsProbabilityMeasure P], Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) : IsUniversallyL1TotallyBounded 𝓕 := by
  intro P _ ε hε
  exact (h P).exists_finset_l1Net (hFi P) hF hε

end Implications

/-! ### Measurability under universal bracketing and separability -/

section Measurability

variable {𝓕 𝓓 : Set (𝒳 → ℝ)}

omit [MeasurableSpace 𝒳] in
/-- If finitely many brackets cover `𝓕` and `𝓓 ⊆ 𝓕` is dense in `𝓕` for the topology of
pointwise convergence, then every `f ∈ 𝓕` shares a bracket with some `d ∈ 𝓓`: the brackets not
containing `f` form a closed set missing `f`, so some point of `𝓓` near `f` lies in a bracket
containing `f`. -/
theorem exists_mem_common_bracket (h𝓓 : 𝓓 ⊆ 𝓕) (hcl : 𝓕 ⊆ closure 𝓓) {N : ℕ}
    (b : Fin N → (𝒳 → ℝ) × (𝒳 → ℝ)) (hb : ∀ f ∈ 𝓕, ∃ i, (b i).1 ≤ f ∧ f ≤ (b i).2)
    {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) :
    ∃ d ∈ 𝓓, ∃ i, ((b i).1 ≤ f ∧ f ≤ (b i).2) ∧ (b i).1 ≤ d ∧ d ≤ (b i).2 := by
  classical
  let B : Fin N → Set (𝒳 → ℝ) := fun i => {g | (b i).1 ≤ g ∧ g ≤ (b i).2}
  have hBc : ∀ i, IsClosed (B i) := fun i =>
    (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_id continuous_const)
  by_contra hcon
  let C : Set (𝒳 → ℝ) := ⋃ i, if f ∈ B i then ∅ else B i
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i => by
    by_cases hfi : f ∈ B i
    · simp only [hfi, ↓reduceIte]; exact isClosed_empty
    · simp only [hfi, ↓reduceIte]; exact hBc i
  have hDC : 𝓓 ⊆ C := by
    intro d hd
    obtain ⟨i, hi⟩ := hb d (h𝓓 hd)
    refine mem_iUnion.2 ⟨i, ?_⟩
    have hfi : f ∉ B i := fun hfi => hcon ⟨d, hd, i, hfi, hi⟩
    simp only [hfi, ↓reduceIte]
    exact hi
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hCc.closure_subset_iff.2 hDC (hcl hf))
  by_cases hfi : f ∈ B i
  · simp [hfi] at hi
  · simp [hfi] at hi

/-- **Simultaneous approximation under universal bracketing.** If `𝓕` has finite `L₁`
bracketing numbers for every probability measure, its members are measurable, and `𝓓 ⊆ 𝓕` is
dense in `𝓕` for the topology of pointwise convergence, then for every probability `P`, finite
set `s ⊆ 𝒳`, `f ∈ 𝓕` and `η > 0` there is `d ∈ 𝓓` with `|P f − P d| ≤ η` and
`|f(z) − d(z)| ≤ η` for `z ∈ s`. The brackets are taken for `(|s| + 1)⁻¹ (P + ∑_{z ∈ s} δ_z)`. -/
theorem HasUniversalL1Bracketing.exists_approx (hB : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓓 : 𝓓 ⊆ 𝓕) (hcl : 𝓕 ⊆ closure 𝓓) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (s : Finset 𝒳) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) {η : ℝ} (hη : 0 < η) :
    ∃ d ∈ 𝓓, |∫ z, f z ∂P - ∫ z, d z ∂P| ≤ η ∧ ∀ z ∈ s, |f z - d z| ≤ η := by
  classical
  set c : ℝ≥0∞ := (s.card : ℝ≥0∞) + 1 with hcdef
  have hc0 : c ≠ 0 := by simp [hcdef]
  have hctop : c ≠ ⊤ := by simp [hcdef]
  have hcR : c = ENNReal.ofReal ((s.card : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  set Q : Measure 𝒳 := c⁻¹ • (P + ∑ z ∈ s, Measure.dirac z) with hQ
  have : IsProbabilityMeasure Q := ⟨by
    rw [hQ, Measure.smul_apply, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [add_comm]
    exact ENNReal.inv_mul_cancel hc0 hctop⟩
  set ε' : ℝ := η / ((s.card : ℝ) + 1) with hε'def
  have hε' : 0 < ε' := div_pos hη (by positivity)
  obtain ⟨b, hb⟩ := exists_cover_of_bracketingNumber_ne_top (hB Q ε' hε')
  obtain ⟨d, hd, i, hfi, hdi⟩ := exists_mem_common_bracket h𝓓 hcl b hb.2 hf
  obtain ⟨⟨hlm, hum, hliQ, huiQ⟩, -, hsize⟩ := hb.1 i
  have hPQ : P ≤ c • Q := by
    rw [hQ, smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
    exact Measure.le_add_right le_rfl
  have hli := hliQ.of_measure_le_smul hctop hPQ
  have hui := huiQ.of_measure_le_smul hctop hPQ
  have hsize' : eLpNorm ((b i).2 - (b i).1) 1 Q < ENNReal.ofReal ε' := hsize
  set l := (b i).1
  set u := (b i).2
  have hmeas : Measurable fun z => ‖(u - l) z‖ₑ := (hum.sub hlm).eNorm
  have hkey : ∫⁻ z, ‖(u - l) z‖ₑ ∂P + ∑ z ∈ s, ‖(u - l) z‖ₑ ≤ ENNReal.ofReal η := by
    have h1 : eLpNorm (u - l) 1 Q =
        c⁻¹ * (∫⁻ z, ‖(u - l) z‖ₑ ∂P + ∑ z ∈ s, ‖(u - l) z‖ₑ) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hum.sub hlm).aestronglyMeasurable, hQ,
        lintegral_smul_measure, lintegral_add_measure,
        lintegral_finsetSum_measure]
      congr 2
      exact Finset.sum_congr rfl fun z _ => lintegral_dirac' z hmeas
    rw [h1] at hsize'
    calc ∫⁻ z, ‖(u - l) z‖ₑ ∂P + ∑ z ∈ s, ‖(u - l) z‖ₑ
        = c * (c⁻¹ * (∫⁻ z, ‖(u - l) z‖ₑ ∂P + ∑ z ∈ s, ‖(u - l) z‖ₑ)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ ≤ c * ENNReal.ofReal ε' := by gcongr
      _ = ENNReal.ofReal η := by
          rw [hcR, ← ENNReal.ofReal_mul (by positivity), hε'def]
          congr 1
          field_simp
  have hul : ∀ z, 0 ≤ u z - l z := fun z => by linarith [hfi.1 z, hfi.2 z]
  have hint : ∀ g : 𝒳 → ℝ, Measurable g → l ≤ g → g ≤ u → Integrable g P := fun g hgm hlg hgu =>
    Integrable.mono' (hli.abs.add hui.abs) hgm.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> simp only [Pi.add_apply] <;>
          linarith [hlg z, hgu z, neg_abs_le (l z), le_abs_self (u z), abs_nonneg (l z),
            abs_nonneg (u z)])
  have hfint := hint f (h𝓕m f hf) hfi.1 hfi.2
  have hdint := hint d (h𝓕m d (h𝓓 hd)) hdi.1 hdi.2
  refine ⟨d, hd, ?_, fun z hz => ?_⟩
  · have hP : ∫ z, (u z - l z) ∂P ≤ η := by
      have hofr : ENNReal.ofReal (∫ z, (u z - l z) ∂P) ≤ ENNReal.ofReal η := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun z => u z - l z) (hui.sub hli)
          (Eventually.of_forall fun z => hul z)]
        refine le_trans ?_ (le_self_add.trans hkey)
        refine lintegral_mono fun z => ?_
        simp only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 hofr
    rw [integral_sub hui hli] at hP
    have h1 := integral_mono hfint hui hfi.2
    have h2 := integral_mono hli hdint hdi.1
    have h3 := integral_mono hdint hui hdi.2
    have h4 := integral_mono hli hfint hfi.1
    rw [abs_le]
    constructor <;> linarith
  · have hz' : ‖(u - l) z‖ₑ ≤ ENNReal.ofReal η :=
      le_trans (Finset.single_le_sum (f := fun j => ‖(u - l) j‖ₑ) (fun _ _ => bot_le) hz)
        (le_add_self.trans hkey)
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hη.le] at hz'
    exact (abs_sub_le_width_of_mem_bracket hfi hdi z).trans ((le_abs_self _).trans hz')

/-- **The supremum over a dense countable subset** (the measurability assertion of
Theorem 2.4.7, p. 189): under (ii), with measurable members and `𝓓 ⊆ 𝓕` dense in `𝓕` for the
topology of pointwise convergence, `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓓` at every sample `x ∈ 𝒳ⁿ`. -/
theorem HasUniversalL1Bracketing.empiricalSup_eq (hB : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓓 : 𝓓 ⊆ 𝓕) (hcl : 𝓕 ⊆ closure 𝓓) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (n : ℕ) (x : Fin n → 𝒳) :
    empiricalSup P 𝓕 n x = empiricalSup P 𝓓 n x := by
  classical
  unfold empiricalSup
  refine le_antisymm (iSup₂_le fun f hf => ?_) (biSup_mono fun g hg => h𝓓 hg)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ) < (η : ℝ) / 2 := by positivity
  obtain ⟨d, hd, hPfd, hpt⟩ := hB.exists_approx h𝓕m h𝓓 hcl P (Finset.univ.image x) hf hη2
  have hdiff : |(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P) -
      (n : ℝ)⁻¹ * ∑ i, (d (x i) - ∫ y, d y ∂P)| ≤ η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h := abs_inv_card_mul_sum_le (Finset.univ : Finset (Fin n))
      (c := fun i => (f (x i) - ∫ y, f y ∂P) - (d (x i) - ∫ y, d y ∂P)) (δ := η) η.coe_nonneg
      fun i _ => by
        have h1 := hpt (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
        rw [abs_le] at h1 hPfd ⊢
        constructor <;> linarith [h1.1, h1.2, hPfd.1, hPfd.2]
    simpa [Finset.card_univ, Fintype.card_fin] using h
  calc ‖(n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P)‖ₑ
      ≤ ‖(n : ℝ)⁻¹ * ∑ i, (d (x i) - ∫ y, d y ∂P)‖ₑ + (η : ℝ≥0∞) := by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (abs_nonneg _) η.coe_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i, (f (x i) - ∫ y, f y ∂P))
          ((n : ℝ)⁻¹ * ∑ i, (d (x i) - ∫ y, d y ∂P))
        linarith
    _ ≤ (⨆ g ∈ 𝓓, ‖(n : ℝ)⁻¹ * ∑ i, (g (x i) - ∫ y, g y ∂P)‖ₑ) + (η : ℝ≥0∞) := by
        gcongr
        exact le_iSup₂ (f := fun g _ => ‖(n : ℝ)⁻¹ * ∑ i, (g (x i) - ∫ y, g y ∂P)‖ₑ) d hd

/-- **The supremum over a dense countable subset on `(𝒳^∞, P^∞)`**: under the hypotheses of
`HasUniversalL1Bracketing.empiricalSup_eq`, `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓓` at every point of the
canonical sample space. -/
theorem HasUniversalL1Bracketing.canonEmpiricalSup_eq (hB : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓓 : 𝓓 ⊆ 𝓕) (hcl : 𝓕 ⊆ closure 𝓓) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (n : ℕ) (ω : ℕ → 𝒳) :
    canonEmpiricalSup P 𝓕 n ω = canonEmpiricalSup P 𝓓 n ω := by
  classical
  unfold canonEmpiricalSup
  refine le_antisymm (iSup₂_le fun f hf => ?_) (biSup_mono fun g hg => h𝓓 hg)
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hη2 : (0 : ℝ) < (η : ℝ) / 2 := by positivity
  obtain ⟨d, hd, hPfd, hpt⟩ :=
    hB.exists_approx h𝓕m h𝓓 hcl P ((Finset.range n).image ω) hf hη2
  have hdiff : |empDev P canonSample n f ω - empDev P canonSample n d ω| ≤ η := by
    have hsum : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (ω i) - d (ω i))| ≤ (η : ℝ) / 2 := by
      have h := abs_inv_card_mul_sum_le (Finset.range n)
        (c := fun i => f (ω i) - d (ω i)) hη2.le
        fun i hi => hpt (ω i) (Finset.mem_image_of_mem ω hi)
      simpa [Finset.card_range] using h
    have heq : empDev P canonSample n f ω - empDev P canonSample n d ω =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (ω i) - d (ω i)) -
          (∫ z, f z ∂P - ∫ z, d z ∂P) := by
      simp only [empDev, canonSample, Finset.sum_sub_distrib]
      ring
    rw [heq]
    rw [abs_le] at hsum hPfd ⊢
    constructor <;> linarith [hsum.1, hsum.2, hPfd.1, hPfd.2]
  calc ENNReal.ofReal |empDev P canonSample n f ω|
      ≤ ENNReal.ofReal |empDev P canonSample n d ω| + (η : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (abs_nonneg _) η.coe_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        have := abs_sub_abs_le_abs_sub (empDev P canonSample n f ω)
          (empDev P canonSample n d ω)
        linarith
    _ ≤ (⨆ g ∈ 𝓓, ENNReal.ofReal |empDev P canonSample n g ω|) + (η : ℝ≥0∞) := by
        gcongr
        exact le_iSup₂ (f := fun g _ => ENNReal.ofReal |empDev P canonSample n g ω|) d hd

/-- **Theorem 2.4.7, last assertion, on `(𝒳ⁿ, Pⁿ)`** (p. 189): if `𝓕` is a class of measurable
functions with finite `L₁(P)` bracketing numbers for every probability measure `P`, containing a
countable subset dense for the topology of pointwise convergence, then `‖ℙₙ − P‖_𝓕` is a
measurable function of the sample, for every `P` and `n`. Neither the Polish assumption nor
uniform boundedness is needed. -/
theorem HasUniversalL1Bracketing.measurable_empiricalSup (hB : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hsep : ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓)
    (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) : Measurable (empiricalSup P 𝓕 n) := by
  obtain ⟨𝓓, h𝓓, h𝓓c, hcl⟩ := hsep
  rw [show empiricalSup P 𝓕 n = empiricalSup P 𝓓 n from
    funext (hB.empiricalSup_eq h𝓕m h𝓓 hcl P n)]
  exact measurable_empiricalSup_of_countable P h𝓓c (fun g hg => h𝓕m g (h𝓓 hg)) n

/-- **Theorem 2.4.7, last assertion, on `(𝒳^∞, P^∞)`** (p. 189): as
`HasUniversalL1Bracketing.measurable_empiricalSup`, for `‖ℙₙ − P‖_𝓕` on the canonical sample
space. -/
theorem HasUniversalL1Bracketing.measurable_canonEmpiricalSup (hB : HasUniversalL1Bracketing 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hsep : ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓)
    (P : Measure 𝒳) [IsProbabilityMeasure P] (n : ℕ) :
    Measurable (canonEmpiricalSup P 𝓕 n) := by
  obtain ⟨𝓓, h𝓓, h𝓓c, hcl⟩ := hsep
  rw [show canonEmpiricalSup P 𝓕 n = canonEmpiricalSup P 𝓓 n from
    funext (hB.canonEmpiricalSup_eq h𝓕m h𝓓 hcl P n)]
  exact _root_.EmpiricalProcess.measurable_canonEmpiricalSup P h𝓓c (fun g hg => h𝓕m g (h𝓓 hg)) n

/-- Pointwise measurable classes (Example 2.3.4, p. 174: a countable subclass approximates every
member pointwise along a sequence) contain a countable subset dense for the topology of
pointwise convergence, the separability hypothesis of Theorem 2.4.7. -/
theorem IsPointwiseMeasurable.exists_countable_subset_closure (h : IsPointwiseMeasurable 𝓕) :
    ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓 := by
  obtain ⟨-, 𝓖, h𝓖, hc, happrox⟩ := h
  refine ⟨𝓖, h𝓖, hc, fun f hf => ?_⟩
  obtain ⟨g, hg𝓖, hg⟩ := happrox f hf
  exact mem_closure_of_tendsto (tendsto_pi_nhds.2 hg) (Eventually.of_forall hg𝓖)

end Measurability

/-! ### Theorem 2.4.7 -/

section Theorem

variable {𝓕 : Set (𝒳 → ℝ)}

/-- **Theorem 2.4.7** (van der Vaart and Wellner (2023), p. 189), under the cited
`UniversalBracketingCriterion 𝒳` (van Handel (2013), Theorem 1.3, p. 913; true when `𝒳` is a
standard measurable space, in particular a Polish space with its Borel σ-field): for a uniformly
bounded class `𝓕` of measurable functions containing a countable subset dense for the topology
of pointwise convergence, the following are equivalent: (i) `𝓕` is universally
Glivenko–Cantelli; (ii) `N_[](ε, 𝓕, L₁(P)) < ∞` for every `ε > 0` and every
probability `P`; (iii) `𝓕` is totally bounded in `L₁(P)` for every probability `P` (equivalently
`N(ε, 𝓕, L₁(P)) < ∞` for every `ε > 0`). Only (iii) ⇒ (ii) uses the criterion. -/
theorem isUniversalGlivenkoCantelli_tfae (hvH : UniversalBracketingCriterion 𝒳)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C)
    (hsep : ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓) :
    [IsUniversalGlivenkoCantelli 𝓕, HasUniversalL1Bracketing 𝓕,
      IsUniversallyL1TotallyBounded 𝓕].TFAE := by
  tfae_have 2 → 1 := fun h => h.isUniversalGlivenkoCantelli h𝓕m
  tfae_have 1 → 3 := fun h => h.isUniversallyL1TotallyBounded (F := fun _ => C)
    (fun _ _ => integrable_const C) hC
  tfae_have 3 → 2 := hvH 𝓕 h𝓕m ⟨C, hC⟩ hsep
  tfae_finish

/-- **Theorem 2.4.7, last assertion** (p. 189), under condition (i): with the hypotheses of
`isUniversalGlivenkoCantelli_tfae`, a universally Glivenko–Cantelli class has measurable
`‖ℙₙ − P‖_𝓕` on `(𝒳^∞, P^∞)` for every probability `P` and every `n`. -/
theorem IsUniversalGlivenkoCantelli.measurable_canonEmpiricalSup
    (hvH : UniversalBracketingCriterion 𝒳) (h : IsUniversalGlivenkoCantelli 𝓕)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ C)
    (hsep : ∃ 𝓓 ⊆ 𝓕, 𝓓.Countable ∧ 𝓕 ⊆ closure 𝓓) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (n : ℕ) : Measurable (canonEmpiricalSup P 𝓕 n) := by
  have hB : HasUniversalL1Bracketing 𝓕 :=
    ((isUniversalGlivenkoCantelli_tfae hvH h𝓕m hC hsep).out 1 2).1 h
  exact hB.measurable_canonEmpiricalSup h𝓕m hsep P n

end Theorem

/-! ### Lemma 2.4.6 with `P* F < ∞` -/

section Reverse

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- **Lemma 2.4.6** (van der Vaart and Wellner (2023), p. 188) **with the book's envelope
hypothesis**: for a class `𝓕` (members not necessarily measurable) with an envelope `F` (not
necessarily measurable) such that `P* F < ∞`, and any versions `V n` of the measurable covers
`‖ℙₙ − P‖*_𝓕` on `(𝒳^∞, P^∞)`, `E(V n | Σₙ₊₁) ≥ V (n + 1)` almost surely for `n ≥ 1`, where
`Σₙ₊₁ = permInvariantSigma 𝒳 (n + 1)` is the symmetric σ-field. Off the null set `N` where the
measurable cover of `F` is infinite, `F` is dominated by an integrable `E`; setting the members to
zero on `N` changes `‖ℙₙ − P‖_𝓕` only on a null set, and
`ae_le_condExp_canonEmpiricalSupCover` applies to the modified class. -/
theorem ae_le_condExp_of_ae_eq_measurableCover_of_outerLIntegral_ne_top {F : 𝒳 → ℝ}
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hFo : outerLIntegral P (fun z => ENNReal.ofReal (F z)) ≠ ⊤)
    {V : ℕ → (ℕ → 𝒳) → ℝ≥0∞}
    (hV : ∀ k, V k =ᵐ[canonLaw P] measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 k))
    {n : ℕ} (hn : 0 < n) :
    (fun ω => (V (n + 1) ω).toReal) ≤ᵐ[canonLaw P]
      (canonLaw P)[fun ω => (V n ω).toReal | permInvariantSigma 𝒳 (n + 1)] := by
  obtain ⟨E, -, hEi, -, N, hNm, hN0, hFE⟩ := exists_integrable_le_of_outerLIntegral_ne_top hFo
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  set 𝓖 : Set (𝒳 → ℝ) := (fun f => Nᶜ.indicator f) '' 𝓕 with h𝓖def
  have hE' : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ Nᶜ.indicator E z := by
    rintro _ ⟨f, hf, rfl⟩ z
    show |Nᶜ.indicator f z| ≤ Nᶜ.indicator E z
    by_cases hz : z ∈ N
    · rw [indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz),
        indicator_of_notMem (show z ∉ Nᶜ from fun h => h hz), abs_zero]
    · rw [indicator_of_mem (show z ∈ Nᶜ from hz), indicator_of_mem (show z ∈ Nᶜ from hz)]
      exact (hF f hf z).trans (hFE z hz)
  have hST : ∀ k, canonEmpiricalSup P 𝓕 k =ᵐ[canonLaw P] canonEmpiricalSup P 𝓖 k := fun k => by
    filter_upwards [ae_forall_coord_of_ae hNc] with ω hω
    unfold canonEmpiricalSup
    rw [h𝓖def, iSup_image]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    have hdev : empDev P canonSample k (Nᶜ.indicator f) ω = empDev P canonSample k f ω := by
      unfold empDev
      rw [integral_congr_ae (heq f)]
      congr 2
      exact Finset.sum_congr rfl fun i _ =>
        indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
    rw [hdev]
  have hcov : ∀ k, V k =ᵐ[canonLaw P] canonEmpiricalSupCover P 𝓖 k := fun k =>
    (hV k).trans (((measurableCover_mono_ae (hST k).le).antisymm
      (measurableCover_mono_ae (hST k).symm.le)).trans
        (canonEmpiricalSupCover_ae_eq P 𝓖 k).symm)
  have h1 := ae_le_condExp_canonEmpiricalSupCover (P := P) (𝓕 := 𝓖) (hEi.indicator hNm.compl)
    hE' hn
  have h2 : (canonLaw P)[fun ω => (V n ω).toReal | permInvariantSigma 𝒳 (n + 1)] =ᵐ[canonLaw P]
      (canonLaw P)[fun ω => (canonEmpiricalSupCover P 𝓖 n ω).toReal |
        permInvariantSigma 𝒳 (n + 1)] :=
    condExp_congr_ae ((hcov n).fun_comp ENNReal.toReal)
  filter_upwards [hcov (n + 1), h1, h2] with ω h3 h4 h5
  rw [h3, h5]
  exact h4

end Reverse

/-! ### Non-vacuity -/

section Examples

/-- The monotone functions `ℝ → [0, 1]` have finite `L₁(P)` bracketing numbers for every
probability measure `P` on `ℝ` (Theorem 2.7.9, p. 239): condition (ii) of Theorem 2.4.7. -/
theorem hasUniversalL1Bracketing_monotoneUnitClass :
    HasUniversalL1Bracketing monotoneUnitClass := by
  intro P _ ε hε
  rw [l1BracketingNumber_eq_lpBracketingNumber, ← ENNReal.ofReal_one]
  exact lpBracketingNumber_monotoneUnitClass_ne_top (Q := P) le_rfl hε

/-- **Non-vacuity of (ii) ⇒ (i)**: the monotone functions `ℝ → [0, 1]`, a class of infinite VC
dimension (its subgraphs shatter every finite increasing sequence of points of `ℝ × (0, 1)`), are
universally Glivenko–Cantelli. -/
theorem isUniversalGlivenkoCantelli_monotoneUnitClass :
    IsUniversalGlivenkoCantelli monotoneUnitClass :=
  hasUniversalL1Bracketing_monotoneUnitClass.isUniversalGlivenkoCantelli
    fun _ hf => hf.1.elim Monotone.measurable Antitone.measurable

/-- **Non-vacuity of (ii) ⇒ (iii)**: the monotone functions `ℝ → [0, 1]` are totally bounded in
`L₁(P)` for every probability measure `P` on `ℝ`. -/
theorem isUniversallyL1TotallyBounded_monotoneUnitClass :
    IsUniversallyL1TotallyBounded monotoneUnitClass :=
  hasUniversalL1Bracketing_monotoneUnitClass.isUniversallyL1TotallyBounded
    fun _ hf => hf.1.elim Monotone.measurable Antitone.measurable

/-- The half-lines `1_{(−∞, t]}` are monotone functions into `[0, 1]`. -/
theorem range_indicator_Iic_subset_monotoneUnitClass :
    (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ⊆ monotoneUnitClass := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Or.inr fun x y hxy => ?_, fun x => ?_⟩ <;> dsimp only
  · by_cases hy : y ≤ t
    · have hx : x ≤ t := hxy.trans hy
      simp [indicator_of_mem (show y ∈ Iic t from hy), indicator_of_mem (show x ∈ Iic t from hx)]
    · rw [indicator_of_notMem (show y ∉ Iic t from hy)]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  · by_cases hx : x ≤ t
    · simp [indicator_of_mem (show x ∈ Iic t from hx)]
    · simp [indicator_of_notMem (show x ∉ Iic t from hx)]

/-- **Non-vacuity of Theorem 2.4.7**: the half-lines `{1_{(−∞, t]} : t ∈ ℝ}` are measurable,
bounded by `1` and contain the countable dense subset of rational half-lines (the hypotheses of
`isUniversalGlivenkoCantelli_tfae`), and they satisfy all three conditions (i)–(iii). -/
theorem universal_conditions_Iic :
    (∀ f ∈ (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), Measurable f) ∧
    (∀ f ∈ (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∀ x, |f x| ≤ 1) ∧
    (∃ 𝓓 ⊆ (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), 𝓓.Countable ∧
      (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ⊆ closure 𝓓) ∧
    IsUniversalGlivenkoCantelli (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ∧
    HasUniversalL1Bracketing (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) ∧
    IsUniversallyL1TotallyBounded (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) := by
  have hB : HasUniversalL1Bracketing (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) :=
    fun P _ ε hε => ne_top_of_le_ne_top (hasUniversalL1Bracketing_monotoneUnitClass P ε hε)
      (bracketingNumber_mono_set range_indicator_Iic_subset_monotoneUnitClass)
  have hm := isPointwiseMeasurable_range_indicator_Iic.1
  refine ⟨hm, ?_, isPointwiseMeasurable_range_indicator_Iic.exists_countable_subset_closure,
    hB.isUniversalGlivenkoCantelli hm, hB, hB.isUniversallyL1TotallyBounded hm⟩
  rintro _ ⟨t, rfl⟩ x
  have h := range_indicator_Iic_subset_monotoneUnitClass ⟨t, rfl⟩
  rw [abs_le]
  exact ⟨by linarith [(h.2 x).1], (h.2 x).2⟩

/-- **Non-vacuity of the measurability assertion**: for every probability `P` on `ℝ` and every
`n`, `‖ℙₙ − P‖` over the half-lines is measurable on `(ℝ^∞, P^∞)`, through universal
bracketing and the dense rational half-lines. -/
theorem measurable_canonEmpiricalSup_Iic (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    Measurable (canonEmpiricalSup P (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n) :=
  universal_conditions_Iic.2.2.2.2.1.measurable_canonEmpiricalSup universal_conditions_Iic.1
    universal_conditions_Iic.2.2.1 P n

/-- The hypotheses of `isUniversalGlivenkoCantelli_tfae` are satisfiable: the theorem applies to
the half-lines on `ℝ`. -/
example (hvH : UniversalBracketingCriterion ℝ) :
    [IsUniversalGlivenkoCantelli (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)),
      HasUniversalL1Bracketing (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)),
      IsUniversallyL1TotallyBounded (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ))].TFAE :=
  isUniversalGlivenkoCantelli_tfae hvH universal_conditions_Iic.1 universal_conditions_Iic.2.1
    universal_conditions_Iic.2.2.1

end Examples

end EmpiricalProcess
