/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy
import EmpiricalProcess.Donsker.Permanence

/-!
# Permanence of the Glivenko–Cantelli property (Theorem 2.10.5, entropy form)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.2,
Theorem 2.10.5 (p. 282): if `𝓕₁, …, 𝓕ₖ` are `P`-Glivenko–Cantelli with integrable envelopes
and `φ : ℝᵏ → ℝ` is continuous, then `φ ∘ (𝓕₁, …, 𝓕ₖ)` is `P`-Glivenko–Cantelli provided it
has an integrable envelope. The book's proof (pp. 282–283) truncates at `F = F₁ ∨ ⋯ ∨ Fₖ ≤ M`,
bounds the `L₁(ℙₙ)` covering numbers of the truncated class `𝓗_M` by the product of those of
`𝓕ⱼ 1{Fⱼ ≤ M}` through Lemma 2.10.6, and applies Theorem 2.4.3 in both directions.

## Main results

* `exists_lpPackingNumber_indicator_compClass_le`: the entropy step: for every `ε > 0` there is
  `η > 0` (depending only on `φ`, `ε` and the truncation level `c`) such that
  `D(ε, 𝓗_c, L₁(ℙₙ)) ≤ ∏ⱼ D(η, 𝓕ⱼ 1{Fⱼ ≤ c}, L₁(ℙₙ))` for every sample, where
  `𝓗_c = {φ(f) 1_A : f ∈ 𝓕₁ × ⋯ × 𝓕ₖ}` and `A ⊆ {F₁ ≤ c, …, Fₖ ≤ c}`.
* `HasRandomL1Entropy.indicator_compClass`: the random `L₁` entropy condition passes from the
  truncated classes `𝓕ⱼ 1{Fⱼ ≤ c}` to `𝓗_c`.
* `isGlivenkoCantelli_compClass_of_hasRandomL1Entropy`: **Theorem 2.10.5, entropy form**: the
  random `L₁` entropy condition on the truncations of the `𝓕ⱼ` in place of the
  Glivenko–Cantelli property. This is not the book's theorem.
* `isGlivenkoCantelli_compClass_of_finite`: non-vacuity.

## Deviations from the book

* **Hypothesis.** The book assumes that each `𝓕ⱼ` is Glivenko–Cantelli and obtains the random
  entropy condition from the necessity part of Theorem 2.4.3. Here the random `L₁` entropy
  condition (`HasRandomL1Entropy`) of the truncated classes `𝓕ⱼ 1{Fⱼ ≤ M}`, `M > 0`, is
  assumed instead. For pointwise measurable classes with integrable envelopes the two
  hypotheses are equivalent by Theorem 2.4.3 (`isGlivenkoCantelli_iff_hasRandomL1Entropy`), and
  the book's form for pointwise measurable classes with measurable envelopes is
  `isGlivenkoCantelli_compClass` in `EmpiricalProcess.Donsker.GlivenkoCantelliComposition`
  (the book covers general Glivenko–Cantelli classes through Theorem 2.3.16). The entropy form
  assumes less on the envelopes: the `Fⱼ` need not be integrable (next item).
* **Envelopes.** The envelopes `Fⱼ` need only be measurable and real-valued; their integrability
  is not used (only the envelope `H` of `φ ∘ 𝓕` must be integrable).
* **Measurability.** The book first treats "appropriately measurable" classes and extends to
  general ones by separable modifications (Theorem 2.3.16). Here each `𝓕ⱼ` is pointwise
  measurable: a countable `𝓖ⱼ ⊆ 𝓕ⱼ` of measurable functions approximates every member
  pointwise. Then `φ ∘ 𝓖` approximates `φ ∘ 𝓕` pointwise by continuity of `φ`. General
  Glivenko–Cantelli classes are treated in
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral`.
* **Truncation.** The truncation set is `{∑ⱼ |Fⱼ| ≤ k + 1}` (`k ∈ ℕ`), contained in the book's
  `{F₁ ∨ ⋯ ∨ Fₖ ≤ k + 1}`; the entropy step allows any measurable set inside the latter.
* Packing numbers replace covering numbers (equivalent for every `ε`), and the explicit form of
  Lemma 2.10.6 (`exists_sum_mul_dist_comp_lt`, sup-distance on `ℝᵏ`) is used.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-! ### The entropy step -/

/-- **The entropy step of Theorem 2.10.5** (p. 282). Let `φ : ℝ^ι → ℝ` be continuous, `c ≥ 0`,
`Fⱼ` measurable envelopes of classes `𝓖ⱼ` of measurable functions, and `A` a measurable set on
which every `Fⱼ ≤ c`. For every `ε > 0` there is `η > 0` such that for every sample `x` of size
`n > 0`, `D(η, 𝓖ⱼ 1{Fⱼ ≤ c}, L₁(ℙₙ)) ≤ Nⱼ` for all `j` implies
`D(ε, {φ(g) 1_A : g ∈ ∏ 𝓖ⱼ}, L₁(ℙₙ)) ≤ ∏ⱼ Nⱼ`. -/
theorem exists_lpPackingNumber_indicator_compClass_le {𝓖 : ι → Set (𝒳 → ℝ)}
    (h𝓖m : ∀ j, ∀ g ∈ 𝓖 j, Measurable g) {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j))
    (hF : ∀ j, ∀ g ∈ 𝓖 j, ∀ z, |g z| ≤ F j z) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ)
    {c : ℝ} (hc : 0 ≤ c) {A : Set 𝒳} (hAm : MeasurableSet A) (hA : ∀ z ∈ A, ∀ j, F j z ≤ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ n : ℕ, 0 < n → ∀ (x : Fin n → 𝒳) (N : ι → ℕ),
      (∀ j, lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal η)
        (truncClass (𝓖 j) (F j) c) ≤ N j) →
      lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
        ((fun h => A.indicator h) '' compClass φ 𝓖) ≤ ∏ j, N j := by
  classical
  set K : Set (ι → ℝ) := Set.pi univ fun _ => Icc (-c) c with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨δ, hδ, hL⟩ := exists_sum_mul_dist_comp_lt hK hφ.continuousOn hε
  have hι : (0 : ℝ) < 2 * ((Fintype.card ι : ℝ) + 1) := by positivity
  refine ⟨δ / (2 * ((Fintype.card ι : ℝ) + 1)), div_pos hδ hι, fun n hn x N hN => ?_⟩
  set η : ℝ := δ / (2 * ((Fintype.card ι : ℝ) + 1)) with hηdef
  have hη : 0 < η := div_pos hδ hι
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- nets for the truncated classes
  have hnets : ∀ j, ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ truncClass (𝓖 j) (F j) c ∧
      S.card ≤ N j ∧ ∀ t ∈ truncClass (𝓖 j) (F j) c, ∃ s ∈ S,
        eLpNorm (t - s) 1 (empiricalMeasure x) ≤ ENNReal.ofReal η := fun j =>
    exists_finset_net_card_le_of_lpPackingNumber_le (hN j)
  choose S hSsub hScard hSnet using hnets
  -- measurability of the truncated members
  have htm : ∀ j, ∀ t ∈ truncClass (𝓖 j) (F j) c, Measurable t := by
    rintro j _ ⟨g, hg, rfl⟩
    exact (h𝓖m j g hg).indicator (measurableSet_le (hFm j) measurable_const)
  -- the nearest net point
  let σ : ι → (𝒳 → ℝ) → (𝒳 → ℝ) := fun j t =>
    if ht : t ∈ truncClass (𝓖 j) (F j) c then (hSnet j t ht).choose else 0
  have hσ : ∀ j, ∀ t ∈ truncClass (𝓖 j) (F j) c, σ j t ∈ S j ∧
      eLpNorm (t - σ j t) 1 (empiricalMeasure x) ≤ ENNReal.ofReal η := fun j t ht => by
    simp only [σ, ht, ↓reduceDIte]
    exact (hSnet j t ht).choose_spec
  -- a representative of each member of the composed class
  let rep : (𝒳 → ℝ) → (ι → 𝒳 → ℝ) := fun v =>
    if hv : v ∈ (fun h => A.indicator h) '' compClass φ 𝓖 then
      (hv.choose_spec.1 : hv.choose ∈ compClass φ 𝓖).choose else fun _ => 0
  have hrep : ∀ v ∈ (fun h => A.indicator h) '' compClass φ 𝓖, (∀ j, rep v j ∈ 𝓖 j) ∧
      v = A.indicator fun z => φ fun j => rep v j z := fun v hv => by
    simp only [rep, hv, ↓reduceDIte]
    have h1 := hv.choose_spec
    have h2 := (h1.1 : hv.choose ∈ compClass φ 𝓖).choose_spec
    refine ⟨fun j => h2.1 j (mem_univ j), h1.2.symm.trans ?_⟩
    congr 1
    exact h2.2.symm
  set tr : ι → (𝒳 → ℝ) → (𝒳 → ℝ) := fun j g => {z | F j z ≤ c}.indicator g with htrdef
  have htrmem : ∀ v ∈ (fun h => A.indicator h) '' compClass φ 𝓖, ∀ j,
      tr j (rep v j) ∈ truncClass (𝓖 j) (F j) c := fun v hv j =>
    mem_image_of_mem _ ((hrep v hv).1 j)
  let Ψ : (𝒳 → ℝ) → (ι → 𝒳 → ℝ) := fun v j => σ j (tr j (rep v j))
  refine lpPackingNumber_le_of_forall_finset fun R hR hsep => ?_
  have hmaps : ∀ v ∈ R, Ψ v ∈ Fintype.piFinset S := fun v hv =>
    Fintype.mem_piFinset.2 fun j => (hσ j _ (htrmem v (hR hv) j)).1
  -- `Ψ` is injective on `R`
  have hinj : Set.InjOn Ψ (R : Set (𝒳 → ℝ)) := by
    intro v hv v' hv' hΨ
    by_contra hne
    have hsepv := hsep hv hv' hne
    have hvR := hR hv
    have hv'R := hR hv'
    -- members of the composed class and their differences are measurable
    have hmv : ∀ w ∈ (fun h => A.indicator h) '' compClass φ 𝓖, Measurable w := by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact (hφ.measurable.comp (measurable_pi_iff.2 fun j =>
        h𝓖m j (g j) (hg j (mem_univ j)))).indicator hAm
    simp only at hsepv
    rw [eLpNorm_one_empiricalMeasure hn x ((hmv v hvR).sub (hmv v' hv'R))] at hsepv
    -- the truncated coordinates are `2η`-close in `L₁(ℙₙ)`
    have hclose : ∀ j, (n : ℝ)⁻¹ * ∑ i, |tr j (rep v j) (x i) - tr j (rep v' j) (x i)| ≤
        2 * η := by
      intro j
      have h1 := (hσ j _ (htrmem v hvR j)).2
      have h2 := (hσ j _ (htrmem v' hv'R j)).2
      have hΨj : σ j (tr j (rep v j)) = σ j (tr j (rep v' j)) := congr_fun hΨ j
      rw [eLpNorm_one_empiricalMeasure hn x ((htm j _ (htrmem v hvR j)).sub
        (htm j _ (Finset.mem_coe.1 ((hσ j _ (htrmem v hvR j)).1) |> hSsub j))),
        ENNReal.ofReal_le_ofReal_iff hη.le] at h1
      rw [eLpNorm_one_empiricalMeasure hn x ((htm j _ (htrmem v' hv'R j)).sub
        (htm j _ (Finset.mem_coe.1 ((hσ j _ (htrmem v' hv'R j)).1) |> hSsub j))),
        ENNReal.ofReal_le_ofReal_iff hη.le, ← hΨj] at h2
      simp only [Pi.sub_apply] at h1 h2
      have htri : ∀ i, |tr j (rep v j) (x i) - tr j (rep v' j) (x i)| ≤
          |tr j (rep v j) (x i) - σ j (tr j (rep v j)) (x i)| +
          |tr j (rep v' j) (x i) - σ j (tr j (rep v j)) (x i)| := fun i => by
        rw [abs_sub_comm (tr j (rep v' j) (x i))]
        exact abs_sub_le _ _ _
      calc (n : ℝ)⁻¹ * ∑ i, |tr j (rep v j) (x i) - tr j (rep v' j) (x i)|
          ≤ (n : ℝ)⁻¹ * ∑ i, (|tr j (rep v j) (x i) - σ j (tr j (rep v j)) (x i)| +
              |tr j (rep v' j) (x i) - σ j (tr j (rep v j)) (x i)|) := by
            gcongr with i; exact htri i
        _ = (n : ℝ)⁻¹ * ∑ i, |tr j (rep v j) (x i) - σ j (tr j (rep v j)) (x i)| +
            (n : ℝ)⁻¹ * ∑ i, |tr j (rep v' j) (x i) - σ j (tr j (rep v j)) (x i)| := by
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ η + η := add_le_add h1 h2
        _ = 2 * η := by ring
    -- the points `aᵢ = (trⱼ(gⱼ)(xᵢ))ⱼ` lie in the cube
    have hcube : ∀ w ∈ (fun h => A.indicator h) '' compClass φ 𝓖, ∀ i,
        (fun j => tr j (rep w j) (x i)) ∈ K := fun w hw i => by
      refine mem_univ_pi.2 fun j => ?_
      simp only [htrdef]
      by_cases hz : x i ∈ {z | F j z ≤ c}
      · rw [indicator_of_mem hz]
        exact abs_le.1 ((hF j _ ((hrep w hw).1 j) (x i)).trans hz)
      · rw [indicator_of_notMem hz]; exact ⟨by linarith, hc⟩
    have hsum : ∑ i ∈ Finset.univ, (n : ℝ)⁻¹ * dist (fun j => tr j (rep v j) (x i))
        (fun j => tr j (rep v' j) (x i)) < δ := by
      calc ∑ i ∈ Finset.univ, (n : ℝ)⁻¹ * dist (fun j => tr j (rep v j) (x i))
            (fun j => tr j (rep v' j) (x i))
          ≤ ∑ i, (n : ℝ)⁻¹ * ∑ j, |tr j (rep v j) (x i) - tr j (rep v' j) (x i)| := by
            gcongr with i
            refine (dist_pi_le_iff (Finset.sum_nonneg fun j _ => abs_nonneg _)).2 fun j => ?_
            rw [Real.dist_eq]
            exact Finset.single_le_sum (f := fun j =>
              |tr j (rep v j) (x i) - tr j (rep v' j) (x i)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ = ∑ j, (n : ℝ)⁻¹ * ∑ i, |tr j (rep v j) (x i) - tr j (rep v' j) (x i)| := by
            simp only [← Finset.mul_sum]
            rw [Finset.sum_comm]
        _ ≤ ∑ _j : ι, 2 * η := Finset.sum_le_sum fun j _ => hclose j
        _ = (Fintype.card ι : ℝ) * (2 * η) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < δ := by
            rw [hηdef]
            have hd : (Fintype.card ι : ℝ) * (2 * (δ / (2 * ((Fintype.card ι : ℝ) + 1)))) =
                δ * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by
              field_simp
            rw [hd]
            have : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 :=
              (div_lt_one (by positivity)).2 (by linarith)
            nlinarith
    have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hnR.ne']
    have hφsum := hL Finset.univ (fun _ => (n : ℝ)⁻¹) (fun i => fun j => tr j (rep v j) (x i))
      (fun i => fun j => tr j (rep v' j) (x i)) (fun _ _ => by positivity) hw1
      (fun i _ => hcube v hvR i) (fun i _ => hcube v' hv'R i) hsum
    -- `|v(xᵢ) − v'(xᵢ)| ≤ |φ(aᵢ) − φ(bᵢ)|`
    have hpt : ∀ i, |v (x i) - v' (x i)| ≤ dist (φ fun j => tr j (rep v j) (x i))
        (φ fun j => tr j (rep v' j) (x i)) := fun i => by
      rw [Real.dist_eq]
      conv_lhs => rw [(hrep v hvR).2, (hrep v' hv'R).2]
      by_cases hz : x i ∈ A
      · rw [indicator_of_mem hz, indicator_of_mem hz]
        have hj : ∀ w : ι → 𝒳 → ℝ, (fun j => tr j (w j) (x i)) = fun j => w j (x i) :=
          fun w => funext fun j => by
            simp only [htrdef]
            rw [indicator_of_mem (show x i ∈ {z | F j z ≤ c} from hA _ hz j)]
        rw [hj, hj]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, sub_zero, abs_zero]
        exact abs_nonneg _
    have hlt : (n : ℝ)⁻¹ * ∑ i, |v (x i) - v' (x i)| < ε := by
      refine lt_of_le_of_lt ?_ hφsum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (by positivity)
    have := hsepv.trans_le (ENNReal.ofReal_le_ofReal hlt.le)
    simp at this
  calc R.card ≤ (Fintype.piFinset S).card := Finset.card_le_card_of_injOn Ψ hmaps hinj
    _ = ∏ j, (S j).card := Fintype.card_piFinset S
    _ ≤ ∏ j, N j := Finset.prod_le_prod fun j _ => hScard j

/-- **The random entropy step of Theorem 2.10.5** (p. 282): under the hypotheses of
`exists_lpPackingNumber_indicator_compClass_le`, if every truncated class `𝓖ⱼ 1{Fⱼ ≤ c}`
satisfies the random `L₁` entropy condition, so does `{φ(g) 1_A : g ∈ ∏ 𝓖ⱼ}`. -/
theorem HasRandomL1Entropy.indicator_compClass {P : Measure 𝒳} {𝓖 : ι → Set (𝒳 → ℝ)}
    (h𝓖m : ∀ j, ∀ g ∈ 𝓖 j, Measurable g) {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j))
    (hF : ∀ j, ∀ g ∈ 𝓖 j, ∀ z, |g z| ≤ F j z) {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ)
    {c : ℝ} (hc : 0 ≤ c) {A : Set 𝒳} (hAm : MeasurableSet A) (hA : ∀ z ∈ A, ∀ j, F j z ≤ c)
    (hent : ∀ j, HasRandomL1Entropy P (EmpiricalProcess.truncClass (𝓖 j) (F j) c)) :
    HasRandomL1Entropy P ((fun h => A.indicator h) '' compClass φ 𝓖) := by
  intro ε hε δ hδ
  obtain ⟨η, hη, hD⟩ :=
    exists_lpPackingNumber_indicator_compClass_le h𝓖m hFm hF hφ hc hAm hA hε
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℝ, δ' = δ / ((Fintype.card ι : ℝ) + 1) := ⟨_, rfl⟩
  have hδ' : 0 < δ' := by rw [hδ'def]; positivity
  have hcardδ : (Fintype.card ι : ℝ) * δ' ≤ δ := by
    rw [hδ'def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsum := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hent j η hη δ' hδ'
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro x hx
  simp only [mem_iUnion, mem_ofPred_eq] at hx ⊢
  by_contra hcon
  push Not at hcon
  set m : ℕ := ⌊Real.exp (δ' * n)⌋₊ with hmdef
  have hN : ∀ j, lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal η)
      (EmpiricalProcess.truncClass (𝓖 j) (F j) c) ≤ m := fun j =>
    le_floor_of_not_lt_ofReal (Real.exp_pos _).le (not_lt.2 (hcon j))
  have h1 := hD n hn x (fun _ => m) hN
  refine absurd hx (not_lt.2 ?_)
  have hm : (m : ℝ) ≤ Real.exp (δ' * n) := Nat.floor_le (Real.exp_pos _).le
  calc ((lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε)
        ((fun h => A.indicator h) '' compClass φ 𝓖) : ℕ∞) : ℝ≥0∞)
      ≤ (((m ^ Fintype.card ι : ℕ) : ℕ∞) : ℝ≥0∞) := by
        refine ENat.toENNReal_le.2 (h1.trans (le_of_eq ?_))
        rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
    _ = ENNReal.ofReal ((m : ℝ) ^ Fintype.card ι) := by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ ≤ ENNReal.ofReal (Real.exp (δ' * n) ^ Fintype.card ι) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _)
    _ = ENNReal.ofReal (Real.exp (((Fintype.card ι : ℝ) * δ') * n)) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (δ * n)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hcardδ (Nat.cast_nonneg _)))

/-! ### Theorem 2.10.5, entropy form -/

/-- **Theorem 2.10.5, entropy form** (permanence of the Glivenko–Cantelli property, p. 282).
This is not the book's theorem: the book assumes that each `𝓕ⱼ` is `P`-Glivenko–Cantelli, while
here each truncation `𝓕ⱼ 1{Fⱼ ≤ M}` satisfies the random `L₁` entropy condition. For pointwise
measurable classes with integrable envelopes the two hypotheses are equivalent by Theorem 2.4.3,
and the book's form for pointwise measurable classes with measurable envelopes is
`isGlivenkoCantelli_compClass`, which combines this theorem with the necessity part of
Theorem 2.4.3 (the book covers general Glivenko–Cantelli classes through Theorem 2.3.16). This
form assumes less on the envelopes: the `Fⱼ` need not be integrable. Let `ι` be
finite, `φ : ℝ^ι → ℝ` continuous, and for each `j` let `𝓕ⱼ` have a measurable real-valued
envelope `Fⱼ`, contain a countable class `𝓖ⱼ` of measurable functions approximating every member
pointwise, and have truncations `𝓕ⱼ 1{Fⱼ ≤ M}` satisfying the random `L₁` entropy condition for
every `M > 0`. If `φ ∘ (𝓕ⱼ)ⱼ` has a measurable integrable envelope `H`, it is
`P`-Glivenko–Cantelli. The other deviations are listed in the module docstring. -/
theorem isGlivenkoCantelli_compClass_of_hasRandomL1Entropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 𝓖 : ι → Set (𝒳 → ℝ)} (h𝓖 : ∀ j, 𝓖 j ⊆ 𝓕 j)
    (h𝓖c : ∀ j, (𝓖 j).Countable) (h𝓖m : ∀ j, ∀ g ∈ 𝓖 j, Measurable g)
    (happrox : ∀ j, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (f z)))
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z)
    (hent : ∀ j, ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass (𝓕 j) (F j) M))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) := by
  have hsub : compClass φ 𝓖 ⊆ compClass φ 𝓕 :=
    image_mono (pi_mono fun j _ => h𝓖 j)
  have hcount : (compClass φ 𝓖).Countable := (countable_univ_pi h𝓖c).image _
  have hmeas : ∀ h ∈ compClass φ 𝓖, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩
    exact hφ.measurable.comp (measurable_pi_iff.2 fun j => h𝓖m j (g j) (hg j (mem_univ j)))
  have happ : ∀ h ∈ compClass φ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ compClass φ 𝓖) ∧
      ∀ z, Tendsto (fun m => g m z) atTop (𝓝 (h z)) := by
    rintro _ ⟨f, hf, rfl⟩
    choose g hg hpt using fun j => happrox j (f j) (hf j (mem_univ j))
    refine ⟨fun m z => φ fun j => g j m z, fun m => ⟨fun j => g j m,
      fun j _ => hg j m, rfl⟩, fun z => ?_⟩
    exact (hφ.tendsto _).comp (tendsto_pi_nhds.2 fun j => hpt j z)
  -- the truncation sets `{∑ⱼ |Fⱼ| ≤ k + 1}`
  set G : 𝒳 → ℝ := fun z => ∑ j, |F j z| with hGdef
  have hGm : Measurable G :=
    Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (hFm j)
  set A : ℕ → Set 𝒳 := fun k => {z | G z ≤ (k : ℝ) + 1} with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le hGm measurable_const
  have hA : ∀ k, ∀ z ∈ A k, ∀ j, F j z ≤ (k : ℝ) + 1 := fun k z hz j =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |F j z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans hz)
  have hAt := tendsto_integral_indicator_compl_le P hGm hHm hHi
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  -- the bounds of `φ` on the cubes
  have hbound : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ h ∈ (fun h => (A k).indicator h) '' compClass φ 𝓖,
      ∀ z, |h z| ≤ B := by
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
      exact (hF j (g j) (h𝓖 j (hg j (mem_univ j))) z).trans (hA k z hz j)
    · simp only [indicator_of_notMem hz, abs_zero]
      exact (zero_le_one).trans (le_max_right _ _)
  choose B hB hBb using hbound
  have hent_k : ∀ k : ℕ, HasRandomL1Entropy P ((fun h => (A k).indicator h) '' compClass φ 𝓖) :=
    fun k => HasRandomL1Entropy.indicator_compClass h𝓖m hFm
      (fun j g hg => hF j g (h𝓖 j hg)) hφ (hk1 k).le (hAm k) (hA k)
      fun j => (hent j _ (hk1 k)).mono (image_mono (h𝓖 j))
  have hcount_k : ∀ k, ((fun h => (A k).indicator h) '' compClass φ 𝓖).Countable :=
    fun k => hcount.image _
  have hmeas_k : ∀ k, ∀ h ∈ (fun h => (A k).indicator h) '' compClass φ 𝓖, Measurable h := by
    rintro k _ ⟨h, hh, rfl⟩
    exact (hmeas h hh).indicator (hAm k)
  have hmean_k : ∀ k, Tendsto (fun n => ∫⁻ y, empiricalSup P
      ((fun h => (A k).indicator h) '' compClass φ 𝓖) n y ∂(Measure.pi fun _ : Fin n => P))
      atTop (𝓝 0) := fun k =>
    tendsto_lintegral_empiricalSup_of_bounded P (hcount_k k) (hmeas_k k) (hB k) (hBb k)
      (hent_k k)
  have hHsub : ∀ h ∈ compClass φ 𝓖, ∀ z, |h z| ≤ H z := fun h hh => hH h (hsub hh)
  have hint : ∀ h ∈ compClass φ 𝓖, Integrable h P := fun h hh =>
    hHi.mono' (hmeas h hh).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hHsub h hh z)
  have hae := ae_tendsto_empiricalSup_of_indicator P hint hHm hHi hHsub hAm hAt fun k =>
    ae_tendsto_empiricalSup_of_bounded P (hcount_k k) (hmeas_k k) (hB k) (hBb k) (hmean_k k)
  exact isGlivenkoCantelli_of_pointwise_of_ae_tendsto P hsub hcount hmeas happ hHi hH hae

/-- **Non-vacuity of Theorem 2.10.5**: finite classes `𝓕ⱼ` of measurable functions with
measurable envelopes satisfy the hypotheses of
`isGlivenkoCantelli_compClass_of_hasRandomL1Entropy` (with `𝓖ⱼ = 𝓕ⱼ`), so for continuous `φ`
the class `φ ∘ (𝓕ⱼ)ⱼ` with a measurable integrable envelope is `P`-Glivenko–Cantelli. -/
theorem isGlivenkoCantelli_compClass_of_finite (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 : ι → Set (𝒳 → ℝ)} (h𝓕 : ∀ j, (𝓕 j).Finite) (h𝓕m : ∀ j, ∀ f ∈ 𝓕 j, Measurable f)
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z)
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) :=
  isGlivenkoCantelli_compClass_of_hasRandomL1Entropy P (fun _ => subset_rfl)
    (fun j => (h𝓕 j).countable) h𝓕m
    (fun _ f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩) hFm hF
    (fun j _ _ => hasRandomL1Entropy_of_forall_lpPackingNumber_le P fun _ _ =>
      ⟨_, fun _ _ => lpPackingNumber_le_card_of_finite ((h𝓕 j).image _)⟩)
    hφ hHm hHi hH

end EmpiricalProcess
