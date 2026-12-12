/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity

/-!
# Permanence of the Glivenko–Cantelli property for `P`-measurable classes (Theorem 2.10.5)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10.2,
Theorem 2.10.5 (p. 282): if `𝓕₁, …, 𝓕ₖ` are `P`-Glivenko–Cantelli classes with integrable
envelopes and `φ : ℝᵏ → ℝ` is continuous, then `φ ∘ (𝓕₁, …, 𝓕ₖ)` is `P`-Glivenko–Cantelli
provided it has an integrable envelope.

The first part of the book's proof (pp. 282–283) treats classes `𝓕₁, …, 𝓕ₖ` that "together
with `φ ∘ (𝓕₁, …, 𝓕ₖ)` satisfy the measurability assumptions of Theorem 2.4.3", namely
`P`-measurability (Definition 2.3.3, p. 173). This file proves that part in the book's form.

## Main results

* `IsPMeasurableClass.image_indicator`: multiplying the members of a `P`-measurable class by
  the indicator of a measurable set keeps it `P`-measurable.
* `isGlivenkoCantelli_compClass_of_isPMeasurableClass`: **Theorem 2.10.5** for `P`-measurable
  classes `𝓕ⱼ` whose composed class `φ ∘ 𝓕` is `P`-measurable.
* `isPMeasurableClass_compClass_of_ae_tendsto`: if every `𝓕ⱼ` is approximated at almost every
  sample by a countable subclass (the situation of the separable versions of §2.3.3, p. 180),
  then `φ ∘ 𝓕` is `P`-measurable for every continuous `φ`.
* `isGlivenkoCantelli_compClass_of_ae_tendsto`: **Theorem 2.10.5** for such classes, with no
  measurability assumption on `φ ∘ 𝓕`.
* A non-vacuity example with a class that is `P`-measurable but not pointwise measurable.

## The proof

As in the book. With `G = ∑ⱼ |Fⱼ|` and `A_k = {G ≤ k + 1}`:
1. Theorem 2.4.3, necessity, for `P`-measurable classes
   (`IsPMeasurableClass.hasRandomL1Entropy_truncClass`) gives the random `L₁` entropy condition
   for each `𝓕ⱼ 1{Fⱼ ≤ M}`.
2. The entropy step of Lemma 2.10.6 (`HasRandomL1Entropy.indicator_compClass`) passes it to
   `{1_B φ(f) : f ∈ ∏ 𝓕ⱼ}` for every measurable `B ⊆ A_k`, in particular to the truncations
   of `𝓗_k = {1_{A_k} φ(f)}` at `H ≤ M`.
3. `𝓗_k` is `P`-measurable (`IsPMeasurableClass.image_indicator`), so Theorem 2.4.3,
   sufficiency, for `P`-measurable classes makes it `P`-Glivenko–Cantelli, and hence
   `E*‖ℙₙ − P‖_{𝓗_k} → 0`.
4. `E*‖ℙₙ − P‖_{φ ∘ 𝓕} ≤ E*‖ℙₙ − P‖_{𝓗_k} + 2 P(H 1_{A_kᶜ})`; letting `n → ∞` and then
   `k → ∞` gives `E*‖ℙₙ − P‖_{φ ∘ 𝓕} → 0`, which is equivalent to the Glivenko–Cantelli
   property for a class with an integrable envelope (Lemma 2.4.6, p. 188, through
   `isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi`).

## Deviations from the book

* **Envelopes.** The envelopes `Fⱼ` and `H` are measurable and bound the members everywhere
  (the book: integrable envelopes, which for outer integrals allows non-measurable envelopes).
* **Measurability.** `P`-measurability of the `𝓕ⱼ` and of `φ ∘ 𝓕` is assumed, as in the first
  part of the book's proof; only the `P`-measurability of the truncated classes `𝓗_k` is used,
  and it is derived. The second part of the book's proof (general Glivenko–Cantelli classes,
  through separable versions) is `isGlivenkoCantelli_compClass_of_hasConsistentLifting` in
  `EmpiricalProcess.Donsker.GlivenkoCantelliCompositionGeneral`, which needs a consistent
  lifting; the case of pointwise measurable classes is `isGlivenkoCantelli_compClass`.
* **Truncation.** The truncation sets are `{∑ⱼ |Fⱼ| ≤ k + 1}`, inside the book's
  `{F₁ ∨ ⋯ ∨ Fₖ ≤ k + 1}`, and the last step is carried out in outer mean rather than almost
  surely.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Indicators keep `P`-measurability -/

/-- **`P`-measurability under multiplication by an indicator**: if `𝓕` is `P`-measurable
(Definition 2.3.3, p. 173) and `A` is measurable, then `{f 1_A : f ∈ 𝓕}` is `P`-measurable. On
each of the `2ⁿ` measurable sets of samples with a given pattern of membership in `A`, the
supremum `sup_f |∑ eᵢ 1_A(xᵢ) f(xᵢ)|` is the supremum of Definition 2.3.3 for `𝓕` with the
coefficients `eᵢ 1_A(xᵢ)`, which are constant there. -/
theorem IsPMeasurableClass.image_indicator {P : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (h : IsPMeasurableClass P 𝓕) {A : Set 𝒳} (hA : MeasurableSet A) :
    IsPMeasurableClass P ((fun f => A.indicator f) '' 𝓕) := by
  classical
  refine ⟨?_, fun n e => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (h.1 f hf).indicator hA
  set S : (Fin n → Bool) → Set (Fin n → 𝒳) := fun s =>
    ⋂ i, (fun x : Fin n → 𝒳 => x i) ⁻¹' (if s i then A else Aᶜ) with hSdef
  have hSm : ∀ s, MeasurableSet (S s) := fun s =>
    MeasurableSet.iInter fun i => measurable_pi_apply i (by split_ifs; exacts [hA, hA.compl])
  set p : (Fin n → 𝒳) → (Fin n → Bool) := fun x i => decide (x i ∈ A) with hpdef
  have hpS : ∀ x, x ∈ S (p x) := fun x => by
    simp only [hSdef, hpdef, mem_iInter, mem_preimage]
    intro i
    by_cases hi : x i ∈ A
    · simp [hi]
    · simp [hi]
  have hSp : ∀ s x, x ∈ S s → s = p x := fun s x hx => by
    funext i
    have hxi := mem_iInter.1 hx i
    simp only [mem_preimage] at hxi
    simp only [hpdef]
    cases hs : s i
    · rw [hs] at hxi
      simp only [Bool.false_eq_true, ↓reduceIte, mem_compl_iff] at hxi
      simp [hxi]
    · rw [hs] at hxi
      simp only [↓reduceIte] at hxi
      simp [hxi]
  set G : (Fin n → Bool) → (Fin n → 𝒳) → ℝ≥0∞ := fun s x =>
    ⨆ f ∈ 𝓕, ‖∑ i, (if s i then e i else 0) * f (x i)‖ₑ with hGdef
  have hG : ∀ s, AEMeasurable (G s) (Measure.pi fun _ => P) := fun s =>
    h.2 n fun i => if s i then e i else 0
  have heq : (fun x : Fin n → 𝒳 => ⨆ f ∈ (fun f => A.indicator f) '' 𝓕,
      ‖∑ i, e i * f (x i)‖ₑ) = fun x => ∑ s, (S s).indicator (G s) x := by
    funext x
    rw [Finset.sum_eq_single (p x) (fun s _ hs => indicator_of_notMem
      (fun hx => hs (hSp s x hx)) _) (fun h => absurd (Finset.mem_univ _) h),
      indicator_of_mem (hpS x), iSup_image]
    refine iSup_congr fun f => iSup_congr fun _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i ∈ A
    · simp [hpdef, hi]
    · simp [hpdef, hi]
  rw [heq]
  exact Finset.aemeasurable_fun_sum _ fun s _ => (hG s).indicator (hSm s)

/-! ### Theorem 2.10.5 for `P`-measurable classes -/

/-- If `uₙ ≤ vₖₙ + wₖ` eventually in `n` for every `k`, with `vₖₙ → 0` as `n → ∞` and `wₖ → 0`,
then `uₙ → 0`. -/
private theorem tendsto_zero_of_le_add_const {u : ℕ → ℝ≥0∞} {v : ℕ → ℕ → ℝ≥0∞}
    {w : ℕ → ℝ≥0∞} (h : ∀ k, ∀ᶠ n in atTop, u n ≤ v k n + w k)
    (hv : ∀ k, Tendsto (v k) atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  have hr2 : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := (hw.eventually (gt_mem_nhds hr2)).exists
  filter_upwards [h k, ENNReal.tendsto_nhds_zero.1 (hv k) _ hr2] with n h1 h2
  calc u n ≤ v k n + w k := h1
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h2 hk.le
    _ = ENNReal.ofReal (r / 2 + r / 2) := (ENNReal.ofReal_add (by positivity)
        (by positivity)).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ η := hrη.le

variable {ι : Type*} [Fintype ι]

/-- **Theorem 2.10.5** (permanence of the Glivenko–Cantelli property, p. 282) for `P`-measurable
classes, the measurable case of the book's proof (pp. 282–283). Let `ι` be finite,
`φ : ℝ^ι → ℝ` continuous, and for each `j` let `𝓕ⱼ` be a `P`-measurable (Definition 2.3.3,
p. 173) `P`-Glivenko–Cantelli class with a measurable envelope `Fⱼ`, `P Fⱼ < ∞`. If
`φ ∘ (𝓕ⱼ)ⱼ` is `P`-measurable and has a measurable envelope `H` with `P H < ∞`, it is
`P`-Glivenko–Cantelli. Deviations from the book: the envelopes are measurable; see the module
docstring. -/
theorem isGlivenkoCantelli_compClass_of_isPMeasurableClass (P : Measure 𝒳)
    [IsProbabilityMeasure P] {𝓕 : ι → Set (𝒳 → ℝ)} (h𝓕 : ∀ j, IsPMeasurableClass P (𝓕 j))
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) P)
    (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z) (hGC : ∀ j, IsGlivenkoCantelli P (𝓕 j))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) (hφ𝓕 : IsPMeasurableClass P (compClass φ 𝓕))
    {H : 𝒳 → ℝ} (hHm : Measurable H) (hHi : Integrable H P)
    (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) := by
  have h𝓕m : ∀ j, ∀ f ∈ 𝓕 j, Measurable f := fun j => (h𝓕 j).1
  have hent : ∀ j, ∀ M : ℝ, HasRandomL1Entropy P (truncClass (𝓕 j) (F j) M) := fun j M =>
    (h𝓕 j).hasRandomL1Entropy_truncClass (hFm j) (hFi j) (hF j) (hGC j) M
  have hint : ∀ h ∈ compClass φ 𝓕, Integrable h P := fun h hh =>
    integrable_of_measurable_of_abs_le (hφ𝓕.1 h hh) hHi (hH h hh)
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
  have hk1 : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) + 1 := fun k => by positivity
  -- the truncated composed classes
  set 𝓗 : ℕ → Set (𝒳 → ℝ) := fun k => (fun h => (A k).indicator h) '' compClass φ 𝓕
    with h𝓗def
  have h𝓗P : ∀ k, IsPMeasurableClass P (𝓗 k) := fun k => hφ𝓕.image_indicator (hAm k)
  have h𝓗H : ∀ k, ∀ h ∈ 𝓗 k, ∀ z, |h z| ≤ H z := by
    rintro k _ ⟨h, hh, rfl⟩ z
    show |(A k).indicator h z| ≤ H z
    by_cases hz : z ∈ A k
    · rw [indicator_of_mem hz]; exact hH h hh z
    · rw [indicator_of_notMem hz, abs_zero]; exact (abs_nonneg _).trans (hH h hh z)
  have h𝓗ent : ∀ k, ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass (𝓗 k) H M) := by
    intro k M _
    have hB : MeasurableSet ({z | H z ≤ M} ∩ A k) :=
      (measurableSet_le hHm measurable_const).inter (hAm k)
    refine (HasRandomL1Entropy.indicator_compClass h𝓕m hFm hF hφ (hk1 k) hB
      (fun z hz => hA k z hz.2) fun j => hent j _).mono ?_
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, by simp only [indicator_indicator]⟩
  have h𝓗GC : ∀ k, IsGlivenkoCantelli P (𝓗 k) := fun k =>
    (h𝓗P k).isGlivenkoCantelli_of_hasRandomL1Entropy hHm hHi (h𝓗H k) (h𝓗ent k)
  have h𝓗int : ∀ k, ∀ h ∈ 𝓗 k, Integrable h P := fun k h hh =>
    integrable_of_measurable_of_abs_le ((h𝓗P k).1 h hh) hHi (h𝓗H k h hh)
  have h𝓗mean : ∀ k, Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (empiricalSup P (𝓗 k) n)) atTop (𝓝 0) := fun k =>
    (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi (h𝓗int k) hHi (h𝓗H k)).1 (h𝓗GC k)
  -- the bound in outer mean
  refine (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi hint hHi hH).2 ?_
  have hH0 : ∀ z, 0 ≤ H z ∨ compClass φ 𝓕 = ∅ := fun z => by
    rcases (compClass φ 𝓕).eq_empty_or_nonempty with he | ⟨h, hh⟩
    · exact Or.inr he
    · exact Or.inl ((abs_nonneg _).trans (hH h hh z))
  rcases (compClass φ 𝓕).eq_empty_or_nonempty with hempty | hne
  · refine tendsto_const_nhds.congr fun n => ?_
    symm
    refine le_antisymm ((outerLIntegral_mono (T := fun _ => 0) fun y => ?_).trans ?_) zero_le
    · simp [empiricalSup, hempty]
    · exact (outerLIntegral_le_lintegral measurable_const fun _ => le_rfl).trans (by simp)
  have hH0' : ∀ z, 0 ≤ H z := fun z => (hH0 z).resolve_right hne.ne_empty
  have hc : Tendsto (fun k => 2 * ENNReal.ofReal (∫ z, (A k)ᶜ.indicator H z ∂P)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal hAt)
      (Or.inr ENNReal.ofNat_ne_top)
    rwa [ENNReal.ofReal_zero, mul_zero] at this
  refine tendsto_zero_of_le_add_const (fun k => ?_) h𝓗mean hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  set T : ℕ → 𝒳 → ℝ := fun k => (A k)ᶜ.indicator H with hTdef
  have hT0 : ∀ z, 0 ≤ T k z := fun z => indicator_nonneg (fun z _ => hH0' z) z
  have hTm : Measurable (T k) := hHm.indicator (hAm k).compl
  have hTi : Integrable (T k) P := hHi.indicator (hAm k).compl
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hofReal : ∀ y : Fin n → 𝒳, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, T k (y i) +
      ∫ z, T k z ∂P) = (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (T k (y i)) +
        ENNReal.ofReal (∫ z, T k z ∂P) := by
    intro y
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => hT0 (y i))) (integral_nonneg hT0),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hnR,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => hT0 (y i)]
  have hmeas : Measurable fun y : Fin n → 𝒳 =>
      (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (T k (y i)) + ENNReal.ofReal (∫ z, T k z ∂P) :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp (hTm.comp (measurable_pi_apply i)))).add measurable_const
  calc outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P (compClass φ 𝓕) n)
      ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y =>
          empiricalSup P (𝓗 k) n y + ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (T k (y i)) +
            ENNReal.ofReal (∫ z, T k z ∂P))) := outerLIntegral_mono fun y => by
        rw [← hofReal]
        exact empiricalSup_le_indicator_add P hint hHi hH (hAm k) n y
    _ ≤ outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P (𝓗 k) n) +
          outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y =>
            (n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (T k (y i)) +
              ENNReal.ofReal (∫ z, T k z ∂P)) := outerLIntegral_add_le _ _
    _ = outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P (𝓗 k) n) +
          2 * ENNReal.ofReal (∫ z, (A k)ᶜ.indicator H z ∂P) := by
        rw [outerLIntegral_eq_lintegral_of_aemeasurable hmeas.aemeasurable,
          lintegral_add_right _ measurable_const,
          lintegral_pi_mean P (q := fun z => ENNReal.ofReal (T k z))
            (ENNReal.measurable_ofReal.comp hTm) hn, lintegral_const,
          measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal hTi
            (Eventually.of_forall hT0), two_mul]

/-! ### Classes approximated at almost every sample -/

/-- **`P`-measurability of composed classes**: let each `𝓕ⱼ` consist of measurable functions and
contain a countable `𝓖ⱼ` such that, for every `n`, off a `Pⁿ`-null set of samples every member
of `𝓕ⱼ` is the limit at the sample points of a sequence in `𝓖ⱼ` (as for the pointwise separable
versions of §2.3.3, p. 180). Then for continuous `φ` the class `φ ∘ (𝓕ⱼ)ⱼ` is `P`-measurable
(Definition 2.3.3, p. 173), through `isPMeasurableClass_of_ae_tendsto`. -/
theorem isPMeasurableClass_compClass_of_ae_tendsto {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 𝓖 : ι → Set (𝒳 → ℝ)} (h𝓕m : ∀ j, ∀ f ∈ 𝓕 j, Measurable f) (h𝓖 : ∀ j, 𝓖 j ⊆ 𝓕 j)
    (h𝓖c : ∀ j, (𝓖 j).Countable)
    (happrox : ∀ j, ∀ n : ℕ, ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧
      ∀ x ∉ N, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
        ∀ i, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) :
    IsPMeasurableClass P (compClass φ 𝓕) := by
  classical
  have hmeas : ∀ h ∈ compClass φ 𝓕, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩
    exact hφ.measurable.comp (measurable_pi_iff.2 fun j => h𝓕m j (f j) (hf j (mem_univ j)))
  refine isPMeasurableClass_of_ae_tendsto hmeas (image_mono (pi_mono fun j _ => h𝓖 j))
    ((countable_univ_pi h𝓖c).image _) fun n => ?_
  choose N hN0 hN using fun j => happrox j n
  refine ⟨⋃ j, N j, measure_iUnion_null hN0, fun x hx => ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hxj : ∀ j, x ∉ N j := fun j h => hx (mem_iUnion.2 ⟨j, h⟩)
  choose g hg hgt using fun j => hN j x (hxj j) (f j) (hf j (mem_univ j))
  refine ⟨fun m z => φ fun j => g j m z, fun m => ⟨fun j => g j m, fun j _ => hg j m, rfl⟩,
    fun i => ?_⟩
  exact (hφ.tendsto _).comp (tendsto_pi_nhds.2 fun j => hgt j i)

/-- **Theorem 2.10.5** (p. 282) for classes approximated at almost every sample by countable
subclasses, which includes the pointwise separable versions of §2.3.3 (p. 180) used in the
second part of the book's proof (p. 283). Each `𝓕ⱼ` consists of measurable functions, is
`P`-Glivenko–Cantelli with a measurable envelope `Fⱼ`, `P Fⱼ < ∞`, and contains a countable
`𝓖ⱼ` approximating its members at the points of almost every sample; `φ` is continuous and
`φ ∘ (𝓕ⱼ)ⱼ` has a measurable envelope `H`, `P H < ∞`. Then `φ ∘ (𝓕ⱼ)ⱼ` is
`P`-Glivenko–Cantelli. No measurability of the composed class is assumed: it is derived
(`isPMeasurableClass_compClass_of_ae_tendsto`). -/
theorem isGlivenkoCantelli_compClass_of_ae_tendsto (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓕 𝓖 : ι → Set (𝒳 → ℝ)} (h𝓕m : ∀ j, ∀ f ∈ 𝓕 j, Measurable f) (h𝓖 : ∀ j, 𝓖 j ⊆ 𝓕 j)
    (h𝓖c : ∀ j, (𝓖 j).Countable)
    (happrox : ∀ j, ∀ n : ℕ, ∃ N : Set (Fin n → 𝒳), Measure.pi (fun _ : Fin n => P) N = 0 ∧
      ∀ x ∉ N, ∀ f ∈ 𝓕 j, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖 j) ∧
        ∀ i, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))))
    {F : ι → 𝒳 → ℝ} (hFm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) P)
    (hF : ∀ j, ∀ f ∈ 𝓕 j, ∀ z, |f z| ≤ F j z) (hGC : ∀ j, IsGlivenkoCantelli P (𝓕 j))
    {φ : (ι → ℝ) → ℝ} (hφ : Continuous φ) {H : 𝒳 → ℝ} (hHm : Measurable H)
    (hHi : Integrable H P) (hH : ∀ h ∈ compClass φ 𝓕, ∀ z, |h z| ≤ H z) :
    IsGlivenkoCantelli P (compClass φ 𝓕) :=
  isGlivenkoCantelli_compClass_of_isPMeasurableClass P
    (fun j => isPMeasurableClass_of_ae_tendsto (h𝓕m j) (h𝓖 j) (h𝓖c j) (happrox j))
    hFm hFi hF hGC hφ (isPMeasurableClass_compClass_of_ae_tendsto h𝓕m h𝓖 h𝓖c happrox hφ)
    hHm hHi hH

/-! ### Non-vacuity -/

/-- The spikes `diracSpikes` (the indicators of `{t}`, `t > 0`, and `0`) are approximated by
`{0}` at almost every sample under the point mass at `0`. -/
theorem diracSpikes_ae_tendsto (n : ℕ) :
    ∃ N : Set (Fin n → ℝ), Measure.pi (fun _ : Fin n => Measure.dirac (0 : ℝ)) N = 0 ∧
      ∀ x ∉ N, ∀ f ∈ diracSpikes, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ ({0} : Set (ℝ → ℝ))) ∧
        ∀ i, Tendsto (fun m => g m (x i)) atTop (𝓝 (f (x i))) := by
  obtain ⟨N, hN0, hN⟩ := isPointwiseSeparableLp_diracSpikes.2.2 n
  refine ⟨N, hN0, fun x hx f hf => ?_⟩
  obtain ⟨g, hg, -, hgt⟩ := hN x hx f hf
  exact ⟨g, hg, hgt⟩

/-- **Non-vacuity of the hypotheses of Theorem 2.10.5 for `P`-measurable classes**: under the
point mass at `0`, the class `diracSpikes` is `P`-measurable and `P`-Glivenko–Cantelli, and it is
not pointwise measurable (informally: a countable subclass cannot approximate `1_{{t}}` at `t` for
uncountably many `t > 0`; see the docstring of `diracSpikes`). Composed with the continuous
`φ(t) = t²` it satisfies all hypotheses of `isGlivenkoCantelli_compClass_of_ae_tendsto`. The
conclusion is degenerate: under `δ₀` almost every sample is `0`, where `ℙₙ = P` on the class. -/
example : IsGlivenkoCantelli (Measure.dirac (0 : ℝ))
    (compClass (fun v : Unit → ℝ => v () ^ 2) fun _ => diracSpikes) := by
  have hsq : ∀ h ∈ compClass (fun v : Unit → ℝ => v () ^ 2) (fun _ : Unit => diracSpikes),
      ∀ z, |h z| ≤ (fun _ => (1 : ℝ)) z := by
    rintro _ ⟨f, hf, rfl⟩ z
    have h1 := abs_le_one_of_mem_diracSpikes (hf () (mem_univ _)) z
    simp only [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h1
  exact isGlivenkoCantelli_compClass_of_ae_tendsto _
    (fun _ _ hf => measurable_of_mem_diracSpikes hf)
    (fun _ => singleton_subset_iff.2 (mem_insert _ _)) (fun _ => countable_singleton _)
    (fun _ => diracSpikes_ae_tendsto) (fun _ => measurable_const)
    (fun _ => integrable_const (1 : ℝ)) (fun _ _ hf => abs_le_one_of_mem_diracSpikes hf)
    (fun _ => isGlivenkoCantelli_diracSpikes) (by fun_prop) measurable_const
    (integrable_const 1) hsq

end EmpiricalProcess
