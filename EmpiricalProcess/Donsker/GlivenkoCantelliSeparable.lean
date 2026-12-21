/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliComposition
import EmpiricalProcess.Donsker.GlivenkoCantelliReverse
import EmpiricalProcess.Donsker.SeparableVersion
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Glivenko–Cantelli classes that are pointwise separable; Problem 2.4.11

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4:
Theorem 2.4.3 (p. 186) and Lemma 2.4.6 (p. 188) for classes that are pointwise separable
relative to `L₁(P)` (§2.3.3, p. 180), and Problem 2.4.11 (p. 191).

A class `𝓕` is pointwise separable relative to `L₁(P)` with separant `𝓖`
(`IsPointwiseSeparableLp P 1 𝓕 𝓖`) if `𝓖 ⊆ 𝓕` is countable and, off a `Pⁿ`-null set of samples
`(x₁, …, xₙ)`, every `f ∈ 𝓕` is the `L₁(P)` limit of a sequence in `𝓖` that also converges at
`x₁, …, xₙ`. The sequence may depend on the sample. Pointwise measurable classes with an
integrable envelope (Example 2.3.4, p. 174) are the case in which the approximation holds at
every point (`IsPointwiseMeasurable.isPointwiseSeparableLp_one`).

## Main results

* `isGlivenkoCantelli_of_ae_le`: a class with integrable members is `P`-Glivenko–Cantelli if
  `‖ℙₙ − P‖_𝓕` has measurable majorants off a single null set, tending to zero almost surely.
* `IsGlivenkoCantelli.image_of_ae_eq`: replacing the members of a countable subclass of a
  Glivenko–Cantelli class by almost everywhere equal functions gives a Glivenko–Cantelli class;
  `boundedModification`: a measurable modification bounded by a given envelope.
* `IsPointwiseSeparableLp.ae_canonEmpiricalSup_eq`, `IsPointwiseSeparableLp.ae_empiricalSup_eq`:
  `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖` almost surely.
* `IsPointwiseSeparableLp.isGlivenkoCantelli_iff`: `𝓕` is Glivenko–Cantelli if and only if its
  separant is.
* `IsPointwiseSeparableLp.tendsto_lintegral_and_ae_tendsto_empiricalSup`,
  `IsPointwiseSeparableLp.isGlivenkoCantelli_of_hasRandomL1Entropy`,
  `IsPointwiseSeparableLp.hasRandomL1Entropy_truncClass`,
  `IsPointwiseSeparableLp.isGlivenkoCantelli_iff_hasRandomL1Entropy`: **Theorem 2.4.3** for
  pointwise separable classes; `IsPointwiseSeparableLp.tendsto_lintegral_empiricalSup`: its
  convergence in mean.
* `IsPointwiseSeparableLp.ae_le_condExp_canonEmpiricalSup`: **Lemma 2.4.6** for pointwise
  separable classes; `IsPointwiseSeparableLp.isGlivenkoCantelli_iff_isWeakGlivenkoCantelli`:
  weak and almost sure Glivenko–Cantelli coincide for them (p. 187).
* `lpPackingNumber_le_of_forall_exists_lt`, `HasRandomL1Entropy.of_ae_approx`: packing numbers
  and the random entropy condition under approximation.
* `IsGlivenkoCantelli.exists_finset_l1Net`: **Problem 2.4.11**, first assertion: a
  Glivenko–Cantelli class with an integrable envelope is totally bounded in `L₁(P)`;
  `IsGlivenkoCantelli.isSeparableLp_one`: it is separable in `L₁(P)`.

## Deviations from the book

* **Measurability.** Theorem 2.4.3 is stated in the book for `P`-measurable classes
  (Definition 2.3.3, p. 173), Lemma 2.4.6 for classes of measurable functions through measurable
  covers. Here the class is pointwise separable relative to `L₁(P)` (approximation off
  sample-dependent null sets), which includes the pointwise measurable classes treated in
  `EmpiricalProcess.Donsker.GlivenkoCantelliEntropy`, `GlivenkoCantelliNecessity` and
  `GlivenkoCantelliReverse`, but not every `P`-measurable class. The envelope is measurable
  where `{F ≤ M}` must be measurable (Theorem 2.4.3), and only integrable in Lemma 2.4.6 and the
  weak-to-strong upgrade. The other deviations are those of the pointwise measurable forms.
* **Problem 2.4.11.** The book's hypothesis is `‖P‖_𝓕 < ∞`; its hint obtains an integrable
  envelope from Problem 2.4.1; here an integrable envelope is assumed (it need not be
  measurable). The hint obtains that `|𝓕 − 𝓕|` is Glivenko–Cantelli from
  Dudley (1998); it notes that Theorem 2.10.5 would also give this, but its proof uses the
  present problem. Here the argument uses neither: if `𝓕` had an infinite `ε`-separated sequence in
  `L₁(P)`, a measurable modification of that countable subclass would be Glivenko–Cantelli
  (`IsGlivenkoCantelli.image_of_ae_eq`), hence so would the absolute differences of its members
  (Theorem 2.10.5 for countable classes, `isGlivenkoCantelli_compClass`), and at one sample of
  size `n` the `L₁(ℙₙ)` distances would stay above `2ε/3` for infinitely many points of a
  bounded subset of `ℝⁿ`. The second
  assertion (total boundedness in `L_r(P)` under an `L_r(P)` envelope), Problem 2.4.1 and the
  book's form of the first assertion are in `EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Almost sure majorants and measurable modifications -/

section Majorants

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- A property of the first `n` observations that holds `Pⁿ`-almost surely holds
`P^∞`-almost surely on the canonical space. -/
theorem ae_canonLaw_of_ae_pi {n : ℕ} {p : (Fin n → 𝒳) → Prop}
    (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P), p x) :
    ∀ᵐ ω ∂canonLaw P, p fun i : Fin n => ω i := by
  have hmap := map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P)
    (map_canonSample P) n
  have hm : Measurable fun ω : ℕ → 𝒳 => fun i : Fin n => canonSample (i : ℕ) ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample _
  rw [← hmap] at h
  exact ae_of_ae_map hm.aemeasurable h

/-- **Glivenko–Cantelli from almost sure majorants**: if the members of `𝓗` are integrable and
measurable maps `Dₙ` with `Dₙ → 0` almost surely dominate `‖ℙₙ − P‖_𝓗` for all `n` off a single
null set, then `𝓗` is `P`-Glivenko–Cantelli (Definition 1.9.1 (iii), p. 53: the majorants are
modified to be `∞` on a measurable null set). -/
theorem isGlivenkoCantelli_of_ae_le {𝓗 : Set (𝒳 → ℝ)} (hint : ∀ h ∈ 𝓗, Integrable h P)
    {D : ℕ → (ℕ → 𝒳) → ℝ≥0∞} (hDm : ∀ n, Measurable (D n))
    (hle : ∀ᵐ ω ∂canonLaw P, ∀ n, canonEmpiricalSup P 𝓗 n ω ≤ D n ω)
    (hD : ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => D n ω) atTop (𝓝 0)) :
    IsGlivenkoCantelli P 𝓗 := by
  classical
  set B := {ω : ℕ → 𝒳 | ¬ ∀ n, canonEmpiricalSup P 𝓗 n ω ≤ D n ω} with hBdef
  set Z := toMeasurable (canonLaw P) B with hZdef
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : canonLaw P Z = 0 := by rw [hZdef, measure_toMeasurable]; exact ae_iff.1 hle
  refine ⟨hint, fun n => Z.piecewise (fun _ => ⊤) (D n), fun n => ?_, fun n ω => ?_, ?_⟩
  · exact Measurable.piecewise hZm measurable_const (hDm n)
  · dsimp only
    by_cases hω : ω ∈ Z
    · rw [Set.piecewise_eq_of_mem _ _ _ hω]; exact le_top
    · rw [Set.piecewise_eq_of_notMem _ _ _ hω]
      have hωB : ω ∉ B := fun h => hω (subset_toMeasurable _ _ h)
      simp only [hBdef, Set.mem_ofPred_eq, not_not] at hωB
      exact hωB n
  · filter_upwards [hD, measure_eq_zero_iff_ae_notMem.1 hZ0] with ω hω hωZ
    simpa only [Set.piecewise_eq_of_notMem _ _ _ hωZ] using hω

/-- **Almost everywhere modifications of a countable subclass**: if `𝓕` is
`P`-Glivenko–Cantelli, `𝓒 ⊆ 𝓕` is countable and `σ g = g` almost everywhere for `g ∈ 𝓒`, then
`σ '' 𝓒` is `P`-Glivenko–Cantelli. Almost surely the observations avoid the countably many
null sets where some `σ g` and `g` differ. -/
theorem IsGlivenkoCantelli.image_of_ae_eq {𝓕 𝓒 : Set (𝒳 → ℝ)} (hGC : IsGlivenkoCantelli P 𝓕)
    (h𝓒 : 𝓒 ⊆ 𝓕) (h𝓒c : 𝓒.Countable) {σ : (𝒳 → ℝ) → 𝒳 → ℝ}
    (hσ : ∀ g ∈ 𝓒, σ g =ᵐ[P] g) : IsGlivenkoCantelli P (σ '' 𝓒) := by
  obtain ⟨hint, Δ, hΔm, hΔ, hae⟩ := hGC
  have : Countable 𝓒 := h𝓒c.to_subtype
  have hcoord : ∀ᵐ ω ∂canonLaw P, ∀ g : 𝓒, ∀ j : ℕ, σ g (ω j) = (g : 𝒳 → ℝ) (ω j) :=
    ae_all_iff.2 fun g => ae_forall_coord_of_ae (hσ g g.2)
  refine isGlivenkoCantelli_of_ae_le ?_ hΔm ?_ hae
  · rintro _ ⟨g, hg, rfl⟩
    exact (integrable_congr (hσ g hg)).2 (hint g (h𝓒 hg))
  · filter_upwards [hcoord] with ω hω n
    show (⨆ h ∈ σ '' 𝓒, ENNReal.ofReal |empDev P canonSample n h ω|) ≤ _
    refine (iSup₂_le fun h hh => ?_).trans (hΔ n ω)
    obtain ⟨g, hg, rfl⟩ := hh
    have hdev : empDev P canonSample n (σ g) ω = empDev P canonSample n g ω := by
      unfold empDev
      rw [integral_congr_ae (hσ g hg)]
      congr 2
      exact Finset.sum_congr rfl fun i _ => hω ⟨g, hg⟩ i
    rw [hdev]
    exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
      ENNReal.ofReal |empDev P canonSample n f ω|) g (h𝓒 hg) le_rfl

end Majorants

section Modification

variable {P : Measure 𝒳}

/-- A measurable modification of `g` bounded by `E`: an almost everywhere measurable `g` is
replaced by a measurable function equal to it almost everywhere, set to `0` where that function
exceeds `E` in absolute value. -/
noncomputable def boundedModification (P : Measure 𝒳) (E g : 𝒳 → ℝ) : 𝒳 → ℝ :=
  open Classical in
  if hg : AEMeasurable g P then fun z => if |hg.mk g z| ≤ E z then hg.mk g z else 0 else g

theorem measurable_boundedModification {E g : 𝒳 → ℝ} (hEm : Measurable E)
    (hg : AEMeasurable g P) : Measurable (boundedModification P E g) := by
  simp only [boundedModification, hg, ↓reduceDIte]
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg.measurable_mk) hEm)
    hg.measurable_mk measurable_const

theorem boundedModification_ae_eq {E g : 𝒳 → ℝ} (hg : AEMeasurable g P)
    (hgE : ∀ᵐ z ∂P, |g z| ≤ E z) : boundedModification P E g =ᵐ[P] g := by
  simp only [boundedModification, hg, ↓reduceDIte]
  filter_upwards [hg.ae_eq_mk, hgE] with z hz hzE
  rw [← hz]
  simp [hzE]

theorem abs_boundedModification_le {E g : 𝒳 → ℝ} (hg : AEMeasurable g P)
    (hE0 : ∀ z, 0 ≤ E z) (z : 𝒳) : |boundedModification P E g z| ≤ E z := by
  simp only [boundedModification, hg, ↓reduceDIte]
  split_ifs with h
  · exact h
  · rw [abs_zero]; exact hE0 z

end Modification

/-! ### Packing numbers under approximation -/

section Packing

variable {α : Type*} [MeasurableSpace α]

/-- If every member of `𝓐` is approximated arbitrarily well in `L_r(Q)`, `r ≥ 1`, by members of
`𝓑`, then `D(ε, 𝓐, L_r(Q)) ≤ D(ε/2, 𝓑, L_r(Q))`. -/
theorem lpPackingNumber_le_of_forall_exists_lt {r : ℝ≥0∞} (hr : 1 ≤ r) {Q : Measure α}
    {𝓐 𝓑 : Set (α → ℝ)}
    (happ : ∀ a ∈ 𝓐, ∀ η : ℝ, 0 < η → ∃ b ∈ 𝓑, eLpNorm (a - b) r Q < ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber r Q (ENNReal.ofReal ε) 𝓐 ≤
      lpPackingNumber r Q (ENNReal.ofReal (ε / 2)) 𝓑 := by
  classical
  rcases eq_top_or_lt_top (lpPackingNumber r Q (ENNReal.ofReal (ε / 2)) 𝓑) with htop | hlt
  · rw [htop]; exact le_top
  obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.1 hlt.ne
  rw [← hM]
  refine lpPackingNumber_le_of_forall_finset fun S hS hsep => ?_
  have hchoice : ∀ a, ∃ b, a ∈ 𝓐 → b ∈ 𝓑 ∧ eLpNorm (a - b) r Q < ENNReal.ofReal (ε / 4) :=
    fun a => by
      by_cases ha : a ∈ 𝓐
      · obtain ⟨b, hb, hab⟩ := happ a ha (ε / 4) (by positivity)
        exact ⟨b, fun _ => ⟨hb, hab⟩⟩
      · exact ⟨a, fun h => absurd h ha⟩
  choose β hβ using hchoice
  have hkey : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
      ENNReal.ofReal (ε / 2) < eLpNorm (β a - β a') r Q := by
    intro a ha a' ha' hne
    have h1 := hsep (Finset.mem_coe.2 ha) (Finset.mem_coe.2 ha') hne
    have hA := hS (Finset.mem_coe.2 ha)
    have hA' := hS (Finset.mem_coe.2 ha')
    obtain ⟨hb, hab⟩ := hβ a hA
    obtain ⟨hb', hab'⟩ := hβ a' hA'
    by_contra hle
    push Not at hle
    have e : a - a' = (a - β a) + (β a - β a') + (β a' - a') := by abel
    have htri : eLpNorm (a - a') r Q ≤
        eLpNorm (a - β a) r Q + eLpNorm (β a - β a') r Q + eLpNorm (β a' - a') r Q := by
      rw [e]
      exact (eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) le_rfl)
    have h3 : eLpNorm (β a' - a') r Q ≤ ENNReal.ofReal (ε / 4) := by
      rw [eLpNorm_sub_comm]; exact hab'.le
    have hsum : eLpNorm (a - a') r Q ≤ ENNReal.ofReal ε := by
      calc eLpNorm (a - a') r Q
          ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) :=
            htri.trans (add_le_add (add_le_add hab.le hle) h3)
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    exact absurd h1 (not_lt.2 hsum)
  have hinj : Set.InjOn β (S : Set (α → ℝ)) := by
    intro a ha a' ha' h
    by_contra hne
    have := hkey a ha a' ha' hne
    rw [h, sub_self, eLpNorm_zero] at this
    exact absurd this (not_lt.2 zero_le)
  have himg : ((S.image β : Finset (α → ℝ)) : Set (α → ℝ)) ⊆ 𝓑 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact (hβ a (hS (Finset.mem_coe.2 ha))).1
  have hsep' : ((S.image β : Finset (α → ℝ)) : Set (α → ℝ)).Pairwise
      fun f g => ENNReal.ofReal (ε / 2) < eLpNorm (f - g) r Q := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hkey a ha a' ha' fun h => hxy (h ▸ rfl)
  have hle : ((S.image β).card : ℕ∞) ≤ lpPackingNumber r Q (ENNReal.ofReal (ε / 2)) 𝓑 := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    unfold lpPackingNumber
    exact le_iSup_of_le _ (le_iSup_of_le himg (le_iSup_of_le hsep' le_rfl))
  rw [← hM, Finset.card_image_of_injOn hinj] at hle
  exact_mod_cast hle

/-- **The random entropy condition under approximation at the sample**: if `𝓑` satisfies the
random `L₁` entropy condition and, for each `n > 0` and `Pⁿ`-almost every sample, every member of
`𝓐` is approximated arbitrarily well in `L₁(ℙₙ)` by members of `𝓑`, then `𝓐` satisfies it. -/
theorem HasRandomL1Entropy.of_ae_approx {P : Measure 𝒳} {𝓐 𝓑 : Set (𝒳 → ℝ)}
    (h : HasRandomL1Entropy P 𝓑) (h𝓐m : ∀ a ∈ 𝓐, Measurable a)
    (h𝓑m : ∀ b ∈ 𝓑, Measurable b)
    (happ : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂(Measure.pi fun _ : Fin n => P), ∀ a ∈ 𝓐, ∀ η : ℝ,
      0 < η → ∃ b ∈ 𝓑, (n : ℝ)⁻¹ * ∑ i, |a (y i) - b (y i)| < η) :
    HasRandomL1Entropy P 𝓐 := by
  intro ε hε δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h (ε / 2) (by positivity) δ hδ) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  set p : (Fin n → 𝒳) → Prop := fun y => ∀ a ∈ 𝓐, ∀ η : ℝ, 0 < η → ∃ b ∈ 𝓑,
    (n : ℝ)⁻¹ * ∑ i, |a (y i) - b (y i)| < η with hpdef
  have hB : (Measure.pi fun _ : Fin n => P) {y | ¬ p y} = 0 := ae_iff.1 (happ n hn)
  calc (Measure.pi fun _ : Fin n => P) {x | ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal ε) 𝓐 : ℝ≥0∞)}
      ≤ (Measure.pi fun _ : Fin n => P) ({x | ENNReal.ofReal (Real.exp (δ * n)) <
        (lpPackingNumber 1 (empiricalMeasure x) (ENNReal.ofReal (ε / 2)) 𝓑 : ℝ≥0∞)} ∪
          {y | ¬ p y}) := by
        refine measure_mono fun x hx => ?_
        by_cases hgood : p x
        · left
          simp only [Set.mem_ofPred_eq] at hx ⊢
          refine hx.trans_le (ENat.toENNReal_le.2 ?_)
          refine lpPackingNumber_le_of_forall_exists_lt le_rfl (fun a ha η hη => ?_) hε
          obtain ⟨b, hb, hab⟩ := hgood a ha η hη
          refine ⟨b, hb, ?_⟩
          rw [eLpNorm_one_empiricalMeasure hn x ((h𝓐m a ha).sub (h𝓑m b hb))]
          simp only [Pi.sub_apply]
          exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hab
        · exact Or.inr hgood
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hB, add_zero]

end Packing

/-! ### Pointwise separable classes -/

section PointwiseSeparable

variable {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)}

/-- At a sample `y` at which every member of `𝓕` is the `L₁(P)` limit of a sequence in `𝓖 ⊆ 𝓕`
converging at `y₁, …, yₙ`, `‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖`. -/
theorem empiricalSup_eq_of_tendsto (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {n : ℕ}
    {y : Fin n → 𝒳}
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 1 P) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun m => g m (y i)) atTop (𝓝 (f (y i)))) :
    empiricalSup P 𝓕 n y = empiricalSup P 𝓖 n y := by
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_mono' fun g hg => ⟨g, h𝓖 hg, le_rfl⟩)
  obtain ⟨g, hg𝓖, hgL, hgp⟩ := happrox f hf
  have hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
    tendsto_integral_of_L1' f (Eventually.of_forall fun m => h𝓕i _ (h𝓖 (hg𝓖 m))) hgL
  have ht : Tendsto (fun m => ‖(n : ℝ)⁻¹ * ∑ i, (g m (y i) - ∫ z, g m z ∂P)‖ₑ) atTop
      (𝓝 ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P)‖ₑ) :=
    (continuous_eNorm.tendsto _).comp (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => (hgp i).sub hint))
  exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ‖(n : ℝ)⁻¹ * ∑ i, (h (y i) - ∫ z, h z ∂P)‖ₑ) (g m) (hg𝓖 m) le_rfl

/-- The same identity on the canonical space, for `canonEmpiricalSup`. -/
theorem canonEmpiricalSup_eq_of_tendsto (h𝓖 : 𝓖 ⊆ 𝓕) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P)
    {n : ℕ} {ω : ℕ → 𝒳}
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      Tendsto (fun m => eLpNorm (g m - f) 1 P) atTop (𝓝 0) ∧
      ∀ i : Fin n, Tendsto (fun m => g m (ω i)) atTop (𝓝 (f (ω i)))) :
    canonEmpiricalSup P 𝓕 n ω = canonEmpiricalSup P 𝓖 n ω := by
  unfold canonEmpiricalSup
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_mono' fun g hg => ⟨g, h𝓖 hg, le_rfl⟩)
  obtain ⟨g, hg𝓖, hgL, hgp⟩ := happrox f hf
  have hint : Tendsto (fun m => ∫ z, g m z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
    tendsto_integral_of_L1' f (Eventually.of_forall fun m => h𝓕i _ (h𝓖 (hg𝓖 m))) hgL
  have ht : Tendsto (fun m => ENNReal.ofReal |empDev P canonSample n (g m) ω|) atTop
      (𝓝 (ENNReal.ofReal |empDev P canonSample n f ω|)) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_abs.tendsto _).comp ?_)
    unfold empDev
    simp only [Finset.sum_range]
    exact (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hgp i)).sub hint
  exact le_of_tendsto' ht fun m => le_iSup₂_of_le (f := fun h (_ : h ∈ 𝓖) =>
    ENNReal.ofReal |empDev P canonSample n h ω|) (g m) (hg𝓖 m) le_rfl

/-- For a pointwise separable class (relative to `L₁(P)`) with integrable members,
`‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖` `Pⁿ`-almost surely, for every `n`. -/
theorem IsPointwiseSeparableLp.ae_empiricalSup_eq (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    empiricalSup P 𝓕 n =ᵐ[Measure.pi fun _ : Fin n => P] empiricalSup P 𝓖 n := by
  obtain ⟨h𝓖, -, hN⟩ := hsep
  obtain ⟨N, hN0, hNp⟩ := hN n
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with y hy
  exact empiricalSup_eq_of_tendsto h𝓖 h𝓕i fun f hf => hNp y hy f hf

/-- A measurable function dominated by an integrable function is integrable. -/
theorem integrable_of_measurable_of_abs_le {f F : 𝒳 → ℝ} (hf : Measurable f)
    (hFi : Integrable F P) (hF : ∀ z, |f z| ≤ F z) : Integrable f P :=
  hFi.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hF z)

variable [IsProbabilityMeasure P]

/-- For a pointwise separable class (relative to `L₁(P)`) with integrable members,
`‖ℙₙ − P‖_𝓕 = ‖ℙₙ − P‖_𝓖` for all `n`, `P^∞`-almost surely. -/
theorem IsPointwiseSeparableLp.ae_canonEmpiricalSup_eq (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) :
    ∀ᵐ ω ∂canonLaw P, ∀ n, canonEmpiricalSup P 𝓕 n ω = canonEmpiricalSup P 𝓖 n ω := by
  obtain ⟨h𝓖, -, hN⟩ := hsep
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨N, hN0, hNp⟩ := hN n
  filter_upwards [ae_canonLaw_of_ae_pi (p := fun x => x ∉ N)
    (measure_eq_zero_iff_ae_notMem.1 hN0)] with ω hω
  exact canonEmpiricalSup_eq_of_tendsto h𝓖 h𝓕i fun f hf => hNp _ hω f hf

/-- A pointwise separable class (relative to `L₁(P)`) with integrable members is
`P`-Glivenko–Cantelli as soon as its countable separant is. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_of_separant
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕i : ∀ f ∈ 𝓕, Integrable f P)
    (h : IsGlivenkoCantelli P 𝓖) : IsGlivenkoCantelli P 𝓕 := by
  obtain ⟨-, Δ, hΔm, hΔ, hae⟩ := h
  refine isGlivenkoCantelli_of_ae_le h𝓕i hΔm ?_ hae
  filter_upwards [hsep.ae_canonEmpiricalSup_eq h𝓕i] with ω hω n
  rw [hω n]
  exact hΔ n ω

/-- A pointwise separable class (relative to `L₁(P)`) with integrable members is
`P`-Glivenko–Cantelli if and only if its countable separant is. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_iff (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖)
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) : IsGlivenkoCantelli P 𝓕 ↔ IsGlivenkoCantelli P 𝓖 :=
  ⟨fun h => h.mono hsep.1, hsep.isGlivenkoCantelli_of_separant h𝓕i⟩

/-- **Theorem 2.4.3, sufficiency, for pointwise separable classes** (p. 186), in mean and almost
surely. Let `𝓕` consist of measurable functions, be pointwise separable relative to `L₁(P)` with
separant `𝓖` (`IsPointwiseSeparableLp P 1 𝓕 𝓖`: approximation in `L₁(P)` and at the sample
points, off `Pⁿ`-null sets of samples), and have a measurable envelope `F` with `P F < ∞`. If the
truncated classes `𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` satisfy the random `L₁` entropy condition for every
`M > 0`, then `E ‖ℙₙ − P‖_𝓕 → 0` and `‖ℙₙ − P‖_𝓕 → 0` almost surely. The book assumes a
`P`-measurable class; the other deviations are those of
`tendsto_lintegral_and_ae_tendsto_empiricalSup_of_hasRandomL1Entropy`. -/
theorem IsPointwiseSeparableLp.tendsto_lintegral_and_ae_tendsto_empiricalSup
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
        (𝓝 0) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => empiricalSup P 𝓕 n (fun i : Fin n => ω i)) atTop
        (𝓝 0) := by
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    integrable_of_measurable_of_abs_le (h𝓕m f hf) hFi (hF f hf)
  have heq := hsep.ae_empiricalSup_eq h𝓕i
  obtain ⟨h𝓖, h𝓖c, -⟩ := hsep
  obtain ⟨h1, h2⟩ := tendsto_lintegral_and_ae_tendsto_empiricalSup_of_countable P h𝓖c
    (fun g hg => h𝓕m g (h𝓖 hg)) hFm hFi (fun g hg => hF g (h𝓖 hg))
    fun M hM => (hent M hM).mono (image_mono h𝓖)
  refine ⟨h1.congr fun n => (lintegral_congr_ae (heq n)).symm, ?_⟩
  have hall : ∀ᵐ ω ∂canonLaw P, ∀ n, empiricalSup P 𝓕 n (fun i : Fin n => ω i) =
      empiricalSup P 𝓖 n (fun i : Fin n => ω i) :=
    ae_all_iff.2 fun n => ae_canonLaw_of_ae_pi
      (p := fun y => empiricalSup P 𝓕 n y = empiricalSup P 𝓖 n y) (heq n)
  filter_upwards [h2, hall] with ω hω hω'
  simpa only [hω'] using hω

/-- **Theorem 2.4.3, sufficiency, for pointwise separable classes** (p. 186): under the
hypotheses of `IsPointwiseSeparableLp.tendsto_lintegral_and_ae_tendsto_empiricalSup`, `𝓕` is
`P`-Glivenko–Cantelli. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_of_hasRandomL1Entropy
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hent : ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M)) :
    IsGlivenkoCantelli P 𝓕 :=
  hsep.isGlivenkoCantelli_of_separant
    (fun f hf => integrable_of_measurable_of_abs_le (h𝓕m f hf) hFi (hF f hf))
    (isGlivenkoCantelli_of_hasRandomL1Entropy_of_countable P hsep.2.1
      (fun g hg => h𝓕m g (hsep.1 hg)) hFm hFi (fun g hg => hF g (hsep.1 hg))
      fun M hM => (hent M hM).mono (image_mono hsep.1))

/-- **Theorem 2.4.3, necessity, for pointwise separable classes** (p. 186; proof p. 187): if `𝓕`
consists of measurable functions, is pointwise separable relative to `L₁(P)`, has a measurable
envelope `F` with `P F < ∞` and is `P`-Glivenko–Cantelli, then every truncated class
`𝓕_M = {f 1{F ≤ M} : f ∈ 𝓕}` satisfies the random `L₁` entropy condition. The separant inherits
the Glivenko–Cantelli property and the necessity part for countable classes
(`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`) applies to it; off the null sets of the
separability every member of `𝓕_M` is an `L₁(ℙₙ)` limit of members of the truncated separant, so
`D(ε, 𝓕_M, L₁(ℙₙ)) ≤ D(ε/2, 𝓖_M, L₁(ℙₙ))` (`lpPackingNumber_le_of_forall_exists_lt`). The book
assumes a `P`-measurable class; the other deviations are those of
`IsGlivenkoCantelli.hasRandomL1Entropy_truncClass`. -/
theorem IsPointwiseSeparableLp.hasRandomL1Entropy_truncClass
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) (M : ℝ) : HasRandomL1Entropy P (truncClass 𝓕 F M) := by
  obtain ⟨h𝓖, h𝓖c, hN⟩ := hsep
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => h𝓕m g (h𝓖 hg)
  have hent𝓖 := (hGC.mono h𝓖).hasRandomL1Entropy_truncClass P subset_rfl h𝓖c h𝓖m
    (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) hFm hFi
    (fun g hg => hF g (h𝓖 hg)) M
  have hA : MeasurableSet {z | F z ≤ M} := measurableSet_le hFm measurable_const
  refine hent𝓖.of_ae_approx ?_ ?_ fun n hn => ?_
  · rintro _ ⟨f, hf, rfl⟩; exact (h𝓕m f hf).indicator hA
  · rintro _ ⟨g, hg, rfl⟩; exact (h𝓖m g hg).indicator hA
  · obtain ⟨N, hN0, hNp⟩ := hN n
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with y hy
    rintro _ ⟨f, hf, rfl⟩ η hη
    obtain ⟨g, hg𝓖, -, hgp⟩ := hNp y hy f hf
    have hind : ∀ i, Tendsto (fun m => {z | F z ≤ M}.indicator (g m) (y i)) atTop
        (𝓝 ({z | F z ≤ M}.indicator f (y i))) := fun i => by
      by_cases h : y i ∈ {z | F z ≤ M}
      · simp only [indicator_of_mem h]; exact hgp i
      · simp only [indicator_of_notMem h]; exact tendsto_const_nhds
    have ht : Tendsto (fun m => (n : ℝ)⁻¹ * ∑ i, |{z | F z ≤ M}.indicator f (y i) -
        {z | F z ≤ M}.indicator (g m) (y i)|) atTop (𝓝 0) := by
      have := tendsto_const_nhds (x := (n : ℝ)⁻¹) |>.mul (tendsto_finsetSum Finset.univ
        fun i _ => (continuous_abs.tendsto _).comp ((tendsto_const_nhds
          (x := {z | F z ≤ M}.indicator f (y i))).sub (hind i)))
      simpa using this
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    exact ⟨_, ⟨g m, hg𝓖 m, rfl⟩, hm⟩

/-- **Theorem 2.4.3 for pointwise separable classes** (p. 186), the equivalence: a class of
measurable functions that is pointwise separable relative to `L₁(P)` and has a measurable
envelope `F` with `P F < ∞` is `P`-Glivenko–Cantelli if and only if every truncated class
`𝓕_M`, `M > 0`, satisfies the random `L₁` entropy condition. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_iff_hasRandomL1Entropy
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ ∀ M : ℝ, 0 < M → HasRandomL1Entropy P (truncClass 𝓕 F M) :=
  ⟨fun hGC M _ => hsep.hasRandomL1Entropy_truncClass h𝓕m hFm hFi hF hGC M,
    hsep.isGlivenkoCantelli_of_hasRandomL1Entropy h𝓕m hFm hFi hF⟩

/-- **Convergence in mean** (Theorem 2.4.3, p. 186, "both convergences are also in outer
mean") for a pointwise separable Glivenko–Cantelli class of measurable functions with a
measurable envelope `F`, `P F < ∞`: `E ‖ℙₙ − P‖_𝓕 → 0`. -/
theorem IsPointwiseSeparableLp.tendsto_lintegral_empiricalSup
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hGC : IsGlivenkoCantelli P 𝓕) :
    Tendsto (fun n => ∫⁻ y, empiricalSup P 𝓕 n y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0) := by
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    integrable_of_measurable_of_abs_le (h𝓕m f hf) hFi (hF f hf)
  have h := (hGC.mono hsep.1).tendsto_lintegral_empiricalSup P subset_rfl hsep.2.1
    (fun g hg => h𝓕m g (hsep.1 hg))
    (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) hFm hFi
    (fun g hg => hF g (hsep.1 hg))
  exact h.congr fun n => (lintegral_congr_ae (hsep.ae_empiricalSup_eq h𝓕i n)).symm

/-- **Lemma 2.4.6 for pointwise separable classes** (p. 188): if `𝓕` consists of measurable
functions, is pointwise separable relative to `L₁(P)` and has an integrable envelope `F`, then
`E[‖ℙₙ − P‖_𝓕 | Σₙ₊₁] ≥ ‖ℙₙ₊₁ − P‖_𝓕` almost surely for `n ≥ 1`, with `Σₙ₊₁` the σ-field of
measurable sets invariant under the permutations of `X₀, …, Xₙ`. Almost surely
`‖ℙₖ − P‖_𝓕 = ‖ℙₖ − P‖_𝓖` for all `k`, so the countable case
(`ae_le_condExp_canonEmpiricalSup`) applies; its docstring lists the remaining deviations. -/
theorem IsPointwiseSeparableLp.ae_le_condExp_canonEmpiricalSup
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (hn : 0 < n) :
    (fun ω => (canonEmpiricalSup P 𝓕 (n + 1) ω).toReal) ≤ᵐ[canonLaw P]
      (canonLaw P)[fun ω => (canonEmpiricalSup P 𝓕 n ω).toReal |
        permInvariantSigma 𝒳 (n + 1)] := by
  have h𝓕i : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hFi.mono' (h𝓕m f hf).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hF f hf z)
  have hae := hsep.ae_canonEmpiricalSup_eq h𝓕i
  have hcount := EmpiricalProcess.ae_le_condExp_canonEmpiricalSup P (𝓕 := 𝓖) subset_rfl hsep.2.1
    (fun g hg => h𝓕m g (hsep.1 hg))
    (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) hFi
    (fun g hg => hF g (hsep.1 hg)) hn
  have hce := condExp_congr_ae (m := permInvariantSigma 𝒳 (n + 1)) (μ := canonLaw P)
    (f := fun ω => (canonEmpiricalSup P 𝓕 n ω).toReal)
    (g := fun ω => (canonEmpiricalSup P 𝓖 n ω).toReal) (hae.mono fun ω hω => by simp only [hω n])
  filter_upwards [hae, hcount, hce] with ω h1 h2 h3
  calc (canonEmpiricalSup P 𝓕 (n + 1) ω).toReal
      = (canonEmpiricalSup P 𝓖 (n + 1) ω).toReal := by rw [h1]
    _ ≤ _ := h2
    _ = _ := h3.symm

/-- **Weak Glivenko–Cantelli classes are Glivenko–Cantelli** (p. 187, through Lemma 2.4.6,
p. 188) for pointwise separable classes: a class of measurable functions that is pointwise
separable relative to `L₁(P)` and has an integrable envelope, with `‖ℙₙ − P‖_𝓕 → 0` in outer
probability, satisfies `‖ℙₙ − P‖_𝓕 → 0` outer almost surely. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_of_isWeakGlivenkoCantelli
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hW : IsWeakGlivenkoCantelli P 𝓕) : IsGlivenkoCantelli P 𝓕 := by
  have hW𝓖 : IsWeakGlivenkoCantelli P 𝓖 := ⟨fun f hf => hW.1 f (hsep.1 hf), fun x hx =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW.2 x hx)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨f, hf, h⟩ => ⟨f, hsep.1 hf, h⟩⟩
  exact hsep.isGlivenkoCantelli_of_separant hW.1
    (hW𝓖.isGlivenkoCantelli subset_rfl hsep.2.1 (fun g hg => h𝓕m g (hsep.1 hg))
      (fun g hg => ⟨fun _ => g, fun _ => hg, fun _ => tendsto_const_nhds⟩) hFi
      fun g hg => hF g (hsep.1 hg))

/-- **Weak and almost sure Glivenko–Cantelli coincide** (p. 187) for pointwise separable classes
of measurable functions with an integrable envelope. -/
theorem IsPointwiseSeparableLp.isGlivenkoCantelli_iff_isWeakGlivenkoCantelli
    (hsep : IsPointwiseSeparableLp P 1 𝓕 𝓖) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsGlivenkoCantelli P 𝓕 ↔ IsWeakGlivenkoCantelli P 𝓕 :=
  ⟨IsGlivenkoCantelli.isWeakGlivenkoCantelli,
    hsep.isGlivenkoCantelli_of_isWeakGlivenkoCantelli h𝓕m hFi hF⟩

end PointwiseSeparable

/-! ### Problem 2.4.11 -/

section TotallyBounded

variable {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Problem 2.4.11** (p. 191), first assertion: a `P`-Glivenko–Cantelli class `𝓕` with an
integrable envelope `F` is totally bounded in `L₁(P)`: for every `ε > 0` there is a finite
`ε`-net inside `𝓕`. The book assumes `‖P‖_𝓕 < ∞` and obtains an integrable envelope from
Problem 2.4.1 (`IsGlivenkoCantelli.exists_integrable_envelope`; the book's form is
`IsGlivenkoCantelli.exists_finset_l1Net_of_iSup_abs_integral_ne_top`); here the integrable
envelope is assumed, and it need not be measurable. The proof does not follow the book's hint
(Dudley 1998); see the module docstring. -/
theorem IsGlivenkoCantelli.exists_finset_l1Net {𝓕 : Set (𝒳 → ℝ)} (hGC : IsGlivenkoCantelli P 𝓕)
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 1 P < ENNReal.ofReal ε := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu𝓕, hsep⟩ := exists_seq_of_forall_finset_exists (fun f => f ∈ 𝓕)
    (fun g f => ENNReal.ofReal ε ≤ eLpNorm (f - g) 1 P) fun S hS => by
      obtain ⟨f, hf, hfS⟩ := hcon S fun x hx => hS x hx
      exact ⟨f, hf, fun g hg => hfS g hg⟩
  -- a measurable integrable envelope `E`
  set F' : 𝒳 → ℝ := hFi.aestronglyMeasurable.aemeasurable.mk F with hF'def
  have hF'm : Measurable F' := hFi.aestronglyMeasurable.aemeasurable.measurable_mk
  have hFF' : F =ᵐ[P] F' := hFi.aestronglyMeasurable.aemeasurable.ae_eq_mk
  set E : 𝒳 → ℝ := fun z => |F' z| with hEdef
  have hEm : Measurable E := continuous_abs.measurable.comp hF'm
  have hEi : Integrable E P := ((integrable_congr hFF').1 hFi).abs
  have hE0 : ∀ z, 0 ≤ E z := fun z => abs_nonneg _
  have huE : ∀ m, ∀ᵐ z ∂P, |u m z| ≤ E z := fun m => by
    filter_upwards [hFF'] with z hz
    refine (hF _ (hu𝓕 m) z).trans ?_
    show F z ≤ |F' z|
    rw [← hz]
    exact le_abs_self _
  have hum : ∀ m, AEMeasurable (u m) P := fun m =>
    (hGC.1 _ (hu𝓕 m)).aestronglyMeasurable.aemeasurable
  set σ : (𝒳 → ℝ) → 𝒳 → ℝ := boundedModification P E with hσdef
  set v : ℕ → 𝒳 → ℝ := fun m => σ (u m) with hvdef
  have hvm : ∀ m, Measurable (v m) := fun m => measurable_boundedModification hEm (hum m)
  have hvu : ∀ m, v m =ᵐ[P] u m := fun m => boundedModification_ae_eq (hum m) (huE m)
  have hvE : ∀ m z, |v m z| ≤ E z := fun m => abs_boundedModification_le (hum m) hE0
  have hvi : ∀ m, Integrable (v m) P := fun m =>
    hEi.mono' (hvm m).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hvE m z)
  -- the countable class `𝓥` is Glivenko–Cantelli
  set 𝓥 : Set (𝒳 → ℝ) := σ '' range u with h𝓥def
  have h𝓥GC : IsGlivenkoCantelli P 𝓥 := hGC.image_of_ae_eq (range_subset_iff.2 hu𝓕)
    (countable_range u) (by rintro _ ⟨m, rfl⟩; exact hvu m)
  have h𝓥c : 𝓥.Countable := (countable_range u).image _
  have h𝓥m : ∀ g ∈ 𝓥, Measurable g := by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact hvm m
  have h𝓥E : ∀ g ∈ 𝓥, ∀ z, |g z| ≤ E z := by rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact hvE m
  -- the absolute differences form a Glivenko–Cantelli class
  set φ : (Fin 2 → ℝ) → ℝ := fun a => |a 0 - a 1| with hφdef
  have hφ : Continuous φ := continuous_abs.comp ((continuous_apply 0).sub (continuous_apply 1))
  have hW : IsGlivenkoCantelli P (compClass φ fun _ => 𝓥) :=
    isGlivenkoCantelli_compClass P (𝓖 := fun _ => 𝓥) (fun _ => subset_rfl)
      (fun _ => h𝓥c) (fun _ => h𝓥m)
      (fun _ f hf => ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩)
      (F := fun _ => E) (fun _ => hEm) (fun _ => hEi) (fun _ => h𝓥E) (fun _ => h𝓥GC) hφ
      (H := fun z => 2 * E z) (measurable_const.mul hEm) (hEi.const_mul 2) (by
        rintro _ ⟨g, hg, rfl⟩ z
        have h0 := h𝓥E _ (hg 0 (mem_univ _)) z
        have h1 := h𝓥E _ (hg 1 (mem_univ _)) z
        simp only [hφdef, abs_abs]
        calc |g 0 z - g 1 z| ≤ |g 0 z| + |g 1 z| := abs_sub _ _
          _ ≤ 2 * E z := by linarith)
  obtain ⟨-, Δ, -, hΔ, hae⟩ := hW
  obtain ⟨ω, hω⟩ := hae.exists
  obtain ⟨N, hNΔ, hN0⟩ := ((hω.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (by positivity : (0 : ℝ) < ε / 3)))).and (eventually_gt_atTop 0)).exists
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  -- separation at the sample
  have hfar : ∀ a b, a < b → 2 * ε / 3 < (N : ℝ)⁻¹ * ∑ i : Fin N, |v b (ω i) - v a (ω i)| := by
    intro a b hab
    set w : 𝒳 → ℝ := fun z => |v b z - v a z| with hwdef
    have hw : w ∈ compClass φ fun _ => 𝓥 := by
      refine ⟨![v b, v a], fun j _ => ?_, ?_⟩
      · fin_cases j
        · exact ⟨u b, ⟨b, rfl⟩, rfl⟩
        · exact ⟨u a, ⟨a, rfl⟩, rfl⟩
      · funext z; simp [hφdef, hwdef]
    have hdev : ENNReal.ofReal |empDev P canonSample N w ω| < ENNReal.ofReal (ε / 3) :=
      (le_iSup₂_of_le (f := fun f (_ : f ∈ compClass φ fun _ => 𝓥) =>
        ENNReal.ofReal |empDev P canonSample N f ω|) w hw le_rfl).trans_lt
        ((hΔ N ω).trans_lt hNΔ)
    have hdev' : |empDev P canonSample N w ω| < ε / 3 :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hdev
    have hwi : Integrable w P := ((hvi b).sub (hvi a)).abs
    have hint : ENNReal.ofReal ε ≤ ENNReal.ofReal (∫ z, w z ∂P) := by
      have e1 : ENNReal.ofReal (∫ z, w z ∂P) = eLpNorm (v b - v a) 1 P := by
        rw [eLpNorm_one_eq_lintegral_eNorm ((hvm b).sub (hvm a)).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm ((hvi b).sub (hvi a))]
        simp only [hwdef, Pi.sub_apply, Real.norm_eq_abs]
      rw [e1, eLpNorm_congr_ae ((hvu b).sub (hvu a))]
      exact hsep a b hab
    have hint' : ε ≤ ∫ z, w z ∂P :=
      (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun z => abs_nonneg _)).1 hint
    have hrw : empDev P canonSample N w ω =
        (N : ℝ)⁻¹ * ∑ i : Fin N, |v b (ω i) - v a (ω i)| - ∫ z, w z ∂P := by
      unfold empDev
      rw [Finset.sum_range]
      rfl
    rw [hrw] at hdev'
    linarith [(abs_lt.1 hdev').1]
  -- a bounded sequence in `ℝᴺ` has two close terms
  set x : ℕ → Fin N → ℝ := fun m i => v m (ω i) with hxdef
  set B : ℝ := ∑ i : Fin N, E (ω i) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hE0 (ω i)
  have hxB : ∀ m, x m ∈ Metric.closedBall (0 : Fin N → ℝ) B := fun m => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB0]
    intro i
    rw [Real.norm_eq_abs]
    refine (hvE m (ω i)).trans ?_
    rw [hBdef]
    exact Finset.single_le_sum (f := fun j : Fin N => E (ω j)) (fun j _ => hE0 (ω j))
      (Finset.mem_univ i)
  obtain ⟨c, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hxB
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim (ε / 6) (by positivity)
  have hd : dist (x (ψ (K + 1))) (x (ψ K)) < ε / 3 := by
    have h1 : dist (x (ψ (K + 1))) c < ε / 6 := hK (K + 1) (by omega)
    have h2 : dist (x (ψ K)) c < ε / 6 := hK K le_rfl
    calc dist (x (ψ (K + 1))) (x (ψ K)) ≤ dist (x (ψ (K + 1))) c + dist (x (ψ K)) c :=
          dist_triangle_right _ _ _
      _ < ε / 6 + ε / 6 := add_lt_add h1 h2
      _ = ε / 3 := by ring
  have hfar' := hfar (ψ K) (ψ (K + 1)) (hψ (Nat.lt_succ_self K))
  have hsum : (N : ℝ)⁻¹ * ∑ i : Fin N, |v (ψ (K + 1)) (ω i) - v (ψ K) (ω i)| ≤
      dist (x (ψ (K + 1))) (x (ψ K)) := by
    have hi : ∀ i : Fin N, |v (ψ (K + 1)) (ω i) - v (ψ K) (ω i)| ≤
        dist (x (ψ (K + 1))) (x (ψ K)) := fun i => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist (x (ψ (K + 1))) (x (ψ K)) i
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, |v (ψ (K + 1)) (ω i) - v (ψ K) (ω i)|
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, dist (x (ψ (K + 1))) (x (ψ K)) := by
          gcongr with i; exact hi i
      _ = dist (x (ψ (K + 1))) (x (ψ K)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNR.ne', one_mul]
  linarith

/-- **Problem 2.4.11** (p. 191), consequence used in the proof of Theorem 2.10.5 (p. 283): a
`P`-Glivenko–Cantelli class with an integrable envelope is separable in `L₁(P)`. -/
theorem IsGlivenkoCantelli.isSeparableLp_one {𝓕 : Set (𝒳 → ℝ)} (hGC : IsGlivenkoCantelli P 𝓕)
    {F : 𝒳 → ℝ} (hFi : Integrable F P) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    IsSeparableLp P 1 𝓕 := by
  classical
  choose S hS𝓕 hSnet using fun m : ℕ =>
    hGC.exists_finset_l1Net hFi hF (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  refine ⟨⋃ m, (S m : Set (𝒳 → ℝ)), iUnion_subset hS𝓕,
    countable_iUnion fun m => (S m).countable_toSet, fun f hf η hη => ?_⟩
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.ofReal_pos.1 hr0)
  obtain ⟨g, hg, hfg⟩ := hSnet m f hf
  refine ⟨g, mem_iUnion.2 ⟨m, hg⟩, ?_⟩
  rw [eLpNorm_sub_comm]
  exact hfg.trans ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 hr0)).2 hm |>.trans hrη)

end TotallyBounded

/-! ### Non-vacuity -/

/-- **Non-vacuity of Problem 2.4.11**: the half-lines `{1_{(−∞, t]} : t ∈ ℝ}` are
`P`-Glivenko–Cantelli for every `P` on `ℝ` (`isGlivenkoCantelli_Iic`), hence totally bounded in
`L₁(P)`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ range (fun t : ℝ => (Iic t).indicator 1) ∧
      ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∃ g ∈ S,
        eLpNorm (f - g) 1 P < ENNReal.ofReal ε :=
  (isGlivenkoCantelli_Iic P).exists_finset_l1Net (integrable_const (1 : ℝ)) (by
    rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]) hε

/-- The spikes `1_{{t}}`, `t > 0`, together with `0`: under the point mass at `0`, a class that
is pointwise separable relative to `L₁` with separant `{0}`, the approximation holding off the
null set of samples with a positive coordinate. It is not pointwise measurable (a countable
subclass cannot approximate `1_{{t}}` at `t` for all of the uncountably many `t > 0`). -/
noncomputable def diracSpikes : Set (ℝ → ℝ) :=
  insert 0 ((fun t : ℝ => ({t} : Set ℝ).indicator (1 : ℝ → ℝ)) '' Ioi 0)

theorem isPointwiseSeparableLp_diracSpikes :
    IsPointwiseSeparableLp (Measure.dirac (0 : ℝ)) 1 diracSpikes {0} := by
  refine ⟨singleton_subset_iff.2 (mem_insert _ _), countable_singleton _, fun n =>
    ⟨{y | ∃ i, y i ∈ Ioi (0 : ℝ)}, ?_, fun y hy f hf => ⟨fun _ => 0, fun _ => rfl, ?_,
      fun i => ?_⟩⟩⟩
  · have hset : {y : Fin n → ℝ | ∃ i, y i ∈ Ioi (0 : ℝ)} = ⋃ i, Function.eval i ⁻¹' Ioi 0 := by
      ext y; simp
    rw [hset]
    refine measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ ?_
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    simp
  · have hf0 : (0 : ℝ → ℝ) - f =ᵐ[Measure.dirac (0 : ℝ)] 0 := by
      show ∀ᶠ x in ae (Measure.dirac (0 : ℝ)), _
      rw [ae_dirac_eq]
      refine Filter.eventually_pure.2 ?_
      rcases hf with rfl | ⟨t, ht, rfl⟩
      · simp
      · have : (0 : ℝ) ∉ ({t} : Set ℝ) := by
          rw [mem_singleton_iff]; exact (ne_of_lt (mem_Ioi.1 ht))
        simp only [Pi.sub_apply, indicator_of_notMem this, Pi.zero_apply, sub_zero]
    simp only [eLpNorm_congr_ae hf0, eLpNorm_zero]
    exact tendsto_const_nhds
  · have hyi : y i ≤ 0 := by
      by_contra h
      exact hy ⟨i, mem_Ioi.2 (not_le.1 h)⟩
    rcases hf with rfl | ⟨t, ht, rfl⟩
    · exact tendsto_const_nhds
    · have : y i ∉ ({t} : Set ℝ) := by
        rw [mem_singleton_iff]; intro h; exact absurd (h ▸ hyi) (not_le.2 (mem_Ioi.1 ht))
      simp only [indicator_of_notMem this]
      exact tendsto_const_nhds

theorem measurable_of_mem_diracSpikes {f : ℝ → ℝ} (hf : f ∈ diracSpikes) : Measurable f := by
  rcases hf with rfl | ⟨t, -, rfl⟩
  · exact measurable_const
  · exact measurable_const.indicator (measurableSet_singleton t)

theorem abs_le_one_of_mem_diracSpikes {f : ℝ → ℝ} (hf : f ∈ diracSpikes) (z : ℝ) : |f z| ≤ 1 := by
  rcases hf with rfl | ⟨t, -, rfl⟩
  · simp
  · by_cases hz : z ∈ ({t} : Set ℝ)
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]

/-- **Non-vacuity of `IsPointwiseSeparableLp.isGlivenkoCantelli_of_separant`**: the class
`diracSpikes` is Glivenko–Cantelli under the point mass at `0`, through its separant `{0}`. -/
theorem isGlivenkoCantelli_diracSpikes :
    IsGlivenkoCantelli (Measure.dirac (0 : ℝ)) diracSpikes :=
  isPointwiseSeparableLp_diracSpikes.isGlivenkoCantelli_of_separant
    (fun f hf => integrable_of_measurable_of_abs_le (measurable_of_mem_diracSpikes hf)
      (integrable_const (1 : ℝ)) (abs_le_one_of_mem_diracSpikes hf))
    (isGlivenkoCantelli_of_finite _ (finite_singleton 0)
      (fun f hf => by rw [mem_singleton_iff.1 hf]; exact measurable_const) measurable_const
      (integrable_const (0 : ℝ)) fun f hf z => by simp [mem_singleton_iff.1 hf])

/-- **Non-vacuity of Theorem 2.4.3 for pointwise separable classes** (necessity): the truncations
of `diracSpikes` satisfy the random `L₁` entropy condition. -/
example (M : ℝ) : HasRandomL1Entropy (Measure.dirac (0 : ℝ))
    (truncClass diracSpikes (fun _ => 1) M) :=
  isPointwiseSeparableLp_diracSpikes.hasRandomL1Entropy_truncClass
    (fun _ hf => measurable_of_mem_diracSpikes hf) measurable_const (integrable_const 1)
    (fun _ hf => abs_le_one_of_mem_diracSpikes hf) isGlivenkoCantelli_diracSpikes M

/-- **Non-vacuity of Theorem 2.4.3 for pointwise separable classes** (sufficiency): its
hypotheses hold for `diracSpikes` (the entropy condition through the necessity part). -/
example : IsGlivenkoCantelli (Measure.dirac (0 : ℝ)) diracSpikes :=
  isPointwiseSeparableLp_diracSpikes.isGlivenkoCantelli_of_hasRandomL1Entropy
    (fun _ hf => measurable_of_mem_diracSpikes hf) measurable_const (integrable_const 1)
    (fun _ hf => abs_le_one_of_mem_diracSpikes hf) fun M _ =>
      isPointwiseSeparableLp_diracSpikes.hasRandomL1Entropy_truncClass
        (fun _ hf => measurable_of_mem_diracSpikes hf) measurable_const (integrable_const 1)
        (fun _ hf => abs_le_one_of_mem_diracSpikes hf) isGlivenkoCantelli_diracSpikes M

/-- **Non-vacuity of Lemma 2.4.6 for pointwise separable classes**, for `diracSpikes`. -/
example {n : ℕ} (hn : 0 < n) :
    (fun ω => (canonEmpiricalSup (Measure.dirac (0 : ℝ)) diracSpikes (n + 1) ω).toReal)
      ≤ᵐ[canonLaw (Measure.dirac (0 : ℝ))]
      (canonLaw (Measure.dirac (0 : ℝ)))[fun ω =>
        (canonEmpiricalSup (Measure.dirac (0 : ℝ)) diracSpikes n ω).toReal |
          permInvariantSigma ℝ (n + 1)] :=
  isPointwiseSeparableLp_diracSpikes.ae_le_condExp_canonEmpiricalSup
    (fun _ hf => measurable_of_mem_diracSpikes hf) (integrable_const 1)
    (fun _ hf => abs_le_one_of_mem_diracSpikes hf) hn

/-- **Non-vacuity of the weak-to-strong upgrade** for pointwise separable classes, for
`diracSpikes`. -/
example : IsGlivenkoCantelli (Measure.dirac (0 : ℝ)) diracSpikes ↔
    IsWeakGlivenkoCantelli (Measure.dirac (0 : ℝ)) diracSpikes :=
  isPointwiseSeparableLp_diracSpikes.isGlivenkoCantelli_iff_isWeakGlivenkoCantelli
    (fun _ hf => measurable_of_mem_diracSpikes hf) (integrable_const 1)
    (fun _ hf => abs_le_one_of_mem_diracSpikes hf)

end EmpiricalProcess
