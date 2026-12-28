/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeConverse
import EmpiricalProcess.Bootstrap.Poissonization

/-!
# Theorem 3.7.1, (iii) ⇒ (i): the Poissonization coupling

van der Vaart and Wellner (2023), Theorem 3.7.1 (p. 494) and its proof (pp. 494–496): the
coupling of the Efron bootstrap process `Ĝₙ` with the Poissonized process `Ŷₙ` through a joint
construction of the multinomial vectors `Mₙ` and `M_{Nₙ}` (p. 494), and the direction
(iii) ⇒ (i), which with the results of `Bootstrap/DonskerFiniteEnvelopeConverse.lean` and
`Bootstrap/DonskerFiniteEnvelope.lean` gives the equivalence of (i), (ii) and (iii).

## Setting

The data are the coordinates of `(𝒳^∞, P^∞)`. The bootstrap process
`Ĝₙ = n^{-1/2} ∑ⱼ (δ_{X_{I j}} − ℙₙ)` lives on `(𝒳^∞ × (Fin n → Fin n), P^∞ × unif)` (the
resampling indices `I`), and the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ᵢ ξᵢ (δ_{Xᵢ} − P)` on `(𝒳^∞ × ℝⁿ, P^∞ × Qⁿ)` with `Q` the law of `Po(1) − 1`.
Statements (ii) and (iii) are conditional weak convergence in outer probability with joint
asymptotic measurability (`ProdCondWeakConvOuterProb`, §1.13, p. 76).

## Main results

* `ofReal_abs_outerExp_sub_le_of_coupling`: outer expectations of bounded maps of two processes
  whose weights are discrete can be compared through any coupling of the weight laws, weight by
  weight; no measurability of the processes and no perfectness of a coupling map is needed
  (`outerLIntegral_prod_map_eq_lintegral`: the outer integral over `μ × φ_* γ` with `γ` on a
  countable space and `φ` injective is `∫ E*_μ T(·, φ k) dγ(k)`).
* `lintegral_poissonCoupling_fst`, `lintegral_poissonCoupling_snd`: the joint construction of
  the book (`Nₙ ~ Po(n)` independent of i.i.d. uniform draws `Z₀, Z₁, …` on `Fin n`;
  `Mₙ` counts the first `n` draws and `M_{Nₙ}` the first `Nₙ`) has the uniform law of the
  resampling indices and the i.i.d. `Po(1)` law of the Poisson weights as marginals.
* `multProcCenteredLInf_countVec_sub_bootProcLInf`, `lintegral_centeredSumSup_comp_le`: the
  coupled difference is `±n^{-1/2} ∑_{j between n and Nₙ} (δ_{X_{Z_j}} − P)`, whose mean is at
  most the mean of a sum of at most `|Nₙ − n|` i.i.d. centered terms plus the envelope times the
  number of repeated draws.
* `tendsto_outerExp_poissonMultProc_sub_bootProcLInf`,
  `weakConv_poissonMultProc_iff_weakConv_bootProcLInf`: if `𝓕` has an integrable envelope and
  a countable pointwise dense subclass that is Glivenko–Cantelli in mean, then
  `E* h(Ŷₙ) − E* h(Ĝₙ) → 0` for every `h ∈ BL₁`, so `Ŷₙ ⇝ ν` if and only if `Ĝₙ ⇝ ν`
  (unconditionally).
* The Glivenko–Cantelli property in mean under (iii) (pp. 495–496) is
  `tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf` in
  `Bootstrap/DonskerFiniteEnvelopeConverse.lean`, where `centeredSumSup` is defined.
* `isDonskerL2_of_weakConv_bootProcLInf`,
  `isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf`: **Theorem 3.7.1, (iii) ⇒ (i)**.
* `isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf`: (i) ⇔ (iii);
  `tfae_isDonsker_poissonMultProc_bootProcLInf`: **Theorem 3.7.1**, (i) ⇔ (ii) ⇔ (iii).
* Non-vacuity: `isDonskerL2_ratHalfLineClass_of_bootstrap`,
  `tfae_isDonsker_poissonMultProc_bootProcLInf_ratHalfLine`,
  `exists_weakConv_poissonMultProc_ratHalfLine_of_bootstrap`.

## Deviations from the book

* The book shows that `‖Ŷₙ − Ĝₙ‖_𝓕 → 0` in conditional probability given almost every sample,
  using the Glivenko–Cantelli property through Lemma 3.7.16 (a multiplier Glivenko–Cantelli
  theorem with exchangeable weights) and the sets `I_{nj}` of indices drawn at least `j` times.
  Here only the unconditional statement is needed (the converse of Theorem 2.9.2 uses
  unconditional weak convergence), and the coupled distance is bounded in mean directly: the
  first occurrences of the extra draws are distinct, so by exchangeability their sum has the
  law of a sum of i.i.d. centered terms, controlled by the Glivenko–Cantelli property in mean;
  each repeated draw is bounded by the envelope, and the expected number of repetitions among
  `|Nₙ − n|` draws is at most `E|Nₙ − n|²/n = 1`. Lemma 3.7.16 is therefore not needed.
* The outer expectations on the two weight spaces are compared weight by weight, which avoids
  a coupling map on a common probability space and the perfectness it would require.
* Pointwise measurability (Example 2.3.4, p. 174) and an envelope `G ∈ L₂(P)` are assumed in
  (iii) ⇒ (i) (the book: measurable members and a finite envelope). The `L₂(P)` envelope is
  used by the Glivenko–Cantelli step (the book's preliminary assumption `P*Fᵖ < ∞`, `p > 1`)
  and by the library's converse of Theorem 2.9.2; the coupling itself needs only an integrable
  envelope. The finite-envelope versions are
  `isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope` and
  `tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`
  (`EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff`).
* The limit in (ii) and (iii) is any tight Borel law (the book: the `P`-Brownian bridge).

## Not covered

* The removal of `P*Fᵖ < ∞` from the Glivenko–Cantelli step through the Lévy-type inequality for
  the bootstrap values (Proposition A.1.2 adapted, p. 496) and Problem 2.3.2 is in
  `Bootstrap/DonskerFiniteEnvelopeLevy.lean`, which also gives `Ŷₙ ⇝ ν` under (iii) with a finite
  envelope (`exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf`). Theorem 3.7.1 without the
  `L₂(P)` envelope ((iii) ⇒ (i) and the equivalence under a finite envelope) is in
  `EmpiricalProcess.Bootstrap.DonskerFiniteEnvelopeIff`.
* Lemma 3.7.16 itself, and the conditional (almost sure) form of `‖Ŷₙ − Ĝₙ‖_𝓕 → 0`.
* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Outer integrals over a countable factor embedded by an injective map -/

section DiscreteFactor

variable {α K B : Type*} [MeasurableSpace α] [MeasurableSpace K] [Countable K]
  [MeasurableSingletonClass K] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- **Outer integrals over a countably supported factor** (Lemma 1.2.7, p. 11, with equality, in
the discrete case): if `ν = φ_* γ` for a law `γ` on a countable space `K` and an injective map
`φ : K → B` into a space with measurable singletons, then
`E*_{μ × ν} T = ∫ E*_μ T(·, φ k) dγ(k)`. No measurability of `T` is assumed. -/
theorem outerLIntegral_prod_map_eq_lintegral {μ : Measure α} [IsFiniteMeasure μ]
    {γ : Measure K} [SFinite γ] {φ : K → B} (hφ : Function.Injective φ)
    (T : α × B → ℝ≥0∞) :
    outerLIntegral (μ.prod (γ.map φ)) T =
      ∫⁻ k, outerLIntegral μ (fun a => T (a, φ k)) ∂γ := by
  classical
  have hφm : Measurable φ := measurable_of_countable φ
  have hψ : Measurable (Prod.map id φ : α × K → α × B) := measurable_id.prodMap hφm
  have hmap : (μ.prod γ).map (Prod.map id φ) = μ.prod (γ.map φ) := by
    rw [← Measure.map_prod_map μ γ measurable_id hφm, Measure.map_id]
  rw [← outerLIntegral_prod_eq_lintegral_of_countable (μ := μ) (ν := γ)
    (fun p => T (p.1, φ p.2))]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
    set V : α × B → ℝ≥0∞ := fun p => (⨆ k, if p.2 = φ k then U (p.1, k) else 0) +
      if p.2 ∈ range φ then 0 else ⊤ with hV
    have hVm : Measurable V := by
      refine (Measurable.iSup fun k => ?_).add ?_
      · exact Measurable.ite ((measurableSet_singleton (φ k)).preimage measurable_snd)
          (hU.comp (measurable_fst.prodMk measurable_const)) measurable_const
      · exact Measurable.ite ((countable_range φ).measurableSet.preimage measurable_snd)
          measurable_const measurable_const
    have hTV : ∀ p, T p ≤ V p := by
      rintro ⟨a, b⟩
      by_cases hb : b ∈ range φ
      · obtain ⟨k, rfl⟩ := hb
        refine (hTU (a, k)).trans (le_add_right (le_iSup_of_le k ?_))
        simp
      · simp only [V]
        rw [ite_eq_right_iff.2 fun h => absurd h hb, add_top]
        exact le_top
    calc outerLIntegral (μ.prod (γ.map φ)) T ≤ ∫⁻ p, V p ∂(μ.prod (γ.map φ)) :=
          outerLIntegral_le_lintegral hVm hTV
      _ = ∫⁻ p, V (Prod.map id φ p) ∂(μ.prod γ) := by rw [← hmap, lintegral_map hVm hψ]
      _ = ∫⁻ p, U p ∂(μ.prod γ) := by
          congr 1
          funext p
          simp only [V, Prod.map_fst, Prod.map_snd, id, mem_range_self, ite_true, add_zero]
          refine le_antisymm (iSup_le fun k' => ?_) (le_iSup_of_le p.2 (by simp))
          split_ifs with h
          · obtain rfl := hφ h
            exact le_rfl
          · exact zero_le
  · rw [← hmap]
    exact outerLIntegral_comp_le hψ T

end DiscreteFactor

/-! ### Comparing outer expectations through a coupling of discrete weights -/

section Coupling

/-- Two finite numbers that are within `e` of each other in both directions have real values
within `e`. -/
theorem ofReal_abs_toReal_sub_le {x y e : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (h1 : x ≤ y + e)
    (h2 : y ≤ x + e) : ENNReal.ofReal |x.toReal - y.toReal| ≤ e := by
  by_cases he : e = ⊤
  · simp [he]
  have h1' : x.toReal ≤ y.toReal + e.toReal := by
    rw [← ENNReal.toReal_add hy he]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hy, he⟩) h1
  have h2' : y.toReal ≤ x.toReal + e.toReal := by
    rw [← ENNReal.toReal_add hx he]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, he⟩) h2
  rw [← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)

/-- For a map bounded by `1`, `E*R = E*(R + 1) − 1` with `E*(R + 1)` a `[0, ∞]`-valued outer
integral. -/
theorem outerExp_eq_toReal_outerLIntegral_add_one {W : Type*} [MeasurableSpace W]
    {ν : Measure W} [IsProbabilityMeasure ν] {R : W → ℝ} (hR : ∀ p, |R p| ≤ 1) :
    outerExp ν R = (outerLIntegral ν fun p => ENNReal.ofReal (R p + 1)).toReal - 1 := by
  have hRb : IsBoundedMap R := ⟨1, hR⟩
  have h1 := outerExp_add_const (μ := ν) hRb 1
  rw [outerExp_eq_toReal_outerLIntegral (hRb.add_const 1)
    (fun p => by linarith [(abs_le.1 (hR p)).1])] at h1
  linarith

/-- For a map bounded by `1`, the outer integral of `R + 1` is finite. -/
theorem outerLIntegral_ofReal_add_one_ne_top {W : Type*} [MeasurableSpace W]
    {ν : Measure W} [IsProbabilityMeasure ν] {R : W → ℝ} (hR : ∀ p, |R p| ≤ 1) :
    outerLIntegral ν (fun p => ENNReal.ofReal (R p + 1)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _p, ENNReal.ofReal 2 ∂ν) (by simp)
    (outerLIntegral_le_lintegral measurable_const fun p => ENNReal.ofReal_le_ofReal ?_)
  linarith [(abs_le.1 (hR p)).2]

variable {Ω A K B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A]
  [MeasurableSingletonClass A] [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]
  [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace C]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {α : Measure A} [IsProbabilityMeasure α]
  {γ : Measure K} [IsProbabilityMeasure γ] {ρ : Measure C}

omit [MeasurableSpace B] [MeasurableSingletonClass B] [IsProbabilityMeasure α]
  [IsProbabilityMeasure γ] in
/-- The one-sided step of `ofReal_abs_outerExp_sub_le_of_coupling`, for `[0, ∞]`-valued maps:
`E*_{μ × α} S ≤ E*_{μ × φ_* γ} T + ∫∫ E` when `S(ω, a c) ≤ T(ω, φ(κ c)) + E(ω, c)`. -/
theorem outerLIntegral_le_of_coupling {φ : K → B} {a : C → A} {κ : C → K} (hκ : Measurable κ)
    (hα : ∀ F : A → ℝ≥0∞, ∫⁻ c, F (a c) ∂ρ = ∫⁻ x, F x ∂α)
    (hγ : ∀ F : K → ℝ≥0∞, ∫⁻ c, F (κ c) ∂ρ = ∫⁻ k, F k ∂γ)
    (S : Ω × A → ℝ≥0∞) (T : Ω × B → ℝ≥0∞) {E : Ω → C → ℝ≥0∞}
    (hEm : ∀ c, Measurable fun ω => E ω c) (hE : ∀ ω c, S (ω, a c) ≤ T (ω, φ (κ c)) + E ω c) :
    outerLIntegral (μ.prod α) S ≤
      ∫⁻ k, outerLIntegral μ (fun ω => T (ω, φ k)) ∂γ + ∫⁻ c, ∫⁻ ω, E ω c ∂μ ∂ρ := by
  have hm : Measurable fun c => outerLIntegral μ (fun ω => T (ω, φ (κ c))) :=
    (measurable_of_countable (fun k : K => outerLIntegral μ fun ω => T (ω, φ k))).comp hκ
  rw [outerLIntegral_prod_eq_lintegral_of_countable, ← hα, ← hγ, ← lintegral_add_left hm]
  refine lintegral_mono fun c => ?_
  calc outerLIntegral μ (fun ω => S (ω, a c))
      ≤ outerLIntegral μ (fun ω => T (ω, φ (κ c)) + E ω c) := outerLIntegral_mono fun ω => hE ω c
    _ ≤ _ := (outerLIntegral_add_le _ _).trans (by rw [outerLIntegral_of_measurable (hEm c)])

/-- **Outer expectations of bounded maps of two processes coupled through discrete weights**:
let `Ŝ(ω, x)`, `x ∈ A`, and `T̂(ω, y)`, `y ∈ B`, be real maps bounded by `1`, with `A` countable
under a law `α`, and `B ⊇ φ(K)` carrying `φ_* γ` for a law `γ` on a countable `K` and an
injective `φ`. If `(a, κ) : C → A × K` is a coupling of `α` and `γ` under `ρ` and
`|T̂(ω, φ(κ c)) − Ŝ(ω, a c)| ≤ E(ω, c)` with `E(·, c)` measurable, then
`|E*_{μ × φ_* γ} T̂ − E*_{μ × α} Ŝ| ≤ ∫∫ E dμ dρ`. Neither `Ŝ` nor `T̂` need be measurable: the
weights being discrete, the outer expectations split as means over the weights of outer
expectations over `μ` (`outerLIntegral_prod_eq_lintegral_of_countable`,
`outerLIntegral_prod_map_eq_lintegral`), and these can be compared weight by weight. -/
theorem ofReal_abs_outerExp_sub_le_of_coupling {φ : K → B} (hφ : Function.Injective φ)
    {a : C → A} {κ : C → K} (ha : Measurable a) (hκ : Measurable κ)
    (hα : ∀ F : A → ℝ≥0∞, ∫⁻ c, F (a c) ∂ρ = ∫⁻ x, F x ∂α)
    (hγ : ∀ F : K → ℝ≥0∞, ∫⁻ c, F (κ c) ∂ρ = ∫⁻ k, F k ∂γ)
    {S : Ω × A → ℝ} {T : Ω × B → ℝ} (hS : ∀ p, |S p| ≤ 1) (hT : ∀ p, |T p| ≤ 1)
    {E : Ω → C → ℝ≥0∞} (hEm : ∀ c, Measurable fun ω => E ω c)
    (hE : ∀ ω c, ENNReal.ofReal |T (ω, φ (κ c)) - S (ω, a c)| ≤ E ω c) :
    ENNReal.ofReal |outerExp (μ.prod (γ.map φ)) T - outerExp (μ.prod α) S| ≤
      ∫⁻ c, ∫⁻ ω, E ω c ∂μ ∂ρ := by
  set S' : Ω × A → ℝ≥0∞ := fun p => ENNReal.ofReal (S p + 1)
  set T' : Ω × B → ℝ≥0∞ := fun p => ENNReal.ofReal (T p + 1)
  have hpt : ∀ u v : ℝ, ENNReal.ofReal (u + 1) ≤ ENNReal.ofReal (v + 1) +
      ENNReal.ofReal |u - v| := fun u v =>
    (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (u - v)])).trans
      ENNReal.ofReal_add_le
  rw [outerExp_eq_toReal_outerLIntegral_add_one hT,
    outerExp_eq_toReal_outerLIntegral_add_one hS, sub_sub_sub_cancel_right]
  refine ofReal_abs_toReal_sub_le (outerLIntegral_ofReal_add_one_ne_top hT)
    (outerLIntegral_ofReal_add_one_ne_top hS) ?_ ?_
  · -- `E*T' ≤ E*S' + Err`
    have hm : Measurable fun c => outerLIntegral μ (fun ω => S' (ω, a c)) :=
      (measurable_of_countable (fun x : A => outerLIntegral μ fun ω => S' (ω, x))).comp ha
    rw [outerLIntegral_prod_map_eq_lintegral hφ, ← hγ,
      outerLIntegral_prod_eq_lintegral_of_countable, ← hα, ← lintegral_add_left hm]
    refine lintegral_mono fun c => ?_
    calc outerLIntegral μ (fun ω => T' (ω, φ (κ c)))
        ≤ outerLIntegral μ (fun ω => S' (ω, a c) + E ω c) := outerLIntegral_mono fun ω =>
          (hpt _ _).trans (add_le_add le_rfl (hE ω c))
      _ ≤ _ := (outerLIntegral_add_le _ _).trans (by rw [outerLIntegral_of_measurable (hEm c)])
  · -- `E*S' ≤ E*T' + Err`
    rw [outerLIntegral_prod_map_eq_lintegral hφ]
    refine outerLIntegral_le_of_coupling hκ hα hγ S' T' hEm fun ω c => ?_
    refine (hpt _ _).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm]
    exact hE ω c

end Coupling

/-! ### Centred sums over a countable class -/

section CentredSums

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) (𝓖 : Set (𝒳 → ℝ))

variable {P 𝓖}

/-- `centeredSumSup` is measurable in the sample for a countable class of measurable functions. -/
theorem measurable_centeredSumSup (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι) {y : Ω → ι → 𝒳}
    (hy : ∀ j, Measurable fun ω => y ω j) : Measurable fun ω => centeredSumSup P 𝓖 s (y ω) :=
  Measurable.biSup _ h𝓖c fun g hg => (Finset.measurable_sum _ fun j _ =>
    ((h𝓖m g hg).comp (hy j)).sub_const _).eNorm

/-- **Pointwise approximation passes to centered sums** (Example 2.3.4, p. 174): if every
`f ∈ 𝓕` is a pointwise limit of members of `𝓖 ⊆ 𝓕` and `𝓕` has an integrable envelope, then
`|∑_{j ∈ s} (f(y_j) − Pf)| ≤ sup_{g ∈ 𝓖} |∑_{j ∈ s} (g(y_j) − Pg)|`. -/
theorem enorm_sum_sub_integral_le_centeredSumSup {𝓕 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {f : 𝒳 → ℝ}
    (hf : f ∈ 𝓕) {ι : Type*} (s : Finset ι) (y : ι → 𝒳) :
    ‖∑ j ∈ s, (f (y j) - ∫ z, f z ∂P)‖ₑ ≤ centeredSumSup P 𝓖 s y := by
  obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
  have hint : Tendsto (fun k => ∫ z, g k z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
    tendsto_integral_of_dominated_convergence G
      (fun k => (h𝓖m _ (hg𝓖 k)).aestronglyMeasurable) hGi
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hG _ (h𝓖𝓕 (hg𝓖 k)) z)
      (Eventually.of_forall hgf)
  have hsum : Tendsto (fun k => ∑ j ∈ s, (g k (y j) - ∫ z, g k z ∂P)) atTop
      (𝓝 (∑ j ∈ s, (f (y j) - ∫ z, f z ∂P))) :=
    tendsto_finsetSum _ fun j _ => (hgf (y j)).sub hint
  exact le_of_tendsto' ((continuous_eNorm.tendsto _).comp hsum) fun k =>
    le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) => ‖∑ j ∈ s, (g (y j) - ∫ z, g z ∂P)‖ₑ) (g k)
      (hg𝓖 k) le_rfl

variable [IsProbabilityMeasure P]

/-- **Exchangeability of i.i.d. coordinates**: the mean of `‖∑_{i ∈ A} (δ_{Xᵢ} − P)‖_𝓖` under
`Pⁿ` depends only on `#A` (the coordinate projection onto `A` is perfect, Lemma 1.2.5,
p. 10). -/
theorem lintegral_centeredSumSup_finset (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {n : ℕ} (A : Finset (Fin n)) :
    ∫⁻ x, centeredSumSup P 𝓖 A x ∂(Measure.pi fun _ : Fin n => P) =
      ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin A.card => P) := by
  classical
  set Z : 𝒳 → 𝓖 → ℝ := fun z t => (t : 𝒳 → ℝ) z - ∫ w, (t : 𝒳 → ℝ) w ∂P
  have hconv : ∀ {ι : Type} [Fintype ι] (s : Finset ι) (x : ι → 𝒳),
      centeredSumSup P 𝓖 s x = ⨆ t : 𝓖, ‖∑ i ∈ s, Z (x i) t‖ₑ := fun s x => by
    rw [centeredSumSup, iSup_subtype']
  have h1 := outerLIntegral_pi_sum_filter P Z (ι := Fin n) (· ∈ A)
  have h2 := piSumOuterMean_congr P Z (Fintype.equivFinOfCardEq (Fintype.card_coe A))
  have hfil : Finset.univ.filter (· ∈ A) = A := by ext; simp
  rw [hfil] at h1
  rw [← outerLIntegral_of_measurable (measurable_centeredSumSup h𝓖c h𝓖m _ fun j =>
      measurable_pi_apply j),
    ← outerLIntegral_of_measurable (measurable_centeredSumSup h𝓖c h𝓖m _ fun j =>
      measurable_pi_apply j)]
  simp only [hconv]
  rw [Subsingleton.elim (Finset.Subtype.fintype A) (Subtype.fintype fun x => x ∈ A)] at h2
  rw [h1, h2, piSumOuterMean]

/-- The crude bound `E‖∑_{i ≤ L} (δ_{Xᵢ} − P)‖_𝓖 ≤ L · E sup_{g ∈ 𝓖} |g(X₁) − Pg|`. -/
theorem lintegral_centeredSumSup_univ_le (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (L : ℕ) :
    ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P) ≤
      L * ∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P := by
  have hHm : Measurable fun z => ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ :=
    Measurable.biSup _ h𝓖c fun g hg => ((h𝓖m g hg).sub_const _).eNorm
  calc ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)
      ≤ ∫⁻ y, ∑ i : Fin L, ⨆ g ∈ 𝓖, ‖g (y i) - ∫ w, g w ∂P‖ₑ
          ∂(Measure.pi fun _ : Fin L => P) := by
        refine lintegral_mono fun y => iSup₂_le fun g hg => ?_
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) => ‖g (y i) - ∫ w, g w ∂P‖ₑ) g hg le_rfl
    _ = L * ∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P := by
        rw [lintegral_finsetSum _ fun i _ => (show Measurable fun y : Fin L → 𝒳 =>
          ⨆ g ∈ 𝓖, ‖g (y i) - ∫ w, g w ∂P‖ₑ from hHm.comp (measurable_pi_apply i))]
        simp only [fun i => (measurePreserving_eval (fun _ : Fin L => P) i).lintegral_comp hHm,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Resampling with repetitions** (the coupling step of the proof of Theorem 3.7.1,
pp. 494–495): for indices `Z : ℕ → Fin n` and a finite set `E` of draws,
`E_X ‖∑_{j ∈ E} (δ_{X_{Z_j}} − P)‖_𝓖` is at most the mean of a sum of at most `#E` i.i.d.
centered terms plus `E sup_g |g(X₁) − Pg|` times the number of pairs `j' < j` in `E` with
`Z_{j'} = Z_j`. The first occurrences of the distinct indices give the first term; each repeated
draw is bounded by the envelope. -/
theorem lintegral_centeredSumSup_comp_le (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    {n : ℕ} (E : Finset ℕ) (Z : ℕ → Fin n) {M : ℝ≥0∞}
    (hM : ∀ L ≤ E.card,
      ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P) ≤ M) :
    ∫⁻ x, centeredSumSup P 𝓖 E (fun j => x (Z j)) ∂(Measure.pi fun _ : Fin n => P) ≤
      M + (∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P) *
        ∑ j ∈ E, ∑ j' ∈ E.filter (· < j), if Z j' = Z j then 1 else 0 := by
  classical
  set H : 𝒳 → ℝ≥0∞ := fun z => ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ with hHdef
  have hHm : Measurable H := Measurable.biSup _ h𝓖c fun g hg => ((h𝓖m g hg).sub_const _).eNorm
  set p : ℕ → Prop := fun j => ∀ j' ∈ E, j' < j → Z j' ≠ Z j with hp
  set F := E.filter p
  set R := E.filter fun j => ¬p j
  have hinj : Set.InjOn Z F := by
    intro j₁ h₁ j₂ h₂ heq
    have h₁' := Finset.mem_filter.1 h₁
    have h₂' := Finset.mem_filter.1 h₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact h₂'.2 j₁ h₁'.1 h heq
    · exact h₁'.2 j₂ h₂'.1 h heq.symm
  have hpt : ∀ x : Fin n → 𝒳, centeredSumSup P 𝓖 E (fun j => x (Z j)) ≤
      centeredSumSup P 𝓖 (F.image Z) x + ∑ j ∈ R, H (x (Z j)) := by
    intro x
    refine iSup₂_le fun g hg => ?_
    rw [← Finset.sum_filter_add_sum_filter_not E p]
    refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [← Finset.sum_image (f := fun i => g (x i) - ∫ w, g w ∂P) hinj]
      exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) =>
        ‖∑ i ∈ F.image Z, (g (x i) - ∫ w, g w ∂P)‖ₑ) g hg le_rfl
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) => ‖g (x (Z j)) - ∫ w, g w ∂P‖ₑ) g hg
        le_rfl
  have hR : (R.card : ℝ≥0∞) ≤ ∑ j ∈ E, ∑ j' ∈ E.filter (· < j),
      if Z j' = Z j then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j => ¬p j) E) fun _ _ _ => zero_le)
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hjE, hjp⟩ := Finset.mem_filter.1 hj
    simp only [hp, not_forall, not_not, exists_prop] at hjp
    obtain ⟨j', hj'E, hj'j, hZ⟩ := hjp
    rw [Nat.cast_one]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if Z j' = Z j then (1 : ℝ≥0∞)
      else 0) (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨hj'E, hj'j⟩))
    simp [hZ]
  calc ∫⁻ x, centeredSumSup P 𝓖 E (fun j => x (Z j)) ∂(Measure.pi fun _ : Fin n => P)
      ≤ ∫⁻ x, (centeredSumSup P 𝓖 (F.image Z) x + ∑ j ∈ R, H (x (Z j)))
          ∂(Measure.pi fun _ : Fin n => P) := lintegral_mono hpt
    _ = ∫⁻ x, centeredSumSup P 𝓖 (F.image Z) x ∂(Measure.pi fun _ : Fin n => P) +
          R.card * ∫⁻ z, H z ∂P := by
        rw [lintegral_add_left (measurable_centeredSumSup h𝓖c h𝓖m _ fun j =>
          measurable_pi_apply j), lintegral_finsetSum _ fun j _ =>
          (show Measurable fun x : Fin n → 𝒳 => H (x (Z j)) from
            hHm.comp (measurable_pi_apply _))]
        simp only [fun j => (measurePreserving_eval (fun _ : Fin n => P) (Z j)).lintegral_comp
          hHm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ M + (∫⁻ z, H z ∂P) * ∑ j ∈ E, ∑ j' ∈ E.filter (· < j),
          if Z j' = Z j then 1 else 0 := by
        rw [lintegral_centeredSumSup_finset h𝓖c h𝓖m, mul_comm]
        refine add_le_add (hM _ ?_) (mul_le_mul_of_nonneg_left hR zero_le)
        exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

end CentredSums

/-! ### The joint construction of the multinomial and the Poisson weights -/

section Weights

/-- `E|N − n|² = n` for `N ~ Po(n)`, with `|N − n|` written as `max N n − min N n`. -/
theorem lintegral_poissonMeasure_dist_sq (n : ℕ) :
    ∫⁻ m, ((max m n - min m n : ℕ) : ℝ≥0∞) ^ 2 ∂poissonMeasure n = n := by
  have hd : ∀ m : ℕ, ((max m n - min m n : ℕ) : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal (((m : ℝ) - n) ^ 2) := by
    intro m
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    congr 1
    rcases le_total m n with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]; ring
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
  simp_rw [hd]
  rw [lintegral_countable']
  have hs := hasSum_poisson_mul_sub_sq (n : ℝ≥0)
  simp only [NNReal.coe_natCast] at hs
  calc ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) - n) ^ 2) * poissonMeasure n {m}
      = ∑' m : ℕ, ENNReal.ofReal (Real.exp (-n) * n ^ m / m.factorial * ((m : ℝ) - n) ^ 2) := by
        refine tsum_congr fun m => ?_
        rw [poissonMeasure_singleton, NNReal.coe_natCast, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]
    _ = ENNReal.ofReal (∑' m : ℕ, Real.exp (-n) * n ^ m / m.factorial * ((m : ℝ) - n) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
    _ = n := by rw [hs.tsum_eq, ENNReal.ofReal_natCast]

/-- `t ≤ 1 + t²` for `t = n^{-1/2} d ≥ 0`. -/
theorem ofReal_inv_sqrt_mul_le_one_add {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ENNReal.ofReal (√(n : ℝ))⁻¹ * d ≤ 1 + (n : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞) ^ 2 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
    ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set t := (√(n : ℝ))⁻¹ * d with ht
  have ht2 : t ^ 2 = (n : ℝ)⁻¹ * (d : ℝ) ^ 2 := by
    rw [ht, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h0 : 0 ≤ t := by positivity
  rw [← ht2]
  nlinarith [sq_nonneg (t - 1)]

/-- The weights `Mₙᵢ − 1` and `M_{Nₙ,i} − 1` are recovered from counts by `k ↦ k − 1`; the
Poisson multiplier law is the image of `Po(1)^n`. -/
theorem map_pi_poissonMeasure_sub_one (n : ℕ) :
    (Measure.pi fun _ : Fin n => poissonMeasure 1).map (fun k i => (k i : ℝ) - 1) =
      Measure.pi fun _ : Fin n => poissonMultLaw := by
  exact Measure.pi_map_pi (μ := fun _ : Fin n => poissonMeasure 1)
    (f := fun _ (t : ℕ) => (t : ℝ) - 1) (fun _ => (measurable_of_countable _).aemeasurable)

/-- Integrals under the uniform law `unifLaw id` on a finite set are uniform averages. -/
theorem lintegral_unifLaw_id {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (F : W → ℝ≥0∞) :
    ∫⁻ w, F w ∂unifLaw (id : W → W) = unifAvg F := by
  rw [unifLaw, lintegral_smul_measure, lintegral_finsetSum_measure, unifAvg]
  simp [lintegral_dirac]

variable {n : ℕ} [NeZero n]

/-- Two distinct draws of an i.i.d. uniform sequence on `Fin n` coincide with probability
`1/n`. -/
theorem canonLaw_unifMeasure_eq_eq {j' j : ℕ} (h : j' ≠ j) :
    canonLaw (unifMeasure (Fin n)) {Z | Z j' = Z j} = (n : ℝ≥0∞)⁻¹ := by
  have hind := (iIndepFun_canonSample (unifMeasure (Fin n))).indepFun h
  have hset : {Z : ℕ → Fin n | Z j' = Z j} =
      ⋃ i : Fin n, (canonSample j' ⁻¹' {i} ∩ canonSample j ⁻¹' {i}) := by
    ext Z
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
      canonSample]
    exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ => h1.trans h2.symm⟩
  have hm : ∀ k (i : Fin n), canonLaw (unifMeasure (Fin n)) (canonSample k ⁻¹' {i}) =
      (n : ℝ≥0∞)⁻¹ := fun k i => by
    rw [← Measure.map_apply (measurable_canonSample k) (measurableSet_singleton i),
      map_canonSample, unifMeasure_singleton, Fintype.card_fin]
  have hi : ∀ i : Fin n, canonLaw (unifMeasure (Fin n))
      (canonSample j' ⁻¹' {i} ∩ canonSample j ⁻¹' {i}) = (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ :=
    fun i => by
      rw [hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton i)
        (measurableSet_singleton i), hm, hm]
  rw [hset, measure_iUnion]
  · rw [tsum_fintype]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [NeZero.ne n]) (by simp), one_mul]
  · intro i i' hii'
    rw [Function.onFun, Set.disjoint_left]
    rintro Z ⟨h1, -⟩ ⟨h2, -⟩
    simp only [mem_preimage, mem_singleton_iff] at h1 h2
    exact hii' (h1.symm.trans h2)
  · exact fun i => ((measurable_canonSample j') (measurableSet_singleton i)).inter
      ((measurable_canonSample j) (measurableSet_singleton i))

/-- The mean number of coinciding pairs `j' < j` among the draws indexed by `E` is at most
`#E² / n`. -/
theorem lintegral_sum_coincidences_le (E : Finset ℕ) :
    ∫⁻ Z, ∑ j ∈ E, ∑ j' ∈ E.filter (· < j), (if Z j' = Z j then 1 else 0 : ℝ≥0∞)
      ∂canonLaw (unifMeasure (Fin n)) ≤ E.card * E.card * (n : ℝ≥0∞)⁻¹ := by
  have hm : ∀ j' j, MeasurableSet {Z : ℕ → Fin n | Z j' = Z j} := fun j' j =>
    measurableSet_eq_fun (measurable_pi_apply j') (measurable_pi_apply j)
  have hmi : ∀ j' j, Measurable fun Z : ℕ → Fin n => (if Z j' = Z j then 1 else 0 : ℝ≥0∞) :=
    fun j' j => Measurable.ite (hm j' j) measurable_const measurable_const
  rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun j' _ => hmi j' j]
  calc ∑ j ∈ E, ∫⁻ Z, ∑ j' ∈ E.filter (· < j), (if Z j' = Z j then 1 else 0 : ℝ≥0∞)
        ∂canonLaw (unifMeasure (Fin n))
      ≤ ∑ j ∈ E, ∑ _j' ∈ E, (n : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_finsetSum _ fun j' _ => hmi j' j]
        refine (Finset.sum_le_sum fun j' hj' => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (· < j) E)
            fun _ _ _ => zero_le)
        rw [← canonLaw_unifMeasure_eq_eq (Finset.mem_filter.1 hj').2.ne,
          ← lintegral_indicator_one (hm j' j)]
        refine le_of_eq (lintegral_congr fun Z => ?_)
        simp [Set.indicator_apply]
    _ = E.card * E.card * (n : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **The first marginal of the joint construction** (proof of Theorem 3.7.1, p. 494): with
`Nₙ ~ Po(n)` independent of an i.i.d. uniform sequence `Z` on `Fin n`, the first `n` draws
`(Z₀, …, Z_{n−1})` are uniform on `Fin n → Fin n`. -/
theorem lintegral_poissonCoupling_fst (F : (Fin n → Fin n) → ℝ≥0∞) :
    ∫⁻ c, F (seqTake n c.2) ∂(poissonMeasure n).prod (canonLaw (unifMeasure (Fin n))) =
      ∫⁻ x, F x ∂unifLaw (id : (Fin n → Fin n) → _) := by
  have hF : Measurable F := measurable_of_countable F
  have hseq : Measurable (seqTake (𝒳 := Fin n) n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  calc ∫⁻ c, F (seqTake n c.2) ∂(poissonMeasure n).prod (canonLaw (unifMeasure (Fin n)))
      = ∫⁻ Z, F (seqTake n Z) ∂((poissonMeasure n).prod
          (canonLaw (unifMeasure (Fin n)))).map Prod.snd :=
        (lintegral_map (hF.comp hseq) measurable_snd).symm
    _ = ∫⁻ Z, F (seqTake n Z) ∂canonLaw (unifMeasure (Fin n)) := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
    _ = ∫⁻ x, F x ∂(canonLaw (unifMeasure (Fin n))).map (seqTake n) :=
        (lintegral_map hF hseq).symm
    _ = _ := by rw [map_canonLaw_seqTake, lintegral_pi_unifMeasure, lintegral_unifLaw_id]

/-- **The second marginal of the joint construction** (§3.7.1, p. 493: `M_{Nₙ,1}, …, M_{Nₙ,n}`
are i.i.d. Poisson with mean `1`): the letter counts of the first `Nₙ` draws are i.i.d.
`Po(1)` (Poisson thinning, `lintegral_poisson_unifAvg_countVec`). -/
theorem lintegral_poissonCoupling_snd (F : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ c, F (countVec (seqTake c.1 c.2))
        ∂(poissonMeasure n).prod (canonLaw (unifMeasure (Fin n))) =
      ∫⁻ k, F k ∂Measure.pi fun _ : Fin n => poissonMeasure 1 := by
  have hseq : ∀ m, Measurable (seqTake (𝒳 := Fin n) m) := fun m =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmeas : Measurable fun c : ℕ × (ℕ → Fin n) => F (countVec (seqTake c.1 c.2)) :=
    measurable_from_prod_countable_right fun m =>
      (measurable_of_countable (fun J : Fin m → Fin n => F (countVec J))).comp (hseq m)
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ m, ∫⁻ Z, F (countVec (seqTake m Z)) ∂canonLaw (unifMeasure (Fin n)) =
      unifAvg fun J : Fin m → Fin n => F (countVec J) := fun m => by
    rw [← lintegral_pi_unifMeasure, ← map_canonLaw_seqTake,
      lintegral_map (measurable_of_countable _) (hseq m)]
  simp_rw [hinner]
  rw [lintegral_poisson_unifAvg_countVec, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.2 (NeZero.ne n))]

end Weights

/-! ### The difference of the Poissonized and the bootstrap process -/

section Difference

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {𝓕 𝓖 : Set (𝒳 → ℝ)} {G H : 𝒳 → ℝ}

/-- `|∑_{j < m} bⱼ − ∑_{j < n} bⱼ|` is the absolute sum over the draws between `m` and `n`. -/
theorem abs_sum_range_sub_sum_range (b : ℕ → ℝ) (m n : ℕ) :
    |∑ j ∈ Finset.range m, b j - ∑ j ∈ Finset.range n, b j| =
      |∑ j ∈ Finset.Ico (min m n) (max m n), b j| := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h, ← Finset.sum_range_add_sum_Ico b h, sub_add_cancel_left,
      abs_neg]
  · rw [min_eq_right h, max_eq_left h, ← Finset.sum_range_add_sum_Ico b h, add_sub_cancel_left]

/-- A bound on all coordinates, in `[0, ∞]`, bounds the norm in `ℓ^∞(T)`. -/
theorem ofReal_norm_le_of_forall {T : Type*} (z : LInf T) {X : ℝ≥0∞}
    (h : ∀ t, ENNReal.ofReal |z t| ≤ X) : ENNReal.ofReal ‖z‖ ≤ X := by
  by_cases hX : X = ⊤
  · simp [hX]
  rw [← ENNReal.ofReal_toReal hX]
  refine ENNReal.ofReal_le_ofReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun t => ?_)
  rw [Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_iff_le_toReal hX).1 (h t)

variable {n : ℕ} [NeZero n]

/-- **The coupled difference** (proof of Theorem 3.7.1, p. 495): if the bootstrap indices are
the first `n` draws of a sequence `Z` and the Poisson weights are the counts of its first `m`
draws, then `Ŷₙ − Ĝₙ = n^{-1/2} (∑_{j < m} − ∑_{j < n}) (δ_{X_{Z_j}} − P)`. -/
theorem multProcCenteredLInf_countVec_sub_bootProcLInf (hHi : Integrable H P)
    (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (ω : ℕ → 𝒳) (m : ℕ)
    (Z : ℕ → Fin n) (f : 𝓕) :
    (multProcCenteredLInf P hHi hH (fun i : Fin n =>
        ((countVec (W := Fin n) (seqTake (𝒳 := Fin n) m Z) i : ℝ) - 1, canonSample i ω)) -
      bootProcLInf hG (fun i : Fin n => canonSample i ω) (seqTake (𝒳 := Fin n) n Z)) f =
      (√(n : ℝ))⁻¹ * (∑ j ∈ Finset.range m, ((f : 𝒳 → ℝ) (ω (Z j)) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
        ∑ j ∈ Finset.range n, ((f : 𝒳 → ℝ) (ω (Z j)) - ∫ z, (f : 𝒳 → ℝ) z ∂P)) := by
  rw [FunLike.coe_sub, Pi.sub_apply, multProcCenteredLInf_apply, bootProcLInf_apply]
  simp only [canonSample, seqTake]
  set c := ∫ z, (f : 𝒳 → ℝ) z ∂P
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hcv : ∑ i : Fin n, ((countVec (seqTake (𝒳 := Fin n) m Z) i : ℝ) - 1) *
      ((f : 𝒳 → ℝ) (ω i) - c) =
      ∑ j : Fin m, ((f : 𝒳 → ℝ) (ω (Z j)) - c) - ∑ i : Fin n, ((f : 𝒳 → ℝ) (ω i) - c) := by
    rw [Finset.sum_congr rfl fun i _ => sub_one_mul
      (countVec (seqTake (𝒳 := Fin n) m Z) i : ℝ) ((f : 𝒳 → ℝ) (ω i) - c),
      Finset.sum_sub_distrib, ← sum_comp_eq_sum_countVec (seqTake m Z)
      (fun i : Fin n => (f : 𝒳 → ℝ) (ω i) - c)]
    rfl
  rw [hcv]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (f : 𝒳 → ℝ) (ω (Z j)) - c),
    Fin.sum_univ_eq_sum_range (fun j => (f : 𝒳 → ℝ) (ω j) - c),
    Fin.sum_univ_eq_sum_range (fun j => (f : 𝒳 → ℝ) (ω (Z j)) - (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (f : 𝒳 → ℝ) (ω i)),
    Fin.sum_univ_eq_sum_range (fun j => (f : 𝒳 → ℝ) (ω j))]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- **The coupled distance in `ℓ^∞(𝓕)`** is bounded by the centered sum over the draws between
`m` and `n`, through a countable pointwise dense subclass. -/
theorem ofReal_dist_multProcCenteredLInf_bootProcLInf_le (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (ω : ℕ → 𝒳) (m : ℕ) (Z : ℕ → Fin n) :
    ENNReal.ofReal (dist (multProcCenteredLInf P hHi hH
        (fun i : Fin n =>
          ((countVec (W := Fin n) (seqTake (𝒳 := Fin n) m Z) i : ℝ) - 1, canonSample i ω)))
      (bootProcLInf hG (fun i : Fin n => canonSample i ω) (seqTake (𝒳 := Fin n) n Z))) ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ *
        centeredSumSup P 𝓖 (Finset.Ico (min m n) (max m n)) (fun j => ω (Z j)) := by
  rw [dist_eq_norm]
  refine ofReal_norm_le_of_forall _ fun f => ?_
  rw [multProcCenteredLInf_countVec_sub_bootProcLInf, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), abs_sum_range_sub_sum_range,
    ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.eNorm_eq_ofReal_abs]
  gcongr
  exact enorm_sum_sub_integral_le_centeredSumSup h𝓖𝓕 h𝓖m happrox hHi hH f.2 _ _

end Difference

/-! ### Asymptotic equivalence of the bootstrap and the Poissonized process -/

section Equivalence

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 𝓖 : Set (𝒳 → ℝ)} {G H : 𝒳 → ℝ}

/-- **The coupling bound for one sample size** (proof of Theorem 3.7.1, pp. 494–495, in mean
and unconditionally): for `h ∈ BL₁(ℓ^∞(𝓕))`, the outer expectations of `h(Ŷₙ)` (Poisson
multipliers on `(𝒳^∞ × ℝⁿ, P^∞ × Qⁿ)`) and of `h(Ĝₙ)` (bootstrap indices on
`(𝒳^∞ × (Fin n → Fin n), P^∞ × unif)`) differ by at most `n^{-1/2} (L₀ + 1) c + 2ε`, where
`c = E sup_{g ∈ 𝓖} |g(X₁) − Pg|` and `L₀, ε` are such that
`E‖∑_{i ≤ L} (δ_{Xᵢ} − P)‖_𝓖 ≤ L₀ c + ε L` for every `L`.

The two processes are coupled as in the book: `Nₙ ~ Po(n)` and an i.i.d. uniform sequence
`Z` on `Fin n`, the bootstrap indices being the first `n` draws and the Poisson weights the
counts of the first `Nₙ` draws, so that `Ŷₙ − Ĝₙ = ±n^{-1/2} ∑_{j between n and Nₙ}
(δ_{X_{Z_j}} − P)`. The discrete weights let the outer expectations be compared weight by
weight (`ofReal_abs_outerExp_sub_le_of_coupling`). -/
theorem ofReal_abs_outerExp_poissonMultProc_sub_bootProcLInf_le {n : ℕ} [NeZero n]
    (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) {L₀ : ℕ} {ε : ℝ≥0∞}
    (hb : ∀ L : ℕ, ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P) ≤
      L₀ * (∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P) + ε * L) :
    ENNReal.ofReal |outerExp ((canonLaw P).prod (Measure.pi fun _ : Fin n => poissonMultLaw))
        (fun p => h (multProcCenteredLInf P hHi hH
          (fun i : Fin n => (p.2 i, canonSample i p.1)))) -
      outerExp ((canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
        (fun p => h (bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2))| ≤
      ENNReal.ofReal (√(n : ℝ))⁻¹ *
        (((L₀ : ℝ≥0∞) + 1) * ∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P) + 2 * ε := by
  classical
  set c := ∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P with hc
  set s := ENNReal.ofReal (√(n : ℝ))⁻¹ with hs
  set φ : (Fin n → ℕ) → (Fin n → ℝ) := fun k i => (k i : ℝ) - 1 with hφdef
  have hφ : Function.Injective φ := fun k k' hk => funext fun i => by
    have := congrFun hk i
    simp only [hφdef, sub_left_inj, Nat.cast_inj] at this
    exact this
  have hseq : ∀ m, Measurable (seqTake (𝒳 := Fin n) m) := fun m =>
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hseqX : Measurable (seqTake (𝒳 := 𝒳) n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have ha : Measurable fun c' : ℕ × (ℕ → Fin n) => seqTake n c'.2 := (hseq n).comp measurable_snd
  have hκ : Measurable fun c' : ℕ × (ℕ → Fin n) => countVec (seqTake c'.1 c'.2) :=
    measurable_from_prod_countable_right fun m =>
      (measurable_of_countable (fun J : Fin m → Fin n => countVec J)).comp (hseq m)
  have hEm : ∀ c' : ℕ × (ℕ → Fin n), Measurable fun ω : ℕ → 𝒳 =>
      s * centeredSumSup P 𝓖 (Finset.Ico (min c'.1 n) (max c'.1 n)) (fun j => ω (c'.2 j)) :=
    fun c' => (measurable_centeredSumSup h𝓖c h𝓖m _ fun j => measurable_pi_apply _).const_mul _
  rw [← map_pi_poissonMeasure_sub_one n]
  refine (ofReal_abs_outerExp_sub_le_of_coupling (μ := canonLaw P)
    (α := unifLaw (id : (Fin n → Fin n) → _)) (γ := Measure.pi fun _ : Fin n => poissonMeasure 1)
    (ρ := (poissonMeasure n).prod (canonLaw (unifMeasure (Fin n)))) hφ ha hκ
    lintegral_poissonCoupling_fst lintegral_poissonCoupling_snd
    (S := fun p => h (bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2))
    (T := fun p => h (multProcCenteredLInf P hHi hH
      (fun i : Fin n => (p.2 i, canonSample i p.1))))
    (fun _ => hh.1 _) (fun _ => hh.1 _) hEm fun ω c' => ?_).trans ?_
  · -- the pointwise bound: `h` is `1`-Lipschitz
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_dist_multProcCenteredLInf_bootProcLInf_le h𝓖𝓕 h𝓖m happrox hHi hH hG ω c'.1 c'.2)
    have h1 := hh.2.dist_le_mul (multProcCenteredLInf P hHi hH (fun i : Fin n =>
      ((countVec (W := Fin n) (seqTake (𝒳 := Fin n) c'.1 c'.2) i : ℝ) - 1, canonSample i ω)))
      (bootProcLInf hG (fun i : Fin n => canonSample i ω) (seqTake (𝒳 := Fin n) n c'.2))
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1
  -- the mean of the coupled distance
  set E : ℕ → Finset ℕ := fun m => Finset.Ico (min m n) (max m n) with hE
  set d : ℕ → ℕ := fun m => max m n - min m n with hd
  have hcard : ∀ m, (E m).card = d m := fun m => Nat.card_Ico _ _
  have hpairs : ∀ m, Measurable fun Z : ℕ → Fin n => ∑ j ∈ E m, ∑ j' ∈ (E m).filter (· < j),
      (if Z j' = Z j then 1 else 0 : ℝ≥0∞) := fun m =>
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun j' _ =>
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j') (measurable_pi_apply j))
        measurable_const measurable_const
  have hper : ∀ m (Z : ℕ → Fin n), ∫⁻ ω, s * centeredSumSup P 𝓖 (E m) (fun j => ω (Z j))
      ∂canonLaw P ≤ s * ((L₀ * c + ε * d m) + c * ∑ j ∈ E m, ∑ j' ∈ (E m).filter (· < j),
        if Z j' = Z j then 1 else 0) := by
    intro m Z
    have hFm : Measurable fun x : Fin n → 𝒳 => centeredSumSup P 𝓖 (E m) (fun j => x (Z j)) :=
      measurable_centeredSumSup h𝓖c h𝓖m _ fun j => measurable_pi_apply _
    calc ∫⁻ ω, s * centeredSumSup P 𝓖 (E m) (fun j => ω (Z j)) ∂canonLaw P
        = s * ∫⁻ x, centeredSumSup P 𝓖 (E m) (fun j => x (Z j))
            ∂(Measure.pi fun _ : Fin n => P) := by
          rw [lintegral_const_mul _ (measurable_centeredSumSup h𝓖c h𝓖m _ fun j =>
            measurable_pi_apply _), ← map_canonLaw_seqTake P n, lintegral_map hFm hseqX]
          rfl
      _ ≤ _ := by
          gcongr
          refine lintegral_centeredSumSup_comp_le h𝓖c h𝓖m (E m) Z fun L hL => (hb L).trans ?_
          gcongr
          exact_mod_cast hL.trans_eq (hcard m)
  have hm2 : ∀ m, ∫⁻ Z, s * ((L₀ * c + ε * d m) + c * ∑ j ∈ E m, ∑ j' ∈ (E m).filter (· < j),
      (if Z j' = Z j then 1 else 0 : ℝ≥0∞)) ∂canonLaw (unifMeasure (Fin n)) ≤
      s * ((L₀ * c + ε * d m) + c * (d m * d m * (n : ℝ≥0∞)⁻¹)) := by
    intro m
    have hmeas : Measurable fun Z : ℕ → Fin n => (L₀ * c + ε * d m) + c * ∑ j ∈ E m,
        ∑ j' ∈ (E m).filter (· < j), (if Z j' = Z j then 1 else 0 : ℝ≥0∞) :=
      measurable_const.add ((hpairs m).const_mul c)
    rw [lintegral_const_mul _ hmeas,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (hpairs m)]
    gcongr
    have := lintegral_sum_coincidences_le (n := n) (E m)
    rwa [hcard] at this
  have hn1 : (n : ℝ≥0∞)⁻¹ * n = 1 :=
    ENNReal.inv_mul_cancel (by simp [NeZero.ne n]) (by simp)
  calc ∫⁻ c', ∫⁻ ω, s * centeredSumSup P 𝓖 (Finset.Ico (min c'.1 n) (max c'.1 n))
        (fun j => ω (c'.2 j)) ∂canonLaw P ∂(poissonMeasure n).prod (canonLaw (unifMeasure (Fin n)))
      ≤ ∫⁻ m, ∫⁻ Z, ∫⁻ ω, s * centeredSumSup P 𝓖 (E m) (fun j => ω (Z j)) ∂canonLaw P
          ∂canonLaw (unifMeasure (Fin n)) ∂poissonMeasure n := lintegral_prod_le _
    _ ≤ ∫⁻ m, s * ((L₀ * c + ε * d m) + c * (d m * d m * (n : ℝ≥0∞)⁻¹)) ∂poissonMeasure n :=
        lintegral_mono fun m => (lintegral_mono fun Z => hper m Z).trans (hm2 m)
    _ ≤ ∫⁻ m, (s * (L₀ * c) + ε + (ε * (n : ℝ≥0∞)⁻¹ + s * c * (n : ℝ≥0∞)⁻¹) *
          ((d m : ℕ) : ℝ≥0∞) ^ 2) ∂poissonMeasure n := by
        refine lintegral_mono fun m => ?_
        have h1 := ofReal_inv_sqrt_mul_le_one_add (NeZero.pos n) (d m)
        calc s * ((L₀ * c + ε * d m) + c * (d m * d m * (n : ℝ≥0∞)⁻¹))
            = s * (L₀ * c) + ε * (s * d m) + s * c * (n : ℝ≥0∞)⁻¹ * ((d m : ℕ) : ℝ≥0∞) ^ 2 := by
              ring
          _ ≤ s * (L₀ * c) + ε * (1 + (n : ℝ≥0∞)⁻¹ * ((d m : ℕ) : ℝ≥0∞) ^ 2) +
              s * c * (n : ℝ≥0∞)⁻¹ * ((d m : ℕ) : ℝ≥0∞) ^ 2 := by gcongr
          _ = _ := by ring
    _ = s * (L₀ * c) + ε + (ε * (n : ℝ≥0∞)⁻¹ + s * c * (n : ℝ≥0∞)⁻¹) * n := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_of_countable _)]
        congr 2
        exact lintegral_poissonMeasure_dist_sq n
    _ = s * (((L₀ : ℝ≥0∞) + 1) * c) + 2 * ε := by
        calc s * (L₀ * c) + ε + (ε * (n : ℝ≥0∞)⁻¹ + s * c * (n : ℝ≥0∞)⁻¹) * n
            = s * (L₀ * c) + ε + (ε * ((n : ℝ≥0∞)⁻¹ * n) + s * c * ((n : ℝ≥0∞)⁻¹ * n)) := by
              ring
          _ = _ := by rw [hn1]; ring

/-- **Asymptotic equivalence of `Ŷₙ` and `Ĝₙ` against `BL₁`** (proof of Theorem 3.7.1,
pp. 494–495: the difference `sup_h |E_M h(Ĝₙ) − E_{M,N} h(Ŷₙ)|` converges to zero), here
unconditionally: if `𝓖 ⊆ 𝓕` is countable and pointwise dense, `𝓕` has an integrable envelope
and `𝓖` is Glivenko–Cantelli in mean, `n⁻¹ E‖∑_{i ≤ n} (δ_{Xᵢ} − P)‖_𝓖 → 0`, then for every
`h ∈ BL₁(ℓ^∞(𝓕))`, `E* h(Ŷₙ) − E* h(Ĝₙ) → 0`, the outer expectations being over
`(𝒳^∞ × ℝⁿ, P^∞ × Qⁿ)` with `Q` the law of `Po(1) − 1` and over
`(𝒳^∞ × (Fin n → Fin n), P^∞ × unif)`.

Deviations from the book: the book proves `‖Ŷₙ − Ĝₙ‖_𝓕 → 0` in conditional probability given
almost every sample, from the Glivenko–Cantelli property through Lemma 3.7.16 and the sets
`I_{nj}`; here the coupled distance tends to `0` in mean (`O(n^{-1/2})` plus the
Glivenko–Cantelli rate), with a direct bound on repeated draws
(`lintegral_centeredSumSup_comp_le`), which is all that the unconditional statement needs. The
envelope `G` of the bootstrap process need not be integrable. -/
theorem tendsto_outerExp_poissonMultProc_sub_bootProcLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hmean : Tendsto (fun L : ℕ => ENNReal.ofReal (L : ℝ)⁻¹ *
      ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)) atTop (𝓝 0))
    {h : LInf 𝓕 → ℝ} (hh : h ∈ BL1 (LInf 𝓕)) :
    Tendsto (fun n => outerExp ((canonLaw P).prod (Measure.pi fun _ : Fin n => poissonMultLaw))
        (fun p => h (multProcCenteredLInf P hHi hH
          (fun i : Fin n => (p.2 i, canonSample i p.1)))) -
      outerExp ((canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
        (fun p => h (bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2))) atTop
        (𝓝 0) := by
  set c := ∫⁻ z, ⨆ g ∈ 𝓖, ‖g z - ∫ w, g w ∂P‖ₑ ∂P with hcdef
  have hc : c ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (hHi.abs.add (integrable_const (∫ x, |H x| ∂P))).lintegral_lt_top.ne
      (lintegral_mono fun z => iSup₂_le fun g hg => ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgH : ∀ x, |g x| ≤ H x := hH g (h𝓖𝓕 hg)
    have hgi : Integrable g P := hHi.mono' (h𝓖m g hg).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgH x)
    calc |g z - ∫ w, g w ∂P| ≤ |g z| + |∫ w, g w ∂P| := abs_sub _ _
      _ ≤ |H z| + ∫ x, |H x| ∂P := add_le_add ((hgH z).trans (le_abs_self _))
          (abs_integral_le_integral_abs.trans (integral_mono hgi.abs hHi.abs fun x =>
            (hgH x).trans (le_abs_self _)))
  have key : Tendsto (fun n : ℕ => ENNReal.ofReal |outerExp ((canonLaw P).prod
      (Measure.pi fun _ : Fin n => poissonMultLaw)) (fun p => h (multProcCenteredLInf P hHi hH
        (fun i : Fin n => (p.2 i, canonSample i p.1)))) -
      outerExp ((canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
        (fun p => h (bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2))|) atTop
        (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    set ε := η / 2 / 2 with hεdef
    have hε : 0 < ε := ENNReal.half_pos (ENNReal.half_pos hη.ne').ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hmean) ε hε)
    set L₀ := max N 1 with hL₀
    have hb : ∀ L : ℕ, ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y
        ∂(Measure.pi fun _ : Fin L => P) ≤ L₀ * c + ε * L := by
      intro L
      by_cases hL : L₀ ≤ L
      · have hL1 : 1 ≤ L := (le_max_right N 1).trans hL
        have h1 := hN L ((le_max_left N 1).trans hL)
        have hinv : (L : ℝ≥0∞) * ENNReal.ofReal (L : ℝ)⁻¹ = 1 := by
          rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hL1), ENNReal.ofReal_natCast,
            ENNReal.mul_inv_cancel (by exact_mod_cast (show L ≠ 0 by omega)) (by simp)]
        calc ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)
            = (L * ENNReal.ofReal (L : ℝ)⁻¹) *
                ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P) := by
              rw [hinv, one_mul]
          _ = L * (ENNReal.ofReal (L : ℝ)⁻¹ *
                ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)) :=
              mul_assoc _ _ _
          _ ≤ L * ε := by gcongr
          _ ≤ L₀ * c + ε * L := by rw [mul_comm]; exact le_add_self
      · calc ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)
            ≤ L * c := lintegral_centeredSumSup_univ_le h𝓖c h𝓖m L
          _ ≤ L₀ * c := by gcongr; exact_mod_cast (not_le.1 hL).le
          _ ≤ _ := le_self_add
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ *
        (((L₀ : ℝ≥0∞) + 1) * c)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h1 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0)
        (Or.inr (ENNReal.mul_ne_top
          (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top L₀, ENNReal.one_ne_top⟩) hc))
      simpa using h1
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) (η / 2) (ENNReal.half_pos hη.ne'),
      eventually_ge_atTop 1] with n hn hn1
    have : NeZero n := ⟨by omega⟩
    calc _ ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ * (((L₀ : ℝ≥0∞) + 1) * c) + 2 * ε :=
          ofReal_abs_outerExp_poissonMultProc_sub_bootProcLInf_le h𝓖𝓕 h𝓖c h𝓖m happrox hHi hH hG
            hh hb
      _ ≤ η / 2 + η / 2 := by
          refine add_le_add hn (le_of_eq ?_)
          rw [hεdef, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ = η := ENNReal.add_halves η
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp key
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-- **The bootstrap and the Poissonized process have the same weak limits** (proof of
Theorem 3.7.1, p. 495, unconditional form): under the hypotheses of
`tendsto_outerExp_poissonMultProc_sub_bootProcLInf` (a countable pointwise dense subclass, an
integrable envelope, the Glivenko–Cantelli property in mean), `Ŷₙ ⇝ ν` on
`(𝒳^∞ × ℝⁿ, P^∞ × Qⁿ)` if and only if `Ĝₙ ⇝ ν` on `(𝒳^∞ × (Fin n → Fin n), P^∞ × unif)`, for
any Borel probability measure `ν` on `ℓ^∞(𝓕)`. -/
theorem weakConv_poissonMultProc_iff_weakConv_bootProcLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g)
    (happrox : ∀ f ∈ 𝓕, ∃ g : ℕ → 𝒳 → ℝ, (∀ m, g m ∈ 𝓖) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)))
    (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hmean : Tendsto (fun L : ℕ => ENNReal.ofReal (L : ℝ)⁻¹ *
      ∫⁻ y, centeredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν] :
    WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → ℝ))
        (fun n => (canonLaw P).prod (Measure.pi fun _ : Fin n => poissonMultLaw))
        (fun n p => multProcCenteredLInf P hHi hH (fun i : Fin n => (p.2 i, canonSample i p.1)))
        atTop ν ↔
      WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
        (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
        (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν := by
  constructor
  · intro hw
    refine weakConv_of_forall_BL1 fun g hg => ?_
    have h1 := hw (BL1.toBCF hg)
    simp only [BL1.toBCF_apply] at h1
    have h2 := (h1.sub (tendsto_outerExp_poissonMultProc_sub_bootProcLInf h𝓖𝓕 h𝓖c h𝓖m happrox
      hHi hH hG hmean hg))
    simp only [sub_sub_cancel, sub_zero] at h2
    exact h2
  · intro hw
    refine weakConv_of_forall_BL1 fun g hg => ?_
    have h1 := hw (BL1.toBCF hg)
    simp only [BL1.toBCF_apply] at h1
    have h2 := (h1.add (tendsto_outerExp_poissonMultProc_sub_bootProcLInf h𝓖𝓕 h𝓖c h𝓖m happrox
      hHi hH hG hmean hg))
    simp only [add_sub_cancel, add_zero] at h2
    exact h2

end Equivalence

/-! ### Theorem 3.7.1, (iii) ⇒ (i), and the equivalence of (i), (ii), (iii) -/

section Converse

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Unconditional weak convergence of the bootstrap process gives the Donsker property**
(van der Vaart and Wellner (2023), Theorem 3.7.1, (iii) ⇒ (i), p. 494; proof pp. 494–496): if
the Efron bootstrap process `Ĝₙ` converges weakly in `ℓ^∞(𝓕)` on the product of `(𝒳^∞, P^∞)`
and the uniform law of the resampling indices to a tight Borel law `ν`, then `𝓕` is `P`-Donsker
(`IsDonskerL2`). Proof, as in the book: the Glivenko–Cantelli property in mean
(`tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf`); the coupling of `Ĝₙ` with the
Poissonized process `Ŷₙ` (`weakConv_poissonMultProc_iff_weakConv_bootProcLInf`), so that
`Ŷₙ ⇝ ν`; and the converse of the unconditional multiplier central limit theorem
(Theorem 2.9.2, `isDonskerL2_of_weakConv_multProcCenteredLInf`) for the i.i.d. multipliers
`Po(1) − 1`.

Deviations from the book: pointwise measurability (Example 2.3.4, p. 174) and an envelope
`G ∈ L₂(P)` are assumed (the book: measurable members and a finite envelope); the `L₂(P)`
envelope is used by the Glivenko–Cantelli step (in place of the book's `P*Fᵖ < ∞`, `p > 1`, which
the book removes through a Lévy-type inequality) and by the library's converse of Theorem 2.9.2.
The hypothesis is the unconditional weak convergence, which is weaker than (iii)
(`ProdCondWeakConvOuterProb.weakConv_prod`); the limit is any tight Borel law (the book: the
`P`-Brownian bridge). -/
theorem isDonskerL2_of_weakConv_bootProcLInf (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ}
    (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    IsDonskerL2 P 𝓕 := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := id hpm
  have hGi : Integrable G P := hG2.integrable one_le_two
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg =>
    hGi.mono' (h𝓖m g hg).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hG g (h𝓖𝓕 hg) z)
  have hmean := tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf P h𝓖𝓕 h𝓖c h𝓖m h𝓖i
    hG2 hG hw
  have hY := (weakConv_poissonMultProc_iff_weakConv_bootProcLInf h𝓖𝓕 h𝓖c h𝓖m happrox hGi hG
    hG hmean).2 hw
  have hw' := (weakConv_canonLaw_prod_pi_pairs_iff P poissonMultLaw
    (Z := fun n z => multProcCenteredLInf P hGi hG z)).1 hY
  exact isDonskerL2_of_weakConv_multProcCenteredLInf hpm hG2 hG poissonMultLaw
    (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_poissonMultLaw_ne_top)
    (lintegral_enorm_ne_zero_of_integral_sq_pos (by rw [integral_sq_poissonMultLaw]; exact one_pos))
    htight hw'

/-- **Theorem 3.7.1, (iii) ⇒ (i)** (van der Vaart and Wellner (2023), p. 494; proof
pp. 494–496): if the Efron bootstrap process satisfies statement (iii),
`sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` with `Ĝₙ` asymptotically measurable jointly in the
data and the resampling indices (`ProdCondWeakConvOuterProb`), for a tight Borel law `ν`, then
`𝓕` is `P`-Donsker (`IsDonskerL2`). Through `ProdCondWeakConvOuterProb.weakConv_prod` this is
`isDonskerL2_of_weakConv_bootProcLInf`, whose docstring gives the proof and the deviations
(pointwise measurability and an envelope in `L₂(P)`; the book: measurable members and a finite
envelope). -/
theorem isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsDonskerL2 P 𝓕 :=
  isDonskerL2_of_weakConv_bootProcLInf hpm hG2 hG htight
    (h.weakConv_prod fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω)

/-- **Theorem 3.7.1, (i) ⇔ (iii)** (van der Vaart and Wellner (2023), p. 494), for the book's
predicate `IsDonsker` (p. 130): for a nonempty pointwise measurable class (Example 2.3.4,
p. 174) with an envelope `G ∈ L₂(P)`, `𝓕` is `P`-Donsker if and only if the Efron bootstrap
process satisfies `ProdCondWeakConvOuterProb` with a tight Borel limit. In the "only if"
direction the limit is the Donsker limit; the right side asks only for some tight limit (the
book: the `P`-Brownian bridge). Deviations: the `L₂(P)` envelope (the book: a finite envelope;
the direction (i) ⇒ (iii) holds under a finite envelope,
`IsDonsker.prodCondWeakConvOuterProb_bootProcLInf_of_envelope`), pointwise measurability and
nonemptiness. The equivalence under the book's finite envelope is
`isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`. -/
theorem isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    IsDonsker P 𝓕 ↔ ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
        (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν := by
  constructor
  · intro hD
    obtain ⟨hB, ν, hν, htight, hw⟩ := id hD
    have : IsProbabilityMeasure ν := hν
    exact ⟨ν, hν, htight, hD.prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm hG hB hw⟩
  · rintro ⟨ν, hν, htight, h⟩
    have : IsProbabilityMeasure ν := hν
    exact (isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf hpm hG2 hG htight h).isDonsker
      hpm.1 (hG2.integrable one_le_two) hG

/-- **Theorem 3.7.1** (van der Vaart and Wellner (2023), p. 494): for a nonempty pointwise
measurable class (Example 2.3.4, p. 174) with an envelope `G ∈ L₂(P)`, the following are
equivalent: (i) `𝓕` is `P`-Donsker (`IsDonsker`, p. 130); (ii) the Poisson multiplier process
`Ŷₙ = n^{-1/2} ∑ (M_{Nₙ,i} − 1)(δ_{Xᵢ} − P)` satisfies `ProdCondWeakConvOuterProb` with a
tight Borel limit; (iii) the Efron bootstrap process `Ĝₙ` satisfies `ProdCondWeakConvOuterProb`
with a tight Borel limit. Deviations: the `L₂(P)` envelope (the book: a finite envelope),
pointwise measurability, nonemptiness, and a tight limit in place of the `P`-Brownian bridge;
see `isDonsker_iff_exists_prodCondWeakConvOuterProb_poissonMultProc` and
`isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf`. The version under the book's
finite envelope is `tfae_isDonsker_poissonMultProc_bootProcLInf_of_envelope`. -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) :
    List.TFAE [IsDonsker P 𝓕,
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P (hG2.integrable one_le_two) hG
            (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν,
      ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν] := by
  tfae_have 1 ↔ 2 := isDonsker_iff_exists_prodCondWeakConvOuterProb_poissonMultProc hpm hG2 hG
  tfae_have 1 ↔ 3 := isDonsker_iff_exists_prodCondWeakConvOuterProb_bootProcLInf hpm hG2 hG
  tfae_finish

end Converse

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of Theorem 3.7.1, (iii) ⇒ (i)**: for every law `P` on `ℝ`, the rational
half-line indicators with the envelope `1` satisfy the hypotheses of
`isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf` (statement (iii) with a tight limit,
`exists_prodCondWeakConvOuterProb_ratHalfLine`), so the theorem applies; its conclusion (the
Donsker property) is nontrivial but known for this class. No example is given in which this
converse yields a Donsker class not available otherwise. -/
theorem isDonskerL2_ratHalfLineClass_of_bootstrap (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P ratHalfLineClass := by
  obtain ⟨ν, hν, htight, -, h3⟩ := exists_prodCondWeakConvOuterProb_ratHalfLine P
  have : IsProbabilityMeasure ν := hν
  exact isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf
    (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1 (memLp_const 1)
    ratHalfLineClass_le_one htight h3

/-- **Non-vacuity of Theorem 3.7.1 as an equivalence**: for every law `P` on `ℝ`, the rational
half-line indicators with the envelope `1` satisfy the hypotheses of
`tfae_isDonsker_poissonMultProc_bootProcLInf`, and all three statements hold (the class is
Donsker, `isPointwiseMeasurable_ratHalfLineClass_and_isDonsker`). -/
theorem tfae_isDonsker_poissonMultProc_bootProcLInf_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    List.TFAE [IsDonsker P ratHalfLineClass,
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P)
          (fun n => Measure.pi fun _ : Fin n => poissonMultLaw)
          (fun n ω ξ => multProcCenteredLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
            ratHalfLineClass_le_one (fun i : Fin n => (ξ i, canonSample i ω))) atTop ν,
      ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν K) ∧
        ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
          (fun n ω I => bootProcLInf ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)
            I) atTop ν] := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  exact tfae_isDonsker_poissonMultProc_bootProcLInf
    (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1 (memLp_const 1)
    ratHalfLineClass_le_one

/-- **Non-vacuity of the coupling results** (`tendsto_outerExp_poissonMultProc_sub_bootProcLInf`,
`weakConv_poissonMultProc_iff_weakConv_bootProcLInf`): for every law `P` on `ℝ` and the
rational half-line indicators (their own countable pointwise dense subclass, envelope `1`), the
Glivenko–Cantelli property in mean holds, and the weak convergence of the bootstrap process
transfers to the Poisson multiplier process, with a tight limit. -/
theorem exists_weakConv_poissonMultProc_ratHalfLine_of_bootstrap (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (Ω := fun n => (ℕ → ℝ) × (Fin n → ℝ))
        (fun n => (canonLaw P).prod (Measure.pi fun _ : Fin n => poissonMultLaw))
        (fun n p => multProcCenteredLInf P (integrable_const (1 : ℝ)) ratHalfLineClass_le_one
          (fun i : Fin n => (p.2 i, canonSample i p.1))) atTop ν := by
  have : ∀ n, IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw_indexMap
  obtain ⟨ν, hν, htight, -, h3⟩ := exists_prodCondWeakConvOuterProb_ratHalfLine P
  have : IsProbabilityMeasure ν := hν
  obtain ⟨hFm, -, -, -, -⟩ := (isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P).1
  have happrox : ∀ f ∈ ratHalfLineClass, ∃ g : ℕ → ℝ → ℝ, (∀ m, g m ∈ ratHalfLineClass) ∧
      ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)) := fun f hf =>
    ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩
  have hi : ∀ g ∈ ratHalfLineClass, Integrable g P := fun g hg =>
    (integrable_const (1 : ℝ)).mono' (hFm g hg).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact ratHalfLineClass_le_one g hg z)
  have hw := h3.weakConv_prod fun n ω =>
    aemeasurable_bootProcLInf (X := canonSample) ratHalfLineClass_le_one n ω
  have hmean := tendsto_lintegral_centeredSumSup_of_weakConv_bootProcLInf P
    (𝓕 := ratHalfLineClass) (ν := ν) subset_rfl (countable_range _) hFm hi (memLp_const 1)
    ratHalfLineClass_le_one hw
  exact ⟨ν, hν, htight, (weakConv_poissonMultProc_iff_weakConv_bootProcLInf (P := P)
    (𝓕 := ratHalfLineClass) (ν := ν) subset_rfl (countable_range _) hFm happrox
    (integrable_const 1) ratHalfLineClass_le_one ratHalfLineClass_le_one hmean).2 hw⟩

end Examples

end EmpiricalProcess
