/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ConditionalIndependenceTrick
import EmpiricalProcess.Statistics.CopulaSklarConverse

/-!
# Randomizations in Hoeffding's trick (Problem 1.13.1 (ii'))

van der Vaart and Wellner (2023), Problem 1.13.1 (ii') and the remark after it, p. 80, with the
hint on p. 81 (§1.13, Problems and Complements). With `X ⊥ Y | T` standing, the problem asserts:

* (ii') if `X ⊥ Y` and there is a randomization `h(Y, U)` of `Y` with `X | T ∼ h(Y, U) | T`,
  then `X ⊥ T` and `Y ⊥ T`;
* such a randomization is also necessary, "since in that case it suffices to construct `h` such
  that `X ∼ h(Y, U)`, which is always possible".

A randomization is a measurable map `h` applied to `Y` and to a uniform variable `U` independent
of everything else. The conclusion `Y ⊥ T` of (ii') is false (see the book errors below); this
file proves the corrected statement and its converse.

## Setting

As in `Weak.ConditionalIndependenceTrick`, the σ-field `σ(T)` is replaced by an arbitrary
sub-σ-field `m` (take `m = σ(T)` for the book's case), and conditional probabilities are
`μ⟦A | m⟧ = E(1_A | m)`.

* "`X ⊥ Y | m`" is the product rule `μ⟦X ∈ A, Y ∈ B | m⟧ = μ⟦X ∈ A | m⟧ μ⟦Y ∈ B | m⟧` almost
  surely, for all measurable `A`, `B`.
* "`X ⊥ m`" is `Indep (MeasurableSpace.comap X _) m μ`.
* "`X | m ∼ W | m`" is `μ⟦X ∈ A | m⟧ = μ⟦W ∈ A | m⟧` almost surely, for every measurable `A`.
* "`U` is independent of `(X, Y, T)`" is `Indep σ(U) (σ(X, Y) ⊔ m) μ`.

## Main declarations

* `condIndep_prodMk_of_indep`: if `X ⊥ Y | m` and `U` is independent of `σ(X, Y) ⊔ m`, then
  `X ⊥ (Y, U) | m`. Hence `X ⊥ h(Y, U) | m` for every measurable `h`
  (`condIndep_randomization`).
* `indepFun_prodMk_of_indep`: if `X ⊥ Y` and `U` is independent of `(X, Y)`, then `X ⊥ (Y, U)`.
* `indep_comap_of_condLaw_eq_randomization`: **Problem 1.13.1 (ii'), corrected**: if `X ⊥ Y | m`,
  `X ⊥ Y`, `U` is independent of `σ(X, Y) ⊔ m` and `X | m ∼ h(Y, U) | m`, then `X ⊥ m` and
  `h(Y, U) ⊥ m`. Here `U` may take values in any measurable space.
* `exists_measurable_map_unif_eq`: every probability law on a standard Borel space is the image
  of the uniform law on `[0, 1]` under a measurable map.
* `exists_randomization_condLaw_eq`: **the necessity remark**: if `X ⊥ m`, `X` takes values in a
  standard Borel space and `U` is uniform on `[0, 1]` and independent of `m`, then there is a
  measurable `g` with `g(U) ∼ X` and `X | m ∼ g(U) | m`.
* `indep_comap_iff_exists_randomization`: the two combined: under `X ⊥ Y | m`, `X ⊥ Y` and a
  uniform `U` independent of `σ(X, Y) ⊔ m`, `X ⊥ m` holds if and only if some randomization
  `h(Y, U)` satisfies `X | m ∼ h(Y, U) | m`.
* Examples on `Ω = ({0, 1} × {0, 1}) × [0, 1]` with two fair coins and an independent uniform
  variable: `randomization_counterexample` (the book's conclusion `Y ⊥ T` fails for the non-constant
  randomization `h(Y, U) = 1{U < 1/2}`) and `exists_randomization_example` (both sides of the
  equivalence: a randomization exists for `X` the first coin and `Y = T`; with `X = T`, no
  randomization exists, and `X ⊥ T` fails).

## Deviations

* An arbitrary sub-σ-field `m` in place of `σ(T)`; conditional independence and equal conditional
  laws are stated for indicators, as in `Weak.ConditionalIndependenceTrick`.
* For (ii') the variable `U` may take values in any measurable space and need not be uniform;
  only its independence of `σ(X, Y) ⊔ m` is used.
* In the necessity direction the constructed randomization does not depend on `Y`. The variable
  `X` takes values in a standard Borel space (the book does not specify the range), and
  independence of `U` from `m` suffices. The standard Borel range is what the construction
  uses: it embeds the range measurably into `ℝ` and applies the quantile transformation there.
  Whether every law on a general measurable range is an image of the uniform law is not
  addressed.

## Book errors

* (ii') concludes "`X ⊥ T` and `Y ⊥ T`". The second conclusion is false: in
  `randomization_counterexample`, `X` is a fair coin independent of `Y = T`, a fair coin, and
  `h(Y, U) = 1{U < 1/2}` with `U` uniform and independent of `(X, Y)` (a non-constant
  randomization, not depending on `Y`); all hypotheses of (ii') hold, but `Y` is not
  independent of `T`. What follows is `X ⊥ T` and `h(Y, U) ⊥ T`; the hint (p. 81) proves only
  `X ⊥ T`. (The same error with a constant `h` is
  `not_indep_comap_of_randomization_example`.)

## Remarks

* The necessity remark is correct under its premise `X ⊥ T` and `Y ⊥ T`: if `U` is independent
  of `(Y, T)`, then `(Y, U) ⊥ T` (not formalized), so any `h` with `h(Y, U) ∼ X` gives
  `h(Y, U) ⊥ T` and hence `X | T ∼ h(Y, U) | T`. It holds already under `X ⊥ T` alone, with a
  randomization not depending on `Y` (`exists_randomization_condLaw_eq`). Without `Y ⊥ T`,
  "`X ∼ h(Y, U)`" would not suffice for a randomization depending on `Y`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- The uniform law on `[0, 1]`, as a measure on `ℝ`. -/
local notation "𝕌" => (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ)

section General

variable {Ω β β' γ : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [MeasurableSpace β] [MeasurableSpace β'] [MeasurableSpace γ]

omit [IsProbabilityMeasure μ] in
private theorem setIntegral_indicator_one_eq' {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    ∫ ω in t, s.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (s ∩ t) := by
  rw [integral_indicator hs, Measure.restrict_restrict hs]
  simp

omit [IsProbabilityMeasure μ] in
private theorem integral_indicator_one_eq' {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real s := by
  rw [integral_indicator hs]
  simp

omit [IsProbabilityMeasure μ] in
private theorem integrable_condExp_mul_condExp (E F : Set Ω) :
    Integrable (fun ω => (μ⟦E | m⟧) ω * (μ⟦F | m⟧) ω) μ :=
  (integrable_condExp (m := m) (μ := μ) (f := F.indicator fun _ => (1 : ℝ))).bdd_mul
    (c := 1) integrable_condExp.aestronglyMeasurable
    ((abs_condExp_indicator_one_le (μ := μ) (m := m) E).mono fun ω hω => by
      rwa [Real.norm_eq_abs])

/-- `∫_G φ_E φ_F = ∫_F 1_G φ_E` for `G ∈ m`, where `φ_A = μ⟦A | m⟧`. -/
private theorem setIntegral_condExp_mul_condExp (hm : m ≤ mΩ) {E F G : Set Ω}
    (hF : MeasurableSet F) (hG : MeasurableSet[m] G) :
    ∫ ω in G, (μ⟦E | m⟧) ω * (μ⟦F | m⟧) ω ∂μ = ∫ ω in F, G.indicator (μ⟦E | m⟧) ω ∂μ := by
  set ψ := G.indicator (μ⟦E | m⟧)
  have hψm : StronglyMeasurable[m] ψ := stronglyMeasurable_condExp.indicator hG
  have hψb : ∀ᵐ ω ∂μ, ‖ψ ω‖ ≤ 1 := by
    filter_upwards [abs_condExp_indicator_one_le (μ := μ) (m := m) E] with ω hω
    by_cases h : ω ∈ G <;> simp [ψ, h, Real.norm_eq_abs, hω]
  have hF1 : Integrable (F.indicator fun _ => (1 : ℝ)) μ := integrable_indicator_one hF
  have hψF : Integrable (ψ * F.indicator fun _ => (1 : ℝ)) μ :=
    hF1.bdd_mul (c := 1) (hψm.mono hm).aestronglyMeasurable hψb
  have key := condExp_mul_of_stronglyMeasurable_left hψm hψF hF1
  calc ∫ ω in G, (μ⟦E | m⟧) ω * (μ⟦F | m⟧) ω ∂μ
      = ∫ ω, (ψ * μ⟦F | m⟧) ω ∂μ := by
        rw [← integral_indicator (hm G hG)]
        congr 1; funext ω; by_cases h : ω ∈ G <;> simp [ψ, h]
    _ = ∫ ω, (μ[ψ * F.indicator fun _ => (1 : ℝ) | m]) ω ∂μ := (integral_congr_ae key).symm
    _ = ∫ ω, (ψ * F.indicator fun _ => (1 : ℝ)) ω ∂μ := integral_condExp hm
    _ = ∫ ω in F, ψ ω ∂μ := by
        rw [← integral_indicator hF]
        congr 1; funext ω; by_cases h : ω ∈ F <;> simp [h]

/-- The product rule for `E`, `F` is equivalent to `∫_F 1_{E ∩ G} = ∫_F 1_G φ_E` for all
`G ∈ m`. -/
private theorem condExp_inter_ae_eq_mul_iff (hm : m ≤ mΩ) {E F : Set Ω} (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    (μ⟦E ∩ F | m⟧ =ᵐ[μ] fun ω => (μ⟦E | m⟧) ω * (μ⟦F | m⟧) ω) ↔
      ∀ G, MeasurableSet[m] G → ∫ ω in F, (E ∩ G).indicator (fun _ => (1 : ℝ)) ω ∂μ =
        ∫ ω in F, G.indicator (μ⟦E | m⟧) ω ∂μ := by
  have hL : ∀ G, MeasurableSet[m] G → ∫ ω in G, (μ⟦E ∩ F | m⟧) ω ∂μ =
      ∫ ω in F, (E ∩ G).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro G hG
    rw [setIntegral_condExp hm (integrable_indicator_one (hE.inter hF)) hG,
      setIntegral_indicator_one_eq' (hE.inter hF) G,
      setIntegral_indicator_one_eq' (hE.inter (hm G hG)) F, inter_right_comm]
  constructor
  · intro h G hG
    rw [← hL G hG, setIntegral_congr_ae (hm G hG) (h.mono fun ω hω _ => hω),
      setIntegral_condExp_mul_condExp hm hF hG]
  · intro h
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_indicator_one (hE.inter hF))
      (fun s _ _ => (integrable_condExp_mul_condExp E F).integrableOn) (fun s hs _ => ?_)
      ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable)).symm
    rw [setIntegral_condExp_mul_condExp hm hF hs, ← h s hs, ← hL s hs,
      setIntegral_condExp hm (integrable_indicator_one (hE.inter hF)) hs]

/-- The product rule extends from a π-system generating the σ-field of `V` to all of `σ(V)`
(a Dynkin-system argument, on general `Ω`). -/
private theorem condExp_inter_ae_eq_mul_of_isPiSystem (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet E) {V : Ω → γ} (hV : Measurable V) {p : Set (Set γ)}
    (hgen : (‹MeasurableSpace γ›) = MeasurableSpace.generateFrom p) (hp : IsPiSystem p)
    (hbasic : ∀ C ∈ p, μ⟦E ∩ V ⁻¹' C | m⟧ =ᵐ[μ]
      fun ω => (μ⟦E | m⟧) ω * (μ⟦V ⁻¹' C | m⟧) ω)
    {C : Set γ} (hC : MeasurableSet C) :
    μ⟦E ∩ V ⁻¹' C | m⟧ =ᵐ[μ] fun ω => (μ⟦E | m⟧) ω * (μ⟦V ⁻¹' C | m⟧) ω := by
  have hφG : ∀ G, MeasurableSet[m] G → Integrable (G.indicator (μ⟦E | m⟧)) μ := fun G hG =>
    integrable_condExp.indicator (hm G hG)
  rw [condExp_inter_ae_eq_mul_iff hm hE (hV hC)]
  refine MeasurableSpace.induction_on_inter (C := fun C _ => ∀ G, MeasurableSet[m] G →
      ∫ ω in V ⁻¹' C, (E ∩ G).indicator (fun _ => (1 : ℝ)) ω ∂μ =
        ∫ ω in V ⁻¹' C, G.indicator (μ⟦E | m⟧) ω ∂μ) hgen hp ?_ ?_ ?_ ?_ C hC
  · intro G _
    simp
  · intro C hCp
    exact (condExp_inter_ae_eq_mul_iff hm hE (hV (hgen ▸ .basic C hCp))).1 (hbasic C hCp)
  · intro C hCm ih G hG
    have h1 := integral_add_compl (μ := μ) (hV hCm)
      (integrable_indicator_one (μ := μ) (hE.inter (hm G hG)))
    have h2 := integral_add_compl (μ := μ) (hV hCm) (hφG G hG)
    have htot : ∫ ω, (E ∩ G).indicator (fun _ => (1 : ℝ)) ω ∂μ =
        ∫ ω, G.indicator (μ⟦E | m⟧) ω ∂μ := by
      rw [integral_indicator (hm G hG), setIntegral_condExp hm (integrable_indicator_one hE) hG,
        setIntegral_indicator_one_eq' hE G, integral_indicator_one_eq' (hE.inter (hm G hG))]
    rw [preimage_compl]
    linarith [ih G hG]
  · intro f hdisj hfm ih G hG
    have hd : Pairwise (Function.onFun Disjoint fun i => V ⁻¹' f i) :=
      hdisj.mono fun i j h => h.preimage V
    rw [preimage_iUnion, integral_iUnion (fun i => hV (hfm i)) hd
        (integrable_indicator_one (hE.inter (hm G hG))).integrableOn,
      integral_iUnion (fun i => hV (hfm i)) hd (hφG G hG).integrableOn]
    exact tsum_congr fun i => ih i G hG

/-- If `U` is independent of `σ(V) ⊔ m`, then `μ⟦H ∩ {U ∈ B} | m⟧ = P(U ∈ B) μ⟦H | m⟧` for
`H ∈ σ(V)`. -/
private theorem condExp_inter_preimage_ae_eq_of_indep {δ : Type*} [MeasurableSpace δ]
    (hm : m ≤ mΩ) {V : Ω → δ} (hV : Measurable V) {U : Ω → γ} (hU : Measurable U)
    (hind : Indep (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V ‹_› ⊔ m) μ)
    {H : Set Ω} (hH : MeasurableSet[MeasurableSpace.comap V ‹_›] H) {B : Set γ}
    (hB : MeasurableSet B) :
    μ⟦H ∩ U ⁻¹' B | m⟧ =ᵐ[μ] fun ω => μ.real (U ⁻¹' B) * (μ⟦H | m⟧) ω := by
  have hHm : MeasurableSet H := hV.comap_le H hH
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    (integrable_indicator_one (hHm.inter (hU hB)))
    (fun s _ _ => (integrable_condExp.const_mul _).integrableOn) (fun G hG _ => ?_)
    ((stronglyMeasurable_condExp.const_mul _).aestronglyMeasurable)).symm
  rw [integral_const_mul, setIntegral_condExp hm (integrable_indicator_one hHm) hG,
    setIntegral_indicator_one_eq' hHm G, setIntegral_indicator_one_eq' (hHm.inter (hU hB)) G]
  have hHG : MeasurableSet[MeasurableSpace.comap V ‹_› ⊔ m] (H ∩ G) :=
    ((le_sup_left : MeasurableSpace.comap V ‹_› ≤ MeasurableSpace.comap V ‹_› ⊔ m) H hH).inter
      ((le_sup_right : m ≤ MeasurableSpace.comap V ‹_› ⊔ m) G hG)
  have := (Indep_iff _ _ μ).1 hind (U ⁻¹' B) (H ∩ G) ⟨B, hB, rfl⟩ hHG
  rw [show H ∩ U ⁻¹' B ∩ G = U ⁻¹' B ∩ (H ∩ G) by ext; simp; tauto, measureReal_def,
    measureReal_def, measureReal_def, this, ENNReal.toReal_mul]

/-- **Conditional independence passes to a randomization**: if `X ⊥ Y | m` and `U` is independent
of `σ(X, Y) ⊔ m`, then `X ⊥ (Y, U) | m` (product rule for all measurable sets of `β' × γ`). -/
theorem condIndep_prodMk_of_indep (hm : m ≤ mΩ) {X : Ω → β} {Y : Ω → β'} {U : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ⟦X ⁻¹' s ∩ Y ⁻¹' t | m⟧ =ᵐ[μ] fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦Y ⁻¹' t | m⟧) ω)
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance ⊔ m) μ)
    {s : Set β} {C : Set (β' × γ)} (hs : MeasurableSet s) (hC : MeasurableSet C) :
    μ⟦X ⁻¹' s ∩ (fun ω => (Y ω, U ω)) ⁻¹' C | m⟧ =ᵐ[μ]
      fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦(fun ω => (Y ω, U ω)) ⁻¹' C | m⟧) ω := by
  refine condExp_inter_ae_eq_mul_of_isPiSystem hm (hX hs) (hY.prodMk hU) generateFrom_prod.symm
    isPiSystem_prod ?_ hC
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have hpre : (fun ω => (Y ω, U ω)) ⁻¹' (A ×ˢ B) = Y ⁻¹' A ∩ U ⁻¹' B := rfl
  have hXY : MeasurableSet[MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance]
      (X ⁻¹' s ∩ Y ⁻¹' A) := ⟨s ×ˢ A, hs.prod hA, rfl⟩
  have hYm : MeasurableSet[MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance]
      (Y ⁻¹' A) := ⟨univ ×ˢ A, MeasurableSet.univ.prod hA, by ext; simp⟩
  simp only [hpre]
  rw [← inter_assoc]
  filter_upwards [condExp_inter_preimage_ae_eq_of_indep hm (hX.prodMk hY) hU hUind hXY hB,
    condExp_inter_preimage_ae_eq_of_indep hm (hX.prodMk hY) hU hUind hYm hB, hCI s A hs hA]
    with ω h1 h2 h3
  rw [h1, h2, h3]
  ring

/-- `X ⊥ h(Y, U) | m` for a randomization `h(Y, U)` of `Y` (see `condIndep_prodMk_of_indep`). -/
theorem condIndep_randomization {β'' : Type*} [MeasurableSpace β''] (hm : m ≤ mΩ)
    {X : Ω → β} {Y : Ω → β'} {U : Ω → γ} (hX : Measurable X) (hY : Measurable Y)
    (hU : Measurable U)
    (hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ⟦X ⁻¹' s ∩ Y ⁻¹' t | m⟧ =ᵐ[μ] fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦Y ⁻¹' t | m⟧) ω)
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance ⊔ m) μ)
    {h : β' × γ → β''} (hh : Measurable h) (s : Set β) (t : Set β'') (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    μ⟦X ⁻¹' s ∩ (fun ω => h (Y ω, U ω)) ⁻¹' t | m⟧ =ᵐ[μ]
      fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦(fun ω => h (Y ω, U ω)) ⁻¹' t | m⟧) ω :=
  condIndep_prodMk_of_indep (μ := μ) (C := h ⁻¹' t) hm hX hY hU hCI hUind hs (hh ht)

/-- **Independence passes to a randomization**: if `X ⊥ Y` and `U` is independent of `(X, Y)`,
then `X ⊥ (Y, U)`. (The case `m = ⊥` of `condIndep_prodMk_of_indep`.) -/
theorem indepFun_prodMk_of_indep {X : Ω → β} {Y : Ω → β'} {U : Ω → γ} (hX : Measurable X)
    (hY : Measurable Y) (hU : Measurable U) (hXY : IndepFun X Y μ)
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance) μ) :
    IndepFun X (fun ω => (Y ω, U ω)) μ := by
  have hbot : (⊥ : MeasurableSpace Ω) ≤ mΩ := bot_le
  have hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ⟦X ⁻¹' s ∩ Y ⁻¹' t | ⊥⟧ =ᵐ[μ]
        fun ω => (μ⟦X ⁻¹' s | ⊥⟧) ω * (μ⟦Y ⁻¹' t | ⊥⟧) ω := by
    intro s t hs ht
    refine Eventually.of_forall fun _ => ?_
    simp only [condExp_bot]
    rw [integral_indicator_one_eq' ((hX hs).inter (hY ht)), integral_indicator_one_eq' (hX hs),
      integral_indicator_one_eq' (hY ht), measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul, (indepFun_iff_measure_inter_preimage_eq_mul.1 hXY) s t hs ht]
  have hU' : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance ⊔ ⊥) μ := by
    rwa [sup_bot_eq]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s C hs hC
  have h := condIndep_prodMk_of_indep hbot hX hY hU hCI hU' hs hC
  obtain ⟨ω, hω⟩ := h.exists
  simp only [condExp_bot] at hω
  rw [integral_indicator_one_eq' ((hX hs).inter ((hY.prodMk hU) hC)),
    integral_indicator_one_eq' (hX hs), integral_indicator_one_eq' ((hY.prodMk hU) hC),
    measureReal_def, measureReal_def,
    measureReal_def, ← ENNReal.toReal_mul] at hω
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 hω

/-- **Problem 1.13.1 (ii'), corrected** (p. 80): if `X ⊥ Y | m`, `X ⊥ Y`, `U` is independent of
`σ(X, Y) ⊔ m` (for `m = σ(T)`: of `(X, Y, T)`), and the randomization `h(Y, U)` satisfies
`X | m ∼ h(Y, U) | m`, then `X ⊥ m` and `h(Y, U) ⊥ m`. This is Problem 1.13.1 (ii)
(`indep_comap_of_condIndep_of_indepFun_of_condLaw_eq`) for the pair `(X, h(Y, U))`. The book also
concludes `Y ⊥ m`, which is false (`randomization_counterexample`). -/
theorem indep_comap_of_condLaw_eq_randomization (hm : m ≤ mΩ) {X : Ω → β} {Y : Ω → β'}
    {U : Ω → γ} (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    {h : β' × γ → β} (hh : Measurable h)
    (hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ⟦X ⁻¹' s ∩ Y ⁻¹' t | m⟧ =ᵐ[μ] fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦Y ⁻¹' t | m⟧) ω)
    (hXY : IndepFun X Y μ)
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance ⊔ m) μ)
    (hlaw : ∀ s, MeasurableSet s →
      μ⟦X ⁻¹' s | m⟧ =ᵐ[μ] μ⟦(fun ω => h (Y ω, U ω)) ⁻¹' s | m⟧) :
    Indep (MeasurableSpace.comap X ‹_›) m μ ∧
      Indep (MeasurableSpace.comap (fun ω => h (Y ω, U ω)) ‹_›) m μ := by
  have hXYU : IndepFun X (fun ω => (Y ω, U ω)) μ :=
    indepFun_prodMk_of_indep hX hY hU hXY (indep_of_indep_of_le_right hUind le_sup_left)
  exact indep_comap_of_condIndep_of_indepFun_of_condLaw_eq hm hX (hh.comp (hY.prodMk hU))
    (condIndep_randomization hm hX hY hU hCI hUind hh)
    (hXYU.comp measurable_id hh) hlaw

/-- **Every law on a standard Borel space is the image of the uniform law**: for a probability
measure `ν` on a standard Borel space there is a measurable `g : ℝ → β` with
`𝕌 ∘ g⁻¹ = ν`, `𝕌` the uniform law on `[0, 1]`. (Embed `β` into `ℝ`, apply the quantile
transformation, and map back with a measurable left inverse of the embedding.) -/
theorem exists_measurable_map_unif_eq [StandardBorelSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] : ∃ g : ℝ → β, Measurable g ∧ Measure.map g 𝕌 = ν := by
  have := nonempty_of_isProbabilityMeasure ν
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real β
  obtain ⟨r, hr, hre⟩ := he.exists_measurable_extend (g := id) measurable_id
    fun _ => inferInstance
  have : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).2 inferInstance
  refine ⟨r ∘ sklarQuantile (ν.map e), hr.comp (measurable_sklarQuantile _), ?_⟩
  rw [← Measure.map_map hr (measurable_sklarQuantile _), map_sklarQuantile,
    Measure.map_map hr he.measurable, hre, Measure.map_id]

/-- **The necessity remark of Problem 1.13.1 (ii')** (p. 80): if `X ⊥ m`, `X` takes values in a
standard Borel space, and `U` is uniform on `[0, 1]` and independent of `m`, then some measurable
`g` has `g(U) ∼ X` and `X | m ∼ g(U) | m`. So `h(y, u) = g(u)` is a randomization as in (ii'). -/
theorem exists_randomization_condLaw_eq [StandardBorelSpace β] (hm : m ≤ mΩ)
    {X : Ω → β} {U : Ω → ℝ} (hX : Measurable X) (hU : Measurable U) (hUlaw : μ.map U = 𝕌)
    (hUm : Indep (MeasurableSpace.comap U inferInstance) m μ)
    (hXm : Indep (MeasurableSpace.comap X ‹_›) m μ) :
    ∃ g : ℝ → β, Measurable g ∧ μ.map (fun ω => g (U ω)) = μ.map X ∧
      ∀ s, MeasurableSet s → μ⟦X ⁻¹' s | m⟧ =ᵐ[μ] μ⟦(fun ω => g (U ω)) ⁻¹' s | m⟧ := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  obtain ⟨g, hg, hgν⟩ := exists_measurable_map_unif_eq (μ.map X)
  have hlaw : μ.map (fun ω => g (U ω)) = μ.map X := by
    rw [show (fun ω => g (U ω)) = g ∘ U from rfl, ← Measure.map_map hg hU, hUlaw, hgν]
  have hgUm : Indep (MeasurableSpace.comap (fun ω => g (U ω)) ‹_›) m μ :=
    indep_of_indep_of_le_left hUm (by
      rw [show (fun ω => g (U ω)) = g ∘ U from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hg.comap_le)
  exact ⟨g, hg, hlaw, fun s hs =>
    condExp_indicator_preimage_ae_eq_of_indep hm hX (hg.comp hU) hXm hgUm hlaw.symm hs⟩

/-- **Problem 1.13.1 (ii') with its necessity remark, corrected**: if `X ⊥ Y | m`, `X ⊥ Y`, `X`
takes values in a standard Borel space, and `U` is uniform on `[0, 1]` and independent of
`σ(X, Y) ⊔ m`, then `X ⊥ m` if and only if there is a measurable `h` with
`X | m ∼ h(Y, U) | m`. -/
theorem indep_comap_iff_exists_randomization [StandardBorelSpace β] (hm : m ≤ mΩ)
    {X : Ω → β} {Y : Ω → β'} {U : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hU : Measurable U) (hUlaw : μ.map U = 𝕌)
    (hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      μ⟦X ⁻¹' s ∩ Y ⁻¹' t | m⟧ =ᵐ[μ] fun ω => (μ⟦X ⁻¹' s | m⟧) ω * (μ⟦Y ⁻¹' t | m⟧) ω)
    (hXY : IndepFun X Y μ)
    (hUind : Indep (MeasurableSpace.comap U inferInstance)
      (MeasurableSpace.comap (fun ω => (X ω, Y ω)) inferInstance ⊔ m) μ) :
    Indep (MeasurableSpace.comap X ‹_›) m μ ↔
      ∃ h : β' × ℝ → β, Measurable h ∧ ∀ s, MeasurableSet s →
        μ⟦X ⁻¹' s | m⟧ =ᵐ[μ] μ⟦(fun ω => h (Y ω, U ω)) ⁻¹' s | m⟧ := by
  constructor
  · intro hXm
    obtain ⟨g, hg, -, hcl⟩ := exists_randomization_condLaw_eq hm hX hU hUlaw
      (indep_of_indep_of_le_right hUind le_sup_right) hXm
    exact ⟨fun p => g p.2, hg.comp measurable_snd, hcl⟩
  · rintro ⟨h, hh, hlaw⟩
    exact (indep_comap_of_condLaw_eq_randomization hm hX hY hU hh hCI hXY hUind hlaw).1

end General

/-! ### Examples -/

section Examples

/-- If `E ∈ m`, the product rule holds for `E` and any measurable `F`. -/
private theorem condExp_inter_ae_eq_mul_of_measurableSet_left {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {E F : Set Ω} (hE : MeasurableSet[m] E) (hF : MeasurableSet F) :
    μ⟦E ∩ F | m⟧ =ᵐ[μ] fun ω => (μ⟦E | m⟧) ω * (μ⟦F | m⟧) ω := by
  have hEi : μ⟦E | m⟧ = E.indicator fun _ => (1 : ℝ) :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hE)
      (integrable_indicator_one (hm E hE))
  have hmul : (E ∩ F).indicator (fun _ => (1 : ℝ)) =
      (E.indicator fun _ => (1 : ℝ)) * F.indicator fun _ => (1 : ℝ) := by
    funext ω
    by_cases h1 : ω ∈ E <;> by_cases h2 : ω ∈ F <;> simp [h1, h2]
  rw [hmul, hEi]
  exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator hE)
    (by rw [← hmul]; exact integrable_indicator_one ((hm E hE).inter hF))
    (integrable_indicator_one hF)

private theorem comap_le_comap_of_eq_comp {α δ ε : Type*} [MeasurableSpace δ]
    [MeasurableSpace ε] {f : α → δ} {k : α → ε} {g : ε → δ} (hg : Measurable g)
    (hf : f = g ∘ k) :
    MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap k inferInstance := by
  subst hf
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- The law of two independent fair coins and an independent uniform variable on `[0, 1]`, on
`(Bool × Bool) × ℝ`. -/
noncomputable def coinsUnifLaw : Measure ((Bool × Bool) × ℝ) :=
  (boolFairCoin.prod boolFairCoin).prod 𝕌

private theorem isProbabilityMeasure_unif_cr : IsProbabilityMeasure 𝕌 :=
  ⟨by simp⟩

instance : IsProbabilityMeasure coinsUnifLaw := by
  have := isProbabilityMeasure_unif_cr
  unfold coinsUnifLaw
  infer_instance

private theorem map_coinsUnifLaw_comp_fst {δ : Type*} [MeasurableSpace δ] {f : Bool × Bool → δ}
    (hf : Measurable f) :
    coinsUnifLaw.map (fun ω => f ω.1) = (boolFairCoin.prod boolFairCoin).map f := by
  have := isProbabilityMeasure_unif_cr
  rw [show (fun ω : (Bool × Bool) × ℝ => f ω.1) = f ∘ Prod.fst from rfl,
    ← Measure.map_map hf measurable_fst, coinsUnifLaw, Measure.map_fst_prod, measure_univ,
    one_smul]

theorem map_coinsUnifLaw_fst_fst : coinsUnifLaw.map (fun ω => ω.1.1) = boolFairCoin := by
  rw [map_coinsUnifLaw_comp_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem map_coinsUnifLaw_fst_snd : coinsUnifLaw.map (fun ω => ω.1.2) = boolFairCoin := by
  rw [map_coinsUnifLaw_comp_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

theorem indepFun_coinsUnifLaw_coins :
    IndepFun (fun ω : (Bool × Bool) × ℝ => ω.1.1) (fun ω => ω.1.2) coinsUnifLaw := by
  have h : IndepFun (fun ω : Bool × Bool => ω.1) (fun ω => ω.2)
      (boolFairCoin.prod boolFairCoin) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    map_coinsUnifLaw_comp_fst (f := fun x => (x.1, x.2)) (by fun_prop),
    map_coinsUnifLaw_comp_fst measurable_fst, map_coinsUnifLaw_comp_fst measurable_snd]
  exact h

theorem indep_coinsUnifLaw_snd_fst :
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1) inferInstance) coinsUnifLaw := by
  have := isProbabilityMeasure_unif_cr
  have h : IndepFun (fun ω : (Bool × Bool) × ℝ => ω.1) (fun ω => ω.2) coinsUnifLaw :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  exact h.symm

/-- The second coin is not independent of itself. -/
theorem not_indep_coinsUnifLaw_snd_coin :
    ¬ Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.2) inferInstance)
      coinsUnifLaw := by
  intro h
  rw [Indep_iff] at h
  have hs : MeasurableSet[MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.2)
      inferInstance] ((fun ω : (Bool × Bool) × ℝ => ω.1.2) ⁻¹' {true}) :=
    ⟨{true}, measurableSet_singleton _, rfl⟩
  have := h _ _ hs hs
  simp only [inter_self] at this
  have h2 : coinsUnifLaw ((fun ω : (Bool × Bool) × ℝ => ω.1.2) ⁻¹' {true}) = 2⁻¹ := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      map_coinsUnifLaw_fst_snd]
    simp [boolFairCoin]
  rw [h2] at this
  have h4 : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  rw [h4] at this
  have := congrArg ENNReal.toReal this
  norm_num at this

/-- The randomization `h(y, u) = 1{u < 1/2}` (a fair coin from a uniform variable). -/
noncomputable def halfUnifCoin (p : Bool × ℝ) : Bool :=
  decide (p.2 < 1 / 2)

theorem measurable_halfUnifCoin : Measurable halfUnifCoin := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : halfUnifCoin ⁻¹' {false} = (Prod.snd : Bool × ℝ → ℝ) ⁻¹' Ici (1 / 2) := by
      ext p; simp [halfUnifCoin]
    rw [this]
    exact measurable_snd measurableSet_Ici
  · have : halfUnifCoin ⁻¹' {true} = (Prod.snd : Bool × ℝ → ℝ) ⁻¹' Iio (1 / 2) := by
      ext p; simp [halfUnifCoin]
    rw [this]
    exact measurable_snd measurableSet_Iio

theorem map_coinsUnifLaw_halfUnifCoin :
    coinsUnifLaw.map (fun ω => halfUnifCoin (ω.1.2, ω.2)) = boolFairCoin := by
  have := isProbabilityMeasure_unif_cr
  have hd : Measurable fun u : ℝ => decide (u < 1 / 2) :=
    measurable_halfUnifCoin.comp
      ((measurable_const : Measurable fun _ : ℝ => false).prodMk measurable_id)
  rw [show (fun ω : (Bool × Bool) × ℝ => halfUnifCoin (ω.1.2, ω.2)) =
      (fun u : ℝ => decide (u < 1 / 2)) ∘ Prod.snd from rfl,
    ← Measure.map_map hd measurable_snd, coinsUnifLaw, Measure.map_snd_prod, measure_univ,
    one_smul]
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
    simp
  refine Measure.ext_iff_singleton.2 fun b => ?_
  rw [Measure.map_apply hd (measurableSet_singleton _)]
  cases b
  · have : (fun u : ℝ => decide (u < 1 / 2)) ⁻¹' {false} ∩ Icc 0 1 = Icc (1 / 2) 1 := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not,
        not_lt, mem_Icc]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    rw [Measure.restrict_apply (hd (measurableSet_singleton _)), this, Real.volume_Icc]
    norm_num [boolFairCoin, hhalf]
  · have : (fun u : ℝ => decide (u < 1 / 2)) ⁻¹' {true} ∩ Icc 0 1 = Ico 0 (1 / 2) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, decide_eq_true_eq,
        mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [Measure.restrict_apply (hd (measurableSet_singleton _)), this, Real.volume_Ico]
    norm_num [boolFairCoin, hhalf]

theorem map_coinsUnifLaw_snd : coinsUnifLaw.map (fun ω => ω.2) = 𝕌 := by
  have := isProbabilityMeasure_unif_cr
  rw [coinsUnifLaw]
  exact (Measure.map_snd_prod).trans (by rw [measure_univ, one_smul])

/-- The σ-field generated by the second coin. -/
abbrev secondCoinSigma : MeasurableSpace ((Bool × Bool) × ℝ) :=
  MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.2) inferInstance

private theorem secondCoinSigma_le :
    secondCoinSigma ≤ (inferInstance : MeasurableSpace ((Bool × Bool) × ℝ)) :=
  (by fun_prop : Measurable fun ω : (Bool × Bool) × ℝ => ω.1.2).comap_le

private theorem indep_coinsUnifLaw_unif_coins :
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => (ω.1.1, ω.1.2)) inferInstance ⊔
        secondCoinSigma) coinsUnifLaw :=
  indep_of_indep_of_le_right indep_coinsUnifLaw_snd_fst
    (sup_le (comap_le_comap_of_eq_comp (g := fun x : Bool × Bool => (x.1, x.2)) (by fun_prop) rfl)
      (comap_le_comap_of_eq_comp measurable_snd rfl))

private theorem indep_coinsUnifLaw_halfUnifCoin :
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => halfUnifCoin (ω.1.2, ω.2))
      inferInstance) secondCoinSigma coinsUnifLaw :=
  indep_of_indep_of_le_left
    (indep_of_indep_of_le_right indep_coinsUnifLaw_snd_fst
      (comap_le_comap_of_eq_comp measurable_snd rfl))
    (comap_le_comap_of_eq_comp (k := fun ω : (Bool × Bool) × ℝ => ω.2)
      (g := fun u : ℝ => decide (u < 1 / 2))
      (measurable_halfUnifCoin.comp
        ((measurable_const : Measurable fun _ : ℝ => false).prodMk measurable_id)) rfl)

/-- **A non-degenerate counterexample to Problem 1.13.1 (ii'), conclusion `Y ⊥ T`** (p. 80).
Let `X` and `Y = T` be independent fair coins and `U` uniform on `[0, 1]` and independent of
`(X, Y)`, and let `h(Y, U) = 1{U < 1/2}`. Then `X ⊥ Y | T`, `X ⊥ Y`, `U` is independent of
`(X, Y, T)` and `X | T ∼ h(Y, U) | T`, so all hypotheses of (ii') hold, and
`indep_comap_of_condLaw_eq_randomization` gives `X ⊥ T` and `h(Y, U) ⊥ T`; but `Y` is not
independent of `T`. -/
theorem randomization_counterexample :
    (∀ s t, MeasurableSet s → MeasurableSet t →
      coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s ∩ (fun ω => ω.1.2) ⁻¹' t | secondCoinSigma⟧
        =ᵐ[coinsUnifLaw] fun ω =>
          (coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s | secondCoinSigma⟧) ω *
          (coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' t | secondCoinSigma⟧) ω) ∧
    IndepFun (fun ω : (Bool × Bool) × ℝ => ω.1.1) (fun ω => ω.1.2) coinsUnifLaw ∧
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => (ω.1.1, ω.1.2)) inferInstance ⊔
        secondCoinSigma) coinsUnifLaw ∧
    (∀ s, MeasurableSet s →
      coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s | secondCoinSigma⟧ =ᵐ[coinsUnifLaw]
        coinsUnifLaw⟦(fun ω => halfUnifCoin (ω.1.2, ω.2)) ⁻¹' s | secondCoinSigma⟧) ∧
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.1) inferInstance)
      secondCoinSigma coinsUnifLaw ∧
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => halfUnifCoin (ω.1.2, ω.2))
      inferInstance) secondCoinSigma coinsUnifLaw ∧
    ¬ Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.2) inferInstance)
      secondCoinSigma coinsUnifLaw := by
  have hm := secondCoinSigma_le
  have hX : Measurable fun ω : (Bool × Bool) × ℝ => ω.1.1 := by fun_prop
  have hY : Measurable fun ω : (Bool × Bool) × ℝ => ω.1.2 := by fun_prop
  have hU : Measurable fun ω : (Bool × Bool) × ℝ => ω.2 := by fun_prop
  have hCI : ∀ s t, MeasurableSet s → MeasurableSet t →
      coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s ∩ (fun ω => ω.1.2) ⁻¹' t | secondCoinSigma⟧
        =ᵐ[coinsUnifLaw] fun ω =>
          (coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s | secondCoinSigma⟧) ω *
          (coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' t | secondCoinSigma⟧) ω := by
    intro s t hs ht
    have := condExp_inter_ae_eq_mul_of_measurableSet_left (μ := coinsUnifLaw) hm
      (E := (fun ω : (Bool × Bool) × ℝ => ω.1.2) ⁻¹' t) ⟨t, ht, rfl⟩ (hX hs)
    rw [inter_comm] at this
    exact this.trans (Eventually.of_forall fun ω => mul_comm _ _)
  have hXm : Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.1.1) inferInstance)
      secondCoinSigma coinsUnifLaw := indepFun_coinsUnifLaw_coins
  have hlaw : ∀ s, MeasurableSet s →
      coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s | secondCoinSigma⟧ =ᵐ[coinsUnifLaw]
        coinsUnifLaw⟦(fun ω => halfUnifCoin (ω.1.2, ω.2)) ⁻¹' s | secondCoinSigma⟧ :=
    fun s hs => condExp_indicator_preimage_ae_eq_of_indep hm hX
      (measurable_halfUnifCoin.comp (hY.prodMk hU)) hXm indep_coinsUnifLaw_halfUnifCoin
      (map_coinsUnifLaw_fst_fst.trans map_coinsUnifLaw_halfUnifCoin.symm) hs
  have hconc := indep_comap_of_condLaw_eq_randomization hm hX hY hU measurable_halfUnifCoin hCI
    indepFun_coinsUnifLaw_coins indep_coinsUnifLaw_unif_coins hlaw
  exact ⟨hCI, indepFun_coinsUnifLaw_coins, indep_coinsUnifLaw_unif_coins, hlaw, hconc.1,
    hconc.2, not_indep_coinsUnifLaw_snd_coin⟩

/-- **Non-vacuity of `indep_comap_iff_exists_randomization`, both sides.** On the same space, with
`T` the second coin: for `X` the first coin and `Y = T`, a randomization exists (and `X ⊥ T`);
for `X = T` and `Y` the first coin, all hypotheses hold again (stated in the second part:
`X ⊥ Y | T`, `X ⊥ Y`, `U` independent of `(X, Y, T)`, `U` uniform), but no measurable `h` has
`X | T ∼ h(Y, U) | T`, because `X ⊥ T` fails. -/
theorem exists_randomization_example :
    (∃ h : Bool × ℝ → Bool, Measurable h ∧ ∀ s, MeasurableSet s →
      coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' s | secondCoinSigma⟧ =ᵐ[coinsUnifLaw]
        coinsUnifLaw⟦(fun ω => h (ω.1.2, ω.2)) ⁻¹' s | secondCoinSigma⟧) ∧
    ((∀ s t, MeasurableSet s → MeasurableSet t →
      coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' s ∩ (fun ω => ω.1.1) ⁻¹' t | secondCoinSigma⟧
        =ᵐ[coinsUnifLaw] fun ω =>
          (coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' s | secondCoinSigma⟧) ω *
          (coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' t | secondCoinSigma⟧) ω) ∧
    IndepFun (fun ω : (Bool × Bool) × ℝ => ω.1.2) (fun ω => ω.1.1) coinsUnifLaw ∧
    Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => (ω.1.2, ω.1.1)) inferInstance ⊔
        secondCoinSigma) coinsUnifLaw ∧
    coinsUnifLaw.map (fun ω => ω.2) = 𝕌 ∧
    ¬ ∃ h : Bool × ℝ → Bool, Measurable h ∧ ∀ s, MeasurableSet s →
      coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' s | secondCoinSigma⟧ =ᵐ[coinsUnifLaw]
        coinsUnifLaw⟦(fun ω => h (ω.1.1, ω.2)) ⁻¹' s | secondCoinSigma⟧) := by
  have hm := secondCoinSigma_le
  have hX : Measurable fun ω : (Bool × Bool) × ℝ => ω.1.1 := by fun_prop
  have hY : Measurable fun ω : (Bool × Bool) × ℝ => ω.1.2 := by fun_prop
  have hU : Measurable fun ω : (Bool × Bool) × ℝ => ω.2 := by fun_prop
  obtain ⟨hCI, hXY, hUind, -, hXm, -, -⟩ := randomization_counterexample
  have hCI' : ∀ s t, MeasurableSet s → MeasurableSet t →
      coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' s ∩ (fun ω => ω.1.1) ⁻¹' t | secondCoinSigma⟧
        =ᵐ[coinsUnifLaw] fun ω =>
          (coinsUnifLaw⟦(fun ω => ω.1.2) ⁻¹' s | secondCoinSigma⟧) ω *
          (coinsUnifLaw⟦(fun ω => ω.1.1) ⁻¹' t | secondCoinSigma⟧) ω := fun s t hs ht =>
    condExp_inter_ae_eq_mul_of_measurableSet_left hm ⟨s, hs, rfl⟩ (hX ht)
  have hUind' : Indep (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => ω.2) inferInstance)
      (MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ => (ω.1.2, ω.1.1)) inferInstance ⊔
        secondCoinSigma) coinsUnifLaw :=
    indep_of_indep_of_le_right indep_coinsUnifLaw_snd_fst
      (sup_le (comap_le_comap_of_eq_comp (g := fun x : Bool × Bool => (x.2, x.1))
        (by fun_prop) rfl) (comap_le_comap_of_eq_comp measurable_snd rfl))
  exact ⟨(indep_comap_iff_exists_randomization hm hX hY hU map_coinsUnifLaw_snd hCI hXY
    hUind).1 hXm, hCI', hXY.symm, hUind', map_coinsUnifLaw_snd, fun hex =>
      not_indep_coinsUnifLaw_snd_coin ((indep_comap_iff_exists_randomization hm hY hX hU
        map_coinsUnifLaw_snd hCI' hXY.symm hUind').2 hex)⟩

end Examples

end EmpiricalProcess
