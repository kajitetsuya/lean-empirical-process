/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionInfinite

/-!
# Every limit point in the convolution theorem

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.2 (p. 561), part (b) of its proof
(p. 562). The set-up is that of `EmpiricalProcess.Statistics.Convolution`; the existence of one
limit point is `exists_conv_gaussian_of_tendsto` in
`EmpiricalProcess.Statistics.ConvolutionInfinite`.

## Main results

* `conv_gaussian_of_tendsto_of_le`, `conv_gaussian_of_mapClusterPt`: **every** weak limit
  point (cluster point) of the net `(G_F, W_F)` satisfies the conclusion, the book's form of
  part (b).
* `eq_of_conv_gaussian`: the decomposition `L = W ∗ G` with `G` centered Gaussian of given
  covariance is unique.
* `tendsto_conv_gaussian`, `tendsto_convolutionStages`: consequently the whole net converges,
  for the finite stages of any family over the finite-dimensional subspaces of `H`.
* `exists_convolutionStages`: the finite stages exist under the hypotheses of the convolution
  theorem (separable Banach `B`, measurable `rₙ(Tₙ − κₙ(0))`).
* `asymptoticallyNormal_gaussianShift`: the Gaussian shift on `ℝ` is asymptotically normal
  (used for non-vacuity examples).

## Deviations from the book

* The book asserts that every weak limit point of the net of finite stages satisfies the
  requirements. This is proved, together with the convergence of the net, which the book does
  not state. As in `EmpiricalProcess.Statistics.ConvolutionInfinite`, `B` is a separable
  Banach space and `rₙ(Tₙ − κₙ(0))` is measurable.

## Related results

* The "every limit point" form for nonseparable Banach `B` and arbitrary `Tₙ`:
  `convolution_everyLimitPoint` in `EmpiricalProcess.Statistics.ConvolutionLimitPointsGeneral`
  (stages from the experiments restricted to finite-dimensional subspaces); convergence of the
  whole net there: `tendsto_convolutionStages_of_isTight` in
  `EmpiricalProcess.Statistics.ConvolutionStageNet`.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Complex
open scoped ENNReal NNReal

section Limit

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]

/-- **Identification of a limit point** (proof of Theorem 3.12.2, part (b), p. 562, last
paragraph). Let `L = Wᵢ ∗ γᵢ` along a filter `l`, with `b(γᵢ) = N(0, vᵢ(b))`,
`vᵢ(b) → v₀(b)` along `l`, and every `γᵢ` concentrated on a closed set `C`. If `(γᵢ, Wᵢ)`
converges weakly to `(γ₀, W₀)` along some nontrivial `F ≤ l` (a subnet), then
`L = W₀ ∗ γ₀`, `b(γ₀) = N(0, v₀(b))` for every `b ∈ B*`, and `γ₀` is concentrated on `C`. -/
theorem conv_gaussian_of_tendsto_of_le {ι : Type*} {l F : Filter ι} (hF : F ≤ l)
    {L : Measure B} [IsProbabilityMeasure L] {g w : ι → ProbabilityMeasure B}
    (hconv : ∀ i, L = (w i : Measure B) ∗ (g i : Measure B)) {v : ι → StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ i (b : StrongDual ℝ B), (g i : Measure B).map b = gaussianReal 0 (v i b))
    {v₀ : StrongDual ℝ B → ℝ≥0} (hv : ∀ b, Tendsto (fun i => v i b) l (𝓝 (v₀ b)))
    {C : Set B} (hC : IsClosed C) (hγC : ∀ i, (g i : Measure B) Cᶜ = 0) [F.NeBot]
    {γ₀ W₀ : ProbabilityMeasure B} (hg : Tendsto g F (𝓝 γ₀)) (hw : Tendsto w F (𝓝 W₀)) :
    L = (W₀ : Measure B) ∗ (γ₀ : Measure B) ∧
      (∀ b : StrongDual ℝ B, (γ₀ : Measure B).map b = gaussianReal 0 (v₀ b)) ∧
      (γ₀ : Measure B) Cᶜ = 0 := by
  refine ⟨?_, fun b => ?_, ?_⟩
  · refine Measure.ext_of_charFunDual (funext fun b => ?_)
    have h1 := (tendsto_charFunDual_of_tendsto hw b).mul (tendsto_charFunDual_of_tendsto hg b)
    have h2 : (fun i => charFunDual (w i : Measure B) b * charFunDual (g i : Measure B) b) =
        fun _ => charFunDual L b := funext fun i => by
      rw [hconv i, charFunDual_conv]
    rw [h2] at h1
    rw [charFunDual_conv]
    exact tendsto_nhds_unique tendsto_const_nhds h1
  · refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_eq_charFunDual_smul]
    have h1 := tendsto_charFunDual_of_tendsto hg (t • b)
    have h2 : Tendsto (fun i => charFunDual (g i : Measure B) (t • b)) F
        (𝓝 (charFun (gaussianReal 0 (v₀ b)) t)) := by
      have : (fun i => charFunDual (g i : Measure B) (t • b)) =
          fun i => charFun (gaussianReal 0 (v i b)) t := funext fun i => by
        rw [← charFun_map_eq_charFunDual_smul, hγ]
      rw [this]
      exact ((continuous_charFun_gaussianReal t).tendsto _).comp ((hv b).mono_left hF)
    exact tendsto_nhds_unique h1 h2
  · have hCm : MeasurableSet C := hC.measurableSet
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hg hC
    have h2 : (fun i => (g i : Measure B) C) = fun _ => 1 :=
      funext fun i => (prob_compl_eq_zero_iff hCm).1 (hγC i)
    rw [h2, limsup_const] at h1
    exact (prob_compl_eq_zero_iff hCm).2 (le_antisymm prob_le_one h1)

/-- **Every limit point** (Theorem 3.12.2, part (b), p. 562: "every weak limit point of the
net satisfies the requirements"): every cluster point `(γ₀, W₀)` of `(γᵢ, Wᵢ)` along `l`
satisfies `L = W₀ ∗ γ₀`, `b(γ₀) = N(0, v₀(b))` and `γ₀(Cᶜ) = 0`. -/
theorem conv_gaussian_of_mapClusterPt {ι : Type*} {l : Filter ι}
    {L : Measure B} [IsProbabilityMeasure L] {g w : ι → ProbabilityMeasure B}
    (hconv : ∀ i, L = (w i : Measure B) ∗ (g i : Measure B)) {v : ι → StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ i (b : StrongDual ℝ B), (g i : Measure B).map b = gaussianReal 0 (v i b))
    {v₀ : StrongDual ℝ B → ℝ≥0} (hv : ∀ b, Tendsto (fun i => v i b) l (𝓝 (v₀ b)))
    {C : Set B} (hC : IsClosed C) (hγC : ∀ i, (g i : Measure B) Cᶜ = 0)
    {p : ProbabilityMeasure B × ProbabilityMeasure B}
    (hp : MapClusterPt p l fun i => (g i, w i)) :
    L = (p.2 : Measure B) ∗ (p.1 : Measure B) ∧
      (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b = gaussianReal 0 (v₀ b)) ∧
      (p.1 : Measure B) Cᶜ = 0 := by
  obtain ⟨U, hU, hUp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  exact conv_gaussian_of_tendsto_of_le hU hconv hγ hv hC hγC
    ((continuous_fst.tendsto p).comp hUp) ((continuous_snd.tendsto p).comp hUp)

omit [SecondCountableTopology B] [CompleteSpace B] in
/-- A law whose one-dimensional images are centered normal has a nowhere vanishing
characteristic function. -/
theorem charFunDual_ne_zero_of_map_eq_gaussianReal {γ : Measure B} {v : StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ b : StrongDual ℝ B, γ.map b = gaussianReal 0 (v b)) (b : StrongDual ℝ B) :
    charFunDual γ b ≠ 0 := by
  rw [charFunDual_eq_charFun_map_one, hγ, charFun_gaussianReal]
  exact Complex.exp_ne_zero _

/-- **Uniqueness of the decomposition**: if `L = W₁ ∗ γ₁ = W₂ ∗ γ₂` with `γ₁`, `γ₂` centered
Gaussian with the same variances `b(γⱼ) = N(0, v(b))`, then `γ₁ = γ₂` and `W₁ = W₂` (the
Gaussian characteristic function does not vanish, so `φ_W = φ_L / φ_γ`). -/
theorem eq_of_conv_gaussian {L : Measure B} [IsProbabilityMeasure L]
    {γ₁ γ₂ W₁ W₂ : ProbabilityMeasure B}
    {v : StrongDual ℝ B → ℝ≥0}
    (h₁ : L = (W₁ : Measure B) ∗ (γ₁ : Measure B)) (h₂ : L = (W₂ : Measure B) ∗ (γ₂ : Measure B))
    (hγ₁ : ∀ b : StrongDual ℝ B, (γ₁ : Measure B).map b = gaussianReal 0 (v b))
    (hγ₂ : ∀ b : StrongDual ℝ B, (γ₂ : Measure B).map b = gaussianReal 0 (v b)) :
    γ₁ = γ₂ ∧ W₁ = W₂ := by
  have hγ : (γ₁ : Measure B) = γ₂ := Measure.ext_of_charFunDual (funext fun b => by
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hγ₁, hγ₂])
  refine ⟨ProbabilityMeasure.toMeasure_injective hγ, ProbabilityMeasure.toMeasure_injective
    (Measure.ext_of_charFunDual (funext fun b => ?_))⟩
  have h := congrArg (fun μ => charFunDual μ b) (h₁.symm.trans h₂)
  simp only [charFunDual_conv, hγ] at h
  exact mul_right_cancel₀ (charFunDual_ne_zero_of_map_eq_gaussianReal hγ₂ b) h

/-- **Convergence of the whole net** (Theorem 3.12.2, part (b), p. 562): under the hypotheses
of `exists_conv_gaussian_of_tendsto`, along a nontrivial `l` the net `(γᵢ, Wᵢ)` converges weakly
to a pair `(γ₀, W₀)` with `L = W₀ ∗ γ₀`, `b(γ₀) = N(0, v₀(b))` and `γ₀(Cᶜ) = 0`. The book
only asserts that every limit point has these properties; since such a pair is unique
(`eq_of_conv_gaussian`) and the net is uniformly tight, it converges. Convergence is that of
the net of pairs of laws (product weak topology); for independent pairs this is weak
convergence of the product laws. -/
theorem tendsto_conv_gaussian {ι : Type*} {l : Filter ι} [l.NeBot]
    {L : Measure B} [IsProbabilityMeasure L] {g w : ι → ProbabilityMeasure B}
    (hconv : ∀ i, L = (w i : Measure B) ∗ (g i : Measure B)) {v : ι → StrongDual ℝ B → ℝ≥0}
    (hγ : ∀ i (b : StrongDual ℝ B), (g i : Measure B).map b = gaussianReal 0 (v i b))
    {v₀ : StrongDual ℝ B → ℝ≥0} (hv : ∀ b, Tendsto (fun i => v i b) l (𝓝 (v₀ b)))
    {C : Set B} (hC : IsClosed C) (hγC : ∀ i, (g i : Measure B) Cᶜ = 0) :
    ∃ γ₀ W₀ : ProbabilityMeasure B, L = (W₀ : Measure B) ∗ (γ₀ : Measure B) ∧
      (∀ b : StrongDual ℝ B, (γ₀ : Measure B).map b = gaussianReal 0 (v₀ b)) ∧
      (γ₀ : Measure B) Cᶜ = 0 ∧ Tendsto (fun i => (g i, w i)) l (𝓝 (γ₀, W₀)) := by
  have hLt : IsTightMeasureSet {L} := isTightMeasureSet_singleton
  have hGt := isTightMeasureSet_range_of_conv_symm (G := fun i => (g i : Measure B))
    (W := fun i => (w i : Measure B)) hLt hconv
    fun i => map_neg_eq_self_of_map_eq_gaussianReal (hγ i)
  have hWt := isTightMeasureSet_range_of_conv (G := fun i => (g i : Measure B))
    (W := fun i => (w i : Measure B)) hLt hconv hGt
  have hcg : IsCompact (closure (range g)) := isCompact_closure_of_isTightMeasureSet
    (hGt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  have hcw : IsCompact (closure (range w)) := isCompact_closure_of_isTightMeasureSet
    (hWt.subset (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩))
  -- every ultrafilter finer than `l` has a limit point satisfying the conclusion
  have hlim : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l → ∃ p : ProbabilityMeasure B ×
      ProbabilityMeasure B, Tendsto (fun i => (g i, w i)) U (𝓝 p) ∧
      L = (p.2 : Measure B) ∗ (p.1 : Measure B) ∧
      (∀ b : StrongDual ℝ B, (p.1 : Measure B).map b = gaussianReal 0 (v₀ b)) ∧
      (p.1 : Measure B) Cᶜ = 0 := by
    intro U hU
    obtain ⟨p, -, hp⟩ := (isCompact_iff_ultrafilter_le_nhds.1 (hcg.prod hcw))
      (U.map fun i => (g i, w i)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact univ_mem' fun i => ⟨subset_closure ⟨i, rfl⟩, subset_closure ⟨i, rfl⟩⟩)
    rw [Ultrafilter.coe_map] at hp
    exact ⟨p, hp, conv_gaussian_of_tendsto_of_le hU hconv hγ hv hC hγC
      ((continuous_fst.tendsto p).comp hp) ((continuous_snd.tendsto p).comp hp)⟩
  obtain ⟨p, -, hpL, hpG, hpC⟩ := hlim (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨p.1, p.2, hpL, hpG, hpC, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  obtain ⟨q, hq, hqL, hqG, -⟩ := hlim U hU
  obtain ⟨h1, h2⟩ := eq_of_conv_gaussian hqL hpL hqG hpG
  rw [← h1, ← h2]
  exact hq

end Limit

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.2, part (b), every-limit-point form** (pp. 561–562). Let `B` be a separable
Banach space, `H` any inner product space, and for every finite-dimensional subspace `F ⊆ H`
let `L = W_F ∗ G_F` with `b(G_F) ~ N(0, ‖(b ∘ κ̇)|_F‖²)` and `G_F` concentrated on the closure
of `κ̇(H)` (the finite stages of part (b); they exist under the hypotheses of the convolution
theorem by `exists_convolutionStages`). Then the net `F ↦ (G_F, W_F)`, directed by inclusion,
converges weakly to `(G, W)` with `L = W ∗ G`, `b(G) ~ N(0, ‖b ∘ κ̇‖²)` and `G` concentrated
on the closure of `κ̇(H)`, and every cluster point of the net equals `(G, W)`. In particular
every weak limit point satisfies the conclusion of the theorem, as the book asserts; the
convergence of the whole net is a strengthening. The net is one of pairs of laws, with the
product weak topology; for independent pairs this is weak convergence of the product laws. -/
theorem tendsto_convolutionStages {L : Measure B} [IsProbabilityMeasure L] {κdot : H →L[ℝ] B}
    {g w : {F : Submodule ℝ H // FiniteDimensional ℝ F} → ProbabilityMeasure B}
    (hconv : ∀ F, L = (w F : Measure B) ∗ (g F : Measure B))
    (hγ : ∀ F (b : StrongDual ℝ B),
      (g F : Measure B).map b = gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2))
    (hγC : ∀ F, (g F : Measure B) (closure (range κdot))ᶜ = 0) :
    ∃ γ₀ W₀ : ProbabilityMeasure B, L = (W₀ : Measure B) ∗ (γ₀ : Measure B) ∧
      (∀ b : StrongDual ℝ B, (γ₀ : Measure B).map b = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) ∧
      (γ₀ : Measure B) (closure (range κdot))ᶜ = 0 ∧
      Tendsto (fun F => (g F, w F)) atTop (𝓝 (γ₀, W₀)) ∧
      ∀ p, MapClusterPt p atTop (fun F => (g F, w F)) → p = (γ₀, W₀) := by
  let D := {F : Submodule ℝ H // FiniteDimensional ℝ F}
  have : Nonempty D := ⟨⟨⊥, inferInstance⟩⟩
  have : IsDirected D (· ≤ ·) := ⟨fun a b => by
    have := a.2
    have := b.2
    exact ⟨⟨a.1 ⊔ b.1, inferInstance⟩, show a.1 ≤ a.1 ⊔ b.1 from le_sup_left,
      show b.1 ≤ a.1 ⊔ b.1 from le_sup_right⟩⟩
  have hv : ∀ b : StrongDual ℝ B, Tendsto (fun F : D => ‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)
      atTop (𝓝 (‖b.comp κdot‖₊ ^ 2)) := fun b => by
    rw [← NNReal.tendsto_coe]
    simpa using (tendsto_norm_comp_subtypeL (b.comp κdot)).pow 2
  obtain ⟨γ₀, W₀, hL, hG, hC, hlim⟩ :=
    tendsto_conv_gaussian (l := atTop) hconv hγ hv isClosed_closure hγC
  refine ⟨γ₀, W₀, hL, hG, hC, hlim, fun p hp => ?_⟩
  obtain ⟨hpL, hpG, -⟩ := conv_gaussian_of_mapClusterPt hconv hγ hv isClosed_closure hγC hp
  obtain ⟨h1, h2⟩ := eq_of_conv_gaussian hpL hL hpG hG
  exact Prod.ext h1 h2

/-- **The finite stages of Theorem 3.12.2, part (b)** (p. 562) as families indexed by the
finite-dimensional subspaces of `H`, under the hypotheses of
`convolutionConclusion_of_asymptoticallyNormal_general` (separable Banach `B`, measurable
`rₙ(Tₙ − κₙ(0))`). -/
theorem exists_convolutionStages {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {L : Measure B}
    (hRE : RegularEstimator P κ r T L) (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) :
    ∃ g w : {F : Submodule ℝ H // FiniteDimensional ℝ F} → ProbabilityMeasure B,
      (∀ F, L = (w F : Measure B) ∗ (g F : Measure B)) ∧
      (∀ F (b : StrongDual ℝ B),
        (g F : Measure B).map b = gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)) ∧
      ∀ F, (g F : Measure B) (closure (range κdot))ᶜ = 0 := by
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormal hAN
  have hstage : ∀ F : {F : Submodule ℝ H // FiniteDimensional ℝ F}, ∃ γ W : Measure B,
      IsProbabilityMeasure γ ∧ IsProbabilityMeasure W ∧ L = W ∗ γ ∧ (∀ b : StrongDual ℝ B,
        γ.map b = gaussianReal 0 (‖(b.comp κdot).comp F.1.subtypeL‖₊ ^ 2)) ∧
      γ (closure (range κdot))ᶜ = 0 := fun F => by
    have := F.2
    exact exists_conv_gaussian_of_finiteDimensional hLR hLR0 hΔ hΔm hRP hRE hZ F.1
  choose γ W hγp hWp hconv hγ hγC using hstage
  exact ⟨fun F => ⟨γ F, hγp F⟩, fun F => ⟨W F, hWp F⟩, hconv, hγ, hγC⟩

end Theorem

section GaussianShift

/-- The likelihood ratio of the Gaussian shift: `dN(h, 1)/dN(0, 1)(x) = exp(hx − h²/2)`
almost surely. -/
theorem rnDeriv_gaussianReal_shift (h : ℝ) :
    (gaussianReal h 1).rnDeriv (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2)) := by
  have hac : gaussianReal 0 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have h1 := Measure.rnDeriv_withDensity_left (μ := volume) (ν := gaussianReal 0 1)
    (f := gaussianPDF h 1) (measurable_gaussianPDF h 1).aemeasurable
    (ae_of_all _ fun _ => gaussianPDF_ne_top)
  rw [← gaussianReal_of_var_ne_zero h one_ne_zero] at h1
  have h2 := Measure.rnDeriv_withDensity_right (volume : Measure ℝ) volume
    (f := gaussianPDF 0 1) (measurable_gaussianPDF 0 1).aemeasurable
    (ae_of_all _ fun x => (gaussianPDF_pos 0 one_ne_zero x).ne')
    (ae_of_all _ fun _ => gaussianPDF_ne_top)
  rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero] at h2
  have h3 := Measure.rnDeriv_self (volume : Measure ℝ)
  filter_upwards [h1, hac.ae_le h2, hac.ae_le h3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, mul_one, ← div_eq_mul_inv, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos 0 1 x one_ne_zero)]
  congr 1
  rw [gaussianPDFReal_def, gaussianPDFReal_def, mul_div_mul_left _ _ (by positivity),
    ← Real.exp_sub]
  congr 1
  push_cast
  ring

/-- The Gaussian shift experiments `Pₙ,ₕ = N(h, 1)`, `h ∈ ℝ`, are asymptotically normal
(p. 559), with `Δₙ,ₕ(x) = hx`. -/
theorem asymptoticallyNormal_gaussianShift :
    AsymptoticallyNormal (fun (_ : ℕ) (h : ℝ) => gaussianReal h 1) := by
  refine asymptoticallyNormal_of_ae_eq_exp (fun _ h x => h * x) (fun n h => ?_) fun k hs => ?_
  · filter_upwards [rnDeriv_gaussianReal_shift h] with x hx
    rw [likelihoodRatio, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs,
      sq_abs]
  · have hm : Measurable fun (x : ℝ) (j : Fin k) => hs j * x :=
      measurable_pi_iff.2 fun j => measurable_const.mul measurable_id
    refine ⟨(gaussianReal 0 1).map fun x j => hs j * x, inferInstance,
      fun f => ?_, fun a => ?_⟩
    · have hc : outerExp (gaussianReal 0 1) (fun ω => f fun j => hs j * ω) =
          ∫ y, f y ∂((gaussianReal 0 1).map fun x j => hs j * x) := by
        rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hm),
          integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
      exact tendsto_const_nhds.congr fun _ => hc.symm
    · have hsum : Measurable fun y : Fin k → ℝ => ∑ j, a j * y j := by fun_prop
      rw [Measure.map_map hsum hm]
      have heq : ((fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ fun x j => hs j * x) =
          fun x => (∑ j, a j * hs j) * x := by
        funext x
        simp only [Function.comp_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- Non-vacuity of `tendsto_convolutionStages` and `exists_convolutionStages`: in the Gaussian
shift with the regular estimator `Tₙ(x) = x` (limit law `L = N(0, 1)`) the finite stages
exist and converge, and the Gaussian component of the limit is `N(0, 1)`. -/
example : ∃ g w : {F : Submodule ℝ ℝ // FiniteDimensional ℝ F} → ProbabilityMeasure ℝ,
    (∀ F, gaussianReal 0 1 = (w F : Measure ℝ) ∗ (g F : Measure ℝ)) ∧
    ∃ γ₀ W₀ : ProbabilityMeasure ℝ, (γ₀ : Measure ℝ) = gaussianReal 0 1 ∧
      Tendsto (fun F => (g F, w F)) atTop (𝓝 (γ₀, W₀)) := by
  have hRE : RegularEstimator (fun (_ : ℕ) (h : ℝ) => gaussianReal h 1) (fun _ h => h)
      (fun _ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun _ x => x) (gaussianReal 0 1) := by
    refine ⟨inferInstance, isTightMeasureSet_singleton, fun h f => ?_⟩
    have hm : Measurable fun x : ℝ => x - h := measurable_id.sub_const h
    have hc : outerExp (gaussianReal h 1) (fun x => f (x - h)) =
        ∫ y, f y ∂gaussianReal 0 1 := by
      rw [outerExp_eq_integral (isBoundedMap_comp f (fun x : ℝ => x - h))
          (f.continuous.measurable.comp hm)]
      rw [show (0 : ℝ) = h - h from (sub_self h).symm, ← gaussianReal_map_sub_const h,
        integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_const_nhds.congr fun _ => hc.symm
  obtain ⟨g, w, hconv, hγ, hγC⟩ := exists_convolutionStages (κdot := ContinuousLinearMap.id ℝ ℝ)
    asymptoticallyNormal_gaussianShift (fun h => by simp) hRE (fun _ => by
      simpa using measurable_id')
  obtain ⟨γ₀, W₀, -, hG, -, hlim, -⟩ := tendsto_convolutionStages hconv hγ hγC
  refine ⟨g, w, hconv, γ₀, W₀, ?_, hlim⟩
  have := hG (ContinuousLinearMap.id ℝ ℝ)
  have hid : ⇑(ContinuousLinearMap.id ℝ ℝ) = id := rfl
  rw [ContinuousLinearMap.comp_id, hid, Measure.map_id] at this
  rw [this]
  congr 1
  ext
  simp

end GaussianShift

end EmpiricalProcess
