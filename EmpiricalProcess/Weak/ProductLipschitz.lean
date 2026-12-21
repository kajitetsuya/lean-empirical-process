/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.ProductConvergence

/-!
# Lemma 1.4.2 and Corollary 1.4.5 with nonnegative Lipschitz test functions

van der Vaart and Wellner (2023), Lemma 1.4.2 (p. 29) and Corollary 1.4.5 (p. 31). The library
had Lemma 1.4.2 for bounded continuous `f`, `g` (`ext_of_integral_mul_bcf`) and Corollary 1.4.5
for arbitrary maps with bounded continuous `f`, `g` (`weakConv_prod_of_tendsto_mul`), or with
bounded Lipschitz `f`, `g` for Borel measurable maps. Here both use the book's class of test
functions: bounded, nonnegative, Lipschitz `f` and `g`, with arbitrary maps in Corollary 1.4.5.

## Main declarations

* `ext_of_integral_mul_lipschitz`: **Lemma 1.4.2** with nonnegative Lipschitz `f`, `g`, for
  finite measures on the product σ-field. The route differs from the book's, which approximates
  open rectangles from below and argues on traces over separable subsets: here the indicator of
  a closed rectangle `F × G` is the limit of `f_m(x) g_m(y)` with `f_m = (1 − (m + 1) d(·, F))⁺`
  (dominated convergence), and closed rectangles form a π-system generating the product σ-field.
  `lipCutoff` is the same function as `closedApprox` in `Weak.StableCLT`, restated here to keep
  the imports light.
* `weakConv_of_tendsto_outerExp_lipschitz`: `E* f(Xα) → ∫ f dL` for bounded, nonnegative,
  Lipschitz `f` gives `Xα ⇝ L`.
* `weakConv_prod_of_tendsto_mul_lipschitz`: **Corollary 1.4.5** for arbitrary maps and bounded
  nonnegative Lipschitz `f`, `g`.

## Deviations from the book

* Lemma 1.4.2: the book's `L` is a separable Borel measure on the Borel σ-field of `D × E`. Here
  `L₁`, `L₂` are any finite measures on the product σ-field: no separability, but a σ-field that
  can be smaller than the Borel one in a nonseparable product. The two agree when `D` or `E` is
  separable (Mathlib's `Prod.borelSpace`; the book's Lemma 1.4.1 is the case of two separable
  factors).
* Corollary 1.4.5: `L` is assumed tight, not only separable, and `D × E` carries the product
  σ-field, assumed Borel (as in `weakConv_prod_of_tendsto_mul`). The passage to the completions
  of `D` and `E`, which the book uses for separable `L`, is not formalized. `L` is a probability
  measure; taking `f = g = 1` forces total mass `1` in the book's form.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

section Cutoff

variable {D : Type*} [PseudoMetricSpace D]

/-- The Lipschitz cutoff `x ↦ (1 − (m + 1) d(x, F))⁺` of a set `F`. -/
noncomputable def lipCutoff (F : Set D) (m : ℕ) : D →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (1 - ((m : ℝ) + 1) * infDist x F),
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_infDist_pt F)))⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h0 : ∀ z, 0 ≤ max 0 (1 - ((m : ℝ) + 1) * infDist z F) := fun z => le_max_left _ _
      have h1 : ∀ z, max 0 (1 - ((m : ℝ) + 1) * infDist z F) ≤ 1 := fun z =>
        max_le zero_le_one (by nlinarith [infDist_nonneg (x := z) (s := F)])
      rw [abs_le]
      constructor <;> linarith [h0 x, h0 y, h1 x, h1 y]

theorem lipCutoff_apply (F : Set D) (m : ℕ) (x : D) :
    lipCutoff F m x = max 0 (1 - ((m : ℝ) + 1) * infDist x F) := rfl

theorem lipCutoff_nonneg (F : Set D) (m : ℕ) (x : D) : 0 ≤ lipCutoff F m x :=
  le_max_left _ _

theorem lipCutoff_le_one (F : Set D) (m : ℕ) (x : D) : lipCutoff F m x ≤ 1 := by
  rw [lipCutoff_apply]
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity) infDist_nonneg))

/-- The cutoff `lipCutoff F m` is `(m + 1)`-Lipschitz. -/
theorem lipschitzWith_lipCutoff (F : Set D) (m : ℕ) :
    LipschitzWith ⟨(m : ℝ) + 1, by positivity⟩ (lipCutoff F m) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [lipCutoff_apply, Real.dist_eq]
  change _ ≤ ((m : ℝ) + 1) * dist x y
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  have h : |infDist x F - infDist y F| ≤ dist x y := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := F),
      infDist_le_infDist_add_dist (x := y) (y := x) (s := F), dist_comm x y]
  calc |1 - ((m : ℝ) + 1) * infDist x F - (1 - ((m : ℝ) + 1) * infDist y F)|
      = ((m : ℝ) + 1) * |infDist x F - infDist y F| := by
        rw [show 1 - ((m : ℝ) + 1) * infDist x F - (1 - ((m : ℝ) + 1) * infDist y F) =
          -(((m : ℝ) + 1) * (infDist x F - infDist y F)) by ring, abs_neg, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    _ ≤ ((m : ℝ) + 1) * dist x y := mul_le_mul_of_nonneg_left h (by positivity)

/-- For a nonempty closed `F`, the cutoffs converge pointwise to the indicator of `F`.
(For `F = ∅` the cutoff is `1`, since `d(x, ∅) = 0` by convention.) -/
theorem tendsto_lipCutoff {F : Set D} (hF : IsClosed F) (hne : F.Nonempty) (x : D) :
    Tendsto (fun m : ℕ => lipCutoff F m x) atTop (𝓝 (F.indicator 1 x)) := by
  by_cases hx : x ∈ F
  · simp only [lipCutoff_apply, infDist_zero_of_mem hx, mul_zero, sub_zero,
      max_eq_right zero_le_one, indicator_of_mem hx, Pi.one_apply]
    exact tendsto_const_nhds
  have hpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hne).1 hx
  rw [indicator_of_notMem hx]
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / infDist x F)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 < ((m : ℝ) + 1) * infDist x F := by
    have := (div_lt_iff₀ hpos).1 (show 1 / infDist x F < (m : ℝ) + 1 by linarith)
    linarith
  rw [lipCutoff_apply, eq_comm, max_eq_left (by linarith)]

end Cutoff

section Ext

private theorem isCountablySpanning_isClosed (α : Type*) [TopologicalSpace α] :
    IsCountablySpanning {s : Set α | IsClosed s} :=
  ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const univ⟩

private theorem generateFrom_isClosed_eq (α : Type*) [TopologicalSpace α] [m : MeasurableSpace α]
    [BorelSpace α] : MeasurableSpace.generateFrom {s : Set α | IsClosed s} = m := by
  rw [BorelSpace.measurable_eq (α := α), borel_eq_generateFrom_isClosed]

variable {D E : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- `∫ f_m(x) g_m(y) dL → L(F × G)` for nonempty closed `F`, `G` (dominated convergence). -/
theorem tendsto_integral_lipCutoff_mul (L : Measure (D × E)) [IsFiniteMeasure L] {F : Set D}
    {G : Set E} (hF : IsClosed F) (hFne : F.Nonempty) (hG : IsClosed G) (hGne : G.Nonempty) :
    Tendsto (fun m : ℕ => ∫ p, lipCutoff F m p.1 * lipCutoff G m p.2 ∂L) atTop
      (𝓝 (L.real (F ×ˢ G))) := by
  have hmeas : MeasurableSet (F ×ˢ G) := hF.measurableSet.prod hG.measurableSet
  rw [← integral_indicator_one hmeas]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_)
    (integrable_const 1) (fun m => Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ?_)
  · exact (((lipCutoff F m).continuous.measurable.comp measurable_fst).mul
      ((lipCutoff G m).continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (lipCutoff_nonneg _ _ _)
      (lipCutoff_nonneg _ _ _))]
    calc lipCutoff F m p.1 * lipCutoff G m p.2 ≤ 1 * 1 :=
          mul_le_mul (lipCutoff_le_one _ _ _) (lipCutoff_le_one _ _ _) (lipCutoff_nonneg _ _ _)
            zero_le_one
      _ = 1 := one_mul 1
  · rw [show (F ×ˢ G).indicator 1 p = F.indicator 1 p.1 * G.indicator 1 p.2 from
      indicator_prod_one]
    exact (tendsto_lipCutoff hF hFne p.1).mul (tendsto_lipCutoff hG hGne p.2)

/-- **Lemma 1.4.2** (p. 29) with the book's test functions: a finite measure on `D × E` (product
σ-field) is determined by the integrals `∫ f(x) g(y) dL(x, y)` for bounded, nonnegative,
Lipschitz `f` and `g`. No separability is needed for the product σ-field; it coincides with the
Borel σ-field of `D × E` when `D` or `E` is separable (Mathlib's `Prod.borelSpace`; Lemma 1.4.1
is the case of two separable factors). -/
theorem ext_of_integral_mul_lipschitz {L₁ L₂ : Measure (D × E)} [IsFiniteMeasure L₁]
    [IsFiniteMeasure L₂]
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → ∫ p, f p.1 * g p.2 ∂L₁ = ∫ p, f p.1 * g p.2 ∂L₂) :
    L₁ = L₂ := by
  have hrect : ∀ F : Set D, IsClosed F → ∀ G : Set E, IsClosed G →
      L₁ (F ×ˢ G) = L₂ (F ×ˢ G) := by
    intro F hF G hG
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    rcases G.eq_empty_or_nonempty with rfl | hGne
    · simp
    have h1 := tendsto_integral_lipCutoff_mul L₁ hF hFne hG hGne
    have h2 := tendsto_integral_lipCutoff_mul L₂ hF hFne hG hGne
    have heq : L₁.real (F ×ˢ G) = L₂.real (F ×ˢ G) := by
      refine tendsto_nhds_unique h1 (h2.congr fun m => ?_)
      exact (h _ _ ⟨_, lipschitzWith_lipCutoff F m⟩ ⟨_, lipschitzWith_lipCutoff G m⟩
        (lipCutoff_nonneg F m) (lipCutoff_nonneg G m)).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 heq
  refine ext_of_generate_finite (image2 (· ×ˢ ·) {s : Set D | IsClosed s} {t : Set E | IsClosed t})
    (generateFrom_eq_prod (generateFrom_isClosed_eq D) (generateFrom_isClosed_eq E)
      (isCountablySpanning_isClosed D) (isCountablySpanning_isClosed E)).symm
    (isPiSystem_isClosed.prod isPiSystem_isClosed) ?_ ?_
  · rintro _ ⟨F, hF, G, hG, rfl⟩
    exact hrect F hF G hG
  · rw [← univ_prod_univ]
    exact hrect univ isClosed_univ univ isClosed_univ

end Ext

section Corollary

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- Weak convergence from convergence of outer expectations of bounded, nonnegative, Lipschitz
functions: if `E* f(Xα) → ∫ f dL` for every such `f`, then `Xα ⇝ L`. Applied to `‖f‖ − f`,
the hypothesis gives `E_* f(Xα) → ∫ f dL`, which is Theorem 1.3.4 (vii) (p. 17). -/
theorem weakConv_of_tendsto_outerExp_lipschitz {D : Type*} [PseudoMetricSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {L : Measure D}
    [IsProbabilityMeasure L]
    (h : ∀ f : D →ᵇ ℝ, (∃ K, LipschitzWith K f) → (∀ x, 0 ≤ f x) →
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L))) :
    WeakConv μ X l L := by
  refine weakConv_of_lipschitz fun f ⟨K, hK⟩ _ c hc => ?_
  set M : ℝ := ‖f‖
  let g : D →ᵇ ℝ := BoundedContinuousFunction.const D M - f
  have hg : ∀ x, g x = M - f x := fun x => rfl
  have hgK : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hg, hg, Real.dist_eq, show M - f x - (M - f y) = -(f x - f y) by ring, abs_neg,
      ← Real.dist_eq]
    exact hK.dist_le_mul x y
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg, sub_nonneg]
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)
  have hlim := h g ⟨K, hgK⟩ hg0
  have hinner : ∀ i, innerExp (μ i) (fun ω => f (X i ω)) =
      M - outerExp (μ i) fun ω => g (X i ω) := fun i => by
    have hb := isBoundedMap_comp g (X i)
    have := outerExp_add_const (μ := μ i) hb (-M)
    rw [innerExp]
    have heq : (fun ω => -f (X i ω)) = fun ω => g (X i ω) + -M := by
      ext ω; rw [hg]; ring
    rw [heq, this]
    ring
  have hint : ∫ x, g x ∂L = M - ∫ x, f x ∂L := by
    simp only [hg]
    rw [integral_sub (integrable_const M) (f.integrable L), integral_const, probReal_univ,
      one_smul]
  have ht : Tendsto (fun i => innerExp (μ i) fun ω => f (X i ω)) l (𝓝 (∫ x, f x ∂L)) := by
    simp only [hinner]
    have := (tendsto_const_nhds (x := M)).sub hlim
    rwa [hint, sub_sub_cancel] at this
  exact (tendsto_order.1 ht).1 c hc

variable {D E : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [BorelSpace (D × E)] {X : ∀ i, Ω i → D}
  {Y : ∀ i, Ω i → E}

/-- **Corollary 1.4.5** (p. 31) with the book's test functions and arbitrary maps: if
`E* f(Xα) g(Yα) → ∫ f(x) g(y) dL(x, y)` for all bounded, nonnegative, Lipschitz `f` and `g`, with
`L` a tight Borel probability measure on `D × E`, then `(Xα, Yα) ⇝ L`. The book assumes `L` only
separable. -/
theorem weakConv_prod_of_tendsto_mul_lipschitz {L : Measure (D × E)} [IsProbabilityMeasure L]
    (hL : ∀ ε : ℝ, 0 < ε → ∃ K : Set (D × E), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (h : ∀ (f : D →ᵇ ℝ) (g : E →ᵇ ℝ), (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
      (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      Tendsto (fun i => outerExp (μ i) fun ω => f (X i ω) * g (Y i ω)) l
        (𝓝 (∫ p, f p.1 * g p.2 ∂L))) :
    WeakConv μ (fun i ω => (X i ω, Y i ω)) l L := by
  have h1D : ∃ K, LipschitzWith K ⇑(1 : D →ᵇ ℝ) :=
    ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp⟩
  have h1E : ∃ K, LipschitzWith K ⇑(1 : E →ᵇ ℝ) :=
    ⟨0, LipschitzWith.of_dist_le_mul fun x y => by simp⟩
  have hX : WeakConv μ X l (L.map Prod.fst) := by
    refine weakConv_of_tendsto_outerExp_lipschitz fun f hf hf0 => ?_
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    simpa using h f 1 hf h1E hf0 fun _ => zero_le_one
  have hY : WeakConv μ Y l (L.map Prod.snd) := by
    refine weakConv_of_tendsto_outerExp_lipschitz fun g hg hg0 => ?_
    rw [integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
    simpa using h 1 g h1D hg (fun _ => zero_le_one) hg0
  have hXt := hX.asymptoticallyTight_of_isTight (isTight_map_of_continuous hL continuous_fst)
  have hYt := hY.asymptoticallyTight_of_isTight (isTight_map_of_continuous hL continuous_snd)
  refine weakConv_of_forall_ultrafilter_eq (asymptoticallyTight_prod_iff.1 ⟨hXt, hYt⟩)
    (AsymptoticallyMeasurable.prod hXt hYt hX.asymptoticallyMeasurable
      hY.asymptoticallyMeasurable)
    fun U hU ν hν _ hc => ?_
  refine ext_of_integral_mul_lipschitz fun f g hf hg hf0 hg0 => ?_
  exact tendsto_nhds_unique (hc (bcfTensor f g)) ((h f g hf hg hf0 hg0).mono_left hU)

end Corollary

end EmpiricalProcess
