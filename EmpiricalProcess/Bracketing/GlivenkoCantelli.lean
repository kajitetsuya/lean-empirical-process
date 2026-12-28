/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Defs
import Mathlib.Probability.StrongLaw

/-!
# The bracketing Glivenko–Cantelli theorem

van der Vaart and Wellner (2023), Theorem 2.4.1 (p. 185): a class `𝓕` of measurable functions
with `N_[](ε, 𝓕, L₁(P)) < ∞` for every `ε > 0` is Glivenko–Cantelli, that is,
`‖ℙₙ − P‖*_𝓕 → 0` almost surely.

The sample is an i.i.d. sequence `Xᵢ` on any probability space `Ω` with law `P = μ ∘ X₀⁻¹`
(pairwise independence suffices, as for the strong law); the book's coordinate projections on
the product space are a special case. The conclusion is stated through a
measurable majorant: there are measurable `Δₙ ≥ ‖ℙₙ − P‖_𝓕` with `Δₙ → 0` almost surely. Since
the measurable cover of `‖ℙₙ − P‖_𝓕` is at most `Δₙ` almost surely, this is the book's outer
almost sure convergence. The proof is the book's: finitely many `ε`-brackets and the strong law
of large numbers for their endpoints.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `L₁(P)` brackets: measurable, integrable endpoints. -/
def L1Admissible (P : Measure 𝒳) (l u : 𝒳 → ℝ) : Prop :=
  Measurable l ∧ Measurable u ∧ Integrable l P ∧ Integrable u P

/-- Bracket size `‖u − l‖_{P,1}`. -/
noncomputable def l1BracketSize (P : Measure 𝒳) (l u : 𝒳 → ℝ) : ℝ≥0∞ :=
  eLpNorm (u - l) 1 P

/-- `N_[](ε, 𝓕, L₁(P))` (Definition 2.1.6, p. 132). -/
noncomputable def l1BracketingNumber (P : Measure 𝒳) (ε : ℝ≥0∞) (F : Set (𝒳 → ℝ)) : ℕ∞ :=
  bracketingNumber (L1Admissible P) (l1BracketSize P) ε F

/-- The centered empirical mean `(ℙₙ − P) g = n⁻¹ ∑_{i < n} g(Xᵢ) − P g` along a sequence. -/
noncomputable def empDev (P : Measure 𝒳) {Ω : Type*} (X : ℕ → Ω → 𝒳) (n : ℕ) (g : 𝒳 → ℝ)
    (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω) - ∫ z, g z ∂P

/-- One bracket controls the deviation: if `l ≤ f ≤ u` and `P(u − l) ≤ ε`, then
`|(ℙₙ − P) f| ≤ |(ℙₙ − P) u| + |(ℙₙ − P) l| + ε`. -/
theorem abs_empDev_le_of_bracket {P : Measure 𝒳} {Ω : Type*} (X : ℕ → Ω → 𝒳) (n : ℕ)
    {f l u : 𝒳 → ℝ} (hf : Integrable f P) (hl : Integrable l P) (hu : Integrable u P)
    (hlf : l ≤ f) (hfu : f ≤ u) {ε : ℝ} (hε : ∫ z, (u z - l z) ∂P ≤ ε) (ω : Ω) :
    |empDev P X n f ω| ≤ |empDev P X n u ω| + |empDev P X n l ω| + ε := by
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hsu : (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, u (X i ω) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hfu _) hn
  have hsl : (n : ℝ)⁻¹ * ∑ i ∈ range n, l (X i ω) ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hlf _) hn
  have hiu : ∫ z, u z ∂P - ∫ z, f z ∂P ≤ ε := by
    rw [← integral_sub hu hf]
    refine le_trans (integral_mono (hu.sub hf) (hu.sub hl) fun z => ?_) hε
    have := hlf z; simp only [Pi.sub_apply]; linarith
  have hil : ∫ z, f z ∂P - ∫ z, l z ∂P ≤ ε := by
    rw [← integral_sub hf hl]
    refine le_trans (integral_mono (hf.sub hl) (hu.sub hl) fun z => ?_) hε
    have := hfu z; simp only [Pi.sub_apply]; linarith
  have h1 := le_abs_self (empDev P X n u ω)
  have h2 := neg_abs_le (empDev P X n l ω)
  have h3 := abs_nonneg (empDev P X n u ω)
  have h4 := abs_nonneg (empDev P X n l ω)
  simp only [empDev] at *
  rw [abs_le]
  constructor <;> linarith

/-- The `L₁` bracket size bounds the integral of the width. -/
theorem integral_sub_le_of_l1BracketSize_lt {P : Measure 𝒳} {l u : 𝒳 → ℝ}
    (hl : Integrable l P) (hu : Integrable u P) {ε : ℝ} (hε : 0 ≤ ε)
    (h : l1BracketSize P l u < ENNReal.ofReal ε) : ∫ z, (u z - l z) ∂P ≤ ε := by
  have hi : Integrable (u - l) P := hu.sub hl
  calc ∫ z, (u z - l z) ∂P ≤ ∫ z, ‖(u - l) z‖ ∂P :=
        integral_mono hi hi.norm fun z => by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ = (eLpNorm (u - l) 1 P).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm]
        exact hi.aestronglyMeasurable
    _ ≤ ε := by
        rw [← ENNReal.toReal_ofReal hε]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h.le

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_empDev (P : Measure 𝒳) {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (n : ℕ) {g : 𝒳 → ℝ} (hg : Measurable g) : Measurable (empDev P X n g) :=
  (measurable_const.mul (Finset.measurable_sum _ fun i _ => hg.comp (hX i))).sub_const _

/-- **The strong law of large numbers** for one function of a pairwise independent, identically
distributed sequence: `(ℙₙ − P) g → 0` almost surely for `g ∈ L₁(P)`. -/
theorem ae_tendsto_empDev {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {g : 𝒳 → ℝ} (hgm : Measurable g)
    (hg : Integrable g (μ.map (X 0))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empDev (μ.map (X 0)) X n g ω) atTop (𝓝 0) := by
  have hY0 : Integrable (g ∘ X 0) μ :=
    (integrable_map_measure hgm.aestronglyMeasurable (hX 0).aemeasurable).1 hg
  have hindY : Pairwise fun i j => IndepFun (g ∘ X i) (g ∘ X j) μ := fun i j hij =>
    (hind hij).comp hgm hgm
  have hidY : ∀ i, IdentDistrib (g ∘ X i) (g ∘ X 0) μ μ := fun i => (hid i).comp hgm
  filter_upwards [strong_law_ae (fun i => g ∘ X i) hY0 hindY hidY] with ω hω
  have hE : μ[g ∘ X 0] = ∫ z, g z ∂(μ.map (X 0)) :=
    (integral_map (hX 0).aemeasurable hgm.aestronglyMeasurable).symm
  rw [hE] at hω
  have := hω.sub_const (∫ z, g z ∂(μ.map (X 0)))
  simpa only [empDev, sub_self, smul_eq_mul, Function.comp] using this

/-- **The bracketing Glivenko–Cantelli theorem** (Theorem 2.4.1, p. 185), with a measurable
majorant: if every member of `𝓕` is measurable and `N_[](ε, 𝓕, L₁(P)) < ∞` for every `ε > 0`,
`P = μ ∘ X₀⁻¹`, then there are measurable `Δₙ ≥ ‖ℙₙ − P‖_𝓕` with `Δₙ → 0` almost surely, so
`‖ℙₙ − P‖*_𝓕 → 0` almost surely. -/
theorem exists_measurable_majorant_tendsto_of_l1Bracketing (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber (μ.map (X 0)) (ENNReal.ofReal ε) F ≠ ⊤) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev (μ.map (X 0)) X n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hPdef
  set e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hedef
  have he : ∀ m, 0 < e m := fun m => by positivity
  choose b hb using fun m => exists_cover_of_bracketingNumber_ne_top (hN (e m) (he m))
  set D : ℕ → ℕ → Ω → ℝ := fun n m ω =>
    ∑ i, (|empDev P X n (b m i).2 ω| + |empDev P X n (b m i).1 ω|) with hDdef
  have hDm : ∀ n m, Measurable (D n m) := fun n m =>
    Finset.measurable_sum _ fun i _ =>
      (continuous_abs.measurable.comp (measurable_empDev P hX n ((hb m).1 i).1.2.1)).add
        (continuous_abs.measurable.comp (measurable_empDev P hX n ((hb m).1 i).1.1))
  refine ⟨fun n ω => ⨅ m, ENNReal.ofReal (D n m ω + e m), fun n => ?_, fun n ω => ?_, ?_⟩
  · exact Measurable.iInf fun m => ENNReal.measurable_ofReal.comp ((hDm n m).add_const _)
  · refine iSup₂_le fun f hf => le_iInf fun m => ?_
    obtain ⟨i, hli, hui⟩ := (hb m).2 f hf
    obtain ⟨⟨hlm, hum, hlI, huI⟩, -, hsz⟩ := (hb m).1 i
    have hfI : Integrable f P := by
      refine ((hlI.abs).add (huI.abs)).mono' (hFm f hf).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      have h1 := hli z; have h2 := hui z
      show ‖f z‖ ≤ |(b m i).1 z| + |(b m i).2 z|
      rw [Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [neg_abs_le ((b m i).1 z), le_abs_self ((b m i).2 z),
          abs_nonneg ((b m i).1 z), abs_nonneg ((b m i).2 z)]
    have hbd := abs_empDev_le_of_bracket X n hfI hlI huI hli hui
      (integral_sub_le_of_l1BracketSize_lt hlI huI (he m).le hsz) ω
    refine ENNReal.ofReal_le_ofReal (hbd.trans (add_le_add ?_ le_rfl))
    exact Finset.single_le_sum (f := fun i => |empDev P X n (b m i).2 ω| +
      |empDev P X n (b m i).1 ω|) (fun j _ => by positivity) (Finset.mem_univ i)
  · have hall : ∀ᵐ ω ∂μ, ∀ m, ∀ i,
        Tendsto (fun n => empDev P X n (b m i).2 ω) atTop (𝓝 0) ∧
          Tendsto (fun n => empDev P X n (b m i).1 ω) atTop (𝓝 0) := by
      refine ae_all_iff.2 fun m => ae_all_iff.2 fun i => ?_
      obtain ⟨⟨hlm, hum, hlI, huI⟩, -, -⟩ := (hb m).1 i
      exact (ae_tendsto_empDev hX hind hid hum huI).and (ae_tendsto_empDev hX hind hid hlm hlI)
    filter_upwards [hall] with ω hω
    have hD : ∀ m, Tendsto (fun n => D n m ω) atTop (𝓝 0) := by
      intro m
      have := tendsto_finsetSum (Finset.univ : Finset (Fin _)) fun i _ =>
        ((hω m i).1.abs).add ((hω m i).2.abs)
      simpa using this
    refine ENNReal.tendsto_nhds_zero.2 fun c hc => ?_
    by_cases hct : c = ⊤
    · exact Eventually.of_forall fun n => hct ▸ le_top
    have hcr : 0 < c.toReal / 2 := by
      have := ENNReal.toReal_pos hc.ne' hct; positivity
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hcr
    filter_upwards [(tendsto_order.1 (hD m)).2 (e m) (he m)] with n hn
    refine (iInf_le _ m).trans ?_
    calc ENNReal.ofReal (D n m ω + e m) ≤ ENNReal.ofReal (c.toReal) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : e m < c.toReal / 2 := hm
          linarith
      _ = c := ENNReal.ofReal_toReal hct

/-- **The bracketing Glivenko–Cantelli theorem** (Theorem 2.4.1, p. 185), pointwise form:
outside a null set, `‖ℙₙ − P‖_𝓕 → 0`. This is weaker than outer almost sure convergence, which
is `exists_measurable_majorant_tendsto_of_l1Bracketing`. -/
theorem ae_tendsto_sup_empDev_of_l1Bracketing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    (hN : ∀ ε : ℝ, 0 < ε → l1BracketingNumber (μ.map (X 0)) (ENNReal.ofReal ε) F ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ⨆ f ∈ F, ENNReal.ofReal |empDev (μ.map (X 0)) X n f ω|) atTop
      (𝓝 0) := by
  obtain ⟨Δ, -, hle, hΔ⟩ := exists_measurable_majorant_tendsto_of_l1Bracketing μ X hX hind hid
    hFm hN
  filter_upwards [hΔ] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω (fun _ => zero_le)
    fun n => hle n ω

end EmpiricalProcess
