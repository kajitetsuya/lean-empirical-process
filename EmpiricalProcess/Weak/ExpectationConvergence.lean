/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.WeakConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of expectations of unbounded functions (Examples 1.10.10–1.10.11)

van der Vaart and Wellner (2023), Examples 1.10.10 and 1.10.11 (p. 62).

## Main declarations

* `WeakConv.tendsto_integral_of_ae_continuousAt`: `E h(Xα) → ∫ h dL` for bounded measurable `h`
  continuous `L`-almost everywhere (Theorem 1.3.6 with a truncation), for measurable maps.
* `WeakConv.tendsto_integral_of_abs_le`: **Example 1.10.10**: if `Xα ⇝ L`, `|f| ≤ g`, and
  `E g(Xα) → ∫ g dL < ∞`, then `E f(Xα) → ∫ f dL`; here `f`, `g` need only be measurable and
  continuous `L`-almost everywhere.
* `tendsto_integral_withDensity`: **Example 1.10.11**: if `Lα ⇝ L` and `∫ g dLα → ∫ g dL < ∞`
  for a nonnegative `g` continuous `L`-almost everywhere ("a closer look"), then the measures
  `Mα = g dLα` converge weakly to `M = g dL`, in the sense `∫ h dMα → ∫ h dM` for bounded
  continuous `h` (the `Mα` are finite measures, not probability measures).

## Deviations

* The maps `Xα` are Borel measurable and expectations are integrals; the book allows arbitrary
  maps and outer expectations `E*`. Index sets are arbitrary filters (the book: sequences).
* The book's proof goes through almost sure representations and uniform integrability; here a
  truncation argument is used: `|f − f_M| ≤ g − g ∧ M` for `f_M = (f ∧ M) ∨ (−M)`.
* `f` and `g` need only be continuous `L`-almost everywhere (the book: continuous); this is the
  remark at the end of Example 1.10.11, extended to Example 1.10.10.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The truncation `y ↦ (y ∧ C) ∨ (−C)` as a bounded continuous function on `ℝ`. -/
noncomputable def clampBCF (C : ℝ) (hC : 0 ≤ C) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y => max (min y C) (-C))
    ((continuous_id.min continuous_const).max continuous_const) C fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · exact le_max_right _ _
      · exact max_le (min_le_right _ _) (by linarith)

theorem clampBCF_apply {C : ℝ} (hC : 0 ≤ C) (y : ℝ) : clampBCF C hC y = max (min y C) (-C) :=
  rfl

theorem clampBCF_of_abs_le {C : ℝ} (hC : 0 ≤ C) {y : ℝ} (hy : |y| ≤ C) : clampBCF C hC y = y := by
  rw [clampBCF_apply, min_eq_left (abs_le.1 hy).2, max_eq_left (abs_le.1 hy).1]

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
  {X : ∀ i, Ω i → D} {L : Measure D} [IsProbabilityMeasure L]

/-- For measurable maps, `Xα ⇝ L` gives `E h(Xα) → ∫ h dL` for every bounded measurable `h`
continuous `L`-almost everywhere (Theorem 1.3.6, p. 19, applied to `h`, then a bounded
continuous truncation). -/
theorem WeakConv.tendsto_integral_of_ae_continuousAt (hw : WeakConv μ X l L)
    (hX : ∀ i, Measurable (X i)) {h : D → ℝ} (hm : Measurable h)
    (hc : ∀ᵐ x ∂L, ContinuousAt h x) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    Tendsto (fun i => ∫ ω, h (X i ω) ∂μ i) l (𝓝 (∫ x, h x ∂L)) := by
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ x, |h x| ≤ max C 0 := fun x => (hC x).trans (le_max_left _ _)
  have hw' := hw.map_of_ae_continuousAt hc hm.aemeasurable (clampBCF (max C 0) hC0)
  rw [integral_map hm.aemeasurable (clampBCF (max C 0) hC0).continuous.aestronglyMeasurable]
    at hw'
  simp only [clampBCF_of_abs_le hC0 (hC' _)] at hw'
  refine hw'.congr fun i => ?_
  exact outerExp_eq_integral ⟨max C 0, fun ω => hC' _⟩ (hm.comp (hX i))

/-- The truncation inequality: `|f − ((f ∧ M) ∨ (−M))| ≤ g − g ∧ M` when `|f| ≤ g`. -/
theorem abs_sub_clamp_le_sub_min {a b M : ℝ} (hab : |a| ≤ b) (hM : 0 ≤ M) :
    |a - max (min a M) (-M)| ≤ b - min b M := by
  rcases le_total a M with h1 | h1
  · rcases le_total (-M) a with h2 | h2
    · rw [min_eq_left h1, max_eq_left h2, sub_self, abs_zero]
      exact sub_nonneg.2 (min_le_left _ _)
    · rw [min_eq_left h1, max_eq_right h2]
      have : b ≥ -a := (neg_le_abs a).trans hab
      rw [abs_of_nonpos (by linarith)]
      rcases le_total b M with h3 | h3
      · rw [min_eq_left h3]; linarith
      · rw [min_eq_right h3]; linarith
  · rw [min_eq_right h1, max_eq_left (by linarith : -M ≤ M)]
    have : b ≥ a := (le_abs_self a).trans hab
    rw [abs_of_nonneg (by linarith), min_eq_right (by linarith : M ≤ b)]
    linarith

/-- **Example 1.10.10** (p. 62), for measurable maps: if `Xα ⇝ L`, `f, g : D → ℝ` are measurable,
continuous `L`-almost everywhere, `|f| ≤ g`, and `E g(Xα) → ∫ g dL < ∞`, then
`E f(Xα) → ∫ f dL`. The expectations of `g` are `[0, ∞]`-valued, so the hypothesis is
meaningful whether or not `g(Xα)` is integrable; integrability of `g(Xα)` holds eventually. -/
theorem WeakConv.tendsto_integral_of_abs_le (hw : WeakConv μ X l L)
    (hX : ∀ i, Measurable (X i)) {f g : D → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hfc : ∀ᵐ x ∂L, ContinuousAt f x) (hgc : ∀ᵐ x ∂L, ContinuousAt g x)
    (hfg : ∀ x, |f x| ≤ g x)
    (hg : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (g (X i ω)) ∂μ i) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hgL : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ∞) :
    Tendsto (fun i => ∫ ω, f (X i ω) ∂μ i) l (𝓝 (∫ x, f x ∂L)) := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => (abs_nonneg _).trans (hfg x)
  have hgLi : Integrable g L := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg0)]
    exact hgL.lt_top
  -- eventually `g(Xα)` is integrable
  have hev : ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (g (X i ω)) ∂μ i ≠ ∞ :=
    (hg.eventually (gt_mem_nhds hgL.lt_top)).mono fun _ h => h.ne
  have hgi : ∀ᶠ i in l, Integrable (fun ω => g (X i ω)) (μ i) := by
    filter_upwards [hev] with i hi
    refine ⟨(hgm.comp (hX i)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => hg0 _)]
    exact hi.lt_top
  -- the expectations of `g` in `ℝ`
  have hgR : Tendsto (fun i => ∫ ω, g (X i ω) ∂μ i) l (𝓝 (∫ x, g x ∂L)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgm.aestronglyMeasurable]
    refine ((ENNReal.tendsto_toReal hgL).comp hg).congr' ?_
    filter_upwards [hev] with i hi
    rw [Function.comp_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => hg0 _) (hgm.comp (hX i)).aestronglyMeasurable]
  -- truncations
  set gM : ℕ → D → ℝ := fun M x => min (g x) M with hgMdef
  set fM : ℕ → D → ℝ := fun M x => max (min (f x) M) (-(M : ℝ)) with hfMdef
  have hgMm : ∀ M, Measurable (gM M) := fun M => hgm.min measurable_const
  have hfMm : ∀ M, Measurable (fM M) := fun M => (hfm.min measurable_const).max measurable_const
  have hgMb : ∀ M x, |gM M x| ≤ M := fun M x => by
    rw [abs_le]; exact ⟨by linarith [le_min (hg0 x) (Nat.cast_nonneg M : (0 : ℝ) ≤ M),
      (Nat.cast_nonneg M : (0 : ℝ) ≤ M)], min_le_right _ _⟩
  have hfMb : ∀ M x, |fM M x| ≤ M := fun M x => by
    rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith [(Nat.cast_nonneg M :
      (0 : ℝ) ≤ M)])⟩
  have hgMc : ∀ M, ∀ᵐ x ∂L, ContinuousAt (gM M) x := fun M => by
    filter_upwards [hgc] with x hx using hx.min continuousAt_const
  have hfMc : ∀ M, ∀ᵐ x ∂L, ContinuousAt (fM M) x := fun M => by
    filter_upwards [hfc] with x hx using (hx.min continuousAt_const).max continuousAt_const
  have hdiff : ∀ M x, |f x - fM M x| ≤ g x - gM M x := fun M x =>
    abs_sub_clamp_le_sub_min (hfg x) (Nat.cast_nonneg M)
  -- the tail `∫ (g − g ∧ M) dL → 0`
  have htail : Tendsto (fun M : ℕ => ∫ x, (g x - gM M x) ∂L) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := L) (F := fun M x => g x - gM M x)
      (f := fun _ => (0 : ℝ)) g (fun M => (hgm.sub (hgMm M)).aestronglyMeasurable) hgLi
      (fun M => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        linarith [le_min (hg0 x) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈g x⌉₊] with M hM
        show 0 = g x - min (g x) M
        rw [min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM)), sub_self])
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (htail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  have hfi : Integrable f L := hgLi.mono' hfm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfg x)
  have hfMi : ∀ ν : Measure D, IsFiniteMeasure ν → Integrable (fM M) ν := fun ν _ =>
    Integrable.of_bound (hfMm M).aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfMb M x)
  have hgMi : ∀ ν : Measure D, IsFiniteMeasure ν → Integrable (gM M) ν := fun ν _ =>
    Integrable.of_bound (hgMm M).aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgMb M x)
  have h1 := hw.tendsto_integral_of_ae_continuousAt hX (hfMm M) (hfMc M) (hfMb M)
  have h2 := hw.tendsto_integral_of_ae_continuousAt hX (hgMm M) (hgMc M) (hgMb M)
  have h3 := hgR.sub h2
  filter_upwards [hgi, Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity),
    Metric.tendsto_nhds.1 h3 (ε / 4) (by positivity)] with i hgii hi1 hi3
  -- integrability along `Xα`
  have hfXi : Integrable (fun ω => f (X i ω)) (μ i) := hgii.mono'
    (hfm.comp (hX i)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfg _)
  have hfMXi : Integrable (fun ω => fM M (X i ω)) (μ i) := Integrable.of_bound
    ((hfMm M).comp (hX i)).aestronglyMeasurable M
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfMb M _)
  have hgMXi : Integrable (fun ω => gM M (X i ω)) (μ i) := Integrable.of_bound
    ((hgMm M).comp (hX i)).aestronglyMeasurable M
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgMb M _)
  -- the three terms
  have e1 : |∫ ω, f (X i ω) ∂μ i - ∫ ω, fM M (X i ω) ∂μ i| ≤
      ∫ ω, g (X i ω) ∂μ i - ∫ ω, gM M (X i ω) ∂μ i := by
    rw [← integral_sub hfXi hfMXi, ← integral_sub hgii hgMXi]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hfXi.sub hfMXi).abs
      (hgii.sub hgMXi) fun ω => hdiff M _)
  have e3 : |∫ x, fM M x ∂L - ∫ x, f x ∂L| ≤ ∫ x, (g x - gM M x) ∂L := by
    rw [← integral_sub (hfMi L inferInstance) hfi]
    calc |∫ x, (fM M x - f x) ∂L| ≤ ∫ x, |fM M x - f x| ∂L := abs_integral_le_integral_abs
      _ ≤ ∫ x, (g x - gM M x) ∂L := integral_mono ((hfMi L inferInstance).sub hfi).abs
          (hgLi.sub (hgMi L inferInstance)) fun x => by rw [abs_sub_comm]; exact hdiff M x
  have e2 : ∫ x, (g x - gM M x) ∂L = ∫ x, g x ∂L - ∫ x, gM M x ∂L :=
    integral_sub hgLi (hgMi L inferInstance)
  rw [Real.dist_eq] at hi1 hi3 ⊢
  rw [e2] at hM e3
  have hM' : ∫ x, g x ∂L - ∫ x, gM M x ∂L < ε / 4 := hM
  have hi3' := (abs_lt.1 hi3).2
  calc |∫ ω, f (X i ω) ∂μ i - ∫ x, f x ∂L|
      ≤ |∫ ω, f (X i ω) ∂μ i - ∫ ω, fM M (X i ω) ∂μ i| +
        |∫ ω, fM M (X i ω) ∂μ i - ∫ x, fM M x ∂L| + |∫ x, fM M x ∂L - ∫ x, f x ∂L| := by
        have := abs_add_three (∫ ω, f (X i ω) ∂μ i - ∫ ω, fM M (X i ω) ∂μ i)
          (∫ ω, fM M (X i ω) ∂μ i - ∫ x, fM M x ∂L) (∫ x, fM M x ∂L - ∫ x, f x ∂L)
        ring_nf at this ⊢
        linarith
    _ < ε := by linarith

/-- **Example 1.10.11** (p. 62): let `Lα ⇝ L` (`∫ h dLα → ∫ h dL` for bounded continuous `h`) and
let `g ≥ 0` be measurable and continuous `L`-almost everywhere ("a closer look reveals that `g`
need be continuous almost everywhere under the limit `L` only") with `∫ g dLα → ∫ g dL < ∞`.
Then `Mα(B) = ∫_B g dLα` converges weakly to `M(B) = ∫_B g dL`: `∫ h dMα → ∫ h dM` for every
bounded continuous `h`. (The book's `g` is continuous and positive.) -/
theorem tendsto_integral_withDensity {ν : ι → Measure D} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ h : D →ᵇ ℝ, Tendsto (fun i => ∫ x, h x ∂ν i) l (𝓝 (∫ x, h x ∂L)))
    {g : D → ℝ} (hgm : Measurable g) (hgc : ∀ᵐ x ∂L, ContinuousAt g x) (hg0 : ∀ x, 0 ≤ g x)
    (hg : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (g x) ∂ν i) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂L)))
    (hgL : ∫⁻ x, ENNReal.ofReal (g x) ∂L ≠ ∞) (h : D →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, h x ∂(ν i).withDensity fun x => ENNReal.ofReal (g x)) l
      (𝓝 (∫ x, h x ∂L.withDensity fun x => ENNReal.ofReal (g x))) := by
  have hw : WeakConv (Ω := fun _ => D) ν (fun _ => id) l L := fun k => (hν k).congr fun i =>
    (outerExp_eq_integral (isBoundedMap_comp k id) k.continuous.measurable).symm
  have hwd : ∀ ρ : Measure D, ∫ x, h x ∂ρ.withDensity (fun x => ENNReal.ofReal (g x)) =
      ∫ x, g x * h x ∂ρ := fun ρ => by
    rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 _)]
  simp only [hwd]
  set c : ℝ := ‖h‖ + 1
  have hc0 : 0 ≤ c := by positivity
  refine hw.tendsto_integral_of_abs_le (fun _ => measurable_id) (f := fun x => g x * h x)
    (g := fun x => c * g x) (hgm.mul h.continuous.measurable) (hgm.const_mul c)
    (by filter_upwards [hgc] with x hx using hx.mul h.continuous.continuousAt)
    (by filter_upwards [hgc] with x hx using continuousAt_const.mul hx)
    (fun x => by
      rw [abs_mul, abs_of_nonneg (hg0 x), mul_comm]
      exact mul_le_mul_of_nonneg_right ((by rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm x
        : |h x| ≤ ‖h‖).trans (by linarith)) (hg0 x)) ?_ ?_
  · simp only [id, ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul _ hgm.ennreal_ofReal]
    simp_rw [lintegral_const_mul _ hgm.ennreal_ofReal]
    exact ENNReal.Tendsto.const_mul hg (Or.inr ENNReal.ofReal_ne_top)
  · simp only [ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul _ hgm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgL

/-- Non-vacuity of `WeakConv.tendsto_integral_of_abs_le`: a constant sequence of laws with the
unbounded `f = g = |x|` (the identity map under `δ₀`). -/
example : Tendsto (fun _ : ℕ => ∫ x, |x| ∂(Measure.dirac (0 : ℝ))) atTop
    (𝓝 (∫ x, |x| ∂(Measure.dirac (0 : ℝ)))) :=
  WeakConv.tendsto_integral_of_abs_le (Ω := fun _ => ℝ) (μ := fun _ => Measure.dirac 0)
    (X := fun _ => id) (fun k => tendsto_const_nhds.congr fun _ => by
      rw [outerExp_eq_integral (isBoundedMap_comp k id) k.continuous.measurable]; rfl)
    (fun _ => measurable_id) continuous_abs.measurable continuous_abs.measurable
    (Eventually.of_forall fun x => continuous_abs.continuousAt)
    (Eventually.of_forall fun x => continuous_abs.continuousAt) (fun x => (abs_abs x).le)
    tendsto_const_nhds (by simp)

/-- Non-vacuity of `tendsto_integral_withDensity`: a constant sequence `Lα = L` and the weight
`g = 1 + |x|`, unbounded and continuous. -/
example (h : ℝ →ᵇ ℝ) : Tendsto (fun _ : ℕ => ∫ x, h x ∂(Measure.dirac (0 : ℝ)).withDensity
      fun x => ENNReal.ofReal (1 + |x|)) atTop
    (𝓝 (∫ x, h x ∂(Measure.dirac (0 : ℝ)).withDensity fun x => ENNReal.ofReal (1 + |x|))) :=
  tendsto_integral_withDensity (ν := fun _ => Measure.dirac 0) (fun _ => tendsto_const_nhds)
    (measurable_const.add continuous_abs.measurable)
    (Eventually.of_forall fun _ => (continuous_const.add continuous_abs).continuousAt)
    (fun x => add_nonneg zero_le_one (abs_nonneg x)) tendsto_const_nhds
    (by rw [lintegral_dirac]; exact ENNReal.ofReal_ne_top) h

end EmpiricalProcess
