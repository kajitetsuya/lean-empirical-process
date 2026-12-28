/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.DirectionalDelta.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Local gradient envelopes on true function Lp balls

Problem 3.13.5 of van der Vaart and Wellner (2023), p. 584, allows a gradient
envelope on a FUNCTION Lp neighborhood. For each fixed profile the derivative
bound may hold on its own full-measure set. Countably many rational interpolation
parameters, followed by C1 continuity, give a common segment bound for a fixed pair.
No uncountable intersection of exceptional sets, pointwise value-space ball or
global polynomial growth assumption is used. These are scalar drift bounds, not
uniform differentiability over a class of theta functions.
-/

namespace EmpiricalProcess.RandomEmpiricalLocalGradient

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A separate AE gradient bound for EVERY profile in a true Lp ball yields the
pointwise mean-value bound for a fixed pair. Only rational segment profiles share an
AE event; continuity of the derivative then supplies all real segment parameters.
This is the local-envelope step in scalar Problem 3.13.5, printed p. 584. -/
theorem ae_comp_sub_le_of_localGradient {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ a b : Lp V p P} {ρ : ℝ} {G : X → ℝ}
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x)
    (ha : a ∈ ball η₀ ρ) (hb : b ∈ ball η₀ ρ) :
    ∀ᵐ x ∂P, |θ (a x) - θ (b x)| ≤ G x * ‖a x - b x‖ := by
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc (s : ℝ) : c s ∈ Icc (0 : ℝ) 1 := by
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  let η : ℚ → Lp V p P := fun r => AffineMap.lineMap a b (c r)
  have hηmem (r : ℚ) : η r ∈ ball η₀ ρ :=
    (convex_ball η₀ ρ).lineMap_mem ha hb (hc r)
  have hηco (r : ℚ) : (fun x => η r x) =ᵐ[P]
      (fun x => (1 - c r) • a x + c r • b x) := by
    simp only [η, AffineMap.lineMap_apply_module]
    filter_upwards [Lp.coeFn_add ((1 - c r) • a) (c r • b),
      Lp.coeFn_smul (1 - c r) a, Lp.coeFn_smul (c r) b] with x hx hxa hxb
    simpa only [Pi.add_apply, Pi.smul_apply, hxa, hxb] using hx
  have hrat (r : ℚ) : ∀ᵐ x ∂P,
      ‖Dθ ((1 - c r) • a x + c r • b x)‖ ≤ G x := by
    filter_upwards [henv (η r) (hηmem r), hηco r] with x hx he
    rw [he] at hx
    exact hx
  have hcount : ∀ᵐ x ∂P, ∀ r : ℚ,
      ‖Dθ ((1 - c r) • a x + c r • b x)‖ ≤ G x := ae_all_iff.2 hrat
  filter_upwards [hcount] with x hx
  let v : ℝ → V := fun s => (1 - c s) • a x + c s • b x
  have hvc : Continuous v :=
    ((continuous_const.sub hcc).smul continuous_const).add (hcc.smul continuous_const)
  have hclosed : IsClosed {s : ℝ | ‖Dθ (v s)‖ ≤ G x} :=
    isClosed_le (hDc.comp hvc).norm continuous_const
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | ‖Dθ (v s)‖ ≤ G x} := by
    rintro _ ⟨r, rfl⟩
    exact hx r
  have hall (s : ℝ) : ‖Dθ (v s)‖ ≤ G x :=
    hclosed.closure_subset_iff.2 hsub ((Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)) s)
  have hsegment : ∀ z ∈ segment ℝ (a x) (b x), ‖Dθ z‖ ≤ G x := by
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hcs : c s = s := by
      simp only [c, min_eq_right hs.2, max_eq_right hs.1]
    simpa only [v, hcs, AffineMap.lineMap_apply_module] using hall s
  have hm := (convex_segment (𝕜 := ℝ) (a x) (b x)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) hsegment
    (right_mem_segment ℝ (a x) (b x)) (left_mem_segment ℝ (a x) (b x))
  simpa only [Real.norm_eq_abs] using hm

/-- Holder turns the derived true-Lp-ball segment estimate into a proper scalar
difference and its quantitative L1 seminorm bound. The conjugate-exponent API includes
p=infinity,q=1; no finite real exponent is substituted for infinity. -/
theorem integrable_comp_sub_of_localGradient [IsFiniteMeasure P]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ a b : Lp V p P} {ρ : ℝ} {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x)
    (ha : a ∈ ball η₀ ρ) (hb : b ∈ ball η₀ ρ) :
    Integrable (fun x => θ (a x) - θ (b x)) P ∧
      eLpNorm (fun x => θ (a x) - θ (b x)) 1 P ≤ eLpNorm G q P * ‖a - b‖ₑ := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun v => (hd v).continuousAt
  have hfm : AEStronglyMeasurable (fun x => θ (a x) - θ (b x)) P :=
    (hθc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)).sub
      (hθc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable b))
  have hdif : MemLp (fun x => a x - b x) p P := (Lp.memLp a).sub (Lp.memLp b)
  have hprod : MemLp (fun x => G x * ‖a x - b x‖) 1 P := hG.mul hdif.norm
  have hbound := ae_comp_sub_le_of_localGradient hd hDc henv ha hb
  have hbound' : ∀ᵐ x ∂P, ‖θ (a x) - θ (b x)‖ ≤ G x * ‖a x - b x‖ := by
    simpa only [Real.norm_eq_abs] using hbound
  have hi : Integrable (fun x => θ (a x) - θ (b x)) P :=
    (memLp_one_iff_integrable.1 hprod).mono' hfm hbound'
  refine ⟨hi, ?_⟩
  have hmono := eLpNorm_mono_ae_real hfm hbound' (p := 1)
  have hholder := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1)
    hG.aestronglyMeasurable hdif.norm.aestronglyMeasurable
  have he : eLpNorm (fun x => a x - b x) p P = ‖a - b‖ₑ := by
    rw [Lp.eNorm_def]
    exact (eLpNorm_congr_ae (Lp.coeFn_sub a b)).symm
  refine hmono.trans ?_
  simpa only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm _ hdif.aestronglyMeasurable, he]
    using! hholder

/-- The derived segment/Holder estimate gives the actual scalar local Lipschitz bound,
with proper integrability established before applying the integral norm inequality. -/
theorem norm_integral_comp_sub_le_of_localGradient [IsFiniteMeasure P]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ a b : Lp V p P} {ρ : ℝ} {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x)
    (ha : a ∈ ball η₀ ρ) (hb : b ∈ ball η₀ ρ) :
    ‖∫ x, θ (a x) - θ (b x) ∂P‖ ≤ (eLpNorm G q P).toReal * ‖a - b‖ := by
  obtain ⟨hi, hsem⟩ := integrable_comp_sub_of_localGradient hd hDc hG henv ha hb
  have hbase : ‖∫ x, θ (a x) - θ (b x) ∂P‖ₑ ≤
      eLpNorm (fun x => θ (a x) - θ (b x)) 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm _
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hG.eLpNorm_ne_top eNorm_ne_top)
    (hbase.trans hsem)
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using hr

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] in
private theorem integral_holder_of_bound [IsFiniteMeasure P]
    {f : X → ℝ} {g : X → V} {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P) (hg : MemLp g p P)
    (hfm : AEStronglyMeasurable f P) (hbound : ∀ᵐ x ∂P, ‖f x‖ ≤ G x * ‖g x‖) :
    Integrable f P ∧ ‖∫ x, f x ∂P‖ ≤
      (eLpNorm G q P).toReal * (eLpNorm g p P).toReal := by
  have hprod : MemLp (fun x => G x * ‖g x‖) 1 P := hG.mul hg.norm
  have hi : Integrable f P := (memLp_one_iff_integrable.1 hprod).mono' hfm hbound
  have hmono := eLpNorm_mono_ae_real hfm hbound (p := 1)
  have hhold := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1)
    hG.aestronglyMeasurable hg.norm.aestronglyMeasurable
  have hsem : eLpNorm f 1 P ≤ eLpNorm G q P * eLpNorm g p P := by
    refine hmono.trans ?_
    simpa only [Pi.smul_apply, smul_eq_mul, eLpNorm_norm _ hg.aestronglyMeasurable]
      using! hhold
  have hbase : ‖∫ x, f x ∂P‖ₑ ≤ eLpNorm f 1 P := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm]
    exact eNorm_integral_le_lintegral_eNorm _
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hG.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (hbase.trans hsem)
  exact ⟨hi, by simpa only [ENNReal.toReal_mul, toReal_eNorm] using hr⟩

/-- The local gradient premise derives a proper continuous-linear derivative integral
for every Lp tangent, including infinity tangents paired with an L1 envelope. -/
theorem integrable_derivative_of_localGradient [IsFiniteMeasure P]
    {Dθ : V → V →L[ℝ] ℝ} (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) (h : Lp V p P) :
    Integrable (fun x => Dθ (η₀ x) (h x)) P ∧
      ‖∫ x, Dθ (η₀ x) (h x) ∂P‖ ≤ (eLpNorm G q P).toReal * ‖h‖ := by
  have hc : Continuous (fun z : (V →L[ℝ] ℝ) × V => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable (fun x => Dθ (η₀ x) (h x)) P :=
    hc.comp_aestronglyMeasurable
      ((hDc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable η₀)).prodMk
        (Lp.aestronglyMeasurable h))
  have hcenter := henv η₀ (by simpa only [mem_ball, dist_self] using hρ)
  have hb : ∀ᵐ x ∂P, ‖Dθ (η₀ x) (h x)‖ ≤ G x * ‖h x‖ := by
    filter_upwards [hcenter] with x hx
    exact ((Dθ (η₀ x)).le_opNorm (h x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hh := integral_holder_of_bound hG (Lp.memLp h) hm hb
  simpa only [← Lp.norm_def] using hh

/-- The actual scalar derivative operator derived from a local Lq gradient envelope.
The formula is the integral of the pointwise derivative, with properness and its
operator bound proved from the primitive gradient premise. -/
noncomputable def gradientIntegralCLM [IsFiniteMeasure P]
    {Dθ : V → V →L[ℝ] ℝ} (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) :
    Lp V p P →L[ℝ] ℝ := by
  let L : Lp V p P →ₗ[ℝ] ℝ :=
    { toFun := fun h => ∫ x, Dθ (η₀ x) (h x) ∂P
      map_add' := by
        intro a b
        calc (∫ x, Dθ (η₀ x) ((a + b) x) ∂P) =
            ∫ x, Dθ (η₀ x) (a x) + Dθ (η₀ x) (b x) ∂P := by
              apply integral_congr_ae
              filter_upwards [Lp.coeFn_add a b] with x hx
              rw [show (a + b) x = a x + b x from hx, map_add]
          _ = _ := integral_add
            (integrable_derivative_of_localGradient hDc hρ hG henv a).1
            (integrable_derivative_of_localGradient hDc hρ hG henv b).1
      map_smul' := by
        intro c h
        change (∫ x, Dθ (η₀ x) ((c • h) x) ∂P) = c • ∫ x, Dθ (η₀ x) (h x) ∂P
        calc (∫ x, Dθ (η₀ x) ((c • h) x) ∂P) =
            ∫ x, c • Dθ (η₀ x) (h x) ∂P := by
              apply integral_congr_ae
              filter_upwards [Lp.coeFn_smul c h] with x hx
              rw [show (c • h) x = c • h x from hx, map_smul]
          _ = _ := integral_smul c _ }
  exact L.mkContinuous (eLpNorm G q P).toReal fun h =>
    (integrable_derivative_of_localGradient hDc hρ hG henv h).2

/-- The constructed continuous-linear map has the actual derivative-integral formula. -/
@[simp]
theorem gradientIntegralCLM_apply [IsFiniteMeasure P]
    {Dθ : V → V →L[ℝ] ℝ} (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) (h : Lp V p P) :
    gradientIntegralCLM hDc hρ hG henv h = ∫ x, Dθ (η₀ x) (h x) ∂P := rfl

omit [Fact (1 ≤ p)] in
/-- The scalar increment integral, properly integrable on the stated local ball.
Outside that ball this definition uses Lean's totalized integral; no global
integrability assertion is made. -/
noncomputable def localIncrement (θ : V → ℝ) (η₀ η : Lp V p P) : ℝ :=
  ∫ x, θ (η x) - θ (η₀ x) ∂P

omit [Fact (1 ≤ p)] in
private theorem coeFn_add_smul (η₀ h : Lp V p P) (t : ℝ) :
    (fun x => (η₀ + t • h) x) =ᵐ[P] (fun x => η₀ x + t • h x) := by
  filter_upwards [Lp.coeFn_add η₀ (t • h), Lp.coeFn_smul t h] with x hx he
  simpa only [Pi.add_apply, Pi.smul_apply, he] using hx

private theorem tendsto_localIncrement_fixed_direction [IsFiniteMeasure P]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x)
    (h : Lp V p P) {t : ℕ → ℝ} (ht : ∀ n, t n ≠ 0)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => localIncrement θ η₀ (η₀ + t n • h) / t n) atTop
      (𝓝 (∫ x, Dθ (η₀ x) (h x) ∂P)) := by
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun v => (hd v).continuousAt
  let f : ℕ → X → ℝ := fun n x => (θ (η₀ x + t n • h x) - θ (η₀ x)) / t n
  have hfm : ∀ n, AEStronglyMeasurable (f n) P := by
    intro n
    exact (AEMeasurable.div_const
      (((hθc.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable η₀).add
        ((Lp.aestronglyMeasurable h).const_smul (t n)))).sub
        (hθc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable η₀))).aemeasurable)
      (t n)).aestronglyMeasurable
  have hpoint (x : X) : Tendsto (fun n => f n x) atTop
      (𝓝 (Dθ (η₀ x) (h x))) := by
    have hline : HasDerivAt (fun r : ℝ => η₀ x + r • h x) (h x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (h x)).const_add (η₀ x)
    have hder : HasDerivAt (fun r : ℝ => θ (η₀ x + r • h x))
        (Dθ (η₀ x) (h x)) 0 :=
      (hd (η₀ x)).comp_hasDerivAt_of_eq 0 hline (by simp)
    have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hder).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall ht⟩)
    refine hs.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, f]
    rw [div_eq_inv_mul]
  have hpath : Tendsto (fun n => η₀ + t n • h) atTop (𝓝 η₀) := by
    have hη : Tendsto (fun _ : ℕ => η₀) atTop (𝓝 η₀) := tendsto_const_nhds
    have hh : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) := tendsto_const_nhds
    simpa only [zero_smul, add_zero] using hη.add (ht0.smul hh)
  have hmem : ∀ᶠ n in atTop, η₀ + t n • h ∈ ball η₀ ρ :=
    hpath.eventually (ball_mem_nhds η₀ hρ)
  have hbase : η₀ ∈ ball η₀ ρ := by simpa only [mem_ball, dist_self] using hρ
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂P, ‖f n x‖ ≤ G x * ‖h x‖ := by
    filter_upwards [hmem] with n hn
    filter_upwards [ae_comp_sub_le_of_localGradient hd hDc henv hn hbase,
      coeFn_add_smul η₀ h (t n)] with x hx he
    simp only [he, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hx
    change ‖(θ (η₀ x + t n • h x) - θ (η₀ x)) / t n‖ ≤ _
    rw [Real.norm_eq_abs, abs_div]
    apply (div_le_iff₀ (abs_pos.2 (ht n))).2
    exact hx.trans_eq (by ring)
  have hprod : MemLp (fun x => G x * ‖h x‖) 1 P := hG.mul (Lp.memLp h).norm
  have hi : Integrable (fun x => G x * ‖h x‖) P := memLp_one_iff_integrable.1 hprod
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (fun x => G x * ‖h x‖) (Eventually.of_forall hfm) hdom hi
    (Eventually.of_forall hpoint)
  refine hlim.congr fun n => ?_
  change (∫ x, (θ (η₀ x + t n • h x) - θ (η₀ x)) / t n ∂P) =
    localIncrement θ η₀ (η₀ + t n • h) / t n
  rw [integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_add_smul η₀ h (t n)] with x hx
  rw [hx]

/-- The scalar increment map is Hadamard differentiable on its true local Lp domain,
tangentially to ALL of Lp. Both fixed-direction calculus and varying-direction
replacement are derived from the primitive local gradient condition. The derivative
is the actual constructed continuous-linear integral operator. -/
theorem hadamardDiff_localIncrement [IsFiniteMeasure P]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) :
    HadamardDiff (localIncrement θ η₀) (ball η₀ ρ) η₀ univ
      (gradientIntegralCLM hDc hρ hG henv) := by
  let L := gradientIntegralCLM hDc hρ hG henv
  refine ⟨L.continuous.continuousOn, ⟨?_, ?_⟩, ?_⟩
  · intro a _ b _
    exact map_add L a b
  · intro c h _
    exact map_smul L c h
  · intro t u h _ ht ht0 hu hdom
    let C := (eLpNorm G q P).toReal
    have hbase : η₀ ∈ ball η₀ ρ := by simpa only [mem_ball, dist_self] using hρ
    have hzero : localIncrement θ η₀ η₀ = 0 := by simp [localIncrement]
    let a : ℕ → Lp V p P := fun n => η₀ + t n • u n
    let b : ℕ → Lp V p P := fun n => η₀ + t n • h
    have hbpath : Tendsto b atTop (𝓝 η₀) := by
      have hη : Tendsto (fun _ : ℕ => η₀) atTop (𝓝 η₀) := tendsto_const_nhds
      have hh : Tendsto (fun _ : ℕ => h) atTop (𝓝 h) := tendsto_const_nhds
      simpa only [b, zero_smul, add_zero] using hη.add (ht0.smul hh)
    have hbmem : ∀ᶠ n in atTop, b n ∈ ball η₀ ρ :=
      hbpath.eventually (ball_mem_nhds η₀ hρ)
    have hdiff (n : ℕ) (hn : b n ∈ ball η₀ ρ) :
        localIncrement θ η₀ (a n) - localIncrement θ η₀ (b n) =
          ∫ x, θ (a n x) - θ (b n x) ∂P := by
      have ha0 := (integrable_comp_sub_of_localGradient hd hDc hG henv (hdom n) hbase).1
      have hb0 := (integrable_comp_sub_of_localGradient hd hDc hG henv hn hbase).1
      change (∫ x, θ (a n x) - θ (η₀ x) ∂P) -
        (∫ x, θ (b n x) - θ (η₀ x) ∂P) = _
      rw [← integral_sub ha0 hb0]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    let e : ℕ → ℝ := fun n => (t n)⁻¹ •
      (localIncrement θ η₀ (a n) - localIncrement θ η₀ (b n))
    have hebound : ∀ᶠ n in atTop, ‖e n‖ ≤ C * ‖u n - h‖ := by
      filter_upwards [hbmem] with n hn
      have hI := norm_integral_comp_sub_le_of_localGradient hd hDc hG henv (hdom n) hn
      change ‖(t n)⁻¹ • (localIncrement θ η₀ (a n) -
        localIncrement θ η₀ (b n))‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, hdiff n hn]
      calc |(t n)⁻¹| * ‖∫ x, θ (a n x) - θ (b n x) ∂P‖ ≤
          |(t n)⁻¹| * (C * ‖a n - b n‖) :=
            mul_le_mul_of_nonneg_left hI (abs_nonneg _)
        _ = C * ‖u n - h‖ := by
          simp only [a, b, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_eq_abs, abs_inv]
          have hne : |t n| ≠ 0 := abs_ne_zero.2 (ht n)
          calc |t n|⁻¹ * (C * (|t n| * ‖u n - h‖)) =
              C * ‖u n - h‖ * (|t n|⁻¹ * |t n|) := by ring
            _ = C * ‖u n - h‖ := by rw [inv_mul_cancel₀ hne, mul_one]
    have hr : Tendsto (fun n => C * ‖u n - h‖) atTop (𝓝 0) := by
      have hh := (hu.sub_const h).norm
      simpa using hh.const_mul C
    have hezero : Tendsto e atTop (𝓝 0) :=
      squeeze_zero_norm' hebound hr
    have hfix := tendsto_localIncrement_fixed_direction hd hDc hρ hG henv h ht ht0
    have hsum := hezero.add hfix
    rw [zero_add] at hsum
    have hfinal : Tendsto (fun n => (t n)⁻¹ • localIncrement θ η₀ (a n)) atTop
        (𝓝 (∫ x, Dθ (η₀ x) (h x) ∂P)) := by
      refine hsum.congr fun n => ?_
      simp only [e, b, smul_eq_mul, div_eq_inv_mul]
      ring
    simpa only [hzero, sub_zero, a, L, gradientIntegralCLM_apply] using hfinal

end EmpiricalProcess.RandomEmpiricalLocalGradient
