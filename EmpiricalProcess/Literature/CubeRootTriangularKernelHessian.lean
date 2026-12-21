/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootIndexKernelHessian
import EmpiricalProcess.Literature.CubeRootCondMaxScoreBootstrapExample
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap

/-!
# Weighted kernel Hessian bounds for conditional maximum score

Cattaneo, Jansson and Nagasawa (2020), *Bootstrap-Based Inference for Cube Root
Asymptotics*, Econometrica 88, Section 4.3, p. 2213, uses kernel weights depending on
sample size. Supplemental Material, Corollary CMS, p. 22, states a counterpart of
Lemma MS for the kernel Hessian without specifying its joint-bandwidth conditions.
The estimates here retain the squared weighted density rather than replacing the
weight by a fixed bound. This yields the variance scale `1/(n q h³)` when the density
of `sqrt(q) w` is uniformly bounded.

The consistency theorem assumes a stable signed conditional density, a bounded
reference weight at index zero and uniformly controlled absolute-weight fourth
feature moments. Its pathwise remainder condition is `rₙ hₙ^{5/2} → ∞`.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {Z : Type*} [MeasurableSpace Z] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem measurable_kernel_shift {F : E → ℝ≥0∞} (hF : Measurable F)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (θ : E) (h : ℝ) :
    Measurable fun p : E × ℝ => F p.1 * G ((p.2 + ⟪p.1, θ⟫) / h) := by
  have hi : Measurable fun v : E => ⟪v, θ⟫ := (continuous_id.inner continuous_const).measurable
  have harg : Measurable fun p : E × ℝ => (p.2 + ⟪p.1, θ⟫) / h :=
    (measurable_snd.add (hi.comp measurable_fst)).div_const h
  exact (hF.comp measurable_fst).mul (hG.comp harg)

private lemma lintegral_shifted_kernel_bound {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    {h : ℝ} (hh : 0 < h) (a : ℝ) (C : ℝ≥0∞) {ρ : ℝ → ℝ} {B : ℝ} (hρ : ∀ t, ρ t ≤ B) :
    (∫⁻ t, C * G ((t + a) / h) * ENNReal.ofReal (ρ t)) ≤
      C * (ENNReal.ofReal h * ∫⁻ s, G s) * ENNReal.ofReal B := by
  have hGm : Measurable fun t : ℝ => G ((t + a) / h) :=
    hG.comp ((measurable_id.add_const a).div_const h)
  calc
    _ ≤ ∫⁻ t, C * G ((t + a) / h) * ENNReal.ofReal B :=
      lintegral_mono fun t => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hρ t)) zero_le
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hGm,
        lintegral_add_right_eq_self (fun t => G (t / h)) a, lintegral_comp_div_eq hG hh]

/-- Kernel moments through a squared weighted conditional density, for arbitrary
measurable weights. This is the weighted version of the kernel moment step in the
proof of CJN (2020), Supplemental Material, Lemma MS (i), pp. 17–18. -/
theorem lintegral_indexWeight_kernel_le {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E}
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P w x1 x2 ψ)
    (hx2 : Measurable x2) {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ v t, ψ v t ≤ B)
    {F : E → ℝ≥0∞} (hF : Measurable F) {G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (θ : E) {h : ℝ} (hh : 0 < h) :
    ∫⁻ z, ENNReal.ofReal (w z ^ 2) * (F (x2 z) * G ((x1 z + ⟪x2 z, θ⟫) / h)) ∂P ≤
      ENNReal.ofReal (B * h) * (∫⁻ s, G s) * ∫⁻ z, F (x2 z) ∂P := by
  have hgm := measurable_kernel_shift hF hG θ h
  have hF2 : Measurable fun z : Z => F (x2 z) := hF.comp hx2
  calc
    _ = ∫⁻ z, ∫⁻ t, (F (x2 z) * G ((t + ⟪x2 z, θ⟫) / h)) *
        ENNReal.ofReal (ψ (x2 z) t) ∂volume ∂P := hψ (fun p : E × ℝ =>
          F p.1 * G ((p.2 + ⟪p.1, θ⟫) / h)) hgm
    _ ≤ ∫⁻ z, F (x2 z) * (ENNReal.ofReal h * ∫⁻ s, G s) * ENNReal.ofReal B ∂P := by
      exact lintegral_mono fun z => lintegral_shifted_kernel_bound hG hh
        ⟪x2 z, θ⟫ (F (x2 z)) (hψB (x2 z))
    _ = _ := by
      rw [lintegral_mul_const _ (hF2.mul_const _),
        lintegral_mul_const _ hF2, ENNReal.ofReal_mul hB]
      ring

/-- The real integral form of the weighted kernel-moment bound, including integrability
of the nonnegative integrand. No fixed bound on the weight is required. -/
theorem integral_indexWeight_kernel_le {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E}
    {ψ : E → ℝ → ℝ} (hψ : HasIndexWeightDensity P w x1 x2 ψ)
    (hwm : Measurable w) (hx1 : Measurable x1) (hx2 : Measurable x2)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ v t, ψ v t ≤ B)
    {F : E → ℝ} (hFm : Measurable F) (hFn : ∀ v, 0 ≤ F v)
    (hFi : Integrable (fun z => F (x2 z)) P) {G : ℝ → ℝ}
    (hGm : Measurable G) (hGn : ∀ s, 0 ≤ G s) (hGi : Integrable G)
    (θ : E) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z => w z ^ 2 * F (x2 z) * G ((x1 z + ⟪x2 z, θ⟫) / h)) P ∧
    ∫ z, w z ^ 2 * F (x2 z) * G ((x1 z + ⟪x2 z, θ⟫) / h) ∂P ≤
      B * h * (∫ s, G s) * ∫ z, F (x2 z) ∂P := by
  let g : Z → ℝ := fun z => w z ^ 2 * F (x2 z) * G ((x1 z + ⟪x2 z, θ⟫) / h)
  let V := B * h * (∫ s, G s) * ∫ z, F (x2 z) ∂P
  have hgm : Measurable g := ((hwm.pow_const 2).mul (hFm.comp hx2)).mul
    (hGm.comp ((hx1.add ((continuous_id.inner continuous_const).measurable.comp hx2)).div_const h))
  have hgn : ∀ z, 0 ≤ g z := fun z => mul_nonneg
    (mul_nonneg (sq_nonneg _) (hFn _)) (hGn _)
  have hGint : 0 ≤ ∫ s, G s := integral_nonneg hGn
  have hFint : 0 ≤ ∫ z, F (x2 z) ∂P := integral_nonneg fun z => hFn _
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (mul_nonneg hB hh.le) hGint) hFint
  have hlin : (∫⁻ z, ENNReal.ofReal (g z) ∂P) ≤ ENNReal.ofReal V := by
    calc
      _ = ∫⁻ z, ENNReal.ofReal (w z ^ 2) *
          (ENNReal.ofReal (F (x2 z)) * ENNReal.ofReal (G ((x1 z + ⟪x2 z, θ⟫) / h))) ∂P := by
        apply lintegral_congr
        intro z
        dsimp only [g]
        rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hFn _)),
          ENNReal.ofReal_mul (sq_nonneg _)]
        ring
      _ ≤ ENNReal.ofReal (B * h) * (∫⁻ s, ENNReal.ofReal (G s)) *
          ∫⁻ z, ENNReal.ofReal (F (x2 z)) ∂P :=
        lintegral_indexWeight_kernel_le hψ hx2 hB hψB
          (ENNReal.measurable_ofReal.comp hFm) (ENNReal.measurable_ofReal.comp hGm) θ hh
      _ = ENNReal.ofReal V := by
        rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hGn),
          ← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ fun z => hFn _),
          ← ENNReal.ofReal_mul (mul_nonneg hB hh.le),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hB hh.le) hGint)]
  have hi : Integrable g P := by
    have hfin : (∫⁻ z, ENNReal.ofReal (g z) ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
    have h := integrable_toReal_of_lintegral_ne_top
      (f := fun z => ENNReal.ofReal (g z))
      (ENNReal.measurable_ofReal.comp hgm).aemeasurable hfin
    exact h.congr (ae_of_all _ fun z => ENNReal.toReal_ofReal (hgn z))
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hgn)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hV).mp hlin

/-- The kernel-Hessian entry is square integrable when the density of `sqrt(q) w`
is bounded. Its second moment is bounded by a constant divided by `q h³`.
The weight itself can be unbounded. -/
theorem memLp_indexKernelWeight_mul_of_weightDensity {P : Measure Z}
    {w x1 : Z → ℝ} {x2 : Z → E} (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {q h : ℝ} (hq : 0 < q) (hh : 0 < h)
    {ψ : E → ℝ → ℝ}
    (hψ : HasIndexWeightDensity P (fun z => Real.sqrt q * w z) x1 x2 ψ)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ v t, ψ v t ≤ B)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P) {Kd : ℝ → ℝ}
    (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2) (θ u u' : E) :
    MemLp (fun z => indexKernelWeight w x1 x2 Kd h θ z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)) 2 P ∧
    ∫ z, (indexKernelWeight w x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)) ^ 2 ∂P ≤
      B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2 / (q * h ^ 3) := by
  let C := ‖u‖ * ‖u'‖
  let F : E → ℝ := fun v => ‖v‖ ^ 4 * C ^ 2 / (q * h ^ 4)
  let g : Z → ℝ := fun z => indexKernelWeight w x1 x2 Kd h θ z *
    (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)
  let M : Z → ℝ := fun z => (Real.sqrt q * w z) ^ 2 * F (x2 z) *
    Kd ((x1 z + ⟪x2 z, θ⟫) / h) ^ 2
  let V := B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * C ^ 2 / (q * h ^ 3)
  have hFn : ∀ v, 0 ≤ F v := fun v => by dsimp [F]; positivity
  have hFm : Measurable F := ((continuous_norm.measurable.pow_const 4).mul_const _).div_const _
  have hFi : Integrable (fun z => F (x2 z)) P := (hx4.mul_const _).div_const _
  have hgm : Measurable g := (measurable_indexKernelWeight hwm hx1 hx2 hKdm h θ).mul
    (((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).measurable.comp hx2)
  have hgsq : ∀ z, g z ^ 2 ≤ M z := by
    intro z
    have hc : (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ^ 2 ≤ (‖x2 z‖ ^ 2 * C) ^ 2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw [abs_mul]
      calc
        _ ≤ (‖x2 z‖ * ‖u‖) * (‖x2 z‖ * ‖u'‖) :=
          mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
            (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [C]; ring
    calc
      g z ^ 2 = w z ^ 2 * Kd ((x1 z + ⟪x2 z, θ⟫) / h) ^ 2 / h ^ 4 *
          (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ^ 2 := by dsimp [g, indexKernelWeight]; ring
      _ ≤ w z ^ 2 * Kd ((x1 z + ⟪x2 z, θ⟫) / h) ^ 2 / h ^ 4 *
          (‖x2 z‖ ^ 2 * C) ^ 2 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = M z := by
        dsimp [M, F]
        simp only [mul_pow, Real.sq_sqrt hq.le]
        field_simp
  have hM := integral_indexWeight_kernel_le hψ (measurable_const.mul hwm) hx1 hx2 hB hψB
    hFm hFn hFi (hKdm.pow_const 2) (fun s => sq_nonneg _) hKd2 θ hh
  have hMi : Integrable M P := hM.1
  have hi : Integrable (fun z => g z ^ 2) P := by
    apply hMi.mono' (hgm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hgsq z
  refine ⟨(memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr hi, ?_⟩
  refine (integral_mono hi hMi hgsq).trans (hM.2.trans (le_of_eq ?_))
  dsimp [F, V]
  rw [integral_div, integral_mul_const]
  field_simp; ring

/-- Chebyshev's bound for a weighted kernel-Hessian entry when the density of
`sqrt(q) w` is bounded: the denominator is `n q h³ ε²`. -/
theorem measure_indexKernelWeight_sub_ge_le_of_weightDensity {P : Measure Z}
    [IsProbabilityMeasure P] {w x1 : Z → ℝ} {x2 : Z → E}
    (hwm : Measurable w) (hx1 : Measurable x1) (hx2 : Measurable x2)
    {q h : ℝ} (hq : 0 < q) (hh : 0 < h) {ψ : E → ℝ → ℝ}
    (hψ : HasIndexWeightDensity P (fun z => Real.sqrt q * w z) x1 x2 ψ)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ v t, ψ v t ≤ B)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P) {Kd : ℝ → ℝ}
    (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2) (θ u u' : E)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
      indexKernelWeight w x1 x2 Kd h θ (X i ω) * (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) -
      ∫ z, indexKernelWeight w x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P|} ≤
      ENNReal.ofReal (B * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) *
        (‖u‖ * ‖u'‖) ^ 2 / (n * q * h ^ 3 * ε ^ 2)) := by
  obtain ⟨hL2, hvar⟩ := memLp_indexKernelWeight_mul_of_weightDensity hwm hx1 hx2 hq hh
    hψ hB hψB hx4 hKdm hKd2 θ u u'
  have hgm : Measurable fun z => indexKernelWeight w x1 x2 Kd h θ z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) :=
    (measurable_indexKernelWeight hwm hx1 hx2 hKdm h θ).mul
      (((continuous_id.inner continuous_const).mul
        (continuous_id.inner continuous_const)).measurable.comp hx2)
  refine (measure_abs_sampleAvg_sub_ge_le hX hlawn hgm hL2 hε hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right hvar (by positivity)).trans (le_of_eq ?_)
  field_simp

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- The pathwise kernel-Hessian increment bound retains the actual absolute weight.
This permits weights depending on sample size and growing in supremum norm. -/
theorem abs_indexKernelWeight_sub_le_weighted {w x1 : Z → ℝ} {x2 : Z → E}
    {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h : ℝ} (hh : 0 < h)
    (θ θ0 u u' : E) (z : Z) :
    |indexKernelWeight w x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) -
      indexKernelWeight w x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)| ≤
      ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 *
        (|w z| * Kbar ((x1 z + ⟪x2 z, θ0⟫) / h) * ‖x2 z‖ ^ 3) := by
  have hb := abs_indexKernelWeight_sub_le (w := fun _ : Z => 1) (x1 := x1) (x2 := x2)
    hK hh θ θ0 u u'
    (z := z) (by norm_num)
  have he : indexKernelWeight w x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) -
      indexKernelWeight w x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) =
      w z * (indexKernelWeight (fun _ => 1) x1 x2 Kd h θ z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) -
        indexKernelWeight (fun _ => 1) x1 x2 Kd h θ0 z * (⟪x2 z, u⟫ * ⟪x2 z, u'⟫)) := by
    simp only [indexKernelWeight]
    ring
  rw [he, abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (le_of_eq (by ring))

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- The sample-average version of the weighted pathwise kernel-Hessian increment. -/
theorem abs_sampleAvg_indexKernelWeight_sub_le_weighted {w x1 : Z → ℝ} {x2 : Z → E}
    {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h : ℝ} (hh : 0 < h)
    (θ θ0 u u' : E) {n : ℕ} (x : Fin n → Z) :
    |(n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) *
        (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫) -
      (n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ0 (x i) *
        (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫)| ≤
      ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 *
        ((n : ℝ)⁻¹ * ∑ i, |w (x i)| *
          Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h) * ‖x2 (x i)‖ ^ 3) := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_indexKernelWeight_sub_le_weighted hK hh θ θ0 u u' (x i)))
    (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  ring

omit [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E] in
/-- Weighted Cauchy bounds for the data-dependent kernel-Hessian increment. The two
averages involve `|w| Kbar² ‖x₂‖²` and `|w| ‖x₂‖⁴`, respectively. -/
theorem abs_sampleAvg_indexKernelWeight_sub_le_weighted_bounds
    {w x1 : Z → ℝ} {x2 : Z → E} {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h s : ℝ} (hs : 0 < s)
    (hhs : h = s ^ 2) (θ θ0 u u' : E) {n : ℕ} (x : Fin n → Z) {C ρ : ℝ}
    (hρ : 0 < ρ) (hθ : ‖θ - θ0‖ ≤ C / ρ)
    (h1 : (n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 2 *
      Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h) ^ 2 ≤ C * h)
    (h2 : (n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 4 ≤ C) :
    |(n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ (x i) *
        (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫) -
      (n : ℝ)⁻¹ * ∑ i, indexKernelWeight w x1 x2 Kd h θ0 (x i) *
        (⟪x2 (x i), u⟫ * ⟪x2 (x i), u'⟫)| ≤
      ‖u‖ * ‖u'‖ * C ^ 2 / (ρ * (h ^ 2 * s)) := by
  have hh : 0 < h := by rw [hhs]; positivity
  have hK0 : ∀ t, 0 ≤ Kbar t := fun t => by
    have := (abs_nonneg _).trans (hK t (t + 1))
    simpa using this
  have hC : 0 ≤ C := (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by positivity))).trans h2
  let k : Fin n → ℝ := fun i => Kbar ((x1 (x i) + ⟪x2 (x i), θ0⟫) / h)
  have havg : (n : ℝ)⁻¹ * ∑ i, |w (x i)| * k i * ‖x2 (x i)‖ ^ 3 ≤ C * s := by
    have hle : (n : ℝ)⁻¹ * ∑ i, |w (x i)| * k i * ‖x2 (x i)‖ ^ 3 ≤
        (n : ℝ)⁻¹ * ∑ i,
          (|w (x i)| * ‖x2 (x i)‖ ^ 2 * k i ^ 2 / s +
            s * (|w (x i)| * ‖x2 (x i)‖ ^ 4)) / 2 := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      have h := mul_le_mul_of_nonneg_left
        (mul_le_half_div_add_mul (a := k i * ‖x2 (x i)‖) (b := ‖x2 (x i)‖ ^ 2) hs)
        (abs_nonneg (w (x i)))
      convert h using 1 <;> ring
    have heq : (n : ℝ)⁻¹ * ∑ i,
        (|w (x i)| * ‖x2 (x i)‖ ^ 2 * k i ^ 2 / s +
          s * (|w (x i)| * ‖x2 (x i)‖ ^ 4)) / 2 =
        (((n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 2 * k i ^ 2) / s +
          s * ((n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 4)) / 2 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq] at hle
    have e1 : ((n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 2 * k i ^ 2) / s ≤ C * s := by
      rw [div_le_iff₀ hs]
      calc
        _ ≤ C * h := h1
        _ = C * s * s := by rw [hhs]; ring
    have e2 : s * ((n : ℝ)⁻¹ * ∑ i, |w (x i)| * ‖x2 (x i)‖ ^ 4) ≤ C * s := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left h2 hs.le
    linarith
  have hst : 0 ≤ (n : ℝ)⁻¹ * ∑ i, |w (x i)| * k i * ‖x2 (x i)‖ ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hK0 _)) (by positivity))
  apply (abs_sampleAvg_indexKernelWeight_sub_le_weighted hK hh θ θ0 u u' x).trans
  have hb : ‖u‖ * ‖u'‖ * ‖θ - θ0‖ / h ^ 3 ≤ ‖u‖ * ‖u'‖ * (C / ρ) / h ^ 3 := by gcongr
  calc
    _ ≤ ‖u‖ * ‖u'‖ * (C / ρ) / h ^ 3 * (C * s) := mul_le_mul hb havg hst (by positivity)
    _ = _ := by rw [hhs]; field_simp

/-- Markov control of the weighted squared kernel envelope. The conditional density
of `sqrt(|w|)` gives a bound proportional to `h`, uniformly over growing weights. -/
theorem measure_lt_sampleAvg_weighted_indexKbar_le {P : Measure Z} [IsProbabilityMeasure P]
    {w x1 : Z → ℝ} {x2 : Z → E} (hwm : Measurable w) (hx1 : Measurable x1)
    (hx2 : Measurable x2) {φ : E → ℝ → ℝ}
    (hφ : HasIndexWeightDensity P (fun z => Real.sqrt |w z|) x1 x2 φ)
    {B : ℝ} (hB : 0 ≤ B) (hφB : ∀ v t, φ v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P) {Kbar : ℝ → ℝ}
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h : ℝ} (hh : 0 < h) (θ0 : E)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) :
    μ {ω | C * h < (n : ℝ)⁻¹ * ∑ i : Fin n,
      |w (X i ω)| * ‖x2 (X i ω)‖ ^ 2 *
        Kbar ((x1 (X i ω) + ⟪x2 (X i ω), θ0⟫) / h) ^ 2} ≤
      ENNReal.ofReal (B * (∫ s, Kbar s ^ 2) * (∫ z, ‖x2 z‖ ^ 2 ∂P) / C) := by
  have hi := integral_indexWeight_kernel_le hφ (continuous_abs.measurable.comp hwm).sqrt
    hx1 hx2 hB hφB
    (continuous_norm.measurable.pow_const 2) (fun _ => sq_nonneg _) hx2i
    (hKbarm.pow_const 2) (fun _ => sq_nonneg _) hKbar2 θ0 hh
  have he : (fun z => Real.sqrt |w z| ^ 2 * ‖x2 z‖ ^ 2 *
      Kbar ((x1 z + ⟪x2 z, θ0⟫) / h) ^ 2) =
      (fun z => |w z| * ‖x2 z‖ ^ 2 * Kbar ((x1 z + ⟪x2 z, θ0⟫) / h) ^ 2) := by
    funext z
    rw [Real.sq_sqrt (abs_nonneg _)]
  rw [he] at hi
  have hmIndex : Measurable fun z : Z => (x1 z + ⟪x2 z, θ0⟫) / h :=
    (hx1.add ((continuous_id.inner continuous_const).measurable.comp hx2)).div_const h
  have hm : Measurable fun z => |w z| * ‖x2 z‖ ^ 2 *
      Kbar ((x1 z + ⟪x2 z, θ0⟫) / h) ^ 2 :=
    ((continuous_abs.measurable.comp hwm).mul
      ((continuous_norm.measurable.comp hx2).pow_const 2)).mul
      ((hKbarm.comp hmIndex).pow_const 2)
  refine (measure_lt_sampleAvg_le_ofReal hX hlawn hm (fun _ => by positivity)
    hi.1 hn (mul_pos hC hh)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply (div_le_div_of_nonneg_right hi.2 (by positivity)).trans
  apply le_of_eq
  field_simp

private theorem exists_remainder_threshold (K A A4 δ : ℝ) (hA : 0 ≤ A) (hA4 : 0 ≤ A4)
    (hδ : 0 < δ) : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ A / C ≤ δ ∧ A4 / C ≤ δ := by
  let C := max K 1 + (A + A4) / δ
  have hf : 0 ≤ (A + A4) / δ := div_nonneg (add_nonneg hA hA4) hδ.le
  have hc1 : 1 ≤ C := by dsimp [C]; linarith [le_max_right K 1]
  have hcK : K ≤ C := by dsimp [C]; linarith [le_max_left K 1]
  have hc0 : 0 < C := by linarith
  have hsum : A + A4 ≤ δ * C := by
    have he : δ * C = δ * max K 1 + (A + A4) := by dsimp [C]; field_simp
    rw [he]
    have hm : 0 ≤ max K 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right K 1)
    exact le_add_of_nonneg_left (mul_nonneg hδ.le hm)
  exact ⟨C, hc1, hcK, (div_le_iff₀ hc0).mpr (by linarith),
    (div_le_iff₀ hc0).mpr (by linarith)⟩

/-- The data-dependent increment of a triangular weighted kernel Hessian vanishes
under `rₙ hₙ^{5/2} → ∞`. The absolute-weight density and weighted fourth moment are
uniformly controlled, while the weights may grow with sample size. -/
theorem tendsto_measure_indexKernelHess_remainder_seq (P : Measure Z)
    [IsProbabilityMeasure P] {w : ℕ → Z → ℝ} {x1 : Z → ℝ} {x2 : Z → E}
    (hwm : ∀ n, Measurable (w n)) (hx1 : Measurable x1) (hx2 : Measurable x2)
    {φ : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φ n))
    {B : ℝ} (hB : 0 ≤ B) (hφB : ∀ n v t, φ n v t ≤ B)
    (hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P)
    (hw4i : ∀ n, Integrable (fun z => |w n z| * ‖x2 z‖ ^ 4) P)
    {A4 : ℝ} (hw4 : ∀ n, (∫ z, |w n z| * ‖x2 z‖ ^ 4 ∂P) ≤ A4)
    {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} {θ0 : E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (u u' : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε <
      |indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u' -
        indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u'|})
      atTop (𝓝 0) := by
  let A := B * (∫ s, Kbar s ^ 2) * ∫ z, ‖x2 z‖ ^ 2 ∂P
  let cu := ‖u‖ * ‖u'‖
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg hB (integral_nonneg fun _ => sq_nonneg _)) (integral_nonneg fun _ => by positivity)
  have hA4 : 0 ≤ A4 := (integral_nonneg fun _ => by positivity).trans (hw4 0)
  have hcu : 0 ≤ cu := by dsimp [cu]; positivity
  refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
  have hδ : 0 < e / 3 := by positivity
  obtain ⟨K, hKrate⟩ := hrate (e / 3) hδ
  obtain ⟨C, hC1, hCK, hCA, hC4⟩ := exists_remainder_threshold K A A4 (e / 3) hA hA4 hδ
  have hC : 0 < C := by linarith
  filter_upwards [hKrate, eventually_gt_atTop 0,
    hrh.eventually_ge_atTop (cu * C ^ 2 / ε + 1)] with n hnRate hn hnScale
  have hD : 0 < h n ^ 2 * Real.sqrt (h n) := by have := hh0 n; positivity
  have hr : 0 < r n := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity : 0 < cu * C ^ 2 / ε + 1) hnScale) hD.le
  have hsmall : cu * C ^ 2 / (r n * (h n ^ 2 * Real.sqrt (h n))) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hr hD)]
    have hle : cu * C ^ 2 / ε ≤ r n * (h n ^ 2 * Real.sqrt (h n)) := by linarith
    rw [div_le_iff₀ hε] at hle
    nlinarith
  have hm2 := measure_lt_sampleAvg_weighted_indexKbar_le (hwm n) hx1 hx2 (hφ n) hB
    (hφB n) hx2i hKbarm hKbar2 (hh0 n) θ0 hX hlawn hC hn
  change μ _ ≤ ENNReal.ofReal (A / C) at hm2
  have hm4 := measure_lt_sampleAvg_le_ofReal hX hlawn
    ((continuous_abs.measurable.comp (hwm n)).mul
      ((continuous_norm.measurable.comp hx2).pow_const 4))
    (fun z => show 0 ≤ |w n z| * ‖x2 z‖ ^ 4 from
      mul_nonneg (abs_nonneg _) (by positivity)) (hw4i n) hn hC
  have hm4' := hm4.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hw4 n) hC.le))
  let E1 := {ω | K < |r n * ‖θhat n ω - θ0‖|}
  let E2 := {ω | C * h n < (n : ℝ)⁻¹ * ∑ i : Fin n,
    |w n (X i ω)| * ‖x2 (X i ω)‖ ^ 2 *
      Kbar ((x1 (X i ω) + ⟪x2 (X i ω), θ0⟫) / h n) ^ 2}
  let E3 := {ω | C < (n : ℝ)⁻¹ * ∑ i : Fin n, |w n (X i ω)| * ‖x2 (X i ω)‖ ^ 4}
  have hsub : {ω | ε <
      |indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u' -
        indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u'|} ⊆
        E1 ∪ E2 ∪ E3 := by
    intro ω hω
    by_contra hcon
    simp only [E1, E2, E3, mem_union, not_or, mem_ofPred_eq, not_lt] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have hθ : ‖θhat n ω - θ0‖ ≤ C / r n := by
      rw [le_div_iff₀ hr, mul_comm]
      exact (le_abs_self _).trans (h1.trans hCK)
    have hd := abs_sampleAvg_indexKernelWeight_sub_le_weighted_bounds hK
      (Real.sqrt_pos.mpr (hh0 n)) (Real.sq_sqrt (hh0 n).le).symm
      (θhat n ω) θ0 u u' (fun i : Fin n => X i ω) hr hθ h2 h3
    have hd' := hd.trans hsmall
    rw [mem_ofPred_eq] at hω
    simp only [indexKernelHess_apply] at hω
    have heq : ∀ a b : ℝ, -a - -b = -(a - b) := by intros; ring
    rw [heq, abs_neg] at hω
    linarith
  calc
    μ _ ≤ μ (E1 ∪ E2 ∪ E3) := measure_mono hsub
    _ ≤ μ E1 + μ E2 + μ E3 := by
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
      apply add_le_add
      · exact add_le_add hnRate (hm2.trans (ENNReal.ofReal_le_ofReal hCA))
      · exact hm4'.trans (ENNReal.ofReal_le_ofReal hC4)
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le,
        ← ENNReal.ofReal_add (by positivity) hδ.le]
      congr 1
      ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- A signed conditional-density identity extends to measurable test functions when
the weighted test is integrable and the absolute density integral is integrable.
The weight can be unbounded. This supplies the signed-integral step in the kernel
bias argument of CJN (2020), Supplemental Material, pp. 17–18. -/
theorem HasSignedIndexDensity.integral_eq_of_weighted_integrable {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E} {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P w x1 x2 κ) (hwm : Measurable w)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hκm : Measurable (Function.uncurry κ))
    {g : E × ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun z => w z * g (x2 z, x1 z)) P)
    (hgκ : ∀ᵐ z ∂P, Integrable (fun t => g (x2 z, t) * κ (x2 z) t))
    (hgκi : Integrable (fun z => ∫ t, |g (x2 z, t) * κ (x2 z) t|) P) :
    ∫ z, w z * g (x2 z, x1 z) ∂P = ∫ z, (∫ t, g (x2 z, t) * κ (x2 z) t) ∂P := by
  set gN : ℕ → E × ℝ → ℝ := fun N p => max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (g p))
    with hgN
  have hN1 : ∀ N : ℕ, (0 : ℝ) < (N : ℝ) + 1 := fun N => by positivity
  have hgNm : ∀ N, Measurable (gN N) := fun N =>
    measurable_const.max (measurable_const.min hg)
  have hgNa : ∀ N p, |gN N p| ≤ |g p| := by
    intro N p
    have h1 := hN1 N
    rw [abs_le]
    constructor
    · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g p)]) (neg_abs_le _))
    · exact max_le (by linarith [abs_nonneg (g p)]) ((min_le_right _ _).trans (le_abs_self _))
  have hgNb : ∀ N p, |gN N p| ≤ (N : ℝ) + 1 := by
    intro N p
    have h1 := hN1 N
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgNt : ∀ p, Tendsto (fun N => gN N p) atTop (𝓝 (g p)) := by
    intro p
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge |g p|
    filter_upwards [eventually_ge_atTop N0] with N hN
    have hle : |g p| ≤ (N : ℝ) + 1 := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [abs_le] at hle
    simp only [hgN]
    rw [min_eq_right hle.2, max_eq_right hle.1]
  have hN : ∀ N : ℕ, ∫ z, w z * gN N (x2 z, x1 z) ∂P =
      ∫ z, (∫ t, gN N (x2 z, t) * κ (x2 z) t) ∂P := by
    intro N
    have h := hκ (fun p => gN N p / ((N : ℝ) + 1)) ((hgNm N).div_const _) fun p => by
      rw [abs_div, abs_of_pos (hN1 N), div_le_one (hN1 N)]; exact hgNb N p
    simp only [mul_div_assoc', div_mul_eq_mul_div] at h
    simp_rw [integral_div] at h
    exact (div_left_inj₀ (hN1 N).ne').1 h
  have hL : Tendsto (fun N : ℕ => ∫ z, w z * gN N (x2 z, x1 z) ∂P) atTop
      (𝓝 (∫ z, w z * g (x2 z, x1 z) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => |w z * g (x2 z, x1 z)|)
      (fun N => (hwm.mul ((hgNm N).comp (hx2.prodMk hx1))).aestronglyMeasurable) hgi.abs
      (fun N => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgNa N _) (abs_nonneg _)
    · exact (hgNt _).const_mul (w z)
  have hjm : ∀ N, Measurable (Function.uncurry fun z t => gN N (x2 z, t) * κ (x2 z) t) :=
    fun N => ((hgNm N).comp ((hx2.comp measurable_fst).prodMk measurable_snd)).mul
      (hκm.comp ((hx2.comp measurable_fst).prodMk measurable_snd))
  have hR : Tendsto (fun N : ℕ => ∫ z, (∫ t, gN N (x2 z, t) * κ (x2 z) t) ∂P) atTop
      (𝓝 (∫ z, (∫ t, g (x2 z, t) * κ (x2 z) t) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ∫ t, |g (x2 z, t) * κ (x2 z) t|)
      (fun N => ((hjm N).stronglyMeasurable.integral_prod_right).aestronglyMeasurable) hgκi
      (fun N => ?_) ?_
    · filter_upwards [hgκ] with z hz
      refine norm_integral_le_of_norm_le hz.abs (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgNa N _) (abs_nonneg _)
    · filter_upwards [hgκ] with z hz
      refine tendsto_integral_of_dominated_convergence (fun t => |g (x2 z, t) * κ (x2 z) t|)
        (fun N => (((hgNm N).comp (measurable_const.prodMk measurable_id)).mul
          (hκm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) hz.abs
        (fun N => Eventually.of_forall fun t => ?_)
        (Eventually.of_forall fun t => (hgNt _).mul_const _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgNa N _) (abs_nonneg _)
  exact tendsto_nhds_unique (hL.congr hN) hR


omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem integral_eq_of_same_signedDensity {P : Measure Z}
    {w v x1 : Z → ℝ} {x2 : Z → E} {κ : E → ℝ → ℝ}
    (hwκ : HasSignedIndexDensity P w x1 x2 κ) (hvκ : HasSignedIndexDensity P v x1 x2 κ)
    (hwm : Measurable w) (hvm : Measurable v) (hx1 : Measurable x1) (hx2 : Measurable x2)
    {g : E × ℝ → ℝ} (hg : Measurable g)
    (hwi : Integrable (fun z => w z * g (x2 z, x1 z)) P)
    (hvi : Integrable (fun z => v z * g (x2 z, x1 z)) P) :
    (∫ z, w z * g (x2 z, x1 z) ∂P) = ∫ z, v z * g (x2 z, x1 z) ∂P := by
  let gN : ℕ → E × ℝ → ℝ := fun N p =>
    max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (g p))
  have hN : ∀ N : ℕ, 0 < (N : ℝ) + 1 := fun _ => by positivity
  have hNm : ∀ N, Measurable (gN N) := fun _ =>
    measurable_const.max (measurable_const.min hg)
  have hNa : ∀ N p, |gN N p| ≤ |g p| := by
    intro N p
    dsimp [gN]
    rw [abs_le]
    constructor
    · exact le_max_of_le_right (le_min (by have := hN N; linarith [abs_nonneg (g p)])
        (neg_abs_le _))
    · exact max_le (by have := hN N; linarith [abs_nonneg (g p)])
        ((min_le_right _ _).trans (le_abs_self _))
  have hNb : ∀ N p, |gN N p| ≤ (N : ℝ) + 1 := by
    intro N p
    dsimp [gN]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by have := hN N; linarith) (min_le_left _ _)⟩
  have hNt : ∀ p, Tendsto (fun N => gN N p) atTop (𝓝 (g p)) := by
    intro p
    apply tendsto_const_nhds.congr'
    obtain ⟨N0, hN0⟩ := exists_nat_ge |g p|
    filter_upwards [eventually_ge_atTop N0] with N hNN
    have hle : |g p| ≤ (N : ℝ) + 1 := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hNN
      linarith
    rw [abs_le] at hle
    simp only [gN, min_eq_right hle.2, max_eq_right hle.1]
  have heq : ∀ N : ℕ, (∫ z, w z * gN N (x2 z, x1 z) ∂P) =
      ∫ z, v z * gN N (x2 z, x1 z) ∂P := by
    intro N
    have hb : ∀ p, |gN N p / ((N : ℝ) + 1)| ≤ 1 := fun p => by
      rw [abs_div, abs_of_pos (hN N), div_le_one (hN N)]
      exact hNb N p
    have h1 := hwκ (fun p => gN N p / ((N : ℝ) + 1)) ((hNm N).div_const _) hb
    have h2 := hvκ (fun p => gN N p / ((N : ℝ) + 1)) ((hNm N).div_const _) hb
    have h := h1.trans h2.symm
    simp only [mul_div_assoc'] at h
    simp_rw [integral_div] at h
    exact (div_left_inj₀ (hN N).ne').mp h
  have hlim : ∀ a : Z → ℝ, Measurable a →
      Integrable (fun z => a z * g (x2 z, x1 z)) P →
      Tendsto (fun N : ℕ => ∫ z, a z * gN N (x2 z, x1 z) ∂P) atTop
        (𝓝 (∫ z, a z * g (x2 z, x1 z) ∂P)) := by
    intro a ham hai
    refine tendsto_integral_of_dominated_convergence (fun z => |a z * g (x2 z, x1 z)|)
      (fun N => (ham.mul ((hNm N).comp (hx2.prodMk hx1))).aestronglyMeasurable) hai.abs
      (fun N => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => (hNt _).const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hNa N _) (abs_nonneg _)
  exact tendsto_nhds_unique ((hlim w hwm hwi).congr heq) (hlim v hvm hvi)

/-- Kernel-Hessian bias for triangular weights with a stable signed conditional
density. A bounded reference weight at index zero supplies the fixed-density bias
limit, while normalized squared-weight densities justify each unbounded weighted
kernel integral. This covers independent localization-kernel coordinates. -/
theorem tendsto_integral_indexKernelWeight_mul_stable_density_seq
    [FiniteDimensional ℝ E]
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw0 : ∀ z, |w 0 z| ≤ 1)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u u' : E) :
    Tendsto (fun n => ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
      (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) atTop
      (𝓝 (indexHess (P.map x2) κ' θ0 u u')) := by
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono'
      (continuous_norm.measurable.comp hx2 |>.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  have hbias := tendsto_integral_indexKernelWeight_mul (hwm 0) hx1 hx2 hw0 hd hB hfB
    hx2i hη (hκ 0) hκm hκ'm hκB hderiv hbound' hKdm hKd1 hKdu hK0 hK1 hh0 hh u u'
  have heq : ∀ n, (∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
        (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P) =
      ∫ z, indexKernelWeight (w 0) x1 x2 Kd (h n) θ0 z *
        (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P := by
    intro n
    let g : E × ℝ → ℝ := fun p => Kd ((p.2 + ⟪p.1, θ0⟫) / h n) / h n ^ 2 *
      (⟪p.1, u⟫ * ⟪p.1, u'⟫)
    have hgm : Measurable g := by
      dsimp [g]
      fun_prop
    have hiw := (memLp_indexKernelWeight_mul_of_weightDensity (hwm n) hx1 hx2
      (hq n) (hh0 n) (hψ n) hBψ (hψB n) hx4 hKdm hKd2 θ0 u u').1.integrable (by norm_num)
    have hiv := (memLp_indexKernelWeight_mul_of_weightDensity (hwm 0) hx1 hx2
      (hq 0) (hh0 n) (hψ 0) hBψ (hψB 0) hx4 hKdm hKd2 θ0 u u').1.integrable (by norm_num)
    have hiw' : Integrable (fun z => w n z * g (x2 z, x1 z)) P := by
      convert hiw using 1
      funext z
      simp only [g, indexKernelWeight]
      ring
    have hiv' : Integrable (fun z => w 0 z * g (x2 z, x1 z)) P := by
      convert hiv using 1
      funext z
      simp only [g, indexKernelWeight]
      ring
    have he := integral_eq_of_same_signedDensity (hκ n) (hκ 0) (hwm n) (hwm 0)
      hx1 hx2 hgm hiw' hiv'
    simpa only [g, indexKernelWeight, mul_assoc] using he
  exact hbias.congr fun n => (heq n).symm

private theorem tendsto_measure_of_remainder_center_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B : ℕ → Ω → ℝ) (m : ℕ → ℝ) (H : ℝ)
    (hrem : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |A n ω - B n ω|}) atTop (𝓝 0))
    (hcen : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |B n ω - m n|}) atTop (𝓝 0))
    (hmean : Tendsto m atTop (𝓝 H)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < |A n ω - H|}) atTop (𝓝 0) := by
  have hthird : 0 < ε / 3 := by positivity
  have hsum : Tendsto (fun n => μ {ω | ε / 3 < |A n ω - B n ω|} +
      μ {ω | ε / 3 < |B n ω - m n|}) atTop (𝓝 0) := by
    simpa using (hrem (ε / 3) hthird).add (hcen (ε / 3) hthird)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  have hm : ∀ᶠ n in atTop, |m n - H| < ε / 3 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hmean) (ε / 3) hthird
  filter_upwards [hm] with n hn
  have hsub : {ω | ε < |A n ω - H|} ⊆
      {ω | ε / 3 < |A n ω - B n ω|} ∪ {ω | ε / 3 < |B n ω - m n|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
    have h1 := abs_sub_le (A n ω) (B n ω) H
    have h2 := abs_sub_le (B n ω) (m n) H
    change ε < |A n ω - H| at hω
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Consistency of triangular weighted kernel Hessians with stable signed conditional
density. The sufficient joint conditions are `n qₙ hₙ³ → ∞` and `rₙ hₙ^{5/2} → ∞`.
Normalized squared-weight densities and absolute-weight densities are uniformly bounded,
and the absolute-weight fourth feature moments are uniformly controlled. -/
theorem tendstoOuterProb_indexKernelHess_stable_density_seq
    [FiniteDimensional ℝ E]
    (P : Measure Z) [IsProbabilityMeasure P] {w : ℕ → Z → ℝ}
    {x1 : Z → ℝ} {x2 : Z → E} (hwm : ∀ n, Measurable (w n))
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hw0 : ∀ z, |w 0 z| ≤ 1)
    {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) {ψ : ℕ → E → ℝ → ℝ}
    (hψ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt (q n) * w n z) x1 x2 (ψ n))
    {Bψ : ℝ} (hBψ : 0 ≤ Bψ) (hψB : ∀ n v t, ψ n v t ≤ Bψ)
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity (P.map (indexPt x1 x2)) f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z => ‖x2 z‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : ∀ n, HasSignedIndexDensity P (w n) x1 x2 κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map x2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ Bκ')
    {Kd : ℝ → ℝ} (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hKd2 : Integrable fun s => Kd s ^ 2)
    (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {φ : ℕ → E → ℝ → ℝ}
    (hφ : ∀ n, HasIndexWeightDensity P (fun z => Real.sqrt |w n z|) x1 x2 (φ n))
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ) (hφB : ∀ n v t, φ n v t ≤ Bφ)
    (hw4i : ∀ n, Integrable (fun z => |w n z| * ‖x2 z‖ ^ 4) P)
    {A4 : ℝ} (hw4 : ∀ n, (∫ z, |w n z| * ‖x2 z‖ ^ 4 ∂P) ≤ A4)
    {Kbar : ℝ → ℝ}
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|)
    (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {r : ℕ → ℝ}
    (hnqh : Tendsto (fun n : ℕ => n * q n * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω)
      (fun i : Fin n => X i ω)) atTop (fun _ => -indexHess (P.map x2) κ' θ0) := by
  have hKdm := (continuous_of_abs_sub_le_mul hKbar).measurable
  have hx2i : Integrable (fun z => ‖x2 z‖ ^ 2) P := by
    apply (hx4.add (integrable_const 1)).mono'
      ((continuous_norm.measurable.comp hx2).pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x2 z‖ ^ 2 ≤ ‖x2 z‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖x2 z‖ ^ 2 - 1)]
  apply tendstoOuterProb_bilin_of_entries (stdOrthonormalBasis ℝ E)
  intro k l ε hε
  let u := (stdOrthonormalBasis ℝ E) k
  let u' := (stdOrthonormalBasis ℝ E) l
  let m : ℕ → ℝ := fun n => -(∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
    (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P)
  let H0 := -(indexHess (P.map x2) κ' θ0 u u')
  have hbias := tendsto_integral_indexKernelWeight_mul_stable_density_seq P hwm hx1 hx2
    hw0 hq hψ hBψ hψB hd hB hfB hx4 hη hκ hκm hκ'm hκB hderiv hbound'
    hKdm hKd1 hKdu hKd2 hK0 hK1 hh0 hh u u'
  have hmean : Tendsto m atTop (𝓝 H0) := hbias.neg
  have hrem : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ {ω | δ <
      |indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u u' -
        indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u'|})
      atTop (𝓝 0) := fun δ hδ => tendsto_measure_indexKernelHess_remainder_seq P
    hwm hx1 hx2 hφ hBφ hφB hx2i hw4i hw4 hKbar hKbarm hKbar2 hh0 hrh hX hlawn hrate u u' hδ
  have hcenter : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ {ω | δ <
      |indexKernelHess (w n) x1 x2 Kd (h n) θ0 (fun i : Fin n => X i ω) u u' - m n|})
      atTop (𝓝 0) := by
    intro δ hδ
    let V := Bψ * (∫ s, Kd s ^ 2) * (∫ z, ‖x2 z‖ ^ 4 ∂P) * (‖u‖ * ‖u'‖) ^ 2
    have hreal : Tendsto (fun n : ℕ => V / (n * q n * h n ^ 3 * δ ^ 2)) atTop (𝓝 0) := by
      have hz := (tendsto_inv_atTop_zero.comp hnqh).const_mul (V / δ ^ 2)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hz
    have htail : Tendsto (fun n : ℕ => ENNReal.ofReal (V / (n * q n * h n ^ 3 * δ ^ 2)))
        atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hv := measure_indexKernelWeight_sub_ge_le_of_weightDensity (hwm n) hx1 hx2
      (hq n) (hh0 n) (hψ n) hBψ (hψB n) hx4 hKdm hKd2 θ0 u u' hX hlawn hδ hn
    apply le_trans (measure_mono (t := {ω | δ ≤
      |(n : ℝ)⁻¹ * ∑ i : Fin n, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 (X i ω) *
          (⟪x2 (X i ω), u⟫ * ⟪x2 (X i ω), u'⟫) -
        ∫ z, indexKernelWeight (w n) x1 x2 Kd (h n) θ0 z *
          (⟪x2 z, u⟫ * ⟪x2 z, u'⟫) ∂P|}) ?_) hv
    intro ω hω
    change δ < |indexKernelHess (w n) x1 x2 Kd (h n) θ0 _ u u' - m n| at hω
    simp only [indexKernelHess_apply, m] at hω
    have he : ∀ a b : ℝ, -a - -b = -(a - b) := by intros; ring
    rw [he, abs_neg] at hω
    exact hω.le
  have hfinal := tendsto_measure_of_remainder_center_mean μ
    (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) (θhat n ω) _ u u')
    (fun n ω => indexKernelHess (w n) x1 x2 Kd (h n) θ0 _ u u') m H0
    hrem hcenter hmean hε
  simpa only [_root_.neg_apply] using hfinal

end EmpiricalProcess.CubeRoot
