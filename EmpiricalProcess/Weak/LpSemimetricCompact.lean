/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LpSemimetric

/-!
# The closing remark of Lemma 1.5.9

van der Vaart and Wellner (2023), Lemma 1.5.9, last sentence (p. 38): "In particular, if `T` is
compact for a semimetric `ρ` such that the map `t ↦ E|X(t)|^p` and almost all sample paths are
`ρ`-continuous, then (i) holds." The proof note on p. 39 reduces this to the convergence
`X(tₙ) → X(t)` in `p`-th mean whenever `tₙ → t`, which follows from almost sure convergence and
convergence of the `p`-th absolute moments.

## Main declarations

* `tendsto_lintegral_enorm_sub_rpow`: if `Fₙ → f` almost everywhere and
  `∫ |Fₙ|^p → ∫ |f|^p < ∞` (`p > 0`), then `∫ |Fₙ − f|^p → 0` (Fatou's lemma applied to
  `2^p (|Fₙ|^p + |f|^p) − |Fₙ − f|^p`).
* `totallyBoundedLpPaths_of_compactSpace`: **the closing remark of Lemma 1.5.9**, for a tight
  Borel probability measure `ν` on `ℓ^∞(T)`.

## Deviations

The continuity of `t ↦ E|X(t)|^p` is stated for the `[0, ∞]`-valued moments, which are assumed
finite. The book proves (iii) ⇒ (i) through uniform continuity in `p`-th mean; here total
boundedness for `ρ_p` is obtained directly from compactness and pointwise continuity in `p`-th
mean, and the path condition of (i) holds for every tight law
(`ae_uniformContinuous_lpSemimetric`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

/-- **Convergence in `p`-th mean from almost sure convergence and convergence of `p`-th
moments** (`p > 0`): if `Fₙ → f` almost everywhere and `∫ |Fₙ|^p → ∫ |f|^p < ∞`, then
`∫ |Fₙ − f|^p → 0`. -/
theorem tendsto_lintegral_enorm_sub_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {F : ℕ → α → ℝ} {f : α → ℝ} (hF : ∀ n, Measurable (F n))
    (hf : Measurable f) (hlim : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (f a)))
    (hmom : Tendsto (fun n => ∫⁻ a, ‖F n a‖ₑ ^ p ∂μ) atTop (𝓝 (∫⁻ a, ‖f a‖ₑ ^ p ∂μ)))
    (hfin : ∫⁻ a, ‖f a‖ₑ ^ p ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ a, ‖F n a - f a‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  set c : ℝ≥0∞ := 2 ^ p with hc
  have hcne : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofNat_ne_top
  set I := ∫⁻ a, ‖f a‖ₑ ^ p ∂μ with hI
  have hmF : ∀ n, Measurable fun a => ‖F n a‖ₑ ^ p := fun n => (hF n).enorm.pow_const p
  have hmf : Measurable fun a => ‖f a‖ₑ ^ p := hf.enorm.pow_const p
  have hmD : ∀ n, Measurable fun a => ‖F n a - f a‖ₑ ^ p := fun n =>
    ((hF n).sub hf).enorm.pow_const p
  set B : ℕ → α → ℝ≥0∞ := fun n a => c * (‖F n a‖ₑ ^ p + ‖f a‖ₑ ^ p) with hBdef
  have hle : ∀ n a, ‖F n a - f a‖ₑ ^ p ≤ B n a := fun n a => by
    have := enorm_add_rpow_le (F n a) (-f a) hp.le
    simpa [sub_eq_add_neg, enorm_neg] using this
  set b : ℕ → ℝ≥0∞ := fun n => ∫⁻ a, B n a ∂μ with hbdef
  set A : ℝ≥0∞ := c * (I + I) with hA
  have hAne : A ≠ ∞ := ENNReal.mul_ne_top hcne (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)
  have hb : Tendsto b atTop (𝓝 A) := by
    have h1 : ∀ n, b n = c * (∫⁻ a, ‖F n a‖ₑ ^ p ∂μ + I) := fun n => by
      show ∫⁻ a, c * (‖F n a‖ₑ ^ p + ‖f a‖ₑ ^ p) ∂μ = _
      rw [lintegral_const_mul' _ _ hcne, lintegral_add_left (hmF n)]
    exact (ENNReal.Tendsto.const_mul (hmom.add tendsto_const_nhds) (Or.inr hcne)).congr
      fun n => (h1 n).symm
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ‖F n x - f x‖ₑ ^ p ∂μ with hadef
  have hab : ∀ n, a n ≤ b n := fun n => lintegral_mono fun x => hle n x
  -- Fatou's lemma for `B n − |F n − f|^p`
  have hfatou : A ≤ liminf (fun n => b n - a n) atTop := by
    have hG : ∀ᵐ x ∂μ, Tendsto (fun n => B n x - ‖F n x - f x‖ₑ ^ p) atTop
        (𝓝 (c * (‖f x‖ₑ ^ p + ‖f x‖ₑ ^ p))) := by
      filter_upwards [hlim] with x hx
      have h1 : Tendsto (fun n => ‖F n x‖ₑ ^ p) atTop (𝓝 (‖f x‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp (continuous_enorm.tendsto _ |>.comp hx)
      have h2 : Tendsto (fun n => ‖F n x - f x‖ₑ ^ p) atTop (𝓝 0) := by
        have : Tendsto (fun n => F n x - f x) atTop (𝓝 0) := by
          simpa using hx.sub_const (f x)
        have h3 := (ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp
          ((continuous_enorm.tendsto _).comp this)
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp] using h3
      have h4 : Tendsto (fun n => B n x) atTop (𝓝 (c * (‖f x‖ₑ ^ p + ‖f x‖ₑ ^ p))) :=
        ENNReal.Tendsto.const_mul (h1.add tendsto_const_nhds) (Or.inr hcne)
      simpa using ENNReal.Tendsto.sub h4 h2 (Or.inr ENNReal.zero_ne_top)
    calc A = ∫⁻ x, c * (‖f x‖ₑ ^ p + ‖f x‖ₑ ^ p) ∂μ := by
          rw [lintegral_const_mul' _ _ hcne, lintegral_add_left hmf]
      _ = ∫⁻ x, liminf (fun n => B n x - ‖F n x - f x‖ₑ ^ p) atTop ∂μ :=
          lintegral_congr_ae (hG.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x, (B n x - ‖F n x - f x‖ₑ ^ p) ∂μ) atTop :=
          lintegral_liminf_le fun n =>
            (measurable_const.mul ((hmF n).add hmf)).sub (hmD n)
      _ ≤ liminf (fun n => b n - a n) atTop := by
          refine liminf_le_liminf ?_
          filter_upwards [hb.eventually (gt_mem_nhds (lt_top_iff_ne_top.2 hAne))] with n hn
          rw [lintegral_sub (hmD n) ((hab n).trans_lt hn).ne (Eventually.of_forall (hle n))]
  -- conclusion
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hA0 : A = 0
  · rw [hA0] at hb
    filter_upwards [hb.eventually (ge_mem_nhds hε)] with n hn using (hab n).trans hn
  by_cases hεtop : ε = ∞
  · exact Eventually.of_forall fun n => hεtop ▸ le_top
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  have hδtop : δ ≠ ∞ := ENNReal.div_ne_top hεtop (by norm_num)
  have h1 : ∀ᶠ n in atTop, b n < A + δ :=
    hb.eventually (gt_mem_nhds (ENNReal.lt_add_right hAne hδ0.ne'))
  have h2 : ∀ᶠ n in atTop, A - δ < b n - a n :=
    eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self hAne hA0 hδ0.ne').trans_le hfatou)
  filter_upwards [h1, h2] with n hn1 hn2
  have hbn : b n ≠ ∞ := (hn1.trans_le le_top).ne
  calc a n = b n - (b n - a n) := (ENNReal.sub_sub_cancel hbn (hab n)).symm
    _ ≤ (A + δ) - (A - δ) := tsub_le_tsub hn1.le hn2.le
    _ ≤ ε := by
        rw [tsub_le_iff_right]
        calc A + δ ≤ (δ + (A - δ)) + δ := add_le_add le_add_tsub le_rfl
          _ = (A - δ) + ε := by rw [add_comm δ, add_assoc, ENNReal.add_halves]
          _ = ε + (A - δ) := add_comm _ _

variable {T : Type*} {ν : Measure (LInf T)}

/-- **The closing remark of Lemma 1.5.9** (p. 38): let `ν` be a tight Borel probability measure
on `ℓ^∞(T)` (the law of `X`), `p > 0`, and `ρ` a semimetric for which `T` is compact, the
`p`-th absolute moments `t ↦ E|X(t)|^p` are finite and `ρ`-continuous, and almost all paths are
`ρ`-continuous. Then (i) of Lemma 1.5.9 holds: `T` is totally bounded for `ρ_p` and almost all
paths are uniformly `ρ_p`-continuous. -/
theorem totallyBoundedLpPaths_of_compactSpace [IsProbabilityMeasure ν]
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    {p : ℝ} (hp : 0 < p) (m : PseudoMetricSpace T) (hT : letI := m; CompactSpace T)
    (hmom : letI := m; Continuous fun t => ∫⁻ z, ‖z t‖ₑ ^ p ∂ν)
    (hfin : ∀ t, ∫⁻ z, ‖z t‖ₑ ^ p ∂ν ≠ ∞)
    (hpath : ∀ᵐ z ∂ν, letI := m; Continuous fun t => z t) :
    TotallyBoundedLpPaths ν p := by
  let _ := m
  rw [totallyBoundedLpPaths_iff_totallyBounded hν]
  -- continuity in `p`-th mean at every point
  have hpt : ∀ t, Tendsto (fun s => incMoment ν p s t) (𝓝 t) (𝓝 0) := by
    intro t
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    have := tendsto_lintegral_enorm_sub_rpow (μ := ν) hp
      (F := fun n z => z (s n)) (f := fun z => z t)
      (fun n => (continuous_apply_linf (s n)).measurable) (continuous_apply_linf t).measurable
      (hpath.mono fun z hz => (hz.tendsto t).comp hs) ((hmom.tendsto t).comp hs) (hfin t)
    exact this
  intro ε hε
  have hδ := rpow_max_pos hε p
  have hnb : ∀ t, ∀ᶠ s in 𝓝 t, incMoment ν p s t < ε ^ max p 1 := fun t =>
    (hpt t).eventually (gt_mem_nhds hδ)
  choose U hUδ hUo hUt using fun t => (_root_.eventually_nhds_iff.1 (hnb t))
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun t _ => mem_iUnion.2 ⟨t, hUt t⟩)
  refine ⟨F, F.finite_toSet, fun s => ?_⟩
  obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.1 (hF (mem_univ s))
  exact ⟨a, ha, (lpSemimetric_lt_iff ν p s a _).2 (hUδ a s hsa)⟩

/-- Non-vacuity of `tendsto_lintegral_enorm_sub_rpow`: `Fₙ = 1/(n+1) → 0` under a point mass,
with `p = 1`. -/
example : Tendsto (fun n : ℕ => ∫⁻ _ : Unit, ‖(1 / ((n : ℝ) + 1)) - 0‖ₑ ^ (1 : ℝ)
    ∂Measure.dirac ()) atTop (𝓝 0) :=
  tendsto_lintegral_enorm_sub_rpow (μ := Measure.dirac ()) one_pos
    (F := fun n _ => 1 / ((n : ℝ) + 1)) (f := fun _ => 0) (fun _ => measurable_const)
    measurable_const (Eventually.of_forall fun _ => tendsto_one_div_add_atTop_nhds_zero_nat)
    (by
      simp only [lintegral_dirac, ENNReal.rpow_one]
      have := (continuous_enorm.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using this)
    (by simp)

/-- Non-vacuity of `totallyBoundedLpPaths_of_compactSpace`: the point mass at `0` in `ℓ^∞(T)`
for a one-point `T`. -/
example : TotallyBoundedLpPaths (Measure.dirac (0 : LInf Unit)) 1 :=
  totallyBoundedLpPaths_of_compactSpace
    (fun ε hε => ⟨{0}, isCompact_singleton, by
      rw [Measure.dirac_apply_of_mem (mem_singleton _)]
      exact ENNReal.ofReal_le_one.2 (by linarith)⟩)
    one_pos inferInstance inferInstance continuous_of_discreteTopology
    (fun t => by simp) (Eventually.of_forall fun _ => continuous_of_discreteTopology)

end EmpiricalProcess
