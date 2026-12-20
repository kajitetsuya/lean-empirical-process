/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableULLN

/-!
# Shrinking P-measurable classes under ambient uniform entropy

A localized class uses the measurable cover of the centered squared deviation of its
ambient class as a radius majorant. Thus the localized class and the ambient squared class
are the distinct P-measurability hypotheses. No measurability of a localized squared subclass
is inferred. Taking the ambient and localized classes equal gives the arbitrary P-measurable
case of Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open RandomEmpirical
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem empirical_radius_le_sq_deviation (P : Measure 𝒳) [IsProbabilityMeasure P]
    {D G : Set (𝒳 → ℝ)} (hDG : D ⊆ G) (hm : ∀ f ∈ G, Measurable f)
    {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (hGF : ∀ f ∈ G, ∀ z, |f z| ≤ F z)
    {B : ℝ≥0∞} (hB : ∀ f ∈ D, eLpNorm f 2 P ≤ B) {n : ℕ} (hn : 0 < n)
    (y : Fin n → 𝒳) :
    (⨆ f ∈ D, eLpNorm f 2 (empiricalMeasure y)) ≤
      (B ^ (2 : ℝ) + empiricalSup P ((fun f z => f z ^ 2) '' G) n y) ^ (2 : ℝ)⁻¹ := by
  refine iSup₂_le fun f hf => (ENNReal.le_rpow_inv_iff two_pos).2 ?_
  have hfm := hm f (hDG hf)
  have hf2 : MemLp f 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_mono_real hfm.aestronglyMeasurable (hGF f (hDG hf))).trans_lt hF2.eLpNorm_lt_top
  have hiN := integrable_empiricalMeasure y (hfm.pow_const 2)
  rw [eLpNorm_rpow_two_eq_ofReal_integral hfm hiN,
    integral_empiricalMeasure y (hfm.pow_const 2)]
  let m := ∫ z, f z ^ 2 ∂P
  have hmB : ENNReal.ofReal m ≤ B ^ (2 : ℝ) := by
    rw [← eLpNorm_rpow_two_eq_ofReal_integral hfm hf2.integrable_sq]
    exact ENNReal.rpow_le_rpow (hB f hf) (by norm_num)
  have hs : ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)‖ₑ ≤
      empiricalSup P ((fun f z => f z ^ 2) '' G) n y :=
    le_iSup₂_of_le (fun z => f z ^ 2) ⟨f, hDG hf, rfl⟩ le_rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℝ)⁻¹ * ∑ i, f (y i) ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m) + m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul, sub_add_cancel]
  rw [he]
  calc ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m) + m)
      ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)) + ENNReal.ofReal m :=
        ENNReal.ofReal_add_le
    _ ≤ ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) ^ 2 - m)‖ₑ + B ^ (2 : ℝ) := by
      gcongr
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl hs

private theorem exists_eventually_entropy_insert_zero_bound
    {G : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ}
    (hm : ∀ n, ∀ f ∈ G n, Measurable f) (hFm : ∀ n, Measurable (F n))
    (hF0 : ∀ n z, 0 ≤ F n z) (hGF : ∀ n, ∀ f ∈ G n, ∀ z, |f z| ≤ F n z)
    (hJ : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (G n) (F n) (δ n)) atTop (𝓝 0)) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ᶠ n in atTop,
      uniformEntropyIntegral (insert 0 (G n)) (F n) 1 ≤ B := by
  have hJi : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (insert 0 (G n)) (F n) (δ n)) atTop (𝓝 0) :=
    fun δ hδ hlim => tendsto_uniformEntropyIntegral_insert_zero hm hFm hF0 hGF hlim
      (hJ δ hδ hlim)
  obtain ⟨τ₀, hτ₀, hev⟩ := exists_pos_eventually_of_forall_tendsto_zero
    (Q := fun n τ => uniformEntropyIntegral (insert 0 (G n)) (F n) τ ≤ 1)
    (fun δ hδ hlim => ENNReal.tendsto_nhds_zero.1 (hJi δ hδ hlim) 1 zero_lt_one)
  let τ := min τ₀ 1
  have hτ : 0 < τ := lt_min hτ₀ one_pos
  refine ⟨ENNReal.ofReal (1 / τ), ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hev] with n hn
  have hnτ : uniformEntropyIntegral (insert 0 (G n)) (F n) τ ≤ 1 :=
    (uniformEntropyIntegral_mono _ _ (min_le_left _ _)).trans hn
  have ha : 1 ≤ 1 / τ := by
    rw [le_div_iff₀ hτ]
    simpa only [one_mul] using (min_le_right τ₀ (1 : ℝ))
  have h := uniformEntropyIntegral_mul_le (insert 0 (G n)) (F n) ha τ
  rw [show 1 / τ * τ = (1 : ℝ) by field_simp] at h
  refine h.trans ?_
  calc
    _ = uniformEntropyIntegral (insert 0 (G n)) (F n) τ * ENNReal.ofReal (1 / τ) :=
      mul_comm _ _
    _ ≤ 1 * ENNReal.ofReal (1 / τ) := mul_le_mul_left hnτ _
    _ = _ := one_mul _

/-- An ambient/local extension of Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574).
The local
classes are P-measurable; only the ambient squared classes require P-measurability.
Uniform entropy and Lindeberg envelopes belong to the ambient classes, and the population
L₂ radii of the local classes vanish. The conclusion is a literal outer mean, without an
essential supremum or countable approximating subclass. The entropy is the library packing/
`ψ₂⁻¹` integral; the envelope bound holds for all `n`, and the Lindeberg tail is strict,
as in the existing library version. -/
theorem tendsto_outerLIntegral_empProcSup_of_pMeasurable_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] {D G : ℕ → Set (𝒳 → ℝ)}
    {F : ℕ → 𝒳 → ℝ} (hDG : ∀ n, D n ⊆ G n)
    (hD : ∀ n, IsPMeasurableClass P (D n)) (hm : ∀ n, ∀ f ∈ G n, Measurable f)
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' G n))
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hGF : ∀ n, ∀ f ∈ G n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < F n z}.indicator (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
        atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (G n) (F n) (δ n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => ⨆ f ∈ D n, eLpNorm f 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y)) atTop (𝓝 0) := by
  let Pn (n : ℕ) := Measure.pi fun _ : Fin n => P
  let B (n : ℕ) := ⨆ f ∈ D n, eLpNorm f 2 P
  let U (n : ℕ) := empiricalSup P ((fun f z => f z ^ 2) '' G n) n
  let ρ (n : ℕ) (y : Fin n → 𝒳) : ℝ≥0∞ :=
    (B n ^ (2 : ℝ) + measurableCover (Pn n) (U n) y) ^ (2 : ℝ)⁻¹
  have hρ : ∀ n, Measurable (ρ n) := fun n =>
    (measurable_const.add (measurable_measurableCover _ _)).pow_const _
  have hInt : ∀ n, (∫⁻ y, ρ n y ^ (2 : ℝ) ∂Pn n) =
      B n ^ (2 : ℝ) + outerLIntegral (Pn n) (U n) := by
    intro n
    simp_rw [ρ, ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      outerLIntegral_eq_lintegral_measurableCover]
  obtain ⟨J₁, hJ₁, hevJ⟩ := exists_eventually_entropy_insert_zero_bound hm hFm hF0 hGF hJ
  have hU := tendsto_outerLIntegral_empiricalSup_sqImage_of_uniformEntropy_lindeberg P
    hSq hm hFm hF0 hGF hF2 hLind hJ₁ hevJ
  have hE : Tendsto (fun n => ∫⁻ y, ρ n y ^ (2 : ℝ) ∂Pn n) atTop (𝓝 0) := by
    simp_rw [hInt]
    simpa only [B, show (0 : ℝ≥0∞) ^ (2 : ℝ) = 0 by norm_num, add_zero] using
      (hB.ennrpow_const (2 : ℝ)).add hU
  let s (n : ℕ) := (∫⁻ y, ρ n y ^ (2 : ℝ) ∂Pn n) ^ (2 : ℝ)⁻¹
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, show (0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ = 0 by norm_num] using
      hE.ennrpow_const (2 : ℝ)⁻¹
  have hsR : Tendsto (fun n => (s n).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
    change Tendsto (fun n => (s n).toReal) atTop (𝓝 ((0 : ℝ≥0∞).toReal)) at h
    simpa only [ENNReal.toReal_zero] using h
  let τ (n : ℕ) : ℝ := (s n).toReal + 1 / ((n : ℝ) + 1)
  have hτ : ∀ n, 0 < τ n := fun n =>
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp hnR
      change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) at h
      simpa only [one_div] using h
    simpa only [τ, add_zero] using hsR.add hi
  have hJτ := hJ (fun n => 2 * τ n) (fun n => by positivity)
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hτlim)
  have hφ : Tendsto (fun n => ENNReal.ofReal (τ n) +
      rademacherConst * uniformEntropyIntegral (G n) (F n) (2 * τ n)) atTop (𝓝 0) := by
    have hτR : Tendsto (fun n => ENNReal.ofReal (τ n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hτlim
    simpa only [mul_zero, add_zero] using hτR.add
      (ENNReal.Tendsto.const_mul (a := (rademacherConst : ℝ≥0∞)) hJτ
        (Or.inr ENNReal.coe_ne_top))
  have hbound : Tendsto (fun n => 2 * (ENNReal.ofReal (τ n) +
      rademacherConst * uniformEntropyIntegral (G n) (F n) (2 * τ n)) *
      (ENNReal.ofReal C + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (b := ENNReal.ofReal C + 1)
      (ENNReal.Tendsto.const_mul (a := 2) hφ (Or.inr ENNReal.ofNat_ne_top))
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hs.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num)),
    eventually_gt_atTop 0] with n hsn hn
  have hst : s n ≠ ∞ := ne_top_of_lt hsn
  have hsτ : s n ≤ ENNReal.ofReal (τ n) := by
    rw [← ENNReal.ofReal_toReal hst]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  have hratio : s n / ENNReal.ofReal (τ n) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa only [one_mul] using hsτ)
  have hF2n : MemLp (F n) 2 P := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hF2 n).trans_lt ENNReal.ofReal_lt_top)
  have hFi := hF2n.integrable one_le_two
  have hi : ∀ f ∈ D n, Integrable f P := fun f hf =>
    hFi.mono' ((hD n).1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hGF n f (hDG n hf) z)
  have hσρ : ∀ y : Fin n → 𝒳, (⨆ f ∈ D n, eLpNorm f 2 (empiricalMeasure y)) ≤ ρ n y := by
    intro y
    refine (empirical_radius_le_sq_deviation P (B := B n) (hDG n) (hm n) hF2n (hGF n)
      (fun f hf => le_iSup₂_of_le (f := fun g (_ : g ∈ D n) => eLpNorm g 2 P)
        f hf le_rfl) hn y).trans ?_
    exact ENNReal.rpow_le_rpow (add_le_add le_rfl (le_measurableCover (Pn n) (U n) y))
      (by norm_num)
  have h := outerLIntegral_empProcSup_le_of_radius_majorant P (hD n) hi (hFm n)
    (fun f hf => hGF n f (hDG n hf)) hn (hρ n).aemeasurable hσρ (hτ n)
  have hFC := hF2 n
  refine h.trans ?_
  change 2 * ((_ + rademacherConst * uniformEntropyIntegral (D n) (F n) (2 * τ n)) *
    (_ + s n / ENNReal.ofReal (τ n))) ≤ _
  calc
    _ ≤ 2 * ((ENNReal.ofReal (τ n) +
        rademacherConst * uniformEntropyIntegral (G n) (F n) (2 * τ n)) *
        (ENNReal.ofReal C + 1)) := by
      gcongr
      exact uniformEntropyIntegral_mono_set (hDG n) _ _
    _ = _ := by ring

private theorem tendsto_measure_exists_empProc_of_outerMean (P : Measure 𝒳)
    [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)}
    (hM : Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y)) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, x < |empProc P f y|}) atTop (𝓝 0) := by
  have hc : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  have hb : Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun y => empProcSup P (D n) y) / ENNReal.ofReal x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_mul] using ENNReal.Tendsto.mul_const
      (b := (ENNReal.ofReal x)⁻¹) hM (Or.inr (ENNReal.inv_ne_top.2 hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) hb
    (fun _ => zero_le) (fun n => ?_)
  refine (measure_mono fun y hy => ?_).trans
    (measure_lt_le_outerLIntegral_div _ _ hc ENNReal.ofReal_ne_top)
  obtain ⟨f, hf, hfx⟩ := hy
  exact ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hfx)).2 hfx).trans_le
    (le_iSup₂ (f := fun f (_ : f ∈ D n) => ENNReal.ofReal |empProc P f y|) f hf)

/-- Lemma 3.13.13 (van der Vaart and Wellner (2023), p. 574), uniform-entropy conclusion for
arbitrary P-measurable classes on an
actual iid sample, in the more general ambient/local form. Local classes and ambient
squared classes are explicitly P-measurable. Literal supremum exceedance probabilities
converge to zero; no pointwise separability or essential supremum is substituted. The
packing/`ψ₂⁻¹` entropy integral, strict tail and all-`n` envelope bound follow the library
conventions stated in the outer-mean theorem. -/
theorem tendsto_measure_sup_empProc_of_pMeasurable_uniformEntropy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure 𝒳) [IsProbabilityMeasure P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {D G : ℕ → Set (𝒳 → ℝ)} {F : ℕ → 𝒳 → ℝ} (hDG : ∀ n, D n ⊆ G n)
    (hD : ∀ n, IsPMeasurableClass P (D n)) (hm : ∀ n, ∀ f ∈ G n, Measurable f)
    (hSq : ∀ n, IsPMeasurableClass P ((fun f z => f z ^ 2) '' G n))
    (hFm : ∀ n, Measurable (F n)) (hF0 : ∀ n z, 0 ≤ F n z)
    (hGF : ∀ n, ∀ f ∈ G n, ∀ z, |f z| ≤ F n z) {C : ℝ}
    (hF2 : ∀ n, eLpNorm (F n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < F n z}.indicator (fun z => ENNReal.ofReal (F n z ^ 2)) z ∂P)
        atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (G n) (F n) (δ n)) atTop (𝓝 0))
    (hB : Tendsto (fun n => ⨆ f ∈ D n, eLpNorm f 2 P) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ f ∈ D n,
      x < |empProc P f (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  have hM := tendsto_outerLIntegral_empProcSup_of_pMeasurable_uniformEntropy P hDG hD hm hSq
    hFm hF0 hGF hF2 hLind hJ hB
  have hp := tendsto_measure_exists_empProc_of_outerMean P hM hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => zero_le) (fun n => ?_)
  let Y : Ω → Fin n → 𝒳 := fun ω i => X i ω
  let A : Set (Fin n → 𝒳) := {y | ∃ f ∈ D n, x < |empProc P f y|}
  have hY : Measurable Y := measurable_pi_iff.2 fun i => hX i
  have h := Measure.le_map_apply (μ := μ) hY.aemeasurable A
  rw [map_sample_eq_pi hX hind hlaw n] at h
  exact h

end EmpiricalProcess
