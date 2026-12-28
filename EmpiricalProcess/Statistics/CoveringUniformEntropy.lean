/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyDiscrete
import EmpiricalProcess.Donsker.PartialSum
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableComposition
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableRate

/-!
# Source open-covering uniform entropy

Definition 2.1.5 of van der Vaart and Wellner (2023), p. 132, uses open balls
and external centers. The footnote on p. 133 takes measurable finite-norm
functions as centers. The definitions here use centers in L2(Q), not necessarily
in the indexed class. Infinite covering numbers retain infinite entropy.
The uniform integral on p. 330 keeps its supremum outside the integral.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open RandomEmpirical
open scoped ENNReal NNReal

private noncomputable def openCoveringNumber {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (A : Set X) : ℕ∞ :=
  ⨅ (C : Set X) (_ : ∀ x ∈ A, ∃ y ∈ C, edist x y < ε), C.encard

private theorem packing_two_mul_le_openCovering {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (A : Set X) : Metric.packingNumber (2 * ε) A ≤ openCoveringNumber ε A := by
  refine (Metric.packingNumber_two_mul_le_externalCoveringNumber ε A).trans ?_
  refine le_iInf fun C => le_iInf fun hC => ?_
  apply Metric.IsCover.externalCoveringNumber_le_encard
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hC x hx
  exact ⟨y, hy, hxy.le⟩

private theorem openCovering_two_mul_le_packing {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} (hε : 0 < ε) (A : Set X) :
    openCoveringNumber (2 * ε) A ≤ Metric.packingNumber ε A := by
  by_cases htop : Metric.packingNumber ε A = ⊤
  · rw [htop]
    exact le_top
  let C := Metric.maximalSeparatedSet ε A
  have hc : ∀ x ∈ A, ∃ y ∈ C, edist x y < (2 * ε : ℝ≥0) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet htop hx
    refine ⟨y, hy, hxy.trans_lt ?_⟩
    have he : ε < 2 * ε := by simpa only [two_mul] using lt_add_of_pos_right ε hε
    exact_mod_cast he
  have h : openCoveringNumber (2 * ε) A ≤ C.encard := iInf₂_le _ hc
  simpa only [C, Metric.encard_maximalSeparatedSet htop] using h

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private noncomputable def classToLp (Q : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (f : 𝒳 → ℝ) : Lp ℝ 2 Q := by
  classical
  exact if hf : f ∈ 𝓕 then (h𝓕 f hf).toLp f else 0

private theorem packingNumber_classToLp (Q : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (ε : ℝ≥0) :
    lpPackingNumber 2 Q ε 𝓕 = Metric.packingNumber ε
      (range fun f : {f // f ∈ 𝓕} => (h𝓕 f.1 f.2).toLp f.1) := by
  let v := classToLp Q 𝓕 h𝓕
  have hv : ∀ f (hf : f ∈ 𝓕), v f = (h𝓕 f hf).toLp f := by
    intro f hf
    simp only [v, classToLp, dite_eq_left hf]
  have hd : ∀ f ∈ 𝓕, ∀ g ∈ 𝓕, edist (v f) (v g) = eLpNorm (f - g) 2 Q := by
    intro f hf g hg
    rw [hv f hf, hv g hg, Lp.edist_toLp_toLp]
  have he : v '' 𝓕 = range (fun f : {f // f ∈ 𝓕} => (h𝓕 f.1 f.2).toLp f.1) := by
    ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨f, hf⟩, (hv f hf).symm⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f.1, f.2, hv f.1 f.2⟩
  apply le_antisymm
  · rw [← he]
    refine iSup_le fun S => iSup_le fun hS => iSup_le fun hsep => ?_
    have hinj : InjOn v S := by
      intro f hf g hg hfg
      by_contra hne
      have h := hsep hf hg hne
      change (ε : ℝ≥0∞) < eLpNorm (f - g) 2 Q at h
      rw [← hd f (hS hf) g (hS hg), hfg, edist_self] at h
      exact (not_lt_of_ge bot_le) h
    rw [← hinj.encard_image]
    refine le_iSup_of_le (v '' S) (le_iSup_of_le (image_mono hS)
      (le_iSup_of_le ?_ le_rfl))
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne
    rw [hd f (hS hf) g (hS hg)]
    exact hsep hf hg (fun h => hne (congrArg v h))
  · exact packingNumber_range_toLp_le (fun f : {f // f ∈ 𝓕} => h𝓕 f.1 f.2)
      (fun f => f.2) ε

/-- Definition 2.1.5 (van der Vaart and Wellner (2023), pp. 132–133): open
external L2(Q) covering number, with centers in the space of measurable
finite-norm equivalence classes. Every indexed function has finite L2 norm. -/
noncomputable def lpOpenCoveringNumber (Q : Measure 𝒳) (𝓕 : Set (𝒳 → ℝ))
    (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (ε : ℝ≥0) : ℕ∞ :=
  openCoveringNumber ε (range fun f : {f // f ∈ 𝓕} => (h𝓕 f.1 f.2).toLp f.1)

/-- The packing/covering comparison of p. 147, for the source's open external
balls of Definition 2.1.5 (p. 132). The doubled radius avoids a closed-ball convention. -/
theorem lpPackingNumber_two_mul_le_lpOpenCoveringNumber (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (ε : ℝ≥0) :
    lpPackingNumber 2 Q (2 * ε : ℝ≥0) 𝓕 ≤ lpOpenCoveringNumber Q 𝓕 h𝓕 ε := by
  rw [packingNumber_classToLp Q 𝓕 h𝓕 (2 * ε)]
  exact packing_two_mul_le_openCovering _ _

/-- The reverse comparison of p. 147, for the source's open external balls
(Definition 2.1.5, p. 132), at a strictly positive radius. -/
theorem lpOpenCoveringNumber_two_mul_le_lpPackingNumber (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) {ε : ℝ≥0} (hε : 0 < ε) :
    lpOpenCoveringNumber Q 𝓕 h𝓕 (2 * ε) ≤ lpPackingNumber 2 Q ε 𝓕 := by
  rw [packingNumber_classToLp Q 𝓕 h𝓕 ε]
  exact openCovering_two_mul_le_packing hε _

private theorem youngInv_le_entropyIntegrand (N : ℕ∞) :
    youngInv (psiExp 2) (N : ℝ≥0∞) ≤ entropyIntegrand N := by
  by_cases hN : N = ⊤
  · simp [hN, entropyIntegrand]
  lift N to ℕ using hN with n
  rw [ENat.toENNReal_coe]
  rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top n)]
  simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
    ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc Real.log (1 + n) ≤ Real.log (Real.exp 1 * n) :=
      Real.log_le_log (by positivity) (by nlinarith)
    _ = 1 + Real.log n := by rw [Real.log_mul (Real.exp_ne_zero _) hn0.ne', Real.log_exp]

private theorem entropyIntegrand_le_one_add_youngInv (N : ℕ∞) :
    entropyIntegrand N ≤ 1 + youngInv (psiExp 2) (N : ℝ≥0∞) := by
  by_cases hN : N = ⊤
  · simp [hN, entropyIntegrand]
  lift N to ℕ using hN with n
  rw [ENat.toENNReal_coe]
  rw [youngInv_psiExp one_le_two (ENNReal.natCast_ne_top n)]
  simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
    ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log (n : ℝ) ≤ Real.log (1 + (n : ℝ)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  calc Real.sqrt (1 + Real.log (n : ℝ)) ≤ Real.sqrt (1 + Real.log (1 + (n : ℝ))) :=
      Real.sqrt_le_sqrt (by linarith)
    _ ≤ Real.sqrt 1 + Real.sqrt (Real.log (1 + (n : ℝ))) :=
      sqrt_add_le_add_sqrt zero_le_one
        (Real.log_nonneg (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith))
    _ = _ := by rw [Real.sqrt_one]

/-- The source covering integral at a law Q (van der Vaart and Wellner (2023),
p. 330), with open external L2 centers and sqrt(1+log N). The normalization
is used with positive finite envelope norm. An infinite covering number has
infinite entropy; the empty class is assigned integrand one. -/
noncomputable def measureCoveringEntropyIntegral (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ)
    (Q : Measure 𝒳) (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioc 0 δ, entropyIntegrand (lpOpenCoveringNumber Q 𝓕 h𝓕
    (u * (eLpNorm F 2 Q).toReal).toNNReal)

/-- The source outside-sup covering integral on the finitely discrete
probability laws of p. 330, with open external L2 centers (pp. 132–133).
Measurable real functions have finite L2 norm under every such law, and
the measurable real normalization function has finite norm. Laws with zero
normalizer are excluded. For nonempty classes, or with the same empty-class
convention, the full source supremum over discrete laws dominates this
finitely discrete subfamily. -/
noncomputable def finitelyDiscreteCoveringEntropyIntegral (𝓕 : Set (𝒳 → ℝ))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (F : 𝒳 → ℝ) (_hFm : Measurable F) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure 𝒳) (hQ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F 2 Q ≠ 0), measureCoveringEntropyIntegral 𝓕 F Q
      (fun f hf => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (h𝓕m f hf)
        two_ne_zero ENNReal.ofNat_ne_top)) δ

private theorem doubled_half_radius (u a : ℝ) :
    2 * (u / 2 * a).toNNReal = (u * a).toNNReal := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  change 2 * ENNReal.ofReal (u / 2 * a) = ENNReal.ofReal (u * a)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem setLIntegral_comp_half (g : ℝ → ℝ≥0∞) (δ : ℝ) :
    ∫⁻ u in Ioc 0 δ, g (u / 2) = 2 * ∫⁻ u in Ioc 0 (δ / 2), g u := by
  nth_rw 1 [show δ = 2 * (δ / 2) by ring]
  rw [setLIntegral_Ioc_mul_left two_pos]
  simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

private theorem measureEntropyIntegral_le_covering (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) (F : 𝒳 → ℝ) (δ : ℝ) :
    measureEntropyIntegral 𝓕 F Q δ ≤
      2 * measureCoveringEntropyIntegral 𝓕 F Q h𝓕 (δ / 2) := by
  let a := (eLpNorm F 2 Q).toReal
  let g : ℝ → ℝ≥0∞ := fun u => entropyIntegrand
    (lpOpenCoveringNumber Q 𝓕 h𝓕 (u * a).toNNReal)
  have hpt : ∀ u : ℝ, youngInv (psiExp 2)
      (lpPackingNumber 2 Q ((u * a).toNNReal : ℝ≥0∞) 𝓕) ≤ g (u / 2) := by
    intro u
    have h := lpPackingNumber_two_mul_le_lpOpenCoveringNumber Q 𝓕 h𝓕 (u / 2 * a).toNNReal
    rw [doubled_half_radius] at h
    exact (youngInv_mono _ (ENat.toENNReal_le.2 h)).trans (youngInv_le_entropyIntegrand _)
  calc measureEntropyIntegral 𝓕 F Q δ ≤ ∫⁻ u in Ioc 0 δ, g (u / 2) :=
      lintegral_mono hpt
    _ = 2 * ∫⁻ u in Ioc 0 (δ / 2), g u := setLIntegral_comp_half g δ

private theorem measureCoveringEntropyIntegral_le (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕 : ∀ f ∈ 𝓕, MemLp f 2 Q) {F : 𝒳 → ℝ}
    (hFt : eLpNorm F 2 Q ≠ ⊤) (hF0 : eLpNorm F 2 Q ≠ 0) (δ : ℝ) :
    measureCoveringEntropyIntegral 𝓕 F Q h𝓕 δ ≤
      ENNReal.ofReal δ + 2 * measureEntropyIntegral 𝓕 F Q (δ / 2) := by
  let a := (eLpNorm F 2 Q).toReal
  have ha : 0 < a := ENNReal.toReal_pos hF0 hFt
  let g : ℝ → ℝ≥0∞ := fun u => youngInv (psiExp 2)
    (lpPackingNumber 2 Q ((u * a).toNNReal : ℝ≥0∞) 𝓕)
  have hpt : ∀ u ∈ Ioc (0 : ℝ) δ, entropyIntegrand
      (lpOpenCoveringNumber Q 𝓕 h𝓕 (u * a).toNNReal) ≤ 1 + g (u / 2) := by
    intro u hu
    have hu0 := hu.1
    have hε : 0 < (u / 2 * a).toNNReal := Real.toNNReal_pos.2 (by positivity)
    have h := lpOpenCoveringNumber_two_mul_le_lpPackingNumber Q 𝓕 h𝓕 hε
    rw [doubled_half_radius] at h
    exact (entropyIntegrand_mono h).trans (entropyIntegrand_le_one_add_youngInv _)
  calc measureCoveringEntropyIntegral 𝓕 F Q h𝓕 δ ≤
        ∫⁻ u in Ioc 0 δ, 1 + g (u / 2) := setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal δ + ∫⁻ u in Ioc 0 δ, g (u / 2) := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, one_mul]
    _ = ENNReal.ofReal δ + 2 * ∫⁻ u in Ioc 0 (δ / 2), g u := by
      rw [setLIntegral_comp_half]

/-- The source open external covering integral controls the strict-packing
library integral (van der Vaart and Wellner (2023), pp. 132–133, 147 and 330).
The source-shaped supremum here runs over finitely discrete probability laws;
no same-radius equality or exchange of supremum and integral is used. -/
theorem uniformEntropyIntegral_le_covering (𝓕 : Set (𝒳 → ℝ))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (δ : ℝ) :
    uniformEntropyIntegral 𝓕 F δ ≤
      2 * finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm (δ / 2) := by
  rw [← finitelyDiscreteUniformEntropyIntegral_eq 𝓕 hFm δ]
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hP => iSup_le fun hF0 => ?_
  have hm : ∀ f ∈ 𝓕, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (h𝓕m f hf) two_ne_zero ENNReal.ofNat_ne_top)
  refine (measureEntropyIntegral_le_covering Q 𝓕 hm F δ).trans ?_
  apply mul_le_mul_right
  exact le_iSup_of_le Q (le_iSup_of_le hQ (le_iSup_of_le hP (le_iSup_of_le hF0 le_rfl)))

/-- The reverse source/library entropy comparison (pp. 132–133, 147 and 330),
with a safe doubled-radius open-ball conversion and the explicit base-point
term delta. Infinite covering numbers are handled in extended values. -/
theorem finitelyDiscreteCoveringEntropyIntegral_le (𝓕 : Set (𝒳 → ℝ))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F) (δ : ℝ) :
    finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm δ ≤
      ENNReal.ofReal δ + 2 * uniformEntropyIntegral 𝓕 F (δ / 2) := by
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hP => iSup_le fun hF0 => ?_
  have hm : ∀ f ∈ 𝓕, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (h𝓕m f hf) two_ne_zero ENNReal.ofNat_ne_top)
  exact (measureCoveringEntropyIntegral_le Q 𝓕 hm
    (hQ.eLpNorm_ne_top hFm two_ne_zero ENNReal.ofNat_ne_top) hF0 δ).trans
      (add_le_add le_rfl (mul_le_mul_right
        (measureEntropyIntegral_le_uniformEntropyIntegral hQ hFm hF0 𝓕 (δ / 2)) 2))

private theorem coveringEntropy_mono (𝓕 : Set (𝒳 → ℝ))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (F : 𝒳 → ℝ) (hFm : Measurable F)
    {δ δ' : ℝ} (h : δ ≤ δ') :
    finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm δ ≤
      finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm δ' :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    lintegral_mono_set (Ioc_subset_Ioc_right h)

/-- Finite source open-covering entropy at one (van der Vaart and Wellner
(2023), p. 330) implies finite library strict-packing entropy at one.
For nonempty classes, or with the same empty-class convention, this hypothesis
is implied by finiteness of the full source supremum. -/
theorem uniformEntropyIntegral_ne_top_of_covering (𝓕 : Set (𝒳 → ℝ))
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hJ : finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm 1 ≠ ⊤) :
    uniformEntropyIntegral 𝓕 F 1 ≠ ⊤ := by
  have hhalf : finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm (1 / 2) ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (coveringEntropy_mono 𝓕 h𝓕m F hFm (by norm_num))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hhalf)
    (uniformEntropyIntegral_le_covering 𝓕 h𝓕m hFm 1)

/-- Small-radius continuity of the source-shaped outside-sup open-covering
integral (van der Vaart and Wellner (2023), p. 330), from its finiteness at one.
The supremum remains outside the integral, and no countable approximation is assumed. -/
theorem tendsto_finitelyDiscreteCoveringEntropyIntegral_zero
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hJ : finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm 1 ≠ ⊤) :
    Tendsto (finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m F hFm)
      (𝓝[>] 0) (𝓝 0) := by
  have hj := tendsto_uniformEntropyIntegral_zero_of_ne_top hFm
    (uniformEntropyIntegral_ne_top_of_covering 𝓕 h𝓕m hFm hJ)
  have hhalf : Tendsto (fun δ : ℝ => δ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have h : Tendsto (fun δ : ℝ => δ / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_id.div_const (2 : ℝ) :
          Tendsto (fun δ : ℝ => δ / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)))
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun δ hδ => by
        change 0 < δ / 2
        exact div_pos hδ two_pos
  have hid : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  have h := hid.add (ENNReal.Tendsto.const_mul (a := 2) (hj.comp hhalf)
    (Or.inr ENNReal.ofNat_ne_top))
  simp only [mul_zero, add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (finitelyDiscreteCoveringEntropyIntegral_le 𝓕 h𝓕m hFm)

/-- Theorem 2.14.2 (van der Vaart and Wellner (2023), pp. 331–332), for genuine
P-measurable classes and squared classes, with the source open external covering
integral of p. 330. The explicit base-point term and constants retain the
library's diameter convention; actual centered suprema keep outer means. -/
theorem outerLIntegral_empProcSup_le_of_pMeasurable_coveringEntropy_variance
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (h𝓕 : IsPMeasurableClass P 𝓕)
    (hSq : IsPMeasurableClass P ((fun f z => f z ^ 2) '' 𝓕))
    (hFm : Measurable F) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hF1 : ∀ z, |F z| ≤ 1) (hF0 : eLpNorm F 2 P ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ f ∈ 𝓕, eLpNorm f 2 P ≤ ENNReal.ofReal δ * eLpNorm F 2 P)
    {n : ℕ} (hn : 0 < n) :
    let Ψ := ENNReal.ofReal δ + rademacherConst *
      (2 * finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕.1 F hFm δ)
    outerLIntegral (Measure.pi fun _ : Fin n => P) (fun y => empProcSup P 𝓕 y) ≤
      4 * Ψ * (1 + 8 * Ψ / (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P)) *
        eLpNorm F 2 P := by
  have h := outerLIntegral_empProcSup_le_of_pMeasurable_uniformEntropy_variance P
    h𝓕 hSq h𝓕.1 hFm h𝓕F hF1 hF0 hδ hvar hn
  have hc := uniformEntropyIntegral_le_covering 𝓕 h𝓕.1 hFm (2 * δ)
  simp only [mul_div_cancel_left₀ δ two_ne_zero] at hc
  refine h.trans ?_
  change 4 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) *
      (1 + 8 * (ENNReal.ofReal δ + rademacherConst * uniformEntropyIntegral 𝓕 F (2 * δ)) /
        (ENNReal.ofReal (δ ^ 2 * Real.sqrt n) * eLpNorm F 2 P)) * eLpNorm F 2 P ≤ _
  gcongr

/-- Lemma 3.13.14 (van der Vaart and Wellner (2023), p. 575), from finite
source open external covering entropy at one (p. 330). Actual composed differences
and their squares are explicitly P-measurable under the input law. No Lipschitz
condition or countable pointwise approximation is assumed. The finite-discrete
source supremum is enough; for nonempty classes, or with the same empty-class
convention, the full source entropy hypothesis therefore suffices. -/
theorem tendsto_measure_sup_empProc_comp_of_pMeasurable_coveringEntropy
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    (P : Measure 𝒳) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {Φ : Set (𝒴 → ℝ)}
    (hΦm : ∀ φ ∈ Φ, Measurable φ) {env : 𝒴 → ℝ} (henv : Measurable env)
    (henv0 : ∀ u, 0 ≤ env u) (hΦenv : ∀ φ ∈ Φ, ∀ u, |φ u| ≤ env u)
    (hJ : finitelyDiscreteCoveringEntropyIntegral Φ hΦm env henv 1 ≠ ⊤) {g₀ : 𝒳 → 𝒴} {g : ℕ → 𝒳 → 𝒴}
    (hg₀ : Measurable g₀) (hg : ∀ n, Measurable (g n))
    (hD : ∀ n, IsPMeasurableClass P ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ))
    (hSq : ∀ n, IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' ((fun φ => φ ∘ g n - φ ∘ g₀) '' Φ)))
    (h₀2 : eLpNorm (env ∘ g₀) 2 P ≠ ⊤) {C : ℝ}
    (hg2 : ∀ n, eLpNorm (env ∘ g n) 2 P ≤ ENNReal.ofReal C)
    (hLind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ z,
      {z | ε * Real.sqrt n < env (g n z)}.indicator
        (fun z => ENNReal.ofReal (env (g n z) ^ 2)) z ∂P) atTop (𝓝 0))
    (hL2 : Tendsto (fun n => ⨆ φ ∈ Φ, eLpNorm (φ ∘ g n - φ ∘ g₀) 2 P)
      atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ φ ∈ Φ,
      x < |empProc P (φ ∘ g n - φ ∘ g₀) (fun i : Fin n => X i ω)|})
      atTop (𝓝 0)  := by
  exact tendsto_measure_sup_empProc_comp_of_pMeasurable_uniformEntropy P μ hX hind hlaw
    hΦm henv henv0 hΦenv (uniformEntropyIntegral_ne_top_of_covering Φ hΦm henv hJ)
    hg₀ hg hD hSq h₀2 hg2 hLind hL2 hx

private theorem ofReal_le_covering_unit (P : Measure 𝒳) [IsProbabilityMeasure P]
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (δ : ℝ) :
    ENNReal.ofReal δ ≤
      finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m (fun _ => 1) measurable_const δ := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
  let y : Fin 1 → 𝒳 := fun _ => x
  let Q := empiricalMeasure y
  have hQ : IsFinitelyDiscrete Q := isFinitelyDiscrete_empiricalMeasure y
  have hP : IsProbabilityMeasure Q := isProbabilityMeasure_empiricalMeasure y (by norm_num)
  have hone : eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 Q = 1 :=
    RandomEmpirical.eLpNorm_one_two_eq_one Q
  have hF0 : eLpNorm (fun _ : 𝒳 => (1 : ℝ)) 2 Q ≠ 0 := by rw [hone]; exact one_ne_zero
  have hm : ∀ f ∈ 𝓕, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (h𝓕m f hf) two_ne_zero ENNReal.ofNat_ne_top)
  have hlower : ENNReal.ofReal δ ≤
      measureCoveringEntropyIntegral 𝓕 (fun _ => 1) Q hm δ := by
    calc ENNReal.ofReal δ = ∫⁻ _u in Ioc (0 : ℝ) δ, 1 := by simp [Real.volume_Ioc]
      _ ≤ _ := lintegral_mono fun _ => one_le_entropyIntegrand _
  exact hlower.trans (le_iSup_of_le Q (le_iSup_of_le hQ (le_iSup_of_le hP
    (le_iSup_of_le hF0 le_rfl))))

private theorem uniformEntropy_rate_le_covering (P : Measure 𝒳) [IsProbabilityMeasure P]
    (𝓕 : Set (𝒳 → ℝ)) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r + uniformEntropyIntegral 𝓕 (fun _ => 1) r ≤
      3 * finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m (fun _ => 1) measurable_const r := by
  have hc := uniformEntropyIntegral_le_covering 𝓕 h𝓕m (F := fun _ => 1) measurable_const r
  have hmono := coveringEntropy_mono 𝓕 h𝓕m (fun _ => 1) measurable_const
    (by linarith : r / 2 ≤ r)
  calc ENNReal.ofReal r + uniformEntropyIntegral 𝓕 (fun _ => 1) r ≤
        finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m (fun _ => 1) measurable_const r +
          2 * finitelyDiscreteCoveringEntropyIntegral 𝓕 h𝓕m (fun _ => 1) measurable_const r :=
      add_le_add (ofReal_le_covering_unit P 𝓕 h𝓕m r)
        (hc.trans (mul_le_mul_right hmono 2))
    _ = _ := by ring

/-- Theorem 3.13.8 (van der Vaart and Wellner (2023), p. 572), uniform-entropy
radius conclusion using the source open external covering integral at r_n.
Closed localized classes and their squared images are separately P-measurable.
The input probability law supplies an eligible finite-discrete unit-normalizer
law, so the source entropy absorbs the base-point radius. Actual differences or
an explicit controller are required when applying this to estimated functions. -/
theorem tendsto_measure_exists_empProc_gt_of_pMeasurable_coveringEntropy_rate
    (P : Measure 𝒳) [IsProbabilityMeasure P] {D : ℕ → Set (𝒳 → ℝ)}
    (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass P
      {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ})
    (hLocalSq : ∀ n δ, 0 < δ → IsPMeasurableClass P
      ((fun f z => f z ^ 2) '' {f | f ∈ D n ∧ eLpNorm f 2 P ≤ ENNReal.ofReal δ}))
    (hD : ∀ n, ∀ f ∈ D n, Measurable f ∧ ∀ z, |f z| ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hJ0 : Tendsto (fun n => finitelyDiscreteCoveringEntropyIntegral (D n)
      (fun f hf => (hD n f hf).1) (fun _ => 1) measurable_const (r n)) atTop (𝓝 0))
    {C : ℝ} (hJC : ∀ᶠ n in atTop, finitelyDiscreteCoveringEntropyIntegral (D n)
      (fun f hf => (hD n f hf).1) (fun _ => 1) measurable_const (r n) ≤
        ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {x : ℝ} (hx : 0 < x) {M : ℝ} (hM : 0 < M) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      {y | ∃ f ∈ D n, eLpNorm f 2 P < ENNReal.ofReal (M * r n) ∧ x < |empProc P f y|})
      atTop (𝓝 0) := by
  have hS0 : Tendsto (fun n => ENNReal.ofReal (r n) +
      uniformEntropyIntegral (D n) (fun _ => 1) (r n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 3) hJ0 (Or.inr ENNReal.ofNat_ne_top)
    simp only [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => uniformEntropy_rate_le_covering P (D n)
        (fun f hf => (hD n f hf).1) (hr n))
  have hSC : ∀ᶠ n in atTop, ENNReal.ofReal (r n) +
      uniformEntropyIntegral (D n) (fun _ => 1) (r n) ≤
        ENNReal.ofReal ((3 * C) * Real.sqrt n * r n ^ 2) := by
    filter_upwards [hJC] with n hn
    refine (uniformEntropy_rate_le_covering P (D n)
      (fun f hf => (hD n f hf).1) (hr n)).trans ?_
    calc 3 * finitelyDiscreteCoveringEntropyIntegral (D n) (fun f hf => (hD n f hf).1)
          (fun _ => 1) measurable_const (r n) ≤
        3 * ENNReal.ofReal (C * Real.sqrt n * r n ^ 2) := mul_le_mul_right hn 3
      _ = _ := by rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]; ring
  exact tendsto_measure_exists_empProc_gt_of_pMeasurable_uniformEntropy_rate P
    hLocal hLocalSq hD hr hS0 hSC hx hM

/-- Corrected actual-difference form of the uniform-entropy branch of Theorem
3.13.8 (van der Vaart and Wellner (2023), pp. 571–572), using source open external
covering entropy. Base control is imposed on the actual differences, bounded
by one. Closed local classes and their squares are explicitly P-measurable.
The population L2 norm has outer-probability rate r_n, hence squared risk has
rate r_n squared; the printed squared-risk premise alone is not asserted to
suffice at its printed entropy radius. The estimator may depend on the sample. -/
theorem tendsto_measure_sup_empProc_sub_of_pMeasurable_coveringEntropy_rate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {T H : Type*}
    {f : T → H → 𝒳 → ℝ} {Hn : ℕ → Set H} {η₀ : H}
    (hLocal : ∀ n δ, 0 < δ → IsPMeasurableClass (μ.map (X 0))
      {h | h ∈ paramDiffSet f (Hn n) η₀ ∧ eLpNorm h 2 (μ.map (X 0)) ≤ ENNReal.ofReal δ})
    (hLocalSq : ∀ n δ, 0 < δ → IsPMeasurableClass (μ.map (X 0))
      ((fun h z => h z ^ 2) '' {h | h ∈ paramDiffSet f (Hn n) η₀ ∧
        eLpNorm h 2 (μ.map (X 0)) ≤ ENNReal.ofReal δ}))
    (hD : ∀ n, ∀ h ∈ paramDiffSet f (Hn n) η₀, Measurable h ∧ ∀ z, |h z| ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hJ0 : Tendsto (fun n => finitelyDiscreteCoveringEntropyIntegral (paramDiffSet f (Hn n) η₀)
      (fun h hh => (hD n h hh).1) (fun _ => 1) measurable_const (r n)) atTop (𝓝 0))
    {C : ℝ} (hJC : ∀ᶠ n in atTop, finitelyDiscreteCoveringEntropyIntegral (paramDiffSet f (Hn n) η₀)
      (fun h hh => (hD n h hh).1) (fun _ => 1) measurable_const (r n) ≤
        ENNReal.ofReal (C * Real.sqrt n * r n ^ 2))
    {ηh : ℕ → Ω → H} (hH : Tendsto (fun n => μ {ω | ηh n ω ∉ Hn n}) atTop (𝓝 0))
    (hrate : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ {ω | ∃ θ,
      ENNReal.ofReal (M * r n) ≤ eLpNorm (f θ (ηh n ω) - f θ η₀) 2 (μ.map (X 0))} ≤ η)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => μ {ω | ∃ θ, x < |empProc (μ.map (X 0)) (f θ (ηh n ω) - f θ η₀)
      (fun i : Fin n => X i ω)|}) atTop (𝓝 0)  := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  refine tendsto_measure_sup_empProc_sub_of_rate (fun x' hx' M hM => ?_) hH hrate hx
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_empProc_gt_of_pMeasurable_coveringEntropy_rate
      (μ.map (X 0)) hLocal hLocalSq hD hr hJ0 hJC hx' hM)
    (fun _ => bot_le) fun n => measure_sample_preimage_le μ X hX hind hid n
      {y | ∃ h ∈ paramDiffSet f (Hn n) η₀, eLpNorm h 2 (μ.map (X 0)) <
        ENNReal.ofReal (M * r n) ∧ x' < |empProc (μ.map (X 0)) h y|}

end EmpiricalProcess
