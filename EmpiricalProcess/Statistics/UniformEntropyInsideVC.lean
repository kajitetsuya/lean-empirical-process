/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformEntropyInsideCovering
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# VC examples for the source inside-sup covering condition

Theorem 2.6.7 (van der Vaart and Wellner (2023), p. 206) supplies the
entropy input of Theorem 2.8.3 (p. 262), using the literal sqrt(log N)
inside-sup condition. Above normalized radius one a single external zero
center covers the class, so the infinite integration range adds zero.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private noncomputable def logEntropy (N : ℕ∞) : ℝ≥0∞ :=
  if N = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log (N.toNat : ℝ)))

private theorem logEntropy_le_youngInv (N : ℕ∞) :
    logEntropy N ≤ youngInv (psiExp 2) (N : ℝ≥0∞) := by
  by_cases hN : N = ⊤
  · simp [hN, logEntropy]
  lift N to ℕ using hN with n
  rw [ENat.toENNReal_coe, youngInv_psiExp one_le_two (ENNReal.natCast_ne_top n)]
  simp only [logEntropy, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast,
    ENNReal.toReal_natCast, ← Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  exact Real.log_le_log (by exact_mod_cast hn) (by linarith)

private theorem logEntropy_eq_zero_of_le_one {N : ℕ∞} (hN : N ≤ 1) : logEntropy N = 0 := by
  have ht : N ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hN
  lift N to ℕ using ht with n
  have hn : n ≤ 1 := by exact_mod_cast hN
  interval_cases n <;> norm_num [logEntropy]

private theorem openCovering_le_one (Q : Measure X) {A : Set (X → ℝ)}
    (hm : ∀ f ∈ A, Measurable f) (hmem : ∀ f ∈ A, MemLp f 2 Q)
    {F : X → ℝ} (hGF : ∀ f ∈ A, ∀ x, |f x| ≤ F x)
    (hFt : eLpNorm F 2 Q ≠ ⊤) (hF0 : eLpNorm F 2 Q ≠ 0) {u : ℝ} (hu : 1 < u) :
    lpOpenCoveringNumber Q A hmem (u * (eLpNorm F 2 Q).toReal).toNNReal ≤ 1 := by
  have htr : 0 < (eLpNorm F 2 Q).toReal := ENNReal.toReal_pos hF0 hFt
  have hlt : eLpNorm F 2 Q < ENNReal.ofReal (u * (eLpNorm F 2 Q).toReal) := by
    calc _ = ENNReal.ofReal (eLpNorm F 2 Q).toReal := (ENNReal.ofReal_toReal hFt).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  change (⨅ (C : Set (Lp ℝ 2 Q)) (_ : ∀ z ∈ range (fun f : A => (hmem f.1 f.2).toLp f.1),
      ∃ w ∈ C, edist z w < (u * (eLpNorm F 2 Q).toReal).toNNReal), C.encard) ≤ 1
  refine (iInf₂_le ({0} : Set (Lp ℝ 2 Q)) ?_).trans_eq (by simp)
  rintro z ⟨f, rfl⟩
  refine ⟨0, mem_singleton _, ?_⟩
  rw [Lp.edist_toLp_zero]
  exact (eLpNorm_mono_real (hm f.1 f.2).aestronglyMeasurable (hGF f.1 f.2)).trans_lt hlt

private theorem sourceInside_eq_zero_of_one_lt (A : Set (X → ℝ))
    (hm : ∀ f ∈ A, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hGF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) {u : ℝ} (hu : 1 < u) :
    sourceInsideCoveringEntropyIntegrand A hm F hFm u = 0 := by
  refine le_antisymm (iSup_le fun Q => iSup_le fun hQ => iSup_le fun _hP =>
    iSup_le fun hF0 => ?_) bot_le
  let hmem : ∀ f ∈ A, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (hm f hf) two_ne_zero ENNReal.ofNat_ne_top)
  change logEntropy (lpOpenCoveringNumber Q A hmem _) ≤ 0
  exact (logEntropy_eq_zero_of_le_one (openCovering_le_one Q hm hmem hGF
    (hQ.eLpNorm_ne_top hFm two_ne_zero ENNReal.ofNat_ne_top) hF0 hu)).le

private theorem double_half_radius (u a : ℝ) :
    2 * (u / 2 * a).toNNReal = (u * a).toNNReal := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
  change 2 * ENNReal.ofReal (u / 2 * a) = ENNReal.ofReal (u * a)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem sourceInside_le_lpIntegrand (A : Set (X → ℝ))
    (hm : ∀ f ∈ A, Measurable f) {F : X → ℝ} (hFm : Measurable F) {u : ℝ} (hu : 0 < u) :
    sourceInsideCoveringEntropyIntegrand A hm F hFm u ≤
      lpUniformEntropyIntegrand 2 A F (u / 2) := by
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun _hP => iSup_le fun hF0 => ?_
  let hmem : ∀ f ∈ A, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (hm f hf) two_ne_zero ENNReal.ofNat_ne_top)
  have hFt : eLpNorm F 2 Q ≠ ⊤ := hQ.eLpNorm_ne_top hFm two_ne_zero ENNReal.ofNat_ne_top
  have htr : 0 < (eLpNorm F 2 Q).toReal := ENNReal.toReal_pos hF0 hFt
  have hp := lpOpenCoveringNumber_two_mul_le_lpPackingNumber Q A hmem
    (Real.toNNReal_pos.2 (by positivity : 0 < u / 2 * (eLpNorm F 2 Q).toReal))
  rw [double_half_radius] at hp
  change logEntropy _ ≤ _
  refine (logEntropy_le_youngInv _).trans ((youngInv_mono _ (ENat.toENNReal_le.2 hp)).trans ?_)
  rw [coe_toNNReal_mul_toReal_eq hFt]
  exact youngInv_lpPackingNumber_le_lpUniformEntropyIntegrand hQ hF0 A (u / 2)

/-- Theorem 2.6.7 (van der Vaart and Wellner (2023), p. 206) discharges
the literal INSIDE-sup open-covering entropy input of Theorem 2.8.3 (p. 262)
for VC-subgraph classes. The sqrt(log N) integrand is zero above normalized
radius one, and its finite-range bound uses the proved doubled-radius
open-cover/strict-packing comparison. Infinite counts and zero-normalizer
eligibility are retained; no pointwise separability is imposed. -/
theorem sourceInsideCoveringEntropyIntegral_ne_top_of_isVCClass
    {A : Set (X → ℝ)} (hVC : IsVCClass (subgraph '' A))
    (hm : ∀ f ∈ A, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hGF : ∀ f ∈ A, ∀ x, |f x| ≤ F x) :
    sourceInsideCoveringEntropyIntegral A hm F hFm ≠ ⊤ := by
  obtain ⟨V, hV⟩ := hVC
  have hfin := lintegral_lpUniformEntropyIntegrand_rpow_ne_top_of_vcSubgraph
    hFm hF0 hm hGF hV (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1) 1
  simp only [ENNReal.ofReal_ofNat, Real.rpow_one] at hfin
  let R : ℝ → ℝ≥0∞ := fun u => lpUniformEntropyIntegrand 2 A F (u / 2)
  have hbound : sourceInsideCoveringEntropyIntegral A hm F hFm ≤
      2 * ∫⁻ u in Ioc (0 : ℝ) 1, lpUniformEntropyIntegrand 2 A F u := by
    calc _ ≤ ∫⁻ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator R u := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
          by_cases hu2 : u ≤ 2
          · rw [indicator_of_mem (show u ∈ Ioc (0 : ℝ) 2 from ⟨hu, hu2⟩)]
            exact sourceInside_le_lpIntegrand A hm hFm hu
          · rw [sourceInside_eq_zero_of_one_lt A hm hFm hGF (by linarith)]
            exact bot_le
      _ = ∫⁻ u in Ioc (0 : ℝ) 2, lpUniformEntropyIntegrand 2 A F (u / 2) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 (show Ioc (0 : ℝ) 2 ⊆ Ioi 0 from fun _ h => h.1)]
      _ = _ := by
        nth_rw 1 [show (2 : ℝ) = 2 * 1 by norm_num]
        rw [setLIntegral_Ioc_mul_left two_pos]
        simp only [ENNReal.ofReal_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) hbound

end EmpiricalProcess
