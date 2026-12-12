/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKMinimalShiftCoupling
import EmpiricalProcess.Probability.BorellTIS

/-!
# Proper second moments for CCK multiplier comparison

The large-complexity branch of CCK (2016), Theorem 2.2, p. 3637,
uses proper Gaussian and actual multiplier moments. Finite lower Dudley
expectations precede real-integral bounds; signed countable Borell bounds
provide integrability as well as numerical control.
-/

namespace EmpiricalProcess.CCKMultiplierMoments

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli
  CCKPopulationNet CCKPopulationModulus CCKConcentration CCKJointApproximation
  CCKBootstrap CCKMultiplierCoupling SupremumGaussianApprox GaussianComparison
open scoped ENNReal NNReal

universe u w

private lemma isSubGaussianProcess_of_variance_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {X : Type*} [PseudoEMetricSpace X] {G : Ω' → X → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hfin : ∀ s t : X, edist s t ≠ ⊤)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ (edist s t).toReal ^ 2) :
    IsSubGaussianProcess (fun t ω => G ω t) Q := by
  intro s t x hx
  show Q {ω | x < |G ω s - G ω t|} ≤ _
  set Y : Ω' → ℝ := fun ω => G ω s - G ω t with hY
  have hYg : HasGaussianLaw Y Q :=
    (isGaussianProcess_sub_comp hG (fun _ => t)).hasGaussianLaw_eval s
  have hY0 : ∫ ω, Y ω ∂Q = 0 := by
    rw [hY, integral_sub ((hG.hasGaussianLaw_eval s).integrable)
      ((hG.hasGaussianLaw_eval t).integrable), h0, h0, sub_zero]
  have hsub := HighDimCLTGaussian.hasSubgaussianMGF_of_hasGaussianLaw hYg hY0
  have hvY : Var[Y; Q] ≤ (edist s t).toReal ^ 2 := hvar s t
  have hset : {ω | x < |Y ω|} ⊆ {ω | x ≤ Y ω} ∪ {ω | x ≤ (-Y) ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_cases (Y ω) with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  by_cases hd00 : edist s t = 0
  · have hv : Var[Y; Q] ≤ 0 := by
      rw [hd00, ENNReal.toReal_zero] at hvY; simpa using hvY
    have hz : (Var[Y; Q]).toNNReal = 0 := Real.toNNReal_eq_zero.2 hv
    rw [hz] at hsub
    have hae := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    have h1 : Q {ω | x < |Y ω|} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
      simp only [mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      intro h; rw [h, abs_zero] at hω; linarith
    exact h1.le.trans bot_le
  · set d := (edist s t).toReal with hd
    have hdpos : 0 < d := ENNReal.toReal_pos hd00 (hfin s t)
    have hsub' : HasSubgaussianMGF Y (d ^ 2).toNNReal Q := by
      refine ⟨hsub.integrable_exp_mul, fun u => (hsub.mgf_le u).trans
        (Real.exp_le_exp.2 ?_)⟩
      rw [Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (by positivity)]
      have := mul_le_mul_of_nonneg_right hvY (sq_nonneg u)
      linarith
    have hcoef : ((d ^ 2).toNNReal : ℝ) = d ^ 2 := Real.coe_toNNReal _ (by positivity)
    have e1 := hsub'.measure_ge_le hx.le
    have e2 := hsub'.neg.measure_ge_le hx.le
    rw [hcoef] at e1 e2
    have htail : subGaussianTail (edist s t) x
        = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
      simp [subGaussianTail, hd00, hd]
    rw [htail]
    calc Q {ω | x < |Y ω|} ≤ Q ({ω | x ≤ Y ω} ∪ {ω | x ≤ (-Y) ω}) := measure_mono hset
      _ ≤ Q {ω | x ≤ Y ω} + Q {ω | x ≤ (-Y) ω} := measure_union_le _ _
      _ = ENNReal.ofReal (Q.real {ω | x ≤ Y ω}) + ENNReal.ofReal (Q.real {ω | x ≤ (-Y) ω}) := by
          rw [ofReal_measureReal, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2)))
          + ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
          gcongr
      _ = ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * d ^ 2))) := by
          rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
          ring_nf


section Countable

variable {S : Type*} [MeasurableSpace S] {T : Type w} [Countable T] {p : ℕ}

private theorem gaussian_increment_mean [NeZero p] (μ : Measure S)
    {f : T → S → ℝ} (hf2 : ∀ t, MemLp (f t) 2 μ) {Ω' : Type u} [MeasurableSpace Ω']
    {Q : Measure Ω'} {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {τ : Fin p → T} {pr : T → Fin p} {η : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η)
    {K : ℝ} {c : ℝ} {sigScale : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hηsigScale : η ≤ sigScale)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ sigScale →
      (lpPackingNumber 2 μ (ENNReal.ofReal u) (range f) : ℝ≥0∞)
        ≤ ENNReal.ofReal (K * (sigScale / u) ^ c))
    : Integrable (fun ω => ⨆ t, |G ω t - G ω (τ (pr t))|) Q ∧
      (∫ ω, ⨆ t, |G ω t - G ω (τ (pr t))| ∂Q) ≤
        (subGaussianConst.{u, w} : ℝ) *
          (η * (√(Real.log (1 + K)) + √(c * Real.log (sigScale / η)) + 2 * √c)) := by
  have := hG.isProbabilityMeasure
  set I := η * (√(Real.log (1 + K)) + √(c * Real.log (sigScale / η)) + 2 * √c) with hI_def
  have hI0 : 0 ≤ I := by positivity
  let Ti := PopIndex μ f
  have : Nonempty Ti := ⟨τ 0⟩
  let τ' : Fin p → Ti := τ
  let G' : Ω' → Ti → ℝ := G
  have hG' : IsGaussianProcess (fun t ω => G' ω t) Q := hG
  have hfin : ∀ s t : Ti, edist s t ≠ ⊤ := fun s t =>
    ((hf2 s).sub (hf2 t)).eLpNorm_ne_top
  have hsq : ∀ s t : Ti, (edist s t).toReal ^ 2 = ∫ x, (f s x - f t x) ^ 2 ∂μ := by
    intro s t
    rw [edist_popIndex, eLpNorm_two_eq_ofReal_sqrt ((hf2 s).sub (hf2 t)),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
    rfl
  have hsg : IsSubGaussianProcess (fun t ω => G' ω t) Q :=
    isSubGaussianProcess_of_variance_le hG' h0 hfin fun s t => (hvar s t).trans (hsq s t).ge
  have hGm : ∀ t, AEMeasurable (fun ω => G' ω t) Q := fun t => hG'.aemeasurable t
  have hηn : (0 : ℝ≥0) < η.toNNReal := Real.toNNReal_pos.2 hη
  have hnet' : ∀ t : Ti, edist t (τ' (pr t)) ≤ (η.toNNReal : ℝ≥0∞) := by
    intro t
    rw [edist_popIndex]
    exact (hnet t).trans_eq rfl
  have hD : ∀ u : ℝ, 0 < u → u ≤ sigScale →
      (packingNumber u.toNNReal (univ : Set Ti) : ℝ≥0∞) ≤ ENNReal.ofReal (K * (sigScale / u) ^ c) :=
    fun u hu hus => (ENat.toENNReal_le.2 (packingNumber_popIndex_le μ f _)).trans
      (hpack u hu hus)
  have hcov := coveringIntegral_le_of_packingNumber_le (T := Ti) hK hc hηn
    (by rw [Real.coe_toNNReal _ hη.le]; exact hηsigScale) hD
  rw [Real.coe_toNNReal _ hη.le] at hcov
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess Q hGm hsg hηn hnet'
  have hE' : ∫⁻ ω, ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ ∂Q
      ≤ ENNReal.ofReal ((subGaussianConst.{u, w} : ℝ) * I) := by
    refine hE.trans ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    gcongr
  have hvar' : ∀ t : Ti, Var[fun ω => G' ω t - G' ω (τ' (pr t)); Q] ≤ η ^ 2 := by
    intro t
    refine (hvar t (τ (pr t))).trans ?_
    rw [← hsq t (τ' (pr t))]
    have h := hnet' t
    have h1 : (edist t (τ' (pr t))).toReal ≤ η := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top h
      rwa [ENNReal.coe_toReal, Real.coe_toNNReal _ hη.le] at this
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
  have hmeas : AEMeasurable (fun ω => ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ) Q :=
    AEMeasurable.iSup fun t => ((hGm t).sub (hGm _)).enorm
  have hfinE : ∫⁻ ω, ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ ∂Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE'
  have hbdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G' ω t - G' ω (τ' (pr t))|) := by
    filter_upwards [ae_lt_top' hmeas hfinE] with ω hω
    refine ⟨(⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ).toReal, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 : ‖G' ω t - G' ω (τ' (pr t))‖ₑ ≤ ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ :=
      le_iSup (fun t => ‖G' ω t - G' ω (τ' (pr t))‖ₑ) t
    have h2 := ENNReal.toReal_mono hω.ne h1
    rwa [toReal_enorm, Real.norm_eq_abs] at h2
  have hDiff := isGaussianProcess_sub_comp hG' (fun t => τ' (pr t))
  have hInt := BorellTIS.integrable_iSup_abs_of_ae_bddAbove hDiff hvar' hbdd
  have hm : ∫ ω, ⨆ t, |G' ω t - G' ω (τ' (pr t))| ∂Q
      ≤ (subGaussianConst.{u, w} : ℝ) * I :=
    integral_iSup_abs_le_of_lintegral_le (X := fun t ω => G' ω t - G' ω (τ' (pr t)))
      (fun t => (hGm t).sub (hGm _)) (by positivity) hE'
  exact ⟨hInt, hm⟩

private theorem gaussian_norm_mean [Nonempty T] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x)
    (hF2 : MemLp F 2 μ) {A v b : ℝ} (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hb : 0 < b) (hFb : eLpNorm F 2 μ ≤ ENNReal.ofReal b)
    (hVC : IsVCType (range f) F A v) {Ω : Type u} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hVar : ∀ t, Var[fun ω => G ω t; Q] ≤ b ^ 2)
    (hInc : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤
      ∫ x, (f s x - f t x) ^ 2 ∂μ)
    (hBdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t|)) :
    Integrable (fun ω => ⨆ t, |G ω t|) Q ∧
      (∫ ω, ⨆ t, |G ω t| ∂Q) ≤ b + (subGaussianConst.{u, w} : ℝ) *
        (2 * b * (√(Real.log (1 + A ^ v)) + 2 * √v)) := by
  classical
  let t0 : T := Classical.arbitrary T
  let τ : Fin 1 → T := fun _ => t0
  let pr : T → Fin 1 := fun _ => 0
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hfNorm : ∀ t, eLpNorm (f t) 2 μ ≤ ENNReal.ofReal b := fun t =>
    (eLpNorm_mono (hfm t).aestronglyMeasurable (fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))).trans hFb
  have hNet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal (2 * b) := by
    intro t
    calc _ ≤ eLpNorm (f t) 2 μ + eLpNorm (f t0) 2 μ := eLpNorm_sub_le one_le_two
      _ ≤ ENNReal.ofReal b + ENNReal.ofReal b := add_le_add (hfNorm t) (hfNorm t0)
      _ = ENNReal.ofReal (2 * b) := by rw [← ENNReal.ofReal_add hb.le hb.le]; congr 1; ring
  have hFreal : (eLpNorm F 2 μ).toReal ≤ 2 * b :=
    (ENNReal.toReal_le_of_le_ofReal hb.le hFb).trans (by linarith)
  have hPack : ∀ z : ℝ, 0 < z → z ≤ 2 * b →
      (lpPackingNumber 2 μ (ENNReal.ofReal z) (range f) : ℝ≥0∞) ≤
        ENNReal.ofReal (A ^ v * ((2 * b) / z) ^ v) := by
    intro z hz hzb
    exact IsVCType.lpPackingNumber_le_of_le hVC hA hv μ hFm hF2
      (by rintro _ ⟨t, rfl⟩; exact hfm t)
      (by rintro _ ⟨t, rfl⟩; exact hfF t) hFreal hz hzb
  obtain ⟨hNi, hNm⟩ := gaussian_increment_mean μ hf2 hG h0 hInc (by positivity : 0 < 2 * b)
    hNet (Real.rpow_nonneg (zero_le_one.trans hA) _) hv le_rfl hPack
  simp only [div_self (by positivity : (2 * b : ℝ) ≠ 0), Real.log_one, mul_zero,
    Real.sqrt_zero, add_zero] at hNm
  have hGi := (hG.hasGaussianLaw_eval t0).integrable.abs
  have hG2 := (hG.hasGaussianLaw_eval t0).memLp_two
  have hAbs2 : MemLp (fun ω => |G ω t0|) 2 Q := by
    simpa only [Real.norm_eq_abs] using hG2.norm
  have hSq := variance_nonneg (fun ω => |G ω t0|) Q
  rw [variance_eq_sub hAbs2] at hSq
  have hV := hVar t0
  rw [variance_eq_sub hG2, h0 t0] at hV
  simp only [Pi.pow_apply, sq_abs, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hSq hV
  have hAnchor : ∫ ω, |G ω t0| ∂Q ≤ b := by
    have hNonneg : 0 ≤ ∫ ω, |G ω t0| ∂Q := integral_nonneg fun ω => abs_nonneg _
    nlinarith
  have hMi := BorellTIS.integrable_iSup_abs_of_ae_bddAbove hG hVar hBdd
  have hPoint : ∀ᵐ ω ∂Q, (⨆ t, |G ω t|) ≤ |G ω t0| +
      ⨆ t, |G ω t - G ω t0| := by
    filter_upwards [hBdd] with ω hω
    obtain ⟨B, hB⟩ := hω
    have hBound : BddAbove (range fun t => |G ω t - G ω t0|) := by
      refine ⟨B + B, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hB (mem_range_self t))
        (hB (mem_range_self t0)))
    apply ciSup_le
    intro t
    calc |G ω t| = |(G ω t - G ω t0) + G ω t0| := by congr 1; ring
      _ ≤ |G ω t - G ω t0| + |G ω t0| := abs_add_le _ _
      _ ≤ _ := by linarith [le_ciSup hBound t]
  have hMean := integral_mono_ae hMi (hGi.add hNi) hPoint
  have hMean' := hMean.trans_eq (integral_add hGi hNi)
  exact ⟨hMi, by linarith⟩

private theorem gaussian_norm_secondMoment {Ω T : Type*} [MeasurableSpace Ω]
    [Countable T] [Nonempty T] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    {b a : ℝ} (_hb : 0 ≤ b) (_ha : 0 ≤ a)
    (hVar : ∀ t, Var[fun ω => G ω t; Q] ≤ b ^ 2)
    (hBdd : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t|))
    (hMean : (∫ ω, ⨆ t, |G ω t| ∂Q) ≤ a) :
    Integrable (fun ω => (⨆ t, |G ω t|) ^ 2) Q ∧
      (∫ ω, (⨆ t, |G ω t|) ^ 2 ∂Q) ≤ a ^ 2 + π ^ 2 * b ^ 2 / 4 := by
  let M : Ω → ℝ := fun ω => ⨆ t, |G ω t|
  let m : ℝ := ∫ ω, M ω ∂Q
  have hMi : Integrable M Q := BorellTIS.integrable_iSup_abs_of_ae_bddAbove hG hVar hBdd
  obtain ⟨hSi, hS⟩ := BorellTIS.integral_sq_le_of_lintegral_exp_le
    (hMi.aemeasurable.sub aemeasurable_const)
    (fun r => BorellTIS.lintegral_exp_mul_iSup_abs_sub_le_of_ae_bddAbove hG hVar hBdd r)
  change Integrable (fun ω => (M ω - m) ^ 2) Q at hSi
  change (∫ ω, (M ω - m) ^ 2 ∂Q) ≤ π ^ 2 * b ^ 2 / 4 at hS
  have hCenter : (∫ ω, M ω - m ∂Q) = 0 := by
    rw [integral_sub hMi (integrable_const m), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, m, sub_self]
  have hIdent : (fun ω => M ω ^ 2) =
      fun ω => (M ω - m) ^ 2 + (2 * m * (M ω - m) + m ^ 2) := by funext ω; ring
  have hLi : Integrable (fun ω => 2 * m * (M ω - m)) Q :=
    (hMi.sub (integrable_const m)).const_mul _
  have hLin : Integrable (fun ω => 2 * m * (M ω - m) + m ^ 2) Q :=
    hLi.add (integrable_const _)
  have hM2 : Integrable (fun ω => M ω ^ 2) Q := by rw [hIdent]; exact hSi.add hLin
  refine ⟨hM2, ?_⟩
  have hLinInt : (∫ ω, 2 * m * (M ω - m) + m ^ 2 ∂Q) = m ^ 2 := by
    calc _ = (∫ ω, 2 * m * (M ω - m) ∂Q) + ∫ _ω, m ^ 2 ∂Q :=
            integral_add hLi (integrable_const _)
      _ = m ^ 2 := by
          rw [integral_const_mul, hCenter, mul_zero, integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul, zero_add]
  have hExpansion : (∫ ω, M ω ^ 2 ∂Q) = (∫ ω, (M ω - m) ^ 2 ∂Q) + m ^ 2 := by
    calc _ = (∫ ω, (M ω - m) ^ 2 ∂Q) +
          ∫ ω, 2 * m * (M ω - m) + m ^ 2 ∂Q := by
            rw [hIdent]
            exact integral_add hSi hLin
      _ = _ := by rw [hLinInt]
  have hm0 : 0 ≤ m := integral_nonneg fun ω => Real.iSup_nonneg fun t => abs_nonneg _
  change m ≤ a at hMean
  have hm2 := pow_le_pow_left₀ hm0 hMean 2
  change (∫ ω, M ω ^ 2 ∂Q) ≤ _
  rw [hExpansion]
  linarith

end Countable


section FullGaussian

variable {S : Type*} [MeasurableSpace S] {T : Type w}

private theorem tendsto_eLpNorm_sub_of_dominated {μ : Measure S} {H : S → ℝ}
    (hH : MemLp H 2 μ) {a : ℕ → S → ℝ}
    {f : S → ℝ} (ham : ∀ m, Measurable (a m)) (hfm : Measurable f)
    (hb : ∀ m x, |a m x - f x| ≤ H x) (hlim : ∀ x, Tendsto (fun m => a m x) atTop (𝓝 (f x))) :
    Tendsto (fun m => eLpNorm (a m - f) 2 μ) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have he : ∀ m, eLpNorm (a m - f) 2 μ = (∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    fun m => by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((ham m).sub hfm).aestronglyMeasurable, h2]
  simp_rw [he]
  have hlint : Tendsto (fun m => ∫⁻ x, ‖(a m - f) x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun m x => ‖(a m - f) x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun x => ‖H x‖ₑ ^ (2 : ℝ))
      (fun m => (((ham m).sub hfm).enorm.pow_const _).aemeasurable)
      (fun m => Eventually.of_forall fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hb m x).trans (le_abs_self _)))
      (by
        have := lintegral_rpow_enorm_lt_top_of_eLpNorm'_lt_top (q := 2) (by norm_num)
          (f := H) (μ := μ) (by
            have h := hH.eLpNorm_lt_top
            rwa [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hH.aestronglyMeasurable,
              h2] at h)
        exact this.ne)
      (Eventually.of_forall fun x => by
        have h1 : Tendsto (fun m => a m x - f x) atTop (𝓝 0) := by
          simpa using (hlim x).sub_const (f x)
        have h3 := ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
          ((continuous_enorm.tendsto _).comp h1)
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3)
    simpa using this
  have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _).comp hlint
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h3


private theorem tendsto_gaussian_of_uniformContinuous (μ : Measure S)
    {f : T → S → ℝ} {U : T → ℝ}
    (hU : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
      eLpNorm (f s - f t) 2 μ < ENNReal.ofReal δ → |U s - U t| < ε)
    {t : T} {a : ℕ → T}
    (ha : Tendsto (fun k => eLpNorm (f (a k) - f t) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => U (a k)) atTop (𝓝 (U t)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hU⟩ := hU ε hε
  have hv := ha.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hv
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  exact hU _ _ (hN k hk)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  [IsProbabilityMeasure Q] {μ : Measure S} [IsProbabilityMeasure μ]

private theorem variance_increment_le_of_covariance {f : T → S → ℝ} {G : Ω → T → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ) (s t : T) :
    Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ := by
  have hcov' : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ] :=
    fun s t => (hcov s t).trans (covariance_eq_sub (hf s) (hf t)).symm
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hGdiff : MemLp (fun ω => G ω s - G ω t) 2 Q := hs.sub ht
  have hFdiff : MemLp (fun x => f s x - f t x) 2 μ := (hf s).sub (hf t)
  have he : cov[fun ω => G ω s - G ω t, fun ω => G ω s - G ω t; Q] =
      cov[fun x => f s x - f t x, fun x => f s x - f t x; μ] := by
    rw [covariance_fun_sub_fun_sub hs ht hs ht,
      covariance_fun_sub_fun_sub (hf s) (hf t) (hf s) (hf t)]
    simp_rw [hcov']
  rw [← covariance_self (X := fun ω => G ω s - G ω t) hGdiff.aemeasurable, he,
    covariance_self (X := fun x => f s x - f t x) hFdiff.aemeasurable,
    variance_eq_sub hFdiff]
  exact sub_le_self _ (sq_nonneg _)

private theorem abs_shift_le_of_net [Nonempty T] {c : T → ℝ} {m : ℕ}
    (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) (t : T) :
    |c t| ≤ (∑ j, |c (centers j)|) + η := by
  obtain ⟨j, hj⟩ := hcenters t
  have hsum : |c (centers j)| ≤ ∑ j, |c (centers j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c (centers j))) (Finset.mem_univ j)
  calc |c t| = |(c t - c (centers j)) + c (centers j)| := by congr 1; ring
    _ ≤ |c t - c (centers j)| + |c (centers j)| := abs_add_le _ _
    _ ≤ _ := by linarith


private theorem abs_shiftedSup_sub_le [Nonempty T] {c x : T → ℝ}
    (hc : BddAbove (range c)) {a : ℝ} (ha : ∀ t, |x t| ≤ a) :
    |shiftedSup c x - ⨆ t, c t| ≤ a := by
  have hUpper : ∀ t, c t ≤ ⨆ t, c t := fun t => le_ciSup hc t
  have hBdd : BddAbove (range fun t => c t + x t) := by
    refine ⟨(⨆ t, c t) + a, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := (le_abs_self (x t)).trans (ha t)
    linarith [hUpper t]
  have hZ : shiftedSup c x ≤ (⨆ t, c t) + a := by
    apply ciSup_le
    intro t
    have h := (le_abs_self (x t)).trans (ha t)
    linarith [hUpper t]
  have hC : (⨆ t, c t) ≤ shiftedSup c x + a := by
    apply ciSup_le
    intro t
    have hz := le_ciSup hBdd t
    have hx := (neg_le_abs (x t)).trans (ha t)
    change c t + x t ≤ shiftedSup c x at hz
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem source_entropy_root {A v K : ℝ} (hA : Real.exp 1 ≤ A)
    (hv : 1 ≤ v) (hK : 1 ≤ K) (hvK : v ≤ K) (hlogK : v * Real.log A ≤ K) :
    √(Real.log (1 + (2 * A) ^ v)) + 2 * √v ≤ 4 * √K := by
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hA1 : 1 ≤ A := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hPow : 1 ≤ (2 * A) ^ v := Real.one_le_rpow (by linarith) hv0
  have hPow0 : 0 < (2 * A) ^ v := Real.rpow_pos_of_pos (by positivity) _
  have hl : Real.log (1 + (2 * A) ^ v) ≤ Real.log 2 + Real.log ((2 * A) ^ v) := by
    rw [← Real.log_mul (by norm_num) hPow0.ne']
    apply Real.log_le_log (by positivity)
    linarith
  rw [Real.log_rpow (by positivity : 0 < 2 * A), Real.log_mul (by norm_num) hA0.ne'] at hl
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hvlog2 : v * Real.log 2 ≤ v := mul_le_of_le_one_right hv0 hl2
  have hLog : Real.log (1 + (2 * A) ^ v) ≤ 3 * K := by linarith
  have hsLog : √(Real.log (1 + (2 * A) ^ v)) ≤ 2 * √K := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hK)]
    linarith
  have hsV := Real.sqrt_le_sqrt hvK
  linarith

end FullGaussian

/-- A sufficient universal Gaussian-norm coefficient for the coarse-radius
Dudley and signed Borell bounds used with CCK (2016), Theorem 2.2, p. 3637,
and its Gaussian-modulus argument, p. 3639. It is not optimized. -/
noncomputable def gaussianNormConst : ℝ :=
  1 + 8 * (subGaussianConst.{u, w} : ℝ) + π

section SourceGaussian

variable {S : Type*} [MeasurableSpace S] {T : Type w}
  {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω}
  {μ : Measure S} [IsProbabilityMeasure μ]

/-- Proper full Gaussian norm and shifted-supremum L2 bounds underlying
CCK (2016), Theorem 2.2, p. 3637. The finite ENNReal Dudley expectation
at radius2b and countable signed Borell bound yield proper second moments,
not only real-integral values. A single common source(A)/regular-path event
identifies the FULL uncountable norm with its countable norm. Full centered
covariance and the source norm/cap assumptions are explicit. Native finite
strict N_B determines K; no covariance-only nonseparable claim is made. -/
theorem gaussian_shiftedSup_memLp_two [Nonempty T] [IsProbabilityMeasure Q]
    {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVC : CCKSourceInputs.HasSourceVCType (range f) F A v)
    {c : T → ℝ} (ha : HasJointApproximation f c) {η : ℝ}
    (hfinite : CCKMinimalShiftCover.shiftCoveringNumber c η ≠ ⊤)
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hCov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) (n : ℕ) :
    AEMeasurable (fun ω => shiftedSup c (G ω)) Q ∧
      MemLp (fun ω => ⨆ t, |G ω t|) 2 Q ∧
      eLpNorm (fun ω => ⨆ t, |G ω t|) 2 Q ≤
        ENNReal.ofReal (gaussianNormConst.{u, w} * b *
          √(cckKn (CCKMinimalShiftCover.shiftCoveringNumber c η).toNat n A b sig v)) ∧
      MemLp (fun ω => shiftedSup c (G ω) - ⨆ t, c t) 2 Q ∧
      eLpNorm (fun ω => shiftedSup c (G ω) - ⨆ t, c t) 2 Q ≤
        ENNReal.ofReal (gaussianNormConst.{u, w} * b *
          √(cckKn (CCKMinimalShiftCover.shiftCoveringNumber c η).toNat n A b sig v)) := by
  classical
  have hF2 := (CCKSourceInputs.lowerMoments_of_sourceEnvelopeNorm μ hq hFb).1
  have hF2b := (CCKSourceInputs.lowerMoments_of_sourceEnvelopeNorm μ hq hFb).2.2.2
  have hA1 : 1 ≤ 2 * A := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  obtain ⟨centers, hcStrict⟩ := CCKMinimalShiftCover.exists_strictShiftCover_toNat c η hfinite
  have hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := fun t =>
    ⟨(hcStrict t).choose, (hcStrict t).choose_spec.le⟩
  obtain ⟨D, hD, _, happ, hZeq, hZm, hBdd⟩ := exists_countable_gaussianSup_restriction
    μ hfm hFm hfF hF2 hVC.isVCType hA1 hv0 ha centers hc G hG huc
  have : Countable D := hD.to_subtype
  have : Nonempty D := ⟨(happ (Classical.arbitrary T)).choose 0⟩
  have hGd := hG.comp_right (Subtype.val : D → T)
  have hVCd : IsVCType (range fun t : D => f t) F (2 * A) v := hVC.isVCType.mono (by
    rintro _ ⟨t, rfl⟩; exact mem_range_self t.1)
  have hBound : ∀ t : T, Var[fun ω => G ω t; Q] ≤ b ^ 2 := by
    intro t
    have hd := hCov t t
    rw [covariance_self (X := fun ω => G ω t) (hG.aemeasurable t)] at hd
    have he : (∫ x, f t x * f t x ∂μ) = ∫ x, f t x ^ 2 ∂μ := by congr 1; funext x; ring
    rw [he] at hd
    have hs := pow_le_pow_left₀ hsig.le hsigb 2
    nlinarith [sq_nonneg (∫ x, f t x ∂μ), hf2 t]
  have hfMem : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hfF t x).trans (le_abs_self _))
  have hInc := variance_increment_le_of_covariance hfMem hG hCov
  have hBddD : ∀ᵐ ω ∂Q, BddAbove (range fun t : D => |G ω t|) := by
    filter_upwards [hBdd] with ω hω
    exact hω.mono (by rintro _ ⟨t, rfl⟩; exact mem_range_self t.1)
  obtain ⟨hMDi, hMeanD⟩ := gaussian_norm_mean μ (fun t : D => hfm t) hFm
    (fun t : D => hfF t) hF2 hA1 hv0 hb hF2b hVCd hGd (fun t : D => h0 t)
    (fun t : D => hBound t) (fun s t : D => hInc s t) hBddD
  let K := cckKn (CCKMinimalShiftCover.shiftCoveringNumber c η).toNat n A b sig v
  have hK : 1 ≤ K := one_le_cckKn hA hv hsig hsigb
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hVK : v ≤ K := by
    have hlog : 1 ≤ Real.log (A * b / sig) := by
      have hApos : 0 < A := (Real.exp_pos 1).trans_le hA
      have hr : A ≤ A * b / sig := (le_div_iff₀ hsig).2
        (mul_le_mul_of_nonneg_left hsigb hApos.le)
      calc 1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (A * b / sig) := Real.log_le_log (Real.exp_pos 1) (hA.trans hr)
    have hmax := le_max_right (Real.log n) (Real.log (A * b / sig))
    dsimp [K, cckKn]
    have hnlog := Real.log_natCast_nonneg (CCKMinimalShiftCover.shiftCoveringNumber c η).toNat
    nlinarith
  have hlogK : v * Real.log A ≤ K := by
    have hApos : 0 < A := (Real.exp_pos 1).trans_le hA
    have hr : A ≤ A * b / sig := (le_div_iff₀ hsig).2
      (mul_le_mul_of_nonneg_left hsigb hApos.le)
    have hl := Real.log_le_log hApos hr
    have hm := le_max_right (Real.log n) (Real.log (A * b / sig))
    have h := mul_le_mul_of_nonneg_left (hl.trans hm) hv0
    dsimp [K, cckKn]
    linarith [Real.log_natCast_nonneg (CCKMinimalShiftCover.shiftCoveringNumber c η).toNat]
  have hEntropy := source_entropy_root hA hv hK hVK hlogK
  let a := b + (subGaussianConst.{u, w} : ℝ) *
    (2 * b * (√(Real.log (1 + (2 * A) ^ v)) + 2 * √v))
  let C := 1 + 8 * (subGaussianConst.{u, w} : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have haBound : a ≤ C * b * √K := by
    have hsK : 1 ≤ √K := Real.one_le_sqrt.2 hK
    have hE := mul_le_mul_of_nonneg_left hEntropy
      (by positivity : 0 ≤ (subGaussianConst.{u, w} : ℝ) * (2 * b))
    dsimp [a, C]
    nlinarith
  obtain ⟨hMDSq, hMDInt⟩ := gaussian_norm_secondMoment hGd hb.le ha0
    (fun t : D => hBound t) hBddD hMeanD
  change (∫ ω, (⨆ t : D, |G ω t|) ^ 2 ∂Q) ≤ a ^ 2 + π ^ 2 * b ^ 2 / 4 at hMDInt
  have hInt : (∫ ω, (⨆ t : D, |G ω t|) ^ 2 ∂Q) ≤
      (gaussianNormConst.{u, w} * b * √K) ^ 2 := by
    have ha2 := pow_le_pow_left₀ ha0 haBound 2
    have hrem : π ^ 2 * b ^ 2 / 4 ≤ π ^ 2 * b ^ 2 * K := by
      have h := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ π ^ 2 * b ^ 2)
      nlinarith
    have hcross : 0 ≤ 2 * C * π * b ^ 2 * K := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hK0] at ha2 ⊢
    change (∫ ω, (⨆ t : D, |G ω t|) ^ 2 ∂Q) ≤ (C + π) ^ 2 * b ^ 2 * K
    nlinarith
  have hMDm : AEMeasurable (fun ω => ⨆ t : D, |G ω t|) Q :=
    AEMeasurable.iSup fun t => continuous_abs.measurable.comp_aemeasurable
      (hG.aemeasurable t)
  have hMD2 := (memLp_two_iff_integrable_sq hMDm.aestronglyMeasurable).2 hMDSq
  have hNormEq : (fun ω => ⨆ t, |G ω t|) =ᵐ[Q] (fun ω => ⨆ t : D, |G ω t|) := by
    filter_upwards [huc, hBdd] with ω hω hωB
    have hBD : BddAbove (range fun t : D => |G ω t|) :=
      hωB.mono (by rintro _ ⟨t, rfl⟩; exact mem_range_self t.1)
    apply le_antisymm
    · apply ciSup_le
      intro t
      obtain ⟨seq, hSeq, _⟩ := happ t
      have hL := tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
        (fun k => hfm (seq k)) (hfm t) (fun k x => (abs_sub _ _).trans (by
          have h1 := hfF (seq k) x; have h2 := hfF t x; linarith)) hSeq
      have hGlim := tendsto_gaussian_of_uniformContinuous μ hω hL
      exact le_of_tendsto' hGlim.abs fun k => le_ciSup hBD (seq k)
    · exact ciSup_le fun t => le_ciSup hωB t.1
  have hNorm2 : MemLp (fun ω => ⨆ t, |G ω t|) 2 Q :=
    (memLp_congr_ae hNormEq).2 hMD2
  have hNorm : eLpNorm (fun ω => ⨆ t, |G ω t|) 2 Q ≤
      ENNReal.ofReal (gaussianNormConst.{u, w} * b * √K) := by
    rw [eLpNorm_congr_ae hNormEq, eLpNorm_two_eq_ofReal_sqrt hMD2]
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by
      dsimp [gaussianNormConst]; positivity)).2 hInt)
  have hcB : BddAbove (range c) := by
    refine ⟨(∑ j, |c (centers j)|) + η, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (le_abs_self _).trans (abs_shift_le_of_net centers hc t)
  have hShiftBound : ∀ᵐ ω ∂Q, |shiftedSup c (G ω) - ⨆ t, c t| ≤ ⨆ t, |G ω t| := by
    filter_upwards [hBdd] with ω hω
    exact abs_shiftedSup_sub_le hcB (fun t => le_ciSup hω t)
  have hShiftMeas : AEMeasurable (fun ω => shiftedSup c (G ω) - ⨆ t, c t) Q :=
    hZm.sub aemeasurable_const
  have hShift2 : MemLp (fun ω => shiftedSup c (G ω) - ⨆ t, c t) 2 Q :=
    hNorm2.of_le hShiftMeas.aestronglyMeasurable (hShiftBound.mono fun ω h => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact h.trans (le_abs_self _))
  have hShiftNorm : eLpNorm (fun ω => shiftedSup c (G ω) - ⨆ t, c t) 2 Q ≤
      eLpNorm (fun ω => ⨆ t, |G ω t|) 2 Q :=
    eLpNorm_mono_ae hShiftMeas.aestronglyMeasurable
    (hShiftBound.mono fun ω h => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact h.trans (le_abs_self _))
  exact ⟨hZm, hNorm2, hNorm, hShift2, hShiftNorm.trans hNorm⟩

end SourceGaussian

end

end EmpiricalProcess.CCKMultiplierMoments
