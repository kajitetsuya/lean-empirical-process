/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.SigmaCoupling

/-!
# The strict all-pairs Gaussian modulus

CCK (2016), proof of Theorem 2.1, Step 2, display (11), p. 3639,
controls all differences at strict population L2 distance less than sigma/sqrt(n).
Here the process is stated directly as pair increments. No linear-hull quotient
representation is asserted. The envelope can be unbounded and Gaussian laws
need only have the exact data covariance; countability is retained.
-/

namespace EmpiricalProcess.SupremumCoupling

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric SupremumCoupling
open scoped ENNReal NNReal

universe u w

variable {S : Type*} [MeasurableSpace S] {T : Type w}

/-- The strict pair-increment supremum corresponding to CCK (2016),
`𝓕_ε` in Step 1 and display (11), p. 3639. Its radius is an absolute L2
radius. A.e. boundedness is established separately in the probability theorem;
the real supremum convention is not used to assert finiteness. -/
noncomputable def allPairsModulus (μ : Measure S) (f : T → S → ℝ) (r : ℝ)
    (G : T → ℝ) : ℝ :=
  ⨆ st : {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r},
    |G st.1.1 - G st.1.2|

private theorem isVCType_pairClass {μ : Measure S} {f : T → S → ℝ} {r : ℝ}
    {F : S → ℝ} {A v : ℝ} (h : IsVCType (range f) F A v) (hA : 0 ≤ A) :
    IsVCType (range fun st :
      {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r} =>
        f st.1.1 - f st.1.2) (fun x => 2 * F x) (2 * A) (2 * v) := by
  refine ((h.halfDiffClass hA).image_const_mul (c := 2) (by norm_num)).mono ?_
  rintro _ ⟨st, rfl⟩
  refine ⟨fun x => (f st.1.1 x - f st.1.2 x) / 2,
    ⟨f st.1.1, mem_range_self _, f st.1.2, mem_range_self _, rfl⟩, ?_⟩
  funext x
  simp only [Pi.sub_apply]
  ring

private theorem isGaussianProcess_pair {Ω : Type u} [MeasurableSpace Ω]
    {Q : Measure Ω} {G : Ω → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) {μ : Measure S} {f : T → S → ℝ} {r : ℝ} :
    IsGaussianProcess (fun st :
      {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r} =>
        fun ω => G ω st.1.1 - G ω st.1.2) Q := by
  have h := isGaussianProcess_sub_comp (hG.comp_right (fun st : T × T => st.1))
    (fun st : T × T => (st.2, st.2))
  exact h.comp_right Subtype.val

section Covariance

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure S} [IsProbabilityMeasure μ]
  {Q : Measure Ω} [IsProbabilityMeasure Q]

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


private theorem covariance_pair {f : T → S → ℝ} {G : Ω → T → ℝ}
    (hf : ∀ t, MemLp (f t) 2 μ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (s t : T × T) :
    cov[fun ω => G ω s.1 - G ω s.2, fun ω => G ω t.1 - G ω t.2; Q] =
      ∫ x, (f s.1 x - f s.2 x) * (f t.1 x - f t.2 x) ∂μ -
        (∫ x, f s.1 x - f s.2 x ∂μ) * ∫ x, f t.1 x - f t.2 x ∂μ := by
  have he : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ] :=
    fun s t => (hcov s t).trans (covariance_eq_sub (hf s) (hf t)).symm
  rw [covariance_fun_sub_fun_sub (hG.hasGaussianLaw_eval _).memLp_two
    (hG.hasGaussianLaw_eval _).memLp_two (hG.hasGaussianLaw_eval _).memLp_two
    (hG.hasGaussianLaw_eval _).memLp_two]
  simp_rw [he]
  rw [← covariance_fun_sub_fun_sub (hf s.1) (hf s.2) (hf t.1) (hf t.2)]
  exact covariance_eq_sub ((hf s.1).sub (hf s.2)) ((hf t.1).sub (hf t.2))

end Covariance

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


private lemma pairKn_le {m n : ℕ} (hm : 0 < m) {A b sig v : ℝ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    vcComplexity 1 n (2 * A) (2 * b) sig (2 * v) ≤ 6 * vcComplexity m n A b sig v := by
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hlA : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hr : 1 ≤ b / sig := (one_le_div hsig).2 hsigb
  have he : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (by positivity)]
  have hlogr := Real.log_nonneg hr
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hM : 1 ≤ M := (by rw [he]; linarith : 1 ≤ Real.log (A * b / sig)).trans
    (le_max_right _ _)
  have h4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have he4 : Real.log ((2 * A) * (2 * b) / sig) =
      Real.log 4 + Real.log (A * b / sig) := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)]
    congr 1
    ring
  have hmax : max (Real.log n) (Real.log ((2 * A) * (2 * b) / sig)) ≤ 3 * M := by
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (by linarith)
    · rw [he4]
      have := le_max_right (Real.log n) (Real.log (A * b / sig))
      linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm1
  simp only [vcComplexity, Nat.cast_one, Real.log_one, zero_add]
  have hmult := mul_le_mul_of_nonneg_left hmax (by linarith : 0 ≤ 2 * v)
  change 2 * v * _ ≤ 6 * (Real.log m + v * M)
  nlinarith

private theorem ae_bddAbove_netModulus [Countable T] {p : ℕ} [NeZero p]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : 1 ≤ A) (hv : 0 ≤ v)
    {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hvar : ∀ s t, Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂μ)
    {τ : Fin p → T} {pr : T → Fin p} {η b : ℝ} (hη : 0 < η)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤ ENNReal.ofReal η)
    (hFb : (eLpNorm F 2 μ).toReal ≤ b) (hηb : η ≤ b) :
    ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t - G ω (τ (pr t))|) := by
  have := hG.isProbabilityMeasure
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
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
  have hnet' : ∀ t : Ti, edist t (τ' (pr t)) ≤ (η.toNNReal : ℝ≥0∞) := hnet
  have hD : ∀ u : ℝ, 0 < u → u ≤ b →
      (packingNumber u.toNNReal (univ : Set Ti) : ℝ≥0∞) ≤
        ENNReal.ofReal (A ^ v * (b / u) ^ v) := by
    intro u hu hub
    refine (ENat.toENNReal_le.2 (packingNumber_popIndex_le μ f _)).trans ?_
    exact IsVCType.lpPackingNumber_le_of_le hVC hA hv μ hFm hF2
      (by rintro _ ⟨t, rfl⟩; exact hfm t) (by rintro _ ⟨t, rfl⟩; exact hfF t) hFb hu hub
  have hcov := coveringIntegral_le_of_packingNumber_le (T := Ti)
    (Real.rpow_nonneg (zero_le_one.trans hA) _) hv hηn
    (by rw [Real.coe_toNNReal _ hη.le]; exact hηb) hD
  rw [Real.coe_toNNReal _ hη.le] at hcov
  have hE := lintegral_netModulus_le_of_isSubGaussianProcess Q hGm hsg hηn hnet'
  have hE' : ∫⁻ ω, ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ ∂Q < ⊤ := by
    refine lt_of_le_of_lt (hE.trans (mul_le_mul_right hcov _)) ?_
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable (fun ω => ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ) Q :=
    AEMeasurable.iSup fun t => ((hGm t).sub (hGm _)).eNorm
  filter_upwards [ae_lt_top' hmeas hE'.ne] with ω hω
  refine ⟨(⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ).toReal, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : ‖G' ω t - G' ω (τ' (pr t))‖ₑ ≤ ⨆ t, ‖G' ω t - G' ω (τ' (pr t))‖ₑ :=
    le_iSup (fun t => ‖G' ω t - G' ω (τ' (pr t))‖ₑ) t
  have h2 := ENNReal.toReal_mono hω.ne h1
  rwa [toReal_eNorm, Real.norm_eq_abs] at h2

/-- Ordinary all-pairs increment suprema are finite almost surely under the
countable Gaussian/VC assumptions of CCK (2016), Step 2, display (11), p. 3639.
This is derived from the finite entropy bound on the ENNReal supremum integral,
not from a tail bound on a possibly unbounded real supremum. No bounded-path
premise or uncountable intersection is imposed. -/
theorem ae_bddAbove_allPairsIncrements [Countable T] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω}
    (G : Ω → T → ℝ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    {b sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hFb : (eLpNorm F 2 μ).toReal ≤ b) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂Q, BddAbove (range fun st :
      {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ <
        ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)} => |G ω st.1.1 - G ω st.1.2|) := by
  classical
  have := hG.isProbabilityMeasure
  let r := sig * (√(n : ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let H := {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r}
  let t0 : T := Classical.arbitrary T
  let d : H := ⟨(t0, t0), by simpa using (ENNReal.ofReal_pos.2 hr)⟩
  let h : H → S → ℝ := fun st => f st.1.1 - f st.1.2
  let Z : Ω → H → ℝ := fun ω st => G ω st.1.1 - G ω st.1.2
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hh : ∀ a, MemLp (h a) 2 μ := fun a => (hf2 a.1.1).sub (hf2 a.1.2)
  have hZ : IsGaussianProcess (fun a ω => Z ω a) Q := isGaussianProcess_pair hG
  have hZ0 : ∀ a, ∫ ω, Z ω a ∂Q = 0 := by
    intro a
    rw [show (fun ω => Z ω a) = (fun ω => G ω a.1.1 - G ω a.1.2) by rfl,
      integral_sub (hG.hasGaussianLaw_eval _).integrable (hG.hasGaussianLaw_eval _).integrable,
      hG0, hG0, sub_zero]
  have hc : ∀ a a', cov[fun ω => Z ω a, fun ω => Z ω a'; Q] =
      ∫ x, h a x * h a' x ∂μ - (∫ x, h a x ∂μ) * ∫ x, h a' x ∂μ :=
    fun a a' => covariance_pair hf2 hG hcov a.1 a'.1
  have hvar := variance_increment_le_of_covariance hh hZ hc
  have hnet : ∀ a : H, eLpNorm (h a - h d) 2 μ ≤ ENNReal.ofReal r := by
    intro a
    simpa [h, d] using a.2.le
  have h2F : (eLpNorm (fun x => 2 * F x) 2 μ).toReal ≤ 2 * b := by
    rw [show (fun x => 2 * F x) = (2 : ℝ) • F by rfl, eLpNorm_const_smul,
      ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by norm_num), ENNReal.toReal_ofReal
        (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hFb (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hrb : r ≤ 2 * b := by
    dsimp [r]
    exact (mul_le_of_le_one_right hsig.le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hn1))).trans (by linarith [hsigb])
  have hb := ae_bddAbove_netModulus μ (f := h)
    (fun a => (hfm a.1.1).sub (hfm a.1.2)) (hFm.const_mul 2)
    (fun a x => by dsimp [h]; exact (abs_sub _ _).trans (by linarith [hfF a.1.1 x, hfF a.1.2 x]))
    (hF2.const_mul 2) (isVCType_pairClass hVC (by linarith [Real.exp_pos 1]))
    (by have := Real.add_one_le_exp (1 : ℝ); linarith) (by linarith) hZ hZ0 hvar hr
    (τ := fun _ : Fin 1 => d) (pr := fun _ => 0) hnet h2F
    hrb
  simpa only [Z, d, sub_self, sub_zero] using hb

/-- The literal strict all-pairs Gaussian increment bound of CCK (2016),
Step 2, display (11), p. 3639, for a countable index set and exact data covariance.
The threshold is `3(5K₀+2)σ√(Kₙ/n)`, with probability at most 1/n. The source
has an unspecified constant and 2/n. Library packing constants remain distinct
from source covering constants; the process is expressed as pair increments,
not an asserted linear-hull quotient construction. No bounded-path input is
required. The radius is STRICT, as in the source; no closed-radius density
claim or uncountable nonseparable supremum claim is made. -/
theorem measureReal_allPairsModulus_gt_vcComplexity_le [Countable T] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω}
    (G : Ω → T → ℝ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    {b sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hFb : (eLpNorm F 2 μ).toReal ≤ b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Q.real {ω | 3 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) *
        (sig * (√(n : ℝ))⁻¹) * √(vcComplexity m n A b sig v) <
          allPairsModulus μ f (sig * (√(n : ℝ))⁻¹) (G ω)} ≤ (n : ℝ)⁻¹ := by
  classical
  have := hG.isProbabilityMeasure
  let r := sig * (√(n : ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  let H := {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r}
  let t0 : T := Classical.arbitrary T
  let d : H := ⟨(t0, t0), by simpa using (ENNReal.ofReal_pos.2 hr)⟩
  let h : H → S → ℝ := fun st => f st.1.1 - f st.1.2
  let Z : Ω → H → ℝ := fun ω st => G ω st.1.1 - G ω st.1.2
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t =>
    hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))
  have hh : ∀ a, MemLp (h a) 2 μ := fun a => (hf2 a.1.1).sub (hf2 a.1.2)
  have hZ : IsGaussianProcess (fun a ω => Z ω a) Q := isGaussianProcess_pair hG
  have hZ0 : ∀ a, ∫ ω, Z ω a ∂Q = 0 := by
    intro a
    rw [show (fun ω => Z ω a) = (fun ω => G ω a.1.1 - G ω a.1.2) by rfl,
      integral_sub (hG.hasGaussianLaw_eval _).integrable (hG.hasGaussianLaw_eval _).integrable,
      hG0, hG0, sub_zero]
  have hc : ∀ a a', cov[fun ω => Z ω a, fun ω => Z ω a'; Q] =
      ∫ x, h a x * h a' x ∂μ - (∫ x, h a x ∂μ) * ∫ x, h a' x ∂μ :=
    fun a a' => covariance_pair hf2 hG hcov a.1 a'.1
  have hvar := variance_increment_le_of_covariance hh hZ hc
  have hnet : ∀ a : H, eLpNorm (h a - h d) 2 μ ≤ ENNReal.ofReal r := by
    intro a
    simpa [h, d] using a.2.le
  have h2F : (eLpNorm (fun x => 2 * F x) 2 μ).toReal ≤ 2 * b := by
    rw [show (fun x => 2 * F x) = (2 : ℝ) • F by rfl, eLpNorm_const_smul,
      ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by norm_num), ENNReal.toReal_ofReal
        (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hFb (by norm_num)
  have hp := measureReal_gaussModulus_sigma_gt_vcComplexity_le μ
    (f := h) (fun a => (hfm a.1.1).sub (hfm a.1.2)) (hFm.const_mul 2)
    (fun a x => by dsimp [h]; exact (abs_sub _ _).trans (by linarith [hfF a.1.1 x, hfF a.1.2 x]))
    (hF2.const_mul 2) (isVCType_pairClass hVC (by linarith [Real.exp_pos 1]))
    (by have := Real.exp_pos 1; linarith) (by linarith) hZ hZ0 hvar hsig
    (by linarith [hsigb]) h2F hn (τ := fun _ : Fin 1 => d) (pr := fun _ => 0) hnet 1
  have hK := pairKn_le (n := n) hm hA hv hsig hsigb
  have hsqrt : √(vcComplexity 1 n (2 * A) (2 * b) sig (2 * v)) ≤
      3 * √(vcComplexity m n A b sig v) := by
    have hk0 : 0 ≤ vcComplexity m n A b sig v :=
      zero_le_one.trans (one_le_vcComplexity hA hv hsig hsigb)
    have : vcComplexity 1 n (2 * A) (2 * b) sig (2 * v) ≤ 9 * vcComplexity m n A b sig v :=
      hK.trans (by nlinarith)
    calc √(vcComplexity 1 n (2 * A) (2 * b) sig (2 * v)) ≤
        √(9 * vcComplexity m n A b sig v) := Real.sqrt_le_sqrt this
      _ = 3 * √(vcComplexity m n A b sig v) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans hp
  simp only [mem_ofPred_eq] at hω ⊢
  have ht : (5 * (subGaussianConst.{u, w} : ℝ) + 2) * r *
      √(vcComplexity 1 n (2 * A) (2 * b) sig (2 * v)) ≤
        3 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) * r * √(vcComplexity m n A b sig v) := by
    have := mul_le_mul_of_nonneg_left hsqrt
      (by positivity : 0 ≤ (5 * (subGaussianConst.{u, w} : ℝ) + 2) * r)
    nlinarith
  have he : (⨆ a : H, |Z ω a - Z ω d|) = allPairsModulus μ f r (G ω) := by
    simp [Z, d, allPairsModulus, H]
  rw [he]
  exact ht.trans_lt hω

end

end EmpiricalProcess.SupremumCoupling
