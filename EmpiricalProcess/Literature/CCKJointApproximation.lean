/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKAllPairsModulus
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Joint pointwise and shift approximation for CCK suprema

Condition (A) of CCK (2016), p. 3635, requires one countable subclass whose
sequences approximate both functions pointwise and the shift functional.
The Gaussian reduction uses a single common whole-path uniform-L2-continuity
event, as in the source's pre-Gaussian input. It never combines uncountably
many coordinatewise null sets.
-/

namespace EmpiricalProcess.CCKJointApproximation

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric CCKModuli
  CCKPopulationNet CCKPopulationModulus CCKBootstrapRates CCKSigmaCoupling
  CCKAllPairsModulus CCKBootstrap CCKEmpiricalBootstrap CCKEmpiricalBootstrapCoupling
  SupremumGaussianApprox CCKEnvelopeEfronRates CCKEnvelopeEfronExact CCKEnvelopeRates
  CCKEfronPaper CCKMultiplierCoupling
open scoped ENNReal NNReal unitInterval

universe u w

variable {S : Type*} [MeasurableSpace S] {T : Type w}

/-- Condition (A) of CCK (2016), p. 3635, on a parametrized class:
ONE countable set of labels gives sequences converging pointwise in the data
and simultaneously in the shift. Merely separate pointwise measurability
and shift approximation are not substituted for this joint requirement. -/
def HasJointApproximation (f : T → S → ℝ) (c : T → ℝ) : Prop :=
  ∃ D : Set T, D.Countable ∧ ∀ t, ∃ a : ℕ → D,
    (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
      Tendsto (fun k => c (a k)) atTop (𝓝 (c t))

/-- The common whole-path uniform-L2-continuity property of the Gaussian
process supplied after assumptions (B)-(C) in CCK (2016), p. 3635. The
real epsilon-delta formulation uses the uncentered data L2 pseudometric.
This is one a.e. event quantified over ALL labels, not separate coordinate
continuity events; covariance alone does not imply this property for an
arbitrary uncountable version. -/
def HasUniformL2ContinuousPaths (μ : Measure S) (f : T → S → ℝ)
    {Ω : Type u} [MeasurableSpace Ω] (G : Ω → T → ℝ) (Q : Measure Ω) : Prop :=
  ∀ᵐ ω ∂Q, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
    eLpNorm (f s - f t) 2 μ < ENNReal.ofReal δ → |G ω s - G ω t| < ε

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


omit [MeasurableSpace S] in
private theorem jointApproximation_enlarge {f : T → S → ℝ} {c : T → ℝ}
    (ha : HasJointApproximation f c) {m : ℕ} (centers : Fin m → T) :
    ∃ D : Set T, D.Countable ∧ range centers ⊆ D ∧ ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)) := by
  obtain ⟨D, hD, ha⟩ := ha
  refine ⟨D ∪ range centers, hD.union (finite_range centers).countable, subset_union_right, ?_⟩
  intro t
  obtain ⟨a, hf, hc⟩ := ha t
  exact ⟨fun k => ⟨a k, Or.inl (a k).2⟩, hf, hc⟩

private theorem shiftedSup_eq_subtype [Nonempty T] {D : Set T} {c U : T → ℝ}
    (hb : BddAbove (range fun t => c t + U t))
    (ha : ∀ t, ∃ a : ℕ → D,
      Tendsto (fun k => c (a k) + U (a k)) atTop (𝓝 (c t + U t))) :
    shiftedSup c U = shiftedSup (fun d : D => c d) (fun d : D => U d) := by
  have : Nonempty D := ⟨(ha (Classical.arbitrary T)).choose 0⟩
  have hD : BddAbove (range fun d : D => c d + U d) := hb.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  unfold shiftedSup
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    obtain ⟨a, ht⟩ := ha t
    exact le_of_tendsto' ht fun k => le_ciSup hD (a k)
  · exact ciSup_le fun d => le_ciSup hb d.1

private theorem abs_shift_le_of_net [Nonempty T] {c : T → ℝ} {m : ℕ}
    (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) (t : T) :
    |c t| ≤ (∑ j, |c (centers j)|) + η := by
  obtain ⟨j, hj⟩ := hcenters t
  have hsum : |c (centers j)| ≤ ∑ j, |c (centers j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c (centers j))) (Finset.mem_univ j)
  calc |c t| = |(c t - c (centers j)) + c (centers j)| := by congr 1; ring
    _ ≤ |c t - c (centers j)| + |c (centers j)| := abs_add_le _ _
    _ ≤ _ := by linarith

private theorem bddAbove_abs_of_uniformContinuous [Nonempty T] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x)
    (hF2 : MemLp F 2 μ) {A v : ℝ} (hVC : IsVCType (range f) F A v)
    (hA : 1 ≤ A) (hv : 0 ≤ v) {U : T → ℝ}
    (hU : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
      eLpNorm (f s - f t) 2 μ < ENNReal.ofReal δ → |U s - U t| < ε) :
    BddAbove (range fun t => |U t|) := by
  classical
  obtain ⟨δ, hδ, hU⟩ := hU 1 one_pos
  let b := (eLpNorm F 2 μ).toReal + δ / 2 + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hFb : (eLpNorm F 2 μ).toReal ≤ b := by dsimp [b]; linarith
  have hδb : δ / 2 ≤ b := by
    have hnonneg : 0 ≤ (eLpNorm F 2 μ).toReal := ENNReal.toReal_nonneg
    dsimp [b]
    linarith
  obtain ⟨p, τ, pr, _, _, _, hnet⟩ := exists_cckNet_sigma μ hfm hFm hfF hF2 hA hv hVC hb
    hFb (half_pos hδ) hδb (by norm_num : 0 < (1 : ℕ))
    (c := fun _ => 0) (fun _ : Fin 1 => Classical.arbitrary T) (η := 0)
    (fun _ => ⟨0, by simp⟩)
  simp only [Nat.cast_one, Real.sqrt_one, inv_one, mul_one] at hnet
  refine ⟨1 + ∑ j, |U (τ j)|, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hd : eLpNorm (f t - f (τ (pr t))) 2 μ < ENNReal.ofReal δ :=
    (hnet t).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith))
  have hval := hU t (τ (pr t)) hd
  have hsum : |U (τ (pr t))| ≤ ∑ j, |U (τ j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (U (τ j))) (Finset.mem_univ (pr t))
  have := abs_add_le (U t - U (τ (pr t))) (U (τ (pr t)))
  rw [sub_add_cancel] at this
  linarith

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

/-- Under the joint source approximation (A), the full Gaussian shifted
supremum equals its countable restriction a.e. and is a.e. measurable.
This follows from ONE common uniform-L2-continuity event, envelope dominated
convergence, and bounded whole paths derived from VC total boundedness.
It implements the countable reduction underlying CCK (2016), assumptions
(A)-(C), p. 3635; no separate full-sup measurability/boundedness premise is
retained and no uncountable coordinatewise null union is used. -/
theorem exists_countable_gaussianSup_restriction [Nonempty T] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x)
    (hF2 : MemLp F 2 μ) {A v : ℝ} (hVC : IsVCType (range f) F A v)
    (hA : 1 ≤ A) (hv : 0 ≤ v) {c : T → ℝ} (ha : HasJointApproximation f c)
    {m : ℕ} (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω}
    (G : Ω → T → ℝ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ D : Set T, D.Countable ∧ range centers ⊆ D ∧
      (∀ t, ∃ a : ℕ → D,
        (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
          Tendsto (fun k => c (a k)) atTop (𝓝 (c t))) ∧
      ((fun ω => shiftedSup c (G ω)) =ᵐ[Q]
        (fun ω => shiftedSup (fun d : D => c d) (fun d : D => G ω d))) ∧
      AEMeasurable (fun ω => shiftedSup c (G ω)) Q ∧
      (∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t|)) := by
  obtain ⟨D, hD, hcentersD, ha⟩ := jointApproximation_enlarge ha centers
  have : Countable D := hD.to_subtype
  have heq : (fun ω => shiftedSup c (G ω)) =ᵐ[Q]
      (fun ω => shiftedSup (fun d : D => c d) (fun d : D => G ω d)) := by
    filter_upwards [huc] with ω hω
    have hGb := bddAbove_abs_of_uniformContinuous μ hfm hFm hfF hF2 hVC hA hv hω
    obtain ⟨M, hM⟩ := hGb
    have hb : BddAbove (range fun t => c t + G ω t) := by
      refine ⟨(∑ j, |c (centers j)|) + η + M, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hc := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hcenters t)
      have hg := (le_abs_self (G ω t)).trans (hM (mem_range_self t))
      linarith
    apply shiftedSup_eq_subtype hb
    intro t
    obtain ⟨a, hfa, hca⟩ := ha t
    have hL := tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
      (fun k => hfm (a k)) (hfm t) (fun k x => (abs_sub _ _).trans (by
        have h1 := hfF (a k) x
        have h2 := hfF t x
        linarith)) hfa
    exact ⟨a, hca.add (tendsto_gaussian_of_uniformContinuous μ hω hL)⟩
  have hm : AEMeasurable (fun ω => shiftedSup (fun d : D => c d)
      (fun d : D => G ω d)) Q := by
    unfold shiftedSup
    exact AEMeasurable.iSup fun d => aemeasurable_const.add (hG.aemeasurable d)
  refine ⟨D, hD, hcentersD, ha, heq, hm.congr heq.symm, ?_⟩
  filter_upwards [huc] with ω hω
  exact bddAbove_abs_of_uniformContinuous μ hfm hFm hfF hF2 hVC hA hv hω

omit [MeasurableSpace S] in
private theorem abs_empMean_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (t : T) :
    |(n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ (n : ℝ)⁻¹ * ∑ k, F (y k) := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfF t (y k))

omit [MeasurableSpace S] in
private theorem abs_efron_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y z : Fin n → S) (t : T) :
    |efronBootProc y f t z| ≤ (√(n : ℝ))⁻¹ *
      ∑ i, (F (z i) + (n : ℝ)⁻¹ * ∑ k, F (y k)) := by
  rw [efronBootProc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (abs_sub _ _).trans (add_le_add (hfF t (z i)) (abs_empMean_le_envelope hfF y t))

omit [MeasurableSpace S] in
private theorem abs_multiplier_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (e : Fin n → ℝ) (t : T) :
    |multiplierProc y f t e| ≤ (√(n : ℝ))⁻¹ *
      ∑ i, |e i| * (F (y i) + (n : ℝ)⁻¹ * ∑ k, F (y k)) := by
  rw [multiplierProc, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (hfF t (y i)) (abs_empMean_le_envelope hfF y t))) (abs_nonneg _)

omit [MeasurableSpace S] in
private theorem efronSup_eq_subtype [Nonempty T] {D : Set T}
    {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) {c : T → ℝ}
    {m : ℕ} (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (ha : ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)))
    {n : ℕ} (q : (Fin n → S) × (Fin n → Fin n)) :
    efronSupMap c f q = efronSupMap (fun d : D => c d) (fun d : D => f d) q := by
  unfold efronSupMap
  apply shiftedSup_eq_subtype
  · refine ⟨(∑ j, |c (centers j)|) + η + (√(n : ℝ))⁻¹ *
      ∑ i, (F (q.1 (q.2 i)) + (n : ℝ)⁻¹ * ∑ k, F (q.1 k)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hcenters t)
    have h2 := (le_abs_self _).trans (abs_efron_le_envelope hfF q.1 (fun i => q.1 (q.2 i)) t)
    linarith
  · intro t
    obtain ⟨a, hf, hc⟩ := ha t
    refine ⟨a, hc.add ?_⟩
    unfold efronBootProc
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      (hf (q.1 (q.2 i))).sub (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun k _ => hf (q.1 k))))

omit [MeasurableSpace S] in
private theorem multiplierSup_eq_subtype [Nonempty T] {D : Set T}
    {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) {c : T → ℝ}
    {m : ℕ} (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (ha : ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)))
    {n : ℕ} (y : Fin n → S) (e : Fin n → ℝ) :
    shiftedSup c (fun t => multiplierProc y f t e) =
      shiftedSup (fun d : D => c d) (fun d : D => multiplierProc y (fun d : D => f d) d e) := by
  apply shiftedSup_eq_subtype
  · refine ⟨(∑ j, |c (centers j)|) + η + (√(n : ℝ))⁻¹ *
      ∑ i, |e i| * (F (y i) + (n : ℝ)⁻¹ * ∑ k, F (y k)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hcenters t)
    have h2 := (le_abs_self _).trans (abs_multiplier_le_envelope hfF y e t)
    linarith
  · intro t
    obtain ⟨a, hf, hc⟩ := ha t
    refine ⟨a, hc.add ?_⟩
    unfold multiplierProc
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul ((hf (y i)).sub (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun k _ => hf (y k)))))

private theorem allPairsModulus_eq_subtype [Nonempty T] (μ : Measure S)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {D : Set T}
    (ha : ∀ t, ∃ a : ℕ → D,
      ∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x)))
    {U : T → ℝ} (hU : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
      eLpNorm (f s - f t) 2 μ < ENNReal.ofReal δ → |U s - U t| < ε)
    (hb : BddAbove (range fun t => |U t|)) {r : ℝ} (hr : 0 < r) :
    allPairsModulus μ f r U =
      allPairsModulus μ (fun d : D => f d) r (fun d : D => U d) := by
  classical
  have : Nonempty D := ⟨(ha (Classical.arbitrary T)).choose 0⟩
  let H := {st : T × T // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r}
  let HD := {st : D × D // eLpNorm (f st.1 - f st.2) 2 μ < ENNReal.ofReal r}
  have : Nonempty H := ⟨⟨(Classical.arbitrary T, Classical.arbitrary T), by simp [hr]⟩⟩
  have : Nonempty HD := ⟨⟨(Classical.arbitrary D, Classical.arbitrary D), by simp [hr]⟩⟩
  obtain ⟨M, hM⟩ := hb
  have hbH : BddAbove (range fun st : H => |U st.1.1 - U st.1.2|) := by
    refine ⟨M + M, ?_⟩
    rintro _ ⟨st, rfl⟩
    exact (abs_sub _ _).trans (add_le_add (hM (mem_range_self _)) (hM (mem_range_self _)))
  have hbD : BddAbove (range fun st : HD => |U st.1.1 - U st.1.2|) := hbH.mono (by
    rintro _ ⟨st, rfl⟩
    exact ⟨⟨(st.1.1.1, st.1.2.1), st.2⟩, rfl⟩)
  change (⨆ st : H, |U st.1.1 - U st.1.2|) = ⨆ st : HD, |U st.1.1 - U st.1.2|
  apply le_antisymm
  · refine ciSup_le fun st => ?_
    obtain ⟨a, hfa⟩ := ha st.1.1
    obtain ⟨b, hfb⟩ := ha st.1.2
    have hA := tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
      (fun k => hfm (a k)) (hfm st.1.1)
      (fun k x => (abs_sub _ _).trans (by linarith [hfF (a k) x, hfF st.1.1 x])) hfa
    have hB := tendsto_eLpNorm_sub_of_dominated (hF2.const_mul 2)
      (fun k => hfm (b k)) (hfm st.1.2)
      (fun k x => (abs_sub _ _).trans (by linarith [hfF (b k) x, hfF st.1.2 x])) hfb
    have hsum : Tendsto (fun k => eLpNorm (f st.1.1 - f st.1.2) 2 μ +
        eLpNorm (f (a k) - f st.1.1) 2 μ + eLpNorm (f (b k) - f st.1.2) 2 μ) atTop
        (𝓝 (eLpNorm (f st.1.1 - f st.1.2) 2 μ + 0 + 0)) :=
      (tendsto_const_nhds.add hA).add hB
    simp only [add_zero] at hsum
    have hev : ∀ᶠ k in atTop, eLpNorm (f (a k) - f (b k)) 2 μ < ENNReal.ofReal r := by
      filter_upwards [hsum.eventually (gt_mem_nhds st.2)] with k hk
      refine lt_of_le_of_lt ?_ hk
      have he : f (a k) - f (b k) =
          (f st.1.1 - f st.1.2) + (f (a k) - f st.1.1) - (f (b k) - f st.1.2) := by abel
      rw [he]
      exact (eLpNorm_sub_le one_le_two).trans
        (add_le_add_left (eLpNorm_add_le one_le_two) _)
    have hval := ((tendsto_gaussian_of_uniformContinuous μ hU hA).sub
      (tendsto_gaussian_of_uniformContinuous μ hU hB)).abs
    exact le_of_tendsto hval (hev.mono fun k hk => le_ciSup hbD ⟨(a k, b k), hk⟩)
  · exact ciSup_le fun st => le_ciSup hbH ⟨(st.1.1.1, st.1.2.1), st.2⟩

/-- The literal strict all-pairs bound (11) of CCK (2016), p. 3639, under
source joint approximation (A), p. 3635, with a possibly uncountable full class.
The reduction uses dominated L2 convergence and ONE common uniform-continuity
event for the entire Gaussian path. Strict-radius admissibility is preserved
eventually along each pair of approximants; no closed-boundary density claim
is made. The full modulus is a.e. equal to a measurable countable restriction
and finite on that common event. Library packing constants and the explicit
factor `3(5K₀+2)` remain; the probability is at most 1/n. -/
theorem measureReal_allPairsModulus_gt_cckKn_le_of_jointApproximation [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {A v : ℝ}
    (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    {Ω : Type u} [MeasurableSpace Ω] {Q : Measure Ω}
    (G : Ω → T → ℝ) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {b sig : ℝ}
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hFb : (eLpNorm F 2 μ).toReal ≤ b)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Q.real {ω | 3 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) *
        (sig * (√(n : ℝ))⁻¹) * √(cckKn m n A b sig v) <
          allPairsModulus μ f (sig * (√(n : ℝ))⁻¹) (G ω)} ≤ (n : ℝ)⁻¹ := by
  obtain ⟨D, hD, ha⟩ := ha
  have : Countable D := hD.to_subtype
  have : Nonempty D := ⟨(ha (Classical.arbitrary T)).choose 0⟩
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have heq : (fun ω => allPairsModulus μ f (sig * (√(n : ℝ))⁻¹) (G ω)) =ᵐ[Q]
      (fun ω => allPairsModulus μ (fun d : D => f d) (sig * (√(n : ℝ))⁻¹)
        (fun d : D => G ω d)) := by
    filter_upwards [huc] with ω hω
    exact allPairsModulus_eq_subtype μ hfm hfF hF2 (fun t =>
      ⟨(ha t).choose, (ha t).choose_spec.1⟩) hω
      (bddAbove_abs_of_uniformContinuous μ hfm hFm hfF hF2 hVC hA1 (by linarith) hω)
      (by positivity)
  have hVCd : IsVCType (range fun d : D => f d) F A v := hVC.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  have hp := CCKAllPairsModulus.measureReal_allPairsModulus_gt_cckKn_le μ
    (fun d : D => hfm d) hFm (fun d : D => hfF d) hF2 hVCd hA hv
    (fun ω (d : D) => G ω d) (hG.comp_right Subtype.val) (fun d : D => hG0 d)
    (fun d e : D => hcov d e) hsig hsigb hFb hm hn
  exact (measureReal_congr (heq.fun_comp (fun z =>
    3 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) *
      (sig * (√(n : ℝ))⁻¹) * √(cckKn m n A b sig v) < z))).trans_le hp

/-- The ordinary P-centered empirical shifted supremum admits the same
countable restriction under CCK (2016), condition (A), p. 3635. The population
centering is handled by dominated convergence, not by finite-sum continuity
alone. Equality is POINTWISE at every finite sample; boundedness follows from
the finite observed envelope values, its integrable population mean and the
finite shift net. No countability of the full class is assumed. -/
theorem exists_countable_empiricalSup_restriction [Nonempty T] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) :
    ∃ D : Set T, D.Countable ∧ ∀ (n : ℕ) (y : Fin n → S),
      shiftedSup c (fun t => (√(n : ℝ))⁻¹ * ∑ i, (f t (y i) - ∫ x, f t x ∂μ)) =
        shiftedSup (fun d : D => c d)
          (fun d : D => (√(n : ℝ))⁻¹ * ∑ i, (f d (y i) - ∫ x, f d x ∂μ)) := by
  obtain ⟨D, hD, _, ha⟩ := jointApproximation_enlarge ha centers
  have hFi : Integrable F μ := hF2.integrable one_le_two
  have hfi : ∀ t, Integrable (f t) μ := fun t =>
    (hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))).integrable one_le_two
  have hmean : ∀ t, |∫ x, f t x ∂μ| ≤ ∫ x, F x ∂μ := fun t =>
    abs_integral_le_integral_abs.trans (integral_mono (hfi t).abs hFi (hfF t))
  refine ⟨D, hD, fun n y => ?_⟩
  apply shiftedSup_eq_subtype
  · refine ⟨(∑ j, |c (centers j)|) + η + (√(n : ℝ))⁻¹ *
      ∑ i, (F (y i) + ∫ x, F x ∂μ), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hc t)
    have h2 : |(√(n : ℝ))⁻¹ * ∑ i, (f t (y i) - ∫ x, f t x ∂μ)| ≤
        (√(n : ℝ))⁻¹ * ∑ i, (F (y i) + ∫ x, F x ∂μ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (abs_sub _ _).trans (add_le_add (hfF t (y i)) (hmean t))
    exact add_le_add h1 ((le_abs_self _).trans h2)
  · intro t
    obtain ⟨a, hf, hca⟩ := ha t
    have hint : Tendsto (fun k => ∫ x, f (a k) x ∂μ) atTop (𝓝 (∫ x, f t x ∂μ)) :=
      tendsto_integral_of_dominated_convergence F (fun k => (hfm (a k)).aestronglyMeasurable)
        hFi (fun k => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          exact hfF (a k) x) (ae_of_all _ hf)
    exact ⟨a, hca.add (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => (hf (y i)).sub hint))⟩

section Couplings

variable [StandardBorelSpace S] {n : ℕ} {μ : Measure S} [IsProbabilityMeasure μ]
  {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- The Efron coupling with the full displayed sigma-scale error bound under source joint
approximation (A), CCK (2016), p. 3635, and Theorem 2.3, p. 3637.
The full index set may be uncountable. Finite-sample sums give the literal full
bootstrap supremum, while ONE common uniform-L2-continuity event gives the
original full Gaussian target law and its a.e. measurability. Bounded paths
are derived from VC total boundedness. The countable separant is enlarged by
the supplied finite shift centers, preserving m and the stated rate constants.
Library packing/34K_n, explicit lower-moment inputs, q ranges and strengthened
numeric sample conditions remain distinct from the source; this does not
assert arbitrary nonseparable Gaussian supremum control from covariance alone. -/
theorem exists_efronSup_coupled_sigma_of_jointApproximation [Nonempty T] [NeZero n] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 3 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (hKn : (34 * cckKn m n A b sig v) ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → Fin n)) × I → ℝ, Measurable W ∧
          (efronSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (efronSpace μ n).real {ω | 4 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n A b sig v)
              + 2 * efronTailRateConst.{w} * cckDelta3 b sig (34 * cckKn m n A b sig v) γ q n
              < |efronSupMap c f ω.1 - W ω|}
            ≤ (4 + CCKNonnegSums.nonnegDevConst 1 (q / 3)) * γ + efronSmallSampleConst / n
              + (n : ℝ)⁻¹ := by
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  obtain ⟨D, hD, hcentersD, happ, heq, _, hGbdd⟩ :=
    exists_countable_gaussianSup_restriction μ hfm hFm hfF hF2 hVC hA1 (by linarith)
      ha centers hcenters G hG huc
  have : Countable D := hD.to_subtype
  have : Nonempty D := ⟨(happ (Classical.arbitrary T)).choose 0⟩
  let centersD : Fin m → D := fun j => ⟨centers j, hcentersD (mem_range_self j)⟩
  have hVCd : IsVCType (range fun d : D => f d) F A v := hVC.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  have hGd : IsGaussianProcess (fun d : D => fun ω => G ω d) Q := hG.comp_right Subtype.val
  have hGbd : ∀ᵐ ω ∂Q, BddAbove (range fun d : D => |G ω d|) := by
    filter_upwards [hGbdd] with ω hω
    exact hω.mono (by rintro _ ⟨d, rfl⟩; exact mem_range_self d.1)
  have hZd : AEMeasurable (fun ω => shiftedSup (fun d : D => c d)
      (fun d : D => G ω d)) Q := by
    unfold shiftedSup
    exact AEMeasurable.iSup fun d => aemeasurable_const.add (hG.aemeasurable d)
  have hnetc : ∀ d : D, ∃ j, |c d - c (centersD j)| ≤ η := fun d => hcenters d
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    CCKSigmaCoupling.exists_efronSup_coupled_sigma_gaussian_ae
      (fun d : D => hfm d) hFm hF0 (fun d : D => hfF d) hF2 hq hb hFq hmq hsig hsigb
      (fun d : D => hf2 d) (fun d : D => hf3 d) (fun d : D => hf4i d)
      (fun d : D => hf4 d) hA hv hVCd centersD hnetc hKn hγ hγ1 hGd
      (fun d : D => hG0 d) (fun d e : D => hGcov d e) hGbd hZd
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [← Measure.map_congr heq] at hlaw
  · have hstat : ∀ q : (Fin n → S) × (Fin n → Fin n),
        efronSupMap c f q = efronSupMap (fun d : D => c d) (fun d : D => f d) q :=
      efronSup_eq_subtype hfF centers hcenters happ
    simpa only [← hstat] using hbad

/-- The multiplier coupling with the full displayed sigma-scale error bound under source joint
approximation (A), CCK (2016), p. 3635, and Theorem 2.2, p. 3637.
The full index set may be uncountable. Finite-sample sums give the literal full
bootstrap supremum, while ONE common uniform-L2-continuity event gives the
original full Gaussian target law and its a.e. measurability. Bounded paths
are derived from VC total boundedness. The countable separant is enlarged by
the supplied finite shift centers, preserving m and the stated rate constants.
Library packing/34K_n, explicit lower-moment inputs, q ranges and strengthened
numeric sample conditions remain distinct from the source; this does not
assert arbitrary nonseparable Gaussian supremum control from covariance alone. -/
theorem exists_multiplierSup_coupled_sigma_of_jointApproximation [Nonempty T] [NeZero n]
    {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ) {q b sig : ℝ} (hq : 2 ≤ q) (hb : 0 < b)
    (hFq : Integrable (fun x => |F x| ^ q) μ) (hmq : ∫ x, |F x| ^ q ∂μ ≤ b ^ q)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf4i : ∀ t, Integrable (fun x => f t x ^ 4) μ)
    (hf4 : ∀ t, ∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2)
    {A v : ℝ} (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (hSample : etaConst * (34 * cckKn m n A b sig v) ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hG0 : ∀ t, ∫ ω', G ω' t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω' => G ω' s, fun ω' => G ω' t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (ha : HasJointApproximation f c)
    (huc : HasUniformL2ContinuousPaths μ f G Q) :
    ∃ W : ((Fin n → S) × (Fin n → ℝ)) × I → ℝ, Measurable W ∧
          (multiplierSpace μ n).map (fun ω => (ω.1.1, W ω))
            = (Measure.pi fun _ : Fin n => μ).prod (Q.map fun ω' => shiftedSup c (G ω')) ∧
          (multiplierSpace μ n).real {ω | 2 * (2 * η)
              + (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹)
                * √(cckKn m n A b sig v)
              + envMultRateConst.{w} * cckDelta2 b sig (34 * cckKn m n A b sig v) γ q n
              < |shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - W ω|}
            ≤ 2 * γ + 4 / n
              + (n : ℝ)⁻¹ := by
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  obtain ⟨D, hD, hcentersD, happ, heq, _, hGbdd⟩ :=
    exists_countable_gaussianSup_restriction μ hfm hFm hfF hF2 hVC hA1 (by linarith)
      ha centers hcenters G hG huc
  have : Countable D := hD.to_subtype
  have : Nonempty D := ⟨(happ (Classical.arbitrary T)).choose 0⟩
  let centersD : Fin m → D := fun j => ⟨centers j, hcentersD (mem_range_self j)⟩
  have hVCd : IsVCType (range fun d : D => f d) F A v := hVC.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  have hGd : IsGaussianProcess (fun d : D => fun ω => G ω d) Q := hG.comp_right Subtype.val
  have hGbd : ∀ᵐ ω ∂Q, BddAbove (range fun d : D => |G ω d|) := by
    filter_upwards [hGbdd] with ω hω
    exact hω.mono (by rintro _ ⟨d, rfl⟩; exact mem_range_self d.1)
  have hZd : AEMeasurable (fun ω => shiftedSup (fun d : D => c d)
      (fun d : D => G ω d)) Q := by
    unfold shiftedSup
    exact AEMeasurable.iSup fun d => aemeasurable_const.add (hG.aemeasurable d)
  have hnetc : ∀ d : D, ∃ j, |c d - c (centersD j)| ≤ η := fun d => hcenters d
  obtain ⟨_, _, _, _, _, _, _, _, W, hW, hlaw, hbad⟩ :=
    CCKSigmaCoupling.exists_multiplierSup_coupled_sigma_gaussian_ae
      (fun d : D => hfm d) hFm hF0 (fun d : D => hfF d) hF2 hq hb hFq hmq hsig hsigb
      (fun d : D => hf2 d) (fun d : D => hf4i d) (fun d : D => hf4 d)
      hA hv hVCd centersD hnetc hSample hγ hγ1 hGd
      (fun d : D => hG0 d) (fun d e : D => hGcov d e) hGbd hZd
  refine ⟨W, hW, ?_, ?_⟩
  · rwa [← Measure.map_congr heq] at hlaw
  · have hstat : ∀ (y : Fin n → S) (e : Fin n → ℝ),
        shiftedSup c (fun t => multiplierProc y f t e) =
          shiftedSup (fun d : D => c d) (fun d : D => multiplierProc y (fun d : D => f d) d e) :=
      multiplierSup_eq_subtype hfF centers hcenters happ
    simpa only [← hstat] using hbad

end Couplings

end

end EmpiricalProcess.CCKJointApproximation
