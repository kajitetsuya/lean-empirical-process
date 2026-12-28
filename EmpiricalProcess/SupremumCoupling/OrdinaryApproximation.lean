/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.SupremumCoupling.InternalVCType
import EmpiricalProcess.SupremumCoupling.JointApproximation
import EmpiricalProcess.GaussianApproximation.CLTGaussian
import EmpiricalProcess.SupremumCoupling.LocalMaximal
import EmpiricalProcess.Coupling.StrassenCorollaries
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Ordinary CCK approximation on the original data law

CCK (2016), Theorem 2.1, p. 3636, and its proof, pp. 3639–3641, compare the
original empirical supremum with a centered Gaussian supremum. Comparison
copies live only on an auxiliary product; the final coupling adds a fresh
uniform seed and prescribes a marginal Gaussian-supremum law.
-/

namespace EmpiricalProcess.SupremumCoupling

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Metric SupremumCoupling
  SupremumGaussianApprox HighDimCLTRate
open scoped ENNReal NNReal unitInterval

/-- The two-term ordinary Gaussian approximation rate in CCK (2016),
Theorem 2.1, display (7), p. 3636. The argument K is the chosen source
complexity. This definition alone asserts no approximation theorem or
sample-admissibility implication. -/
def ordinaryCouplingRate (b sig K γ q : ℝ) (n : ℕ) : ℝ :=
  b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) +
    (b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
      (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))

variable {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem normalizedGaussianSum_map_eq {ν : Measure (Fin p → ℝ)} [IsGaussian ν]
    (hn : 0 < n) (hν0 : ∫ x, x ∂ν = 0) {Y : Fin n → Ω → Fin p → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P) :
    P.map (fun ω => (√(n : ℝ))⁻¹ • ∑ i, Y i ω) = ν := by
  let Z : Ω → Fin p → ℝ := fun ω => (√(n : ℝ))⁻¹ • ∑ i, Y i ω
  have hg : ∀ i, HasGaussianLaw (Y i) P := fun i => (hlaw i).hasGaussianLaw
  have hz : HasGaussianLaw Z P := HighDimCLTGaussian.hasGaussianLaw_normalizedSum hind hg
  have : IsGaussian (P.map Z) := hz.isGaussian_map
  apply IsGaussian.ext_covarianceBilinDual
  · rw [integral_map hz.aemeasurable aestronglyMeasurable_id]
    change (∫ ω, (√(n : ℝ))⁻¹ • ∑ i, Y i ω ∂P) = ∫ x, x ∂ν
    rw [integral_smul, integral_finsetSum _ (fun i _ => (hg i).integrable)]
    simp only [(hlaw _).integral_eq, hν0, Finset.sum_const_zero, smul_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    apply LinearMap.BilinForm.ext_of_isSymm
      isPosSemidef_covarianceBilinDual.isSymm isPosSemidef_covarianceBilinDual.isSymm
    intro L
    change covarianceBilinDual (P.map Z) L L = covarianceBilinDual ν L L
    rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
      covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
      variance_map L.continuous.aemeasurable hz.aemeasurable]
    have he : L ∘ Z = fun ω => (√(n : ℝ))⁻¹ * ∑ i, L (Y i ω) := by
      funext ω
      simp only [Z, Function.comp_apply, map_smul, map_sum, smul_eq_mul]
    rw [he, variance_const_mul]
    have hi : iIndepFun (fun i ω => L (Y i ω)) P :=
      hind.comp (fun _ => L) (fun _ => L.continuous.measurable)
    have hs := IndepFun.variance_sum (s := Finset.univ)
      (X := fun i ω => L (Y i ω)) (fun i _ => ((hg i).map_fun L).memLp_two)
      (fun i _ j _ hij => hi.indepFun hij)
    have hs' : Var[fun ω => ∑ i, L (Y i ω); P] =
        ∑ i, Var[fun ω => L (Y i ω); P] := by
      have heq : (∑ i, fun ω => L (Y i ω)) = (fun ω => ∑ i, L (Y i ω)) := by
        funext ω
        exact Finset.sum_apply _ _ _
      rw [heq] at hs
      exact hs
    rw [hs']
    have hv : ∀ i, Var[fun ω => L (Y i ω); P] = Var[L; ν] := by
      intro i
      rw [← (hlaw i).map_eq, variance_map L.continuous.aemeasurable (hlaw i).aemeasurable]
      rfl
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp


variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

private theorem maximumEnvelope_moment {F : S → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) {q : ℝ}
    (hFq : Integrable (fun x => F x ^ q) μ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun y : Fin n → S => envelopeMax F y ^ q)
      (Measure.pi fun _ : Fin n => μ) ∧
    (∫ y : Fin n → S, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) ≤
      n * ∫ x, F x ^ q ∂μ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : ∀ y : Fin n → S, envelopeMax F y ^ q ≤ ∑ i, F (y i) ^ q := by
    intro y
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => F (y i))
    rw [show envelopeMax F y = F (y i) from hi.symm]
    exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hF0 (y j)) q)
      (Finset.mem_univ i)
  have hterm : ∀ i : Fin n, Integrable (fun y : Fin n → S => F (y i) ^ q)
      (Measure.pi fun _ : Fin n => μ) := fun i =>
    integrable_comp_eval (μ := fun _ : Fin n => μ) (i := i) (f := fun x => F x ^ q) hFq
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hterm i)
  have hmax : Integrable (fun y : Fin n → S => envelopeMax F y ^ q)
      (Measure.pi fun _ : Fin n => μ) := hsum.mono'
    ((measurable_envelopeMax hFm).pow_const q).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (envelopeMax_nonneg hF0 y) q)]
      exact hb y)
  refine ⟨hmax, (integral_mono hmax hsum hb).trans_eq ?_⟩
  rw [integral_finsetSum _ (fun i _ => hterm i)]
  simp only [integral_comp_eval (μ := fun _ : Fin n => μ) hFq.aestronglyMeasurable,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem maximumEnvelope_rootMoment_le {F : S → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (hFq : Integrable (fun x => F x ^ q) μ) (hFb : ∫ x, F x ^ q ∂μ ≤ b ^ q)
    {n : ℕ} (hn : 0 < n) :
    (∫ y : Fin n → S, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) ≤
      b * (n : ℝ) ^ (1 / q) := by
  have hm := (maximumEnvelope_moment hFm hF0 hFq hn).2.trans
    (mul_le_mul_of_nonneg_left hFb (Nat.cast_nonneg n))
  have hnon : 0 ≤ ∫ y : Fin n → S, envelopeMax F y ^ q
      ∂(Measure.pi fun _ : Fin n => μ) :=
    integral_nonneg fun y => Real.rpow_nonneg (envelopeMax_nonneg hF0 y) q
  have hpow := Real.rpow_le_rpow hnon hm (by positivity : 0 ≤ 1 / q)
  rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hb q),
    ← Real.rpow_mul hb, mul_one_div_cancel hq.ne', Real.rpow_one, mul_comm] at hpow
  exact hpow

private theorem integral_empProcNorm_le_localMaximal {T : Type*} [Countable T] [Nonempty T]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {sigloc : ℝ} (hsigloc : 0 < sigloc) (hsiglocF : sigloc ≤ (eLpNorm F 2 μ).toReal)
    (hvar : ∀ t, eLpNorm (f t) 2 μ ≤ ENNReal.ofReal sigloc) {n : ℕ} (hn : 0 < n)
    (hM2 : MemLp (fun y : Fin n → S => envelopeMax F y) 2
      (Measure.pi fun _ : Fin n => μ)) :
    (∫ y, empProcNorm μ f y ∂(Measure.pi fun _ : Fin n => μ)) ≤
      4 * vcMaximalConst * √(v * sigloc ^ 2 * Real.log (A * (eLpNorm F 2 μ).toReal / sigloc)) +
      32 * vcMaximalConst ^ 2 * v * Real.log (A * (eLpNorm F 2 μ).toReal / sigloc) /
        √(n : ℝ) * (eLpNorm (fun y : Fin n → S => envelopeMax F y) 2
          (Measure.pi fun _ : Fin n => μ)).toReal := by
  have ha : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hC0 : 0 ≤ vcMaximalConst := zero_le_one.trans one_le_vcMaximalConst
  have hFn : 0 ≤ (eLpNorm F 2 μ).toReal := ENNReal.toReal_nonneg
  have hl : 0 ≤ Real.log (A * (eLpNorm F 2 μ).toReal / sigloc) :=
    Real.log_nonneg ((one_le_div hsigloc).2 (by nlinarith))
  have hc : 0 ≤ 32 * vcMaximalConst ^ 2 * v *
      Real.log (A * (eLpNorm F 2 μ).toReal / sigloc) / √(n : ℝ) := by positivity
  have hlin := lintegral_empiricalSup_le_of_isVCType μ (Set.countable_range f)
    (by rintro _ ⟨t, rfl⟩; exact hfm t) hFm
    (by rintro _ ⟨t, rfl⟩ x; exact hfF t x) hF2 hVC hA hv hsigloc hsiglocF
    (by rintro _ ⟨t, rfl⟩; exact hvar t) hn
  rw [← ENNReal.ofReal_toReal hM2.eLpNorm_ne_top, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc ENNReal.toReal_nonneg)] at hlin
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun y => empProcNorm_nonneg f y)
    (measurable_empProcNorm hfm).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (lintegral_mono fun y => ?_).trans hlin
  exact SupremumCoupling.ofReal_iSup_le fun t =>
    SupremumCoupling.ofReal_abs_empProc_le_mul_empiricalSup hn (mem_range_self t) y


private theorem envelopeMaximum_moments {F : S → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) {q b : ℝ} (hq : 4 ≤ q) (hb : 0 ≤ b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hFne : eLpNorm F 2 μ ≠ 0) {n : ℕ} (hn : 0 < n) :
    MemLp (fun y : Fin n → S => envelopeMax F y) 2
      (Measure.pi fun _ : Fin n => μ) ∧
    Integrable (fun y : Fin n → S => envelopeMax F y ^ q)
      (Measure.pi fun _ : Fin n => μ) ∧
    0 < (∫ y : Fin n → S, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) ∧
    (∫ y : Fin n → S, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ)) ^ (1 / q) ≤
      b * (n : ℝ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := by positivity
  have hnorm : MemLp F (ENNReal.ofReal q) μ :=
    (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hFb.trans_lt ENNReal.ofReal_lt_top)
  have hFi : Integrable (fun x => F x ^ q) μ := by
    simpa only [Real.norm_of_nonneg (hF0 _), ENNReal.toReal_ofReal hq0.le] using
      hnorm.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hbound : ∫ x, F x ^ q ∂μ ≤ b ^ q := by
    have h := (SupremumCoupling.integral_abs_rpow_le_of_envelopeNorm μ hq hb hFb).2
    simpa only [abs_of_nonneg (hF0 _)] using h
  have hm := maximumEnvelope_moment hFm hF0 hFi hn
  have hMq : MemLp (fun y : Fin n → S => envelopeMax F y)
      (ENNReal.ofReal q) (Measure.pi fun _ : Fin n => μ) := by
    apply (integrable_norm_rpow_iff (measurable_envelopeMax hFm).aestronglyMeasurable
      hp0 ENNReal.ofReal_ne_top).1
    simpa only [Real.norm_of_nonneg (envelopeMax_nonneg hF0 _),
      ENNReal.toReal_ofReal hq0.le] using hm.1
  have hM2 : MemLp (fun y : Fin n → S => envelopeMax F y) 2
      (Measure.pi fun _ : Fin n => μ) := hMq.mono_exponent (by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  have hIpos : 0 < ∫ x, F x ^ q ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg fun x => Real.rpow_nonneg (hF0 x) q)
    intro heq
    have hnormzero : eLpNorm F (ENNReal.ofReal q) μ = 0 := by
      rw [hnorm.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top]
      simp only [Real.norm_of_nonneg (hF0 _), ENNReal.toReal_ofReal hq0.le,
        heq.symm, Real.zero_rpow (by positivity : q⁻¹ ≠ 0), ENNReal.ofReal_zero]
    apply hFne
    have hle : eLpNorm F 2 μ ≤ eLpNorm F (ENNReal.ofReal q) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (by
        rw [← ENNReal.ofReal_ofNat 2]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    exact le_antisymm (hle.trans_eq hnormzero) bot_le
  let i0 : Fin n := ⟨0, hn⟩
  have hIle : (∫ x, F x ^ q ∂μ) ≤
      ∫ y : Fin n → S, envelopeMax F y ^ q ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [← integral_comp_eval (μ := fun _ : Fin n => μ) (i := i0) hFi.aestronglyMeasurable]
    apply integral_mono (integrable_comp_eval hFi) hm.1
    intro y
    exact Real.rpow_le_rpow (hF0 _) (le_envelopeMax F y i0) hq0.le
  exact ⟨hM2, hm.1, hIpos.trans_le hIle,
    maximumEnvelope_rootMoment_le hFm hF0 hq0 hb hFi hbound hn⟩


variable {T : Type*}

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

private theorem empiricalSup_eq_given_subtype [Nonempty T] (μ : Measure S)
    [IsProbabilityMeasure μ] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {c : T → ℝ} {D : Set T}
    (ha : ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)))
    {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) :
    ∀ (n : ℕ) (y : Fin n → S),
      shiftedSup c (fun t => (√(n : ℝ))⁻¹ * ∑ i, (f t (y i) - ∫ x, f t x ∂μ)) =
        shiftedSup (fun d : D => c d)
          (fun d : D => (√(n : ℝ))⁻¹ * ∑ i, (f d (y i) - ∫ x, f d x ∂μ)) := by
  have hFi : Integrable F μ := hF2.integrable one_le_two
  have hfi : ∀ t, Integrable (f t) μ := fun t =>
    (hF2.of_le (hfm t).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hfF t x).trans (le_abs_self _))).integrable one_le_two
  have hmean : ∀ t, |∫ x, f t x ∂μ| ≤ ∫ x, F x ∂μ := fun t =>
    abs_integral_le_integral_abs.trans (integral_mono (hfi t).abs hFi (hfF t))
  intro n y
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


private theorem ae_whole_empirical_eq_zero {S T : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {F : S → ℝ}
    {f : T → S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    (hFzero : eLpNorm F 2 μ = 0) (n : ℕ) :
    ∀ᵐ y : Fin n → S ∂(Measure.pi fun _ : Fin n => μ), ∀ t,
      (√(n : ℝ))⁻¹ * ∑ i, (f t (y i) - ∫ x, f t x ∂μ) = 0 := by
  have hFae : F =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).1 hFzero
  have hfzero : ∀ t, f t =ᵐ[μ] 0 := by
    intro t
    filter_upwards [hFae] with x hx
    have h := hfF t x
    simpa only [Pi.zero_apply, hx, abs_nonpos_iff] using h
  have hmean : ∀ t, ∫ x, f t x ∂μ = 0 := fun t => by
    rw [integral_congr_ae (hfzero t)]
    simp
  have he : ∀ i : Fin n, ∀ᵐ y : Fin n → S ∂(Measure.pi fun _ : Fin n => μ),
      F (y i) = 0 := fun i => by
    let mp := measurePreserving_eval (fun _ : Fin n => μ) i
    exact ae_of_ae_map mp.aemeasurable (mp.map_eq.symm ▸ hFae)
  filter_upwards [ae_all_iff.2 he] with y hy
  intro t
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i _
  have h : f t (y i) = 0 := by
    simpa only [hy i, abs_nonpos_iff] using hfF t (y i)
  simp only [h, hmean, sub_self]

private theorem ae_whole_gaussian_eq_zero {S T Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [Nonempty T] {μ : Measure S} [IsProbabilityMeasure μ]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {F : S → ℝ} {f : T → S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (hFzero : eLpNorm F 2 μ = 0)
    {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : SupremumCoupling.HasUniformL2ContinuousPaths μ f G Q) :
    ∀ᵐ ω ∂Q, ∀ t, G ω t = 0 := by
  classical
  let t0 : T := Classical.arbitrary T
  have hFae : F =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).1 hFzero
  have hfzero : ∀ t, f t =ᵐ[μ] 0 := by
    intro t
    filter_upwards [hFae] with x hx
    simpa only [Pi.zero_apply, hx, abs_nonpos_iff] using hfF t x
  have hmean : ∀ t, ∫ x, f t x ∂μ = 0 := fun t => by
    rw [integral_congr_ae (hfzero t)]
    simp
  have hv : Var[fun ω => G ω t0; Q] = 0 := by
    rw [← covariance_self (hG.aemeasurable t0), hcov, hmean, zero_mul, sub_zero]
    have hprod : (fun x => f t0 x * f t0 x) =ᵐ[μ] 0 := by
      filter_upwards [hfzero t0] with x hx
      simp only [hx, zero_mul, Pi.zero_apply]
    rw [integral_congr_ae hprod]
    simp
  have hanchor := ae_eq_integral_of_variance_eq_zero
    (hG.hasGaussianLaw_eval t0).memLp_two hv
  rw [hG0 t0] at hanchor
  have hdist : ∀ s t, eLpNorm (f s - f t) 2 μ = 0 := fun s t =>
    (eLpNorm_eq_zero_iff (by norm_num)).2 (by
      filter_upwards [hfzero s, hfzero t] with x hs ht
      simp only [Pi.sub_apply, hs, ht, sub_self, Pi.zero_apply])
  filter_upwards [huc, hanchor] with ω hω hω0
  intro t
  have he : G ω t = G ω t0 := by
    by_contra hne
    have hp : 0 < |G ω t - G ω t0| := abs_pos.2 (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hd⟩ := hω _ hp
    have hc := hd t t0 (by rw [hdist]; exact ENNReal.ofReal_pos.2 hδ)
    exact (lt_irrefl _) hc
  exact he.trans hω0


private theorem gaussian_comparison_rows {S T : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {ν : Measure (Fin p → ℝ)} [IsGaussian ν]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (τ : Fin p → T)
    (hf3 : ∀ t, MemLp (f t) 3 μ) (hν0 : ∀ j, ∫ x, x j ∂ν = 0)
    (hνcov : ∀ j k, cov[fun x => x j, fun x => x k; ν] = cov[f (τ j), f (τ k); μ]) :
    let R := Measure.pi fun _ : Fin n => μ.prod ν
    let X : Fin n → (Fin n → S × (Fin p → ℝ)) → Fin p → ℝ :=
      fun i ω j => f (τ j) (ω i).1 - ∫ x, f (τ j) x ∂μ
    let Y : Fin n → (Fin n → S × (Fin p → ℝ)) → Fin p → ℝ := fun i ω => (ω i).2
    (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
    iIndepFun (fun i ω => (X i ω, Y i ω)) R ∧
    (∀ i, HasLaw (Y i) ν R) ∧
    (∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) R) ∧
    (∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) R) ∧
    (∀ i j, ∫ ω, X i ω j ∂R = 0) ∧ (∀ i j, ∫ ω, Y i ω j ∂R = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * Y i ω k ∂R = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * X i ω k ∂R = ∫ ω, Y i ω j * Y i ω k ∂R) := by
  let R := Measure.pi fun _ : Fin n => μ.prod ν
  let cvec : S → Fin p → ℝ := fun x j => f (τ j) x - ∫ z, f (τ j) z ∂μ
  have hc : Measurable cvec := Measurable.of_eval fun j => (hfm (τ j)).sub_const _
  have hc3 : MemLp cvec 3 μ := memLp_pi_iff.2 fun j =>
    (hf3 (τ j)).sub (memLp_const _)
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t => (hf3 t).mono_exponent (by norm_num)
  have mpE : ∀ i : Fin n, MeasurePreserving
      (fun ω : Fin n → S × (Fin p → ℝ) => ω i) R (μ.prod ν) := fun i =>
    measurePreserving_eval (fun _ : Fin n => μ.prod ν) i
  have mpX : ∀ i : Fin n, MeasurePreserving
      (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).1) R μ := fun i =>
    measurePreserving_fst.comp (mpE i)
  have mpY : ∀ i : Fin n, MeasurePreserving
      (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).2) R ν := fun i =>
    measurePreserving_snd.comp (mpE i)
  have hY : ∀ i : Fin n, HasLaw (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).2) ν R :=
    fun i => (mpY i).hasLaw
  refine ⟨fun i => hc.comp (mpX i).measurable, fun i => (mpY i).measurable,
    ?_, hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin n => μ.prod ν)
      (X := fun _ (z : S × (Fin p → ℝ)) => (cvec z.1, z.2))
      (fun _ => ((hc.comp measurable_fst).prodMk measurable_snd).aemeasurable)
  · intro i
    have hm := (mpX i).hasLaw.memLp_fun_comp hc3
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num)
  · intro i
    have hm : MemLp (fun ω : Fin n → S × (Fin p → ℝ) => (ω i).2) 3 R :=
      (hY i).hasGaussianLaw.memLp (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num)
  · intro i j
    have hi := (mpX i).hasLaw.integral_comp
      ((hfm (τ j)).sub_const (∫ x, f (τ j) x ∂μ)).aestronglyMeasurable
    change (∫ ω, cvec (ω i).1 j ∂R) = 0
    have hi' : (∫ ω, cvec (ω i).1 j ∂R) =
        ∫ x, f (τ j) x - ∫ z, f (τ j) z ∂μ ∂μ := by
      simpa only [Function.comp_def, cvec] using hi
    rw [hi']
    rw [integral_sub ((hf2 _).integrable one_le_two) (integrable_const _)]
    simp
  · intro i j
    simpa only [Function.comp_def] using
      ((hY i).integral_comp (measurable_pi_apply j).aestronglyMeasurable).trans (hν0 j)
  · intro i j k
    have hm : Measurable (fun z : S × (Fin p → ℝ) => cvec z.1 j * z.2 k) :=
      (((measurable_pi_apply j).comp hc).comp measurable_fst).mul
        ((measurable_pi_apply k).comp measurable_snd)
    have hi := (mpE i).hasLaw.integral_comp hm.aestronglyMeasurable
    change (∫ ω, cvec (ω i).1 j * (ω i).2 k ∂R) = 0
    change (∫ ω, ((fun z : S × (Fin p → ℝ) => cvec z.1 j * z.2 k) ∘
      (fun ω => ω i)) ω ∂R) = 0
    rw [hi, integral_prod_mul (μ := μ) (ν := ν)
      (fun x : S => cvec x j) (fun x : Fin p → ℝ => x k), hν0 k, mul_zero]
  · intro i j k
    have hx := (mpX i).hasLaw.integral_comp
      (((measurable_pi_apply j).comp hc).mul ((measurable_pi_apply k).comp hc)).aestronglyMeasurable
    have hy := (hY i).integral_comp
      ((measurable_pi_apply j).mul (measurable_pi_apply k)).aestronglyMeasurable
    change (∫ ω, cvec (ω i).1 j * cvec (ω i).1 k ∂R) =
      ∫ ω, (ω i).2 j * (ω i).2 k ∂R
    have hx' : (∫ ω, cvec (ω i).1 j * cvec (ω i).1 k ∂R) =
        ∫ x, cvec x j * cvec x k ∂μ := by
      simpa only [Function.comp_def, Pi.mul_apply] using hx
    have hy' : (∫ ω, (ω i).2 j * (ω i).2 k ∂R) =
        ∫ x : Fin p → ℝ, x j * x k ∂ν := by
      simpa only [Function.comp_def, Pi.mul_apply] using hy
    rw [hx', hy']
    change cov[f (τ j), f (τ k); μ] = ∫ x, x j * x k ∂ν
    rw [← hνcov j k, covariance_eq_sub
      (IsGaussian.hasGaussianLaw_id.eval j).memLp_two
      (IsGaussian.hasGaussianLaw_id.eval k).memLp_two, hν0, hν0, zero_mul, sub_zero]
    rfl


private theorem hasGaussianLaw_finiteNet {Ω' T : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (τ : Fin p → T) :
    HasGaussianLaw (fun ω j => G ω (τ j)) Q := by
  classical
  let L : (↥(Finset.univ : Finset (Fin p)) → ℝ) →L[ℝ] (Fin p → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj ⟨j, Finset.mem_univ j⟩
  convert ((hG.comp_right τ).hasGaussianLaw Finset.univ).map L using 1
  rfl

private theorem finiteGaussianNet_properties {S T Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω'] {μ : Measure S} {Q : Measure Ω'}
    {f : T → S → ℝ} {G : Ω' → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGc : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ])
    (τ : Fin p → T) :
    let ν := Q.map (fun ω j => G ω (τ j))
    IsGaussian ν ∧ (∫ x, x ∂ν) = 0 ∧
      ∀ j k, cov[fun x => x j, fun x => x k; ν] = cov[f (τ j), f (τ k); μ] := by
  let ν := Q.map (fun ω j => G ω (τ j))
  have hnet := hasGaussianLaw_finiteNet hG τ
  have hν : IsGaussian ν := hnet.isGaussian_map
  have : IsGaussian ν := hν
  have hlaw : HasLaw (fun ω j => G ω (τ j)) ν Q := hasLaw_map hnet.aemeasurable
  have hcoord : ∀ j, ∫ x : Fin p → ℝ, x j ∂ν = 0 := by
    intro j
    have h := hlaw.integral_comp (measurable_pi_apply j).aestronglyMeasurable
    exact h.symm.trans (hG0 (τ j))
  refine ⟨hν, ?_, ?_⟩
  · ext j
    have hi := (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ).integral_comp_comm
      (IsGaussian.integrable_id (μ := ν))
    exact hi.symm.trans (hcoord j)
  · intro j k
    exact (hlaw.covariance_fun_comp (measurable_pi_apply j).aemeasurable
      (measurable_pi_apply k).aemeasurable).symm.trans (hGc (τ j) (τ k))


private theorem halfDifference_entropy_le_vcComplexity {a A b sig v : ℝ} {m n : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hsig : 0 < sig) (hsigb : sig ≤ b) (hn : 0 < n) :
    2 * v * Real.log (4 * A * a / min (sig / (2 * √(n : ℝ))) a) ≤
      10 * vcComplexity m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  let K := vcComplexity m n A b sig v
  let r := sig / (2 * √(n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 < b := hsig.trans_le hsigb
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hv0 : 0 ≤ v := by linarith
  have hlogA : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hlogbs : 0 ≤ Real.log (b / sig) := Real.log_nonneg ((one_le_div hsig).2 hsigb)
  have hAB : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (div_pos hb hsig).ne']
  have hAM : Real.log A ≤ M := le_max_of_le_right (by rw [hAB]; linarith)
  have hM1 : 1 ≤ M := hlogA.trans hAM
  have hLM : Real.log n ≤ M := le_max_left _ _
  have hBM : Real.log (A * b / sig) ≤ M := le_max_right _ _
  have hVM : v * M ≤ K := by
    dsimp [K, vcComplexity, M]
    exact le_add_of_nonneg_left (Real.log_natCast_nonneg m)
  have hK0 : 0 ≤ K := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rcases le_total a r with har | hra
  · rw [min_eq_right har]
    have he : 4 * A * a / a = 4 * A := by field_simp
    rw [he, Real.log_mul (by norm_num) hA0.ne']
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith
    have ht : v * Real.log A ≤ v * M := mul_le_mul_of_nonneg_left hAM hv0
    have ht4 := mul_le_mul_of_nonneg_left hlog4 hv0
    have hvM : v ≤ v * M := le_mul_of_one_le_right hv0 hM1
    nlinarith
  · rw [min_eq_left hra]
    have hratio : 4 * A * a / r ≤ 8 * A * b * √(n : ℝ) / sig := by
      calc 4 * A * a / r ≤ 4 * A * b / r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) hr.le
        _ = _ := by dsimp [r]; field_simp; ring
    have hl := Real.log_le_log (by positivity : 0 < 4 * A * a / r) hratio
    have he : 8 * A * b * √(n : ℝ) / sig = 8 * (A * b / sig) * √(n : ℝ) := by ring
    rw [he, Real.log_mul (by positivity) hs.ne',
      Real.log_mul (by norm_num) (by positivity), Real.sqrt_eq_rpow,
      Real.log_rpow hn0] at hl
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
      linarith
    have hu : Real.log (4 * A * a / r) ≤ (9 / 2 : ℝ) * M := by linarith
    have ht := mul_le_mul_of_nonneg_left hu hv0
    change 2 * v * Real.log (4 * A * a / r) ≤ 10 * K
    nlinarith


private theorem firstRate_eq_maximumScale {b K γ q : ℝ} {n : ℕ}
    (hγ : 0 < γ) (hn : 0 < n) :
    b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)) =
      b * K * (n : ℝ) ^ (1 / q) / (γ ^ (1 / q) * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_sub hn0, ← Real.sqrt_eq_rpow]
  have hnq : (n : ℝ) ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
  have hγq : γ ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  field_simp

private theorem empirical_threshold_le_firstRate
    {E s H nu C0 K b sig γ q : ℝ} {n : ℕ}
    (hn : 0 < n) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hK : 1 ≤ K) (hC0 : 1 ≤ C0) (hb : 0 < b) (hsig : 0 ≤ sig) (hsigb : sig ≤ b)
    (hsr : s ≤ sig / (2 * √(n : ℝ)))
    (hHK : H ≤ 10 * K) (hlogK : Real.log n ≤ K)
    (hnu : 0 ≤ nu) (hnub : nu ≤ b * (n : ℝ) ^ (1 / q))
    (hE : E ≤ 4 * C0 * s * √H + 32 * C0 ^ 2 * H * nu / √(n : ℝ)) :
    2 * E + s * √(2 * Real.log n) + 4 * nu / √(n : ℝ) +
      ((8 / 3 : ℝ) * Real.log n + 7) * (nu / γ ^ (1 / q) / √(n : ℝ)) ≤
      10000 * (C0 + 1) ^ 2 *
        (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hC00 : 0 ≤ C0 := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hγq0 : 0 < γ ^ (1 / q) := Real.rpow_pos_of_pos hγ _
  have hγq1 : γ ^ (1 / q) ≤ 1 := Real.rpow_le_one hγ.le hγ1 (by positivity)
  have hnq1 : 1 ≤ (n : ℝ) ^ (1 / q) := Real.one_le_rpow hn1 (by positivity)
  let R := b * K * (n : ℝ) ^ (1 / q) / (γ ^ (1 / q) * √(n : ℝ))
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hsqrtH : √H ≤ 4 * K := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hsqrtL : √(2 * Real.log n) ≤ 2 * K :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hbase : b * K / √(n : ℝ) ≤ R := by
    dsimp [R]
    apply (le_div_iff₀ (mul_pos hγq0 hroot)).2
    have h1 : b * K * γ ^ (1 / q) ≤ b * K :=
      mul_le_of_le_one_right (by positivity) hγq1
    have h2 : b * K ≤ b * K * (n : ℝ) ^ (1 / q) :=
      le_mul_of_one_le_right (by positivity) hnq1
    have he : b * K / √(n : ℝ) * (γ ^ (1 / q) * √(n : ℝ)) =
        b * K * γ ^ (1 / q) := by field_simp
    rw [he]
    exact h1.trans h2
  have hnuR : nu / √(n : ℝ) ≤ R := by
    have h1 : nu / √(n : ℝ) ≤ b * (n : ℝ) ^ (1 / q) / √(n : ℝ) :=
      div_le_div_of_nonneg_right hnub hroot.le
    refine h1.trans ?_
    dsimp [R]
    apply (le_div_iff₀ (mul_pos hγq0 hroot)).2
    have he : b * (n : ℝ) ^ (1 / q) / √(n : ℝ) *
        (γ ^ (1 / q) * √(n : ℝ)) = b * (n : ℝ) ^ (1 / q) * γ ^ (1 / q) := by
      field_simp
    rw [he]
    have he' := mul_le_mul_of_nonneg_left (hγq1.trans hK)
      (mul_nonneg hb.le (Real.rpow_nonneg hn0.le (1 / q)))
    nlinarith
  have hsE : 4 * C0 * s * √H ≤ 8 * C0 * R := by
    calc 4 * C0 * s * √H ≤ 4 * C0 * (sig / (2 * √(n : ℝ))) * (4 * K) := by gcongr
      _ ≤ 8 * C0 * (b * K / √(n : ℝ)) := by
        have he : 4 * C0 * (sig / (2 * √(n : ℝ))) * (4 * K) =
            8 * C0 * (sig * K / √(n : ℝ)) := by ring
        rw [he]
        gcongr
      _ ≤ 8 * C0 * R := mul_le_mul_of_nonneg_left hbase (by positivity)
  have hnuK : K * nu / √(n : ℝ) ≤ R := by
    dsimp [R]
    have hγinv : 1 ≤ (γ ^ (1 / q))⁻¹ := (one_le_inv₀ hγq0).2 hγq1
    calc K * nu / √(n : ℝ) ≤ K * (b * (n : ℝ) ^ (1 / q)) / √(n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnub hK0) hroot.le
      _ = b * K * (n : ℝ) ^ (1 / q) / √(n : ℝ) := by ring
      _ ≤ b * K * (n : ℝ) ^ (1 / q) / √(n : ℝ) * (γ ^ (1 / q))⁻¹ :=
        le_mul_of_one_le_right (by positivity) hγinv
      _ = _ := by ring
  have hHE : 32 * C0 ^ 2 * H * nu / √(n : ℝ) ≤ 320 * C0 ^ 2 * R := by
    calc 32 * C0 ^ 2 * H * nu / √(n : ℝ) ≤
          32 * C0 ^ 2 * (10 * K) * nu / √(n : ℝ) := by gcongr
      _ = 320 * C0 ^ 2 * (K * nu / √(n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnuK (by positivity)
  have hsL : s * √(2 * Real.log n) ≤ R := by
    calc s * √(2 * Real.log n) ≤ sig / (2 * √(n : ℝ)) * (2 * K) := by gcongr
      _ ≤ b * K / √(n : ℝ) := by
        have he : sig / (2 * √(n : ℝ)) * (2 * K) = sig * K / √(n : ℝ) := by ring
        rw [he]
        gcongr
      _ ≤ R := hbase
  have hlast : ((8 / 3 : ℝ) * Real.log n + 7) *
      (nu / γ ^ (1 / q) / √(n : ℝ)) ≤ 10 * R := by
    have hcoef : (8 / 3 : ℝ) * Real.log n + 7 ≤ 10 * K := by linarith
    calc _ ≤ (10 * K) * ((b * (n : ℝ) ^ (1 / q)) / γ ^ (1 / q) / √(n : ℝ)) := by
          gcongr
      _ = 10 * R := by dsimp [R]; ring
  rw [firstRate_eq_maximumScale hγ hn]
  change _ ≤ 10000 * (C0 + 1) ^ 2 * R
  have hE' : E ≤ (8 * C0 + 320 * C0 ^ 2) * R := by nlinarith
  have hnu4 : 4 * nu / √(n : ℝ) ≤ 4 * R := by
    convert mul_le_mul_of_nonneg_left hnuR (by norm_num : (0 : ℝ) ≤ 4) using 1; ring
  have hsum : 2 * E + s * √(2 * Real.log n) + 4 * nu / √(n : ℝ) +
      ((8 / 3 : ℝ) * Real.log n + 7) * (nu / γ ^ (1 / q) / √(n : ℝ)) ≤
        (16 * C0 + 640 * C0 ^ 2 + 15) * R := by nlinarith
  have hc : 16 * C0 + 640 * C0 ^ 2 + 15 ≤ 10000 * (C0 + 1) ^ 2 := by nlinarith
  exact hsum.trans (mul_le_mul_of_nonneg_right hc hR0)


private theorem rows_projection_preserving {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ))
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (ω : Fin n → S × (Fin p → ℝ)) i => (ω i).1)
      (Measure.pi fun _ : Fin n => μ.prod ν) (Measure.pi fun _ : Fin n => μ) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_fst

private theorem rows_empirical_identity {S T : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ))
    [IsProbabilityMeasure ν] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) (n : ℕ)
    (ω : Fin n → S × (Fin p → ℝ)) (t : T) :
    centeredEmpProc (Measure.pi fun _ : Fin n => μ.prod ν) (fun i z => (z i).1) f t ω =
      (√(n : ℝ))⁻¹ * ∑ i, (f t (ω i).1 - ∫ x, f t x ∂μ) := by
  unfold centeredEmpProc
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  let mp := measurePreserving_fst.comp
    (measurePreserving_eval (fun _ : Fin n => μ.prod ν) i)
  simpa only [Function.comp_def] using mp.hasLaw.integral_comp (hfm t).aestronglyMeasurable

private theorem measureReal_rows_statistic {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ))
    [IsProbabilityMeasure ν] {n : ℕ} {V : (Fin n → S) → ℝ} (hV : Measurable V)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (Measure.pi fun _ : Fin n => μ.prod ν).real {ω | V (fun i => (ω i).1) ∈ A} =
      (Measure.pi fun _ : Fin n => μ).real {y | V y ∈ A} :=
  (rows_projection_preserving μ ν n).hasLaw.measureReal_eq (hV hA)


private theorem normalizedGaussianRows_map_eq {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ)) [IsGaussian ν]
    (hn : 0 < n) (hν0 : ∫ x, x ∂ν = 0) :
    (Measure.pi fun _ : Fin n => μ.prod ν).map
      (HighDimCLTRate.normSum (fun i (ω : Fin n → S × (Fin p → ℝ)) => (ω i).2)) = ν := by
  apply normalizedGaussianSum_map_eq hn hν0
  · exact iIndepFun_pi (μ := fun _ : Fin n => μ.prod ν)
      (X := fun _ (z : S × (Fin p → ℝ)) => z.2) (fun _ => measurable_snd.aemeasurable)
  · intro i
    exact (measurePreserving_snd.comp
      (measurePreserving_eval (fun _ : Fin n => μ.prod ν) i)).hasLaw


private theorem exists_everywhere_good_pair {Ω' A : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] (Y : Ω' → A) (good : A → Prop)
    (hgood : ∀ᵐ ω ∂Q, good (Y ω)) :
    ∃ Y' : Ω' → A, (∀ ω, good (Y' ω)) ∧ Y' =ᵐ[Q] Y := by
  classical
  obtain ⟨ω0, hω0⟩ := hgood.exists
  let Y' : Ω' → A := fun ω => if good (Y ω) then Y ω else Y ω0
  refine ⟨Y', fun ω => ?_, ?_⟩
  · by_cases h : good (Y ω)
    · simpa only [Y', ite_eq_left h] using h
    · simpa only [Y', ite_eq_right h] using hω0
  · filter_upwards [hgood] with ω hω
    simp only [Y', ite_eq_left hω]


private theorem variance_increment_le_of_covariance {S T Omega : Type*}
    [MeasurableSpace S] [MeasurableSpace Omega] {mu : Measure S} [IsProbabilityMeasure mu]
    {Q : Measure Omega} [IsProbabilityMeasure Q] {f : T → S → ℝ} {G : Omega → T → ℝ}
    (hf : ∀ t, MemLp (f t) 2 mu) (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂mu - (∫ x, f s x ∂mu) * ∫ x, f t x ∂mu) (s t : T) :
    Var[fun ω => G ω s - G ω t; Q] ≤ ∫ x, (f s x - f t x) ^ 2 ∂mu := by
  have hcov' : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; mu] :=
    fun s t => (hcov s t).trans (covariance_eq_sub (hf s) (hf t)).symm
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hGdiff : MemLp (fun ω => G ω s - G ω t) 2 Q := hs.sub ht
  have hFdiff : MemLp (fun x => f s x - f t x) 2 mu := (hf s).sub (hf t)
  have he : cov[fun ω => G ω s - G ω t, fun ω => G ω s - G ω t; Q] =
      cov[fun x => f s x - f t x, fun x => f s x - f t x; mu] := by
    rw [covariance_fun_sub_fun_sub hs ht hs ht,
      covariance_fun_sub_fun_sub (hf s) (hf t) (hf s) (hf t)]
    simp_rw [hcov']
  rw [← covariance_self (X := fun ω => G ω s - G ω t) hGdiff.aemeasurable, he,
    covariance_self (X := fun x => f s x - f t x) hFdiff.aemeasurable,
    variance_eq_sub hFdiff]
  exact sub_le_self _ (sq_nonneg _)


private theorem measureReal_halfClass_gt_firstRate {U : Type*} [Countable U] [Nonempty U]
    {g : U → S → ℝ} (hgm : ∀ u, Measurable (g u)) {F : S → ℝ}
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hgF : ∀ u x, |g u x| ≤ F x)
    {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hFne : eLpNorm F 2 μ ≠ 0) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVC : IsVCType (range g) F (4 * A) (2 * v))
    (hsig : 0 < sig) (hsigb : sig ≤ b) {m n : ℕ} (hn : 0 < n)
    (hvar : ∀ u, eLpNorm (g u) 2 μ ≤ ENNReal.ofReal (sig / (2 * √(n : ℝ))))
    {γ : ℝ} (hγ : 0 < γ) (hγhalf : γ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n => μ).real {y |
      10000 * (vcMaximalConst + 1) ^ 2 *
        (b * vcComplexity m n A b sig v / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))) <
          empProcNorm μ g y} ≤ (n : ℝ)⁻¹ + 3 * γ := by
  let Pn := Measure.pi fun _ : Fin n => μ
  let a := (eLpNorm F 2 μ).toReal
  let s := min (sig / (2 * √(n : ℝ))) a
  let H := 2 * v * Real.log (4 * A * a / s)
  let nu := (∫ y : Fin n → S, envelopeMax F y ^ q ∂Pn) ^ (1 / q)
  let E := ∫ y : Fin n → S, empProcNorm μ g y ∂Pn
  let K := vcComplexity m n A b sig v
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hF2 := (SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb).1
  have ha : 0 < a := ENNReal.toReal_pos hFne hF2.eLpNorm_ne_top
  have hab : a ≤ b := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb).2.2.2
    simpa only [ENNReal.toReal_ofReal hb.le] using h
  have hs : 0 < s := lt_min (by positivity) ha
  have hsa : s ≤ a := min_le_right _ _
  have hsr : s ≤ sig / (2 * √(n : ℝ)) := min_le_left _ _
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hA4 : Real.exp 1 ≤ 4 * A := by linarith
  have h2v : 1 ≤ 2 * v := by linarith
  have hH : 0 ≤ H := by
    have hl : 0 ≤ Real.log (4 * A * a / s) :=
      Real.log_nonneg ((one_le_div hs).2 (by nlinarith))
    dsimp [H]
    positivity
  have hHK : H ≤ 10 * K := halfDifference_entropy_le_vcComplexity ha hab hA hv hsig hsigb hn
  have hK : 1 ≤ K := one_le_vcComplexity hA hv hsig hsigb
  have hlogK : Real.log n ≤ K := by
    let M := max (Real.log n) (Real.log (A * b / sig))
    have hM0 : 0 ≤ M := (Real.log_natCast_nonneg n).trans (le_max_left _ _)
    have hMn : Real.log n ≤ M := le_max_left _ _
    have hvM : M ≤ v * M := le_mul_of_one_le_left hM0 hv
    have hMK : v * M ≤ K := by
      dsimp [K, vcComplexity, M]
      exact le_add_of_nonneg_left (Real.log_natCast_nonneg m)
    exact hMn.trans (hvM.trans hMK)
  have hg2 : ∀ u, MemLp (g u) 2 μ := fun u => hF2.mono' (hgm u).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgF u x)
  have hvarS : ∀ u, eLpNorm (g u) 2 μ ≤ ENNReal.ofReal s := by
    intro u
    rw [ENNReal.ofReal_min]
    refine le_min (hvar u) ?_
    have h := eLpNorm_mono_real (μ := μ) (p := 2) (hgm u).aestronglyMeasurable
      (fun x => by simpa only [Real.norm_eq_abs] using hgF u x)
    exact h.trans_eq (ENNReal.ofReal_toReal hF2.eLpNorm_ne_top).symm
  have hraw : ∀ u, ∫ x, g u x ^ 2 ∂μ ≤ s ^ 2 := by
    intro u
    have h := hvarS u
    rw [eLpNorm_two_eq_ofReal_sqrt (hg2 u)] at h
    have hroot := (ENNReal.ofReal_le_ofReal_iff hs.le).1 h
    have hi : 0 ≤ ∫ x, g u x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    calc (∫ x, g u x ^ 2 ∂μ) = (√(∫ x, g u x ^ 2 ∂μ)) ^ 2 :=
        (Real.sq_sqrt hi).symm
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  have hm := envelopeMaximum_moments hFm hF0 hq hb.le hFb hFne hn
  have hMq : MemLp (fun y : Fin n → S => envelopeMax F y) (ENNReal.ofReal q) Pn := by
    apply (integrable_norm_rpow_iff (measurable_envelopeMax hFm).aestronglyMeasurable
      (by positivity : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top).1
    simpa only [Real.norm_of_nonneg (envelopeMax_nonneg hF0 _),
      ENNReal.toReal_ofReal hq0.le] using hm.2.1
  have hMnu : (eLpNorm (fun y : Fin n → S => envelopeMax F y) 2 Pn).toReal ≤ nu := by
    have hmono : eLpNorm (fun y : Fin n → S => envelopeMax F y) 2 Pn ≤
        eLpNorm (fun y : Fin n → S => envelopeMax F y) (ENNReal.ofReal q) Pn :=
      eLpNorm_le_eLpNorm_of_exponent_le (by
        rw [← ENNReal.ofReal_ofNat 2]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    have h := ENNReal.toReal_mono hMq.eLpNorm_ne_top hmono
    rw [hMq.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top] at h
    simp only [Real.norm_of_nonneg (envelopeMax_nonneg hF0 _),
      ENNReal.toReal_ofReal hq0.le] at h
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun y => Real.rpow_nonneg (envelopeMax_nonneg hF0 y) q) _)] at h
    simpa only [nu, one_div] using h
  have hnu0 : 0 ≤ nu := Real.rpow_nonneg
    (integral_nonneg fun y => Real.rpow_nonneg (envelopeMax_nonneg hF0 y) q) _
  have hnuB : nu ≤ b * (n : ℝ) ^ (1 / q) := hm.2.2.2
  have hE : E ≤ 4 * vcMaximalConst * s * √H +
      32 * vcMaximalConst ^ 2 * H * nu / √(n : ℝ) := by
    have he := integral_empProcNorm_le_localMaximal hgm hFm hgF hF2 hVC hA4 h2v
      hs hsa hvarS hn hm.1
    have hroot : √((2 * v) * s ^ 2 * Real.log (4 * A * a / s)) = s * √H := by
      rw [show (2 * v) * s ^ 2 * Real.log (4 * A * a / s) = s ^ 2 * H by dsimp [H]; ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    change E ≤ _ at he
    rw [hroot] at he
    refine he.trans ?_
    calc _ = 4 * vcMaximalConst * s * √H +
          32 * vcMaximalConst ^ 2 * H *
            (eLpNorm (fun y : Fin n → S => envelopeMax F y) 2 Pn).toReal / √(n : ℝ) := by
              dsimp [H, a, Pn]
              ring
      _ ≤ _ := by gcongr
  have ht := empirical_threshold_le_firstRate hn hq0 hγ (by linarith)
    hK one_le_vcMaximalConst hb hsig.le hsigb hsr hHK hlogK hnu0 hnuB hE
  have htail := measureReal_empProcNorm_gt_le_of_maxMoment hgm hFm hF2 hgF hs hraw hn
    (by linarith : 1 ≤ q) hm.2.1 hm.2.2.1 hγ hγhalf (α := 1) (t := Real.log n)
    one_pos (Real.log_natCast_nonneg n)
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, one_mul, mul_one, div_one,
    show (2 : ℝ) + 2 / 3 = 8 / 3 by norm_num] at htail
  rw [Real.exp_neg, Real.exp_log hn0] at htail
  refine (measureReal_mono (fun y hy => ?_)).trans htail
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have hh := ht.trans_lt hy
  dsimp [E, nu, Pn] at hh
  convert hh using 1; ring


private lemma measureReal_norm_gt_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {V : ℝ}
    (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ V ^ 2) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < ‖Y ω‖} ≤ 2 * p * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
  have hcoef : ((V ^ 2).toNNReal : ℝ) = V ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hsub : ∀ j, HasSubgaussianMGF (fun ω => Y ω j) (V ^ 2).toNNReal P := by
    intro j
    have h := HighDimCLTGaussian.hasSubgaussianMGF_of_hasGaussianLaw
      (hY.map_fun (ContinuousLinearMap.proj j)) (h0 j)
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hcoef]
    have := hvar j
    have : 0 ≤ t ^ 2 := sq_nonneg t
    have := mul_le_mul_of_nonneg_right (hvar j) this
    change Var[fun ω => Y ω j; P] * t ^ 2 / 2 ≤ V ^ 2 * t ^ 2 / 2
    linarith
  have hset : {ω | x < ‖Y ω‖}
      ⊆ ⋃ j, ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω}) := by
    intro ω hω
    obtain ⟨j, hj⟩ := HighDimCLTGaussian.exists_norm_le_abs (Y ω)
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, Pi.neg_apply]
    refine ⟨j, ?_⟩
    have h' : x < |Y ω j| := lt_of_lt_of_le hω hj
    rcases abs_cases (Y ω j) with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; linarith
  refine (measureReal_mono hset).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have hj : ∀ j, P.real ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω})
      ≤ 2 * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
    intro j
    refine (measureReal_union_le _ _).trans ?_
    have h1 := (hsub j).measure_ge_le hx
    have h2 := (hsub j).neg.measure_ge_le hx
    rw [hcoef] at h1 h2
    have e : -x ^ 2 / (2 * V ^ 2) = -(x ^ 2 / (2 * V ^ 2)) := by ring
    rw [e] at h1 h2
    linarith
  calc ∑ j, P.real ({ω | x ≤ Y ω j} ∪ {ω | x ≤ (-fun ω => Y ω j) ω})
      ≤ ∑ _j : Fin p, 2 * Real.exp (-(x ^ 2 / (2 * V ^ 2))) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = 2 * p * Real.exp (-(x ^ 2 / (2 * V ^ 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The Gaussian tail term through an exponential tail and [CCK16], Lemma 6.6**: for a centered
Gaussian vector `Y` in `ℝᵖ` with `Var Yⱼ ≤ V²` (`V > 0`) and `T₀ > 0`,
`E[‖Y‖³ 1{‖Y‖ > T₀}] ≤ 12 p (T₀ + V²/T₀)³ exp(−T₀²/(2V²))`. The tail
`P(‖Y‖ > x) ≤ 2p exp(−x²/(2V²)) ≤ A exp(−x/B)` with `A = 2p exp(T₀²/(2V²))`, `B = V²/T₀` is
exponential, and Lemma 6.6 (`SupremumCoupling.setIntegral_pow_three_le_of_tail`) at `t = T₀`
gives the bound. -/
private lemma setIntegral_norm_pow_three_le_of_hasGaussianLaw [NeZero p] {Y : Ω → Fin p → ℝ}
    (hY : HasGaussianLaw Y P) (hYm : Measurable Y) (h0 : ∀ j, ∫ ω, Y ω j ∂P = 0) {V : ℝ}
    (hV : 0 < V) (hvar : ∀ j, Var[fun ω => Y ω j; P] ≤ V ^ 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    IntegrableOn (fun ω => ‖Y ω‖ ^ 3) {ω | T₀ < ‖Y ω‖} P ∧
      ∫ ω in {ω | T₀ < ‖Y ω‖}, ‖Y ω‖ ^ 3 ∂P
        ≤ 12 * p * (T₀ + V ^ 2 / T₀) ^ 3 * Real.exp (-(T₀ ^ 2 / (2 * V ^ 2))) := by
  set A := 2 * (p : ℝ) * Real.exp (T₀ ^ 2 / (2 * V ^ 2)) with hA
  set B := V ^ 2 / T₀ with hB
  have hB0 : 0 < B := by positivity
  have htail : ∀ x, 0 < x → P.real {ω | x < ‖Y ω‖} ≤ A * Real.exp (-(x / B)) := by
    intro x hx
    refine (measureReal_norm_gt_le_of_hasGaussianLaw hY h0 hvar hx.le).trans ?_
    rw [hA, mul_assoc (2 * (p : ℝ)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have e1 : x / B = x * T₀ / V ^ 2 := by rw [hB]; field_simp
    have e2 : T₀ ^ 2 / (2 * V ^ 2) + -(x * T₀ / V ^ 2) + x ^ 2 / (2 * V ^ 2)
        = (x - T₀) ^ 2 / (2 * V ^ 2) := by field_simp; ring
    have : 0 ≤ (x - T₀) ^ 2 / (2 * V ^ 2) := by positivity
    rw [e1]
    linarith
  obtain ⟨hi, hle⟩ := SupremumCoupling.setIntegral_pow_three_le_of_tail hYm.norm
    (by positivity) hB0 htail hT₀.le
  refine ⟨hi, hle.trans (le_of_eq ?_)⟩
  have e : T₀ / B = T₀ ^ 2 / V ^ 2 := by rw [hB]; field_simp
  rw [hA, e, hB]
  have e2 : Real.exp (T₀ ^ 2 / (2 * V ^ 2)) * Real.exp (-(T₀ ^ 2 / V ^ 2))
      = Real.exp (-(T₀ ^ 2 / (2 * V ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc 6 * (2 * (p : ℝ) * Real.exp (T₀ ^ 2 / (2 * V ^ 2))) * (T₀ + V ^ 2 / T₀) ^ 3
        * Real.exp (-(T₀ ^ 2 / V ^ 2))
      = 12 * p * (T₀ + V ^ 2 / T₀) ^ 3
        * (Real.exp (T₀ ^ 2 / (2 * V ^ 2)) * Real.exp (-(T₀ ^ 2 / V ^ 2))) := by ring
    _ = _ := by rw [e2]


private lemma stein_gaussian_tail_le {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {δ ℓ L V : ℝ} (hδ : 0 < δ)
    (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hV : 0 < V) (hL : Real.log (2 * (p : ℝ) ^ 2 * n) ≤ L)
    (hT : SupremumCoupling.efronTailConst * V * √L ≤ δ * √(n : ℝ) / (3 * ℓ)) :
    steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
      * (12 * p * (δ * √(n : ℝ) / (3 * ℓ) + V ^ 2 / (δ * √(n : ℝ) / (3 * ℓ))) ^ 3
        * Real.exp (-((δ * √(n : ℝ) / (3 * ℓ)) ^ 2 / (2 * V ^ 2)))) ≤ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hℓ0 : 0 < ℓ := by linarith
  have hL1 : 1 ≤ L := hℓ1.trans hℓL
  have hsC := steinConst_nonneg
  set Tz := δ * √(n : ℝ) / (3 * ℓ) with hTz
  have hTz0 : 0 < Tz := by positivity
  set κ := 4 * steinConst + 1 with hκ
  have hκ1 : 1 ≤ κ := by linarith
  have hlogκ : 0 ≤ Real.log κ := Real.log_nonneg hκ1
  set g := SupremumCoupling.efronTailConst with hgdef
  have hg2 : g ^ 2 = 2 * (2 + Real.log κ) := by
    rw [hgdef, SupremumCoupling.efronTailConst, Real.sq_sqrt (by positivity)]
  have hg : 2 ≤ g := SupremumCoupling.two_le_efronTailConst
  have hsL : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hVT : V ≤ Tz := by
    have h1 : V ≤ g * V * √L := by
      have : 2 * V ≤ g * V := mul_le_mul_of_nonneg_right hg hV.le
      have : g * V ≤ g * V * √L := le_mul_of_one_le_right (by positivity) hsL
      linarith
    linarith
  have hVV : V ^ 2 / Tz ≤ Tz := by
    rw [div_le_iff₀ hTz0]; nlinarith
  have h8 : (Tz + V ^ 2 / Tz) ^ 3 ≤ (2 * Tz) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hX : (2 + Real.log κ) * L ≤ Tz ^ 2 / (2 * V ^ 2) := by
    have h1 : (g * V * √L) ^ 2 ≤ Tz ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
    have e : (g * V * √L) ^ 2 = 2 * (2 + Real.log κ) * L * V ^ 2 := by
      rw [mul_pow, mul_pow, hg2, Real.sq_sqrt (by linarith)]; ring
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog : Real.log (κ * p * (n : ℝ) ^ 2) ≤ (2 + Real.log κ) * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    have hlp : Real.log (2 * (p : ℝ) ^ 2 * n)
        = Real.log 2 + 2 * Real.log p + Real.log n := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
      push_cast; ring
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hl2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have : Real.log κ ≤ Real.log κ * L := le_mul_of_one_le_right hlogκ hL1
    push_cast
    nlinarith
  have hexp : Real.exp (-(Tz ^ 2 / (2 * V ^ 2))) ≤ (κ * p * (n : ℝ) ^ 2)⁻¹ := by
    rw [← exp_neg_log_eq_inv (by positivity)]
    exact Real.exp_le_exp.2 (by linarith)
  have key : (Tz * (3 * ℓ)) ^ 3 = δ ^ 3 * √(n : ℝ) * n := by
    have e : Tz * (3 * ℓ) = δ * √(n : ℝ) := by rw [hTz]; field_simp
    rw [e, mul_pow]
    have : √(n : ℝ) ^ 3 = √(n : ℝ) * n := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt hn'.le]; ring
    rw [this]; ring
  have hcoef : 0 ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ)) := by positivity
  calc steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
        * (12 * p * (Tz + V ^ 2 / Tz) ^ 3 * Real.exp (-(Tz ^ 2 / (2 * V ^ 2))))
      ≤ steinConst * ℓ ^ 2 / (δ ^ 3 * √(n : ℝ))
        * (12 * p * (2 * Tz) ^ 3 * (κ * p * (n : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ hcoef
        exact mul_le_mul (mul_le_mul_of_nonneg_left h8 (by positivity)) hexp
          (by positivity) (by positivity)
    _ = 96 * steinConst * ℓ ^ 2 * Tz ^ 3 / (δ ^ 3 * √(n : ℝ) * n * κ * n) := by
        field_simp
        ring
    _ = 96 * steinConst / (27 * ℓ * κ * n) := by
        rw [← key]
        field_simp
        ring
    _ ≤ (n : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hn']
        have : 96 * steinConst ≤ 27 * ℓ * κ := by
          rw [hκ]; nlinarith
        nlinarith



private theorem le_vcComplexity {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    v ≤ vcComplexity m n A b sig v ∧ Real.log n ≤ vcComplexity m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hlogA : 1 ≤ Real.log A := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hA
  have hlogRatio : 0 ≤ Real.log (b / sig) :=
    Real.log_nonneg ((one_le_div hsig).2 hsigb)
  have he : Real.log (A * b / sig) = Real.log A + Real.log (b / sig) := by
    rw [mul_div_assoc, Real.log_mul hA0.ne' (div_pos hb hsig).ne']
  have hM1 : 1 ≤ M := le_max_of_le_right (by rw [he]; linarith)
  have hM0 : 0 ≤ M := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hVM : v * M ≤ vcComplexity m n A b sig v := by
    dsimp [M, vcComplexity]
    exact le_add_of_nonneg_left (Real.log_natCast_nonneg m)
  refine ⟨(le_mul_of_one_le_right hv0 hM1).trans hVM, ?_⟩
  exact (le_max_left _ _).trans ((le_mul_of_one_le_left hM0 hv).trans hVM)

private theorem vcComplexity_two_A_le {A b sig v : ℝ} {m n : ℕ}
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hsig : 0 < sig) (hsigb : sig ≤ b) :
    vcComplexity m n (2 * A) b sig v ≤ 2 * vcComplexity m n A b sig v := by
  let M := max (Real.log n) (Real.log (A * b / sig))
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hb : 0 < b := hsig.trans_le hsigb
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hv0 : 0 ≤ v := by linarith
  have hKvar := (le_vcComplexity (m := m) (n := n) hA hv hsig hsigb).1
  have he : Real.log (2 * A * b / sig) = Real.log 2 + Real.log (A * b / sig) := by
    rw [show 2 * A * b / sig = 2 * (A * b / sig) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hm : max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤ Real.log 2 + M := by
    apply max_le
    · have h := le_max_left (Real.log n) (Real.log (A * b / sig))
      change Real.log n ≤ Real.log 2 + max (Real.log n) (Real.log (A * b / sig))
      linarith
    · have hbM : Real.log (A * b / sig) ≤ M :=
        le_max_right (Real.log n) (Real.log (A * b / sig))
      linarith
  have ht := mul_le_mul_of_nonneg_left hm hv0
  have hvlog : v * Real.log 2 ≤ v := mul_le_of_le_one_right hv0 hl21
  dsimp [vcComplexity]
  rw [he]
  change Real.log m + v * max (Real.log n) (Real.log 2 + Real.log (A * b / sig)) ≤
    2 * (Real.log m + v * M)
  change v ≤ Real.log m + v * M at hKvar
  nlinarith


private theorem secondRate_cube {b sig K γ : ℝ} {n : ℕ}
    (hb : 0 ≤ b) (hγ : 0 < γ) (hn : 0 < n) :
    ((b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
      (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))) ^ 3 =
        b * sig ^ 2 * K ^ 2 / (γ * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnumer : ((b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = b * sig ^ 2 * K ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hgamma : (γ ^ (1 / 3 : ℝ)) ^ 3 = γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num
  have hpower : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 3 = √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  rw [div_pow, mul_pow, hnumer, hgamma, hpower]

private theorem gaussianScale_le_secondRate {b sig K γ : ℝ} {n : ℕ}
    (hb : 0 < b) (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n) (hSample : K ^ 3 ≤ n) :
    sig * K * √K / √(n : ℝ) ≤
      (b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
        (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hK0 : 0 ≤ K := by linarith
  have hrootK : √K ≤ K := Real.sqrt_le_iff.2 ⟨hK0, by nlinarith⟩
  have hKbound : K ^ 2 * √K ≤ n := by
    calc K ^ 2 * √K ≤ K ^ 2 * K := mul_le_mul_of_nonneg_left hrootK (sq_nonneg K)
      _ = K ^ 3 := by ring
      _ ≤ n := hSample
  have hgammaSig : γ * sig ≤ b := (mul_le_of_le_one_left hsig.le hγ1).trans hsigb
  have hrest : γ * sig * (K ^ 2 * √K) ≤ b * n := by
    calc γ * sig * (K ^ 2 * √K) ≤ b * (K ^ 2 * √K) :=
          mul_le_mul_of_nonneg_right hgammaSig (by positivity)
      _ ≤ b * n := mul_le_mul_of_nonneg_left hKbound hb.le
  have hpoly := mul_le_mul_of_nonneg_left hrest
    (mul_nonneg (sq_nonneg sig) (sq_nonneg K))
  have hrootK3 : (√K) ^ 3 = K * √K := by rw [pow_succ, Real.sq_sqrt hK0]
  have hrootn3 : (√(n : ℝ)) ^ 3 = n * √(n : ℝ) := by
    rw [pow_succ, Real.sq_sqrt hn0.le]
  have he : (sig * K * √K / √(n : ℝ)) ^ 3 =
      sig ^ 3 * K ^ 4 * √K / ((n : ℝ) * √(n : ℝ)) := by
    rw [div_pow, mul_pow, mul_pow, hrootK3, hrootn3]
    ring
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
  rw [he, secondRate_cube hb.le hγ hn]
  apply (div_le_div_iff₀ (mul_pos hn0 hsqr) (mul_pos hγ hsqr)).2
  convert mul_le_mul_of_nonneg_right hpoly hsqr.le using 1 <;> ring


private theorem gaussian_threshold_of_sample {b sig K γ δ ell : ℝ} {n : ℕ}
    (hb : 0 < b) (hsig : 0 < sig) (hsigb : sig ≤ b) (hK : 1 ≤ K)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n) (hSample : K ^ 3 ≤ n)
    (hell : 0 < ell) (hellK : ell ≤ 68 * K)
    (hδ : (3 * 68 * SupremumCoupling.efronTailConst * √68) *
      ((b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
        (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))) ≤ δ) :
    SupremumCoupling.efronTailConst * sig * √(68 * K) ≤
      δ * √(n : ℝ) / (3 * ell) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hg : 0 ≤ SupremumCoupling.efronTailConst :=
    zero_le_two.trans SupremumCoupling.two_le_efronTailConst
  have hK0 : 0 ≤ K := by linarith
  have hw := gaussianScale_le_secondRate hb hsig hsigb hK hγ hγ1 hn hSample
  have hδw : (3 * 68 * SupremumCoupling.efronTailConst * √68) *
      (sig * K * √K / √(n : ℝ)) ≤ δ :=
    (mul_le_mul_of_nonneg_left hw (by positivity)).trans hδ
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hell)).2
  calc SupremumCoupling.efronTailConst * sig * √(68 * K) * (3 * ell) ≤
        SupremumCoupling.efronTailConst * sig * √(68 * K) * (3 * (68 * K)) := by
          gcongr
    _ = ((3 * 68 * SupremumCoupling.efronTailConst * √68) *
        (sig * K * √K / √(n : ℝ))) * √(n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 68)]
          field_simp
    _ ≤ δ * √(n : ℝ) := mul_le_mul_of_nonneg_right hδw hsqr.le

private theorem firstRate_rpow {b K γ q : ℝ} {n : ℕ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hγ : 0 < γ) (hq : 0 < q) (hn : 0 < n) :
    (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))) ^ q =
      b ^ q * K ^ q / (γ * (n : ℝ) ^ (q / 2 - 1)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.div_rpow (mul_nonneg hb hK) (by positivity),
    Real.mul_rpow hb hK, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hγ.le, ← Real.rpow_mul hn0.le]
  have he : (1 / q) * q = (1 : ℝ) := by field_simp
  have he' : (1 / 2 - 1 / q) * q = q / 2 - 1 := by field_simp
  rw [he, he', Real.rpow_one]


private def smoothingScaleConst (q : ℝ) : ℝ :=
  1 + (8 * (1 + 12 * √3) * 68 ^ 2) ^ (1 / 3 : ℝ) +
    ((3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1)) ^ (1 / q) +
      3 * 68 * SupremumCoupling.efronTailConst * √68

private theorem smoothingScaleConst_bounds (q : ℝ) :
    1 ≤ smoothingScaleConst q ∧
      (8 * (1 + 12 * √3) * 68 ^ 2) ^ (1 / 3 : ℝ) ≤ smoothingScaleConst q ∧
      ((3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1)) ^ (1 / q) ≤
        smoothingScaleConst q ∧
      3 * 68 * SupremumCoupling.efronTailConst * √68 ≤ smoothingScaleConst q := by
  have h3 : 0 ≤ (8 * (1 + 12 * √3) * 68 ^ 2) ^ (1 / 3 : ℝ) := by positivity
  have hq : 0 ≤ ((3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1)) ^ (1 / q) := by
    positivity
  have hg : 0 ≤ SupremumCoupling.efronTailConst :=
    zero_le_two.trans SupremumCoupling.two_le_efronTailConst
  have hlast : 0 ≤ 3 * 68 * SupremumCoupling.efronTailConst * √68 := by positivity
  unfold smoothingScaleConst
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem smoothing_balance {b sig K γ q ell : ℝ} {n : ℕ}
    (hb : 0 < b) (hsig : 0 < sig) (hsigb : sig ≤ b) (hK : 1 ≤ K) (hq : 4 ≤ q)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n) (hSample : K ^ 3 ≤ n)
    (hell1 : 1 ≤ ell) (hellK : ell ≤ 68 * K) :
    let δ := smoothingScaleConst q * ordinaryCouplingRate b sig K γ q n
    0 < δ ∧
      ell ^ 2 * ((1 + 12 * √3) * (8 * sig ^ 2 * b)) / (γ * √(n : ℝ)) ≤ δ ^ 3 ∧
      (3 : ℝ) ^ (q - 3) * ell ^ (q - 1) * ((2 : ℝ) ^ (q + 1) * b ^ q) /
        (γ * (n : ℝ) ^ (q / 2 - 1)) ≤ δ ^ q ∧
      SupremumCoupling.efronTailConst * sig * √(68 * K) ≤
        δ * √(n : ℝ) / (3 * ell) := by
  let C := smoothingScaleConst q
  let FRate := b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
  let SRate := (b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
    (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))
  let δ := C * (FRate + SRate)
  let C3 := (8 * (1 + 12 * √3) * 68 ^ 2) ^ (1 / 3 : ℝ)
  let Cq := ((3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1)) ^ (1 / q)
  let Cg := 3 * 68 * SupremumCoupling.efronTailConst * √68
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : 0 ≤ K := by linarith
  have hbds := smoothingScaleConst_bounds q
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hbds.1
  have hF : 0 < FRate := by dsimp [FRate]; positivity
  have hS : 0 < SRate := by dsimp [SRate]; positivity
  have hδ0 : 0 < δ := mul_pos hC (add_pos hF hS)
  have h3 : 0 ≤ C3 := by dsimp [C3]; positivity
  have hqq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have h3S : C3 * SRate ≤ δ := by
    calc C3 * SRate ≤ C * SRate := mul_le_mul_of_nonneg_right hbds.2.1 hS.le
      _ ≤ C * (FRate + SRate) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hF.le) hC.le
  have hqF : Cq * FRate ≤ δ := by
    calc Cq * FRate ≤ C * FRate := mul_le_mul_of_nonneg_right hbds.2.2.1 hF.le
      _ ≤ C * (FRate + SRate) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS.le) hC.le
  have hgS : Cg * SRate ≤ δ := by
    calc Cg * SRate ≤ C * SRate := mul_le_mul_of_nonneg_right hbds.2.2.2 hS.le
      _ ≤ C * (FRate + SRate) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hF.le) hC.le
  have hC3pow : C3 ^ 3 = 8 * (1 + 12 * √3) * 68 ^ 2 := by
    dsimp [C3]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hS3 : SRate ^ 3 = b * sig ^ 2 * K ^ 2 / (γ * √(n : ℝ)) :=
    secondRate_cube hb.le hγ hn
  have hδ3 := pow_le_pow_left₀ (mul_nonneg h3 hS.le) h3S 3
  rw [mul_pow, hC3pow, hS3] at hδ3
  have hcube : ell ^ 2 * ((1 + 12 * √3) * (8 * sig ^ 2 * b)) /
      (γ * √(n : ℝ)) ≤ δ ^ 3 := by
    calc _ ≤ (68 * K) ^ 2 * ((1 + 12 * √3) * (8 * sig ^ 2 * b)) /
          (γ * √(n : ℝ)) := by gcongr
      _ = (8 * (1 + 12 * √3) * 68 ^ 2) *
          (b * sig ^ 2 * K ^ 2 / (γ * √(n : ℝ))) := by ring
      _ ≤ _ := hδ3
  have hCqpow : Cq ^ q = (3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1) := by
    dsimp [Cq]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hFq : FRate ^ q = b ^ q * K ^ q / (γ * (n : ℝ) ^ (q / 2 - 1)) :=
    firstRate_rpow hb.le hK0 hγ hq0 hn
  have hδq := Real.rpow_le_rpow (mul_nonneg hqq hF.le) hqF hq0.le
  rw [Real.mul_rpow hqq hF.le, hCqpow, hFq] at hδq
  have he1 : ell ^ (q - 1) ≤ (68 * K) ^ (q - 1) :=
    Real.rpow_le_rpow (by linarith) hellK (by linarith)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 68) hK0] at he1
  have he2 : K ^ (q - 1) ≤ K ^ q := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have he : ell ^ (q - 1) ≤ (68 : ℝ) ^ (q - 1) * K ^ q :=
    he1.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
  have hcoef : 0 ≤ (3 : ℝ) ^ (q - 3) * ((2 : ℝ) ^ (q + 1) * b ^ q) := by positivity
  have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hcoef)
    (by positivity : 0 ≤ γ * (n : ℝ) ^ (q / 2 - 1))
  have hqbound : (3 : ℝ) ^ (q - 3) * ell ^ (q - 1) * ((2 : ℝ) ^ (q + 1) * b ^ q) /
      (γ * (n : ℝ) ^ (q / 2 - 1)) ≤ δ ^ q := by
    calc _ = ((3 : ℝ) ^ (q - 3) * ((2 : ℝ) ^ (q + 1) * b ^ q)) * ell ^ (q - 1) /
          (γ * (n : ℝ) ^ (q / 2 - 1)) := by ring
      _ ≤ ((3 : ℝ) ^ (q - 3) * ((2 : ℝ) ^ (q + 1) * b ^ q)) * ((68 : ℝ) ^ (q - 1) * K ^ q) /
          (γ * (n : ℝ) ^ (q / 2 - 1)) := hmul
      _ = ((3 : ℝ) ^ (q - 3) * (2 : ℝ) ^ (q + 1) * (68 : ℝ) ^ (q - 1)) *
          (b ^ q * K ^ q / (γ * (n : ℝ) ^ (q / 2 - 1))) := by ring
      _ ≤ _ := hδq
  exact ⟨hδ0, hcube, hqbound,
    gaussian_threshold_of_sample hb hsig hsigb hK hγ hγ1 hn hSample
      (lt_of_lt_of_le zero_lt_one hell1) hellK hgS⟩


private theorem rows_netEvalVec_eq {S T : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ))
    [IsProbabilityMeasure ν] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    (τ : Fin p → T) :
    netEvalVec (Measure.pi fun _ : Fin n => μ.prod ν) (fun i ω => (ω i).1) f τ =
      fun i ω j => f (τ j) (ω i).1 - ∫ x, f (τ j) x ∂μ := by
  funext i ω j
  unfold netEvalVec
  congr 1
  let mp := measurePreserving_fst.comp
    (measurePreserving_eval (fun _ : Fin n => μ.prod ν) i)
  simpa only [Function.comp_def] using mp.hasLaw.integral_comp (hfm (τ j)).aestronglyMeasurable

private theorem canonical_netEvalVec_eq {S T : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) (τ : Fin p → T) :
    netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ =
      fun i y j => f (τ j) (y i) - ∫ x, f (τ j) x ∂μ := by
  funext i y j
  unfold netEvalVec
  rw [integral_comp_eval (hfm (τ j)).aestronglyMeasurable]

private theorem rows_net_moments {S T : Type*} [MeasurableSpace S] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (Fin p → ℝ))
    [IsProbabilityMeasure ν] {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x)
    {m3 : ℝ} (hm3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ m3)
    {q mq : ℝ} (hq : 1 ≤ q) (hFq : Integrable (fun x => |F x| ^ q) μ)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) (τ : Fin p → T) :
    let R := Measure.pi fun _ : Fin n => μ.prod ν
    let X := netEvalVec R (fun i ω => (ω i).1) f τ
    (∀ i j, ∫ ω, |X i ω j| ^ 3 ∂R ≤ 8 * m3) ∧
      ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) R ∧
        ∫ ω, ‖X i ω‖ ^ q ∂R ≤ 2 ^ (q + 1) * mq := by
  let R := Measure.pi fun _ : Fin n => μ.prod ν
  let Pn := Measure.pi fun _ : Fin n => μ
  let proj : (Fin n → S × (Fin p → ℝ)) → (Fin n → S) := fun ω i => (ω i).1
  let X := netEvalVec R (fun i ω => (ω i).1) f τ
  let Cnet := netEvalVec Pn (fun i y => y i) f τ
  have mp : MeasurePreserving proj R Pn := rows_projection_preserving μ ν n
  have heq : ∀ i, X i = Cnet i ∘ proj := by
    intro i
    funext ω j
    change netEvalVec (Measure.pi fun _ : Fin n => μ.prod ν)
      (fun i ω => (ω i).1) f τ i ω j =
        netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i (proj ω) j
    rw [rows_netEvalVec_eq μ ν hfm τ, canonical_netEvalVec_eq μ hfm τ]
  have hcm : ∀ i, Measurable (Cnet i) := by
    intro i
    change Measurable (netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i)
    rw [canonical_netEvalVec_eq μ hfm τ]
    exact Measurable.of_eval fun j => ((hfm (τ j)).comp (measurable_pi_apply i)).sub_const _
  refine ⟨?_, ?_⟩
  · intro i j
    have h := mp.hasLaw.integral_comp
      ((continuous_abs.measurable.comp
        ((measurable_pi_apply j).comp (hcm i))).pow_const 3).aestronglyMeasurable
    have hi : (∫ ω, |X i ω j| ^ 3 ∂R) = ∫ y, |Cnet i y j| ^ 3 ∂Pn := by
      rw [heq i]
      simpa only [Function.comp_def] using h
    exact hi.trans_le (SupremumCoupling.integral_abs_netEvalVec_pow_three_le hfm hF3 hfF hm3 τ i j)
  · intro i
    have hi := SupremumCoupling.integral_norm_netEvalVec_rpow_le hfm
      (hF3.integrable (by norm_num)) hfF hq hFq hmq τ i
    have hfuneq : (fun ω => ‖X i ω‖ ^ q) = (fun y => ‖Cnet i y‖ ^ q) ∘ proj := by
      rw [heq i]
      rfl
    rw [hfuneq]
    refine ⟨mp.hasLaw.integrable_comp hi.1, ?_⟩
    exact (mp.hasLaw.integral_comp ((hcm i).norm.pow_const q).aestronglyMeasurable).trans_le hi.2


private theorem halfClass_properties {S T : Type*} [MeasurableSpace S]
    (μ : Measure S) {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) {A v : ℝ} (hA : 1 ≤ A)
    (hVC : IsVCType (range f) F (2 * A) v) {τ : Fin p → T} {pr : T → Fin p}
    {sig : ℝ} {n : ℕ} (hn : 0 < n)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)) :
    let g : T → S → ℝ := fun t x => (f t x - f (τ (pr t)) x) / 2
    (∀ t, Measurable (g t)) ∧ (∀ t x, |g t x| ≤ F x) ∧
      IsVCType (range g) F (4 * A) (2 * v) ∧
        ∀ t, eLpNorm (g t) 2 μ ≤ ENNReal.ofReal (sig / (2 * √(n : ℝ))) := by
  let g : T → S → ℝ := fun t x => (f t x - f (τ (pr t)) x) / 2
  have hgm : ∀ t, Measurable (g t) := fun t => ((hfm t).sub (hfm (τ (pr t)))).div_const 2
  have hgF : ∀ t x, |g t x| ≤ F x := by
    intro t x
    change |(f t x - f (τ (pr t)) x) / 2| ≤ F x
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := (abs_sub (f t x) (f (τ (pr t)) x)).trans
      (add_le_add (hfF t x) (hfF (τ (pr t)) x))
    linarith
  have hdiff := hVC.halfDiffClass (by linarith : 0 ≤ 2 * A)
  have hsub : range g ⊆ halfDiffClass (range f) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨f t, mem_range_self t, f (τ (pr t)), mem_range_self _, rfl⟩
  have hVCg : IsVCType (range g) F (4 * A) (2 * v) := by
    simpa only [show (2 : ℝ) * (2 * A) = 4 * A by ring] using hdiff.mono hsub
  refine ⟨hgm, hgF, hVCg, fun t => ?_⟩
  have heq : g t = (1 / 2 : ℝ) • (f t - f (τ (pr t))) := by
    funext x
    simp only [g, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  change eLpNorm (g t) 2 μ ≤ ENNReal.ofReal (sig / (2 * √(n : ℝ)))
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (hnet t) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hroot : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  field_simp


universe u w

private theorem prepare_gaussian_modulus {S : Type*} {T : Type w} {Omega : Type u}
    [MeasurableSpace S] [MeasurableSpace Omega] [Countable T] [Nonempty T] [NeZero p]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {A v : ℝ} (hVC : IsVCType (range f) F A v) (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (h0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hbb : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t|))
    {b sig : ℝ} (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hFb : (eLpNorm F 2 μ).toReal ≤ b) {n : ℕ} (hn : 0 < n)
    {τ : Fin p → T} {pr : T → Fin p}
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (sig * (√(n : ℝ))⁻¹)) (m : ℕ) :
    ∃ (G' : Omega → T → ℝ) (D' : Omega → ℝ),
      (∀ ω t, |G' ω t - G' ω (τ (pr t))| ≤ D' ω) ∧ G' =ᵐ[Q] G ∧
        Q.real {ω | (5 * (subGaussianConst.{u, w} : ℝ) + 2) *
          (sig * (√(n : ℝ))⁻¹) * √(vcComplexity m n A b sig v) < D' ω} ≤ (n : ℝ)⁻¹ := by
  let D : Omega → ℝ := fun ω => ⨆ t, |G ω t - G ω (τ (pr t))|
  have hf2 : ∀ t, MemLp (f t) 2 μ := fun t => hF2.mono' (hfm t).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfF t x)
  have hvar := variance_increment_le_of_covariance hf2 hG hcov
  have htail := SupremumCoupling.measureReal_gaussModulus_sigma_gt_vcComplexity_le μ
    hfm hFm hfF hF2 hVC hA hv hG h0 hvar hsig hsigb hFb hn hnet m
  have hgood : ∀ᵐ ω ∂Q, ∀ t, |G ω t - G ω (τ (pr t))| ≤ D ω := by
    filter_upwards [hbb] with ω hω
    obtain ⟨M, hM⟩ := hω
    have hb : BddAbove (range fun t => |G ω t - G ω (τ (pr t))|) := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (abs_sub _ _).trans (by
        have h1 := hM (mem_range_self t)
        have h2 := hM (mem_range_self (τ (pr t)))
        linarith)
    exact fun t => le_ciSup hb t
  let Y : Omega → (T → ℝ) × ℝ := fun ω => (G ω, D ω)
  let good : ((T → ℝ) × ℝ) → Prop := fun z => ∀ t, |z.1 t - z.1 (τ (pr t))| ≤ z.2
  obtain ⟨Y', hY', hEq⟩ := exists_everywhere_good_pair Y good hgood
  refine ⟨fun ω => (Y' ω).1, fun ω => (Y' ω).2, hY', hEq.fun_comp Prod.fst, ?_⟩
  have heq := (hEq.fun_comp Prod.snd).fun_comp (fun z =>
    (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹) *
      √(vcComplexity m n A b sig v) < z)
  refine le_trans (measureReal_congr ?_).le htail
  filter_upwards [heq] with ω hω using Iff.of_eq hω


private theorem steinGaussian_tailMoment_le [NeZero p] {Y : Fin n → Ω → Fin p → ℝ}
    (hn : 0 < n) (hYm : ∀ i, Measurable (Y i)) (hY : ∀ i, HasGaussianLaw (Y i) P)
    (hY0 : ∀ i j, ∫ ω, Y i ω j ∂P = 0) {sig δ ell L : ℝ}
    (hsig : 0 < sig) (hvar : ∀ i j, Var[fun ω => Y i ω j; P] ≤ sig ^ 2)
    (hδ : 0 < δ) (hell : 1 ≤ ell) (hellL : ell ≤ L)
    (hlog : Real.log (2 * (p : ℝ) ^ 2 * n) ≤ L)
    (hT : SupremumCoupling.efronTailConst * sig * √L ≤
      δ * √(n : ℝ) / (3 * ell)) :
    steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
      tailMoment P Y (δ * √(n : ℝ) / (3 * ell)) ≤ (n : ℝ)⁻¹ := by
  let T0 := δ * √(n : ℝ) / (3 * ell)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hell0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have htail : tailMoment P Y T0 ≤
      12 * p * (T0 + sig ^ 2 / T0) ^ 3 * Real.exp (-(T0 ^ 2 / (2 * sig ^ 2))) := by
    unfold tailMoment
    apply HighDimCLT.inv_mul_sum_le_of_forall_le hn
    intro i
    exact (setIntegral_norm_pow_three_le_of_hasGaussianLaw
      (hY i) (hYm i) (hY0 i) hsig (hvar i) hT0).2
  have hc : 0 ≤ steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) := by
    have := steinConst_nonneg
    positivity
  exact (mul_le_mul_of_nonneg_left htail hc).trans
    (stein_gaussian_tail_le hn (Nat.pos_of_ne_zero (NeZero.ne p))
      hδ hell hellL hsig hlog hT)

omit [IsProbabilityMeasure P] in
private theorem steinData_tailMoment_le {X : Fin n → Ω → Fin p → ℝ}
    (hn : 0 < n) (hXm : ∀ i, Measurable (X i)) {q mq Λ δ ell γ : ℝ}
    (hq : 3 ≤ q) (hIq : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) P)
    (hmq : ∀ i, ∫ ω, ‖X i ω‖ ^ q ∂P ≤ mq)
    (hδ : 0 < δ) (hell : 0 < ell) (hγ : 0 < γ)
    (hCube : ell ^ 2 * Λ / (γ * √(n : ℝ)) ≤ δ ^ 3)
    (hPow : (3 : ℝ) ^ (q - 3) * ell ^ (q - 1) * mq /
      (γ * (n : ℝ) ^ (q / 2 - 1)) ≤ δ ^ q) :
    steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
      (Λ + tailMoment P X (δ * √(n : ℝ) / (3 * ell))) ≤ 2 * steinConst * γ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  let T0 := δ * √(n : ℝ) / (3 * ell)
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have htail : tailMoment P X T0 ≤ T0 ^ (3 - q) * mq := by
    have h := HighDimCLT.tailMoment_le_of_rpow hn hXm (B := 1) one_pos hq
      (fun i => by simpa only [div_one] using hIq i)
      (fun i => by simpa only [div_one] using hmq i) hT0
    simpa only [div_one, one_pow, one_mul] using h
  have hr := SupremumCoupling.stein_rate_le hn hell hγ hδ hCube hPow
  have hc : 0 ≤ steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) := by
    have := steinConst_nonneg
    positivity
  calc _ ≤ steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
        (Λ + T0 ^ (3 - q) * mq) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) hc
    _ = steinConst * (ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
        (Λ + T0 ^ (3 - q) * mq)) := by ring
    _ ≤ steinConst * (2 * γ) := mul_le_mul_of_nonneg_left hr steinConst_nonneg
    _ = 2 * steinConst * γ := by ring


private theorem measureReal_ordinary_countable_net {S : Type*} {T : Type w}
    {Omega : Type u} [MeasurableSpace S] [MeasurableSpace Omega]
    [Countable T] [Nonempty T] [NeZero p]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ}
    (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hfF : ∀ t x, |f t x| ≤ F x)
    {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hFne : eLpNorm F 2 μ ≠ 0) (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2)
    (hf3 : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b)
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v) (hVC : IsVCType (range f) F (2 * A) v)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (hGbb : ∀ᵐ ω ∂Q, BddAbove (range fun t => |G ω t|))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {τ : Fin p → T} {pr : T → Fin p}
    (hcard : (p : ℝ) ≤ m * (3 * ((2 * A) * b / sig) * √(n : ℝ)) ^ v)
    (hnet : ∀ t, eLpNorm (f t - f (τ (pr t))) 2 μ ≤
      ENNReal.ofReal (sig * (√(n : ℝ))⁻¹))
    {c : T → ℝ} {eps : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ eps)
    (hSample : vcComplexity m n A b sig v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγhalf : γ ≤ 1 / 2) :
    let K := vcComplexity m n A b sig v
    let δ := smoothingScaleConst q * ordinaryCouplingRate b sig K γ q n
    let r1 := 2 * (10000 * (vcMaximalConst + 1) ^ 2 *
      (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))))
    let r2 := (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹) *
      √(vcComplexity m n (2 * A) b sig v)
    ∀ B : Set ℝ, MeasurableSet B →
      (Measure.pi fun _ : Fin n => μ).real {y |
        shiftedSup c (fun t => empProc μ (f t) y) ∈ B} ≤
      Q.real {ω | shiftedSup c (G ω) ∈ cthickening (2 * eps + r1 + r2 + 4 * δ) B} +
        (2 * steinConst + 3) * γ + 3 * (n : ℝ)⁻¹ := by
  dsimp only
  let K := vcComplexity m n A b sig v
  let δ := smoothingScaleConst q * ordinaryCouplingRate b sig K γ q n
  let ell := max 1 (Real.log p)
  let T0 := δ * √(n : ℝ) / (3 * ell)
  let r1 := 2 * (10000 * (vcMaximalConst + 1) ^ 2 *
    (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))))
  let r2 := (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹) *
    √(vcComplexity m n (2 * A) b sig v)
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hq0 : 0 < q := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 < A := (Real.exp_pos 1).trans_le hA
  have hA1 : 1 ≤ A := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hA
  have hA2 : Real.exp 1 ≤ 2 * A := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hK : 1 ≤ K := one_le_vcComplexity hA hv hsig hsigb
  have hlower := SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb
  have hF2 := hlower.1
  have hF3 := hlower.2.1
  have hFi : Integrable F μ := hF2.integrable one_le_two
  have hFq := SupremumCoupling.integral_abs_rpow_le_of_envelopeNorm μ hq hb.le hFb
  have hNormb : (eLpNorm F 2 μ).toReal ≤ b := by
    simpa only [ENNReal.toReal_ofReal hb.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlower.2.2.2
  have hfi2 : ∀ t, MemLp (f t) 2 μ := fun t => hF2.mono' (hfm t).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfF t x)
  have hfi3 : ∀ t, MemLp (f t) 3 μ := fun t => hF3.mono' (hfm t).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hfF t x)
  have hGc : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] = cov[f s, f t; μ] :=
    fun s t => (hGcov s t).trans (covariance_eq_sub (hfi2 s) (hfi2 t)).symm
  let ν := Q.map (fun ω j => G ω (τ j))
  have hνprops := finiteGaussianNet_properties (μ := μ) (f := f) hG hG0 hGc τ
  have : IsGaussian ν := hνprops.1
  have hνvec0 : ∫ x, x ∂ν = 0 := hνprops.2.1
  have hνcov : ∀ j k, cov[fun x => x j, fun x => x k; ν] = cov[f (τ j), f (τ k); μ] :=
    hνprops.2.2
  have hnetG := hasGaussianLaw_finiteNet hG τ
  have hNetLaw : HasLaw (fun ω j => G ω (τ j)) ν Q := hasLaw_map hnetG.aemeasurable
  have hν0 : ∀ j, ∫ x : Fin p → ℝ, x j ∂ν = 0 := by
    intro j
    exact (hNetLaw.integral_comp (measurable_pi_apply j).aestronglyMeasurable).symm.trans
      (hG0 (τ j))
  let R := Measure.pi fun _ : Fin n => μ.prod ν
  let proj : (Fin n → S × (Fin p → ℝ)) → (Fin n → S) := fun ω i => (ω i).1
  let X : Fin n → (Fin n → S × (Fin p → ℝ)) → Fin p → ℝ :=
    fun i ω j => f (τ j) (ω i).1 - ∫ x, f (τ j) x ∂μ
  let Y : Fin n → (Fin n → S × (Fin p → ℝ)) → Fin p → ℝ := fun i ω => (ω i).2
  obtain ⟨hXm, hYm, hPair, hLawY, hX3, _, hX0, hY0, hXY, hXX⟩ :=
    gaussian_comparison_rows (μ := μ) (ν := ν) (n := n) hfm τ hfi3 hν0 hνcov
  have hXeq : netEvalVec R (fun i ω => (ω i).1) f τ = X := rows_netEvalVec_eq μ ν hfm τ
  have hMom := rows_net_moments (n := n) μ ν hfm hF3 hfF hf3
    (by linarith : 1 ≤ q) hFq.1 hFq.2 τ
  have hMX : (∀ i j, ∫ ω, |X i ω j| ^ 3 ∂R ≤ 8 * sig ^ 2 * b) ∧
      ∀ i, Integrable (fun ω => ‖X i ω‖ ^ q) R ∧
        ∫ ω, ‖X i ω‖ ^ q ∂R ≤ (2 : ℝ) ^ (q + 1) * b ^ q := by
    simpa only [R, X, rows_netEvalVec_eq μ ν hfm τ, mul_assoc] using hMom
  have hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂R ≤ 8 * sig ^ 2 * b :=
    fun j => HighDimCLT.inv_mul_sum_le_of_forall_le hn (fun i => hMX.1 i j)
  have hYg : ∀ i, HasGaussianLaw (Y i) R := fun i => (hLawY i).hasGaussianLaw
  have hYvar : ∀ i j, Var[fun ω => Y i ω j; R] ≤ sig ^ 2 := by
    intro i j
    rw [← covariance_self (X := fun ω => Y i ω j)
      (((measurable_pi_apply j).comp (hYm i)).aemeasurable)]
    rw [(hLawY i).covariance_fun_comp (measurable_pi_apply j).aemeasurable
      (measurable_pi_apply j).aemeasurable, hνcov j j,
      covariance_self (hfm (τ j)).aemeasurable]
    exact (variance_le_expectation_sq (hfm (τ j)).aestronglyMeasurable).trans (hf2 (τ j))
  have hLC := SupremumCoupling.rateComplexity_sigmaNet_le_vcComplexity hm hn hA2 hv hsig hsigb hcard
  have hKK := vcComplexity_two_A_le (m := m) (n := n) hA hv hsig hsigb
  have hLS : rateComplexity p n (2 * A) v ≤ 68 * K := by nlinarith
  obtain ⟨_, _, _, _, _, _, _, hellL, hlogL, _⟩ :=
    rateComplexity_bounds (by positivity : 0 ≤ 2 * A) hv0 hp hn
  have hell1 : 1 ≤ ell := le_max_left _ _
  have hell0 : 0 < ell := lt_of_lt_of_le zero_lt_one hell1
  have hellK : ell ≤ 68 * K := hellL.trans hLS
  have hlogK : Real.log (2 * (p : ℝ) ^ 2 * n) ≤ 68 * K := hlogL.trans hLS
  obtain ⟨hδ, hCube, hPow, hT⟩ := smoothing_balance hb hsig hsigb hK hq hγ
    (by linarith : γ ≤ 1) hn hSample hell1 hellK
  have hErrX := steinData_tailMoment_le (P := R) hn hXm (by linarith : 3 ≤ q)
    (fun i => (hMX.2 i).1) (fun i => (hMX.2 i).2) hδ hell0 hγ hCube hPow
  have hErrY := steinGaussian_tailMoment_le (P := R) hn hYm hYg hY0 hsig hYvar
    hδ hell1 hellK hlogK hT
  let err := steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
    ((1 + 12 * √3) * (8 * sig ^ 2 * b) + tailMoment R X T0 + tailMoment R Y T0)
  have hErr : err ≤ 2 * steinConst * γ + (n : ℝ)⁻¹ := by
    have he : err = steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) *
        ((1 + 12 * √3) * (8 * sig ^ 2 * b) + tailMoment R X T0) +
          steinConst * ell ^ 2 / (δ ^ 3 * √(n : ℝ)) * tailMoment R Y T0 := by
      dsimp [err]
      ring
    rw [he]
    exact add_le_add hErrX hErrY
  let g : T → S → ℝ := fun t x => (f t x - f (τ (pr t)) x) / 2
  obtain ⟨hgm, hgF, hVCg, hgvar⟩ := halfClass_properties μ hfm hfF hA1 hVC hn hnet
  have htailD := measureReal_halfClass_gt_firstRate hgm hFm hF0 hgF hq hb hFb hFne
    hA hv hVCg hsig hsigb hn hgvar (m := m) hγ hγhalf
  let D : (Fin n → S) → ℝ := fun y => 2 * empProcNorm μ g y
  have hDm : Measurable D := (measurable_empProcNorm hgm).const_mul 2
  have hDr : (Measure.pi fun _ : Fin n => μ).real {y | r1 < D y} ≤
      (n : ℝ)⁻¹ + 3 * γ := by
    have heq : {y : Fin n → S | r1 < D y} =
        {y | 10000 * (vcMaximalConst + 1) ^ 2 *
          (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))) < empProcNorm μ g y} := by
      ext y
      dsimp [r1, D]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact htailD
  have hρ1 : R.real {ω | r1 < D (proj ω)} ≤ (n : ℝ)⁻¹ + 3 * γ := by
    have heq := measureReal_rows_statistic μ ν hDm (Ioi r1) measurableSet_Ioi
    exact heq.trans_le hDr
  have hD : ∀ ω t, |centeredEmpProc R (fun i z => (z i).1) f t ω -
      centeredEmpProc R (fun i z => (z i).1) f (τ (pr t)) ω| ≤ D (proj ω) := by
    intro ω t
    have hh := SupremumCoupling.abs_centeredEmpProc_sub_le_two_mul_empNetModulus_of_integrable
      (τ := τ) (pr := pr) hfm hFi hfF (proj ω) t
    rw [SupremumCoupling.centeredEmpProc_eq_empProc hfm,
      SupremumCoupling.centeredEmpProc_eq_empProc hfm,
      SupremumCoupling.empNetModulus_eq_iSup] at hh
    rw [rows_empirical_identity μ ν hfm n ω t,
      rows_empirical_identity μ ν hfm n ω (τ (pr t))]
    exact hh
  obtain ⟨G', D', hD', hGEq, hρ2⟩ := prepare_gaussian_modulus μ hfm hFm hfF hF2 hVC
    hA2 hv hG hG0 hGcov hGbb hsig hsigb hNormb hn hnet m
  have hnetEq : (fun ω j => G' ω (τ j)) =ᵐ[Q] (fun ω j => G ω (τ j)) :=
    hGEq.fun_comp (fun z j => z (τ j))
  have hGm : AEMeasurable (fun ω j => G' ω (τ j)) Q :=
    hnetG.aemeasurable.congr hnetEq.symm
  have hGlaw : Q.map (fun ω j => G' ω (τ j)) = R.map (normSum Y) := by
    rw [Measure.map_congr hnetEq]
    exact (normalizedGaussianRows_map_eq μ ν hn hνvec0).symm
  intro B hB
  have hcomp := fun C : Set ℝ =>
    SupremumCoupling.measureReal_vmax_normSum_add_mem_le_gaussian hn hXm hYm hPair hYg hX3
      hX0 hY0 hXY (fun i j k => (hXX i j k).symm) hL hδ (fun j => c (τ j)) C
  have hmain := SupremumCoupling.measureReal_shiftedSup_mem_le_of_netComparison
    (P := R) (Q := Q) hc hYm (by positivity : 0 ≤ 4 * δ)
    (fun C => by rw [hXeq]; exact hcomp C) hGm hGlaw hD hD'
    (by dsimp [r1]; positivity : 0 ≤ r1) (by dsimp [r2]; positivity : 0 ≤ r2)
    hρ1 hρ2 B
  have hV : Measurable (fun y : Fin n → S => shiftedSup c (fun t => empProc μ (f t) y)) := by
    unfold shiftedSup
    exact Measurable.iSup fun t =>
      measurable_const.add (EmpiricalProcess.measurable_empProc (P := μ) (hfm t) n)
  have hStat : ∀ ω, shiftedSup c (fun t => centeredEmpProc R (fun i z => (z i).1) f t ω) =
      shiftedSup c (fun t => empProc μ (f t) (proj ω)) := by
    intro ω
    congr 1
    funext t
    exact rows_empirical_identity μ ν hfm n ω t
  have hLeft : (Measure.pi fun _ : Fin n => μ).real {y |
      shiftedSup c (fun t => empProc μ (f t) y) ∈ B} =
      R.real {ω | shiftedSup c (fun t => centeredEmpProc R (fun i z => (z i).1) f t ω) ∈ B} := by
    rw [← measureReal_rows_statistic μ ν hV B hB]
    congr 1
    ext ω
    change shiftedSup c (fun t => empProc μ (f t) (proj ω)) ∈ B ↔
      shiftedSup c (fun t => centeredEmpProc R (fun i z => (z i).1) f t ω) ∈ B
    rw [hStat ω]
  rw [← hLeft] at hmain
  have hRight : Q.real {ω | shiftedSup c (G' ω) ∈
      cthickening (2 * eps + r1 + r2 + 4 * δ) B} =
      Q.real {ω | shiftedSup c (G ω) ∈ cthickening (2 * eps + r1 + r2 + 4 * δ) B} := by
    apply measureReal_congr
    filter_upwards [hGEq] with ω hω
    rw [hω]
  rw [hRight] at hmain
  change _ ≤ _ + err + ((n : ℝ)⁻¹ + 3 * γ) + (n : ℝ)⁻¹ at hmain
  linarith


/-- A sufficient q-dependent constant for the ordinary CCK (2016), Theorem 2.1
coupling scale, p. 3636. It collects the proved empirical-maximal, Gaussian
tail and smoothing constants. It is independent of the sample size, tuning,
laws and indexed class; no optimal numerical constant is asserted. -/
def ordinaryCouplingConst (q : ℝ) : ℝ :=
  4 + 2 * (10000 * (vcMaximalConst + 1) ^ 2) +
    2 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) +
      4 * smoothingScaleConst q + 2 * steinConst + 6

private theorem ordinaryCouplingConst_bounds (q : ℝ) :
    4 ≤ ordinaryCouplingConst.{u, w} q ∧
      2 * (10000 * (vcMaximalConst + 1) ^ 2) +
        2 * (5 * (subGaussianConst.{u, w} : ℝ) + 2) + 4 * smoothingScaleConst q ≤
          ordinaryCouplingConst.{u, w} q ∧
      2 * steinConst + 3 ≤ ordinaryCouplingConst.{u, w} q ∧
        3 ≤ ordinaryCouplingConst.{u, w} q ∧ 0 < ordinaryCouplingConst.{u, w} q := by
  have hs := steinConst_nonneg
  have hK : 0 ≤ (subGaussianConst.{u, w} : ℝ) := NNReal.coe_nonneg _
  have hSm : 0 ≤ smoothingScaleConst q := zero_le_one.trans (smoothingScaleConst_bounds q).1
  have he : 0 ≤ 10000 * (vcMaximalConst + 1) ^ 2 := by positivity
  unfold ordinaryCouplingConst
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem ordinary_rawRadius_le {b sig K Kl γ q η : ℝ} {n : ℕ}
    (hb : 0 < b) (hsig : 0 < sig) (hsigb : sig ≤ b) (hK : 1 ≤ K)
    (hKl : Kl ≤ 2 * K) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hn : 0 < n)
    (hSample : K ^ 3 ≤ n) (hη : 0 ≤ η) :
    4 * η + 2 * (10000 * (vcMaximalConst + 1) ^ 2 *
      (b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q)))) +
      (5 * (subGaussianConst.{u, w} : ℝ) + 2) * (sig * (√(n : ℝ))⁻¹) * √Kl +
        4 * (smoothingScaleConst q * ordinaryCouplingRate b sig K γ q n) ≤
          ordinaryCouplingConst.{u, w} q * (η + ordinaryCouplingRate b sig K γ q n) := by
  let E := 10000 * (vcMaximalConst + 1) ^ 2
  let M := 5 * (subGaussianConst.{u, w} : ℝ) + 2
  let first := b * K / (γ ^ (1 / q) * (n : ℝ) ^ (1 / 2 - 1 / q))
  let second := (b * sig ^ 2 * K ^ 2) ^ (1 / 3 : ℝ) /
    (γ ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))
  let D := ordinaryCouplingRate b sig K γ q n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hK0 : 0 ≤ K := by linarith
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hfirst : 0 ≤ first := by dsimp [first]; positivity
  have hsecond : 0 ≤ second := by dsimp [second]; positivity
  have hD : 0 ≤ D := add_nonneg hfirst hsecond
  have hfD : first ≤ D := le_add_of_nonneg_right hsecond
  have hsD : second ≤ D := le_add_of_nonneg_left hfirst
  have hroot : √Kl ≤ 2 * √K := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow, Real.sq_sqrt hK0]
    nlinarith⟩
  have hG : sig * √K / √(n : ℝ) ≤ second := by
    have hm : sig * √K ≤ sig * K * √K := by
      have h := le_mul_of_one_le_right (mul_nonneg hsig.le (Real.sqrt_nonneg K)) hK
      nlinarith
    exact (div_le_div_of_nonneg_right hm hsqr.le).trans
      (gaussianScale_le_secondRate hb hsig hsigb hK hγ hγ1 hn hSample)
  have hr1 : 2 * (E * first) ≤ (2 * E) * D := by
    have h := mul_le_mul_of_nonneg_left hfD hE0
    linarith
  have hr2 : M * (sig * (√(n : ℝ))⁻¹) * √Kl ≤ (2 * M) * D := by
    calc M * (sig * (√(n : ℝ))⁻¹) * √Kl ≤ M * (sig * (√(n : ℝ))⁻¹) * (2 * √K) := by
          gcongr
      _ = (2 * M) * (sig * √K / √(n : ℝ)) := by ring
      _ ≤ (2 * M) * D := mul_le_mul_of_nonneg_left (hG.trans hsD) (by positivity)
  have hbds := ordinaryCouplingConst_bounds.{u, w} q
  have hηC := mul_le_mul_of_nonneg_right hbds.1 hη
  have hDC := mul_le_mul_of_nonneg_right hbds.2.1 hD
  change 4 * η + 2 * (E * first) + M * (sig * (√(n : ℝ))⁻¹) * √Kl +
      4 * (smoothingScaleConst q * D) ≤ ordinaryCouplingConst.{u, w} q * (η + D)
  nlinarith


private theorem measureReal_ordinary_zeroEnvelope {S : Type*} {T : Type w}
    {Omega : Type u} [MeasurableSpace S] [MeasurableSpace Omega] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    (hFzero : eLpNorm F 2 μ = 0) {G : Omega → T → ℝ}
    (hG : IsGaussianProcess (fun t ω => G ω t) Q) (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) (c : T → ℝ) (n : ℕ) (B : Set ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {y |
      shiftedSup c (fun t => empProc μ (f t) y) ∈ B} =
      Q.real {ω | shiftedSup c (G ω) ∈ B} := by
  let z := shiftedSup c (0 : T → ℝ)
  have hd : (fun y : Fin n → S => shiftedSup c (fun t => empProc μ (f t) y)) =ᵐ[
      Measure.pi fun _ : Fin n => μ] (fun _ => z) := by
    filter_upwards [ae_whole_empirical_eq_zero hfF hFzero n] with y hy
    congr 1
    funext t
    exact hy t
  have hg : (fun ω => shiftedSup c (G ω)) =ᵐ[Q] (fun _ => z) := by
    filter_upwards [ae_whole_gaussian_eq_zero hfF hFzero hG hG0 hGcov huc] with ω hω
    congr 1
    funext t
    exact hω t
  calc _ = (Measure.pi fun _ : Fin n => μ).real {y : Fin n → S | z ∈ B} := by
          apply measureReal_congr
          filter_upwards [hd] with y hy
          rw [hy]
    _ = Q.real {ω : Omega | z ∈ B} := by
          by_cases h : z ∈ B <;> simp [h]
    _ = _ := by
          apply measureReal_congr
          filter_upwards [hg] with ω hω
          rw [hω]

/-- Ordinary Gaussian probability comparison in CCK (2016), Theorem 2.1 and
display (7), p. 3636, for the ORIGINAL full empirical and Gaussian suprema.
Native internal-open covers over finitely discrete probability laws, the
q≥4 envelope norm and the separate second/third/fourth caps implement (B)–(C),
p. 3635. One joint pointwise/shift separant implements (A); ONE common
whole-path uniform-L2-continuity event preserves the original Gaussian law.
Comparison copies and their exact finite Gaussian law are constructed inside
the proof. No copy/seed, positive envelope norm, full-sup measurability or
bounded-path premise is supplied. The numerical premise is K³≤n at the SOURCE
covering constant A. The finite shift list is supplied; its cardinal m is not
identified with the source's minimal strict shift-cover count. The empirical
maximal proof gives the final C(q)(gamma+1/n) form, rather than literal (12)'s
gamma-only intermediate failure. Arbitrary nonseparable paths controlled by
covariance alone are not asserted. Data need only a measurable space. -/
theorem measureReal_ordinarySup_mem_le_of_hasInternalVCType
    {S : Type*} {T : Type w} {Omega : Type u}
    [MeasurableSpace S] [MeasurableSpace Omega] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVCs : SupremumCoupling.HasInternalVCType (range f) F A v)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hSample : vcComplexity m n A b sig v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n => μ).real {y |
      shiftedSup c (fun t => empProc μ (f t) y) ∈ B} ≤
      Q.real {ω | shiftedSup c (G ω) ∈ cthickening
        (ordinaryCouplingConst.{u, w} q *
          (η + ordinaryCouplingRate b sig (vcComplexity m n A b sig v) γ q n)) B}
        + ordinaryCouplingConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  classical
  let C := ordinaryCouplingConst.{u, w} q
  let K := vcComplexity m n A b sig v
  let radius := C * (η + ordinaryCouplingRate b sig K γ q n)
  have hC := ordinaryCouplingConst_bounds.{u, w} q
  have hK : 1 ≤ K := one_le_vcComplexity hA hv hsig hsigb
  have hn : 0 < n := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hnR : (0 : ℝ) < n := (pow_pos hKpos 3).trans_le hSample
    exact_mod_cast hnR
  have hη : 0 ≤ η := (abs_nonneg _).trans (hc (Classical.arbitrary T)).choose_spec
  have hErr0 : 0 ≤ C * (γ + (n : ℝ)⁻¹) := by
    have hpos := hC.2.2.2.2
    dsimp [C]
    positivity
  by_cases hhalf : γ ≤ 1 / 2
  · by_cases hFzero : eLpNorm F 2 μ = 0
    · rw [measureReal_ordinary_zeroEnvelope μ hfF hFzero hG hG0 hGcov huc c n B]
      have hm : Q.real {ω | shiftedSup c (G ω) ∈ B} ≤
          Q.real {ω | shiftedSup c (G ω) ∈ cthickening radius B} :=
        measureReal_mono (fun ω hω => self_subset_cthickening B hω)
      exact hm.trans (le_add_of_nonneg_right hErr0)
    · have hF2 := (SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb).1
      have hVC := SupremumCoupling.HasInternalVCType.isVCType hVCs
      have hA1 : 1 ≤ 2 * A := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hv0 : 0 ≤ v := by linarith
      obtain ⟨D, hD, hcentersD, happ, hGEq, _, hGbb⟩ :=
        exists_countable_gaussianSup_restriction μ hfm hFm hfF hF2 hVC hA1 hv0
          ha centers hc G hG huc
      have : Countable D := hD.to_subtype
      have : Nonempty D := ⟨(happ (Classical.arbitrary T)).choose 0⟩
      let centersD : Fin m → D := fun j => ⟨centers j, hcentersD (mem_range_self j)⟩
      have hVCd : IsVCType (range fun d : D => f d) F (2 * A) v := hVC.mono (by
        rintro _ ⟨d, rfl⟩
        exact mem_range_self d.1)
      have hcD : ∀ d : D, ∃ j, |c d - c (centersD j)| ≤ η := fun d => hc d
      have hm : 0 < m := Fin.pos (hc (Classical.arbitrary T)).choose
      have hNormb : (eLpNorm F 2 μ).toReal ≤ b := by
        simpa only [ENNReal.toReal_ofReal hb.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb).2.2.2
      have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF (Classical.arbitrary T) x)
      obtain ⟨p, τ, pr, hp, hcard, hShift, hNet⟩ := SupremumCoupling.exists_supremumNet_sigma μ
        (fun d : D => hfm d) hFm (fun d : D => hfF d) hF2 hA1 hv0 hVCd hb hNormb
        hsig hsigb hn centersD hcD
      have : NeZero p := ⟨hp.ne'⟩
      have hGd : IsGaussianProcess (fun d : D => fun ω => G ω d) Q := hG.comp_right Subtype.val
      have hGbbD : ∀ᵐ ω ∂Q, BddAbove (range fun d : D => |G ω d|) := by
        filter_upwards [hGbb] with ω hω
        exact hω.mono (by rintro _ ⟨d, rfl⟩; exact mem_range_self d.1)
      have hcmp := measureReal_ordinary_countable_net μ (fun d : D => hfm d) hFm hF0
        (fun d : D => hfF d) hq hb hFb hFzero hsig hsigb
        (fun d : D => (hMom d).1) (fun d : D => (hMom d).2.1)
        hA hv hVCd hGd (fun d : D => hG0 d) (fun d e : D => hGcov d e) hGbbD
        hm hn hcard hNet hShift hSample hγ hhalf B hB
      have hEmp := empiricalSup_eq_given_subtype μ hfm hfF hF2 happ centers hc n
      have hData : (fun y : Fin n → S => shiftedSup c (fun t => empProc μ (f t) y)) =
          (fun y => shiftedSup (fun d : D => c d) (fun d : D => empProc μ (f d) y)) := by
        funext y
        exact hEmp y
      have hRad := ordinary_rawRadius_le.{u, w} (q := q) hb hsig hsigb hK
        (vcComplexity_two_A_le (m := m) (n := n) hA hv hsig hsigb) hγ hγ1 hn hSample hη
      have hQcmp : Q.real {ω | shiftedSup (fun d : D => c d) (fun d : D => G ω d) ∈
          cthickening radius B} = Q.real {ω | shiftedSup c (G ω) ∈ cthickening radius B} := by
        apply measureReal_congr
        filter_upwards [hGEq] with ω hω
        rw [hω]
      have hMon : Q.real {ω | shiftedSup (fun d : D => c d) (fun d : D => G ω d) ∈
          cthickening _ B} ≤ Q.real {ω |
            shiftedSup (fun d : D => c d) (fun d : D => G ω d) ∈ cthickening radius B} :=
        measureReal_mono (fun ω hω => cthickening_mono hRad B hω)
      have hPdata : (Measure.pi fun _ : Fin n => μ).real {y |
          shiftedSup c (fun t => empProc μ (f t) y) ∈ B} =
          (Measure.pi fun _ : Fin n => μ).real {y |
            shiftedSup (fun d : D => c d) (fun d : D => empProc μ (f d) y) ∈ B} := by
        congr 1
        ext y
        change (_ ∈ B) ↔ (_ ∈ B)
        rw [congrFun hData y]
      rw [← hPdata] at hcmp
      have hErr : (2 * steinConst + 3) * γ + 3 * (n : ℝ)⁻¹ ≤ C * (γ + (n : ℝ)⁻¹) := by
        have h1 := mul_le_mul_of_nonneg_right hC.2.2.1 hγ.le
        have h2 := mul_le_mul_of_nonneg_right hC.2.2.2.1
          (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
        dsimp [C]
        nlinarith
      rw [hQcmp] at hMon
      simp only [show (2 : ℝ) * (2 * η) = 4 * η by ring] at hcmp
      exact hcmp.trans (by linarith)
  · have hData : (Measure.pi fun _ : Fin n => μ).real {y |
        shiftedSup c (fun t => empProc μ (f t) y) ∈ B} ≤ 1 := measureReal_le_one
    have hQ0 : 0 ≤ Q.real {ω | shiftedSup c (G ω) ∈ cthickening radius B} :=
      ENNReal.toReal_nonneg
    have h1 := mul_le_mul_of_nonneg_right hC.1 hγ.le
    have h2 : 0 ≤ C * (n : ℝ)⁻¹ := mul_nonneg hC.2.2.2.2.le
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n))
    change _ ≤ _ + C * (γ + (n : ℝ)⁻¹)
    nlinarith


private theorem measurable_absSup {S T : Type*} [MeasurableSpace S] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {f : T → S → ℝ}
    (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x)
    (hF2 : MemLp F 2 μ) {c : T → ℝ} (ha : HasJointApproximation f c)
    {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) (n : ℕ) :
    Measurable (fun y : Fin n → S => shiftedSup c (fun t => empProc μ (f t) y)) := by
  obtain ⟨D, hD, hEq⟩ := exists_countable_empiricalSup_restriction μ hfm hfF hF2 ha centers hc
  have : Countable D := hD.to_subtype
  have he : (fun y : Fin n → S => shiftedSup c (fun t => empProc μ (f t) y)) =
      (fun y => shiftedSup (fun d : D => c d) (fun d : D => empProc μ (f d) y)) := by
    funext y
    exact hEq n y
  rw [he]
  unfold shiftedSup
  exact Measurable.iSup fun d =>
    measurable_const.add (EmpiricalProcess.measurable_empProc (P := μ) (hfm d) n)

/-- Feasible ordinary Gaussian coupling for CCK (2016), Theorem 2.1,
p. 3636, with randomization as in Lemma 4.1, p. 3639. All native covering,
q≥4 norm, source(A), matching covariance and common whole-path continuity
inputs are as in the original-data probability theorem. The actual numerical
premise is the source K³≤n, with the supplied finite shift list retained.
A FRESH independent uniform coordinate is adjoined to the ORIGINAL data^n;
no Gaussian copies or uniform seed on the original data space are assumed.
The measurable W has the ORIGINAL full Gaussian-supremum MARGINAL law and
generally depends on the data. Its law is not a data-times-target product law.
The zero-envelope case and all 0<gamma≤1 are included. Data have only a
measurable-space structure; the Polish randomization target is the real line. -/
theorem exists_ordinarySup_coupled_of_hasInternalVCType
    {S : Type*} {T : Type w} {Omega : Type u}
    [MeasurableSpace S] [MeasurableSpace Omega] [Nonempty T]
    (μ : Measure S) [IsProbabilityMeasure μ] {Q : Measure Omega} [IsProbabilityMeasure Q]
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) {q b sig A v : ℝ} (hq : 4 ≤ q) (hb : 0 < b)
    (hFb : eLpNorm F (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b)
    (hsig : 0 < sig) (hsigb : sig ≤ b)
    (hMom : ∀ t, (∫ x, f t x ^ 2 ∂μ ≤ sig ^ 2) ∧
      (∫ x, |f t x| ^ 3 ∂μ ≤ sig ^ 2 * b) ∧ (∫ x, f t x ^ 4 ∂μ ≤ sig ^ 2 * b ^ 2))
    (hA : Real.exp 1 ≤ A) (hv : 1 ≤ v)
    (hVCs : SupremumCoupling.HasInternalVCType (range f) F A v)
    {c : T → ℝ} (ha : HasJointApproximation f c)
    {m : ℕ} (centers : Fin m → T) {η : ℝ}
    (hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    {G : Omega → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) Q)
    (hG0 : ∀ t, ∫ ω, G ω t ∂Q = 0)
    (hGcov : ∀ s t, cov[fun ω => G ω s, fun ω => G ω t; Q] =
      ∫ x, f s x * f t x ∂μ - (∫ x, f s x ∂μ) * ∫ x, f t x ∂μ)
    (huc : HasUniformL2ContinuousPaths μ f G Q) {n : ℕ}
    (hSample : vcComplexity m n A b sig v ^ 3 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ W : (Fin n → S) × I → ℝ, Measurable W ∧
      ((Measure.pi fun _ : Fin n => μ).prod (volume : Measure I)).map W =
        Q.map (fun ω => shiftedSup c (G ω)) ∧
      ((Measure.pi fun _ : Fin n => μ).prod (volume : Measure I)).real {ω |
        ordinaryCouplingConst.{u, w} q *
          (η + ordinaryCouplingRate b sig (vcComplexity m n A b sig v) γ q n) <
            |shiftedSup c (fun t => empProc μ (f t) ω.1) - W ω|} ≤
        ordinaryCouplingConst.{u, w} q * (γ + (n : ℝ)⁻¹) := by
  classical
  let Pn := Measure.pi fun _ : Fin n => μ
  let P0 := Pn.prod (volume : Measure I)
  let V : (Fin n → S) → ℝ := fun y => shiftedSup c (fun t => empProc μ (f t) y)
  let Z : Omega → ℝ := fun ω => shiftedSup c (G ω)
  let V0 : (Fin n → S) × I → ℝ := fun ω => V ω.1
  let ν := Q.map Z
  let C := ordinaryCouplingConst.{u, w} q
  let K := vcComplexity m n A b sig v
  let radius := C * (η + ordinaryCouplingRate b sig K γ q n)
  let error := C * (γ + (n : ℝ)⁻¹)
  have hF2 := (SupremumCoupling.lowerMoments_of_envelopeNorm μ hq hFb).1
  have hV : Measurable V := measurable_absSup μ hfm hfF hF2 ha centers hc n
  have hVC := SupremumCoupling.HasInternalVCType.isVCType hVCs
  have hA1 : 1 ≤ 2 * A := by linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨_, _, _, _, _, hZ, _⟩ := exists_countable_gaussianSup_restriction μ
    hfm hFm hfF hF2 hVC hA1 (by linarith : 0 ≤ v) ha centers hc G hG huc
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  obtain ⟨hFst, hSnd, hUlaw, hFS, hFstlaw⟩ := StrassenCoupling.randomization_hypotheses Pn
  have hV0 : Measurable V0 := hV.comp hFst
  have hInd : IndepFun V0 (Prod.snd : (Fin n → S) × I → I) P0 :=
    hFS.comp hV measurable_id
  have hC := (ordinaryCouplingConst_bounds.{u, w} q).2.2.2.2
  have hK : 1 ≤ K := one_le_vcComplexity hA hv hsig hsigb
  have hn : 0 < n := by
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hnR : (0 : ℝ) < n := (pow_pos hKpos 3).trans_le hSample
    exact_mod_cast hnR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hη : 0 ≤ η := (abs_nonneg _).trans (hc (Classical.arbitrary T)).choose_spec
  have hK0 : 0 ≤ K := by linarith
  have hDelta0 : 0 ≤
      ordinaryCouplingRate b sig K γ q n := by unfold ordinaryCouplingRate; positivity
  have hradius : 0 ≤ radius := mul_nonneg hC.le (add_nonneg hη hDelta0)
  have hVlaw : P0.map V0 = Pn.map V := by
    change P0.map (V ∘ Prod.fst) = Pn.map V
    rw [← Measure.map_map hV hFst, hFstlaw]
  have hSC : StrassenCoupling.StrassenCondition (P0.map V0) ν radius error := by
    intro B hB
    rw [hVlaw, map_measureReal_apply hV hB]
    change Pn.real {y | V y ∈ B} ≤ (Q.map Z).real (cthickening radius B) + error
    rw [map_measureReal_apply_of_aemeasurable hZ isClosed_cthickening.measurableSet]
    exact measureReal_ordinarySup_mem_le_of_hasInternalVCType μ hfm hFm hfF hq hb hFb
      hsig hsigb hMom hA hv hVCs ha centers hc hG hG0 hGcov huc hSample hγ hγ1 B hB
  obtain ⟨W, hW, hlaw, hbad⟩ :=
    (StrassenProof.exists_coupled_iff_strassenCondition_polish
      hV0 hSnd hUlaw hInd hradius).2 hSC
  refine ⟨W, hW, hlaw, ?_⟩
  simpa only [Real.dist_eq] using hbad

end

end EmpiricalProcess.SupremumCoupling
