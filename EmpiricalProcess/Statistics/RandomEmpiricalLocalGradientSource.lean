/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalLocalGradient
import EmpiricalProcess.Outer.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Raw local maximal-gradient moments

Problem 3.13.5 of van der Vaart and Wellner (2023), p. 584, places expectation
OUTSIDE the supremum over profiles, with the power inside. A finite outer moment
of that raw supremum yields a real measurable gradient envelope after one null-set
repair. The finite positive conjugate exponent is retained; q=infinity is not used.
-/

namespace EmpiricalProcess.RandomEmpiricalLocalGradient

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-- A finite outer nonnegative moment has a proper measurable finite-q root majorant
outside ONE measurable null set. This is the source raw-gradient-envelope construction
for Problem 3.13.5 (p. 584), before taking any expectation of an individual profile. -/
theorem exists_memLp_root_majorant {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (M : X → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    (hM : outerLIntegral P M < ⊤) :
    ∃ (G : X → ℝ) (N : Set X), Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      MeasurableSet N ∧ P N = 0 ∧ MemLp G (ENNReal.ofReal q) P ∧
      (∀ x ∉ N, M x ≤ ENNReal.ofReal (G x ^ q)) := by
  let C := measurableCover P M
  let N := {x | C x = ⊤}
  let G : X → ℝ := fun x => (C x).toReal ^ q⁻¹
  have hC : Measurable C := measurable_measurableCover P M
  have hCint : (∫⁻ x, C x ∂P) < ⊤ := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact hM
  have hCfin : ∀ᵐ x ∂P, C x < ⊤ := ae_lt_top hC hCint.ne
  have hNm : MeasurableSet N := measurableSet_eq_fun hC measurable_const
  have hN0 : P N = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hCfin.mono fun _ hx => hx.ne)
  have hGm : Measurable G := hC.ennreal_toReal.pow_const _
  have hG0 (x : X) : 0 ≤ G x := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hroot (x : X) : G x ^ q = (C x).toReal :=
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hq.ne'
  have hGpow : (∫⁻ x, ‖G x‖ₑ ^ q ∂P) = ∫⁻ x, C x ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hCfin] with x hx
    rw [Real.eNorm_eq_ofReal (hG0 x),
      ENNReal.ofReal_rpow_of_nonneg (hG0 x) hq.le, hroot,
      ENNReal.ofReal_toReal hx.ne]
  have hG : MemLp G (ENNReal.ofReal q) P := by
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)]
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.2 hq) ENNReal.ofReal_ne_top
      hGm.aestronglyMeasurable).2
    rw [ENNReal.toReal_ofReal hq.le, hGpow]
    exact hCint
  refine ⟨G, N, hGm, hG0, hNm, hN0, hG, ?_⟩
  intro x hx
  change C x ≠ ⊤ at hx
  rw [hroot, ENNReal.ofReal_toReal hx]
  exact le_measurableCover P M x

/-- ACTUAL measurable profiles in the true function Lp neighborhood. Membership uses
the Lp seminorm, not a pointwise value-space ball. Null-set representatives remain
part of this raw class exactly when they are actual measurable functions. -/
def measurableProfileBall {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [MeasurableSpace V] (P : Measure X) (p : ℝ≥0∞) (η₀ : X → V) (ρ : ℝ) :
    Set (X → V) :=
  {η | Measurable η ∧ eLpNorm η p P < ∞ ∧ eLpNorm (η - η₀) p P < ENNReal.ofReal ρ}

/-- The literal local-gradient source quantity of Problem 3.13.5 (p. 584): the
power is INSIDE the raw supremum over actual measurable function-Lp profiles.
Its outer expectation is not the supremum of individual expectations. -/
noncomputable def rawLocalGradientMoment {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (P : Measure X) (p : ℝ≥0∞) (η₀ : X → V) (ρ : ℝ)
    (Dθ : V → V →L[ℝ] ℝ) (q : ℝ) (x : X) : ℝ≥0∞ :=
  ⨆ η ∈ measurableProfileBall P p η₀ ρ, ‖Dθ (η x)‖ₑ ^ q

/-- A finite OUTER moment of the literal RAW source supremum derives the local AE
envelope on Lp classes. For each class its canonical strongly measurable version is
proved to be ACTUALLY measurable and in the raw ball before evaluating the supremum.
No raw-class enlargement, essential-sup replacement or expectation interchange occurs. -/
theorem exists_localGradientEnvelope_of_rawMoment {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    (P : Measure X) [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (η₀ : Lp V p P) {ρ : ℝ} (hρ : 0 < ρ) (Dθ : V → V →L[ℝ] ℝ)
    {q : ℝ} (hq : 0 < q)
    (hM : outerLIntegral P (rawLocalGradientMoment P p η₀ ρ Dθ q) < ⊤) :
    ∃ G : X → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ MemLp G (ENNReal.ofReal q) P ∧
      ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x := by
  let M := rawLocalGradientMoment P p η₀ ρ Dθ q
  obtain ⟨G, N, hGm, hG0, hNm, hN0, hG, hdom⟩ :=
    exists_memLp_root_majorant P M hq hM
  refine ⟨G, hGm, hG0, hG, ?_⟩
  intro η hη
  have hfinite : eLpNorm ((η : X → V) - (η₀ : X → V)) p P ≠ ⊤ :=
    ((Lp.memLp η).sub (Lp.memLp η₀)).eLpNorm_ne_top
  have hdist : eLpNorm ((η : X → V) - (η₀ : X → V)) p P =
      ENNReal.ofReal (dist η η₀) := by
    rw [Lp.dist_def, ENNReal.ofReal_toReal hfinite]
  have hmem : (η : X → V) ∈ measurableProfileBall P p η₀ ρ := by
    refine ⟨(Lp.stronglyMeasurable η).measurable, (Lp.memLp η).eLpNorm_lt_top, ?_⟩
    rw [hdist]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hη
  have hNae : ∀ᵐ x ∂P, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  filter_upwards [hNae] with x hx
  have hsingle : ‖Dθ (η x)‖ₑ ^ q ≤ M x :=
    le_iSup_of_le (η : X → V) (le_iSup_of_le hmem le_rfl)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsingle.trans (hdom x hx))
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (hG0 x) hq).1
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hG0 x) q)] using! hr

private theorem exists_integrable_profile_in_ball {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] (P : Measure X) [IsFiniteMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (η₀ : Lp V p P) (θ : V → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hp : p ≠ ⊤) : ∃ η ∈ ball η₀ ρ, Integrable (fun x => θ (η x)) P := by
  classical
  obtain ⟨s, hs, hsM⟩ := (Lp.memLp η₀).exists_simpleFunc_eLpNorm_sub_lt hp
    (ENNReal.ofReal_ne_zero_iff.2 hρ)
  let η : Lp V p P := hsM.toLp s
  have hηae : (η : X → V) =ᵐ[P] (s : X → V) := MemLp.coeFn_toLp hsM
  have he : eLpNorm ((η₀ : X → V) - (η : X → V)) p P =
      eLpNorm ((η₀ : X → V) - (s : X → V)) p P := by
    apply eLpNorm_congr_ae
    filter_upwards [hηae] with x hx
    simp only [Pi.sub_apply, hx]
  have hηball : η ∈ ball η₀ ρ := by
    change dist η η₀ < ρ
    rw [dist_comm, Lp.dist_def, he]
    have hr := (ENNReal.toReal_lt_toReal
      (((Lp.memLp η₀).sub hsM).eLpNorm_ne_top) ENNReal.ofReal_ne_top).2 hs
    simpa only [ENNReal.toReal_ofReal hρ.le] using hr
  have hsθ : Integrable (fun x => θ (s x)) P :=
    (s.map θ).integrable_of_isFiniteMeasure
  have hi : Integrable (fun x => θ (η x)) P := by
    apply hsθ.congr
    filter_upwards [hηae] with x hx
    rw [hx]
  exact ⟨η, hηball, hi⟩

private theorem integrable_comp_top_of_continuous {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Measure X) [IsFiniteMeasure P] (θ : V → ℝ) (hθ : Continuous θ)
    (η : Lp V ⊤ P) : Integrable (fun x => θ (η x)) P := by
  let R := (eLpNorm (η : X → V) ⊤ P).toReal
  have hfinite : eLpNorm (η : X → V) ⊤ P ≠ ⊤ := (Lp.memLp η).eLpNorm_ne_top
  have hae : ∀ᵐ x ∂P, ‖η x‖ₑ ≤ eLpNorm (η : X → V) ⊤ P := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
    exact ae_le_eLpNormEssSup
  have hb : ∀ᵐ x ∂P, ‖η x‖ ≤ R := by
    filter_upwards [hae] with x hx
    have hr := ENNReal.toReal_mono hfinite hx
    simpa only [toReal_eNorm] using hr
  have hK : IsCompact (closedBall (0 : V) R) := isCompact_closedBall _ _
  have hne : (closedBall (0 : V) R).Nonempty := by
    refine ⟨0, ?_⟩
    simpa only [mem_closedBall, dist_self] using
      (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm (η : X → V) ⊤ P).toReal)
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne hθ.norm.continuousOn
  refine Integrable.of_bound (hθ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable η))
    ‖θ v‖ ?_
  filter_upwards [hb] with x hx
  apply (isMaxOn_iff.1 hmax) (η x)
  simpa only [mem_closedBall, dist_zero_right] using hx

/-- Base integrability is DERIVED from the local source hypotheses. Finite-p simple
approximation supplies a bounded profile inside the true ball, then the derived local
difference is proper. At infinity, the profile's essential bound and compact value-space
images give properness. No globally bounded eta0 or supplied base integral is assumed. -/
theorem integrable_base_of_localGradient {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Measure X) [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) :
    Integrable (fun x => θ (η₀ x)) P := by
  by_cases hp : p = ⊤
  · subst p
    exact integrable_comp_top_of_continuous P θ
      (continuous_iff_continuousAt.2 fun v => (hd v).continuousAt) η₀
  · obtain ⟨η, hη, hiη⟩ := exists_integrable_profile_in_ball P η₀ θ hρ hp
    have hbase : η₀ ∈ ball η₀ ρ := by simpa only [mem_ball, dist_self] using hρ
    have hi := (integrable_comp_sub_of_localGradient hd hDc hG henv hbase hη).1
    apply (hi.add hiη).congr
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply, sub_add_cancel]

/-- Every original scalar composition in the local Lp ball has a proper mean,
as a consequence of the derived base properness and local Holder difference bound. -/
theorem integrable_comp_of_localGradient {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Measure X) [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x)
    {η : Lp V p P} (hη : η ∈ ball η₀ ρ) : Integrable (fun x => θ (η x)) P := by
  have hbase : η₀ ∈ ball η₀ ρ := by simpa only [mem_ball, dist_self] using hρ
  have hi := (integrable_comp_sub_of_localGradient hd hDc hG henv hη hbase).1
  have hi0 := integrable_base_of_localGradient P hd hDc hρ hG henv
  apply (hi.add hi0).congr
  exact Eventually.of_forall fun x => by simp only [Pi.add_apply, sub_add_cancel]

/-- The actual scalar population mean, realized on Lp classes. Properness is asserted
locally under the source hypotheses; outside that domain the integral is totalized. -/
noncomputable def meanMap {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {P : Measure X} {p : ℝ≥0∞} (θ : V → ℝ) (η : Lp V p P) : ℝ :=
  ∫ x, θ (η x) ∂P

/-- The Lp realization agrees with the ORIGINAL profile integral for every MemLp
representative, by its own AE equality; no raw uncountable family is changed. -/
@[simp]
theorem meanMap_toLp {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {P : Measure X} {p : ℝ≥0∞} (θ : V → ℝ) {f : X → V} (hf : MemLp f p P) :
    meanMap θ (hf.toLp f) = ∫ x, θ (f x) ∂P := by
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx]

/-- The ORIGINAL scalar mean map is Hadamard differentiable on its true local Lp
domain, with the constructed continuous-linear derivative and proper integrals.
This is the AE-gradient-envelope form of scalar Problem 3.13.5, p. 584. -/
theorem hadamardDiff_mean_of_localGradient {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Measure X) [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : Lp V p P} {ρ : ℝ} (hρ : 0 < ρ) {G : X → ℝ} {q : ℝ≥0∞}
    [ENNReal.HolderTriple q p 1] (hG : MemLp G q P)
    (henv : ∀ η ∈ ball η₀ ρ, ∀ᵐ x ∂P, ‖Dθ (η x)‖ ≤ G x) :
    HadamardDiff (meanMap θ) (ball η₀ ρ) η₀ univ
      (gradientIntegralCLM hDc hρ hG henv) := by
  have hinc := hadamardDiff_localIncrement hd hDc hρ hG henv
  refine ⟨hinc.continuousOn, hinc.isLinearOn, ?_⟩
  intro t u h hU ht ht0 hu hdom
  have hlim := hinc.tendsto t u h hU ht ht0 hu hdom
  have hzero : localIncrement θ η₀ η₀ = 0 := by simp [localIncrement]
  have hbase := integrable_base_of_localGradient P hd hDc hρ hG henv
  have he (n : ℕ) : meanMap θ (η₀ + t n • u n) - meanMap θ η₀ =
      localIncrement θ η₀ (η₀ + t n • u n) := by
    have hi := integrable_comp_of_localGradient P hd hDc hρ hG henv (hdom n)
    change (∫ x, θ ((η₀ + t n • u n) x) ∂P) - (∫ x, θ (η₀ x) ∂P) = _
    rw [← integral_sub hi hbase]
    rfl
  refine hlim.congr fun n => ?_
  rw [hzero, sub_zero, ← he n]

/-- Changing only the center's AE representative leaves the ENTIRE raw profile
class exactly equal. This changes no indexed profile values or raw-sup semantics. -/
theorem measurableProfileBall_congr_ae_center {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [MeasurableSpace V] {P : Measure X} {p : ℝ≥0∞}
    {η₀ η₁ : X → V} (hη : η₀ =ᵐ[P] η₁) (ρ : ℝ) :
    measurableProfileBall P p η₀ ρ = measurableProfileBall P p η₁ ρ := by
  ext η
  have he : eLpNorm (η - η₀) p P = eLpNorm (η - η₁) p P := by
    apply eLpNorm_congr_ae
    filter_upwards [hη] with x hx
    simp only [Pi.sub_apply, hx]
  change (Measurable η ∧ eLpNorm η p P < ∞ ∧ eLpNorm (η - η₀) p P < ENNReal.ofReal ρ) ↔
    (Measurable η ∧ eLpNorm η p P < ∞ ∧ eLpNorm (η - η₁) p P < ENNReal.ofReal ρ)
  rw [he]

/-- The literal raw moment is pointwise unchanged by an AE change of its CENTER,
because the original class of ACTUAL measurable profiles is exactly the same. -/
theorem rawLocalGradientMoment_congr_ae_center {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {P : Measure X} {p : ℝ≥0∞} {η₀ η₁ : X → V} (hη : η₀ =ᵐ[P] η₁)
    (ρ : ℝ) (Dθ : V → V →L[ℝ] ℝ) (q : ℝ) :
    rawLocalGradientMoment P p η₀ ρ Dθ q = rawLocalGradientMoment P p η₁ ρ Dθ q := by
  funext x
  unfold rawLocalGradientMoment
  rw [measurableProfileBall_congr_ae_center hη ρ]

/-- Scalar Problem 3.13.5 (van der Vaart and Wellner (2023), printed p. 584),
from the literal RAW finite OUTER maximal-gradient moment on a true function Lp
ball of ACTUAL MEASURABLE profiles. Finite q>=1 and conjugate p include infinity/1.
The continuous-linear Lp derivative, Hadamard limit and properness are CONCLUSIONS.
No polynomial growth, supplied envelope/convergence or essential-sup swap is used. -/
theorem hadamardDiff_mean_of_rawLocalGradient {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure X) [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {θ : V → ℝ} {Dθ : V → V →L[ℝ] ℝ}
    (hd : ∀ v, HasFDerivAt θ (Dθ v) v) (hDc : Continuous Dθ)
    {η₀ : X → V} (hη₀ : MemLp η₀ p P) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ} (hq : 1 ≤ q)
    [ENNReal.HolderTriple (ENNReal.ofReal q) p 1]
    (hM : outerLIntegral P (rawLocalGradientMoment P p η₀ ρ Dθ q) < ⊤) :
    ∃ L : Lp V p P →L[ℝ] ℝ,
      (∀ h, L h = ∫ x, Dθ (η₀ x) (h x) ∂P) ∧
      HadamardDiff (meanMap θ) (ball (hη₀.toLp η₀) ρ) (hη₀.toLp η₀) univ L ∧
      Integrable (fun x => θ (η₀ x)) P ∧
      (∀ η ∈ ball (hη₀.toLp η₀) ρ, Integrable (fun x => θ (η x)) P) := by
  let f₀ : Lp V p P := hη₀.toLp η₀
  have hf₀ : (f₀ : X → V) =ᵐ[P] η₀ := MemLp.coeFn_toLp hη₀
  have hM₀ : outerLIntegral P (rawLocalGradientMoment P p f₀ ρ Dθ q) < ⊤ := by
    rw [rawLocalGradientMoment_congr_ae_center hf₀ ρ Dθ q]
    exact hM
  obtain ⟨G, hGm, hG0, hG, henv⟩ := exists_localGradientEnvelope_of_rawMoment
    P f₀ hρ Dθ (lt_of_lt_of_le zero_lt_one hq) hM₀
  refine ⟨gradientIntegralCLM hDc hρ hG henv, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [gradientIntegralCLM_apply]
    apply integral_congr_ae
    filter_upwards [hf₀] with x hx
    rw [hx]
  · exact hadamardDiff_mean_of_localGradient P hd hDc hρ hG henv
  · apply (integrable_base_of_localGradient P hd hDc hρ hG henv).congr
    filter_upwards [hf₀] with x hx
    rw [hx]
  · intro η hη
    exact integrable_comp_of_localGradient P hd hDc hρ hG henv hη

end EmpiricalProcess.RandomEmpiricalLocalGradient
