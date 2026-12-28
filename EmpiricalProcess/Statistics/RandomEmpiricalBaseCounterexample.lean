/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableSpikes
import EmpiricalProcess.Statistics.RandomEmpiricalPMeasurableApplication
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Bracketing.MaximalEnvelope

/-!
# Base-class control in the literal estimated-function theorems

For the atomless uniform law, all finite-set indicators have population L₂ norm zero, but
their actual empirical supremum captures the whole finite sample. An estimated-function
family can place this class entirely at the base parameter while all estimated-parameter
classes are `{0}`. This supplies counterexamples to the literal hypotheses of van der Vaart
and Wellner (2023), Theorems 3.13.4 and 3.13.5 (p. 570).

The model does not satisfy an additional base-inclusion or difference-controller condition.
The separately proved library theorems with those explicit conditions remain valid.
-/

namespace EmpiricalProcess.BaseClassCounterexample

open MeasureTheory ProbabilityTheory Filter Topology Set
open SingletonSpikes
open scoped ENNReal NNReal

/-- Finite-set indicators in the base-class counterexample to Theorems 3.13.4–3.13.5
(van der Vaart and Wellner (2023), p. 570). -/
noncomputable def finiteIndicator (A : Finset ℝ) : ℝ → ℝ := (A : Set ℝ).indicator 1

/-- The entire uncontrolled base class occurs only at `η = 0`; other parameters give zero
in the counterexample to Theorems 3.13.4–3.13.5 (p. 570). -/
noncomputable def family (A : Finset ℝ) (η : ℝ) : ℝ → ℝ :=
  if η = 0 then finiteIndicator A else 0

/-- A measurable deterministic estimator tending to zero in the base-class counterexample
to Theorems 3.13.4–3.13.5 (p. 570). -/
noncomputable def eta (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The shrinking parameter sets in the counterexample to Theorem 3.13.5 (p. 570). -/
noncomputable def Hn (n : ℕ) : Set ℝ := {eta n}

/-- The fixed punctured parameter set in the counterexample to Theorem 3.13.4 (p. 570). -/
def Hfixed : Set ℝ := {η | η ≠ 0}

/-- The original estimated-parameter classes in Theorem 3.13.5 (p. 570). -/
def estimatedClass (n : ℕ) : Set (ℝ → ℝ) :=
  {g | ∃ A : Finset ℝ, ∃ η ∈ Hn n, g = family A η}

/-- The original fixed class in Theorem 3.13.4 (p. 570). -/
def fixedClass : Set (ℝ → ℝ) :=
  {g | ∃ A : Finset ℝ, ∃ η ∈ Hfixed, g = family A η}

private theorem measurable_finiteIndicator (A : Finset ℝ) : Measurable (finiteIndicator A) :=
  measurable_const.indicator A.finite_toSet.measurableSet

private theorem finiteIndicator_ae_zero (A : Finset ℝ) :
    finiteIndicator A =ᵐ[uniformLaw] (0 : ℝ → ℝ) := by
  have hA : uniformLaw (A : Set ℝ) = 0 := A.finite_toSet.measure_zero uniformLaw
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA] with x hx
  simp [finiteIndicator, hx]

private theorem family_ae_zero (A : Finset ℝ) (η : ℝ) :
    family A η =ᵐ[uniformLaw] (0 : ℝ → ℝ) := by
  by_cases hη : η = 0
  · simpa only [family, ite_eq_left hη] using finiteIndicator_ae_zero A
  · simp only [family, ite_eq_right hη]
    exact Eventually.of_forall fun _ => rfl

private theorem difference_ae_zero (A : Finset ℝ) (η : ℝ) :
    family A η - family A 0 =ᵐ[uniformLaw] (0 : ℝ → ℝ) := by
  filter_upwards [family_ae_zero A η, family_ae_zero A 0] with x hx hy
  simp only [Pi.sub_apply, Pi.zero_apply, hx, hy, sub_self]

/-- Each fixed-index family is jointly Borel in parameter and observation; the failures of
Theorems 3.13.4–3.13.5 (p. 570) do not rely on lack of this measurability. -/
theorem measurable_family_joint (A : Finset ℝ) :
    Measurable (fun p : ℝ × ℝ => family A p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => family A p.1 p.2) =
      (({0} : Set ℝ) ×ˢ (A : Set ℝ)).indicator (1 : ℝ × ℝ → ℝ) := by
    funext p
    by_cases hη : p.1 = 0 <;> by_cases hx : p.2 ∈ A <;>
      simp [family, finiteIndicator, hη, hx]
  rw [he]
  exact measurable_const.indicator ((measurableSet_singleton 0).prod A.finite_toSet.measurableSet)

/-- The estimator never equals the base value in the counterexample (p. 570). -/
theorem eta_pos (n : ℕ) : 0 < eta n := by unfold eta; positivity

/-- Ordinary topological consistency also holds in the counterexample to the literal
Theorems 3.13.4–3.13.5 (p. 570). -/
theorem tendsto_eta : Tendsto eta atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp hn

/-- Every shrinking original class is the singleton zero class in the counterexample to
Theorem 3.13.5 (p. 570). -/
theorem estimatedClass_eq_zero (n : ℕ) : estimatedClass n = {0} := by
  ext g
  constructor
  · rintro ⟨A, η, hη, hg⟩
    have hη' : η = eta n := hη
    subst η
    simpa only [family, ite_eq_right (ne_of_gt (eta_pos n)), mem_singleton_iff] using hg
  · intro hg
    rw [mem_singleton_iff] at hg
    subst g
    exact ⟨∅, eta n, mem_singleton _, by simp [family, ne_of_gt (eta_pos n)]⟩

/-- The original fixed class is also zero in the counterexample to Theorem 3.13.4 (p. 570). -/
theorem fixedClass_eq_zero : fixedClass = {0} := by
  ext g
  constructor
  · rintro ⟨A, η, hη, hg⟩
    simpa only [family, ite_eq_right hη, mem_singleton_iff] using hg
  · intro hg
    rw [mem_singleton_iff] at hg
    subst g
    exact ⟨∅, 1, by norm_num [Hfixed], by simp [family]⟩

/-- The fixed original class satisfies the Donsker hypothesis of the literal Theorem
3.13.4 (p. 570). -/
theorem fixedClass_isDonsker : IsDonsker uniformLaw fixedClass := by
  rw [fixedClass_eq_zero]
  exact isDonsker_singleton measurable_const (memLp_const 0)

/-- The actual sample is measurable iid uniform in the counterexamples to Theorems
3.13.4–3.13.5 (p. 570). -/
theorem canonical_sample_conditions :
    (∀ i : ℕ, Measurable (canonSample i : (ℕ → ℝ) → ℝ)) ∧
      iIndepFun (canonSample : ℕ → (ℕ → ℝ) → ℝ) (canonLaw uniformLaw) ∧
      ∀ i : ℕ, (canonLaw uniformLaw).map (canonSample i) = uniformLaw :=
  ⟨measurable_canonSample, iIndepFun_canonSample uniformLaw, map_canonSample uniformLaw⟩

/-- The unit envelope dominates every original function in the counterexample to
Theorem 3.13.5 (p. 570). -/
theorem abs_le_one_of_mem_estimatedClass (n : ℕ) (g : ℝ → ℝ) (hg : g ∈ estimatedClass n) (x : ℝ) :
    |g x| ≤ 1 := by
  rw [estimatedClass_eq_zero, mem_singleton_iff] at hg
  subst g
  norm_num

/-- Every fixed population L₂ difference is zero in the counterexample to (3.13.3), p. 570. -/
theorem eLpNorm_difference_eq_zero (A : Finset ℝ) (η : ℝ) :
    eLpNorm (family A η - family A 0) 2 uniformLaw = 0 := by
  rw [eLpNorm_congr_ae (difference_ae_zero A η)]
  simp

/-- The squared population consistency quantity itself is identically zero in the source
counterexample to (3.13.3), p. 570. -/
theorem integral_sq_difference_eq_zero (A : Finset ℝ) (η : ℝ) :
    ∫ x, (family A η x - family A 0 x) ^ 2 ∂uniformLaw = 0 := by
  have he : (fun x => (family A η x - family A 0 x) ^ 2) =ᵐ[uniformLaw] (fun _ => (0 : ℝ)) := by
    filter_upwards [difference_ae_zero A η] with x hx
    change family A η x - family A 0 x = 0 at hx
    rw [hx]
    norm_num
  rw [integral_congr_ae he, integral_zero]

private theorem isPMeasurable_zero : IsPMeasurableClass uniformLaw ({0} : Set (ℝ → ℝ)) := by
  refine ⟨?_, fun n e => ?_⟩
  · rintro f rfl
    exact measurable_const
  have he : (fun y : Fin n → ℝ => ⨆ f ∈ ({0} : Set (ℝ → ℝ)), ‖∑ i, e i * f (y i)‖ₑ) =
      fun _ => (0 : ℝ≥0∞) := by funext y; simp
  rw [he]
  exact measurable_const.aemeasurable

/-- The original closed local classes and squared classes in Theorem 3.13.5 (p. 570) are
P-measurable in this counterexample. -/
theorem isPMeasurableClass_estimatedClass (n : ℕ) (δ : ℝ) :
    IsPMeasurableClass uniformLaw {g ∈ estimatedClass n |
      eLpNorm g 2 uniformLaw ≤ ENNReal.ofReal δ} ∧
    IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) '' estimatedClass n) := by
  rw [estimatedClass_eq_zero]
  have he : (fun f z => f z ^ 2) '' ({0} : Set (ℝ → ℝ)) = {0} := by
    rw [image_singleton]
    congr 1
    funext z
    simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hl : {g ∈ ({0} : Set (ℝ → ℝ)) | eLpNorm g 2 uniformLaw ≤ ENNReal.ofReal δ} = {0} := by
    ext g
    constructor
    · intro hg
      exact hg.1
    · intro hg
      rw [mem_singleton_iff] at hg
      subst g
      simp
  rw [he, hl]
  exact ⟨isPMeasurable_zero, isPMeasurable_zero⟩

/-- The bracketing entropy condition of Theorem 3.13.5 (p. 570) is satisfied, with envelope
one whose population L₂ norm is one. -/
theorem tendsto_bracketing_estimatedClass {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => l2BracketingIntegral uniformLaw (δ n) (estimatedClass n))
      atTop (𝓝 0) := by
  have hδ : Tendsto (fun n => ENNReal.ofReal (δ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun _ => zero_le) (fun n => ?_)
  rw [estimatedClass_eq_zero]
  exact l2BracketingIntegral_singleton_le uniformLaw measurable_const (memLp_const 0) (δ n)

/-- The uniform entropy condition of Theorem 3.13.5 (p. 570) is also satisfied by the
original singleton classes of the counterexample. -/
theorem tendsto_uniformEntropy_estimatedClass {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral (estimatedClass n) (fun _ => (1 : ℝ)) (δ n))
      atTop (𝓝 0) := by
  have hVC : IsVCSubgraph ({0} : Set (ℝ → ℝ)) := by
    change IsVCClass (subgraph '' ({0} : Set (ℝ → ℝ)))
    simp only [image_singleton]
    exact isVCClass_singleton _
  have h := (tendsto_uniformEntropyIntegral_of_isVCClass (F := fun _ : ℝ => (1 : ℝ)) hVC
    (by rintro f rfl; exact measurable_const) measurable_const
    (by rintro f rfl z; simp)).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hδ⟩)
  change Tendsto (fun n => uniformEntropyIntegral ({0} : Set (ℝ → ℝ))
    (fun _ : ℝ => (1 : ℝ)) (δ n)) atTop (𝓝 0) at h
  simpa only [estimatedClass_eq_zero] using h

private theorem integral_finiteIndicator (A : Finset ℝ) :
    ∫ x, finiteIndicator A x ∂uniformLaw = 0 := by
  rw [integral_congr_ae (finiteIndicator_ae_zero A)]
  simp only [Pi.zero_apply, integral_zero]

private theorem difference_eq_neg (A : Finset ℝ) (n : ℕ) :
    family A (eta n) - family A 0 = -finiteIndicator A := by
  simp only [family, ite_eq_right (ne_of_gt (eta_pos n)), ite_true, zero_sub]

private theorem empProc_difference_eq (A : Finset ℝ) {n : ℕ} (y : Fin n → ℝ) :
    empProc uniformLaw (family A (eta n) - family A 0) y =
      -((Real.sqrt n)⁻¹ * ∑ i, finiteIndicator A (y i)) := by
  rw [difference_eq_neg]
  simp only [empProc, Pi.neg_apply, integral_neg, integral_finiteIndicator,
    neg_zero, sub_zero, Finset.sum_neg_distrib, mul_neg]

private theorem abs_finiteIndicator_le_one (A : Finset ℝ) (x : ℝ) :
    |finiteIndicator A x| ≤ 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [finiteIndicator, hx]

private theorem finiteIndicator_nonneg (A : Finset ℝ) (x : ℝ) : 0 ≤ finiteIndicator A x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

/-- Every coordinate of the actual centered-difference empirical process is bounded by
sqrt(n) in the counterexample to (3.13.2), p. 569. -/
theorem abs_empProc_difference_le (A : Finset ℝ) {n : ℕ} (y : Fin n → ℝ) :
    |empProc uniformLaw (family A (eta n) - family A 0) y| ≤ Real.sqrt n := by
  have hs0 : 0 ≤ ∑ i, finiteIndicator A (y i) :=
    Finset.sum_nonneg fun i _ => finiteIndicator_nonneg _ _
  have hsn : ∑ i, finiteIndicator A (y i) ≤ (n : ℝ) := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            (le_abs_self _).trans (abs_finiteIndicator_le_one _ _)
      _ = n := by simp
  rw [empProc_difference_eq, abs_neg, abs_of_nonneg
    (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hs0)]
  calc _ ≤ (Real.sqrt n)⁻¹ * n :=
          mul_le_mul_of_nonneg_left hsn (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = Real.sqrt n := by rw [inv_mul_eq_div, Real.div_sqrt]

/-- A sample-dependent finite index captures every observation. This pins the actual
statistic causing failure of (3.13.2), p. 569, rather than an essential supremum. -/
theorem empProc_sample_image_eq {n : ℕ} (y : Fin n → ℝ) :
    empProc uniformLaw
      (family (Finset.univ.image y) (eta n) - family (Finset.univ.image y) 0) y =
        -Real.sqrt n := by
  classical
  have hmem : ∀ i : Fin n, y i ∈ Finset.univ.image y := fun i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  rw [empProc_difference_eq]
  simp only [finiteIndicator, indicator_of_mem (hmem _), Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [inv_mul_eq_div, Real.div_sqrt]

/-- The literal uniform empirical supremum equals sqrt(n), refuting the source conclusion
(3.13.2) under the hypotheses in Theorems 3.13.4–3.13.5 (p. 570). -/
theorem sup_eq_sqrt {n : ℕ} (y : Fin n → ℝ) :
    (⨆ A : Finset ℝ, ENNReal.ofReal |empProc uniformLaw (family A (eta n) - family A 0) y|) =
      ENNReal.ofReal (Real.sqrt n) := by
  classical
  refine le_antisymm (iSup_le fun A => ENNReal.ofReal_le_ofReal (abs_empProc_difference_le A y)) ?_
  refine le_iSup_of_le (Finset.univ.image y) ?_
  rw [empProc_sample_image_eq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The exceedance probabilities converge to one for every positive threshold, in direct
opposition to (3.13.2), p. 569. This holds on the actual canonical iid uniform sample. -/
theorem tendsto_measure_exceedance_one (x : ℝ) :
    Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
      x < |empProc uniformLaw (family A (eta n) - family A 0)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (1 : ℝ≥0∞)) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.eventually_gt_atTop x] with n hn
  have he : {ω : ℕ → ℝ | ∃ A : Finset ℝ,
      x < |empProc uniformLaw (family A (eta n) - family A 0)
        (fun i : Fin n => canonSample i ω)|} = univ := by
    apply eq_univ_of_forall
    intro ω
    refine ⟨Finset.univ.image (fun i : Fin n => canonSample i ω), ?_⟩
    rw [empProc_sample_image_eq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hn
  rw [he, measure_univ]

/-- Therefore the source's uniform outer-probability conclusion is false for this model
(Theorems 3.13.4–3.13.5, p. 570), even though population consistency is exact. -/
theorem not_tendsto_measure_exceedance_zero :
    ¬ Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
      (1 : ℝ) < |empProc uniformLaw (family A (eta n) - family A 0)
        (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro h
  have he : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique (tendsto_measure_exceedance_one 1) h
  exact one_ne_zero he

/-- The full population-consistency condition in norm form is identically satisfied in
this counterexample to Theorems 3.13.4–3.13.5 (p. 570). -/
theorem population_consistency : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    canonLaw uniformLaw {_ω : ℕ → ℝ | ∃ A : Finset ℝ,
      ENNReal.ofReal ε ≤ eLpNorm (family A (eta n) - family A 0) 2 uniformLaw}) atTop (𝓝 0) := by
  intro ε hε
  have he : ∀ n : ℕ, {_ω : ℕ → ℝ | ∃ A : Finset ℝ,
      ENNReal.ofReal ε ≤ eLpNorm (family A (eta n) - family A 0) 2 uniformLaw} = ∅ := by
    intro n
    refine eq_empty_of_forall_notMem fun _ω hω => ?_
    obtain ⟨A, hA⟩ := hω
    rw [eLpNorm_difference_eq_zero] at hA
    exact not_le_of_gt (ENNReal.ofReal_pos.2 hε) hA
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-- The unit envelopes satisfy the Lindeberg condition of Theorem 3.13.5 (p. 570). -/
theorem envelope_lindeberg : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ x,
    {_x : ℝ | ε * Real.sqrt n < 1}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂uniformLaw)
      atTop (𝓝 0) := by
  intro ε hε
  simpa only [one_pow, ENNReal.ofReal_one] using
    (RandomEmpirical.tendsto_lindeberg_of_le (P := uniformLaw) (F := fun _ _ => (1 : ℝ))
      (G := fun _ => (1 : ℝ)) measurable_const (by simp) (fun _ _ => zero_le_one)
      (fun _ _ => le_rfl) hε)

/-- A fully pinned counterexample to the literal Theorem 3.13.4 (p. 570): a fixed Donsker
original class, sure estimator membership, topological and L₂ consistency, but failure of
its actual uniform empirical-process conclusion. An added base/difference condition is not
part of the assertion being refuted. -/
theorem exists_isDonsker_not_tendsto_sup_empProc :
    ((∀ i : ℕ, Measurable (canonSample i : (ℕ → ℝ) → ℝ)) ∧
      iIndepFun (canonSample : ℕ → (ℕ → ℝ) → ℝ) (canonLaw uniformLaw) ∧
      ∀ i : ℕ, (canonLaw uniformLaw).map (canonSample i) = uniformLaw) ∧
      (∀ A : Finset ℝ, Measurable (fun p : ℝ × ℝ => family A p.1 p.2)) ∧
      IsDonsker uniformLaw fixedClass ∧ (∀ n, eta n ∈ Hfixed) ∧
      (∀ n, Measurable (fun _ : ℕ → ℝ => eta n)) ∧ Tendsto eta atTop (𝓝 0) ∧
      (∀ A η, ∫ x, (family A η x - family A 0 x) ^ 2 ∂uniformLaw = 0) ∧
      (∀ x : ℝ, 0 < x → Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
        x < |empProc uniformLaw (family A (eta n) - family A 0)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (1 : ℝ≥0∞))) ∧
      ¬ Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
        (1 : ℝ) < |empProc uniformLaw (family A (eta n) - family A 0)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact ⟨canonical_sample_conditions, measurable_family_joint, fixedClass_isDonsker,
    fun n => ne_of_gt (eta_pos n),
    fun _ => measurable_const, tendsto_eta, integral_sq_difference_eq_zero,
    fun x _ => tendsto_measure_exceedance_one x, not_tendsto_measure_exceedance_zero⟩

/-- A fully pinned counterexample to the literal Theorem 3.13.5 (p. 570). The original
classes have vanishing bracketing and library uniform entropy, unit Lindeberg envelopes,
measurable original local/squared classes, sure estimator membership and exact population
consistency; the actual target probabilities tend to one. -/
theorem exists_entropy_not_tendsto_sup_empProc :
    ((∀ i : ℕ, Measurable (canonSample i : (ℕ → ℝ) → ℝ)) ∧
      iIndepFun (canonSample : ℕ → (ℕ → ℝ) → ℝ) (canonLaw uniformLaw) ∧
      ∀ i : ℕ, (canonLaw uniformLaw).map (canonSample i) = uniformLaw) ∧
      (∀ A : Finset ℝ, Measurable (fun p : ℝ × ℝ => family A p.1 p.2)) ∧
      (∀ n, estimatedClass n = {0}) ∧ (∀ n, eta n ∈ Hn n) ∧
      (∀ n, Measurable (fun _ : ℕ → ℝ => eta n)) ∧ Tendsto eta atTop (𝓝 0) ∧
      (∀ _n : ℕ, eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 uniformLaw = 1) ∧
      (Measurable (fun _ : ℝ => (1 : ℝ)) ∧
        ∀ n g, g ∈ estimatedClass n → ∀ x, |g x| ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => ∫⁻ x,
        {_x : ℝ | ε * Real.sqrt n < 1}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂uniformLaw)
          atTop (𝓝 0)) ∧
      (∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
        Tendsto (fun n => l2BracketingIntegral uniformLaw (δ n) (estimatedClass n))
          atTop (𝓝 0)) ∧
      (∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
        Tendsto (fun n => uniformEntropyIntegral (estimatedClass n) (fun _ => (1 : ℝ)) (δ n))
          atTop (𝓝 0)) ∧
      (∀ n δ, IsPMeasurableClass uniformLaw {g ∈ estimatedClass n |
        eLpNorm g 2 uniformLaw ≤ ENNReal.ofReal δ} ∧
        IsPMeasurableClass uniformLaw ((fun f z => f z ^ 2) '' estimatedClass n)) ∧
      (∀ A η, ∫ x, (family A η x - family A 0 x) ^ 2 ∂uniformLaw = 0) ∧
      ¬ Tendsto (fun n => canonLaw uniformLaw {ω | ∃ A : Finset ℝ,
        (1 : ℝ) < |empProc uniformLaw (family A (eta n) - family A 0)
          (fun i : Fin n => canonSample i ω)|}) atTop (𝓝 (0 : ℝ≥0∞)) := by
  exact ⟨canonical_sample_conditions, measurable_family_joint, estimatedClass_eq_zero,
    fun _ => mem_singleton _,
    fun _ => measurable_const, tendsto_eta,
    fun _ => RandomEmpirical.eLpNorm_one_two_eq_one uniformLaw,
    ⟨measurable_const, abs_le_one_of_mem_estimatedClass⟩, envelope_lindeberg,
    fun _ _ hlim => tendsto_bracketing_estimatedClass hlim,
    fun _ hδ hlim => tendsto_uniformEntropy_estimatedClass hδ hlim,
    isPMeasurableClass_estimatedClass, integral_sq_difference_eq_zero,
    not_tendsto_measure_exceedance_zero⟩

end EmpiricalProcess.BaseClassCounterexample
