/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaInterior
import EmpiricalProcess.Statistics.CopulaGaussian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Probability.Moments.Variance
import EmpiricalProcess.Donsker.CharacterizationMore
import EmpiricalProcess.Statistics.DeltaMethodLimitProcess

/-!
# Interior weak convergence of the original rank copula process

Van der Vaart and Wellner (2023), §3.13.4.3, p. 582, discusses original empirical-rank
pseudo-observations and localization to compact rectangles inside the OPEN cube.
The bivariate displayed assertion and its finite-dimensional interior generalization
are distinguished. Coefficients are bounded only on the actual compact interior set;
no boundary extension, global derivative bound or within-vector independence is assumed.

The influence class is an actual finite linear image of the orthant Donsker class.
VC equicontinuity and local Taylor control derive the original uniform remainder.
The tight Borel limit is identified by every finite Gaussian vector and the actual
probability law's covariance. Whole-profile finite-pattern measurability transfers
the original rank law from the canonical sample to any measurable iid sample space.
All bounded-function measures use the whole norm Borel sigma-field. Empty coordinate
types and empty rectangles remain in scope.
-/

namespace EmpiricalProcess.CopulaInterior

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem influence_single_bound (A : (ι → ℝ) →L[ℝ] ℝ) (j : ι) :
    |A (Pi.single j 1)| ≤ ‖A‖ := by
  have h1 : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    by_cases hk : k = j <;> simp [hk]
  rw [← Real.norm_eq_abs]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) h1)

private theorem indicator_abs_bound {α : Type*} (s : Set α) (x : α) :
    |s.indicator (1 : α → ℝ) x| ≤ 1 := by
  classical
  by_cases h : x ∈ s <;> simp [Set.indicator, h]

omit [Fintype ι] [DecidableEq ι] in
private theorem rawOrthant_mem_ext (u : ι → ℝ) :
    (Iic u).indicator (1 : (ι → ℝ) → ℝ) ∈ extOrthantClass ι := by
  refine ⟨fun j => (u j : WithTop ℝ), ?_⟩
  change (extOrthant _).indicator 1 = _
  rw [extOrthant_coe]

omit [Fintype ι] in
private theorem marginalIndicator_mem_ext (j : ι) (t : ℝ) :
    (fun x : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (x j)) ∈
      extOrthantClass ι := by
  refine ⟨update (fun _ => (⊤ : WithTop ℝ)) j (t : WithTop ℝ), ?_⟩
  change (extOrthant _).indicator 1 = _
  rw [extOrthant_update_top]
  funext x
  by_cases h : x j ≤ t <;> simp [Set.indicator, h]

/-- The influence functions indexed by a compact interior set for the original rank
copula process of van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
noncomputable def interiorInfluenceClass (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (K : Set (ι → ℝ)) : Set ((ι → ℝ) → ℝ) :=
  range fun u : K => orthantCopulaInfluence D u

-- This local norm-bound auxiliary is discharged by open-cube continuity on compact sets.
/-- Finite linear-image Donsker control with a LOCAL bound on the derivative
coefficients. This auxiliary for van der Vaart and Wellner (2023), p. 582 does not assume
closed-cube regularity or a bound outside the given index set. -/
theorem isDonsker_interiorInfluenceClass (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (K : Set (ι → ℝ)) {M : ℝ}
    (hM : ∀ u ∈ K, ‖D u‖ ≤ M) : IsDonsker Q (interiorInfluenceClass D K) := by
  have hD := isDonsker_extOrthantClass (ι := ι) Q
  let e := Fintype.equivFin ι
  let C := interiorInfluenceClass D K
  have hint : ∀ f ∈ extOrthantClass ι, Integrable f Q := by
    intro f hf
    obtain ⟨hm, hb⟩ := measurable_and_abs_le_one_of_mem_extOrthantClass hf
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  refine hD.linearImage (k := Fintype.card ι + 1)
    (fun c => Fin.cons 1 fun m => -D (c.2.choose : ι → ℝ) (Pi.single (e.symm m) 1))
    (fun c => Fin.cons ⟨_, rawOrthant_mem_ext c.2.choose⟩ fun m =>
      ⟨_, marginalIndicator_mem_ext (e.symm m) ((c.2.choose : ι → ℝ) (e.symm m))⟩)
    (fun _ => 0) (M := max 1 M) ?_ ?_ ?_
  · intro c j
    refine Fin.cases ?_ (fun m => ?_) j
    · simp only [Fin.cons_zero, abs_one]
      exact le_max_left _ _
    · simp only [Fin.cons_succ, abs_neg]
      exact (influence_single_bound _ _).trans
        ((hM _ c.2.choose.2).trans (le_max_right _ _))
  · intro c j
    exact hint _ (Subtype.property _)
  · intro c x
    have hc := c.2.choose_spec
    let u : K := c.2.choose
    have hcx : (c : (ι → ℝ) → ℝ) x = orthantCopulaInfluence D u x :=
      (congrFun hc x).symm
    rw [hcx, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul, zero_add]
    rw [Equiv.sum_comp e.symm
      (fun j => -D u (Pi.single j 1) * (Iic ((u : ι → ℝ) j)).indicator 1 (x j))]
    simp only [u, orthantCopulaInfluence, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Open-cube derivative continuity derives Donsker control of the actual interior
influence class, including empty rectangles and empty coordinate types. This supports the
strict-interior remark of van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
theorem isDonsker_interiorInfluence_of_openC1 (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q] (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (a b : ι → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hD : ContinuousOn D openCube) : IsDonsker Q (interiorInfluenceClass D (Icc a b)) := by
  have hKO : Icc a b ⊆ openCube := fun u hu j =>
    ⟨(ha j).trans_le (hu.1 j), (hu.2 j).trans_lt (hb j)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (hD.mono hKO)
  exact isDonsker_interiorInfluenceClass Q D (Icc a b) hM

-- A private bundled version of the public finite linear-combination operator.
-- No separability, continuity of the index set or coordinate-measurability shortcut.
private noncomputable def finiteLinCombLinear {S T : Type*} {k : ℕ}
    (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) : LInf S →ₗ[ℝ] LInf T where
  toFun := lInfLinComb a h hM
  map_add' z w := by
    apply lp.ext
    funext t
    simp [lInfLinComb_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    apply lp.ext
    funext t
    simp [lInfLinComb_apply, Finset.mul_sum, mul_left_comm]

private noncomputable def finiteLinCombCLM {S T : Type*} {k : ℕ}
    (a : T → Fin k → ℝ) (h : T → Fin k → S) {M : ℝ}
    (hM : ∀ t j, |a t j| ≤ M) : LInf S →L[ℝ] LInf T :=
  (finiteLinCombLinear a h hM).mkContinuous (max ((k : ℝ) * M) 0) fun z => by
    apply lp.norm_le_of_forall_le (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    intro t
    change ‖∑ j, a t j * z (h t j)‖ ≤ max ((k : ℝ) * M) 0 * ‖z‖
    refine (norm_sum_mul_lInf_le a h hM z t).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

private noncomputable def localCoefficients
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (K : Set (ι → ℝ))
    (u : K) : Fin (Fintype.card ι + 1) → ℝ :=
  Fin.cons 1 fun m => -D u (Pi.single ((Fintype.equivFin ι).symm m) 1)

private noncomputable def localIndicatorTerms (K : Set (ι → ℝ)) (u : K) :
    Fin (Fintype.card ι + 1) → ↥(extOrthantClass ι) :=
  Fin.cons ⟨_, rawOrthant_mem_ext u⟩ fun m =>
    ⟨_, marginalIndicator_mem_ext ((Fintype.equivFin ι).symm m)
      ((u : ι → ℝ) ((Fintype.equivFin ι).symm m))⟩

private theorem localCoefficients_le
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (K : Set (ι → ℝ)) {M : ℝ}
    (hM : ∀ u ∈ K, ‖D u‖ ≤ M) : ∀ u j, |localCoefficients D K u j| ≤ max 1 M := by
  intro u j
  refine Fin.cases ?_ (fun m => ?_) j
  · simp only [localCoefficients, Fin.cons_zero, abs_one]
    exact le_max_left _ _
  · simp only [localCoefficients, Fin.cons_succ, abs_neg]
    exact (influence_single_bound _ _).trans ((hM _ u.2).trans (le_max_right _ _))

/-- The actual local influence operator as a continuous LINEAR map between whole
uniform-norm spaces. Only a local coefficient bound is used; open-cube continuity
derives that bound in the interior argument of van der Vaart and Wellner (2023), p. 582. -/
noncomputable def influenceCLM (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (K : Set (ι → ℝ)) {M : ℝ} (hM : ∀ u ∈ K, ‖D u‖ ≤ M) :
    LInf (extOrthantClass ι) →L[ℝ] LInf K :=
  finiteLinCombCLM (localCoefficients D K) (localIndicatorTerms K)
    (localCoefficients_le D K hM)

/-- Exact original orthant and marginal-coordinate action of the local influence
operator. All terms belong to the SAME actual orthant process (p. 582). -/
theorem influenceCLM_apply (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (K : Set (ι → ℝ)) {M : ℝ} (hM : ∀ u ∈ K, ‖D u‖ ≤ M)
    (z : LInf (extOrthantClass ι)) (u : K) :
    influenceCLM D K hM z u = z ⟨_, rawOrthant_mem_ext u⟩ -
      ∑ j, D u (Pi.single j 1) *
        z ⟨_, marginalIndicator_mem_ext j ((u : ι → ℝ) j)⟩ := by
  change (∑ j, localCoefficients D K u j * z (localIndicatorTerms K u j)) = _
  rw [Fin.sum_univ_succ]
  simp only [localCoefficients, localIndicatorTerms, Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun j =>
    -D u (Pi.single j 1) * z ⟨_, marginalIndicator_mem_ext j ((u : ι → ℝ) j)⟩)]
  simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem abs_interiorInfluence_le (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (u x : ι → ℝ) :
    |orthantCopulaInfluence D u x| ≤ 1 + ∑ j, |D u (Pi.single j 1)| := by
  unfold orthantCopulaInfluence
  refine (abs_sub _ _).trans (add_le_add (indicator_abs_bound _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (indicator_abs_bound _ _)

-- Construct the actual full Gaussian influence law before the rank remainder transfer.
/-- The tight Gaussian law of the ACTUAL local influence empirical process. Every
finite vector has its full multivariate normal law with the actual covariance, and the
tight law is unique. This derives the influence-law component of the strict-interior
copula argument of van der Vaart and Wellner (2023), §3.13.4.3, p. 582. -/
theorem exists_interiorInfluenceGaussianLaw (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q]
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1) (hD : ContinuousOn D openCube) :
    ∃ ν : Measure (LInf (Icc a b)), ∃ G : ℕ → (ℕ → ι → ℝ) → LInf (Icc a b),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
        (fun s t => cov[orthantCopulaInfluence D s, orthantCopulaInfluence D t; Q]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l =>
          cov[orthantCopulaInfluence D (c j), orthantCopulaInfluence D (c l); Q])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n ω (u : Icc a b), G n ω u =
        empProc Q (orthantCopulaInfluence D u) (fun i : Fin n => canonSample i ω)) ∧
      WeakConv (fun _ : ℕ => canonLaw Q) G atTop ν := by
  obtain ⟨hB, ν', hν', htν', hw'⟩ := isDonsker_interiorInfluence_of_openC1 Q D a b ha hb hD
  let φ : Icc a b → ↥(interiorInfluenceClass D (Icc a b)) := fun u => ⟨_, u, rfl⟩
  have hcont := continuous_lInfPrecomp φ
  have hw := hw'.map hcont
  let ν := ν'.map (lInfPrecomp φ)
  have hνt : ∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
      ENNReal.ofReal (1 - ε) ≤ ν T := isTight_map_of_continuous htν' hcont
  have hm : ∀ u : ι → ℝ, Measurable (orthantCopulaInfluence D u) :=
    measurable_orthantCopulaInfluence D
  have hL2 : ∀ u : ι → ℝ, MemLp (orthantCopulaInfluence D u) 2 Q := fun u =>
    MemLp.of_bound (hm u).aestronglyMeasurable _
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact abs_interiorInfluence_le D u x)
  have hFm : ∀ f ∈ interiorInfluenceClass D (Icc a b), Measurable f := by
    rintro _ ⟨u, rfl⟩
    exact hm u
  have hf2 : ∀ f ∈ interiorInfluenceClass D (Icc a b), MemLp f 2 Q := by
    rintro _ ⟨u, rfl⟩
    exact hL2 u
  have hmarg : ∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l =>
        cov[orthantCopulaInfluence D (c j), orthantCopulaInfluence D (c l); Q]) := by
    intro k c
    have hcomp : coordVec c ∘ lInfPrecomp φ = coordVec (φ ∘ c) := rfl
    rw [show ν = ν'.map (lInfPrecomp φ) from rfl,
      Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp,
      (hw'.map (continuous_coordVec (φ ∘ c))).unique
        (weakConv_coordVec_empProcLInfOf hB hFm hf2 (φ ∘ c))]
    congr 1
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply]
    exact covariance_comp_canonSample Q (hm (c j)) (hm (c l))
  have hGP : IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
      (fun s t => cov[orthantCopulaInfluence D s, orthantCopulaInfluence D t; Q]) ν :=
    isCenteredGaussianProcess_coord_of_map_coordVec_eq
      (fun k c => posSemidef_of_covariance
        (f := fun u : Icc a b => orthantCopulaInfluence D u) (fun u => hL2 u) c) hmarg
  refine ⟨ν, fun n ω => lInfPrecomp φ
    (empProcLInfOf Q hB (fun i : Fin n => canonSample i ω)),
    inferInstance, hνt, hGP, hmarg, isGaussian_of_isGaussianProcess_coord
      hGP.isGaussianProcess hνt, ?_, ?_, hw⟩
  · intro ν₂ hν₂ ht₂ hm₂
    exact measure_eq_of_map_coordVec_eq_of_isTight ht₂ hνt hm₂
  · intro n ω u
    rfl



omit [Fintype ι] [DecidableEq ι] in
private theorem local_uniform_ereal_margin {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    (j : ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    erealMargCdf Q j (t : EReal) = t := by
  have hs : {x : ι → ℝ | (x j : EReal) ≤ (t : EReal)} = {x | x j ≤ t} := by
    ext x
    simp
  rw [erealMargCdf, hs]
  exact hunif j t ht

omit [DecidableEq ι] in
private theorem local_orthant_L2_close {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    {a b : ι → ℝ} (ha : a ∈ piUnitCube ι) (hb : b ∈ piUnitCube ι)
    {δ : ℝ} (hδ : 0 < δ) (hsum : ∑ j, |a j - b j| < δ ^ 2) :
    eLpNorm ((Iic a).indicator (1 : (ι → ℝ) → ℝ) - (Iic b).indicator 1) 2 Q <
      ENNReal.ofReal δ := by
  have hs : ∑ j, |erealMargCdf Q j (a j : EReal) -
      erealMargCdf Q j (b j : EReal)| < δ ^ 2 := by
    have heq : (∑ j, |erealMargCdf Q j (a j : EReal) -
        erealMargCdf Q j (b j : EReal)|) = ∑ j, |a j - b j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [local_uniform_ereal_margin hunif j (mem_piUnitCube.mp ha j),
        local_uniform_ereal_margin hunif j (mem_piUnitCube.mp hb j)]
    exact lt_of_eq_of_lt heq hsum
  have h := eLpNorm_erealOrthant_sub_lt Q hδ hs
  simpa only [erealOrthant_coe] using h

private theorem local_coordinate_L2_close {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    (j : ι) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (hab : |a - b| < δ ^ 2) :
    eLpNorm ((fun x : ι → ℝ => (Iic a).indicator (1 : ℝ → ℝ) (x j)) -
      fun x => (Iic b).indicator (1 : ℝ → ℝ) (x j)) 2 Q < ENNReal.ofReal δ := by
  let s : ι → EReal := update (⊤ : ι → EReal) j (a : EReal)
  let t : ι → EReal := update (⊤ : ι → EReal) j (b : EReal)
  have he : ∑ k, |erealMargCdf Q k (s k) - erealMargCdf Q k (t k)| = |a - b| := by
    rw [Finset.sum_eq_single j]
    · simp only [s, t, Function.update_self]
      rw [local_uniform_ereal_margin hunif j ha, local_uniform_ereal_margin hunif j hb]
    · intro k _ hkj
      simp [s, t, update_of_ne hkj, erealMargCdf_top]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  have hdist := eLpNorm_erealOrthant_sub_lt Q hδ (lt_of_eq_of_lt he hab)
  have hsa : (erealOrthant s).indicator (1 : (ι → ℝ) → ℝ) =
      fun x => (Iic a).indicator (1 : ℝ → ℝ) (x j) := by
    rw [show s = update (⊤ : ι → EReal) j (a : EReal) from rfl,
      erealOrthant_update_top]
    funext x
    by_cases h : x j ≤ a <;> simp [Set.indicator, h]
  have htb : (erealOrthant t).indicator (1 : (ι → ℝ) → ℝ) =
      fun x => (Iic b).indicator (1 : ℝ → ℝ) (x j) := by
    rw [show t = update (⊤ : ι → EReal) j (b : EReal) from rfl,
      erealOrthant_update_top]
    funext x
    by_cases h : x j ≤ b <;> simp [Set.indicator, h]
  rwa [hsa, htb] at hdist

open RandomEmpirical
section InteriorRankRemainder
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


omit [Fintype ι] [DecidableEq ι] in
private theorem local_coordinate_interval_mass {Q : Measure (ι → ℝ)} [IsFiniteMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Q {u | u j ∈ Ioc (min a b) (max a b)} = ENNReal.ofReal |a - b| := by
  have hsub : {u : ι → ℝ | u j ∈ Ioc (min a b) (max a b)} =
      {u | u j ≤ max a b} \ {u | u j ≤ min a b} := by
    ext u
    simp only [mem_Ioc, Set.mem_sdiff, mem_ofPred_eq, not_le]
    exact and_comm
  have hmeas : MeasurableSet {u : ι → ℝ | u j ≤ min a b} :=
    measurable_pi_apply j measurableSet_Iic
  have hle : {u : ι → ℝ | u j ≤ min a b} ⊆ {u | u j ≤ max a b} :=
    fun u (hu : u j ≤ min a b) => show u j ≤ max a b from hu.trans min_le_max
  have hmin : min a b ∈ Icc (0 : ℝ) 1 := ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩
  have hmax : max a b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
  rw [← ofReal_measureReal, hsub, measureReal_sdiff hle hmeas, hunif j _ hmax, hunif j _ hmin,
    max_sub_min_eq_abs, abs_sub_comm]


omit [Fintype ι] [DecidableEq ι] in
private theorem local_coordinate_atom_null {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) (t : ℝ) :
    Q {u | u j = t} = 0 := by
  have h0 : Q {u : ι → ℝ | u j ≤ 0} = 0 := by
    rw [← ofReal_measureReal, hunif j 0 ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
  by_cases ht0 : t ≤ 0
  · exact measure_mono_null (fun u (hu : u j = t) => show u j ≤ 0 by rw [hu]; exact ht0) h0
  by_cases ht1 : 1 < t
  · have h1 : Q {u : ι → ℝ | u j ≤ 1}ᶜ = 0 := by
      rw [measure_compl (measurableSet_le (measurable_pi_apply j) measurable_const)
        (measure_ne_top _ _),
        measure_univ, ← ofReal_measureReal, hunif j 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one,
        tsub_self]
    exact measure_mono_null (fun u (hu : u j = t) => show ¬ u j ≤ 1 by rw [hu]; exact not_le.2 ht1)
      h1
  push Not at ht0 ht1
  have hle : ∀ ε, 0 < ε → ε < t → Q.real {u : ι → ℝ | u j = t} ≤ ε := fun ε hε hεt => by
    have hsub : {u : ι → ℝ | u j = t} ⊆ {u | u j ∈ Ioc (min (t - ε) t) (max (t - ε) t)} := by
      intro u (hu : u j = t)
      show u j ∈ Ioc _ _
      rw [hu, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith, le_rfl⟩
    refine (measureReal_mono hsub).trans (le_of_eq ?_)
    rw [measureReal_def, local_coordinate_interval_mass hunif j ⟨by linarith, by linarith⟩
      ⟨ht0.le, ht1⟩,
      ENNReal.toReal_ofReal (abs_nonneg _), show t - ε - t = -ε by ring, abs_neg,
      abs_of_pos hε]
  have hr : Q.real {u : ι → ℝ | u j = t} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    by_contra hpos
    push Not at hpos
    have := hle (min (Q.real {u : ι → ℝ | u j = t} / 2) (t / 2))
      (lt_min (by linarith) (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith [min_le_left (Q.real {u : ι → ℝ | u j = t} / 2) (t / 2)]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hr


omit [Fintype ι] [DecidableEq ι] in
private theorem local_coordinate_support {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) :
    Q {u | u j ∉ Ioc (0 : ℝ) 1} = 0 := by
  have h0 : Q {u : ι → ℝ | u j ≤ 0} = 0 := by
    rw [← ofReal_measureReal, hunif j 0 ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
  have h1 : Q {u : ι → ℝ | u j ≤ 1}ᶜ = 0 := by
    rw [measure_compl (measurableSet_le (measurable_pi_apply j) measurable_const)
        (measure_ne_top _ _),
      measure_univ, ← ofReal_measureReal, hunif j 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one,
      tsub_self]
  refine measure_mono_null (fun u (hu : u j ∉ Ioc (0 : ℝ) 1) => ?_) (measure_union_null h0 h1)
  by_cases h : u j ≤ 0
  · exact Or.inl h
  · exact Or.inr fun h' => hu ⟨not_le.1 h, h'⟩


omit [Fintype ι] [DecidableEq ι] in
private theorem local_independent_pair_tie_null [IsProbabilityMeasure μ] {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t) {i i' : ℕ}
    (hii : i ≠ i') (j : ι) : μ {ω | Y i ω j = Y i' ω j} = 0 := by
  have hf : Measurable fun ω => Y i ω j := (measurable_pi_apply j).comp (hY i)
  have hg : Measurable fun ω => Y i' ω j := (measurable_pi_apply j).comp (hY i')
  have hpair : IndepFun (fun ω => Y i ω j) (fun ω => Y i' ω j) μ :=
    (hind.indepFun hii).comp (measurable_pi_apply j) (measurable_pi_apply j)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hpair
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst
    measurable_snd
  have hset : {ω | Y i ω j = Y i' ω j} = (fun ω => (Y i ω j, Y i' ω j)) ⁻¹' {p | p.1 = p.2} :=
    rfl
  rw [hset, ← Measure.map_apply (hf.prodMk hg) hD, hpair, Measure.prod_apply hD]
  have hzero : ∀ s : ℝ, (μ.map fun ω => Y i' ω j) (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
    fun s => by
      rw [Measure.map_apply hg (measurable_prodMk_left hD)]
      have : (fun ω => Y i' ω j) ⁻¹' (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) =
          Y i' ⁻¹' {u | u j = s} := by
        ext ω
        simp only [mem_preimage, mem_ofPred_eq]
        exact eq_comm
      rw [this, ← Measure.map_apply (hY i')
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const),
        (hid i').map_eq]
      exact local_coordinate_atom_null hunif j s
  simp only [hzero, lintegral_zero]


omit [DecidableEq ι] in
private theorem local_sample_bad_null [IsProbabilityMeasure μ] {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t) :
    μ ((⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j}) ∪
      ⋃ i, ⋃ j, {ω | Y i ω j ∉ Ioc (0 : ℝ) 1}) = 0 := by
  refine measure_union_null ?_ ?_
  · refine measure_iUnion_null fun i => measure_iUnion_null fun i' =>
      measure_iUnion_null fun hii => measure_iUnion_null fun j =>
        local_independent_pair_tie_null hY hind hid hunif hii j
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    have : {ω | Y i ω j ∉ Ioc (0 : ℝ) 1} = Y i ⁻¹' {u | u j ∉ Ioc (0 : ℝ) 1} := rfl
    rw [this, ← Measure.map_apply (hY i)
      (show MeasurableSet {u : ι → ℝ | u j ∉ Ioc (0 : ℝ) 1} from
        (measurable_pi_apply j measurableSet_Ioc).compl),
      (hid i).map_eq]
    exact local_coordinate_support hunif j


omit [Fintype ι] [DecidableEq ι] in
private theorem local_original_cdf_monotone (P : Measure (ι → ℝ)) [IsFiniteMeasure P] (j : ι) :
    Monotone fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t} := fun _ _ hst =>
  measureReal_mono (fun x (hx : x j ≤ _) => show x j ≤ _ from hx.trans hst)


omit [Fintype ι] [DecidableEq ι] in
private theorem local_original_PIT_rank_eq (P : Measure (ι → ℝ)) [IsFiniteMeasure P] {n : ℕ}
    (x : Fin n → ι → ℝ)
    (hties : ∀ j (k k' : Fin n), margCdf P (x k) j = margCdf P (x k') j → k = k')
    (k : Fin n) :
    margEmpCdf (fun i => margCdf P (x i)) (margCdf P (x k)) = margEmpCdf x (x k) := by
  funext j
  simp only [margEmpCdf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : margCdf P (x i) j ≤ margCdf P (x k) j ↔ x i j ≤ x k j := by
    constructor
    · intro h
      by_cases hik : i = k
      · subst hik; exact le_rfl
      · have hne : margCdf P (x i) j ≠ margCdf P (x k) j := fun h' => hik (hties j i k h')
        exact ((local_original_cdf_monotone P j).reflect_lt (a := x i j) (b := x k j)
          (lt_of_le_of_ne h hne)).le
    · intro h
      exact local_original_cdf_monotone P j h
  by_cases h : x i j ≤ x k j
  · rw [indicator_of_mem (show margCdf P (x i) j ∈ Iic (margCdf P (x k) j) from hiff.2 h),
      indicator_of_mem (show x i j ∈ Iic (x k j) from h)]
    rfl
  · rw [indicator_of_notMem
      (show margCdf P (x i) j ∉ Iic (margCdf P (x k) j) from fun h' => h (hiff.1 h')),
      indicator_of_notMem (show x i j ∉ Iic (x k j) from h)]



-- An auxiliary CDF representation, specialized to the actual CDF in the public theorem.
private theorem local_rank_remainder [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ι → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {x | x j ≤ t} = t)
    (a b : ι → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    {C₀ : (ι → ℝ) → ℝ}
    (hC₀ : ∀ θ ∈ piUnitCube ι, C₀ θ = (μ.map (Y 0)).real (Iic θ))
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ openCube, HasFDerivAt C₀ (DC θ) θ)
    (hDC : ContinuousOn DC openCube) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b,
      x < |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
        (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
          (margEmpCdf (fun i : Fin n => Y i ω) (Y k ω)) - C₀ θ) -
        empProc (μ.map (Y 0)) (orthantCopulaInfluence DC θ)
          (fun i : Fin n => Y i ω)|}) atTop (𝓝 0) := by
  set Q := μ.map (Y 0) with hQ
  have hm : ∀ f ∈ extOrthantClass ι, Measurable f := fun _ hf =>
    (measurable_and_abs_le_one_of_mem_extOrthantClass hf).1
  have hfunBound : ∀ f ∈ extOrthantClass ι, ∀ z, |f z| ≤ 1 := fun _ hf =>
    (measurable_and_abs_le_one_of_mem_extOrthantClass hf).2
  have haec := asympL2Equicont_extOrthantClass hY hind hid
  have hnet : ∀ δ : ℝ, 0 < δ → ∃ S : Finset ((ι → ℝ) → ℝ),
      (S : Set ((ι → ℝ) → ℝ)) ⊆ extOrthantClass ι ∧
      ∀ f ∈ extOrthantClass ι, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ENNReal.ofReal δ := fun _ hδ =>
    exists_finite_net_of_vc isVCSubgraph_extOrthantClass hm (F := fun _ => (1 : ℝ))
      measurable_const hfunBound (memLp_const 1) hδ
  obtain ⟨margin, hmargin, hKB, hBO, hcompact, hconv⟩ :=
    exists_compact_buffer a b ha hb
  have hKcube : Icc a b ⊆ piUnitCube ι := fun θ hθ => mem_piUnitCube.mpr fun j =>
    ⟨(ha j).le.trans (hθ.1 j), (hθ.2 j).trans (hb j).le⟩
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    (hDC.mono (fun θ hθ => hBO (hKB hθ)))
  set A : ℝ := Fintype.card ι * max K 0 + 1 with hAdef
  have hA1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ Fintype.card ι * max K 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    linarith
  have hA0 : 0 < A := by linarith
  have hsumA : ∀ θ ∈ Icc a b, ∑ j, |DC θ (Pi.single j 1)| ≤ A := fun θ hθ => by
    calc ∑ j, |DC θ (Pi.single j 1)| ≤ ∑ _j : ι, max K 0 :=
          Finset.sum_le_sum fun j _ =>
            (influence_single_bound _ j).trans ((hK θ hθ).trans (le_max_left _ _))
      _ = Fintype.card ι * max K 0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ A := by linarith
  -- the null set of bad samples
  set B := (⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j}) ∪
      ⋃ i, ⋃ j, {ω | Y i ω j ∉ Ioc (0 : ℝ) 1} with hBdef
  have hB : μ B = 0 := local_sample_bad_null hY hind hid hunif
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨M, hM, hMev⟩ :=
    exists_eventually_measure_exists_lt_abs_empProc_le hY hind hid haec hnet hm hfunBound hη2
  set x' := x / (4 * A) with hx'def
  have hx' : 0 < x' := by positivity
  obtain ⟨δ, hδ, hδev⟩ := haec x' hx' (η / 2) hη2
  obtain ⟨r₀, hr₀, hTay⟩ := compact_local_taylor hcompact hconv hBO hd hDC
    (ε := x / (8 * (M + 1))) (by positivity)
  set ρ : ℝ := min r₀ margin with hρdef
  have hρ : 0 < ρ := lt_min hr₀ hmargin
  set D : ℝ := (Fintype.card ι : ℝ) with hDdef
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hD1 : D + 1 ≠ 0 := by positivity
  have hM1 : M + 1 ≠ 0 := by positivity
  have hA0' : A ≠ 0 := hA0.ne'
  set κ : ℝ := min (min (δ ^ 2) ρ / ((D + 1) * (M + 1))) (x / (8 * A)) with hκdef
  have hκ : 0 < κ := lt_min (div_pos (lt_min (by positivity) hρ) (by positivity)) (by positivity)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hMev, hδev, hinv.eventually (gt_mem_nhds hκ), eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hn0
  set E1 := {ω | ∃ f ∈ extOrthantClass ι, M < |empProc Q f (fun i : Fin n => Y i ω)|}
  set E2 := {ω | ∃ f ∈ extOrthantClass ι, ∃ g ∈ extOrthantClass ι,
    eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧ x' < |empProc Q (f - g) (fun i : Fin n => Y i ω)|}
  have hsub : {ω | ∃ θ ∈ Icc a b, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf (fun i : Fin n => Y i ω) (Y k ω)) - C₀ θ) -
      empProc Q (orthantCopulaInfluence DC θ) (fun i : Fin n => Y i ω)|} ⊆ B ∪ E1 ∪ E2 := by
    rintro ω ⟨θ, hθ, hxθ⟩
    by_contra hω
    simp only [mem_union, not_or] at hω
    obtain ⟨⟨hωB, hωE1⟩, hωE2⟩ := hω
    set y : Fin n → ι → ℝ := fun i => Y i ω with hydef
    have hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1 := fun k j => by
      by_contra h
      exact hωB (Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, h⟩⟩))
    have hties : ∀ j k k', y k j = y k' j → k = k' := fun j k k' h => by
      by_contra hne
      have hne' : (k : ℕ) ≠ k' := fun h' => hne (Fin.ext h')
      exact hωB (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', mem_iUnion.2 ⟨hne',
        mem_iUnion.2 ⟨j, h⟩⟩⟩⟩))
    have hE1 : ∀ f ∈ extOrthantClass ι, |empProc Q f y| ≤ M := fun f hf => by
      by_contra h
      exact hωE1 ⟨f, hf, not_le.1 h⟩
    have hE2 : ∀ f ∈ extOrthantClass ι, ∀ g ∈ extOrthantClass ι,
        eLpNorm (f - g) 2 Q < ENNReal.ofReal δ → |empProc Q (f - g) y| ≤ x' :=
      fun f hf g hg hfg => by
        by_contra h
        exact hωE2 ⟨f, hf, g, hg, hfg, not_le.1 h⟩
    set c := copulaThreshold y θ with hcdef
    have hc : c ∈ piUnitCube ι := mem_piUnitCube.2 (copulaThreshold_mem_Icc hy θ)
    have hθcube := hKcube hθ
    have hθ' := mem_piUnitCube.1 hθcube
    have hc' := mem_piUnitCube.1 hc
    set s := Real.sqrt n with hsdef
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by exact_mod_cast hn0)
    have hs0 : 0 < s := by linarith
    have hs0' : s ≠ 0 := hs0.ne'
    have hsinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    set w := (M + 1) * s⁻¹ with hwdef
    have hw0 : 0 ≤ w := by positivity
    have hwκ : w < (M + 1) * κ := mul_lt_mul_of_pos_left hn3 (by linarith)
    have hκ1 : (M + 1) * κ ≤ min (δ ^ 2) ρ / (D + 1) := by
      calc (M + 1) * κ ≤ (M + 1) * (min (δ ^ 2) ρ / ((D + 1) * (M + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        _ = min (δ ^ 2) ρ / (D + 1) := by field_simp
    have hmin0 : 0 ≤ min (δ ^ 2) ρ := le_min (by positivity) hρ.le
    have hDw : (D + 1) * w < min (δ ^ 2) ρ := by
      have := mul_lt_mul_of_pos_left (hwκ.trans_le hκ1) (show (0 : ℝ) < D + 1 by linarith)
      rwa [mul_div_cancel₀ _ (show (D + 1 : ℝ) ≠ 0 by linarith)] at this
    have hwδ : w < δ ^ 2 := by
      have : w ≤ (D + 1) * w := le_mul_of_one_le_left hw0 (by linarith)
      linarith [min_le_left (δ ^ 2) ρ]
    have hwρ : w < ρ := by
      have : w ≤ (D + 1) * w := le_mul_of_one_le_left hw0 (by linarith)
      linarith [min_le_right (δ ^ 2) ρ]
    -- the threshold is close to `θ`
    have hcj : ∀ j, |c j - θ j| ≤ w := fun j => by
      have h1 := sqrt_mul_abs_copulaThreshold_sub_le hunif hn0 hy hties hθcube j
      have h2 := hE1 _ (marginalIndicator_mem_ext j (c j))
      rw [hwdef, ← div_eq_mul_inv, le_div_iff₀ hs0]
      nlinarith [abs_nonneg (c j - θ j)]
    have hsum : ∑ j, |c j - θ j| < δ ^ 2 := by
      calc ∑ j, |c j - θ j| ≤ ∑ _j : ι, w := Finset.sum_le_sum fun j _ => hcj j
        _ = D * w := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (D + 1) * w := by nlinarith
        _ < δ ^ 2 := lt_of_lt_of_le hDw (min_le_left _ _)
    have hnorm : ‖c - θ‖ ≤ w := (pi_norm_le_iff_of_nonneg hw0).2 fun j => by
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact hcj j
    -- the four terms
    have hT1 : |empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y| ≤ x' :=
      hE2 _ (rawOrthant_mem_ext c) _ (rawOrthant_mem_ext θ)
        (local_orthant_L2_close hunif hc hθcube hδ hsum)
    have hT2 : s * |C₀ c - C₀ θ - DC θ (c - θ)| ≤ x / 8 := by
      have hwbuffer : w < margin := hwρ.trans_le (min_le_right r₀ margin)
      have hcB : c ∈ buffer a b margin := mem_buffer_of_norm_sub_le hθ
        (hnorm.trans hwbuffer.le)
      have h := hTay θ (hKB hθ) c hcB
        (hnorm.trans_lt (hwρ.trans_le (min_le_left r₀ margin)))
      have hε0 : 0 ≤ x / (8 * (M + 1)) := by positivity
      calc s * |C₀ c - C₀ θ - DC θ (c - θ)| ≤ s * (x / (8 * (M + 1)) * w) :=
            mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hnorm hε0)) hs0.le
        _ = x / 8 := by rw [hwdef]; field_simp
    have hT3 : ∑ j, |DC θ (Pi.single j 1)| *
        |empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y| ≤ A * x' := by
      calc _ ≤ ∑ j, |DC θ (Pi.single j 1)| * x' := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hE2 _ (marginalIndicator_mem_ext j (θ j)) _
              (marginalIndicator_mem_ext j (c j))
              (local_coordinate_L2_close hunif j (hθ' j) (hc' j) hδ
                (by rw [abs_sub_comm]; exact (hcj j).trans_lt hwδ))) (abs_nonneg _)
        _ = (∑ j, |DC θ (Pi.single j 1)|) * x' := by rw [Finset.sum_mul]
        _ ≤ A * x' := mul_le_mul_of_nonneg_right (hsumA θ hθ) hx'.le
    have hT4 : ∑ j, |DC θ (Pi.single j 1)| * s⁻¹ ≤ x / 8 := by
      have hκA : A * κ ≤ x / 8 := by
        calc A * κ ≤ A * (x / (8 * A)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA0.le
          _ = x / 8 := by field_simp
      calc ∑ j, |DC θ (Pi.single j 1)| * s⁻¹ = (∑ j, |DC θ (Pi.single j 1)|) * s⁻¹ := by
            rw [Finset.sum_mul]
        _ ≤ A * κ := mul_le_mul (hsumA θ hθ) hn3.le (by positivity) hA0.le
        _ ≤ x / 8 := hκA
    have hR := abs_copulaOrthant_remainder_le hunif hC₀ DC hn0 hy hties hθcube
    have hAx' : A * x' = x / 4 := by rw [hx'def]; field_simp
    have hx'le : x' ≤ A * x' := le_mul_of_one_le_left hx'.le hA1
    have hfin : |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf y (y k)) - C₀ θ) - empProc Q (orthantCopulaInfluence DC θ) y| < x := by
      refine lt_of_le_of_lt hR ?_
      linarith
    exact absurd hxθ (not_lt.2 hfin.le)
  calc μ _ ≤ μ (B ∪ E1 ∪ E2) := measure_mono hsub
    _ ≤ μ B + μ E1 + μ E2 := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + η / 2 + η / 2 := by
        rw [hB]
        exact add_le_add (add_le_add le_rfl hn1) hn2
    _ = η := by rw [zero_add, ENNReal.add_halves]



/-- The ORIGINAL rank field has a uniform influence expansion on a strict-interior
rectangle under OPEN-cube C1, for iid observations on any measurable sample space.
All localization and no-tie events are derived. This implements the interior remark of
van der Vaart and Wellner (2023), §3.13.4.3, p. 582 in arbitrary finite dimension. -/
theorem tendsto_measure_rank_remainder_of_uniform [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ι → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {x | x j ≤ t} = t)
    (a b : ι → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ openCube,
      HasFDerivAt (fun θ => (μ.map (Y 0)).real (Iic θ)) (DC θ) θ)
    (hDC : ContinuousOn DC openCube) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Icc a b,
      x < |rankValue (μ.map (Y 0)) (fun i : Fin n => Y i ω) θ -
        empProc (μ.map (Y 0)) (orthantCopulaInfluence DC θ)
          (fun i : Fin n => Y i ω)|}) atTop (𝓝 0) := by
  simpa only [rankValue] using local_rank_remainder hY hind hid hunif a b ha hb
    (C₀ := fun θ => (μ.map (Y 0)).real (Iic θ)) (fun _ _ => rfl) hd hDC hx

end InteriorRankRemainder

/-- The ORIGINAL rank profile converges on the canonical sample to the derived
tight Borel Gaussian law, with every finite normal law and actual influence covariance.
This is the strict-interior assertion of van der Vaart and Wellner (2023), p. 582,
explicitly generalized to arbitrary finite coordinate types. -/
theorem exists_weakConv_rankProfile_canonical (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hd : ∀ u ∈ openCube, HasFDerivAt (fun u => Q.real (Iic u)) (D u) u)
    (hD : ContinuousOn D openCube) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
        (fun s t => cov[orthantCopulaInfluence D s, orthantCopulaInfluence D t; Q]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l =>
          cov[orthantCopulaInfluence D (c j), orthantCopulaInfluence D (c l); Q])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => rankProfile Q (Icc a b) (fun i : Fin n => canonSample i ω)) atTop ν := by
  obtain ⟨ν, G, hν, htν, hGP, hmarg, hGauss, hUnique, hG, hwG⟩ :=
    exists_interiorInfluenceGaussianLaw Q D a b ha hb hD
  refine ⟨ν, hν, htν, hGP, hmarg, hGauss, hUnique, ?_⟩
  refine hwG.of_distTendstoOuterProb fun ε hε => ?_
  have hunif' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((canonLaw Q).map (canonSample 0)).real {x | x j ≤ t} = t := by
    simpa only [map_canonSample] using hunif
  have hd' : ∀ u ∈ openCube,
      HasFDerivAt (fun u => ((canonLaw Q).map (canonSample 0)).real (Iic u)) (D u) u := by
    simpa only [map_canonSample] using hd
  have hrem := tendsto_measure_rank_remainder_of_uniform (μ := canonLaw Q)
    (Y := canonSample) measurable_canonSample (iIndepFun_canonSample Q)
    (identDistrib_canonSample Q) hunif' a b ha hb hd' hD hε
  rw [map_canonSample] at hrem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  apply absurd hω
  change ¬ ε < dist (G n ω)
    (rankProfile Q (Icc a b) (fun i : Fin n => canonSample i ω))
  apply not_lt.mpr
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le hε.le
  intro u
  have hu := hnot u u.2
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  rw [hG, rankProfile_apply, abs_sub_comm]
  exact hu

omit [DecidableEq ι] in
private theorem weakConv_rankProfile_from_canonical (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q] (K : Set (ι → ℝ)) {ν : Measure (LInf K)}
    (hw : WeakConv (fun _ : ℕ => canonLaw Q)
      (fun n ω => rankProfile Q K (fun i : Fin n => canonSample i ω)) atTop ν)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ι → ℝ) (hY : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y μ) (hlaw : ∀ n, μ.map (Y n) = Q) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => rankProfile Q K (fun i : Fin n => Y i ω)) atTop ν := by
  have hmY : ∀ n, Measurable (fun ω => rankProfile Q K (fun i : Fin n => Y i ω)) :=
    fun n => measurable_rankProfile Q K (fun i : Fin n => Y i) (fun i => hY i)
  have hmC : ∀ n, Measurable
      (fun ω => rankProfile Q K (fun i : Fin n => canonSample i ω)) :=
    fun n => measurable_rankProfile Q K (fun i : Fin n => canonSample i)
      (fun i => measurable_canonSample i)
  have hmap : ∀ n, μ.map (fun ω => rankProfile Q K (fun i : Fin n => Y i ω)) =
      (canonLaw Q).map
        (fun ω => rankProfile Q K (fun i : Fin n => canonSample i ω)) := by
    intro n
    let f : (Fin n → ι → ℝ) → LInf K := fun y => rankProfile Q K y
    have hfm : Measurable f := measurable_rankProfile Q K
      (fun i : Fin n => fun y : Fin n → ι → ℝ => y i) (fun i => measurable_pi_apply i)
    have hsampleY : Measurable (fun ω (i : Fin n) => Y i ω) :=
      measurable_pi_iff.mpr fun i => hY i
    have hsampleC : Measurable (fun (ω : ℕ → ι → ℝ) (i : Fin n) =>
        canonSample (𝒳 := ι → ℝ) i ω) :=
      measurable_pi_iff.mpr fun i => measurable_canonSample (𝒳 := ι → ℝ) i
    change μ.map (f ∘ fun ω (i : Fin n) => Y i ω) =
      (canonLaw Q).map (f ∘ fun ω (i : Fin n) => canonSample i ω)
    rw [← Measure.map_map hfm hsampleY, ← Measure.map_map hfm hsampleC,
      map_sample_eq_pi hY hind hlaw,
      map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample Q)
        (fun i => map_canonSample Q i)]
  intro f
  have heq : ∀ n, outerExp μ
      (fun ω => f (rankProfile Q K (fun i : Fin n => Y i ω))) =
      outerExp (canonLaw Q)
        (fun ω => f (rankProfile Q K (fun i : Fin n => canonSample i ω))) := by
    intro n
    rw [outerExp_eq_integral (isBoundedMap_comp f _)
        (f.continuous.measurable.comp (hmY n)),
      outerExp_eq_integral (isBoundedMap_comp f _)
        (f.continuous.measurable.comp (hmC n)),
      ← integral_map (hmY n).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (hmC n).aemeasurable f.continuous.aestronglyMeasurable,
      hmap n]
  simpa only [heq] using hw f

/-- The ORIGINAL rank process on any measurable iid sample space converges on the
strict-interior rectangle to its derived tight Borel Gaussian influence law. The actual
CDF has a continuous Frechet derivative only on the coordinatewise OPEN cube. Whole
profile measurability, every finite Gaussian law and uniqueness are conclusions. This
generalizes the interior remark of van der Vaart and Wellner (2023), p. 582 to finite
coordinate types; it assumes neither coordinate independence nor boundary regularity. -/
theorem exists_weakConv_rankProfile_of_uniform (Q : Measure (ι → ℝ))
    [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {x | x j ≤ t} = t)
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hd : ∀ u ∈ openCube, HasFDerivAt (fun u => Q.real (Iic u)) (D u) u)
    (hD : ContinuousOn D openCube)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ι → ℝ) (hY : ∀ n, Measurable (Y n))
    (hind : iIndepFun Y μ) (hlaw : ∀ n, μ.map (Y n) = Q) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
        (fun s t => cov[orthantCopulaInfluence D s, orthantCopulaInfluence D t; Q]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l =>
          cov[orthantCopulaInfluence D (c j), orthantCopulaInfluence D (c l); Q])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n, Measurable (fun ω => rankProfile Q (Icc a b) (fun i : Fin n => Y i ω))) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => rankProfile Q (Icc a b) (fun i : Fin n => Y i ω)) atTop ν := by
  obtain ⟨ν, hν, ht, hGP, hmarg, hGauss, hUnique, hw⟩ :=
    exists_weakConv_rankProfile_canonical Q hunif D a b ha hb hd hD
  exact ⟨ν, hν, ht, hGP, hmarg, hGauss, hUnique,
    fun n => measurable_rankProfile Q (Icc a b) (fun i : Fin n => Y i) (fun i => hY i),
    weakConv_rankProfile_from_canonical Q (Icc a b) hw μ Y hY hind hlaw⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The actual vector probability integral transform has uniform coordinate
marginals when the original marginal CDFs are continuous, as used in van der Vaart and
Wellner (2023), §3.13.4.3, pp. 582–583. No global strict increase is required. -/
theorem pitLaw_uniform_marginals (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hF : ∀ j, Continuous (cdf (P.map fun x => x j))) :
    ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (P.map (margCdf P)).real {u | u j ≤ t} = t := by
  have hcont : ∀ j, Continuous fun t : ℝ =>
      (P.map (id : (ι → ℝ) → ι → ℝ)).real {x | x j ≤ t} := by
    intro j
    have he : (fun t : ℝ => (P.map (id : (ι → ℝ) → ι → ℝ)).real {x | x j ≤ t}) =
        cdf (P.map fun x => x j) := by
      funext t
      rw [Measure.map_id, cdf_eq_real,
        map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic]
      rfl
    rw [he]
    exact hF j
  intro j t ht
  have h := measureReal_margCdf_coord_le (μ := P)
    (Z := (id : (ι → ℝ) → ι → ℝ)) measurable_id hcont j ht
  simpa only [Measure.map_id, id_eq] using h

-- ONE common full event for ALL n and ALL index points, not an uncountable
-- intersection of unrelated AE versions and not global strict monotonicity.
omit [DecidableEq ι] in
private theorem ae_forall_original_PIT_rankProfile_eq (P : Measure (ι → ℝ))
    [IsProbabilityMeasure P]
    (hF : ∀ j, Continuous (cdf (P.map fun x => x j)))
    (K : Set (ι → ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = P) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      rankProfile (P.map (margCdf P)) K (fun i : Fin n => X i ω) =
      rankProfile (P.map (margCdf P)) K (fun i : Fin n => margCdf P (X i ω)) := by
  let Q := P.map (margCdf P)
  let Y : ℕ → Ω → ι → ℝ := fun i ω => margCdf P (X i ω)
  have hm := measurable_margCdf P
  have hY : ∀ i, Measurable (Y i) := fun i => hm.comp (hX i)
  have hindY : iIndepFun Y μ := hind.comp (fun _ => margCdf P) fun _ => hm
  have hlawY : ∀ i, μ.map (Y i) = Q := by
    intro i
    change μ.map (margCdf P ∘ X i) = Q
    rw [← Measure.map_map hm (hX i), hlaw i]
  have hidY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hlawY, hlawY]⟩
  have hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (μ.map (Y 0)).real {u | u j ≤ t} = t := by
    simpa only [hlawY] using pitLaw_uniform_marginals P hF
  let N : Set Ω :=
    (⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j}) ∪
      ⋃ i, ⋃ j, {ω | Y i ω j ∉ Ioc (0 : ℝ) 1}
  have hN : μ N = 0 := local_sample_bad_null hY hindY hidY hunif
  apply (measure_eq_zero_iff_ae_notMem.mp hN).mono
  intro ω hω n
  have hties : ∀ j (k k' : Fin n),
      margCdf P (X k ω) j = margCdf P (X k' ω) j → k = k' := by
    intro j k k' h
    by_contra hne
    have hne' : (k : ℕ) ≠ k' := fun he => hne (Fin.ext he)
    exact hω (Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨k',
      mem_iUnion.mpr ⟨hne', mem_iUnion.mpr ⟨j, h⟩⟩⟩⟩))
  have hrank : ∀ k : Fin n,
      margEmpCdf (fun i => margCdf P (X i ω)) (margCdf P (X k ω)) =
        margEmpCdf (fun i : Fin n => X i ω) (X k ω) :=
    local_original_PIT_rank_eq P (fun i : Fin n => X i ω) hties
  apply lp.ext
  funext u
  rw [rankProfile_apply, rankProfile_apply]
  simp only [rankValue, hrank]

private theorem pit_uniform_rank_law
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hF : ∀ j, Continuous (cdf (P.map fun x => x j)))
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hd : ∀ u ∈ openCube,
      HasFDerivAt (fun u => (P.map (margCdf P)).real (Iic u)) (D u) u)
    (hD : ContinuousOn D openCube)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = P) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
        (fun s t => cov[orthantCopulaInfluence D s ,
          orthantCopulaInfluence D t ; P.map (margCdf P)]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l =>
          cov[orthantCopulaInfluence D (c j) ,
            orthantCopulaInfluence D (c l) ; P.map (margCdf P)])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n, Measurable (fun ω =>
        rankProfile (P.map (margCdf P)) (Icc a b) (fun i : Fin n => margCdf P (X i ω)))) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => rankProfile (P.map (margCdf P)) (Icc a b)
          (fun i : Fin n => margCdf P (X i ω))) atTop ν := by
  let Q := P.map (margCdf P)
  let Y : ℕ → Ω → ι → ℝ := fun i ω => margCdf P (X i ω)
  have hm := measurable_margCdf P
  have hY : ∀ i, Measurable (Y i) := fun i => hm.comp (hX i)
  have hindY : iIndepFun Y μ := hind.comp (fun _ => margCdf P) fun _ => hm
  have hlawY : ∀ i, μ.map (Y i) = Q := by
    intro i
    change μ.map (margCdf P ∘ X i) = Q
    rw [← Measure.map_map hm (hX i), hlaw i]
  exact exists_weakConv_rankProfile_of_uniform Q (pitLaw_uniform_marginals P hF)
    D a b ha hb hd hD μ Y hY hindY hlawY


private theorem pit_gaussian_kernel_transport {T : Type*} {ν : Measure (LInf T)}
    {Γ Γ' : T → T → ℝ} (heq : Γ = Γ')
    (hGP : IsCenteredGaussianProcess (fun t (z : LInf T) => z t) Γ ν)
    (hmarg : ∀ k (c : Fin k → T), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => Γ (c j) (c l))) :
    IsCenteredGaussianProcess (fun t (z : LInf T) => z t) Γ' ν ∧
      ∀ k (c : Fin k → T), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => Γ' (c j) (c l)) := by
  cases heq
  exact ⟨hGP, hmarg⟩

private theorem pit_covariance_kernel_eq (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ) :
    (fun s t : Icc a b =>
      cov[orthantCopulaInfluence D s, orthantCopulaInfluence D t; P.map (margCdf P)]) =
    (fun s t : Icc a b =>
      cov[fun x => orthantCopulaInfluence D s (margCdf P x),
        fun x => orthantCopulaInfluence D t (margCdf P x); P]) := by
  funext s t
  exact covariance_map (measurable_orthantCopulaInfluence D s).aestronglyMeasurable
    (measurable_orthantCopulaInfluence D t).aestronglyMeasurable
    (measurable_margCdf P).aemeasurable

omit [DecidableEq ι] in
private theorem pit_weak_rank_transfer (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hF : ∀ j, Continuous (cdf (P.map fun x => x j))) (K : Set (ι → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = P)
    {ν : Measure (LInf K)}
    (hwY : WeakConv (fun _ : ℕ => μ)
      (fun n ω => rankProfile (P.map (margCdf P)) K
        (fun i : Fin n => margCdf P (X i ω))) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => rankProfile (P.map (margCdf P)) K (fun i : Fin n => X i ω)) atTop ν := by
  let Q := P.map (margCdf P)
  let Y : ℕ → Ω → ι → ℝ := fun i ω => margCdf P (X i ω)
  have hmX : ∀ n, Measurable (fun ω =>
      rankProfile Q K (fun i : Fin n => X i ω)) := fun n =>
    measurable_rankProfile Q K (fun i : Fin n => X i) (fun i => hX i)
  have hmeasY : ∀ n, Measurable (fun ω =>
      rankProfile Q K (fun i : Fin n => Y i ω)) := fun n =>
    measurable_rankProfile Q K (fun i : Fin n => Y i)
      (fun i => (measurable_margCdf P).comp (hX i))
  have hae : ∀ n, (fun ω => rankProfile Q K (fun i : Fin n => X i ω)) =ᵐ[μ]
      (fun ω => rankProfile Q K (fun i : Fin n => Y i ω)) := fun n =>
    (ae_forall_original_PIT_rankProfile_eq P hF K μ X hX hind hlaw).mono (fun _ h => h n)
  intro f
  have heq : ∀ n, outerExp μ
      (fun ω => f (rankProfile Q K (fun i : Fin n => X i ω))) =
      outerExp μ (fun ω => f (rankProfile Q K (fun i : Fin n => Y i ω))) := by
    intro n
    rw [outerExp_eq_integral (isBoundedMap_comp f _)
        (f.continuous.measurable.comp (hmX n)),
      outerExp_eq_integral (isBoundedMap_comp f _)
        (f.continuous.measurable.comp (hmeasY n))]
    exact integral_congr_ae ((hae n).mono fun _ h => congrArg f h)
  exact Filter.Tendsto.congr'
    (Filter.Eventually.of_forall fun n => (heq n).symm) (hwY f)

/-- The ORIGINAL rank profile on any measurable iid sample space, with actual
continuous marginal CDFs, converges on a strict-interior rectangle. Its actual PIT law
defines the centering copula, the covariance is that of the SAME composed influence
functions under the original law, and every finite Gaussian law is derived. This is
the original-data interpretation of van der Vaart and Wellner (2023), p. 582. -/
theorem exists_weakConv_rankProfile_of_continuous_marginals
    (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    (hF : ∀ j, Continuous (cdf (P.map fun x => x j)))
    (D : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j < 1)
    (hd : ∀ u ∈ openCube,
      HasFDerivAt (fun u => (P.map (margCdf P)).real (Iic u)) (D u) u)
    (hD : ContinuousOn D openCube)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = P) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf (Icc a b)) => z u)
        (fun s t => cov[fun x => orthantCopulaInfluence D s (margCdf P x),
          fun x => orthantCopulaInfluence D t (margCdf P x); P]) ν ∧
      (∀ k (c : Fin k → Icc a b), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l =>
          cov[fun x => orthantCopulaInfluence D (c j) (margCdf P x),
            fun x => orthantCopulaInfluence D (c l) (margCdf P x); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (Icc a b)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf (Icc a b)), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → Icc a b), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n, Measurable (fun ω =>
        rankProfile (P.map (margCdf P)) (Icc a b) (fun i : Fin n => X i ω))) ∧
      WeakConv (fun _ : ℕ => μ)
        (fun n ω => rankProfile (P.map (margCdf P)) (Icc a b)
          (fun i : Fin n => X i ω)) atTop ν := by
  obtain ⟨ν, hν, htν, hGP, hmarg, hGauss, hUnique, _hmeasY, hwY⟩ :=
    pit_uniform_rank_law P hF D a b ha hb hd hD μ X hX hind hlaw
  obtain ⟨hGP', hmarg'⟩ := pit_gaussian_kernel_transport
    (pit_covariance_kernel_eq P D a b) hGP hmarg
  exact ⟨ν, hν, htν, hGP', hmarg', hGauss, hUnique,
    fun n => measurable_rankProfile (P.map (margCdf P)) (Icc a b)
      (fun i : Fin n => X i) (fun i => hX i),
    pit_weak_rank_transfer P hF (Icc a b) μ X hX hind hlaw hwY⟩


/-! ### Actual coupled Gaussian probability model -/

namespace GaussianModel

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open EmpiricalProcess.GaussianIsoperimetry
open scoped ENNReal NNReal

local notation "Φ" => cdf (gaussianReal 0 1)
local notation "φ" => gaussianPDFReal 0 1
local notation "Pair" => ℝ × ℝ

/-- The actual coupled bivariate Gaussian density law relative to explicit product
Lebesgue measure. This realizes the Gaussian model discussed by van der Vaart and Wellner
(2023), §3.13.4.3, p. 582; probability and both marginals are derived below. -/
noncomputable def pairLaw (ρ : ℝ) : Measure Pair :=
  ((volume : Measure ℝ).prod volume).withDensity
    (fun p ↦ ENNReal.ofReal (bivNormalDensity ρ p))

/-- The actual conditional VARIANCE parameter is nonzero when the correlation is
strictly between minus one and one. This supports the Gaussian copula model of p. 582. -/
theorem condVar_ne_zero {ρ : ℝ} (hρ : |ρ| < 1) : bivNormalCondVar ρ ≠ 0 := by
  have hs : ρ ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hv : 0 < 1 - ρ ^ 2 := sub_pos.2 hs
  simp only [bivNormalCondVar, ne_eq, Real.toNNReal_eq_zero, not_le]
  exact hv

/-- Pointwise nonnegativity of the actual Gaussian density used for the copula
example of van der Vaart and Wellner (2023), p. 582. -/
theorem density_nonneg (ρ : ℝ) (p : Pair) : 0 ≤ bivNormalDensity ρ p := by
  unfold bivNormalDensity
  positivity

/-- Strict positivity of the actual nondegenerate coupled Gaussian density; no
positive-probability input is supplied for the copula example of p. 582. -/
theorem density_pos {ρ : ℝ} (hρ : |ρ| < 1) (p : Pair) : 0 < bivNormalDensity ρ p := by
  have hs : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have hv : 0 < 1 - ρ ^ 2 := sub_pos.2 hs
  unfold bivNormalDensity
  exact mul_pos (inv_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.2 hv))) (Real.exp_pos _)

/-- The actual conditional density integrates to the standard-normal density.
This proper slice identity constructs the coupled Gaussian model of p. 582. -/
theorem integral_density_slice {ρ : ℝ} (hρ : |ρ| < 1) (z : ℝ) :
    (∫ w : ℝ, bivNormalDensity ρ (z, w)) = φ z := by
  simp_rw [bivNormalDensity_eq_mul hρ]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (condVar_ne_zero hρ), mul_one]

/-- Proper total normalization of the actual coupled Gaussian density for the
copula example of van der Vaart and Wellner (2023), p. 582. -/
theorem integral_density_eq_one {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ p : Pair, bivNormalDensity ρ p ∂(volume : Measure ℝ).prod volume) = 1 := by
  rw [integral_prod _ (integrable_bivNormalDensity hρ)]
  simp_rw [integral_density_slice hρ]
  exact integral_gaussianPDFReal_eq_one 0 (by norm_num : (1 : ℝ≥0) ≠ 0)

-- Proper integrability precedes the real-integral interpretation of actual mass.
/-- Actual model mass as the proper density integral on the explicit pair-product
reference measure, used for the Gaussian copula example of p. 582. -/
theorem pairLaw_apply {ρ : ℝ} (hρ : |ρ| < 1) (s : Set Pair) :
    pairLaw ρ s =
      ENNReal.ofReal (∫ p in s, bivNormalDensity ρ p ∂(volume : Measure ℝ).prod volume) := by
  unfold pairLaw
  rw [withDensity_apply' _ s]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_bivNormalDensity hρ).restrict
    (ae_of_all _ fun p ↦ density_nonneg ρ p)).symm

/-- The constructed density law is genuinely a probability; normalization is a
conclusion, not an input to the Gaussian copula example of p. 582. -/
theorem pairLaw_isProbability {ρ : ℝ} (hρ : |ρ| < 1) : IsProbabilityMeasure (pairLaw ρ) := by
  apply isProbabilityMeasure_iff.2
  rw [pairLaw_apply hρ, setIntegral_univ, integral_density_eq_one hρ, ENNReal.ofReal_one]

/-- The FIRST actual marginal law of the constructed coupled Gaussian probability
is standard normal, as required for its copula model on p. 582. -/
theorem pairLaw_fst {ρ : ℝ} (hρ : |ρ| < 1) :
    (pairLaw ρ).map Prod.fst = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [hpre, pairLaw_apply hρ,
    setIntegral_prod _ (integrable_bivNormalDensity hρ).integrableOn]
  have hi : (fun z : ℝ ↦ ∫ w in (univ : Set ℝ), bivNormalDensity ρ (z, w)) = φ := by
    funext z
    simpa only [setIntegral_univ] using integral_density_slice hρ z
  rw [hi]
  exact (gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0) s).symm

/-- The SECOND actual marginal law of the SAME constructed coupled Gaussian
probability is standard normal; coordinate independence is not asserted (p. 582). -/
theorem pairLaw_snd {ρ : ℝ} (hρ : |ρ| < 1) :
    (pairLaw ρ).map Prod.snd = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  have hpre : Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s := by ext p; simp
  have hswap :
      (∫ p in (univ : Set ℝ) ×ˢ s, bivNormalDensity ρ p ∂(volume : Measure ℝ).prod volume) =
        ∫ p in s ×ˢ (univ : Set ℝ), bivNormalDensity ρ p ∂(volume : Measure ℝ).prod volume := by
    simpa only [bivNormalDensity_swap] using
      (setIntegral_prod_swap s (univ : Set ℝ) (bivNormalDensity ρ))
  rw [hpre, pairLaw_apply hρ, hswap, ← pairLaw_apply hρ]
  have hfst := congrArg (fun μ : Measure ℝ ↦ μ s) (pairLaw_fst hρ)
  rw [Measure.map_apply measurable_fst hs] at hfst
  have hpre' : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [hpre'] at hfst
  exact hfst

/-- The constructed actual probability has the analytic bivariate Gaussian CDF
on every lower rectangle. This identifies the data law for the copula example of p. 582. -/
theorem pairLaw_real_rectangle {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    (pairLaw ρ).real (Iic x ×ˢ Iic y) = bivNormalCdf ρ x y := by
  have hnonneg : 0 ≤ ∫ p in Iic x ×ˢ Iic y,
      bivNormalDensity ρ p ∂(volume : Measure ℝ).prod volume :=
    setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Iic)
      (fun p _ ↦ density_nonneg ρ p)
  rw [Measure.real, pairLaw_apply hρ, ENNReal.toReal_ofReal hnonneg]
  unfold bivNormalCdf
  rw [Measure.volume_eq_prod]

/-- Positive product volume gives positive ACTUAL model mass through the
strictly positive proper density, used for nondegeneracy of the copula example of p. 582. -/
theorem pairLaw_pos_of_volume_pos {ρ : ℝ} (hρ : |ρ| < 1) {s : Set Pair}
    (hs : 0 < ((volume : Measure ℝ).prod volume) s) : 0 < pairLaw ρ s := by
  apply pos_iff_ne_zero.2
  intro hz
  have hm : Measurable (fun p : Pair ↦ ENNReal.ofReal (bivNormalDensity ρ p)) :=
    continuous_bivNormalDensity.measurable.ennreal_ofReal
  have hn := (withDensity_apply_eq_zero hm).1 hz
  have hsupport : {p : Pair | ENNReal.ofReal (bivNormalDensity ρ p) ≠ 0} = univ := by
    ext p
    change (ENNReal.ofReal (bivNormalDensity ρ p) ≠ 0) ↔ True
    exact iff_true_intro (ENNReal.ofReal_pos.2 (density_pos hρ p)).ne'
  have hb : ((volume : Measure ℝ).prod volume) s = 0 := by
    simpa only [hsupport, univ_inter] using hn
  exact hs.ne' hb

-- Actual probability pushforwards, without identifying pair and Pi reference volumes.
/-- The explicit pair-to-Fin2 vector map for the Gaussian copula data of p. 582.
It transports the law, rather than identifying distinct reference-volume conventions. -/
def pairToPi (p : Pair) : Fin 2 → ℝ := ![p.1, p.2]
/-- The actual coordinatewise standard-normal CDF map from paired data to the
copula vector, as in the probability-integral-transform interpretation of p. 582. -/
noncomputable def pitPairToPi (p : Pair) : Fin 2 → ℝ := ![Φ p.1, Φ p.2]
/-- The actual raw Gaussian vector probability as an explicit pair-law pushforward
for the original-rank construction of van der Vaart and Wellner (2023), p. 582. -/
noncomputable def rawVectorLaw (ρ : ℝ) : Measure (Fin 2 → ℝ) := (pairLaw ρ).map pairToPi
/-- The actual copula vector law obtained by applying BOTH true marginal CDFs
to the SAME coupled Gaussian pair. It is the rank-process centering law of p. 582. -/
noncomputable def copulaVectorLaw (ρ : ℝ) : Measure (Fin 2 → ℝ) :=
  (pairLaw ρ).map pitPairToPi

/-- Measurability of the explicit finite-dimensional raw-data transport for the
Gaussian copula construction of p. 582. -/
theorem measurable_pairToPi : Measurable pairToPi := by
  apply Measurable.of_eval
  intro j
  fin_cases j
  · simpa [pairToPi] using measurable_fst
  · simpa [pairToPi] using measurable_snd

/-- Measurability of the actual finite-dimensional PIT transport for the Gaussian
copula construction of van der Vaart and Wellner (2023), p. 582. -/
theorem measurable_pitPairToPi : Measurable pitPairToPi := by
  apply Measurable.of_eval
  intro j
  fin_cases j
  · simpa [pitPairToPi, Function.comp_def] using
      continuous_cdf_stdGaussian.measurable.comp measurable_fst
  · simpa [pitPairToPi, Function.comp_def] using
      continuous_cdf_stdGaussian.measurable.comp measurable_snd


local notation "Vec" => Fin 2 → ℝ

open MeasureTheory ProbabilityTheory Set Filter Topology
open EmpiricalProcess.GaussianIsoperimetry
open ContinuousLinearMap
open scoped ENNReal


/-- The joint derivative candidate of the Gaussian copula on the open pair square,
built from its actual section derivatives for the model on p. 582. -/
noncomputable def normalDPair (ρ : ℝ) (z : Pair) : Pair →L[ℝ] ℝ :=
  (toSpanSingleton ℝ (normalPartial ρ z)).coprod
    (toSpanSingleton ℝ (normalPartial ρ z.swap))

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem continuousAt_normalCoefficients {ρ : ℝ} (hρ : |ρ| < 1) {z : Pair}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun p : Pair ↦ toSpanSingleton ℝ (normalPartial ρ p)) z ∧
      ContinuousAt (fun p : Pair ↦ toSpanSingleton ℝ (normalPartial ρ p.swap)) z := by
  have hp : ContinuousAt (normalPartial ρ) z :=
    continuousAt_normalPartial hρ ⟨hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hps : ContinuousAt (fun p : Pair ↦ normalPartial ρ p.swap) z :=
    (continuousAt_normalPartial hρ ⟨hz.2, ⟨hz.1.1.le, hz.1.2.le⟩⟩).comp
      continuous_swap.continuousAt
  have hEq (a : ℝ) : toSpanSingleton ℝ a = a • (ContinuousLinearMap.id ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro r
    rw [toSpanSingleton_apply]
    change r * a = a * r
    exact mul_comm r a
  constructor
  · have ht : ContinuousAt
        (fun p : Pair ↦ normalPartial ρ p • (ContinuousLinearMap.id ℝ ℝ)) z :=
      hp.smul continuousAt_const
    simpa only [hEq] using ht
  · have ht : ContinuousAt
        (fun p : Pair ↦ normalPartial ρ p.swap • (ContinuousLinearMap.id ℝ ℝ)) z :=
      hps.smul continuousAt_const
    simpa only [hEq] using ht

/-- The actual public Gaussian section derivatives give the JOINT Frechet derivative
on the OPEN pair square, as required by the interior remark on p. 582. -/
theorem hasFDerivAt_normalCopula_open_pair {ρ : ℝ} (hρ : |ρ| < 1) {z : Pair}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    HasFDerivAt (normalCopula ρ) (normalDPair ρ z) z := by
  have hU : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 z :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun x y ↦ toSpanSingleton ℝ (normalPartial ρ (x, y))
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun x y ↦ toSpanSingleton ℝ (normalPartial ρ (y, x))
  have d₁ : ∀ᶠ p : Pair in 𝓝 z,
      HasFDerivAt (fun x ↦ normalCopula ρ (x, p.2)) (f₁ p.1 p.2) p.1 := by
    filter_upwards [hU] with p hp
    change p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 at hp
    simpa only [f₁] using!
      (hasDerivAt_normalCopula_fst hρ hp.1 p.2).hasFDerivAt
  have d₂ : ∀ᶠ p : Pair in 𝓝 z,
      HasFDerivAt (fun y ↦ normalCopula ρ (p.1, y)) (f₂ p.1 p.2) p.2 := by
    filter_upwards [hU] with p hp
    change p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 at hp
    simpa only [f₂] using!
      (hasDerivAt_normalCopula_snd hρ p.1 hp.2).hasFDerivAt
  obtain ⟨c₁, c₂⟩ := continuousAt_normalCoefficients hρ hz
  have e₁ : (fun p : Pair ↦ f₁ p.1 p.2) =
      (fun p : Pair ↦ toSpanSingleton ℝ (normalPartial ρ p)) := by
    funext p
    rcases p with ⟨x, y⟩
    rfl
  have e₂ : (fun p : Pair ↦ f₂ p.1 p.2) =
      (fun p : Pair ↦ toSpanSingleton ℝ (normalPartial ρ p.swap)) := by
    funext p
    rcases p with ⟨x, y⟩
    rfl
  have cf₁ : ContinuousAt (fun p : Pair ↦ f₁ p.1 p.2) z := by rw [e₁]; exact c₁
  have cf₂ : ContinuousAt (fun p : Pair ↦ f₂ p.1 p.2) z := by rw [e₂]; exact c₂
  have hd := hasStrictFDerivAt_uncurry_coprod (u := z)
    (f := fun x y ↦ normalCopula ρ (x, y)) (f₁ := f₁) (f₂ := f₂) d₁ d₂ cf₁ cf₂
  have hres : HasFDerivAt (fun p : Pair ↦ normalCopula ρ (p.1, p.2))
      ((f₁ z.1 z.2).coprod (f₂ z.1 z.2)) z := by
    simpa only [] using! hd.hasFDerivAt
  have hfun : (fun p : Pair ↦ normalCopula ρ (p.1, p.2)) = normalCopula ρ := by
    funext p
    rcases p with ⟨x, y⟩
    rfl
  have hderiv : (f₁ z.1 z.2).coprod (f₂ z.1 z.2) = normalDPair ρ z := by
    rcases z with ⟨x, y⟩
    rfl
  rw [hfun, hderiv] at hres
  exact hres

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem continuousOn_normalDPair {ρ : ℝ} (hρ : |ρ| < 1) :
    ContinuousOn (normalDPair ρ) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro z hz
  obtain ⟨c₁, c₂⟩ := continuousAt_normalCoefficients hρ hz
  exact (c₁.continuousLinearMapCoprod c₂).continuousWithinAt

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def piToPair : Vec →L[ℝ] Pair where
  toFun := fun u ↦ (u 0, u 1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  cont := (continuous_apply 0).prodMk (continuous_apply 1)

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def normalCopulaPi (ρ : ℝ) (u : Vec) : ℝ := normalCopula ρ (piToPair u)
/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def normalDPi (ρ : ℝ) (u : Vec) : Vec →L[ℝ] ℝ :=
  (normalDPair ρ (piToPair u)).comp piToPair

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem hasFDerivAt_normalCopulaPi_open {ρ : ℝ} (hρ : |ρ| < 1) {u : Vec}
    (hu : ∀ j : Fin 2, 0 < u j ∧ u j < 1) :
    HasFDerivAt (normalCopulaPi ρ) (normalDPi ρ u) u := by
  have hp : piToPair u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    change (0 < u 0 ∧ u 0 < 1) ∧ (0 < u 1 ∧ u 1 < 1)
    exact ⟨hu 0, hu 1⟩
  exact (hasFDerivAt_normalCopula_open_pair (z := piToPair u) hρ hp).comp u
    piToPair.hasFDerivAt

/-- The transported Gaussian derivative is continuous on the coordinatewise OPEN
cube, with no closed-cube or global regularity premise (p. 582). -/
theorem continuousOn_normalDPi {ρ : ℝ} (hρ : |ρ| < 1) :
    ContinuousOn (normalDPi ρ) {u : Vec | ∀ j, 0 < u j ∧ u j < 1} := by
  intro u hu
  have hp : piToPair u ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := ⟨hu 0, hu 1⟩
  have hc : ContinuousAt (normalDPair ρ) (piToPair u) :=
    (continuousOn_normalDPair hρ).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  have ht := hc.comp piToPair.continuous.continuousAt
  exact (ht.clm_comp continuousAt_const).continuousWithinAt

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem normalPartial_center (ρ : ℝ) : normalPartial ρ (1 / 2, 1 / 2) = 1 / 2 := by
  have hq : stdGaussianQuantile (1 / 2) = 0 := by
    have h := stdGaussianQuantile_cdf 0
    rw [cdf_stdGaussian_zero] at h
    norm_num at h
    exact h
  norm_num [normalPartial, hq, cdf_stdGaussian_zero]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem normalDPi_center_basis (ρ : ℝ) (j : Fin 2) :
    normalDPi ρ (fun _ ↦ 1 / 2) (Pi.single j 1) = 1 / 2 := by
  fin_cases j <;>
    norm_num [normalDPi, normalDPair, piToPair, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, toSpanSingleton_apply, normalPartial_center]


/-- The exact closed-square/strip-agreement nonextension predicate for correlation
one half. Its partials remain bounded; no unbounded-derivative claim is made (p. 582). -/
theorem normalPartial_half_nonextension :
    ¬∃ g : Pair → ℝ, ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) ∧
      EqOn g (normalPartial (1 / 2)) (Ioo 0 1 ×ˢ Icc 0 1) :=
  not_exists_continuousOn_normalPartial (by norm_num) (by norm_num)

open MeasureTheory ProbabilityTheory Set Filter Topology
open EmpiricalProcess.GaussianIsoperimetry
open scoped ENNReal


/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def coordinatePhi (u : Vec) : Vec := fun j ↦ Φ (u j)

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem measurable_coordinatePhi : Measurable coordinatePhi := by
  apply Measurable.of_eval
  intro j
  exact continuous_cdf_stdGaussian.measurable.comp (measurable_pi_apply j)

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem rawVectorLaw_marginal {ρ : ℝ} (hρ : |ρ| < 1) (j : Fin 2) :
    (rawVectorLaw ρ).map (fun u : Vec ↦ u j) = gaussianReal 0 1 := by
  unfold rawVectorLaw
  rw [Measure.map_map (measurable_pi_apply j) measurable_pairToPi]
  fin_cases j
  · simpa [pairToPi, Function.comp_def] using pairLaw_fst hρ
  · simpa [pairToPi, Function.comp_def] using pairLaw_snd hρ

/-- The actual Gaussian raw vector law maps through its coordinate CDFs to the SAME
copula probability, not to an unrelated chosen copula (p. 582). -/
theorem rawVectorLaw_map_coordinatePhi (ρ : ℝ) :
    (rawVectorLaw ρ).map coordinatePhi = copulaVectorLaw ρ := by
  unfold rawVectorLaw copulaVectorLaw
  rw [Measure.map_map measurable_coordinatePhi measurable_pairToPi]
  have he : coordinatePhi ∘ pairToPi = pitPairToPi := by
    funext p j
    fin_cases j <;> rfl
  rw [he]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem standardNormal_PIT_uniform
    {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
    (X : A → ℝ) (hX : Measurable X) (hLaw : P.map X = gaussianReal 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.real {x | Φ (X x) ≤ t} = t := by
  by_cases ht0 : t = 0
  · subst t
    have he : {x : A | Φ (X x) ≤ 0} = ∅ := by
      ext x
      exact iff_false_intro (not_le_of_gt (cdf_stdGaussian_pos (X x)))
    simp only [he, measureReal_empty]
  by_cases ht1 : t = 1
  · subst t
    have he : {x : A | Φ (X x) ≤ 1} = univ := by
      ext x
      exact iff_true_intro (cdf_stdGaussian_lt_one (X x)).le
    simp only [he, probReal_univ]
  have hi : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hcont : Continuous (cdf (P.map X)) := by
    rw [hLaw]
    exact continuous_cdf_stdGaussian
  have h := measureReal_cdf_le_of_continuous (P := P) hX hcont hi
  simpa only [hLaw] using h

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem copulaVectorLaw_isProbability {ρ : ℝ} (hρ : |ρ| < 1) :
    IsProbabilityMeasure (copulaVectorLaw ρ) := by
  have : IsProbabilityMeasure (pairLaw ρ) := pairLaw_isProbability hρ
  apply isProbabilityMeasure_iff.2
  rw [copulaVectorLaw, Measure.map_apply measurable_pitPairToPi MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem copulaVectorLaw_uniform {ρ : ℝ} (hρ : |ρ| < 1) (j : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (copulaVectorLaw ρ).real {u : Vec | u j ≤ t} = t := by
  have : IsProbabilityMeasure (pairLaw ρ) := pairLaw_isProbability hρ
  unfold copulaVectorLaw
  rw [map_measureReal_apply measurable_pitPairToPi
    (measurableSet_le (measurable_pi_apply j) measurable_const)]
  fin_cases j
  · simpa [pitPairToPi] using standardNormal_PIT_uniform (pairLaw ρ) Prod.fst
      measurable_fst (pairLaw_fst hρ) ht
  · simpa [pitPairToPi] using standardNormal_PIT_uniform (pairLaw ρ) Prod.snd
      measurable_snd (pairLaw_snd hρ) ht

/-- The actual constructed copula-law CDF equals the analytic Gaussian copula at
EVERY point of the coordinatewise OPEN cube; it is not assumed by fiat (p. 582). -/
theorem copulaVectorLaw_cdf_open {ρ : ℝ} (hρ : |ρ| < 1) {u : Vec}
    (hu : ∀ j : Fin 2, 0 < u j ∧ u j < 1) :
    (copulaVectorLaw ρ).real (Iic u) = normalCopulaPi ρ u := by
  let q₀ := stdGaussianQuantile (u 0)
  let q₁ := stdGaussianQuantile (u 1)
  have hq₀ : Φ q₀ = u 0 := cdf_stdGaussianQuantile (hu 0).1 (hu 0).2
  have hq₁ : Φ q₁ = u 1 := cdf_stdGaussianQuantile (hu 1).1 (hu 1).2
  have hle₀ (x : ℝ) : Φ x ≤ u 0 ↔ x ≤ q₀ := by
    have h : Φ x ≤ Φ q₀ ↔ x ≤ q₀ := strictMono_cdf_stdGaussian.le_iff_le
    simpa only [hq₀] using h
  have hle₁ (x : ℝ) : Φ x ≤ u 1 ↔ x ≤ q₁ := by
    have h : Φ x ≤ Φ q₁ ↔ x ≤ q₁ := strictMono_cdf_stdGaussian.le_iff_le
    simpa only [hq₁] using h
  have hpre : pitPairToPi ⁻¹' Iic u = Iic q₀ ×ˢ Iic q₁ := by
    ext p
    change (∀ j : Fin 2, pitPairToPi p j ≤ u j) ↔ p.1 ≤ q₀ ∧ p.2 ≤ q₁
    constructor
    · intro h
      exact ⟨(hle₀ p.1).1 (h 0), (hle₁ p.2).1 (h 1)⟩
    · rintro ⟨h₀, h₁⟩ j
      fin_cases j
      · exact (hle₀ p.1).2 h₀
      · exact (hle₁ p.2).2 h₁
  unfold copulaVectorLaw
  rw [Measure.real, Measure.map_apply measurable_pitPairToPi measurableSet_Iic, hpre]
  change (pairLaw ρ).real (Iic q₀ ×ˢ Iic q₁) = normalCopulaPi ρ u
  rw [pairLaw_real_rectangle hρ]
  exact (normalCopula_of_mem (ρ := ρ) (hu 0) (hu 1)).symm

/-- The actual constructed copula CDF has the genuine OPEN-cube Frechet derivative,
derived from its local CDF identity and the public section derivatives (p. 582). -/
theorem hasFDerivAt_actualCopula_open {ρ : ℝ} (hρ : |ρ| < 1) {u : Vec}
    (hu : ∀ j : Fin 2, 0 < u j ∧ u j < 1) :
    HasFDerivAt (fun v : Vec ↦ (copulaVectorLaw ρ).real (Iic v)) (normalDPi ρ u) u := by
  have hn : piToPair ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∈ 𝓝 u :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage piToPair.continuous).mem_nhds ⟨hu 0, hu 1⟩
  have he : (fun v : Vec ↦ (copulaVectorLaw ρ).real (Iic v)) =ᶠ[𝓝 u] normalCopulaPi ρ := by
    filter_upwards [hn] with v hv
    apply copulaVectorLaw_cdf_open hρ
    intro j
    fin_cases j
    · exact hv.1
    · exact hv.2
  exact (hasFDerivAt_normalCopulaPi_open hρ hu).congr_of_eventuallyEq he

open MeasureTheory ProbabilityTheory Set Filter Topology
open EmpiricalProcess.GaussianIsoperimetry
open scoped ENNReal


/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def center : Vec := fun _ ↦ 1 / 2
/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
noncomputable def centerStatistic (v : Vec) : ℝ :=
  (if v 0 ≤ 1 / 2 ∧ v 1 ≤ 1 / 2 then 1 else 0) -
    (1 / 2) * (if v 0 ≤ 1 / 2 then 1 else 0) -
    (1 / 2) * (if v 1 ≤ 1 / 2 then 1 else 0)

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem orthantInfluence_center_eq (D : Vec → Vec →L[ℝ] ℝ)
    (hD : ∀ j : Fin 2, D center (Pi.single j 1) = 1 / 2) (v : Vec) :
    orthantCopulaInfluence D center v = centerStatistic v := by
  classical
  have hIic : v ∈ Iic center ↔ v 0 ≤ 1 / 2 ∧ v 1 ≤ 1 / 2 := by
    change (∀ j : Fin 2, v j ≤ (1 / 2 : ℝ)) ↔ _
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨h₀, h₁⟩ j
      fin_cases j
      · exact h₀
      · exact h₁
  by_cases h₀ : v 0 ≤ 1 / 2 <;> by_cases h₁ : v 1 ≤ 1 / 2 <;>
    norm_num [orthantCopulaInfluence, centerStatistic, Fin.sum_univ_two,
      hD, Set.indicator_apply, hIic, center, h₀, h₁]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem measurable_centerStatistic : Measurable centerStatistic := by
  have h₀ : MeasurableSet {v : Vec | v 0 ≤ (1 / 2 : ℝ)} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  have h₁ : MeasurableSet {v : Vec | v 1 ≤ (1 / 2 : ℝ)} :=
    measurableSet_le (measurable_pi_apply 1) measurable_const
  have hj : Measurable (fun v : Vec ↦
      if v 0 ≤ 1 / 2 ∧ v 1 ≤ 1 / 2 then (1 : ℝ) else 0) :=
    Measurable.ite (h₀.inter h₁) measurable_const measurable_const
  have hi₀ : Measurable (fun v : Vec ↦ if v 0 ≤ 1 / 2 then (1 : ℝ) else 0) :=
    Measurable.ite h₀ measurable_const measurable_const
  have hi₁ : Measurable (fun v : Vec ↦ if v 1 ≤ 1 / 2 then (1 : ℝ) else 0) :=
    Measurable.ite h₁ measurable_const measurable_const
  exact (hj.sub (hi₀.const_mul (1 / 2))).sub (hi₁.const_mul (1 / 2))

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem memLp_centerStatistic (Q : Measure Vec) [IsFiniteMeasure Q] :
    MemLp centerStatistic 2 Q := by
  refine MemLp.of_bound measurable_centerStatistic.aestronglyMeasurable 1 ?_
  apply ae_of_all
  intro v
  rw [Real.norm_eq_abs]
  by_cases h₀ : v 0 ≤ 1 / 2 <;> by_cases h₁ : v 1 ≤ 1 / 2 <;>
    norm_num [centerStatistic, h₀, h₁]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem positive_box_mass {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < pairLaw ρ (Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 2) ∧
      0 < pairLaw ρ (Ioo (-2 : ℝ) (-1) ×ˢ Ioo (1 : ℝ) 2) := by
  constructor
  · apply pairLaw_pos_of_volume_pos hρ
    norm_num [Measure.prod_prod]
  · apply pairLaw_pos_of_volume_pos hρ
    norm_num [Measure.prod_prod]

/-- A properness-first two-level criterion for positive variance. In the Gaussian
copula model on p. 582 both positive level masses are derived from actual density boxes. -/
theorem variance_pos_of_two_positive_levels
    {A : Type*} [MeasurableSpace A] (P : Measure A) [IsFiniteMeasure P]
    (X : A → ℝ) (hX : MemLp X 2 P) {a b : ℝ} (hab : a ≠ b)
    (ha : 0 < P {x | X x = a}) (hb : 0 < P {x | X x = b}) :
    0 < Var[X; P] := by
  have hv : Var[X; P] ≠ 0 := by
    intro hz
    have hc := ae_eq_integral_of_variance_eq_zero hX hz
    have hn : P {x | X x ≠ P[X]} = 0 := ae_iff.1 hc
    have hma : P[X] = a := by
      by_contra hm
      have hs : {x | X x = a} ⊆ {x | X x ≠ P[X]} := by
        intro x hx
        change X x = a at hx
        change X x ≠ P[X]
        rw [hx]
        exact Ne.symm hm
      exact ha.ne' (measure_mono_null hs hn)
    have hmb : P[X] = b := by
      by_contra hm
      have hs : {x | X x = b} ⊆ {x | X x ≠ P[X]} := by
        intro x hx
        change X x = b at hx
        change X x ≠ P[X]
        rw [hx]
        exact Ne.symm hm
      exact hb.ne' (measure_mono_null hs hn)
    exact hab (hma.symm.trans hmb)
  exact lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hv)

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem centerStatistic_upper_box (p : ℝ × ℝ)
    (hp : p ∈ Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 2) :
    centerStatistic (pitPairToPi p) = 0 := by
  have hΦ0 : Φ 0 = (1 / 2 : ℝ) := by norm_num [cdf_stdGaussian_zero]
  have hx : 0 < p.1 := lt_trans (by norm_num : (0 : ℝ) < 1) hp.1.1
  have hy : 0 < p.2 := lt_trans (by norm_num : (0 : ℝ) < 1) hp.2.1
  have h₀ : ¬ Φ p.1 ≤ (1 / 2 : ℝ) :=
    not_le_of_gt (by simpa only [hΦ0] using strictMono_cdf_stdGaussian hx)
  have h₁ : ¬ Φ p.2 ≤ (1 / 2 : ℝ) :=
    not_le_of_gt (by simpa only [hΦ0] using strictMono_cdf_stdGaussian hy)
  simp only [one_div] at h₀ h₁
  simp [centerStatistic, pitPairToPi, h₀, h₁]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem centerStatistic_discordant_box (p : ℝ × ℝ)
    (hp : p ∈ Ioo (-2 : ℝ) (-1) ×ˢ Ioo (1 : ℝ) 2) :
    centerStatistic (pitPairToPi p) = -(1 / 2 : ℝ) := by
  have hΦ0 : Φ 0 = (1 / 2 : ℝ) := by norm_num [cdf_stdGaussian_zero]
  have hx : p.1 < 0 := lt_trans hp.1.2 (by norm_num : (-1 : ℝ) < 0)
  have hy : 0 < p.2 := lt_trans (by norm_num : (0 : ℝ) < 1) hp.2.1
  have hlt : Φ p.1 < (1 / 2 : ℝ) := by
    simpa only [hΦ0] using strictMono_cdf_stdGaussian hx
  have h₀ : Φ p.1 ≤ (1 / 2 : ℝ) := hlt.le
  have h₁ : ¬ Φ p.2 ≤ (1 / 2 : ℝ) :=
    not_le_of_gt (by simpa only [hΦ0] using strictMono_cdf_stdGaussian hy)
  norm_num [centerStatistic, pitPairToPi, h₀, h₁]

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem positive_center_levels {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < copulaVectorLaw ρ {v | centerStatistic v = 0} ∧
      0 < copulaVectorLaw ρ {v | centerStatistic v = -(1 / 2 : ℝ)} := by
  have hm₀ : MeasurableSet {v : Vec | centerStatistic v = 0} :=
    measurableSet_eq_fun measurable_centerStatistic measurable_const
  have hm₁ : MeasurableSet {v : Vec | centerStatistic v = -(1 / 2 : ℝ)} :=
    measurableSet_eq_fun measurable_centerStatistic measurable_const
  obtain ⟨hUpper, hDiscord⟩ := positive_box_mass hρ
  constructor
  · rw [copulaVectorLaw, Measure.map_apply measurable_pitPairToPi hm₀]
    apply hUpper.trans_le
    apply measure_mono
    intro p hp
    exact centerStatistic_upper_box p hp
  · rw [copulaVectorLaw, Measure.map_apply measurable_pitPairToPi hm₁]
    apply hDiscord.trans_le
    apply measure_mono
    intro p hp
    exact centerStatistic_discordant_box p hp

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem centerStatistic_variance_pos {ρ : ℝ} (hρ : |ρ| < 1) :
    0 < Var[centerStatistic; copulaVectorLaw ρ] := by
  have : IsProbabilityMeasure (copulaVectorLaw ρ) := copulaVectorLaw_isProbability hρ
  obtain ⟨h₀, h₁⟩ := positive_center_levels hρ
  exact variance_pos_of_two_positive_levels (copulaVectorLaw ρ) centerStatistic
    (memLp_centerStatistic _) (by norm_num) h₀ h₁

/-- A local identity for the actual coupled Gaussian copula construction supporting
van der Vaart and Wellner (2023), §3.13.4.3, p. 582. Its hypotheses and outputs refer
to the same explicitly constructed probability and coordinate maps. -/
theorem actualInfluence_variance_pos {ρ : ℝ} (hρ : |ρ| < 1)
    (D : Vec → Vec →L[ℝ] ℝ) (hD : ∀ j : Fin 2, D center (Pi.single j 1) = 1 / 2) :
    0 < Var[orthantCopulaInfluence D center; copulaVectorLaw ρ] := by
  have he : orthantCopulaInfluence D center = centerStatistic :=
    funext fun v ↦ orthantInfluence_center_eq D hD v
  rw [he]
  exact centerStatistic_variance_pos hρ

/-- The ACTUAL center influence variance at correlation one half is positive.
Measurability and L2 properness precede a variance-zero contradiction using two actual
positive-mass density regions; no variance oracle or arcsine formula is used (p. 582). -/
theorem normalDPi_center_variance_pos :
    0 < Var[orthantCopulaInfluence (normalDPi (1 / 2)) center; copulaVectorLaw (1 / 2)] := by
  exact actualInfluence_variance_pos (by norm_num) (normalDPi (1 / 2))
    (normalDPi_center_basis (1 / 2))

/-- The actual raw-vector pushforward is a probability for every nondegenerate
correlation; no law-normalization hypothesis is supplied to the model client (p. 582). -/
theorem rawVectorLaw_isProbability {ρ : ℝ} (hρ : |ρ| < 1) :
    IsProbabilityMeasure (rawVectorLaw ρ) := by
  have := pairLaw_isProbability hρ
  unfold rawVectorLaw
  infer_instance

/-- The ACTUAL raw marginal CDF map is the coordinatewise standard-normal CDF,
on every data point. This identifies the same raw/PIT laws used for the original
Gaussian rank process of van der Vaart and Wellner (2023), p. 582. -/
theorem margCdf_rawVectorLaw_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    margCdf (rawVectorLaw ρ) = coordinatePhi := by
  have := rawVectorLaw_isProbability hρ
  funext u j
  change (rawVectorLaw ρ).real {x | x j ≤ u j} = Φ (u j)
  have h := congrArg (fun μ : Measure ℝ => cdf μ (u j)) (rawVectorLaw_marginal hρ j)
  rw [cdf_eq_real, map_measureReal_apply (measurable_pi_apply j) measurableSet_Iic] at h
  exact h

/-- The actual raw law maps through its TRUE marginal CDFs to the constructed copula
law. This fixes the original-rank centering convention of p. 582 on the SAME data. -/
theorem rawVectorLaw_map_margCdf {ρ : ℝ} (hρ : |ρ| < 1) :
    (rawVectorLaw ρ).map (margCdf (rawVectorLaw ρ)) = copulaVectorLaw ρ := by
  rw [margCdf_rawVectorLaw_eq hρ, rawVectorLaw_map_coordinatePhi]

/-- Both actual original marginal CDFs are continuous, derived from the two actual
standard-normal marginal laws, not from smoothness of a chosen copula (p. 582). -/
theorem rawVectorLaw_continuous_marginals {ρ : ℝ} (hρ : |ρ| < 1) :
    ∀ j : Fin 2, Continuous (cdf ((rawVectorLaw ρ).map fun x => x j)) := by
  intro j
  rw [rawVectorLaw_marginal hρ j]
  exact continuous_cdf_stdGaussian

private theorem copula_coordinate_cdf_global {ρ : ℝ} (hρ : |ρ| < 1)
    (j : Fin 2) (t : ℝ) :
    (copulaVectorLaw ρ).real {v | v j ≤ t} = if t ≤ 0 then 0 else min t 1 := by
  have := copulaVectorLaw_isProbability hρ
  by_cases ht0 : t ≤ 0
  · rw [ite_eq_left ht0]
    apply le_antisymm _ measureReal_nonneg
    calc _ ≤ (copulaVectorLaw ρ).real {v : Vec | v j ≤ 0} :=
        measureReal_mono (show {v : Vec | v j ≤ t} ⊆ {v | v j ≤ 0} from fun _ hv => le_trans hv ht0)
      _ = 0 := copulaVectorLaw_uniform hρ j ⟨le_rfl, zero_le_one⟩
  · rw [ite_eq_right ht0]
    by_cases ht1 : 1 ≤ t
    · rw [min_eq_right ht1]
      apply le_antisymm measureReal_le_one
      calc 1 = (copulaVectorLaw ρ).real {v : Vec | v j ≤ 1} :=
          (copulaVectorLaw_uniform hρ j ⟨zero_le_one, le_rfl⟩).symm
        _ ≤ _ := measureReal_mono (fun v hv => hv.trans ht1)
    · rw [min_eq_left (not_le.mp ht1).le]
      exact copulaVectorLaw_uniform hρ j ⟨(not_le.mp ht0).le, (not_le.mp ht1).le⟩

/-- Global identity of the actual constructed copula CDF with the analytic Gaussian
copula, including all outside/boundary finite cases. Only its OPEN derivative is used
in the interior weak-law application of van der Vaart and Wellner (2023), p. 582. -/
theorem copulaVectorLaw_cdf_global {ρ : ℝ} (hρ : |ρ| < 1) (u : Vec) :
    (copulaVectorLaw ρ).real (Iic u) = normalCopulaPi ρ u := by
  have := copulaVectorLaw_isProbability hρ
  by_cases h0 : u 0 ≤ 0 ∨ u 1 ≤ 0
  · have hz : (copulaVectorLaw ρ).real (Iic u) = 0 := by
      apply le_antisymm _ measureReal_nonneg
      rcases h0 with h0 | h1
      · calc _ ≤ (copulaVectorLaw ρ).real {v : Vec | v 0 ≤ u 0} :=
            measureReal_mono (fun (v : Vec) (hv : v ∈ Iic u) => by
              change ∀ j : Fin 2, v j ≤ u j at hv
              exact hv 0)
          _ = 0 := by rw [copula_coordinate_cdf_global hρ, ite_eq_left h0]
      · calc _ ≤ (copulaVectorLaw ρ).real {v : Vec | v 1 ≤ u 1} :=
            measureReal_mono (fun (v : Vec) (hv : v ∈ Iic u) => by
              change ∀ j : Fin 2, v j ≤ u j at hv
              exact hv 1)
          _ = 0 := by rw [copula_coordinate_cdf_global hρ, ite_eq_left h1]
    rw [hz]
    simp [normalCopulaPi, piToPair, normalCopula, h0]
  have hpos0 : 0 < u 0 := not_le.mp (fun h => h0 (Or.inl h))
  have hpos1 : 0 < u 1 := not_le.mp (fun h => h0 (Or.inr h))
  by_cases h10 : 1 ≤ u 0
  · have hp : pitPairToPi ⁻¹' Iic u = pitPairToPi ⁻¹' {v : Vec | v 1 ≤ u 1} := by
      ext p
      change (∀ j : Fin 2, pitPairToPi p j ≤ u j) ↔ pitPairToPi p 1 ≤ u 1
      constructor
      · intro h
        exact h 1
      · intro h j
        fin_cases j
        · exact (cdf_stdGaussian_lt_one p.1).le.trans h10
        · exact h
    have he : (copulaVectorLaw ρ).real (Iic u) =
        (copulaVectorLaw ρ).real {v : Vec | v 1 ≤ u 1} := by
      rw [copulaVectorLaw, map_measureReal_apply measurable_pitPairToPi measurableSet_Iic,
        map_measureReal_apply measurable_pitPairToPi
          (measurableSet_le (measurable_pi_apply 1) measurable_const), hp]
    rw [he, copula_coordinate_cdf_global hρ]
    simp [normalCopulaPi, piToPair, normalCopula, h10,
      not_le.mpr hpos0, not_le.mpr hpos1]
  by_cases h11 : 1 ≤ u 1
  · have hp : pitPairToPi ⁻¹' Iic u = pitPairToPi ⁻¹' {v : Vec | v 0 ≤ u 0} := by
      ext p
      change (∀ j : Fin 2, pitPairToPi p j ≤ u j) ↔ pitPairToPi p 0 ≤ u 0
      constructor
      · intro h
        exact h 0
      · intro h j
        fin_cases j
        · exact h
        · exact (cdf_stdGaussian_lt_one p.2).le.trans h11
    have he : (copulaVectorLaw ρ).real (Iic u) =
        (copulaVectorLaw ρ).real {v : Vec | v 0 ≤ u 0} := by
      rw [copulaVectorLaw, map_measureReal_apply measurable_pitPairToPi measurableSet_Iic,
        map_measureReal_apply measurable_pitPairToPi
          (measurableSet_le (measurable_pi_apply 0) measurable_const), hp]
    rw [he, copula_coordinate_cdf_global hρ]
    simp [normalCopulaPi, piToPair, normalCopula, h10, h11,
      not_le.mpr hpos0, not_le.mpr hpos1,
      min_eq_left (not_le.mp h10).le]
  exact copulaVectorLaw_cdf_open hρ (fun j => by
    fin_cases j
    · exact ⟨hpos0, not_le.mp h10⟩
    · exact ⟨hpos1, not_le.mp h11⟩)

/-- The actual pair-indexed CDF of the SAME constructed copula law (p. 582). -/
noncomputable def actualPairCDF (ρ : ℝ) (z : Pair) : ℝ :=
  (copulaVectorLaw ρ).real (Iic (pairToPi z))

/-- Actual and analytic pair CDFs agree globally, by explicit pair/Fin2 transport
rather than an identification of their reference volumes (p. 582). -/
theorem actualPairCDF_eq {ρ : ℝ} (hρ : |ρ| < 1) (z : Pair) :
    actualPairCDF ρ z = normalCopula ρ z := by
  rw [actualPairCDF, copulaVectorLaw_cdf_global hρ]
  rfl

/-- The ACTUAL first section derivative agrees with the public normal partial on
the full open-first-coordinate strip, including second-coordinate boundary points.
This is the precise derivative identity needed for the obstruction on p. 582. -/
theorem hasDerivAt_actualPairCDF_fst {ρ : ℝ} (hρ : |ρ| < 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    HasDerivAt (fun t => actualPairCDF ρ (t, w)) (normalPartial ρ (s, w)) s := by
  have he : (fun t => actualPairCDF ρ (t, w)) = fun t => normalCopula ρ (t, w) :=
    funext fun t => actualPairCDF_eq hρ (t, w)
  rw [he]
  exact hasDerivAt_normalCopula_fst hρ hs w

/-- No continuous extension on the CLOSED square can give the ACTUAL first partial
on the exact strip `(0,1) × [0,1]` at correlation one half. This transfers the precise
old predicate through actual CDF/partial identities, not merely through an open-square
identity. Partial values remain bounded; the obstruction is continuous extension. -/
theorem actual_half_partial_nonextension :
    ¬∃ g : Pair → ℝ, ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 1,
        HasDerivAt (fun t => actualPairCDF (1 / 2) (t, z.2)) (g z) z.1 := by
  rintro ⟨g, hg, hd⟩
  apply normalPartial_half_nonextension
  refine ⟨g, hg, fun z hz => ?_⟩
  exact (hd z hz).unique (hasDerivAt_actualPairCDF_fst (by norm_num) hz.1 z.2)

/-- The Gaussian copula partials are bounded; their failure is nonextension, not
unbounded derivatives, in the non-closed example discussed on p. 582. -/
theorem half_partial_bounded (z : Pair) : normalPartial (1 / 2) z ∈ Icc (0 : ℝ) 1 :=
  normalPartial_mem_Icc z

/-- The SAME original Gaussian data law at correlation one half (p. 582). -/
noncomputable def halfRawLaw : Measure Vec := rawVectorLaw (1 / 2)

/-- The centering law is the ACTUAL PIT of the original data law, not its raw
Gaussian CDF and not an unrelated chosen copula (p. 582). -/
noncomputable def halfCopulaLaw : Measure Vec := halfRawLaw.map (margCdf halfRawLaw)

/-- Probability of the actual fixed original Gaussian data law is derived from the
proper coupled density and explicit pair/Fin2 pushforward (p. 582). -/
instance isProbabilityMeasure_halfRawLaw : IsProbabilityMeasure halfRawLaw :=
  rawVectorLaw_isProbability (by norm_num)

/-- Probability of the SAME actual fixed PIT centering law is derived, not assumed
by the active original-rank Gaussian client (p. 582). -/
instance isProbabilityMeasure_halfCopulaLaw : IsProbabilityMeasure halfCopulaLaw := by
  unfold halfCopulaLaw
  infer_instance

/-- The actual fixed PIT law equals the explicitly density-constructed copula law
used to derive its CDF, regularity and variance (p. 582). -/
theorem halfCopulaLaw_eq_model : halfCopulaLaw = copulaVectorLaw (1 / 2) :=
  rawVectorLaw_map_margCdf (by norm_num)

/-- The fixed quarter-to-three-quarters lower endpoint in the strict-interior
Gaussian client of van der Vaart and Wellner (2023), p. 582. -/
noncomputable def halfLower : Vec := fun _ => 1 / 4

/-- The fixed quarter-to-three-quarters upper endpoint of the same client (p. 582). -/
noncomputable def halfUpper : Vec := fun _ => 3 / 4

/-- The actual fixed compact interior rectangle of the Gaussian client (p. 582). -/
noncomputable def halfK : Set Vec := Icc halfLower halfUpper

/-- Its actual midpoint, used for a derived strictly positive limit variance. -/
noncomputable def halfMid : halfK :=
  ⟨center, ⟨fun _ => by norm_num [center, halfLower],
    fun _ => by norm_num [center, halfUpper]⟩⟩

/-- The ORIGINAL raw Gaussian rank profile, centered by its ACTUAL copula law.
The observations are the original canonical sample and the raw Gaussian CDF is not
substituted for the centering law (p. 582). -/
noncomputable def halfRankProfile (n : ℕ) (ω : ℕ → Vec) : LInf halfK :=
  rankProfile halfCopulaLaw halfK (fun i : Fin n => canonSample i ω)

/-- The actual original-data influence covariance of the SAME fixed Gaussian
rank model. Its properness follows from the bounded influence functions (p. 582). -/
noncomputable def halfCov (s t : halfK) : ℝ :=
  cov[fun x => orthantCopulaInfluence (normalDPi (1 / 2)) s (margCdf halfRawLaw x),
    fun x => orthantCopulaInfluence (normalDPi (1 / 2)) t (margCdf halfRawLaw x); halfRawLaw]

/-- Strictly positive ACTUAL data influence variance at the midpoint. It is derived
from two positive-mass density regions and transported through the SAME PIT law,
without an arcsine formula or a supplied variance premise (p. 582). -/
theorem halfCov_mid_pos : 0 < halfCov halfMid halfMid := by
  let f : Vec → ℝ := orthantCopulaInfluence (normalDPi (1 / 2)) center
  have hf : Measurable f := measurable_orthantCopulaInfluence _ _
  have hv : 0 < cov[f, f; copulaVectorLaw (1 / 2)] := by
    rw [covariance_self hf.aemeasurable]
    exact normalDPi_center_variance_pos
  rw [← halfCopulaLaw_eq_model] at hv
  have heq : cov[f, f; halfRawLaw.map (margCdf halfRawLaw)] =
      cov[f ∘ margCdf halfRawLaw, f ∘ margCdf halfRawLaw; halfRawLaw] :=
    covariance_map hf.aestronglyMeasurable hf.aestronglyMeasurable
      (measurable_margCdf halfRawLaw).aemeasurable
  change 0 < cov[f ∘ margCdf halfRawLaw, f ∘ margCdf halfRawLaw; halfRawLaw]
  exact lt_of_lt_of_eq hv heq

private theorem half_rank_limit :
    ∃ ν : Measure (LInf halfK), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf halfK), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf halfK) => z u) halfCov ν ∧
      (∀ k (c : Fin k → halfK), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => halfCov (c j) (c l))) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf halfK), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf halfK), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → halfK), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n, Measurable (halfRankProfile n)) ∧
      WeakConv (fun _ : ℕ => canonLaw halfRawLaw) halfRankProfile atTop ν := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hd : ∀ u ∈ openCube, HasFDerivAt (fun v => halfCopulaLaw.real (Iic v))
      (normalDPi (1 / 2) u) u := by
    intro u hu
    rw [halfCopulaLaw_eq_model]
    exact hasFDerivAt_actualCopula_open hρ hu
  have hD : ContinuousOn (normalDPi (1 / 2)) openCube := by
    simpa only [openCube, mem_Ioo] using continuousOn_normalDPi hρ
  exact exists_weakConv_rankProfile_of_continuous_marginals halfRawLaw
    (rawVectorLaw_continuous_marginals hρ) (normalDPi (1 / 2)) halfLower halfUpper
    (fun _ => by norm_num [halfLower]) (fun _ => by norm_num [halfUpper]) hd hD
    (canonLaw halfRawLaw) canonSample measurable_canonSample
    (iIndepFun_canonSample halfRawLaw) (fun i => map_canonSample halfRawLaw i)

/-- Active non-closed Gaussian copula client at correlation ONE HALF, on the actual
original raw iid Gaussian sample and the quarter-to-three-quarters rectangle. It calls
the general OPEN-C1/PIT theorem on the actual density law, derives the tight Gaussian
law and every finite normal vector with actual covariance, and proves a strictly
positive midpoint limit variance from actual density masses. No desired law, limit or
variance premise is supplied. See van der Vaart and Wellner (2023), p. 582. -/
theorem half_client :
    ∃ ν : Measure (LInf halfK), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf halfK), IsCompact T ∧
        ENNReal.ofReal (1 - ε) ≤ ν T) ∧
      IsCenteredGaussianProcess (fun u (z : LInf halfK) => z u) halfCov ν ∧
      (∀ k (c : Fin k → halfK), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => halfCov (c j) (c l))) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf halfK), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ T : Set (LInf halfK), IsCompact T ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ T) →
        (∀ k (c : Fin k → halfK), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∀ n, Measurable (halfRankProfile n)) ∧
      WeakConv (fun _ : ℕ => canonLaw halfRawLaw) halfRankProfile atTop ν ∧
      0 < Var[fun z : LInf halfK => z halfMid; ν] := by
  obtain ⟨ν, hν, ht, hGP, hmarg, hGauss, hUnique, hm, hw⟩ := half_rank_limit
  refine ⟨ν, hν, ht, hGP, hmarg, hGauss, hUnique, hm, hw, ?_⟩
  have hEval : LipschitzWith 1 (fun z : LInf halfK => z halfMid) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        abs_apply_sub_le z w halfMid
  have heq := hGP.covariance_eq halfMid halfMid
  rw [covariance_self hEval.continuous.measurable.aemeasurable] at heq
  exact lt_of_lt_of_eq halfCov_mid_pos heq.symm

/-- The literal zero-sample ORIGINAL Gaussian rank profile is zero; the raw-law
empirical-measure fallback convention is not silently changed (p. 582). -/
theorem halfRankProfile_zero (ω : ℕ → Vec) : halfRankProfile 0 ω = 0 :=
  rankProfile_zero halfCopulaLaw halfK (fun i : Fin 0 => canonSample i ω)

/-- Exact original raw-rank formula, centered by the globally identified ACTUAL
Gaussian copula rather than the raw Gaussian CDF, on every path (p. 582). -/
theorem halfRankProfile_apply (n : ℕ) (ω : ℕ → Vec) (u : halfK) :
    halfRankProfile n ω u = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
      (Iic (u : Vec)).indicator (1 : Vec → ℝ)
        (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)) -
          normalCopulaPi (1 / 2) u) := by
  rw [halfRankProfile, rankProfile_apply, rankValue, halfCopulaLaw_eq_model,
    copulaVectorLaw_cdf_global (by norm_num)]

end GaussianModel

end EmpiricalProcess.CopulaInterior
