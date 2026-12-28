/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess

/-!
# A class whose empirical process converges while the block bootstrap fails

Let `ξ` be independent and identically distributed without atoms, `X t = (ξ t, ξ (t + 1))`, and let the class consist of the
functions `(u, v) ↦ 1_S u - 1_S v` for the finite sets `S`. The sums telescope, so the empirical process tends to zero uniformly
over the class. The sum over a block leaves the values at its two ends, which do not cancel between the blocks.

* `isAbsolutelyRegular_pairs`, `isStationary_pairs`: the sequence is strictly stationary, with coefficients that are zero from
  lag `2` on.
* `weakConv_zero`: the empirical process tends to zero.
* `not_isBlockBootstrapConsistent`: the block bootstrap is not consistent. The blocks have length `n`, and `n ^ 3` of them are
  drawn from `2 n ^ 3` disjoint blocks.
* `not_hasSmallOscillation`: the class does not have small oscillation over finite sets of times. All other hypotheses of
  `exists_weakConv_and_isBlockBootstrapConsistent` hold.
* `exists_sequence`: such a sequence exists.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess StrongMixing DependentEmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcessExamples.BlockBootstrapFailure

/-- `(u, v) ↦ 1_S u - 1_S v`. -/
noncomputable def diffInd (S : Finset ℝ) (p : ℝ × ℝ) : ℝ :=
  (S : Set ℝ).indicator 1 p.1 - (S : Set ℝ).indicator 1 p.2

/-- The class. -/
noncomputable def cls : Set (ℝ × ℝ → ℝ) := range diffInd

theorem ind_mem (S : Finset ℝ) (x : ℝ) : 0 ≤ (S : Set ℝ).indicator (1 : ℝ → ℝ) x ∧ (S : Set ℝ).indicator (1 : ℝ → ℝ) x ≤ 1 := by
  by_cases h : x ∈ (S : Set ℝ) <;> simp [indicator, h]

theorem cls_le : ∀ f ∈ cls, ∀ x, |f x| ≤ (fun _ : ℝ × ℝ => (1 : ℝ)) x := by
  rintro _ ⟨S, rfl⟩ x
  have h1 := ind_mem S x.1
  have h2 := ind_mem S x.2
  rw [diffInd, abs_le]; constructor <;> linarith

theorem cls_meas : ∀ f ∈ cls, Measurable f := by
  rintro _ ⟨S, rfl⟩
  have h : Measurable ((S : Set ℝ).indicator (1 : ℝ → ℝ)) := measurable_one.indicator S.measurableSet
  exact (h.comp measurable_fst).sub (h.comp measurable_snd)

instance : Nonempty cls := ⟨⟨_, mem_range_self ∅⟩⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : ℕ → Ω → ℝ} {P : Measure ℝ}

/-- The pairs of neighbors. -/
def pairs (ξ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ × ℝ := (ξ t ω, ξ (t + 1) ω)

theorem isAbsolutelyRegular_pairs (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ) :
    IsAbsolutelyRegular μ (fun t => ⨆ i ∈ Iic (t + 1), MeasurableSpace.comap (ξ i) inferInstance)
      (fun t => ⨆ i ∈ Ici t, MeasurableSpace.comap (ξ i) inferInstance) (pairs ξ) (fun k => if k ≤ 1 then 1 else 0) where
  past_mono _ _ h := biSup_mono fun _ hi => le_trans (mem_Iic.1 hi) (by omega)
  past_le t := iSup₂_le fun i _ => (hm i).comap_le
  future_anti _ _ h := biSup_mono fun _ hi => le_trans h (mem_Ici.1 hi)
  future_le t := iSup₂_le fun i _ => (hm i).comap_le
  measurable_past i := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Iic (i + 1)) => MeasurableSpace.comap (ξ j) inferInstance) i
        (mem_Iic.2 (by omega)))
    · exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Iic (i + 1)) => MeasurableSpace.comap (ξ j) inferInstance) (i + 1)
        (mem_Iic.2 le_rfl))
  measurable_future i := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Ici i) => MeasurableSpace.comap (ξ j) inferInstance) i
        (mem_Ici.2 le_rfl))
    · exact measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Ici i) => MeasurableSpace.comap (ξ j) inferInstance) (i + 1)
        (mem_Ici.2 (by omega)))
  mixing t k := by
    split_ifs with hk
    · exact absolutelyRegularLE_one
    · refine absolutelyRegularLE_zero_of_indep (iSup₂_le fun i _ => (hm i).comap_le)
        (iSup₂_le fun i _ => (hm i).comap_le) (indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi ?_)
      exact Set.disjoint_left.2 fun i h1 h2 => by
        have := mem_Iic.1 h1; have := mem_Ici.1 h2; omega
  rate_anti i j h := by beta_reduce; split_ifs <;> first | omega | norm_num
  rate_le_one k := by split_ifs <;> norm_num

theorem isStationary_pairs (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ) (hP : ∀ i, μ.map (ξ i) = P) :
    IsStationary μ (pairs ξ) := by
  have h0 : μ.map (fun ω i => ξ (i + 1) ω) = μ.map fun ω i => ξ i ω := by
    have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hi
    have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hm (i + 1))).1
      (hi.precomp (g := fun i : ℕ => i + 1) (add_left_injective 1))
    simp only [hP] at h1 h2
    exact h2.trans h1.symm
  let G : (ℕ → ℝ) → ℕ → ℝ × ℝ := fun x i => (x i, x (i + 1))
  have hG : Measurable G := by fun_prop
  have e1 := Measure.map_map (μ := μ) hG (measurable_pi_iff.2 fun i => hm (i + 1) : Measurable fun ω i => ξ (i + 1) ω)
  have e2 := Measure.map_map (μ := μ) hG (measurable_pi_iff.2 hm : Measurable fun ω i => ξ i ω)
  change μ.map (G ∘ fun ω i => ξ (i + 1) ω) = μ.map (G ∘ fun ω i => ξ i ω)
  rw [← e1, ← e2, h0]

theorem ae_injective (hP0 : ∀ x, P {x} = 0) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ) (hP : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, Function.Injective fun i => ξ i ω := by
  have : IsProbabilityMeasure P := hP 0 ▸ (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 inferInstance
  have h : ∀ i j, i ≠ j → ∀ᵐ ω ∂μ, ξ i ω ≠ ξ j ω := fun i j hij => by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable (hm j).aemeasurable).1 (hi.indepFun hij)
    rw [hP, hP] at h1
    have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
    have h2 : (P.prod P) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply hD]
      have : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x => by ext y; simp [eq_comm]
      simp [this, hP0]
    rw [← h1, Measure.map_apply ((hm i).prodMk (hm j)) hD] at h2
    rw [ae_iff]
    simpa using h2
  have h' : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → ξ i ω ≠ ξ j ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun hij => h i j hij
  filter_upwards [h'] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

/-- The sums over a block telescope. -/
theorem sum_block (S : Finset ℝ) (ω : Ω) (u ℓ : ℕ) : ∑ i ∈ Finset.Ico u (u + ℓ), diffInd S (pairs ξ i ω) =
    (S : Set ℝ).indicator 1 (ξ u ω) - (S : Set ℝ).indicator 1 (ξ (u + ℓ) ω) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact Finset.sum_range_sub' (fun i => (S : Set ℝ).indicator (1 : ℝ → ℝ) (ξ (u + i) ω)) ℓ

/-- The means of the class are zero. -/
theorem integral_diffInd (hm : ∀ i, Measurable (ξ i)) (hP : ∀ i, μ.map (ξ i) = P) (S : Finset ℝ) :
    ∫ p, diffInd S p ∂(μ.map (pairs ξ 0)) = 0 := by
  have h : Measurable ((S : Set ℝ).indicator (1 : ℝ → ℝ)) := measurable_one.indicator S.measurableSet
  have hX : Measurable (pairs ξ 0) := (hm 0).prodMk (hm 1)
  rw [integral_map hX.aemeasurable (cls_meas _ ⟨S, rfl⟩).aestronglyMeasurable]
  have hint : ∀ i, Integrable (fun ω => (S : Set ℝ).indicator (1 : ℝ → ℝ) (ξ i ω)) μ := fun i =>
    Integrable.of_bound (h.comp (hm i)).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ind_mem S _).1]; exact (ind_mem S _).2)
  have he : ∀ i, ∫ ω, (S : Set ℝ).indicator (1 : ℝ → ℝ) (ξ i ω) ∂μ = ∫ x, (S : Set ℝ).indicator (1 : ℝ → ℝ) x ∂P := fun i => by
    rw [← hP i, integral_map (hm i).aemeasurable h.aestronglyMeasurable]
  change ∫ ω, ((S : Set ℝ).indicator (1 : ℝ → ℝ) (ξ 0 ω) - (S : Set ℝ).indicator (1 : ℝ → ℝ) (ξ 1 ω)) ∂μ = 0
  rw [integral_sub (hint 0) (hint 1), he, he, sub_self]

/-- **The empirical process tends to zero**, uniformly over the class. -/
theorem weakConv_zero (hm : ∀ i, Measurable (ξ i)) (hP : ∀ i, μ.map (ξ i) = P)
    (hB : IsPointwiseCenteredBounded (μ.map (pairs ξ 0)) cls) :
    WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (pairs ξ 0)) hB fun i : Fin n => pairs ξ i ω) atTop
      (Measure.dirac 0) := by
  refine (weakConv_dirac_iff _).2 fun ε hε => ?_
  have h1 : ∀ n ω, ‖empProcLInfOf (μ.map (pairs ξ 0)) hB (fun i : Fin n => pairs ξ i ω)‖ ≤ (√(n : ℝ))⁻¹ := fun n ω => by
    refine lp.norm_le_of_forall_le (by positivity) ?_
    rintro ⟨_, S, rfl⟩
    rw [empProcLInfOf_apply, empProc]
    simp only [integral_diffInd hm hP, sub_zero]
    rw [Fin.sum_univ_eq_sum_range fun i => diffInd S (pairs ξ i ω)]
    have h2 := sum_block (ξ := ξ) S ω 0 n
    rw [zero_add, Nat.Ico_zero_eq_range] at h2
    have h3 := ind_mem S (ξ 0 ω)
    have h4 := ind_mem S (ξ n ω)
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with n hn
  refine Eq.symm ((congrArg μ (eq_empty_of_forall_notMem fun ω hω => ?_)).trans measure_empty)
  rw [mem_ofPred_eq, dist_zero_right] at hω
  linarith [h1 n ω, hω]

/-- **Every draw gives a large bootstrap process**: `k` blocks of length `ℓ` are drawn from `2 k` blocks that start at the
even multiples of `ℓ`. -/
theorem le_norm_boot {ω : Ω} (hω : Function.Injective fun i => ξ i ω) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (I : Fin k → Fin (2 * k)) :
    (√((k : ℝ) * ℓ))⁻¹ * (k / 2) ≤ ‖blockBootProcLInf cls_le (fun m : Fin (2 * k) => 2 * m * ℓ) ℓ (fun i => pairs ξ i ω) I‖ := by
  classical
  let S : Finset ℝ := Finset.univ.image fun j => ξ (2 * I j * ℓ) ω
  have hb : ∀ m : Fin (2 * k), ∑ i ∈ Finset.Ico (2 * (m : ℕ) * ℓ) (2 * m * ℓ + ℓ), diffInd S (pairs ξ i ω) =
      if m ∈ Finset.univ.image I then 1 else 0 := fun m => by
    have h2 : ξ (2 * m * ℓ + ℓ) ω ∉ (S : Set ℝ) := fun h => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
      have h3 : 2 * (I j : ℕ) * ℓ = 2 * m * ℓ + ℓ := hω hj
      have h4 : (2 * (I j : ℕ)) * ℓ = (2 * m + 1) * ℓ := by rw [h3]; ring
      have := Nat.eq_of_mul_eq_mul_right hℓ h4
      omega
    have h1 : ξ (2 * m * ℓ) ω ∈ (S : Set ℝ) ↔ m ∈ Finset.univ.image I := by
      rw [Finset.mem_coe, Finset.mem_image, Finset.mem_image]
      refine ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, Fin.ext ?_⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, by rw [h]⟩⟩
      have h3 : 2 * (I j : ℕ) * ℓ = 2 * m * ℓ := hω h
      have := Nat.eq_of_mul_eq_mul_right hℓ h3
      omega
    rw [sum_block, indicator_of_notMem h2, sub_zero]
    simp only [indicator, h1]; rfl
  refine le_trans ?_ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (⟨_, mem_range_self S⟩ : cls))
  rw [blockBootProcLInf_apply, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  gcongr
  simp only [hb]
  have h5 : (((Finset.univ.image I).card : ℕ) : ℝ) ≤ k := by
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Finset.mem_image_of_mem I (Finset.mem_univ _), ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, mul_one]
  have h6 : ((2 * k : ℕ) : ℝ)⁻¹ * ((Finset.univ.image I).card : ℝ) ≤ 1 / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  nlinarith

/-- **The block bootstrap is not consistent**, although the process converges and the sequence is `1`-dependent. -/
theorem not_isBlockBootstrapConsistent (hP0 : ∀ x, P {x} = 0) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i, μ.map (ξ i) = P) : ¬ IsBlockBootstrapConsistent μ (pairs ξ) cls_le (Measure.dirac 0) := by
  intro h
  have h1 := h (fun n => 2 * n ^ 3) (fun n => n ^ 3) (fun n => n) (fun n m => 2 * m * n) 1
    (by filter_upwards [eventually_gt_atTop 0] with n hn; positivity) (tendsto_pow_atTop three_ne_zero) tendsto_id
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn a
      have h2 : (Finset.univ.filter fun i : Fin (2 * n ^ 3) => 2 * (i : ℕ) * n / n = a).card ≤ 1 :=
        Finset.card_le_one.2 fun i hi j hj => Fin.ext (by
          have h3 := (Finset.mem_filter.1 hi).2
          have h4 := (Finset.mem_filter.1 hj).2
          rw [Nat.mul_div_cancel _ hn] at h3 h4
          omega)
      have h3 : ((Finset.univ.filter fun i : Fin (2 * n ^ 3) => 2 * (i : ℕ) * n / n = a).card : ℝ) ≤ 1 := by exact_mod_cast h2
      push_cast
      have : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith)
  have h2 := condWeakConvOuterProb_iff.1 h1 (1 / 2) (by norm_num)
  have h3 : ∀ᶠ n : ℕ in atTop, μ {ω | 1 / 2 < dBL (blockBootLawLInf cls_le (fun m : Fin (2 * n ^ 3) => 2 * (m : ℕ) * n) n (n ^ 3)
      fun i => pairs ξ i ω) (Measure.dirac 0)} = 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : 0 < n := by omega
    have : NeZero (2 * n ^ 3) := ⟨by positivity⟩
    rw [← measure_univ (μ := μ)]
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [ae_injective hP0 hm hi hP] with ω hω
    let g : LInf cls → ℝ := fun z => min 1 ‖z‖
    have hg : g ∈ BL1 (LInf cls) :=
      ⟨fun z => by rw [abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]; exact min_le_left _ _,
        lipschitzWith_one_norm.const_min 1⟩
    have h4 := abs_integral_sub_le_dBL (μ := blockBootLawLInf cls_le (fun m : Fin (2 * n ^ 3) => 2 * (m : ℕ) * n) n (n ^ 3)
      fun i => pairs ξ i ω) (ν := Measure.dirac 0) hg
    have h5 : ∀ I, g (blockBootProcLInf cls_le (fun m : Fin (2 * n ^ 3) => 2 * (m : ℕ) * n) n (fun i => pairs ξ i ω)
        (I : Fin (n ^ 3) → Fin (2 * n ^ 3))) = 1 := fun I => by
      refine min_eq_left (le_trans ?_ (le_norm_boot hω (by positivity) hn0 I))
      have e : √(((n ^ 3 : ℕ) : ℝ) * n) = (n : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; push_cast; ring
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [e, le_inv_mul_iff₀ (by positivity)]
      push_cast
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.2 hn')]
    rw [blockBootLawLInf, integral_unifLaw, integral_dirac] at h4
    simp only [h5] at h4
    have h6 : g 0 = 0 := by simp [g]
    have hM : Nonempty (Fin (n ^ 3) → Fin (2 * n ^ 3)) := ⟨fun _ => 0⟩
    rw [h6, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at h4
    change (1 / 2 : ℝ) < dBL (unifLaw _) _
    norm_num at h4 ⊢
    linarith
  exact zero_ne_one (tendsto_nhds_unique (h2.congr' h3) tendsto_const_nhds)

/-- **So the class does not have small oscillation**, and that hypothesis cannot be dropped from
`exists_weakConv_and_isBlockBootstrapConsistent`: all the others hold here. -/
theorem not_hasSmallOscillation (hP0 : ∀ x, P {x} = 0) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ μ)
    (hP : ∀ i, μ.map (ξ i) = P) : ¬ HasSmallOscillation μ (pairs ξ) cls := by
  intro hosc
  have hX := isAbsolutelyRegular_pairs hm hi
  have hs : Summable fun k : ℕ => if k ≤ 1 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := Finset.range 2) fun k hk => by
      rw [Finset.mem_range] at hk; rw [ite_eq_right (by omega)]
  have : IsProbabilityMeasure (μ.map (pairs ξ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  have hB : IsPointwiseCenteredBounded (μ.map (pairs ξ 0)) cls := isPointwiseCenteredBounded_of_envelope (integrable_const 1) cls_le
  obtain ⟨ν, hν, -, -, hw, hc⟩ := exists_weakConv_and_isBlockBootstrapConsistent hX.isStronglyMixing
    (isStationary_pairs hm hi hP) hs (isUniformEnvelope_of_bounded measurable_const (fun _ => zero_le_one) (M := 1)
      (fun _ => le_rfl) zero_le_one (fun k => by split_ifs <;> norm_num) hs) cls_meas cls_le hosc hB
  rw [hw.unique (weakConv_zero hm hP hB)] at hc
  exact not_isBlockBootstrapConsistent hP0 hm hi hP hc

/-- The assumptions can be met: independent uniform variables. -/
theorem exists_sequence : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (ξ : ℕ → Ω → ℝ)
    (P : Measure ℝ), (∀ x, P {x} = 0) ∧ (∀ i, Measurable (ξ i)) ∧ iIndepFun ξ μ ∧ ∀ i, μ.map (ξ i) = P := by
  let P : Measure ℝ := volume.restrict (Icc 0 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi fun _ => P, inferInstance, fun i x => x i, P, fun x => ?_,
    fun i => measurable_pi_apply i, ?_, fun i => ?_⟩
  · exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) zero_le
  · exact iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  · exact (measurePreserving_eval_infinitePi (fun _ => P) i).map_eq

end DependentEmpiricalProcessExamples.BlockBootstrapFailure
