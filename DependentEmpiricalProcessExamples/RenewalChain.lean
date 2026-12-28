/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity
import StrongMixingExamples.RenewalChain

/-!
# Empirical processes of a stationary Markov chain

The chain of `StrongMixingExamples.RenewalChain` keeps its value with probability `ρ < 1`, and otherwise takes a fresh
independent value. Its stationary distribution can be any distribution on the real line. The coupling of its future with
an independent copy gives absolute regularity at a geometric rate, so the theorems of the library apply.

## Main results

* `isAbsolutelyRegular_chain`: the coefficients are at most `min 1 (2 ρ ^ k)`.
* `isStationary_chain`: the chain is stationary.
* `exists_majorant_ae_tendsto_chain`: the uniform strong law of large numbers over every Glivenko–Cantelli class, and
  `exists_majorant_ae_tendsto_chain_Iic` for the empirical distribution function.
* `exists_weakConv_chain_Iic`: the Donsker theorem for the empirical distribution function, and
  `exists_eventually_measure_empProc_sub_le_chain_Iic`, its equicontinuity in `L₂`.
* `exists_weakConv_chain_of_isVCClass`: the Donsker theorem over every VC class of sets.
* `exists_weakConv_cusum_chain_Iic`: the limit of the process for tests of a structural break.
* `tendsto_measure_not_forall_moving_chain`: uniform confidence bands from the moving block bootstrap.
* `tendsto_measure_upperQuantile_lt_cusum_chain`: the level of the bootstrap test for a break in the distribution.
* `tendsto_measure_upperQuantile_lt_cusum_chain_of_isVCClass`: the same test with a VC class of sets.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set StrongMixing LongRunVariance EmpiricalProcess
  DependentEmpiricalProcess StrongMixingExamples.RenewalChain
open scoped ENNReal

namespace DependentEmpiricalProcessExamples.RenewalChain

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ζ : ℤ → Ω → Bool × ℝ}
  (hζ : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ μ) (hd : ∀ t, IdentDistrib (ζ t) (ζ 0) μ μ) {ρ : ℝ}
  (hρ : μ.real {ω | (ζ 0 ω).1 = false} = ρ)

omit [IsProbabilityMeasure μ] in
include hi hd in
/-- **The chain is stationary.** -/
theorem isStationary_chain : IsStationary μ fun (n : ℕ) => chain ζ n := by
  have h1 : IdentDistrib (fun ω (t : ℤ) => ζ (t + 1) ω) (fun ω t => ζ t ω) μ μ :=
    IdentDistrib.pi (fun t => (hd _).trans (hd _).symm) (hi.precomp (add_left_injective (1 : ℤ))) hi
  have hm : Measurable fun (z : ℤ → Bool × ℝ) (n : ℕ) => firstVal fun k : ℕ => z ((n : ℤ) - k) :=
    measurable_pi_iff.2 fun n => measurable_firstVal.comp (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have h2 := (h1.comp hm).map_eq
  refine Eq.trans ?_ h2
  unfold chain
  congr 1
  ext ω n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  congr 1
  ext1 k
  rw [show (n : ℤ) + 1 - k = n - k + 1 by ring]

include hζ hi hd hρ

/-- **The chain is absolutely regular at a geometric rate.** -/
theorem isAbsolutelyRegular_chain : IsAbsolutelyRegular μ (fun n : ℕ => pastSigmaAlgebra (info ζ) n)
    (fun n : ℕ => futureSigmaAlgebra (info ζ) n) (fun (n : ℕ) => chain ζ n) (fun k => min 1 (2 * ρ ^ k)) where
  past_mono _ _ h := biSup_mono fun _ hs => le_trans (mem_Iic.1 hs) (Int.ofNat_le.2 h)
  past_le _ := iSup₂_le fun s _ => info_le hζ s
  future_anti _ _ h := biSup_mono fun _ hs => le_trans (Int.ofNat_le.2 h) (mem_Ici.1 hs)
  future_le _ := iSup₂_le fun s _ => info_le hζ s
  measurable_past n := (measurable_fst.comp (comap_measurable fun ω => (chain ζ n ω, ζ n ω))).mono
    (le_iSup₂ (f := fun s (_ : s ∈ Iic (n : ℤ)) => info ζ s) (n : ℤ) self_mem_Iic) le_rfl
  measurable_future n := (measurable_fst.comp (comap_measurable fun ω => (chain ζ n ω, ζ n ω))).mono
    (le_iSup₂ (f := fun s (_ : s ∈ Ici (n : ℤ)) => info ζ s) (n : ℤ) self_mem_Ici) le_rfl
  mixing t k := by
    have hρt : ∀ t, μ.real {ω | (ζ t ω).1 = false} = ρ := fun t => by
      rw [← hρ, measureReal_def, measureReal_def]
      exact congrArg _ ((hd t).measure_mem_eq (measurable_fst (measurableSet_singleton false)))
    rcases min_cases (1 : ℝ) (2 * ρ ^ k) with h | h <;> rw [h.1]
    · exact absolutelyRegularLE_one
    · obtain ⟨Z', N, hZ', h1, h2, h3⟩ := exists_coupling_chain hζ hi hρt k t
      have := absolutelyRegularLE_of_coupling (inn_le hζ _) ((measurable_chain hζ (t + k)).prodMk
        (measurable_pi_iff.2 fun i : ℕ => hζ (t + k + i))) hZ' h1 h2 h3
      refine this.mono (pastSigmaAlgebra_le _) ?_ le_rfl
      rw [Nat.cast_add]
      exact futureSigmaAlgebra_le _
  rate_anti i j h := min_le_min_left _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (hρ ▸ measureReal_nonneg) (hρ ▸ measureReal_le_one) h) zero_le_two)
  rate_le_one k := min_le_left _ _

variable (hρ1 : ρ < 1)
include hρ1

/-- **Uniform strong law for the chain**, over every Glivenko–Cantelli class of its stationary distribution. -/
theorem exists_majorant_ae_tendsto_chain {F : Set (ℝ → ℝ)} (hF : IsGlivenkoCantelli (μ.map (chain ζ 0)) F) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F, ENNReal.ofReal |empDev (μ.map (chain ζ 0)) (fun n : ℕ => chain ζ n) n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  have : IsProbabilityMeasure (μ.map (chain ζ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_chain hζ 0).aemeasurable).2 inferInstance
  refine exists_majorant_ae_tendsto_of_isAbsolutelyRegular (isAbsolutelyRegular_chain hζ hi hd hρ) ?_
    (isStationary_chain hi hd) (by simp) hF
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul 2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h

/-- The empirical distribution function of the chain converges uniformly, almost surely. -/
theorem exists_majorant_ae_tendsto_chain_Iic : ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
    (∀ n ω, (⨆ f ∈ range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ),
      ENNReal.ofReal |empDev (μ.map (chain ζ 0)) (fun n : ℕ => chain ζ n) n f ω|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) :=
  have : IsProbabilityMeasure (μ.map (chain ζ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_chain hζ 0).aemeasurable).2 inferInstance
  exists_majorant_ae_tendsto_chain hζ hi hd hρ hρ1 (isGlivenkoCantelli_Iic _)

omit [IsProbabilityMeasure μ] hζ hi hd in
/-- The coefficients of the chain decrease faster than `k ^ (-2)`. -/
theorem half_coefficient_le_rpow (k : ℕ) :
    min 1 (2 * ρ ^ k) / 2 ≤ (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * ρ ^ k) * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ρ ^ k := by
    have h := fun n => summable_pow_mul_geometric_of_norm_lt_one n (r := ρ) (by rwa [Real.norm_of_nonneg hρ0])
    refine (((h 2).add ((h 1).mul_left 2)).add (h 0)).congr fun k => by ring
  have h1 := hs.le_tsum k fun j _ => by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hk.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.rpow_two]
  refine le_trans ?_ h1
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [min_le_right 1 (2 * ρ ^ k)]

/-- **Donsker theorem for the empirical distribution function of the chain.** -/
theorem exists_weakConv_chain_Iic {F : Set (ℝ → ℝ)} (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (chain ζ 0)) F) (ν : Measure (LInf F)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (chain ζ 0)) hB fun i : Fin n => chain ζ i ω) atTop ν ∧
      ∀ k (ψ : Fin k → F), ν.map (coordVec ψ) = multivariateGaussian 0
        (longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun j => (ψ j).1)) :=
  exists_weakConv_empProcLInfOf_Iic (isAbsolutelyRegular_chain hζ hi hd hρ).isStronglyMixing
    ((isStationary_chain hi hd).isPairwiseStationary fun i => measurable_chain hζ i) one_lt_two
    (half_coefficient_le_rpow hρ hρ1) hF

/-- **Equicontinuity in `L₂`** of the empirical distribution function of the chain, the form that is used for Z- and
M-estimators. -/
theorem exists_eventually_measure_empProc_sub_le_chain_Iic {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      μ {ω | ∃ f ∈ range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ), ∃ g ∈ range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ),
        eLpNorm (f - g) 2 (μ.map (chain ζ 0)) < ENNReal.ofReal δ ∧
          x < |empProc (μ.map (chain ζ 0)) (f - g) fun i : Fin n => chain ζ i ω|} ≤ η := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  obtain ⟨hB, ν, hνp, hν, hw, -⟩ := exists_weakConv_chain_Iic hζ hi hd hρ hρ1 rfl
  have hs := (isStationary_chain hi hd).isPairwiseStationary fun i => measurable_chain hζ i
  refine exists_eventually_measure_empProc_sub_le_of_bounded (isAbsolutelyRegular_chain hζ hi hd hρ).isStronglyMixing
    hs.map_eq ?_ hB hν hw (Summable.of_nonneg_of_le (fun k => by positivity) (fun k => min_le_right _ _)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2)) (B := 1) ?_ hx hη
  · rintro _ ⟨u, rfl⟩; exact measurable_one.indicator measurableSet_Iic
  · rintro _ ⟨u, rfl⟩ y; simp only [indicator]; split_ifs <;> simp

/-- **Donsker theorem for the chain over every VC class of sets.** The chain has summable coefficients, so no condition
on its stationary distribution is needed. -/
theorem exists_weakConv_chain_of_isVCClass {𝒞 : Set (Set ℝ)} (hne : 𝒞.Nonempty) (hV : IsVCClass 𝒞)
    (h𝒞 : IsPointwiseMeasurable (indicatorClass 𝒞)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (chain ζ 0)) (indicatorClass 𝒞)) (ν : Measure (LInf (indicatorClass 𝒞))),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (indicatorClass 𝒞)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInfOf (μ.map (chain ζ 0)) hB fun i : Fin n => chain ζ i ω) atTop ν ∧
      ∀ k (ψ : Fin k → indicatorClass 𝒞), ν.map (coordVec ψ) = multivariateGaussian 0
        (longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun j => (ψ j).1)) :=
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  exists_weakConv_empProcLInfOf_of_isVCClass (isAbsolutelyRegular_chain hζ hi hd hρ) (isStationary_chain hi hd)
    (Summable.of_nonneg_of_le (fun _ => by positivity) (fun _ => min_le_right _ _)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2)) hne hV h𝒞

/-- **A test for a structural break in the distribution of the chain.** The process compares the partial sums of the
indicators with their share of the sums over the whole sample, at every time and every point of the line. It converges weakly
to a tight normal limit, so the supremum statistic converges too (`EmpiricalProcess.WeakConv.norm`). -/
theorem exists_weakConv_cusum_chain_Iic {F : Set (ℝ → ℝ)} (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) :
    ∃ (hB : IsPointwiseCenteredBounded (μ.map (chain ζ 0)) F) (ν : Measure (LInf (Icc (0 : ℝ) 1 × F))),
      IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc (0 : ℝ) 1 × F)), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => cusumLInf n (seqEmpProcLInfOf (μ.map (chain ζ 0)) hB n fun i : ℕ => chain ζ i ω))
        atTop ν ∧
      ∀ k (φ : Fin k → Icc (0 : ℝ) 1 × F), ν.map (coordVec φ) = multivariateGaussian 0 (Matrix.of fun i j =>
        (min ((φ i).1 : ℝ) (φ j).1 - (φ i).1 * (φ j).1) *
          longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun f : F => (f : ℝ → ℝ)) (φ i).2 (φ j).2) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  obtain ⟨hB, ν, hνp, hν, hw, -⟩ := exists_weakConv_chain_Iic hζ hi hd hρ hρ1 hF
  have hne : Nonempty F := ⟨⟨_, hF ▸ mem_range_self 0⟩⟩
  have : IsProbabilityMeasure (μ.map (chain ζ 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_chain hζ 0).aemeasurable).2 inferInstance
  have hs : Summable fun k : ℕ => min 1 (2 * ρ ^ k) := Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => min_le_right _ _) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2)
  refine ⟨hB, exists_weakConv_cusumLInf_seqEmpProcLInfOf (F := fun _ => 1)
    (isAbsolutelyRegular_chain hζ hi hd hρ).isStronglyMixing (isStationary_chain hi hd) hs ?_ measurable_const ?_ ?_ hB hν hw⟩
  · rw [hF]; exact isPointwiseMeasurable_range_indicator_Iic
  · rw [hF]; rintro _ ⟨u, rfl⟩ y; simp only [indicator]; split_ifs <;> simp
  · exact (isUniformEnvelope_of_bounded (P := fun _ : ℕ => μ.map (chain ζ 0)) measurable_const (fun _ => zero_le_one) (M := 1)
      (fun _ => le_rfl) zero_le_one (fun k => by positivity) hs).betaNormSq_ne_top 0

/-- **Uniform confidence bands for the stationary distribution function of the chain**, from the moving block bootstrap, if the
stationary distribution is not degenerate in the sense that a long-run variance is positive. -/
theorem tendsto_measure_not_forall_moving_chain {F : Set (ℝ → ℝ)} (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ))
    (hf1 : ∀ f ∈ F, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : F, 0 < longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun f : F => (f : ℝ → ℝ)) f f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ¬ ∀ u : ℝ, |(n : ℝ)⁻¹ * ∑ i : Fin n, (Iic u).indicator (1 : ℝ → ℝ) (chain ζ i ω) -
      (μ.map (chain ζ 0)).real (Iic u)| ≤ upperQuantile ((blockBootLawLInf (F := fun _ => 1) hf1
        (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n) fun i : ℕ => chain ζ i ω).map (‖·‖)) p / √n}) atTop
      (𝓝 (ENNReal.ofReal p)) :=
  tendsto_measure_not_forall_moving_Iic (isAbsolutelyRegular_chain hζ hi hd hρ).isStronglyMixing (isStationary_chain hi hd)
    one_lt_two (half_coefficient_le_rpow hρ hρ1) hF hf1 h0 hp0 hp1 hℓ hℓn

/-- **The bootstrap test for a break in the distribution of the chain** has the asymptotic level `α`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_chain {F : Set (ℝ → ℝ)}
    (hF : F = range fun u : ℝ => (Iic u).indicator (1 : ℝ → ℝ)) (hf1 : ∀ f ∈ F, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : F, 0 < longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n) fun f : F => (f : ℝ → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ u : ℝ,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i : ℕ => chain ζ i ω) α < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, (Iic u).indicator (1 : ℝ → ℝ) (chain ζ i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, (Iic u).indicator (1 : ℝ → ℝ) (chain ζ i ω)|}) atTop
      (𝓝 (ENNReal.ofReal α)) :=
  tendsto_measure_upperQuantile_lt_cusum_Iic (isAbsolutelyRegular_chain hζ hi hd hρ).isStronglyMixing (isStationary_chain hi hd)
    one_lt_two (half_coefficient_le_rpow hρ hρ1) hF hf1 h0 hα0 hα1 hℓ hℓn

/-- **The bootstrap test for a break in the probabilities of the sets of a VC class** has the asymptotic level `α`. -/
theorem tendsto_measure_upperQuantile_lt_cusum_chain_of_isVCClass {𝒞 : Set (Set ℝ)} (hV : IsVCClass 𝒞)
    (h𝒞 : IsPointwiseMeasurable (indicatorClass 𝒞)) (hf1 : ∀ f ∈ indicatorClass 𝒞, ∀ x, |f x| ≤ 1)
    (h0 : ∃ f : indicatorClass 𝒞, 0 < longRunCovariance (lagCovariance μ (fun n : ℕ => chain ζ n)
      fun f : indicatorClass 𝒞 => (f : ℝ → ℝ)) f f)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ℓ : ℕ → ℕ} (hℓ : Tendsto ℓ atTop atTop)
    (hℓn : Tendsto (fun n => (ℓ n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ {ω | ∃ m ≤ n, ∃ f ∈ indicatorClass 𝒞,
      upperQuantile (blockBootCusumLaw (F := fun _ => 1) hf1 (fun i : Fin (n - ℓ n + 1) => (i : ℕ)) (ℓ n) (n / ℓ n)
        fun i : ℕ => chain ζ i ω) α < (√(n : ℝ))⁻¹ * |∑ i ∈ Finset.range m, f (chain ζ i ω) -
          (m : ℝ) / n * ∑ i ∈ Finset.range n, f (chain ζ i ω)|}) atTop (𝓝 (ENNReal.ofReal α)) := by
  have hρ0 : 0 ≤ ρ := hρ ▸ measureReal_nonneg
  have hs : Summable fun k : ℕ => min 1 (2 * ρ ^ k) := Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => min_le_right _ _) ((summable_geometric_of_lt_one hρ0 hρ1).mul_left 2)
  exact tendsto_measure_upperQuantile_lt_cusum_of_isVCClass (isAbsolutelyRegular_chain hζ hi hd hρ) (isStationary_chain hi hd)
    hs hV h𝒞 hf1 h0 hα0 hα1 hℓ hℓn

end DependentEmpiricalProcessExamples.RenewalChain
