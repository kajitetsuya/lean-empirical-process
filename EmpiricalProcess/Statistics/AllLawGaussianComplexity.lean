/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FiniteEmpiricalGaussianBridge
import EmpiricalProcess.Statistics.RademacherGaussianAbsSup
import EmpiricalProcess.Donsker.LipschitzDonsker

/-!
# A uniform conditional complexity bound from all-law Gaussian bridges

The all-law uniform pre-Gaussian remark of van der Vaart and Wellner
(2023), p. 262, uses the given bridge bound at EVERY empirical law.
The uncentered Gaussian process splits into the empirical bridge and a
single Gaussian times its empirical mean. Only deterministic fixed-sample
Gaussian laws are identified; no family is integrated as a random kernel.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open GaussianComparison LipschitzGaussianization
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private theorem lintegral_enorm_stdGaussian_le_one :
    (∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 1) ≤ 1 := by
  have hi : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl).abs
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall abs_nonneg),
    BernoulliProcess.integral_abs_gaussianReal]
  have hratio : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have hs : Real.sqrt (2 / Real.pi) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs

private theorem normalized_gaussian_sum_abs_le_one {n : ℕ} (hn : 0 < n) :
    (∫⁻ ξ, ‖(Real.sqrt n)⁻¹ * ∑ i : Fin n, ξ i‖ₑ ∂gaussPi (Fin n)) ≤ 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlaw := map_inv_sqrt_mul_sum_gaussPi (fun _ : Unit => (1 : ℝ)) (fun _ : Fin n => ())
  have hmap : (gaussPi (Fin n)).map (fun ξ => (Real.sqrt n)⁻¹ * ∑ i, ξ i) =
      gaussianReal 0 1 := by
    simpa only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel₀ hnR, Real.toNNReal_one] using hlaw
  have hm : Measurable (fun ξ : Fin n → ℝ => (Real.sqrt n)⁻¹ * ∑ i, ξ i) := by fun_prop
  rw [← lintegral_map measurable_eNorm hm, hmap]
  exact lintegral_enorm_stdGaussian_le_one

omit [MeasurableSpace X] in
private theorem rademacher_gaussian_pair_family
    {G : Set (X → ℝ)} (hG : G.Nonempty) {n : ℕ} (y : Fin n → X) :
    (∫⁻ e, ⨆ p : G × G, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n) ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
      ∫⁻ ξ, ⨆ p : G × G, ‖∑ i,
        ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * ξ i‖ₑ
          ∂gaussPi (Fin n) := by
  let a : G × G → Fin n → ℝ := fun p i =>
    (Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))
  let S := range a
  obtain ⟨f₀, hf₀⟩ := hG
  have h0 : (0 : Fin n → ℝ) ∈ S := ⟨(⟨f₀, hf₀⟩, ⟨f₀, hf₀⟩), by
    funext i; simp [a]⟩
  have hneg : ∀ t ∈ S, -t ∈ S := by
    rintro t ⟨p, rfl⟩
    refine ⟨(p.2, p.1), ?_⟩
    funext i
    change (Real.sqrt n)⁻¹ * ((p.2 : X → ℝ) (y i) - (p.1 : X → ℝ) (y i)) = _
    dsimp only [Pi.neg_apply, a]
    ring
  have hs : ∀ z : Fin n → ℝ,
      (⨆ t : S, ‖∑ i, (t : Fin n → ℝ) i * z i‖ₑ) =
        ⨆ p : G × G, ‖∑ i, a p i * z i‖ₑ := by
    intro z
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun p => ?_)
    · obtain ⟨p, hp⟩ := t.2
      refine le_iSup_of_le p ?_
      rw [hp]
    · exact le_iSup_of_le (⟨a p, ⟨p, rfl⟩⟩ : S) le_rfl
  simpa only [hs, BernoulliProcess.stdGaussianPi] using
    (lintegral_iSup_abs_rademacher_le_gaussian h0 hneg)

/-- The global conditional Rademacher bound used in the all-law remark
(van der Vaart and Wellner (2023), p. 262). For EVERY fixed sample, the
normalized ORIGINAL pair-difference complexity is bounded by a common
constant from the GIVEN all-law Gaussian norm bound and the derived global
envelope bound M. Full covariance and both tight laws identify the empirical
bridge first. No original-class P-measurability, entropy or supplied ULLN
is assumed at this pointwise comparison step. -/
theorem lintegral_rademacher_globalPairs_le_allLaw
    {G : Set (X → ℝ)} (hG : G.Nonempty) (hm : ∀ f ∈ G, Measurable f)
    {M : ℝ} (_hM : 0 ≤ M) (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    (ν : ProbabilityMeasure X → Measure (LInf G))
    (hprob : ∀ Q, IsProbabilityMeasure (ν Q))
    (ht : ∀ Q (ε : ℝ), 0 < ε → ∃ K : Set (LInf G), IsCompact K ∧
      ν Q Kᶜ ≤ ENNReal.ofReal ε)
    (hν : ∀ Q k (c : Fin k → G), (ν Q).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); (Q : Measure X)]))
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ Q, ∫⁻ z, ‖z‖ₑ ∂ν Q ≤ C)
    {n : ℕ} (hn : 0 < n) (y : Fin n → X) :
    (∫⁻ e, ⨆ p : G × G, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * boolSign (e i)‖ₑ
        ∂rademacherMeasure n) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * (2 * (C + ENNReal.ofReal M)) := by
  let Q := empiricalMeasure y
  have : IsProbabilityMeasure Q := isProbabilityMeasure_empiricalMeasure y hn
  let L (ξ : Fin n → ℝ) := multProcCenteredLInf Q
    (integrable_empiricalMeasure y (measurable_const : Measurable (fun _ : X => M)))
    hGM (fun i => (ξ i, y i))
  let Z (ξ : Fin n → ℝ) := (Real.sqrt n)⁻¹ * ∑ i, ξ i
  have hL : (∫⁻ ξ, ‖L ξ‖ₑ ∂gaussPi (Fin n)) ≤ C :=
    lintegral_norm_empirical_gaussian_bridge_le_allLaw hm measurable_const hGM ν
      hprob ht hν hCt hC hn y
  have hmean : ∀ f : G, |∫ x, (f : X → ℝ) x ∂Q| ≤ M := by
    intro f
    calc |∫ x, (f : X → ℝ) x ∂Q| ≤ ∫ x, |(f : X → ℝ) x| ∂Q := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f : X → ℝ)
      _ ≤ ∫ _x, M ∂Q := integral_mono
          (integrable_empiricalMeasure y (hm f f.2)).abs (integrable_const _) (hGM f f.2)
      _ = M := by simp
  have hmeanSub : ∀ p : G × G,
      ‖(∫ x, (p.1 : X → ℝ) x ∂Q) - ∫ x, (p.2 : X → ℝ) x ∂Q‖ₑ ≤
        2 * ENNReal.ofReal M := by
    intro p
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    exact (abs_sub _ _).trans (by linarith [hmean p.1, hmean p.2])
  have hdecomp : ∀ (p : G × G) ξ,
      (∑ i, ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * ξ i) =
      L ξ p.1 - L ξ p.2 + Z ξ *
        ((∫ x, (p.1 : X → ℝ) x ∂Q) - ∫ x, (p.2 : X → ℝ) x ∂Q) := by
    intro p ξ
    dsimp [L, Z]
    simp only [multProcCenteredLInf_apply, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  have hpt : ∀ ξ, (⨆ p : G × G, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * ξ i‖ₑ) ≤
        2 * ‖L ξ‖ₑ + (2 * ENNReal.ofReal M) * ‖Z ξ‖ₑ := by
    intro ξ
    refine iSup_le fun p => ?_
    rw [hdecomp]
    calc _ ≤ ‖L ξ p.1 - L ξ p.2‖ₑ + ‖Z ξ *
        ((∫ x, (p.1 : X → ℝ) x ∂Q) - ∫ x, (p.2 : X → ℝ) x ∂Q)‖ₑ := eNorm_add_le _ _
      _ ≤ 2 * ‖L ξ‖ₑ + ‖Z ξ‖ₑ * (2 * ENNReal.ofReal M) := by
        rw [eNorm_mul]
        exact add_le_add (LipschitzDonsker.enorm_apply_sub_le (L ξ) p.1 p.2)
          (mul_le_mul' le_rfl (hmeanSub p))
      _ = _ := by ring
  have hLm : Measurable (fun ξ : Fin n → ℝ => ‖L ξ‖ₑ) :=
    (continuous_multProcCenteredLInf_weights (integrable_empiricalMeasure y measurable_const)
      hGM y).measurable.eNorm
  have hGauss : (∫⁻ ξ, ⨆ p : G × G, ‖∑ i,
      ((Real.sqrt n)⁻¹ * ((p.1 : X → ℝ) (y i) - (p.2 : X → ℝ) (y i))) * ξ i‖ₑ
        ∂gaussPi (Fin n)) ≤ 2 * (C + ENNReal.ofReal M) := by
    calc _ ≤ ∫⁻ ξ, 2 * ‖L ξ‖ₑ + (2 * ENNReal.ofReal M) * ‖Z ξ‖ₑ
        ∂gaussPi (Fin n) := lintegral_mono hpt
      _ = 2 * (∫⁻ ξ, ‖L ξ‖ₑ ∂gaussPi (Fin n)) +
          (2 * ENNReal.ofReal M) * ∫⁻ ξ, ‖Z ξ‖ₑ ∂gaussPi (Fin n) := by
        rw [lintegral_add_left (hLm.const_mul 2),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ (by finiteness)]
      _ ≤ 2 * C + (2 * ENNReal.ofReal M) * 1 :=
        add_le_add (mul_le_mul' le_rfl hL)
          (mul_le_mul' le_rfl (normalized_gaussian_sum_abs_le_one hn))
      _ = _ := by ring
  exact (rademacher_gaussian_pair_family hG y).trans (mul_le_mul' le_rfl hGauss)

end EmpiricalProcess
