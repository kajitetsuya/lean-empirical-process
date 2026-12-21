/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.SourceUniformEntropy

/-!
# The source inside-sup covering entropy condition

The uniform entropy condition (2.5.1), van der Vaart and Wellner (2023),
p. 192, used in Theorem 2.8.3 (p. 262), places the supremum INSIDE the
integral and uses sqrt(log N) and open external L2 centers. Infinite counts
remain infinite. The added baseline needed for the library psi-inverse
convention is integrated only on a finite interval, never on (0,infinity).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X]

private noncomputable def logCoveringIntegrand (N : ℕ∞) : ℝ≥0∞ :=
  if N = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log (N.toNat : ℝ)))

private theorem entropyIntegrand_le_one_add_logCovering (N : ℕ∞) :
    entropyIntegrand N ≤ 1 + logCoveringIntegrand N := by
  by_cases hN : N = ⊤
  · simp [hN, entropyIntegrand, logCoveringIntegrand]
  lift N to ℕ using hN with n
  simp only [entropyIntegrand, logCoveringIntegrand, ENat.natCast_ne_top, ite_false,
    ENat.toNat_natCast]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.sqrt_one] using sqrt_add_le_add_sqrt zero_le_one (Real.log_nonneg hn1)

/-- The integrand in uniform entropy condition (2.5.1), van der Vaart and
Wellner (2023), p. 192, as used in Theorem 2.8.3 (p. 262).
The supremum runs over finitely discrete probability laws with positive
envelope norm. Open external centers are measurable finite-norm L2 classes.
The empty class has integrand zero; infinite covering counts remain infinite. -/
noncomputable def sourceInsideCoveringEntropyIntegrand (A : Set (X → ℝ))
    (hm : ∀ f ∈ A, Measurable f) (F : X → ℝ) (_hFm : Measurable F) (u : ℝ) : ℝ≥0∞ :=
  ⨆ (Q : Measure X) (hQ : IsFinitelyDiscrete Q) (_ : IsProbabilityMeasure Q)
    (_ : eLpNorm F 2 Q ≠ 0), logCoveringIntegrand (lpOpenCoveringNumber Q A
      (fun f hf => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (hm f hf)
        two_ne_zero ENNReal.ofNat_ne_top)) (u * (eLpNorm F 2 Q).toReal).toNNReal)

/-- The inside-sup sqrt(log N) entropy integral on (0,infinity) from
(2.5.1), van der Vaart and Wellner (2023), p. 192, and Theorem 2.8.3 (p. 262).
The laws and centers have the precise conventions stated in the integrand. -/
noncomputable def sourceInsideCoveringEntropyIntegral (A : Set (X → ℝ))
    (hm : ∀ f ∈ A, Measurable f) (F : X → ℝ) (hFm : Measurable F) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), sourceInsideCoveringEntropyIntegrand A hm F hFm u

/-- Finite-range comparison of the source INSIDE-sup sqrt(log N) condition
(2.5.1), van der Vaart and Wellner (2023), p. 192, with the outside-sup
sqrt(1+log N) covering integral of p. 330. The additive baseline is delta,
and is never integrated over (0,infinity). No exchange of supremum and
integral or multiplicative same-radius identification is asserted. -/
theorem finitelyDiscreteCoveringEntropyIntegral_le_sourceInside (A : Set (X → ℝ))
    (hm : ∀ f ∈ A, Measurable f) {F : X → ℝ} (hFm : Measurable F) (δ : ℝ) :
    finitelyDiscreteCoveringEntropyIntegral A hm F hFm δ ≤ ENNReal.ofReal δ +
      ∫⁻ u in Ioc (0 : ℝ) δ, sourceInsideCoveringEntropyIntegrand A hm F hFm u := by
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hP => iSup_le fun hF => ?_
  let hmem : ∀ f ∈ A, MemLp f 2 Q := fun f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      lt_top_iff_ne_top.2 (hQ.eLpNorm_ne_top (hm f hf) two_ne_zero ENNReal.ofNat_ne_top)
  calc measureCoveringEntropyIntegral A F Q hmem δ ≤
      ∫⁻ u in Ioc (0 : ℝ) δ, 1 + sourceInsideCoveringEntropyIntegrand A hm F hFm u := by
        refine lintegral_mono fun u => ?_
        refine (entropyIntegrand_le_one_add_logCovering _).trans (add_le_add le_rfl ?_)
        exact le_iSup_of_le Q (le_iSup_of_le hQ
          (le_iSup_of_le hP (le_iSup_of_le hF le_rfl)))
    _ = _ := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        sub_zero, one_mul]

/-- The literal inside-sup open-covering entropy condition (2.5.1),
van der Vaart and Wellner (2023), p. 192, implies continuity at zero of the
library outside-sup strict-packing integral used in Theorem 2.8.3 (p. 262).
The proof first restricts to (0,1], adds its finite baseline, then uses the
proved doubled-radius strict-packing/open-cover comparison and finite-entropy
continuity. No baseline is integrated over the full positive half-line. -/
theorem tendsto_uniformEntropyIntegral_of_sourceInsideCovering
    (A : Set (X → ℝ)) (hm : ∀ f ∈ A, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hJ : sourceInsideCoveringEntropyIntegral A hm F hFm ≠ ⊤) :
    Tendsto (uniformEntropyIntegral A F) (𝓝[>] 0) (𝓝 0) := by
  have hfinite : (∫⁻ u in Ioc (0 : ℝ) 1,
      sourceInsideCoveringEntropyIntegrand A hm F hFm u) ≠ ⊤ :=
    ne_top_of_le_ne_top hJ (lintegral_mono_set fun _ hu => hu.1)
  have hc : finitelyDiscreteCoveringEntropyIntegral A hm F hFm 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfinite⟩)
      (finitelyDiscreteCoveringEntropyIntegral_le_sourceInside A hm hFm 1)
  exact tendsto_uniformEntropyIntegral_zero_of_ne_top hFm
    (uniformEntropyIntegral_ne_top_of_covering A hm hFm hc)

end EmpiricalProcess
