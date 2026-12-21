/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.UniformEntropyProducts
import EmpiricalProcess.Literature.CubeRootPollardGeneral

/-!
# Product increments under single-class entropy

In the i.i.d. version of Cattaneo, Jansson and Nagasawa (2020), Supplement,
Lemma A.9, pp. 8–9, the local product moment bound follows from entropy of the
increments alone. We use strict packing and pointwise approximation as in the
library's uniform entropy form of the Pollard inequality. This supplies the fixed-center
hypothesis `hmaxP` of `condWeakConvOuterProb_bootLocProc_coordVec` before recentering.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {𝒳 E : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup E]

/-- The product bound used in Lemma A.9 of Cattaneo, Jansson and Nagasawa (2020),
Supplement, pp. 8–9, from an entropy bound at radius one half on the increment class.
The fourth moment of the envelope controls the radius of products. -/
theorem eventually_outerLIntegral_prodIncr_le_of_incrementEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {Θ : Set E} {θ0 : E} {r : ℕ → ℝ} {m : ℕ → E → 𝒳 → ℝ} (hm : ∀ n θ, Measurable (m n θ))
    {dbar : ℕ → ℝ → 𝒳 → ℝ} (hdm : ∀ n δ, Measurable (dbar n δ))
    (hd : ∀ n δ, ∀ θ ∈ Θ, ‖θ - θ0‖ ≤ δ → ∀ z, |m n θ z - m n θ0 z| ≤ dbar n δ z)
    (hd4 : ∀ R, 0 < R → ∀ᶠ n in atTop, Integrable (fun z => dbar n (R / r n) z ^ 4) P)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hent : ∀ R, 0 < R → ∀ᶠ n in atTop,
      uniformEntropyIntegral (incrClass Θ θ0 (m n) (R / r n)) (dbar n (R / r n)) (2 / 4) ≤
        ENNReal.ofReal J)
    (hsep : ∀ R, 0 < R → ∀ᶠ n in atTop, ∃ 𝓖 ⊆ incrClass Θ θ0 (m n) (R / r n), 𝓖.Countable ∧
      ∀ f ∈ incrClass Θ θ0 (m n) (R / r n), ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f z))) :
    ∀ R, 0 < R → ∀ᶠ n in atTop, outerLIntegral μ (fun ω =>
      ⨆ θ1 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n}, ⨆ θ2 ∈ {θ | θ ∈ Θ ∧ ‖θ - θ0‖ ≤ R / r n},
        ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i : Fin n, (m n θ1 (X i ω) - m n θ0 (X i ω)) *
          (m n θ2 (X i ω) - m n θ0 (X i ω)) -
          ∫ z, (m n θ1 z - m n θ0 z) * (m n θ2 z - m n θ0 z) ∂P|) ≤
        ENNReal.ofReal (2 * (1 + (rademacherConst : ℝ) * (8 * J)) *
          √((∫ z, dbar n (R / r n) z ^ 4 ∂P) / n)) := by
  refine eventually_outerLIntegral_prodIncr_le_of_productEntropy P hX hlawn hm hdm hd hd4
    (J := 8 * J) (by positivity) ?_ hsep
  intro R hR
  filter_upwards [hent R hR] with n hn
  let A := incrClass Θ θ0 (m n) (R / r n)
  let F := dbar n (R / r n)
  have ha : ∀ f ∈ A, Measurable f := by
    rintro _ ⟨θ, -, rfl⟩
    exact (hm n θ).sub (hm n θ0)
  have hf : ∀ f ∈ A, ∀ z, |f z| ≤ F z := by
    rintro _ ⟨θ, ⟨hθ, hδ⟩, rfl⟩
    exact hd n _ θ hθ hδ
  have h := uniformEntropyIntegral_image2_mul_le ha ha (hdm n _) (hdm n _) hf hf 2
  simp only [← sq] at h
  refine h.trans ((mul_le_mul_right (add_le_add hn hn) 4).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

end EmpiricalProcess.CubeRoot
