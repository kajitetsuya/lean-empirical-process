/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Defs
import EmpiricalProcess.Donsker.PreGaussianDonsker

/-!
# Rowwise population centering of L2 brackets

The bracket [l,u] maps to [l-Pu,u-Pl] at the SAME probability law. The map
gives the entropy step for corrected Theorem 2.8.10 of van der Vaart and
Wellner (2023), p. 265, without a mean-equicontinuity assumption. Endpoint
integrability is proper and rowwise; no uniform endpoint or envelope moment
bound is used.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

private theorem centered_bracket_width_le (P : Measure X) [IsProbabilityMeasure P]
    {l u : X → ℝ} (hl : MemLp l 2 P) (hu : MemLp u 2 P) :
    eLpNorm ((fun x => u x - ∫ y, l y ∂P) - (fun x => l x - ∫ y, u y ∂P)) 2 P ≤
      2 * eLpNorm (u - l) 2 P := by
  have he : (fun x => u x - ∫ y, l y ∂P) - (fun x => l x - ∫ y, u y ∂P) =
      (u - l) + (fun _ => ∫ y, u y ∂P - ∫ y, l y ∂P) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  calc eLpNorm ((u - l) + (fun _ => ∫ y, u y ∂P - ∫ y, l y ∂P)) 2 P ≤
      eLpNorm (u - l) 2 P + eLpNorm (fun _ : X => ∫ y, u y ∂P - ∫ y, l y ∂P) 2 P :=
        eLpNorm_add_le one_le_two
    _ = eLpNorm (u - l) 2 P + ‖∫ y, u y ∂P - ∫ y, l y ∂P‖ₑ := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
        ENNReal.one_rpow, mul_one]
    _ ≤ eLpNorm (u - l) 2 P + eLpNorm (u - l) 2 P :=
      add_le_add le_rfl (enorm_integral_sub_le_eLpNorm hu hl)
    _ = 2 * eLpNorm (u - l) 2 P := (two_mul _).symm

private theorem centered_cover (P : Measure X) [IsProbabilityMeasure P]
    (F : Set (X → ℝ)) (hF2 : ∀ f ∈ F, MemLp f 2 P) {ε : ℝ≥0∞} {n : ℕ}
    (b : Fin n → (X → ℝ) × (X → ℝ))
    (hb : IsBracketCover (L2Admissible P) (l2BracketSize P) ε F b) :
    IsBracketCover (L2Admissible P) (l2BracketSize P) (2 * ε)
      ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' F)
      (fun i => ((fun x => (b i).1 x - ∫ y, (b i).2 y ∂P),
        (fun x => (b i).2 x - ∫ y, (b i).1 y ∂P))) := by
  constructor
  · intro i
    obtain ⟨⟨hlm, hum, hl2, hu2⟩, hlu, hsize⟩ := hb.1 i
    have hli := hl2.integrable one_le_two
    have hui := hu2.integrable one_le_two
    have hmean : (∫ y, (b i).1 y ∂P) ≤ ∫ y, (b i).2 y ∂P :=
      integral_mono hli hui hlu
    refine ⟨⟨hlm.sub_const _, hum.sub_const _, hl2.sub (memLp_const _),
      hu2.sub (memLp_const _)⟩, ?_, ?_⟩
    · intro x
      have h := hlu x
      linarith
    · apply (centered_bracket_width_le P hl2 hu2).trans_lt
      simpa only [mul_comm, l2BracketSize] using
        ENNReal.mul_lt_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hsize
  · rintro g ⟨f, hf, rfl⟩
    obtain ⟨i, hlf, hfu⟩ := hb.2 f hf
    obtain ⟨hlm, hum, hl2, hu2⟩ := (hb.1 i).1
    have hfi := (hF2 f hf).integrable one_le_two
    have hli := hl2.integrable one_le_two
    have hui := hu2.integrable one_le_two
    have hlow := integral_mono hli hfi hlf
    have hupp := integral_mono hfi hui hfu
    refine ⟨i, (fun x => ?_), (fun x => ?_)⟩ <;> linarith [hlf x, hfu x]

/-- Population centering preserves an L2 bracket cover at a factor-two radius,
the rowwise entropy step for corrected Theorem 2.8.10 (van der Vaart and
Wellner (2023), p. 265). At the SAME probability law [l,u] maps to
[l-Pu,u-Pl]. Members and endpoints have proper L2 moments; endpoints may be
external. No uniform moment bound or control of the means across the index
set is assumed. Extended bracketing numbers and strict widths are retained. -/
theorem l2BracketingNumber_centeredClass_le (P : Measure X) [IsProbabilityMeasure P]
    (F : Set (X → ℝ)) (hF2 : ∀ f ∈ F, MemLp f 2 P) (ε : ℝ≥0∞) :
    l2BracketingNumber P (2 * ε)
      ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' F) ≤
        l2BracketingNumber P ε F := by
  unfold l2BracketingNumber bracketingNumber
  refine le_iInf₂ fun n ⟨b, hb⟩ => ?_
  exact iInf₂_le_of_le n ⟨_, centered_cover P F hF2 b hb⟩ le_rfl

/-- Population-centering entropy-integral comparison for the rowwise step in
corrected Theorem 2.8.10 (van der Vaart and Wellner (2023), p. 265):
J_centered(delta)<=2J_original(delta/2). The library integrand is the genuine
extended sqrt(1+log N) and bracket widths are strict. No constants grid or
uniform envelope-moment assumption is introduced. -/
theorem l2BracketingIntegral_centeredClass_le (P : Measure X) [IsProbabilityMeasure P]
    (F : Set (X → ℝ)) (hF2 : ∀ f ∈ F, MemLp f 2 P) (δ : ℝ) :
    l2BracketingIntegral P δ
      ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' F) ≤
        2 * l2BracketingIntegral P (δ / 2) F := by
  let H : ℝ → ℝ≥0∞ := fun s => entropyIntegrand (l2BracketingNumber P
    (ENNReal.ofReal s) ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' F))
  have he : 2 * (δ / 2) = δ := by ring
  calc
    l2BracketingIntegral P δ
      ((fun f : X → ℝ => fun x => f x - ∫ y, f y ∂P) '' F) =
        ENNReal.ofReal 2 * ∫⁻ s in Ioc 0 (δ / 2), H (2 * s) := by
      simpa only [he, l2BracketingIntegral, bracketingIntegral, H, l2BracketingNumber] using
        setLIntegral_Ioc_mul H (c := 2) (by norm_num) (δ / 2)
    _ ≤ ENNReal.ofReal 2 * l2BracketingIntegral P (δ / 2) F := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      apply entropyIntegrand_mono
      have h := l2BracketingNumber_centeredClass_le P F hF2 (ENNReal.ofReal s)
      rwa [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)] at h
    _ = _ := by rw [ENNReal.ofReal_ofNat]

end EmpiricalProcess
