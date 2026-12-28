/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable

/-!
# Glivenko–Cantelli classes in outer mean, without an envelope

* `IsGlivenkoCantelli.exists_lintegral_envelope`: the centered members of a Glivenko–Cantelli class have an integrable
  envelope.
* `IsGlivenkoCantelli.tendsto_outerLIntegral_empiricalSup`: the uniform deviation over a Glivenko–Cantelli class tends to
  zero in outer mean. No envelope is assumed.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {F : Set (𝒳 → ℝ)}

/-- A Glivenko–Cantelli class has an integrable envelope of its centered members. -/
theorem IsGlivenkoCantelli.exists_lintegral_envelope [IsProbabilityMeasure P]
    (hF : IsGlivenkoCantelli P F) :
    ∃ H : 𝒳 → ℝ≥0∞, Measurable H ∧ ∫⁻ x, H x ∂P ≠ ⊤ ∧ ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x := by
  refine ⟨measurableCover P fun x => ⨆ f ∈ F, ENNReal.ofReal |f x - ∫ z, f z ∂P|, measurable_measurableCover _ _, ?_,
    fun f hf x => ?_⟩
  · rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact hF.outerLIntegral_iSup_abs_sub_lt_top.ne
  · rw [Real.eNorm_eq_ofReal_abs]
    exact (le_iSup₂_of_le (f := fun f (_ : f ∈ F) => ENNReal.ofReal |f x - ∫ z, f z ∂P|) f hf le_rfl).trans
      (le_measurableCover P (fun x => ⨆ f ∈ F, ENNReal.ofReal |f x - ∫ z, f z ∂P|) x)

/-- For every Glivenko–Cantelli class, the uniform deviation tends to zero in outer mean. No envelope of the class is
assumed. -/
theorem IsGlivenkoCantelli.tendsto_outerLIntegral_empiricalSup [IsProbabilityMeasure P]
    (hF : IsGlivenkoCantelli P F) :
    Tendsto (fun n => outerLIntegral (Measure.pi fun _ : Fin n => P) (empiricalSup P F n)) atTop (𝓝 0) := by
  obtain ⟨H, hHm, hHi, hH⟩ := hF.exists_lintegral_envelope
  set N : Set 𝒳 := {x | H x = ⊤} with hN
  have hNm : MeasurableSet N := measurableSet_eq_fun hHm measurable_const
  have hN0 : P N = 0 := measure_eq_zero_iff_ae_notMem.2 ((ae_lt_top hHm hHi).mono fun x hx => hx.ne)
  have hNc : ∀ᵐ x ∂P, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  set c : (𝒳 → ℝ) → 𝒳 → ℝ := fun f => Nᶜ.indicator fun x => f x - ∫ y, f y ∂P with hc
  have hcx : ∀ f, ∀ x ∉ N, c f x = f x - ∫ y, f y ∂P := fun f x hx => Set.indicator_of_mem (show x ∈ Nᶜ from hx) _
  have hcae : ∀ f, c f =ᵐ[P] fun x => f x - ∫ y, f y ∂P := fun f => hNc.mono (hcx f)
  have hci : ∀ f ∈ F, Integrable (c f) P := fun f hf =>
    (integrable_congr (hcae f)).2 ((hF.1 f hf).sub (integrable_const _))
  have hc0 : ∀ f ∈ F, ∫ x, c f x ∂P = 0 := fun f hf => by
    rw [integral_congr_ae (hcae f), integral_sub (hF.1 f hf) (integrable_const _)]
    simp
  have hGC : IsGlivenkoCantelli P (c '' F) := by
    obtain ⟨-, Δ, hΔm, hΔ, hae⟩ := hF
    refine isGlivenkoCantelli_of_ae_le (by rintro _ ⟨f, hf, rfl⟩; exact hci f hf) hΔm ?_ hae
    filter_upwards [ae_forall_coord_of_ae hNc] with ω hω n
    refine iSup₂_le ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_trans ?_ (hΔ n ω)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empDev, hc0 f hf]
    · refine le_iSup₂_of_le (f := fun f (_ : f ∈ F) => ENNReal.ofReal |empDev P canonSample n f ω|) f hf
        (le_of_eq ?_)
      have h1 : ∑ i ∈ Finset.range n, c f (canonSample i ω) =
          ∑ i ∈ Finset.range n, f (canonSample i ω) - n * ∫ y, f y ∂P := by
        rw [Finset.sum_congr rfl fun i _ => hcx f (canonSample i ω) (hω i), Finset.sum_sub_distrib]
        simp
      have hn' : (n : ℝ) ≠ 0 := by positivity
      simp only [empDev]
      rw [hc0 f hf, h1, mul_sub, sub_zero, inv_mul_cancel_left₀ hn']
  have hE : ∀ g ∈ c '' F, ∀ x, |g x| ≤ (H x).toReal := by
    rintro _ ⟨f, hf, rfl⟩ x
    by_cases hx : x ∈ N
    · simp [hc, hx]
    · rw [hcx f x hx]
      have h1 := ENNReal.toReal_mono hx (hH f hf x)
      rwa [toReal_eNorm, Real.norm_eq_abs] at h1
  have hlim := (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi hGC.1
    (integrable_toReal_of_lintegral_ne_top hHm.aemeasurable hHi) hE).1 hGC
  refine hlim.congr fun n => ?_
  rw [outerLIntegral_eq_lintegral_measurableCover, outerLIntegral_eq_lintegral_measurableCover]
  have h2 : empiricalSup P (c '' F) n =ᵐ[Measure.pi fun _ : Fin n => P] empiricalSup P F n := by
    filter_upwards [Filter.eventually_all.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => P) i).ae hNc] with x hx
    unfold empiricalSup
    rw [iSup_image]
    refine iSup_congr fun f => iSup_congr fun hf => ?_
    rw [hc0 f hf]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [hcx f _ (hx i), sub_zero]
  exact lintegral_congr_ae ((measurableCover_mono_ae h2.le).antisymm (measurableCover_mono_ae h2.symm.le))

end EmpiricalProcess
