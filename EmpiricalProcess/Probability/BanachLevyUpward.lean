/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Lévy's upward theorem for Banach-valued random elements

Let `ℱ` be a filtration on a finite measure space `(Ω, μ)` and `ℱ_∞ = ⨆ₙ ℱₙ`. For every Bochner
integrable `f : Ω → E` with values in a real Banach space `E`,
`E[f | ℱₙ] → E[f | ℱ_∞]` almost everywhere, in the norm of `E`. For real `f` this is Mathlib's
`MeasureTheory.Integrable.tendsto_ae_condExp` (Lévy's upward theorem; see Williams (1991),
*Probability with Martingales*, Chapter 14, and Durrett (2019), *Probability: Theory and
Examples*, 5th ed., Section 4.6). The Banach-valued statement is treated in Hytönen, van Neerven,
Veraar and Weis (2016), *Analysis in Banach Spaces I*, Chapter 3 (martingales). These locators are
given at chapter or section level and were not checked against the sources.

## Main results

* `mul_measure_exists_le_condExp`: **Doob's maximal inequality** for the martingale
  `E[w | ℱₙ]` of a nonnegative integrable `w`, over all times:
  `δ μ{∃ n, δ ≤ E[w | ℱₙ]} ≤ ∫ w`.
* `ae_tendsto_condExp_of_approx`: if `f` can be approximated in `L¹` by functions `g` with
  `E[g | ℱₙ] → g` a.e., then `E[f | ℱₙ] → f` a.e.
* `ae_tendsto_condExp_of_stronglyMeasurable_iSup`: **Lévy's upward theorem** in a Banach space,
  for `ℱ_∞`-measurable `f`: `E[f | ℱₙ] → f` a.e.
* `ae_tendsto_condExp_iSup`: the same for every integrable `f`, with limit `E[f | ℱ_∞]`.

## Method

Indicators times vectors reduce to the real theorem, so the statement holds for `ℱ_∞`-simple
functions, and it passes to `L¹`-limits by the conditional Jensen inequality
`‖E[f − g | ℱₙ]‖ ≤ E[‖f − g‖ | ℱₙ]` (Mathlib's `norm_condExp_le`) and Doob's maximal inequality
for the real martingale `E[‖f − g‖ | ℱₙ]`. The induction principle is Mathlib's
`Integrable.induction` for `μ` restricted to `ℱ_∞`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Doob's maximal inequality over all times** for the martingale `E[w | ℱₙ]` of a nonnegative
`w`: `δ μ{∃ n, δ ≤ E[w | ℱₙ]} ≤ ∫ w` (see Williams (1991), *Probability with
Martingales*, Chapter 14; locator not checked against the source). No integrability is assumed: if
`w` is not integrable both sides are read with Mathlib's conventions (`E[w | ℱₙ] = 0` and
`∫ w = 0`), and the inequality still holds. -/
theorem mul_measure_exists_le_condExp [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {w : Ω → ℝ}
    (hw0 : 0 ≤ᵐ[μ] w) (δ : ℝ≥0) :
    (δ : ℝ≥0∞) * μ {ω | ∃ n, (δ : ℝ) ≤ μ[w | ℱ n] ω} ≤ ENNReal.ofReal (∫ ω, w ω ∂μ) := by
  set M : ℕ → Ω → ℝ := (fun n => μ[w | ℱ n])⁺ with hM
  have hsub : Submartingale M ℱ μ := (martingale_condExp w ℱ μ).submartingale.pos
  have hnn : 0 ≤ M := fun n ω => by simp [hM]
  have hMint : ∀ n, ∫ ω, M n ω ∂μ = ∫ ω, w ω ∂μ := by
    intro n
    have hc : 0 ≤ᵐ[μ] μ[w | ℱ n] := condExp_nonneg hw0
    have : M n =ᵐ[μ] μ[w | ℱ n] := hc.mono fun ω hω => by
      have hω' : 0 ≤ μ[w | ℱ n] ω := hω
      simp [hM, posPart_def, max_eq_left hω']
    rw [integral_congr_ae this, integral_condExp (ℱ.le n)]
  set A : ℕ → Set Ω := fun N => {ω | (δ : ℝ) ≤
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => M k ω}
  have hA : ∀ N, (δ : ℝ≥0∞) * μ (A N) ≤ ENNReal.ofReal (∫ ω, w ω ∂μ) := by
    intro N
    refine (maximal_ineq hsub hnn N).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hMint N]
    exact setIntegral_le_integral (hsub.integrable N) (Eventually.of_forall fun ω => hnn N ω)
  have hmono : Monotone A := by
    intro N N' hNN' ω hω
    refine (show (δ : ℝ) ≤ _ from hω).trans (Finset.sup'_mono _ ?_ _)
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have hsubset : {ω | ∃ n, (δ : ℝ) ≤ μ[w | ℱ n] ω} ⊆ ⋃ N, A N := by
    rintro ω ⟨n, hn⟩
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [A, mem_ofPred_eq]
    refine le_trans ?_ (Finset.le_sup' (fun k => M k ω) (Finset.self_mem_range_succ n))
    exact hn.trans (le_max_left _ _)
  calc (δ : ℝ≥0∞) * μ {ω | ∃ n, (δ : ℝ) ≤ μ[w | ℱ n] ω}
      ≤ (δ : ℝ≥0∞) * μ (⋃ N, A N) := by gcongr
    _ = ⨆ N, (δ : ℝ≥0∞) * μ (A N) := by rw [hmono.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ ENNReal.ofReal (∫ ω, w ω ∂μ) := iSup_le hA

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Closure step of Lévy's upward theorem.** If for every `η > 0` there is an integrable `g`
with `E[g | ℱₙ] → g` a.e. and `∫ ‖f − g‖ < η`, then `E[f | ℱₙ] → f` a.e. -/
theorem ae_tendsto_condExp_of_approx [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {f : Ω → E}
    (hf : Integrable f μ)
    (happrox : ∀ η : ℝ, 0 < η → ∃ g : Ω → E, Integrable g μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 (g ω))) ∧
      ∫ ω, ‖f ω - g ω‖ ∂μ < η) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (f ω)) := by
  -- For every `δ > 0`, a.e. eventually `‖E[f | ℱₙ] − f‖ < 3δ`.
  have key : ∀ δ : ℝ≥0, 0 < δ →
      μ {ω | ¬ ∀ᶠ n in atTop, ‖μ[f | ℱ n] ω - f ω‖ < 3 * δ} = 0 := by
    intro δ hδ
    set B := {ω | ¬ ∀ᶠ n in atTop, ‖μ[f | ℱ n] ω - f ω‖ < 3 * δ}
    suffices h : (δ : ℝ≥0∞) * μ B = 0 by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd (ENNReal.coe_eq_zero.1 h) hδ.ne'
      · exact h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    obtain ⟨g, hg, hgt, hfg⟩ := happrox (ε / 2) (by positivity)
    set w : Ω → ℝ := fun ω => ‖f ω - g ω‖
    have hw : Integrable w μ := (hf.sub hg).norm
    have hw0 : 0 ≤ᵐ[μ] w := Eventually.of_forall fun ω => norm_nonneg _
    have hgood : ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 (g ω)) ∧
        (∀ n, μ[f - g | ℱ n] ω = μ[f | ℱ n] ω - μ[g | ℱ n] ω) ∧
        ∀ n, ‖μ[f - g | ℱ n] ω‖ ≤ μ[w | ℱ n] ω := by
      have h1 : ∀ᵐ ω ∂μ, ∀ n, μ[f - g | ℱ n] ω = μ[f | ℱ n] ω - μ[g | ℱ n] ω :=
        ae_all_iff.2 fun n => condExp_sub hf hg _
      have h2 : ∀ᵐ ω ∂μ, ∀ n, ‖μ[f - g | ℱ n] ω‖ ≤ μ[w | ℱ n] ω :=
        ae_all_iff.2 fun n => norm_condExp_le (f - g)
      filter_upwards [hgt, h1, h2] with ω h0 h1 h2
      exact ⟨h0, h1, h2⟩
    set N := {ω | ¬ (Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 (g ω)) ∧
        (∀ n, μ[f - g | ℱ n] ω = μ[f | ℱ n] ω - μ[g | ℱ n] ω) ∧
        ∀ n, ‖μ[f - g | ℱ n] ω‖ ≤ μ[w | ℱ n] ω)}
    have hN : μ N = 0 := ae_iff.1 hgood
    set C₁ := {ω | ∃ n, (δ : ℝ) ≤ μ[w | ℱ n] ω}
    set C₂ := {ω | (δ : ℝ) ≤ w ω}
    have hB : B ⊆ N ∪ C₁ ∪ C₂ := by
      intro ω hω
      by_contra hc
      simp only [mem_union, not_or] at hc
      obtain ⟨⟨hωN, hω1⟩, hω2⟩ := hc
      have hωN' := not_not.1 hωN
      obtain ⟨ht, hsub, hjen⟩ := hωN'
      simp only [C₁, mem_ofPred_eq, not_exists, not_le] at hω1
      simp only [C₂, mem_ofPred_eq, not_le] at hω2
      apply hω
      have hev : ∀ᶠ n in atTop, ‖μ[g | ℱ n] ω - g ω‖ < δ := by
        have := (tendsto_iff_norm_sub_tendsto_zero.1 ht)
        exact this.eventually (gt_mem_nhds (by exact_mod_cast hδ))
      filter_upwards [hev] with n hn
      have e : μ[f | ℱ n] ω - f ω =
          μ[f - g | ℱ n] ω + (μ[g | ℱ n] ω - g ω) + (g ω - f ω) := by
        rw [hsub n]; abel
      rw [e]
      have h1 : ‖μ[f - g | ℱ n] ω‖ < δ := (hjen n).trans_lt (hω1 n)
      have h3 : ‖g ω - f ω‖ < δ := by rw [norm_sub_rev]; exact hω2
      calc ‖μ[f - g | ℱ n] ω + (μ[g | ℱ n] ω - g ω) + (g ω - f ω)‖
          ≤ ‖μ[f - g | ℱ n] ω‖ + ‖μ[g | ℱ n] ω - g ω‖ + ‖g ω - f ω‖ := norm_add₃_le
        _ < δ + δ + δ := by gcongr
        _ = 3 * δ := by ring
    have hC₁ : (δ : ℝ≥0∞) * μ C₁ ≤ ENNReal.ofReal (ε / 2) :=
      (mul_measure_exists_le_condExp ℱ hw0 δ).trans
        (ENNReal.ofReal_le_ofReal hfg.le)
    have hC₂ : (δ : ℝ≥0∞) * μ C₂ ≤ ENNReal.ofReal (ε / 2) := by
      have h := mul_meas_ge_le_integral_of_nonneg hw0 hw (δ : ℝ)
      have e : ENNReal.ofReal ((δ : ℝ) * μ.real C₂) = (δ : ℝ≥0∞) * μ C₂ := by
        rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_coe_nnreal]
      rw [← e]
      exact ENNReal.ofReal_le_ofReal (h.trans hfg.le)
    calc (δ : ℝ≥0∞) * μ B ≤ (δ : ℝ≥0∞) * (μ N + μ C₁ + μ C₂) := by
          gcongr
          exact (measure_mono hB).trans
            ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
      _ = (δ : ℝ≥0∞) * μ C₁ + (δ : ℝ≥0∞) * μ C₂ := by rw [hN]; ring
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hC₁ hC₂
      _ = 0 + ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, zero_add,
            ENNReal.ofReal_coe_nnreal]
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop,
      ‖μ[f | ℱ n] ω - f ω‖ < 3 * ((1 : ℝ≥0) / (k + 1) : ℝ≥0) := by
    refine ae_all_iff.2 fun k => ?_
    refine ae_iff.2 ?_
    have := key ((1 : ℝ≥0) / (k + 1)) (by positivity)
    simpa using this
  filter_upwards [hall] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  filter_upwards [hω k] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖μ[f | ℱ n] ω - f ω‖ < 3 * ((1 : ℝ≥0) / (k + 1) : ℝ≥0) := hn
    _ = 3 * (1 / ((k : ℝ) + 1)) := by push_cast; ring
    _ < 3 * (ε / 3) := by gcongr
    _ = ε := by ring

/-- **Lévy's upward theorem in a Banach space** (see Hytönen, van Neerven, Veraar and Weis
(2016), *Analysis in Banach Spaces I*, Chapter 3; locator not checked against the source). On
a finite measure space, for every integrable `f : Ω → E` into a real Banach space that is
measurable with respect to `ℱ_∞ = ⨆ₙ ℱₙ`,
`E[f | ℱₙ] → f` almost everywhere in norm. For real `f` this is Mathlib's
`MeasureTheory.Integrable.tendsto_ae_condExp`. No separability of `E` is assumed. -/
theorem ae_tendsto_condExp_of_stronglyMeasurable_iSup [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0)
    {f : Ω → E} (hf : Integrable f μ) (hfm : StronglyMeasurable[⨆ n, ℱ n] f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (f ω)) := by
  have hle : (⨆ n, ℱ n) ≤ m0 := iSup_le fun n => ℱ.le n
  set ν := μ.trim hle
  let P : (Ω → E) → Prop := fun g =>
    Integrable g μ → ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 (g ω))
  suffices h : ∀ ⦃g : Ω → E⦄, Integrable g ν → P g from h (hf.trim hle hfm) hf
  refine @Integrable.induction Ω E (⨆ n, ℱ n) _ ν P ?_ ?_ ?_ ?_
  · -- indicators of `ℱ_∞`-sets times vectors: the real theorem
    intro c s hs _ _
    set φ : Ω → ℝ := s.indicator fun _ => (1 : ℝ)
    set T : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight c
    have hTφ : (T ∘ φ) = s.indicator fun _ => c := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [T, φ, hω]
    have hφm : StronglyMeasurable[⨆ n, ℱ n] φ := stronglyMeasurable_const.indicator hs
    have hφi : Integrable φ μ := (integrable_const (1 : ℝ)).indicator (hle s hs)
    have hlim := hφi.tendsto_ae_condExp hφm
    have hcomm : ∀ᵐ ω ∂μ, ∀ n, T (μ[φ | ℱ n] ω) = μ[s.indicator fun _ => c | ℱ n] ω := by
      refine ae_all_iff.2 fun n => ?_
      have := T.comp_condExp_comm (m := ℱ n) hφi
      rw [hTφ] at this
      exact this
    filter_upwards [hlim, hcomm] with ω h1 h2
    have := (T.continuous.tendsto _).comp h1
    simp only [Function.comp_def, h2] at this
    convert this using 2
    exact (congrFun hTφ ω).symm
  · -- sums
    intro f g _ hf hg hPf hPg _
    have hf' := integrable_of_integrable_trim hle hf
    have hg' := integrable_of_integrable_trim hle hg
    have hadd : ∀ᵐ ω ∂μ, ∀ n, μ[f + g | ℱ n] ω = μ[f | ℱ n] ω + μ[g | ℱ n] ω :=
      ae_all_iff.2 fun n => condExp_add hf' hg' _
    filter_upwards [hPf hf', hPg hg', hadd] with ω h1 h2 h3
    simp only [h3, Pi.add_apply]
    exact h1.add h2
  · -- closedness in `L¹(ν)`
    refine isClosed_of_closure_subset fun f hf hfi => ?_
    refine ae_tendsto_condExp_of_approx ℱ hfi fun η hη => ?_
    obtain ⟨g, hgP, hfg⟩ := Metric.mem_closure_iff.1 hf η hη
    have hgi : Integrable (g : Ω → E) μ := integrable_of_integrable_trim hle (L1.integrable_coeFn g)
    refine ⟨g, hgi, hgP hgi, ?_⟩
    have hd : dist f g = ∫ ω, ‖f ω - g ω‖ ∂μ := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      have hae : ((f - g : Ω →₁[ν] E) : Ω → E) =ᵐ[ν] fun ω => f ω - g ω := Lp.coeFn_sub f g
      rw [integral_congr_ae (hae.mono fun ω hω => by rw [hω])]
      refine (integral_trim_ae hle ?_).symm
      exact ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g)).norm
    rw [← hd]
    exact hfg
  · -- almost-everywhere congruence
    intro f g hfg _ hPf hgi
    have hfg' : f =ᵐ[μ] g := ae_eq_of_ae_eq_trim hfg
    have hfi : Integrable f μ := hgi.congr hfg'.symm
    have hce : ∀ᵐ ω ∂μ, ∀ n, μ[f | ℱ n] ω = μ[g | ℱ n] ω :=
      ae_all_iff.2 fun n => condExp_congr_ae hfg'
    filter_upwards [hPf hfi, hce, hfg'] with ω h1 h2 h3
    simp only [← h2, ← h3]
    exact h1

/-- **Lévy's upward theorem in a Banach space**, for every `f : Ω → E` on a finite measure space:
`E[f | ℱₙ] → E[f | ℱ_∞]` almost everywhere in norm, `ℱ_∞ = ⨆ₙ ℱₙ`. No integrability is assumed:
for non-integrable `f` both sides are `0` by Mathlib's convention for `condExp`. -/
theorem ae_tendsto_condExp_iSup [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) (f : Ω → E) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[f | ℱ n] ω) atTop (𝓝 (μ[f | ⨆ n, ℱ n] ω)) := by
  have hle : (⨆ n, ℱ n) ≤ m0 := iSup_le fun n => ℱ.le n
  have h := ae_tendsto_condExp_of_stronglyMeasurable_iSup ℱ
    (integrable_condExp (μ := μ) (m := ⨆ n, ℱ n) (f := f))
    stronglyMeasurable_condExp
  have htower : ∀ᵐ ω ∂μ, ∀ n, μ[μ[f | ⨆ n, ℱ n] | ℱ n] ω = μ[f | ℱ n] ω :=
    ae_all_iff.2 fun n => condExp_condExp_of_le (le_iSup (fun n => (ℱ n : MeasurableSpace Ω)) n)
      hle
  filter_upwards [h, htower] with ω h1 h2
  simp only [h2] at h1
  exact h1

end EmpiricalProcess
