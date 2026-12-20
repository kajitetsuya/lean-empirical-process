/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.DeterminingClasses

/-!
# Characteristic functions and moment generating functions as determining classes

van der Vaart and Wellner (2023), Example 1.3.5 (ix) and (C) (pp. 18–19), in the forms with
countably many functionals used in the proof of Theorem 1.13.1 (iv), (v) (pp. 77–78), on a
finite-dimensional real inner product space `E` (for example `ℝᵏ = EuclideanSpace ℝ ι`).

## Main declarations

* `charFunTail`, `measureReal_abs_inner_gt_le_charFunTailBound`,
  `tendsto_charFunTailBound_atTop`: the Lévy tail functional `∫_{−a}^{a} φ_μ(s z) ds`,
  `a = 1/(m + 1)`, and the tail bound it gives.
* `tendsto_of_tendsto_charFun_dense`: **Example 1.3.5 (ix)** with countably many functionals:
  characteristic functions on a dense set and the tail functionals along an orthonormal basis.
  (Criterion (ix) itself is Mathlib's `ProbabilityMeasure.tendsto_iff_tendsto_charFun`, and (A)
  is Mathlib's `isTightMeasureSet_of_tendsto_charFun` with
  `ProbabilityMeasure.tendsto_of_tight_of_separatesPoints`.)
* `tendsto_of_isTightMeasureSet_of_forall_subseq`: tightness plus identification of the limits
  of convergent subsequences.
* `ext_of_integral_exp_inner_eq`: a finite measure is determined by its moment generating
  function on a ball around `0` (analytic continuation; Problem 1.3.14, p. 28).
* `tendsto_of_tendsto_integral_exp_inner`: **Example 1.3.5 (C)** for a given limit `L` with
  `∫ e^{⟨t, x⟩} dL < ∞` on a neighbourhood `G` of `0` and convergence on a set `T` dense in
  `G`.

## Deviations

* Convergence of characteristic functions on a dense set does not imply weak convergence
  (`φ_{δ_{2π n!}}(t) → 1` for every rational `t`), so the countable form of (ix) adds the tail
  functionals `charFunTail`; the book's proof of Theorem 1.13.1 (iv) avoids countability by
  uniform convergence on compacta instead.
* (C) is stated here for a given limit `L` (the form of Theorem 1.13.1 (v)); the book's
  assertion that every limit function `ψ` on `G` is the moment generating function of a unique
  `L` is `exists_tendsto_of_tendsto_lintegral_exp_inner` in `Weak.MomentGeneratingLimit` (for
  open `G`). The moment generating functions of `νₙ` are Bochner integrals, which take the
  value `0` where `e^{⟨t, ·⟩}` is not integrable; since the limits are positive, this only
  affects finitely many `n`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped RealInnerProductSpace BoundedContinuousFunction

/-! ### Characteristic functions on a countable dense set -/

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Lévy tail functional `∫_{−a}^{a} φ_μ(s z) ds` at `a = 1/(m + 1)`, where `φ_μ` is the
characteristic function of `μ`. It controls `μ{x : |⟨z, x⟩| > 2(m + 1)}`
(`measureReal_abs_inner_gt_le_charFunTailBound`). -/
noncomputable def charFunTail (μ : Measure E) (z : E) (m : ℕ) : ℂ :=
  ∫ s in -(1 / ((m : ℝ) + 1))..(1 / ((m : ℝ) + 1)), charFun μ (s • z)

/-- The bound `(m + 1) ‖2/(m + 1) − ∫_{−a}^{a} φ_μ(s z) ds‖`, `a = 1/(m + 1)`. -/
noncomputable def charFunTailBound (μ : Measure E) (z : E) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * ‖((2 / ((m : ℝ) + 1) : ℝ) : ℂ) - charFunTail μ z m‖

theorem charFunTailBound_eq (μ : Measure E) [IsFiniteMeasure μ] (z : E) (m : ℕ) :
    charFunTailBound μ z m = ((m : ℝ) + 1) *
      ‖∫ s in -(1 / ((m : ℝ) + 1))..(1 / ((m : ℝ) + 1)), (1 - charFun μ (s • z))‖ := by
  have hint : IntervalIntegrable (fun s : ℝ => charFun μ (s • z)) volume
      (-(1 / ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)) :=
    (continuous_charFun.comp (continuous_id.smul continuous_const)).intervalIntegrable _ _
  rw [charFunTailBound, intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, charFunTail]
  congr 3
  simp only [sub_neg_eq_add, Complex.real_smul, mul_one]
  push_cast
  ring

/-- Lévy's inequality in the form used for tightness (Problem 1.3.12, p. 28; Mathlib's
`measureReal_abs_inner_gt_le_integral_charFun`): `μ{|⟨z, x⟩| > 2(m + 1)}` is at most
`charFunTailBound μ z m`. -/
theorem measureReal_abs_inner_gt_le_charFunTailBound (μ : Measure E) [IsProbabilityMeasure μ]
    (z : E) (m : ℕ) :
    μ.real {x | 2 * ((m : ℝ) + 1) < |⟪z, x⟫|} ≤ charFunTailBound μ z m := by
  have h := measureReal_abs_inner_gt_le_integral_charFun (μ := μ) (a := z)
    (r := 2 * ((m : ℝ) + 1)) (by positivity)
  rw [charFunTailBound_eq]
  convert h using 3
  · field_simp
  · congr 1 <;> field_simp

/-- The tail bound of a fixed probability measure tends to `0` (continuity of the characteristic
function at `0`). -/
theorem tendsto_charFunTailBound_atTop (μ : Measure E) [IsProbabilityMeasure μ] (z : E) :
    Tendsto (fun m : ℕ => charFunTailBound μ z m) atTop (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ => 1 - charFun μ (s • z)) 0 :=
    (continuous_const.sub (continuous_charFun.comp (continuous_id.smul continuous_const)))
      |>.continuousAt
  have h0 : (fun s : ℝ => 1 - charFun μ (s • z)) 0 = 0 := by simp [charFun_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨M, fun m hm => ?_⟩
  have hm' : 1 / ((m : ℝ) + 1) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hM
  rw [charFunTailBound_eq, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbound : ∀ s ∈ uIoc (-(1 / ((m : ℝ) + 1))) (1 / ((m : ℝ) + 1)),
      ‖1 - charFun μ (s • z)‖ ≤ ε / 4 := by
    intro s hs
    have ha : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    rw [uIoc_of_le (by linarith)] at hs
    have hs' : |s| ≤ 1 / ((m : ℝ) + 1) := abs_le.2 ⟨hs.1.le, hs.2⟩
    have := hδε (x := s) (by rw [Real.dist_eq, sub_zero]; exact hs'.trans_lt hm')
    rw [dist_eq_norm, zero_smul, ← sub_zero (1 - charFun μ (s • z))] at this
    simpa [charFun_zero] using this.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |1 / ((m : ℝ) + 1) - -(1 / ((m : ℝ) + 1))| = 2 / ((m : ℝ) + 1) := by
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]; ring
  rw [hlen] at this
  calc ((m : ℝ) + 1) * ‖∫ s in -(1 / ((m : ℝ) + 1))..(1 / ((m : ℝ) + 1)),
        (1 - charFun μ (s • z))‖ ≤ ((m : ℝ) + 1) * (ε / 4 * (2 / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = ε / 2 := by field_simp; ring
    _ < ε := by linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_le_sum_abs_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ≤ ∑ j, |⟪b j, x⟫| := by
  conv_lhs => rw [← b.sum_repr x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, b.repr_apply_apply, b.orthonormal.1 j, mul_one, Real.norm_eq_abs]

/-- **Example 1.3.5 (ix)**, refined to countably many functionals (the form needed for
Theorem 1.13.1 (iv)): if the characteristic functions of `νₙ` converge to that of `L` on a dense
set `Q`, and the Lévy tail functionals `charFunTail` converge along the vectors of an orthonormal
basis for every `m`, then `νₙ → L` weakly. Convergence on a dense set alone does not suffice
(`φ_{δ_{2π n!}} → 1` on `ℚ`); the tail functionals supply the tightness that the book's
argument obtains from convergence at every `t`. -/
theorem tendsto_of_tendsto_charFun_dense {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Q : Set E} (hQ : Dense Q) {ν : ℕ → ProbabilityMeasure E} {L : ProbabilityMeasure E}
    (h1 : ∀ t ∈ Q, Tendsto (fun n => charFun (ν n : Measure E) t) atTop
      (𝓝 (charFun (L : Measure E) t)))
    (h2 : ∀ j m, Tendsto (fun n => charFunTail (ν n : Measure E) (b j) m) atTop
      (𝓝 (charFunTail (L : Measure E) (b j) m))) :
    Tendsto ν atTop (𝓝 L) := by
  refine tendsto_of_isTightMeasureSet_of_forall_ultrafilter ?_ fun U ρ hU hρ => ?_
  · have : IsTightMeasureSet (range fun n => (ν n : Measure E)) := by
      refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
      rw [ENNReal.tendsto_nhds_zero]
      intro ε' hε'
      obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε' := by
        rcases eq_or_ne ε' ⊤ with h' | h'
        · exact ⟨1, one_pos, h' ▸ le_top⟩
        · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h', (ENNReal.ofReal_toReal h').le⟩
      set k : ℕ := Fintype.card ι
      set η : ℝ := δ / (k + 1) with hηdef
      have hη : 0 < η := by positivity
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ j, charFunTailBound (L : Measure E) (b j) m < η :=
        ((Filter.eventually_all (ι := ι)).2 fun j =>
          (tendsto_charFunTailBound_atTop (L : Measure E) (b j)).eventually
            (gt_mem_nhds hη)).exists
      set R : ℝ := 2 * ((m : ℝ) + 1)
      have hR : 0 < R := by positivity
      have hsub : ∀ r, (k + 1) * R ≤ r →
          {x : E | r < ‖x‖} ⊆ ⋃ j, {x | R < |⟪b j, x⟫|} := by
        intro r hr x hx
        by_contra hno
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hno
        have : ‖x‖ ≤ r := by
          calc ‖x‖ ≤ ∑ j, |⟪b j, x⟫| := norm_le_sum_abs_inner b x
            _ ≤ ∑ _j : ι, R := Finset.sum_le_sum fun j _ => hno j
            _ = k * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ r := by nlinarith
        exact absurd hx (not_lt.2 this)
      set G : ℕ → ENNReal := fun n =>
        ENNReal.ofReal (∑ j, charFunTailBound (ν n : Measure E) (b j) m)
      have hG : Tendsto G atTop
          (𝓝 (ENNReal.ofReal (∑ j, charFunTailBound (L : Measure E) (b j) m))) := by
        refine ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun j _ => ?_)
        exact ((tendsto_const_nhds.sub (h2 j m)).norm).const_mul _
      have hlim : ENNReal.ofReal (∑ j, charFunTailBound (L : Measure E) (b j) m) ≤ ε' := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) hδε
        calc ∑ j, charFunTailBound (L : Measure E) (b j) m ≤ ∑ _j : ι, η :=
              Finset.sum_le_sum fun j _ => (hm j).le
          _ = k * η := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ δ := by
              rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith
      filter_upwards [eventually_ge_atTop ((k + 1) * R)] with r hr
      calc limsup (fun n => (ν n : Measure E) {x | r < ‖x‖}) atTop ≤ limsup G atTop := by
            refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
            calc (ν n : Measure E) {x | r < ‖x‖}
                ≤ ∑ j, (ν n : Measure E) {x | R < |⟪b j, x⟫|} :=
                  (measure_mono (hsub r hr)).trans (measure_iUnion_fintype_le _ _)
              _ ≤ ∑ j, ENNReal.ofReal (charFunTailBound (ν n : Measure E) (b j) m) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [← ofReal_measureReal]
                  exact ENNReal.ofReal_le_ofReal
                    (measureReal_abs_inner_gt_le_charFunTailBound _ (b j) m)
              _ = G n := (ENNReal.ofReal_sum_of_nonneg fun j _ => by
                    unfold charFunTailBound; positivity).symm
        _ = _ := hG.limsup_eq
        _ ≤ ε' := hlim
    simpa [range] using this
  · refine Subtype.ext (Measure.ext_of_charFun (μ := (ρ : Measure E)) (ν := (L : Measure E))
      (Continuous.ext_on hQ continuous_charFun continuous_charFun fun t ht => ?_))
    have h3 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hρ
      (BoundedContinuousFunction.innerProbChar t)
    simp_rw [← charFun_eq_integral_innerProbChar] at h3
    exact tendsto_nhds_unique h3 ((h1 t ht).mono_left hU)

end CharFun

section Subseq

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

/-- The subsequence form of `tendsto_of_isTightMeasureSet_of_forall_ultrafilter`: a tight
sequence converges to `μ₀` if every weakly convergent subsequence has limit `μ₀`. -/
theorem tendsto_of_isTightMeasureSet_of_forall_subseq {μ : ℕ → ProbabilityMeasure E}
    (h_tight : IsTightMeasureSet {x | ∃ n, (μ n : Measure E) = x}) {μ₀ : ProbabilityMeasure E}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure E,
      Tendsto (μ ∘ φ) atTop (𝓝 ν) → ν = μ₀) :
    Tendsto μ atTop (𝓝 μ₀) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  refine tendsto_of_isTightMeasureSet_of_forall_ultrafilter h_tight fun U ν hU hν => ?_
  have hc : MapClusterPt ν atTop μ :=
    ⟨ne_bot_of_le_ne_bot (Ultrafilter.neBot (U.map μ)).ne (le_inf hν (map_mono hU))⟩
  obtain ⟨ψ, hψ, hψt⟩ := hc.tendsto_subseq
  exact h ψ hψ ν hψt

end Subseq

/-! ### Moment generating functions on a neighbourhood of `0` -/

section MGF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniqueness of the moment generating function** (Example 1.3.5 (C), Problem 1.3.14,
p. 28): two finite measures on a finite-dimensional inner product space whose moment generating
functions `t ↦ ∫ exp⟨t, x⟩` are finite and equal on a ball around `0` are equal. The proof is
the "analytic continuation" of p. 78, one direction at a time: for each `u`, the complex moment
generating functions of `⟨u, ·⟩` are analytic on a vertical strip around the imaginary axis and
agree on a real interval, so they agree at `i`, which gives equality of the characteristic
functions. (The book's hint to Problem 1.3.14 continues the multivariate transform instead.) -/
theorem ext_of_integral_exp_inner_eq {π₁ π₂ : Measure E} [IsFiniteMeasure π₁]
    [IsFiniteMeasure π₂] {a : ℝ} (ha : 0 < a)
    (h₁ : ∀ t : E, ‖t‖ < a → Integrable (fun x => Real.exp ⟪t, x⟫) π₁)
    (h₂ : ∀ t : E, ‖t‖ < a → Integrable (fun x => Real.exp ⟪t, x⟫) π₂)
    (h : ∀ t : E, ‖t‖ < a → ∫ x, Real.exp ⟪t, x⟫ ∂π₁ = ∫ x, Real.exp ⟪t, x⟫ ∂π₂) :
    π₁ = π₂ := by
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 := h 0 (by simpa using ha)
    simp only [inner_zero_left, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h0
    rw [charFun_zero, charFun_zero, h0]
  set X : E → ℝ := fun x => ⟪u, x⟫ with hXdef
  have hXm : Measurable X := by fun_prop
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  set a' : ℝ := a / ‖u‖
  have ha' : 0 < a' := div_pos ha hu'
  have hsmall : ∀ s : ℝ, |s| < a' → ‖s • u‖ < a := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs]
    rwa [lt_div_iff₀ hu'] at hs
  have hexp : ∀ s : ℝ, ∀ x, Real.exp (s * X x) = Real.exp ⟪s • u, x⟫ := fun s x => by
    simp [X, real_inner_smul_left]
  have hI : ∀ π : Measure E, (∀ t : E, ‖t‖ < a → Integrable (fun x => Real.exp ⟪t, x⟫) π) →
      Ioo (-a') a' ⊆ interior (integrableExpSet X π) := by
    intro π hπ
    refine interior_maximal (fun s hs => ?_) isOpen_Ioo
    show Integrable (fun x => Real.exp (s * X x)) π
    simp_rw [hexp]
    exact hπ _ (hsmall s (abs_lt.2 hs))
  set S : Set ℂ := {z | z.re ∈ Ioo (-a') a'}
  have hS1 : AnalyticOnNhd ℂ (complexMGF X π₁) S :=
    analyticOnNhd_complexMGF.mono fun z hz => hI π₁ h₁ hz
  have hS2 : AnalyticOnNhd ℂ (complexMGF X π₂) S :=
    analyticOnNhd_complexMGF.mono fun z hz => hI π₂ h₂ hz
  have hSc : IsPreconnected S :=
    ((convex_Ioo (-a') a').linear_preimage Complex.reLm).isPreconnected
  have h0S : (0 : ℂ) ∈ S := by simp [S, ha']
  have hreal : ∀ x : ℝ, |x| < a' → complexMGF X π₁ x = complexMGF X π₂ x := by
    intro x hx
    rw [complexMGF_ofReal, complexMGF_ofReal]
    congr 1
    simp only [mgf]
    simp_rw [hexp]
    exact h _ (hsmall x hx)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF X π₁ z = complexMGF X π₂ z := by
    have h_real : ∃ᶠ x : ℝ in 𝓝[≠] 0, complexMGF X π₁ x = complexMGF X π₂ x := by
      refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
      have : ∀ᶠ x : ℝ in 𝓝 0, |x| < a' := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha'] with x hx
        simpa [Metric.mem_ball, Real.dist_eq] using hx
      filter_upwards [this] with x hx using hreal x hx
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
    refine ⟨fun n => xs n, ?_, fun n => hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · simpa using (Filter.tendsto_ofReal_iff.2 hx_tendsto.1)
    · simpa using hx_tendsto.2
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hS1 hS2 hSc h0S hfreq
  have hI1 : ((1 : ℝ) : ℂ) * Complex.I ∈ S := by simp [S, ha']
  have h1 := heq hI1
  rw [complexMGF_mul_I hXm.aemeasurable, complexMGF_mul_I hXm.aemeasurable] at h1
  have hc : ∀ π : Measure E, charFun (π.map X) 1 = charFun π u := fun π => by
    rw [charFun_apply, charFun_apply, integral_map hXm.aemeasurable (by fun_prop)]
    congr 1
    ext x
    simp [X, real_inner_comm]
  rwa [hc, hc] at h1

omit [MeasurableSpace E] [BorelSpace E] in
/-- Finitely many points of a set `T` that is dense in a neighbourhood of `0` whose exponentials
dominate `exp(ρ₀ ‖x‖)`: points near `±(c/2) bⱼ` for an orthonormal basis `b`. -/
theorem exists_exp_norm_le_sum_exp_inner [Nontrivial E] {G T : Set E} (hG : G ∈ 𝓝 0)
    (hGT : G ⊆ closure T) :
    ∃ (ρ₀ : ℝ) (v : Fin (Module.finrank ℝ E) × Bool → E), 0 < ρ₀ ∧ Metric.ball 0 ρ₀ ⊆ G ∧
      (∀ i, v i ∈ T) ∧ ∀ x : E, Real.exp (ρ₀ * ‖x‖) ≤ ∑ i, Real.exp ⟪v i, x⟫ := by
  classical
  set b := stdOrthonormalBasis ℝ E
  set d : ℕ := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨c, hc, hcG⟩ := Metric.mem_nhds_iff.1 hG
  set w : Fin d × Bool → E := fun i => ((if i.2 then 1 else -1 : ℝ) * (c / 2)) • b i.1
  have hw : ∀ i, w i ∈ closure T := by
    intro i
    refine hGT (hcG ?_)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, b.orthonormal.1 i.1, mul_one, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < c / 2)]
    split_ifs <;> norm_num <;> linarith
  have hv : ∀ i, ∃ v ∈ T, dist (w i) v < c / (4 * d) := fun i =>
    Metric.mem_closure_iff.1 (hw i) _ (by positivity)
  choose v hvT hvw using hv
  refine ⟨c / (4 * d), v, by positivity, fun x hx => hcG ?_, hvT, fun x => ?_⟩
  · rw [Metric.mem_ball] at hx ⊢
    refine hx.trans_le ?_
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |⟪b j, x⟫|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  set i : Fin d × Bool := (j, decide (0 ≤ ⟪b j, x⟫))
  have hnorm : ‖x‖ ≤ d * |⟪b j, x⟫| := by
    calc ‖x‖ ≤ ∑ j, |⟪b j, x⟫| := norm_le_sum_abs_inner b x
      _ ≤ ∑ _j : Fin d, |⟪b j, x⟫| := Finset.sum_le_sum fun j' _ => hj j' (Finset.mem_univ _)
      _ = d * |⟪b j, x⟫| := by simp
  have hwx : ⟪w i, x⟫ = c / 2 * |⟪b j, x⟫| := by
    simp only [w, i, real_inner_smul_left]
    by_cases h0 : 0 ≤ ⟪b j, x⟫
    · simp [h0, abs_of_nonneg h0]
    · simp [h0, abs_of_neg (not_le.1 h0)]
  have hvx : ⟪w i, x⟫ - c / (4 * d) * ‖x‖ ≤ ⟪v i, x⟫ := by
    have h1 : |⟪v i - w i, x⟫| ≤ ‖v i - w i‖ * ‖x‖ := abs_real_inner_le_norm _ _
    have h2 : ‖v i - w i‖ ≤ c / (4 * d) := by
      rw [← dist_eq_norm, dist_comm]; exact (hvw i).le
    have h3 : ⟪v i, x⟫ = ⟪w i, x⟫ + ⟪v i - w i, x⟫ := by rw [inner_sub_left]; ring
    have h4 : ‖v i - w i‖ * ‖x‖ ≤ c / (4 * d) * ‖x‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith [neg_abs_le ⟪v i - w i, x⟫]
  have hρx : c / (4 * d) * ‖x‖ ≤ ⟪v i, x⟫ := by
    have : c / (4 * d) * ‖x‖ ≤ c / 2 * |⟪b j, x⟫| - c / (4 * d) * ‖x‖ := by
      have h5 : c / (4 * d) * ‖x‖ ≤ c / (4 * d) * (d * |⟪b j, x⟫|) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      have h6 : c / (4 * d) * (d * |⟪b j, x⟫|) = c / 4 * |⟪b j, x⟫| := by field_simp
      nlinarith [abs_nonneg ⟪b j, x⟫]
    linarith
  calc Real.exp (c / (4 * d) * ‖x‖) ≤ Real.exp ⟪v i, x⟫ := Real.exp_le_exp.2 hρx
    _ ≤ ∑ i, Real.exp ⟪v i, x⟫ :=
      Finset.single_le_sum (f := fun i => Real.exp ⟪v i, x⟫) (fun _ _ => (Real.exp_pos _).le)
        (Finset.mem_univ i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A sequence of real integrals of `exp` that converges to a positive limit is eventually the
integral of an integrable function. -/
theorem eventually_integrable_of_tendsto_integral_exp {ν : ℕ → Measure E} {f : E → ℝ} {c : ℝ}
    (hc : 0 < c) (h : Tendsto (fun n => ∫ x, Real.exp (f x) ∂ν n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, Integrable (fun x => Real.exp (f x)) (ν n) := by
  filter_upwards [h.eventually (lt_mem_nhds hc)] with n hn
  by_contra hni
  rw [integral_undef hni] at hn
  exact lt_irrefl 0 hn

/-- **Example 1.3.5 (C)** (pp. 18–19), for a given limit and with convergence on a dense set:
let `G` be a neighbourhood of `0` and `T ⊆ G` dense in `G`. If `∫ exp⟨t, x⟩ dL(x) < ∞` for
`t ∈ G` and `∫ exp⟨t, x⟩ dνₙ(x) → ∫ exp⟨t, x⟩ dL(x)` for every `t ∈ T`, then `νₙ → L` weakly.
With `T = G` this is the book's (C) when the limit function is the moment generating function of
a given `L` (the form used in Theorem 1.13.1 (v)); the existence of `L` for an arbitrary limit
function `ψ` is `exists_tendsto_of_tendsto_integral_exp_inner` in
`Weak.MomentGeneratingLimit` (for open `G`, with eventual integrability). A countable `T` is
what the proof of Theorem 1.13.1 (v) needs
("the argument based on analytic continuation works for a countable dense set", p. 78). -/
theorem tendsto_of_tendsto_integral_exp_inner {G T : Set E} (hG : G ∈ 𝓝 0) (hTG : T ⊆ G)
    (hGT : G ⊆ closure T) {ν : ℕ → ProbabilityMeasure E} {L : ProbabilityMeasure E}
    (hL : ∀ t ∈ G, Integrable (fun x => Real.exp ⟪t, x⟫) (L : Measure E))
    (h : ∀ t ∈ T, Tendsto (fun n => ∫ x, Real.exp ⟪t, x⟫ ∂(ν n : Measure E)) atTop
      (𝓝 (∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E)))) :
    Tendsto ν atTop (𝓝 L) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hνL : ∀ n, ν n = L := fun n => by
      refine Subtype.ext (Measure.ext fun s hs => ?_)
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
        simp [this]
    rw [show ν = fun _ => L from funext hνL]
    exact tendsto_const_nhds
  obtain ⟨ρ₀, v, hρ₀, hball, hvT, hvb⟩ := exists_exp_norm_le_sum_exp_inner hG hGT
  set H : E → ℝ := fun x => ∑ i, Real.exp ⟪v i, x⟫ with hHdef
  have hH0 : ∀ x, 0 ≤ H x := fun x => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  have hHc : Continuous H := by fun_prop
  have hHL : Integrable H (L : Measure E) := integrable_finsetSum _ fun i _ => hL _ (hTG (hvT i))
  set C : ℝ := ∫ x, H x ∂(L : Measure E)
  have hev : ∀ᶠ n in atTop, Integrable H (ν n : Measure E) := by
    have := (Filter.eventually_all (ι := Fin (Module.finrank ℝ E) × Bool)).2 fun i =>
      eventually_integrable_of_tendsto_integral_exp (integral_exp_pos (hL _ (hTG (hvT i))))
        (h _ (hvT i))
    filter_upwards [this] with n hn using integrable_finsetSum _ fun i _ => hn i
  have hHν : Tendsto (fun n => ∫ x, H x ∂(ν n : Measure E)) atTop (𝓝 C) := by
    have hsum : Tendsto (fun n => ∑ i, ∫ x, Real.exp ⟪v i, x⟫ ∂(ν n : Measure E)) atTop
        (𝓝 (∑ i, ∫ x, Real.exp ⟪v i, x⟫ ∂(L : Measure E))) :=
      tendsto_finsetSum _ fun i _ => h _ (hvT i)
    rw [show C = ∑ i, ∫ x, Real.exp ⟪v i, x⟫ ∂(L : Measure E) from
      integral_finsetSum _ fun i _ => hL _ (hTG (hvT i))]
    refine hsum.congr' ?_
    have := (Filter.eventually_all (ι := Fin (Module.finrank ℝ E) × Bool)).2 fun i =>
      eventually_integrable_of_tendsto_integral_exp (integral_exp_pos (hL _ (hTG (hvT i))))
        (h _ (hvT i))
    filter_upwards [this] with n hn
    exact (integral_finsetSum _ fun i _ => hn i).symm
  -- domination of `exp⟨t, ·⟩` for `‖t‖ ≤ ρ₀ / 2`
  have hdom : ∀ t : E, ‖t‖ ≤ ρ₀ / 2 → ∀ x, Real.exp ⟪t, x⟫ ^ 2 ≤ H x := by
    intro t ht x
    rw [← Real.exp_natCast_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) (hvb x)
    have := real_inner_le_norm t x
    have : ‖t‖ * ‖x‖ ≤ ρ₀ / 2 * ‖x‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    push_cast
    linarith
  have hdom1 : ∀ t : E, ‖t‖ ≤ ρ₀ / 2 → ∀ x, Real.exp ⟪t, x⟫ ≤ 1 + H x := by
    intro t ht x
    by_cases h1 : Real.exp ⟪t, x⟫ ≤ 1
    · linarith [hH0 x]
    · have := hdom t ht x
      nlinarith
  have hintH : ∀ π : Measure E, IsFiniteMeasure π → Integrable H π → ∀ t : E, ‖t‖ ≤ ρ₀ / 2 →
      Integrable (fun x => Real.exp ⟪t, x⟫) π := fun π _ hπ t ht =>
    ((integrable_const 1).add hπ).mono' (by fun_prop)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdom1 t ht x)
  refine tendsto_of_isTightMeasureSet_of_forall_subseq ?_ fun φ hφ ρ hρ => ?_
  · -- tightness through the exponential Markov inequality
    have : IsTightMeasureSet (range fun n => (ν n : Measure E)) := by
      refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
      have hmarkov : ∀ r : ℝ, ∀ᶠ n in atTop, (ν n : Measure E) {x | r < ‖x‖} ≤
          ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * ∫ x, H x ∂(ν n : Measure E)) := by
        intro r
        filter_upwards [hev] with n hn
        have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hH0) hn
          (Real.exp (ρ₀ * r))
        have h2 : (ν n : Measure E).real {x | r < ‖x‖} ≤
            (ν n : Measure E).real {x | Real.exp (ρ₀ * r) ≤ H x} :=
          measureReal_mono fun x hx => (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (le_of_lt hx) hρ₀.le)).trans (hvb x)
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
        nlinarith [Real.exp_pos (ρ₀ * r)]
      have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * C)) atTop
          (𝓝 0) := by
        have : Tendsto (fun r : ℝ => Real.exp (-(ρ₀ * r)) * C) atTop (𝓝 (0 * C)) :=
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.const_mul_atTop hρ₀)).mul_const C
        simpa using ENNReal.tendsto_ofReal this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun r => zero_le) fun r => ?_
      calc limsup (fun n => (ν n : Measure E) {x | r < ‖x‖}) atTop
          ≤ limsup (fun n => ENNReal.ofReal (Real.exp (-(ρ₀ * r)) *
              ∫ x, H x ∂(ν n : Measure E))) atTop := limsup_le_limsup (hmarkov r)
        _ = ENNReal.ofReal (Real.exp (-(ρ₀ * r)) * C) :=
            (ENNReal.tendsto_ofReal (hHν.const_mul _)).limsup_eq
    simpa [range] using this
  · -- identification of the limit through the moment generating function
    set ν' : ℕ → ProbabilityMeasure E := ν ∘ φ
    have hopen : ∀ O : Set E, IsOpen O →
        (ρ : Measure E) O ≤ atTop.liminf fun i => (ν' i : Measure E) O :=
      fun O hO => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ hO
    have hev' : ∀ᶠ i in atTop, Integrable H (ν' i : Measure E) := hφ.tendsto_atTop.eventually hev
    have hHν' : Tendsto (fun i => ∫ x, H x ∂(ν' i : Measure E)) atTop (𝓝 C) :=
      hHν.comp hφ.tendsto_atTop
    -- `H` is `ρ`-integrable with `∫ H dρ ≤ C`
    have hlin : ∫⁻ x, ENNReal.ofReal (H x) ∂(ρ : Measure E) ≤ ENNReal.ofReal C := by
      refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hHc hH0
        hopen).trans (le_of_eq ?_)
      refine Tendsto.liminf_eq ((ENNReal.tendsto_ofReal hHν').congr' ?_)
      filter_upwards [hev'] with i hi
      exact ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hH0)
    have hHρ : Integrable H (ρ : Measure E) :=
      ⟨hHc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hH0)).2
        (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
    set Cρ : ℝ := ∫ x, H x ∂(ρ : Measure E)
    -- truncation of `exp⟨t, ·⟩` at level `K`
    have htrunc : ∀ t : E, ‖t‖ ≤ ρ₀ / 2 → ∀ K : ℝ, 0 < K → ∀ x,
        |Real.exp ⟪t, x⟫ - min (Real.exp ⟪t, x⟫) K| ≤ H x / K := by
      intro t ht K hK x
      rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), le_div_iff₀ hK]
      by_cases hle : Real.exp ⟪t, x⟫ ≤ K
      · rw [min_eq_left hle, sub_self, zero_mul]; exact hH0 x
      · rw [min_eq_right (not_le.1 hle).le]
        have := hdom t ht x
        have hpos := Real.exp_pos ⟪t, x⟫
        nlinarith [not_le.1 hle]
    have hTeq : ∀ t ∈ T, ‖t‖ < ρ₀ / 2 →
        ∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) = ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E) := by
      intro t htT ht
      set M : ℝ := ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E)
      have hint : ∀ π : Measure E, IsFiniteMeasure π → Integrable H π →
          ∀ K : ℝ, 0 < K → |∫ x, Real.exp ⟪t, x⟫ ∂π - ∫ x, min (Real.exp ⟪t, x⟫) K ∂π| ≤
            (∫ x, H x ∂π) / K := by
        intro π _ hπ K hK
        have he := hintH π inferInstance hπ t ht.le
        have hm : Integrable (fun x => min (Real.exp ⟪t, x⟫) K) π :=
          he.mono' (by fun_prop) (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le hK.le)]
            exact min_le_left _ _)
        rw [← integral_sub he hm, ← integral_div]
        exact (abs_integral_le_integral_abs).trans (integral_mono (he.sub hm).abs (hπ.div_const K)
          (htrunc t ht.le K hK))
      have hK : ∀ K : ℝ, 0 < K → |∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) - M| ≤ (Cρ + C) / K := by
        intro K hK
        set fK : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
          ⟨fun x => min (Real.exp ⟪t, x⟫) K, by fun_prop⟩ K fun x y => by
            simp only [ContinuousMap.coe_mk, Real.dist_eq]
            have h1 := min_le_right (Real.exp ⟪t, x⟫) K
            have h2 := min_le_right (Real.exp ⟪t, y⟫) K
            have h3 := le_min (Real.exp_pos ⟪t, x⟫).le hK.le
            have h4 := le_min (Real.exp_pos ⟪t, y⟫).le hK.le
            rw [abs_le]; constructor <;> linarith
        have hfK : ∀ x, fK x = min (Real.exp ⟪t, x⟫) K := fun x => rfl
        have hconvK : Tendsto (fun i => ∫ x, fK x ∂(ν' i : Measure E)) atTop
            (𝓝 (∫ x, fK x ∂(ρ : Measure E))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ) fK
        have hconvM : Tendsto (fun i => ∫ x, Real.exp ⟪t, x⟫ ∂(ν' i : Measure E)) atTop (𝓝 M) :=
          (h t htT).comp hφ.tendsto_atTop
        have hlim : Tendsto (fun i => Cρ / K + (|∫ x, fK x ∂(ρ : Measure E) -
            ∫ x, fK x ∂(ν' i : Measure E)| + (∫ x, H x ∂(ν' i : Measure E)) / K +
            |∫ x, Real.exp ⟪t, x⟫ ∂(ν' i : Measure E) - M|)) atTop
            (𝓝 (Cρ / K + (|∫ x, fK x ∂(ρ : Measure E) - ∫ x, fK x ∂(ρ : Measure E)| + C / K +
              |M - M|))) :=
          tendsto_const_nhds.add ((((tendsto_const_nhds.sub hconvK).abs).add
            (hHν'.div_const K)).add ((hconvM.sub tendsto_const_nhds).abs))
        simp only [sub_self, abs_zero, zero_add, add_zero] at hlim
        rw [show (Cρ + C) / K = Cρ / K + C / K by ring]
        refine ge_of_tendsto hlim ?_
        filter_upwards [hev'] with i hi
        have h1 := hint (ρ : Measure E) inferInstance hHρ K hK
        have h2 := hint (ν' i : Measure E) inferInstance hi K hK
        simp only [← hfK] at h1 h2
        calc |∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) - M|
            ≤ |∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) - ∫ x, fK x ∂(ρ : Measure E)| +
              |∫ x, fK x ∂(ρ : Measure E) - ∫ x, fK x ∂(ν' i : Measure E)| +
              |∫ x, fK x ∂(ν' i : Measure E) - ∫ x, Real.exp ⟪t, x⟫ ∂(ν' i : Measure E)| +
              |∫ x, Real.exp ⟪t, x⟫ ∂(ν' i : Measure E) - M| := by
              have := abs_sub_le (∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E))
                (∫ x, fK x ∂(ρ : Measure E)) M
              have := abs_sub_le (∫ x, fK x ∂(ρ : Measure E))
                (∫ x, fK x ∂(ν' i : Measure E)) M
              have := abs_sub_le (∫ x, fK x ∂(ν' i : Measure E))
                (∫ x, Real.exp ⟪t, x⟫ ∂(ν' i : Measure E)) M
              linarith
          _ ≤ _ := by
              rw [abs_sub_comm (∫ x, fK x ∂(ν' i : Measure E))]
              linarith
      have hzero : |∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E) - M| ≤ 0 := by
        refine ge_of_tendsto (f := fun K : ℝ => (Cρ + C) / K)
          (Tendsto.div_atTop tendsto_const_nhds tendsto_id) ?_
        filter_upwards [eventually_gt_atTop 0] with K hK0 using hK K hK0
      exact sub_eq_zero.1 (abs_nonpos_iff.1 hzero)
    -- continuity on a ball and density of `T`
    set B : Set E := Metric.ball 0 (ρ₀ / 2)
    have hcont : ∀ π : Measure E, IsFiniteMeasure π → Integrable H π →
        ContinuousOn (fun t => ∫ x, Real.exp ⟪t, x⟫ ∂π) B := fun π _ hπ =>
      continuousOn_of_dominated (bound := fun x => 1 + H x)
        (fun t _ => (by fun_prop : Continuous fun x => Real.exp ⟪t, x⟫).aestronglyMeasurable)
        (fun t ht => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hdom1 t (mem_ball_zero_iff.1 ht).le x)
        ((integrable_const 1).add hπ)
        (Eventually.of_forall fun x =>
          (by fun_prop : Continuous fun t : E => Real.exp ⟪t, x⟫).continuousOn)
    have heqT : EqOn (fun t => ∫ x, Real.exp ⟪t, x⟫ ∂(ρ : Measure E))
        (fun t => ∫ x, Real.exp ⟪t, x⟫ ∂(L : Measure E)) (T ∩ B) :=
      fun t ht => hTeq t ht.1 (mem_ball_zero_iff.1 ht.2)
    have hBG : B ⊆ G := fun t ht => hball (Metric.ball_subset_ball (by linarith) ht)
    have hsub : B ⊆ closure (T ∩ B) := by
      intro t ht
      have := Metric.isOpen_ball.inter_closure ⟨ht, hGT (hBG ht)⟩
      rwa [inter_comm] at this
    have hB := heqT.of_subset_closure (hcont _ inferInstance hHρ) (hcont _ inferInstance hHL)
      inter_subset_right hsub
    refine Subtype.ext (ext_of_integral_exp_inner_eq (π₁ := (ρ : Measure E))
      (π₂ := (L : Measure E)) (a := ρ₀ / 2) (by positivity)
      (fun t ht => hintH _ inferInstance hHρ t ht.le)
      (fun t ht => hintH _ inferInstance hHL t ht.le)
      fun t ht => hB (mem_ball_zero_iff.2 ht))

end MGF

/-! ### Non-vacuity

The hypotheses hold for constant sequences; nondegenerate instances (Dirac measures at
`(n + 1)⁻¹ v`) are the non-vacuity examples of Theorem 1.13.1 (iv) and (v) in
`EmpiricalProcess.Weak.ConditionalCriteriaEuclidean`, which apply these criteria. The
hypotheses of `ext_of_integral_exp_inner_eq` hold for `π₁ = π₂ = δ₀`. -/

example (L : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
    Tendsto (fun _ : ℕ => L) atTop (𝓝 L) :=
  tendsto_of_tendsto_charFun_dense (EuclideanSpace.basisFun (Fin 2) ℝ) dense_univ
    (fun _ _ => tendsto_const_nhds) fun _ _ => tendsto_const_nhds

example :
    Tendsto (fun _ : ℕ => diracProba (0 : EuclideanSpace ℝ (Fin 2))) atTop
      (𝓝 (diracProba 0)) :=
  tendsto_of_tendsto_integral_exp_inner (G := univ) univ_mem subset_rfl
    (by simp) (fun t _ => integrable_dirac (by simp)) fun _ _ => tendsto_const_nhds

end EmpiricalProcess
