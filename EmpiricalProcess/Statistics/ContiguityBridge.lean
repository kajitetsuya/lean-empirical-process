/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Convolution
import EmpiricalProcess.Weak.WeakConvergence

/-!
# The portmanteau theorem for lower semicontinuous maps into `[0, ∞]`

van der Vaart and Wellner (2023), Theorem 1.3.4 (i) ⇒ (iv) (p. 17), in the form used in §3.11
(proof of Theorem 3.11.7, p. 552) and §3.12 (the display on p. 563).

`EmpiricalProcess.Weak.WeakConvergence` proves (i) ⇒ (iv) of Theorem 1.3.4 for **bounded** lower
semicontinuous real `f` (`weakConv_tfae`). Here it is extended to every lower semicontinuous
`f : D → [0, ∞]`, with the inner expectation `E_*` written as the lower integral `∫⁻` of the
possibly non-measurable map `f ∘ Xα`. This covers the book's case of a real `f` bounded below
(after adding a constant). The proof truncates `fₖ = min(f, k)`, applies the bounded case to
`fₖ`, bounds `E_* fₖ(Xα) ≤ ∫⁻ fₖ(Xα)` (a measurable minorant `U` of `fₖ(Xα)` may be replaced by
`max(U, 0)`), and lets `k → ∞` by monotone convergence under `L` (`f` is Borel measurable, being
lower semicontinuous).

## Main declarations

* `innerExp_le_toReal_lintegral`: `E_* T ≤ ∫⁻ T` for bounded `T ≥ 0`.
* `WeakConv.lintegral_le_liminf_of_lsc`: `∫ f dL ≤ liminf ∫⁻ f(Xα) dμα` for lower
  semicontinuous `f : D → [0, ∞]`, under `OpensMeasurableSpace D` (the book: `L` Borel).
* `portmanteauLSCStatement`: the `Prop` `PortmanteauLSCStatement` of
  `EmpiricalProcess.Statistics.Convolution` holds.
* `liminf_risk_ge_of_regular'`, `liminf_risk_ge_of_regular_outer'`: the display on p. 563
  without the portmanteau hypothesis (the convolution theorem and Anderson's lemma are
  hypotheses; Anderson's lemma is discharged in `liminf_risk_ge_of_regular_of_convolution` and
  `liminf_risk_ge_of_regular_outer_of_convolution`, `EmpiricalProcess.Statistics.AndersonRisk`).
-/

universe u v w

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

section InnerExp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For a bounded `T ≥ 0`, the real inner expectation is at most the lower integral:
`E_* T ≤ ∫⁻ T`. A measurable `U ≤ T` may be replaced by `max(U, 0) ≤ T`. -/
theorem innerExp_le_toReal_lintegral {T : Ω → ℝ} (hT : IsBoundedMap T) (hT0 : ∀ ω, 0 ≤ T ω) :
    innerExp μ T ≤ (∫⁻ ω, ENNReal.ofReal (T ω) ∂μ).toReal := by
  obtain ⟨C, hC⟩ := hT.le
  have hfin : ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top ?_
    calc ∫⁻ ω, ENNReal.ofReal (T ω) ∂μ ≤ ∫⁻ _, ENNReal.ofReal C ∂μ :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hC ω)
      _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
  have key : -(∫⁻ ω, ENNReal.ofReal (T ω) ∂μ).toReal ≤ outerExp μ fun ω => -T ω := by
    refine le_outerExp hT.neg fun U hU hUi hTU => ?_
    set V : Ω → ℝ := fun ω => max (-U ω) 0
    have hVi : Integrable V μ := hUi.neg.pos_part
    have hV : ∫ ω, V ω ∂μ = (∫⁻ ω, ENNReal.ofReal (V ω) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => le_max_right _ _)
        hVi.aestronglyMeasurable
    have hVT : ∀ ω, V ω ≤ T ω := fun ω =>
      max_le (by have := hTU ω; simp only at this; linarith) (hT0 ω)
    have h1 : ∫ ω, -U ω ∂μ ≤ ∫ ω, V ω ∂μ :=
      integral_mono hUi.neg hVi fun ω => le_max_left _ _
    have h2 : (∫⁻ ω, ENNReal.ofReal (V ω) ∂μ).toReal ≤
        (∫⁻ ω, ENNReal.ofReal (T ω) ∂μ).toReal :=
      ENNReal.toReal_mono hfin (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hVT ω))
    rw [integral_neg] at h1
    linarith
  rw [innerExp]
  linarith

end InnerExp

section Portmanteau

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {D : Type*} [PseudoMetricSpace D]
  [MeasurableSpace D] [OpensMeasurableSpace D] {X : ∀ i, Ω i → D} {l : Filter ι}
  {L : Measure D} [IsProbabilityMeasure L]

/-- **Theorem 1.3.4, (i) ⇒ (iv)** (portmanteau, p. 17) for lower semicontinuous
`f : D → [0, ∞]`: if `Xα ⇝ L`, then `liminf E_* f(Xα) ≥ ∫ f dL`, with `E_*` the lower integral
`∫⁻` of the possibly non-measurable `f ∘ Xα`. The book states (iv) for `f` bounded below and `L`
Borel; here `L` is a measure for any σ-field containing the open sets, and real `f` bounded below
reduce to this case after adding a constant. The liminf is in `[0, ∞]`, so the statement also
holds along the trivial filter. -/
theorem WeakConv.lintegral_le_liminf_of_lsc (h : WeakConv μ X l L) {f : D → ℝ≥0∞}
    (hf : LowerSemicontinuous f) :
    ∫⁻ x, f x ∂L ≤ liminf (fun i => ∫⁻ ω, f (X i ω) ∂μ i) l := by
  have h4 := ((weakConv_tfae (μ := μ) (X := X) (l := l) (L := L)).out 1 4).1 h
  have hfm : Measurable f := hf.measurable
  -- monotone convergence for the truncations `min(k, f)`
  have hsup : ∫⁻ x, f x ∂L = ⨆ k : ℕ, ∫⁻ x, min (k : ℝ≥0∞) (f x) ∂L := by
    rw [← lintegral_iSup (fun k => measurable_const.min hfm)
      (fun j k hjk x => min_le_min_right _ (Nat.cast_le.2 hjk))]
    congr 1; funext x
    change f x = ⨆ k : ℕ, (k : ℝ≥0∞) ⊓ f x
    rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
  rw [hsup]
  refine iSup_le fun k => ?_
  have hk : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  set g : D → ℝ := fun x => ENNReal.truncateToReal k (f x) with hgdef
  have hg : LowerSemicontinuous g :=
    (ENNReal.continuous_truncateToReal hk).comp_lowerSemicontinuous hf
      (ENNReal.monotone_truncateToReal hk)
  have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.truncateToReal_nonneg
  have hgk : ∀ x, g x ≤ k := fun x => (ENNReal.truncateToReal_le hk).trans_eq (by simp)
  have hgb : ∃ C, ∀ x, |g x| ≤ C := ⟨k, fun x => by rw [abs_of_nonneg (hg0 x)]; exact hgk x⟩
  have hofg : ∀ x, ENNReal.ofReal (g x) = min (k : ℝ≥0∞) (f x) := fun x =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hk (min_le_left _ _))
  have hA : ∫⁻ x, min (k : ℝ≥0∞) (f x) ∂L ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (k : ℝ≥0∞)) hk ?_
    calc ∫⁻ x, min (k : ℝ≥0∞) (f x) ∂L ≤ ∫⁻ _, (k : ℝ≥0∞) ∂L :=
          lintegral_mono fun x => min_le_left _ _
      _ = k := by rw [lintegral_const, measure_univ, mul_one]
  have hint : ∫ x, g x ∂L = (∫⁻ x, min (k : ℝ≥0∞) (f x) ∂L).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0)
      hg.measurable.aestronglyMeasurable]
    simp only [hofg]
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbtop : b ≠ ∞ := ne_top_of_lt hb
  have hc : b.toReal < ∫ x, g x ∂L := by
    rw [hint]; exact ENNReal.toReal_strict_mono hA hb
  have hev : ∀ᶠ i in l, b ≤ ∫⁻ ω, f (X i ω) ∂μ i := by
    filter_upwards [h4 g hg hgb _ hc] with i hi
    have hbd : IsBoundedMap fun ω => g (X i ω) := ⟨k, fun ω => by
      rw [abs_of_nonneg (hg0 _)]; exact hgk _⟩
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hbtop).symm
      _ ≤ ENNReal.ofReal (innerExp (μ i) fun ω => g (X i ω)) := ENNReal.ofReal_le_ofReal hi.le
      _ ≤ ENNReal.ofReal (∫⁻ ω, ENNReal.ofReal (g (X i ω)) ∂μ i).toReal :=
          ENNReal.ofReal_le_ofReal (innerExp_le_toReal_lintegral hbd fun ω => hg0 _)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g (X i ω)) ∂μ i := ENNReal.ofReal_toReal_le
      _ ≤ ∫⁻ ω, f (X i ω) ∂μ i := lintegral_mono fun ω => by rw [hofg]; exact min_le_right _ _
  exact le_liminf_of_le (by isBoundedDefault) hev

end Portmanteau

/-- `PortmanteauLSCStatement` (Theorem 1.3.4 (i) ⇒ (iv), p. 17, for `[0, ∞]`-valued lower
semicontinuous `f`) holds, from `WeakConv.lintegral_le_liminf_of_lsc`. -/
theorem portmanteauLSCStatement (D : Type u) [PseudoMetricSpace D] [MeasurableSpace D] :
    PortmanteauLSCStatement.{u, v, w} D := by
  intro ι Ω _ μ X l L hμ hL hB h f hf
  have : ∀ i, IsProbabilityMeasure (μ i) := hμ
  have : OpensMeasurableSpace D := by have := hB; infer_instance
  exact h.lintegral_le_liminf_of_lsc hf

section Corollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type v} [∀ n, MeasurableSpace (𝒳 n)]

/-- **The display on p. 563** without the portmanteau hypothesis: for a regular estimator
sequence and a subconvex `ℓ`, `liminf E_{0*} ℓ(rₙ(Tₙ − κₙ(0))) ≥ E ℓ(G)`. The convolution theorem
(Theorem 3.12.2) and Anderson's lemma (Lemma 3.12.4) are hypotheses; with Anderson's lemma
discharged this is `liminf_risk_ge_of_regular_of_convolution`
(`EmpiricalProcess.Statistics.AndersonRisk`). -/
theorem liminf_risk_ge_of_regular' (hconv : ConvolutionTheoremStatement H B 𝒳)
    (hand : AndersonLemmaStatement B)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n 0))) ∂P n 0) atTop :=
  liminf_risk_ge_of_regular hconv hand (portmanteauLSCStatement B) hP hAN hRP hRE hℓ

/-- `liminf_risk_ge_of_regular'` with the outer risk `E*_0`. -/
theorem liminf_risk_ge_of_regular_outer' (hconv : ConvolutionTheoremStatement H B 𝒳)
    (hand : AndersonLemmaStatement B)
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {L : Measure B} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hRE : RegularEstimator P κ r T L) {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (μ : Measure Ω') (G : Ω' → B),
      IsProbabilityMeasure μ ∧ IsKappaGaussian κdot G μ ∧
      ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ liminf (fun n =>
        outerLIntegral (P n 0) fun x => ENNReal.ofReal (ℓ (r n (T n x - κ n 0)))) atTop :=
  liminf_risk_ge_of_regular_outer hconv hand (portmanteauLSCStatement B) hP hAN hRP hRE hℓ

end Corollary

end EmpiricalProcess
