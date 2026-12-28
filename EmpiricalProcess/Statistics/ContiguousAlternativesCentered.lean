/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LANDQM
import EmpiricalProcess.Statistics.QMDPath

/-!
# The empirical process centered at the alternative (Theorem 3.11.12, second assertion)

van der Vaart and Wellner (2023), §3.11.1, Theorem 3.11.12 (p. 555), second assertion, and
Example 3.11.13 (p. 555).

## Main results

* `eventually_forall_abs_sqrt_mul_integral_sub_sub_le`: **Theorem 3.11.12, second assertion,
  deterministic part**: under (3.11.10) with `h` measurable, if `sup_𝓕 Pf² < ∞` and
  `sup_𝓕 Pₙf² = O(1)`, then `‖√n(Pₙ − P)f − Pfh‖_𝓕 → 0`.
* `weakConv_empProc_centered_of_differentiableInQuadraticMean`: **Theorem 3.11.12, second
  assertion**: under the hypotheses of the first assertion and `sup_𝓕 Pₙf² = O(1)`, the process
  `√n(ℙₙ − Pₙ)` converges under `Pₙⁿ` in `ℓ^∞(𝓕)` to the tight Brownian bridge `𝔾`.
* `tendsto_measure_norm_gt_of_differentiableInQuadraticMean`: **Example 3.11.13** (power of
  the Kolmogorov–Smirnov test): the bounds `P(‖𝔾 + P(·h)‖_𝓕 > c) ≤ liminf` and
  `limsup ≤ P(‖𝔾 + P(·h)‖_𝓕 ≥ c)` for the local power `Pₙⁿ(√n‖ℙₙ − P‖_𝓕 > c)`, hence the book's
  limit `P(‖𝔾 + P(·h)‖_𝓕 > c)` whenever `‖𝔾 + P(·h)‖_𝓕` has no atom at `c`. The portmanteau
  steps are `WeakConv.le_liminf_measure_norm_gt`, `WeakConv.limsup_measure_norm_gt_le` and
  `WeakConv.tendsto_measure_norm_gt`, for any weakly convergent net in a normed group.
* `differentiableInQuadraticMean_linPath`: the path `dPₙ = (1 + g/√n) dP` with measurable
  `|g| ≤ 1` satisfies (3.11.10) with `h = g`; `weakConv_empProc_centered_linPath_ratHalfLine` is
  the non-vacuity example for the half-line indicators.

## Deviations

* The book assumes `‖P‖_𝓕 < ∞` and `‖Pₙf²‖_𝓕 = O(1)`; the deterministic part assumes instead
  `sup_𝓕 Pf² < ∞` and `sup_𝓕 Pₙf² = O(1)` (no Donsker property, no `‖P‖_𝓕 < ∞`), written as
  bounds on `[0,∞]`-valued integrals `∫⁻ (f²)⁺`. For a `P`-Donsker class of measurable `L₂(P)`
  functions
  with `‖P‖_𝓕 < ∞`, `sup_𝓕 Pf² < ∞` follows from total boundedness in `L₂(P)`
  (`IsDonsker.isDonskerL2`), and the process statement derives it.
* The book's proof truncates at the envelope of `𝓕`; the proof here truncates the score `h`
  instead (`|h| > M`), which needs only `h ∈ L₂(P)` and no envelope. `Pₙ` need not be
  absolutely continuous with respect to `P`: the `P`-singular part of `Pₙ` contributes
  `√n Pₙ^⊥ f`, bounded by `(Pₙf²)^{1/2} (n Pₙ^⊥(𝒳))^{1/2} → 0`.
* The process in the statement is `𝔾ₙ − √n(Pₙ − P)` in `ℓ^∞(𝓕)`, with the shift
  (`alternativeShift`) set to `0` when `f ↦ √n(Pₙ − P)f` is unbounded on `𝓕`; by the
  deterministic part this happens for finitely many `n` only, and for all large `n` the
  coordinates are `√n(ℙₙ − Pₙ)f`.
* Example 3.11.13: the book writes the limit of the power as `P(‖𝔾 + P(·h)‖_𝓕 > c)` without
  comment; the portmanteau theorem gives it when the law of `‖𝔾 + P(·h)‖_𝓕` has no atom at `c`,
  and the two one-sided bounds in general. Here `F = 𝓕` and the null law is `P₀ = P`. The atom
  condition can fail only in the degenerate case `𝔾 ≡ 0`, `c = 0`, where the book's unconditional
  statement is false: for an atomless `P`, `𝓕 = {1_{{x}} : x ∈ 𝒳}` (measurable singletons) and
  `h = 0`, `𝔾 ≡ 0` and
  `Pⁿ(√n‖ℙₙ − P‖_𝓕 > 0) = 1`, while `P(‖𝔾‖_𝓕 > 0) = 0`. For `𝔾 ≢ 0` the condition holds for
  every `c`: this is proved in `EmpiricalProcess.Statistics.KolmogorovSmirnovPower`, from the
  absolute continuity of the law of `𝔾 + P(·h)` with respect to that of `𝔾` and Corollary A.2.10
  (proved from Proposition A.2.7), without Tsirelson's theorem.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section Analytic

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The arithmetic–geometric mean bound `|∫ uv| ≤ (2η)⁻¹ ∫ u² + (η/2) ∫ v²` for `u, v ∈ L₂(μ)`. -/
theorem abs_integral_mul_le_amgm {μ : Measure 𝒳} {u v : 𝒳 → ℝ} (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) {η : ℝ} (hη : 0 < η) :
    |∫ x, u x * v x ∂μ| ≤ (∫ x, u x ^ 2 ∂μ) / (2 * η) + η / 2 * ∫ x, v x ^ 2 ∂μ := by
  have hint : Integrable (fun x => u x ^ 2 / (2 * η) + η / 2 * v x ^ 2) μ :=
    (hu.integrable_sq.div_const _).add (hv.integrable_sq.const_mul _)
  calc |∫ x, u x * v x ∂μ| ≤ ∫ x, |u x * v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (u x ^ 2 / (2 * η) + η / 2 * v x ^ 2) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint (ae_of_all _ fun x => by
          show |u x * v x| ≤ u x ^ 2 / (2 * η) + η / 2 * v x ^ 2
          have hk : 2 * η * (|u x| * |v x|) ≤ u x ^ 2 + η ^ 2 * v x ^ 2 := by
            nlinarith [sq_nonneg (|u x| - η * |v x|), sq_abs (u x), sq_abs (v x)]
          have h1 : |u x| * |v x| ≤ (u x ^ 2 + η ^ 2 * v x ^ 2) / (2 * η) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          rw [abs_mul]
          refine h1.trans_eq ?_
          field_simp)
    _ = _ := by
        rw [integral_add (hu.integrable_sq.div_const _) (hv.integrable_sq.const_mul _),
          integral_div, integral_const_mul]

/-- A uniform form: if `∫ uₙ² dμ → 0`, then `|∫ uₙ v dμ| ≤ ε` eventually, uniformly over `v` with
`∫ v² dμ ≤ K`. -/
theorem eventually_forall_abs_integral_mul_le {μ : Measure 𝒳} {u : ℕ → 𝒳 → ℝ}
    (hu : ∀ᶠ n in atTop, MemLp (u n) 2 μ)
    (hu0 : Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 0)) {K : ℝ} (hK : 0 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : 𝒳 → ℝ, MemLp v 2 μ → ∫ x, v x ^ 2 ∂μ ≤ K →
      |∫ x, u n x * v x ∂μ| ≤ ε := by
  set η := ε / (K + 1) with hηdef
  have hη : 0 < η := div_pos hε (by linarith)
  filter_upwards [hu, (tendsto_order.1 hu0).2 _ (mul_pos hε hη)] with n hun hn v hv hvK
  refine (abs_integral_mul_le_amgm hun hv hη).trans ?_
  have h1 : (∫ x, u n x ^ 2 ∂μ) / (2 * η) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : η / 2 * ∫ x, v x ^ 2 ∂μ ≤ ε / 2 := by
    have : η * K ≤ ε := by
      rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  linarith

/-- A lower-integral bound `∫⁻ (f²)⁺ ≤ C` gives `f ∈ L₂(μ)` and `∫ f² ≤ C⁺`. -/
theorem memLp_two_and_integral_sq_le {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hfm : Measurable f) {C : ℝ}
    (hC : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal C) :
    MemLp f 2 μ ∧ ∫ x, f x ^ 2 ∂μ ≤ max C 0 := by
  refine ⟨(memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2
    ⟨(hfm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2
        (hC.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    (hfm.pow_const 2).aestronglyMeasurable, ← ENNReal.toReal_ofReal' (r := C)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hC

/-- `∫ (f √(dQ/dP))² dP ≤ ∫ f² dQ` for `[0,∞]`-valued integrals `∫⁻`: the `P`-absolutely
continuous part of `Q`
is at most `Q`. -/
theorem lintegral_sq_mul_sqrt_likelihoodRatio_le (Q P : Measure 𝒳) [IsFiniteMeasure Q]
    {f : 𝒳 → ℝ} (hfm : Measurable f) :
    ∫⁻ x, ENNReal.ofReal ((f x * Real.sqrt (likelihoodRatio Q P x)) ^ 2) ∂P ≤
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q := by
  have hg : Measurable fun x => ENNReal.ofReal (f x ^ 2) :=
    ENNReal.measurable_ofReal.comp (hfm.pow_const 2)
  calc ∫⁻ x, ENNReal.ofReal ((f x * Real.sqrt (likelihoodRatio Q P x)) ^ 2) ∂P
      = ∫⁻ x, (Q.rnDeriv P * fun x => ENNReal.ofReal (f x ^ 2)) x ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [ofReal_likelihoodRatio_ae_eq Q P] with x hx
        rw [mul_pow, Real.sq_sqrt (likelihoodRatio_nonneg Q P x),
          ENNReal.ofReal_mul (sq_nonneg _), hx, Pi.mul_apply, mul_comm]
    _ = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(P.withDensity (Q.rnDeriv P)) :=
        (lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv Q P) hg).symm
    _ ≤ _ := lintegral_mono' (Measure.withDensity_rnDeriv_le Q P) le_rfl

/-- **Lebesgue decomposition of an integral**: for `f ∈ L₁(Q)`,
`∫ f dQ = ∫ (dQ/dP) f dP + ∫ f dQ^⊥`, with `Q^⊥` the `P`-singular part of `Q`. -/
theorem integral_eq_likelihoodRatio_add_singularPart (Q P : Measure 𝒳) [IsFiniteMeasure Q]
    [SigmaFinite P] {f : 𝒳 → ℝ} (hf : Integrable f Q) :
    ∫ x, f x ∂Q = ∫ x, likelihoodRatio Q P x * f x ∂P + ∫ x, f x ∂(Q.singularPart P) := by
  have hdec := Measure.haveLebesgueDecomposition_add Q P
  have h1 : Integrable f (Q.singularPart P) := hf.mono_measure (Measure.singularPart_le Q P)
  have h2 : Integrable f (P.withDensity (Q.rnDeriv P)) :=
    hf.mono_measure (Measure.withDensity_rnDeriv_le Q P)
  conv_lhs => rw [hdec]
  rw [integral_add_measure h1 h2, integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv Q P) (Measure.rnDeriv_lt_top Q P), add_comm]
  rfl

/-- `∫ (u + v)² ≤ 2 ∫ u² + 2 ∫ v²` for `u, v ∈ L₂(μ)`. -/
theorem integral_sq_add_le {μ : Measure 𝒳} {u v : 𝒳 → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, (u x + v x) ^ 2 ∂μ ≤ 2 * ∫ x, u x ^ 2 ∂μ + 2 * ∫ x, v x ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hu.integrable_sq.const_mul _) (hv.integrable_sq.const_mul _)]
  exact integral_mono (hu.add hv).integrable_sq
    ((hu.integrable_sq.const_mul _).add (hv.integrable_sq.const_mul _))
    fun x => by nlinarith [sq_nonneg (u x - v x)]

/-- `∫ (u − v)² ≤ 2 ∫ u² + 2 ∫ v²` for `u, v ∈ L₂(μ)`. -/
theorem integral_sq_sub_le {μ : Measure 𝒳} {u v : 𝒳 → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, (u x - v x) ^ 2 ∂μ ≤ 2 * ∫ x, u x ^ 2 ∂μ + 2 * ∫ x, v x ^ 2 ∂μ := by
  have := integral_sq_add_le hu hv.neg
  simpa [sub_eq_add_neg] using this

/-- The tail `∫_{|b| > M} b² dμ → 0` as `M → ∞` for `b ∈ L₂(μ)`. -/
theorem tendsto_integral_sq_ite_abs_le {μ : Measure 𝒳} {b : 𝒳 → ℝ} (hbm : Measurable b)
    (hb : MemLp b 2 μ) :
    Tendsto (fun M : ℕ => ∫ x, (if |b x| ≤ M then 0 else b x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun M : ℕ => fun x => (if |b x| ≤ M then 0 else b x) ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => b x ^ 2) (fun M => ?_) hb.integrable_sq (fun M => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · simpa using this
  · exact ((measurable_const.ite
      (measurableSet_le (continuous_abs.measurable.comp hbm) measurable_const) hbm).pow_const
      2).aestronglyMeasurable
  · simp only [Real.norm_eq_abs]
    split_ifs <;> simp [sq_nonneg]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|b x|⌉₊] with M hM
    have : |b x| ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    simp [this]

end Analytic

section Deterministic

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ}

/-- Under (3.11.10), `∫ (√(dPₙ/dP) − 1)² dP → 0`. -/
theorem tendsto_integral_sq_sqrt_likelihoodRatio_sub_one (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) :
    Tendsto (fun n => ∫ x, (Real.sqrt (likelihoodRatio (Pn n) P x) - 1) ^ 2 ∂P) atTop
      (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ x, dqmDev P Pn n x ^ 2 ∂P) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.mul (tendsto_integral_dqmDev_sq hhm hdqm)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [dqmDev]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- **Theorem 3.11.12, second assertion, deterministic part** (p. 555): under (3.11.10) with a
measurable `h`, if `sup_𝓕 Pf² ≤ C` and eventually `sup_𝓕 Pₙf² ≤ C` (as `[0,∞]`-valued
integrals `∫⁻ (f²)⁺`), then
`sup_𝓕 |√n(Pₙ − P)f − P(fh)| → 0`. The members of `𝓕` need only be measurable; no Donsker
property and no `‖P‖_𝓕 < ∞` are needed. -/
theorem eventually_forall_abs_sqrt_mul_integral_sub_sub_le (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {C : ℝ}
    (hP2 : ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C)
    (hPn2 : ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f ∈ 𝓕,
      |Real.sqrt n * (∫ x, f x ∂Pn n - ∫ x, f x ∂P) - ∫ x, f x * h x ∂P| ≤ ε := by
  set C₀ := max C 0 with hC₀
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  set b : 𝒳 → ℝ := fun x => h x / 2 with hbdef
  have hbm : Measurable b := hhm.div_const 2
  have hb2 : MemLp b 2 P := memLp_half_of_dqm hhm hdqm
  have hh2 : MemLp h 2 P := memLp_two_of_differentiableInQuadraticMean hhm hdqm
  -- the truncation level `M` for the score
  set η : ℝ := ε / (16 * (C₀ + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨M, hM⟩ := ((tendsto_order.1 (tendsto_integral_sq_ite_abs_le hbm hb2)).2
    (2 * η * (ε / 8)) (by positivity)).exists
  set bM : 𝒳 → ℝ := fun x => if |b x| ≤ M then b x else 0 with hbMdef
  have hbMm : Measurable bM :=
    hbm.ite (measurableSet_le (continuous_abs.measurable.comp hbm) measurable_const)
      measurable_const
  have hbMle : ∀ x, |bM x| ≤ M := fun x => by
    simp only [hbMdef]; split_ifs with hx
    · exact hx
    · simp
  have hbbM : ∀ x, b x - bM x = if |b x| ≤ M then 0 else b x := fun x => by
    simp only [hbMdef]; split_ifs <;> ring
  have hbM2 : MemLp bM 2 P := hb2.of_le hbMm.aestronglyMeasurable (ae_of_all _ fun x => by
    simp only [hbMdef, Real.norm_eq_abs]; split_ifs <;> simp)
  -- the singular part: `n Pₙ^⊥(𝒳) → 0`
  set θ : ℝ := (4 * C₀ + 1) / ε with hθdef
  have hθ : 0 < θ := by positivity
  have hS := (tendsto_order.1 (tendsto_natCast_mul_singularPart hdqm)).2
    (ENNReal.ofReal (ε / (4 * θ))) (ENNReal.ofReal_pos.2 (by positivity))
  -- the two vanishing sequences
  have hT1 := eventually_forall_abs_integral_mul_le (eventually_memLp_dqmDev_sub hhm hdqm)
    (tendsto_integral_sq_dqmDev_sub hhm hdqm) (K := 4 * C₀) (by positivity)
    (ε := ε / 4) (by positivity)
  have hT2 := eventually_forall_abs_integral_mul_le
    (u := fun n x => Real.sqrt (likelihoodRatio (Pn n) P x) - 1)
    (Eventually.of_forall fun n => (memLp_sqrt_likelihoodRatio (Pn n)).sub (memLp_const 1))
    (tendsto_integral_sq_sqrt_likelihoodRatio_sub_one hhm hdqm) (K := (M : ℝ) ^ 2 * C₀)
    (by positivity) (ε := ε / 4) (by positivity)
  filter_upwards [hT1, hT2, hS, hPn2, eventually_memLp_dqmDev_sub hhm hdqm] with
    n h1 h2 h3 h4 hd f hf
  have hfm := hFm f hf
  obtain ⟨hfP, hfPle⟩ := memLp_two_and_integral_sq_le hfm (hP2 f hf)
  obtain ⟨hfQ, hfQle⟩ := memLp_two_and_integral_sq_le (μ := Pn n) hfm (h4 f hf)
  set r := likelihoodRatio (Pn n) P with hrdef
  set sr : 𝒳 → ℝ := fun x => Real.sqrt (r x) with hsrdef
  have hs2 : MemLp sr 2 P := memLp_sqrt_likelihoodRatio (Pn n)
  have hsrsq : ∀ x, sr x ^ 2 = r x := fun x => Real.sq_sqrt (likelihoodRatio_nonneg _ _ x)
  obtain ⟨hw, hwle⟩ := memLp_two_and_integral_sq_le (μ := P)
    (hfm.mul (measurable_likelihoodRatio (Pn n) P).sqrt)
    ((lintegral_sq_mul_sqrt_likelihoodRatio_le (Pn n) P hfm).trans (h4 f hf))
  -- the singular part
  set S := (Pn n).singularPart P with hSdef
  have hfS : MemLp f 2 S := hfQ.mono_measure (Measure.singularPart_le _ _)
  have hfSle : ∫ x, f x ^ 2 ∂S ≤ C₀ :=
    (integral_mono_measure (Measure.singularPart_le _ _)
      (ae_of_all _ fun x => sq_nonneg _) hfQ.integrable_sq).trans hfQle
  have hdec := integral_eq_likelihoodRatio_add_singularPart (Pn n) P (hfQ.integrable one_le_two)
  -- integrability under `P`
  have hrf : Integrable (fun x => r x * f x) P := by
    refine (hs2.integrable_mul hw).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.mul_apply]
    rw [← hsrsq x]; ring
  have hf1 : Integrable f P := hfP.integrable one_le_two
  have hfh : Integrable (fun x => f x * h x) P := hfP.integrable_mul hh2
  have hv1 : MemLp (fun x => f x * sr x + f x) 2 P := hw.add hfP
  have hv2 : MemLp (fun x => f x * bM x) 2 P :=
    (hfP.const_mul (M : ℝ)).of_le (hfm.mul hbMm).aestronglyMeasurable (ae_of_all _ fun x => by
      simp only [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbMle x) (abs_nonneg _))
  have hv3 : MemLp (fun x => f x * sr x - f x) 2 P := hw.sub hfP
  have hu2 : MemLp (fun x => sr x - 1) 2 P := hs2.sub (memLp_const 1)
  have hu3 : MemLp (fun x => b x - bM x) 2 P := hb2.sub hbM2
  have I1 : Integrable (fun x => (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x)) P :=
    hd.integrable_mul hv1
  have I2 : Integrable (fun x => (sr x - 1) * (f x * bM x)) P := hu2.integrable_mul hv2
  have I3 : Integrable (fun x => (b x - bM x) * (f x * sr x - f x)) P := hu3.integrable_mul hv3
  -- the identity
  have hid : Real.sqrt n * (∫ x, r x * f x ∂P - ∫ x, f x ∂P) - ∫ x, f x * h x ∂P =
      ∫ x, (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x) ∂P +
      ∫ x, (sr x - 1) * (f x * bM x) ∂P + ∫ x, (b x - bM x) * (f x * sr x - f x) ∂P := by
    have I12 : Integrable (fun x => (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x) +
        (sr x - 1) * (f x * bM x)) P := I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3, ← integral_sub hrf hf1,
      ← integral_const_mul]
    have I4 : Integrable (fun x => Real.sqrt n * (r x * f x - f x)) P :=
      (hrf.sub hf1).const_mul _
    rw [← integral_sub I4 hfh]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [dqmDev, hbdef]
    linear_combination (-(Real.sqrt n * f x)) * hsrsq x
  -- the bounds
  have e1 : |∫ x, (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x) ∂P| ≤ ε / 4 := by
    refine h1 _ hv1 ((integral_sq_add_le hw hfP).trans ?_)
    linarith
  have e2 : |∫ x, (sr x - 1) * (f x * bM x) ∂P| ≤ ε / 4 := by
    refine h2 _ hv2 ?_
    calc ∫ x, (f x * bM x) ^ 2 ∂P ≤ ∫ x, (M : ℝ) ^ 2 * f x ^ 2 ∂P :=
          integral_mono hv2.integrable_sq (hfP.integrable_sq.const_mul _) fun x => by
            rw [mul_pow, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbMle x) 2)
              (sq_nonneg _)
      _ = (M : ℝ) ^ 2 * ∫ x, f x ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (M : ℝ) ^ 2 * C₀ := mul_le_mul_of_nonneg_left hfPle (sq_nonneg _)
  have e3 : |∫ x, (b x - bM x) * (f x * sr x - f x) ∂P| ≤ ε / 4 := by
    refine (abs_integral_mul_le_amgm hu3 hv3 hη).trans ?_
    have hA : ∫ x, (b x - bM x) ^ 2 ∂P ≤ 2 * η * (ε / 8) := by
      simp only [hbbM]; exact hM.le
    have hB : ∫ x, (f x * sr x - f x) ^ 2 ∂P ≤ 4 * C₀ :=
      (integral_sq_sub_le hw hfP).trans (by linarith)
    have hA' : (∫ x, (b x - bM x) ^ 2 ∂P) / (2 * η) ≤ ε / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hB' : η / 2 * ∫ x, (f x * sr x - f x) ^ 2 ∂P ≤ ε / 8 := by
      have : η * (4 * C₀) ≤ ε / 4 := by
        rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    linarith
  have e4 : |Real.sqrt n * ∫ x, f x ∂S| ≤ ε / 4 := by
    have hc : MemLp (fun _ : 𝒳 => Real.sqrt n) 2 S := memLp_const _
    have := abs_integral_mul_le_amgm hfS hc hθ
    rw [integral_mul_const, mul_comm] at this
    refine this.trans ?_
    have hSr : (n : ℝ) * S.real univ ≤ ε / (4 * θ) := by
      have h3' := h3.le
      rw [measureReal_def, ← ENNReal.toReal_ofReal (Nat.cast_nonneg (α := ℝ) n),
        ← ENNReal.toReal_mul, ENNReal.ofReal_natCast]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3'
    have hc2 : ∫ x, (fun _ : 𝒳 => Real.sqrt n) x ^ 2 ∂S = n * S.real univ := by
      simp [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), mul_comm]
    rw [hc2]
    have hA' : (∫ x, f x ^ 2 ∂S) / (2 * θ) ≤ ε / 8 := by
      rw [div_le_iff₀ (by positivity), hθdef]
      have : ε / 8 * (2 * ((4 * C₀ + 1) / ε)) = (4 * C₀ + 1) / 4 := by field_simp; ring
      rw [this]; linarith
    have hB' : θ / 2 * (n * S.real univ) ≤ ε / 8 := by
      have : θ * (ε / (4 * θ)) = ε / 4 := by field_simp
      nlinarith
    linarith
  -- assemble
  have hkey : Real.sqrt n * (∫ x, f x ∂Pn n - ∫ x, f x ∂P) - ∫ x, f x * h x ∂P =
      (Real.sqrt n * (∫ x, r x * f x ∂P - ∫ x, f x ∂P) - ∫ x, f x * h x ∂P) +
        Real.sqrt n * ∫ x, f x ∂S := by
    rw [hdec]; ring
  rw [hkey, hid]
  calc _ ≤ |∫ x, (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x) ∂P| +
        |∫ x, (sr x - 1) * (f x * bM x) ∂P| + |∫ x, (b x - bM x) * (f x * sr x - f x) ∂P| +
        |Real.sqrt n * ∫ x, f x ∂S| := by
        set A := ∫ x, (dqmDev P Pn n x - h x / 2) * (f x * sr x + f x) ∂P
        set B := ∫ x, (sr x - 1) * (f x * bM x) ∂P
        set D := ∫ x, (b x - bM x) * (f x * sr x - f x) ∂P
        linarith [abs_add_le A B, abs_add_le (A + B) D,
          abs_add_le (A + B + D) (Real.sqrt n * ∫ x, f x ∂S)]
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by gcongr
    _ = ε := by ring

end Deterministic

section Process

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ}

variable (P Pn) in
/-- The shift `√n(Pₙ − P)` as an element of `ℓ^∞(𝓕)` when `f ↦ √n(Pₙ − P)f` is bounded on `𝓕`,
and `0` otherwise. -/
noncomputable def alternativeShift (𝓕 : Set (𝒳 → ℝ)) (n : ℕ) : LInf 𝓕 := by
  classical
  exact if hb : BddAbove (range fun f : 𝓕 =>
      ‖Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P)‖) then
    ⟨fun f => Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P),
      memℓp_infty_iff.2 hb⟩
  else 0

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
theorem alternativeShift_apply {𝓕 : Set (𝒳 → ℝ)} {n : ℕ}
    (hb : BddAbove (range fun f : 𝓕 =>
      ‖Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P)‖)) (f : 𝓕) :
    alternativeShift P Pn 𝓕 n f =
      Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P) := by
  unfold alternativeShift
  split_ifs
  rfl

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (Pn n)] in
/-- `𝔾ₙ f − √n(Pₙ − P)f = √n(ℙₙ − Pₙ)f`. -/
theorem empProc_sub_sqrt_mul_integral_sub {n : ℕ} (y : Fin n → 𝒳) (f : 𝒳 → ℝ) :
    empProc P f y - Real.sqrt n * (∫ x, f x ∂Pn n - ∫ x, f x ∂P) = empProc (Pn n) f y := by
  simp only [empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hs : (Real.sqrt n)⁻¹ * n = Real.sqrt n := by rw [inv_mul_eq_div, Real.div_sqrt]
  linear_combination (∫ x, f x ∂Pn n - ∫ x, f x ∂P) * hs

omit [IsProbabilityMeasure P] in
/-- For a class totally bounded in `L₂(P)` (in particular under `IsDonskerL2`), `sup_𝓕 Pf² < ∞`. -/
theorem exists_lintegral_sq_le_of_isDonskerL2 {𝓕 : Set (𝒳 → ℝ)}
    [IsProbabilityMeasure P] (hD : IsDonskerL2 P 𝓕) :
    ∃ C : ℝ, ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨hF2, hnet, -⟩ := hD
  obtain ⟨S, hS, hSf⟩ := hnet 1 one_pos
  refine ⟨2 * ∑ g ∈ S, ∫ x, g x ^ 2 ∂P + 2, fun f hf => ?_⟩
  obtain ⟨g, hgS, hfg⟩ := hSf f hf
  have hg2 := hF2 g (hS hgS)
  have hf2 := hF2 f hf
  have hd : ∫ x, (f x - g x) ^ 2 ∂P ≤ 1 := by
    have h1 := hfg.le
    rw [(hf2.sub hg2).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h1
    have heq : ∫ x, ‖(f - g) x‖ ^ (ENNReal.toReal 2) ∂P = ∫ x, (f x - g x) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun x => by simp [sq_abs])
    rw [heq, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
    by_contra hc
    rw [not_le] at hc
    have := Real.one_lt_rpow hc (by norm_num : (0 : ℝ) < (ENNReal.toReal 2)⁻¹)
    linarith
  have hsum : ∫ x, g x ^ 2 ∂P ≤ ∑ g ∈ S, ∫ x, g x ^ 2 ∂P :=
    Finset.single_le_sum (f := fun g => ∫ x, g x ^ 2 ∂P)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) hgS
  rw [← ofReal_integral_eq_lintegral_ofReal hf2.integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := integral_sq_add_le hg2 (hf2.sub hg2)
  simp only [Pi.sub_apply, add_sub_cancel] at this
  linarith

/-- **Theorem 3.11.12, second assertion** (p. 555): under the hypotheses of the first assertion
(`𝓕` a `P`-Donsker class of measurable `L₂(P)` functions with `‖P‖_𝓕 < ∞`, (3.11.10) with a
measurable `h`) and `sup_𝓕 Pₙf² = O(1)`, the shift `√n(Pₙ − P)` converges to `P(·h)` in
`ℓ^∞(𝓕)`, and the process `√n(ℙₙ − Pₙ)` converges under `Pₙⁿ` in `ℓ^∞(𝓕)` to the tight Brownian
bridge limit `ν` of `𝔾ₙ` under `Pⁿ`. The process is `𝔾ₙ − alternativeShift`, whose coordinates
are `√n(ℙₙ − Pₙ)f` for all large `n`. Added to the book's hypotheses: `𝓕 ⊆ L₂(P)` (as in the
first assertion, `weakConv_empProc_of_differentiableInQuadraticMean`). -/
theorem weakConv_empProc_centered_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) {C : ℝ}
    (hPn2 : ∀ᶠ n in atTop, ∀ f ∈ 𝓕, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Pn n ≤ ENNReal.ofReal C) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      Tendsto (alternativeShift P Pn 𝓕) atTop (𝓝 cv) ∧
      (∀ᶠ n in atTop, ∀ (y : Fin n → 𝒳) (f : 𝓕),
        (empProcLInfOf P hB y - alternativeShift P Pn 𝓕 n) f = empProc (Pn n) f y) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pn n)
        (fun n y => empProcLInfOf P hB y - alternativeShift P Pn 𝓕 n) atTop ν := by
  obtain ⟨hB, ν, hν, htight, hnull, cv, hcv, -, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm hD hFm hF2 hM
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_sq_le_of_isDonskerL2 (hD.isDonskerL2 hFm hF2 hM)
  set C' := max C₁ C
  have hdet := fun ε (hε : 0 < ε) => eventually_forall_abs_sqrt_mul_integral_sub_sub_le hhm hdqm
    hFm (C := C') (fun f hf => (hC₁ f hf).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (hPn2.mono fun n hn f hf => (hn f hf).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    hε
  -- eventually the shift is bounded and within `ε` of `cv`
  have hbdd : ∀ᶠ n : ℕ in atTop, BddAbove (range fun f : 𝓕 =>
      ‖Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P)‖) := by
    filter_upwards [hdet 1 one_pos] with n hn
    refine ⟨‖cv‖ + 1, ?_⟩
    rintro _ ⟨f, rfl⟩
    have h1 := hn f f.2
    have h2 : |cv f| ≤ ‖cv‖ := abs_apply_le_norm cv f
    rw [hcv f] at h2
    show ‖Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P)‖ ≤ ‖cv‖ + 1
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub
      (Real.sqrt n * (∫ x, (f : 𝒳 → ℝ) x ∂Pn n - ∫ x, (f : 𝒳 → ℝ) x ∂P))
      (∫ x, (f : 𝒳 → ℝ) x * h x ∂P)
    linarith
  have hconv : Tendsto (alternativeShift P Pn 𝓕) atTop (𝓝 cv) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hdet (ε / 2) (half_pos hε), hbdd] with n hn hb
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun f => ?_) (half_lt_self hε)
    rw [FunLike.coe_sub, Pi.sub_apply, alternativeShift_apply hb, hcv f, Real.norm_eq_abs]
    exact hn f f.2
  refine ⟨hB, ν, hν, htight, hnull, cv, hcv, hconv, ?_, ?_⟩
  · filter_upwards [hbdd] with n hb y f
    rw [FunLike.coe_sub, Pi.sub_apply, empProcLInfOf_apply, alternativeShift_apply hb]
    exact empProc_sub_sqrt_mul_integral_sub y f
  · have hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n)
        {y | ε < dist (-alternativeShift P Pn 𝓕 n) (-cv)}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.1 hconv) ε hε] with n hn
      have : {y : Fin n → 𝒳 | ε < dist (-alternativeShift P Pn 𝓕 n) (-cv)} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, dist_neg_neg]
        exact hn.le
      rw [this, measure_empty]
    have := weakConv_add_const halt hY
    have hmap : (ν.map (· + cv)).map (· + -cv) = ν := by
      have hm : ∀ c : LInf 𝓕, Measurable fun x : LInf 𝓕 => x + c := fun c =>
        (continuous_id.add continuous_const).measurable
      rw [Measure.map_map (hm _) (hm _)]
      simp [Function.comp_def]
    rw [hmap] at this
    simpa only [sub_eq_add_neg] using this

end Process

section Power

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] {X : ∀ i, Ω i → E} {L : Measure E} [IsProbabilityMeasure L]

/-- The portmanteau lower bound for norm exceedances: if `Xα ⇝ L`, then
`L(‖·‖ > c) ≤ liminf P*(‖Xα‖ > c)`. -/
theorem WeakConv.le_liminf_measure_norm_gt (hX : WeakConv μ X l L) (c : ℝ) :
    L {z | c < ‖z‖} ≤ liminf (fun i => μ i {ω | c < ‖X i ω‖}) l := by
  refine (hX.le_liminf_one_sub_measure_of_isOpen (isOpen_lt continuous_const continuous_norm)
    (G := {z : E | c < ‖z‖})).trans (liminf_le_liminf (Eventually.of_forall fun i => ?_))
  have : μ i univ ≤ μ i {ω | c < ‖X i ω‖} + μ i {ω | X i ω ∉ {z : E | c < ‖z‖}} :=
    (measure_mono fun ω _ => by
      by_cases hω : c < ‖X i ω‖
      · exact Or.inl hω
      · exact Or.inr hω).trans (measure_union_le _ _)
  rw [measure_univ] at this
  exact tsub_le_iff_right.2 this

/-- The portmanteau upper bound for norm exceedances: if `Xα ⇝ L`, then
`limsup P*(‖Xα‖ > c) ≤ L(‖·‖ ≥ c)`. -/
theorem WeakConv.limsup_measure_norm_gt_le (hX : WeakConv μ X l L) (c : ℝ) :
    limsup (fun i => μ i {ω | c < ‖X i ω‖}) l ≤ L {z | c ≤ ‖z‖} := by
  have hF := hX.limsup_measure_le_of_isClosed (F := {z : E | c ≤ ‖z‖})
    (isClosed_le continuous_const continuous_norm)
  refine le_trans (limsup_le_limsup (Eventually.of_forall fun i => ?_)) hF
  exact measure_mono fun ω (hω : c < ‖X i ω‖) => (le_of_lt hω : c ≤ ‖X i ω‖)

/-- If `Xα ⇝ L` and `L(‖·‖ = c) = 0`, then `P*(‖Xα‖ > c) → L(‖·‖ > c)`. -/
theorem WeakConv.tendsto_measure_norm_gt (hX : WeakConv μ X l L) {c : ℝ}
    (hc : L {z | ‖z‖ = c} = 0) :
    Tendsto (fun i => μ i {ω | c < ‖X i ω‖}) l (𝓝 (L {z | c < ‖z‖})) := by
  have heq : L {z | c ≤ ‖z‖} = L {z | c < ‖z‖} := by
    have hu : {z : E | c ≤ ‖z‖} = {z | c < ‖z‖} ∪ {z | ‖z‖ = c} := by
      ext z; simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro hz; rcases hz.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact h.le
        · exact h.ge
    refine le_antisymm ?_ (measure_mono fun z (hz : c < ‖z‖) => (show c ≤ ‖z‖ from hz.le))
    rw [hu]
    exact (measure_union_le _ _).trans (by rw [hc, add_zero])
  exact tendsto_of_le_liminf_of_limsup_le (hX.le_liminf_measure_norm_gt c)
    ((hX.limsup_measure_norm_gt_le c).trans heq.le)

end Power

section PowerKS

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ}

/-- **Example 3.11.13** (power of the Kolmogorov–Smirnov test, p. 555): for a `P`-Donsker class
`𝓕` of measurable `L₂(P)` functions with `‖P‖_𝓕 < ∞` and alternatives `Pₙ` satisfying (3.11.10)
with a measurable `h`, the local power `Pₙⁿ(√n‖ℙₙ − P‖_𝓕 > c)` (an outer probability) satisfies
`P(‖𝔾 + P(·h)‖_𝓕 > c) ≤ liminf` and `limsup ≤ P(‖𝔾 + P(·h)‖_𝓕 ≥ c)`, and converges to
`P(‖𝔾 + P(·h)‖_𝓕 > c)` when `‖𝔾 + P(·h)‖_𝓕` has no atom at `c`. Here `ν` is the law of the
Brownian bridge `𝔾` and the null law is `P₀ = P`. The book states the limit without the atom
condition, which fails only for `𝔾 ≡ 0` and `c = 0`; there the book's statement is false (atomless
`P`, `𝓕 = {1_{{x}} : x ∈ 𝒳}` (measurable singletons), `h = 0`: the power is `1` and
`P(‖𝔾‖_𝓕 > 0) = 0`). For `𝔾 ≢ 0` the condition holds for every `c`
(`tendsto_measure_norm_gt_of_differentiableInQuadraticMean_of_ne_dirac` in
`EmpiricalProcess.Statistics.KolmogorovSmirnovPower`, via the absolute continuity of the shifted
law and Corollary A.2.10). -/
theorem tendsto_measure_norm_gt_of_differentiableInQuadraticMean (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h) {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ}
    (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) (c : ℝ) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      ν.map (· + cv) {z | c < ‖z‖} ≤ liminf (fun n => (Measure.pi fun _ : Fin n => Pn n)
        {y | c < ‖empProcLInfOf P hB y‖}) atTop ∧
      limsup (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < ‖empProcLInfOf P hB y‖})
        atTop ≤ ν.map (· + cv) {z | c ≤ ‖z‖} ∧
      (ν.map (· + cv) {z | ‖z‖ = c} = 0 →
        Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) {y | c < ‖empProcLInfOf P hB y‖})
          atTop (𝓝 (ν.map (· + cv) {z | c < ‖z‖}))) := by
  obtain ⟨hB, ν, hν, -, hnull, cv, hcv, -, halt⟩ :=
    weakConv_empProc_of_differentiableInQuadraticMean hhm hdqm hD hFm hF2 hM
  exact ⟨hB, ν, hν, hnull, cv, hcv, halt.le_liminf_measure_norm_gt c,
    halt.limsup_measure_norm_gt_le c, fun h0 => halt.tendsto_measure_norm_gt h0⟩

end PowerKS

section Example

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {g : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- The pointwise bound behind `differentiableInQuadraticMean_linPath`: for `|g| ≤ 1` and
`n ≥ 1`, `(√n(√(1 + g/√n) − 1) − g/2)² ≤ 1/(4n)`. -/
theorem sq_sqrt_mul_sqrt_one_add_sub_le (hg1 : ∀ x, |g x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) (x : 𝒳) :
    (Real.sqrt n * (Real.sqrt (1 + g x / Real.sqrt n) - 1) - g x / 2) ^ 2 ≤ 1 / (4 * n) := by
  set t := Real.sqrt n with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have ht2 : t ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  set u := g x / t with hu
  have hgu : g x = t * u := by rw [hu]; field_simp
  have hu1 : |u| * t ≤ 1 := by
    rw [hu, abs_div, abs_of_pos htpos, div_mul_cancel₀ _ htpos.ne']; exact hg1 x
  have hu0 : 0 ≤ 1 + u := one_add_div_sqrt_nonneg hg1 n x
  set s := Real.sqrt (1 + u) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + u := Real.sq_sqrt hu0
  -- `s − 1 − u/2 = −(s − 1)²/2` and `(s − 1)² ≤ u²`
  have hid : t * (s - 1) - g x / 2 = -(t * (s - 1) ^ 2 / 2) := by
    rw [hgu]; linear_combination (t / 2) * hs2
  have hsq : (s - 1) ^ 2 ≤ u ^ 2 := by
    have : (s - 1) ^ 2 * (s + 1) ^ 2 = u ^ 2 := by
      have : (s - 1) * (s + 1) = u := by linear_combination hs2
      rw [← this]; ring
    nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  have hu2 : u ^ 2 * t ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self (by positivity) hu1
    nlinarith [sq_abs u]
  rw [hid, neg_sq]
  have hA : t ^ 2 * (s - 1) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)).trans (by nlinarith [hu2])
  have hB : (t ^ 2 * (s - 1) ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hA
  have htne : t ≠ 0 := htpos.ne'
  calc (t * (s - 1) ^ 2 / 2) ^ 2 = (t ^ 2 * (s - 1) ^ 2) ^ 2 / (4 * (n : ℝ)) := by
        rw [← ht2]; field_simp; norm_num
    _ ≤ 1 / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hB (by positivity)

/-- **The path `dPₙ = (1 + g/√n) dP` satisfies (3.11.10) (p. 554)** with `h = g`, for measurable
`|g| ≤ 1`: the integral in (3.11.10) is at most `1/(4n)`. `Pg = 0` is not needed here (it is
needed only for `Pₙ` to be a probability measure). -/
theorem differentiableInQuadraticMean_linPath (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    DifferentiableInQuadraticMean P (linPath P g) g := by
  have hPn : ∀ n, IsFiniteMeasure (linPath P g n) := fun n =>
    isFiniteMeasure_withDensity_ofReal
      ((integrable_const (1 : ℝ)).add ((memLp_of_abs_le_one hgm hg1 1).integrable le_rfl
        |>.div_const (Real.sqrt n))).2
  unfold DifferentiableInQuadraticMean
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (4 * n))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) / (4 * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpm : Measurable fun x => 1 + g x / Real.sqrt n := measurable_const.add (hgm.div_const _)
  have key := lintegral_dqmPath_withDensity (P := P) (Q := linPath P g n) hpm
    (one_add_div_sqrt_nonneg hg1 n) rfl hgm (Real.sqrt n)⁻¹
  have heq : ∀ a b c : ℝ, Real.sqrt n * (a - b) - c = (a - b) / (Real.sqrt n)⁻¹ - c :=
    fun a b c => by rw [div_inv_eq_mul, mul_comm]
  simp_rw [heq]
  rw [key]
  calc ∫⁻ x, ENNReal.ofReal (((Real.sqrt (1 + g x / Real.sqrt n) - 1) / (Real.sqrt n)⁻¹ -
        g x / 2) ^ 2) ∂P ≤ ∫⁻ _, ENNReal.ofReal (1 / (4 * n)) ∂P :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
          rw [div_inv_eq_mul, mul_comm]; exact sq_sqrt_mul_sqrt_one_add_sub_le hg1 hn x)
    _ = ENNReal.ofReal (1 / (4 * n)) := by simp

/-- **Non-vacuity of Theorem 3.11.12, second assertion**
(`weakConv_empProc_centered_of_differentiableInQuadraticMean`): for any law `P` on `ℝ`, the
rational half-line indicators (a `P`-Donsker class) and the path `dPₙ = (1 + g/√n) dP` with
measurable `|g| ≤ 1` and `Pg = 0`, the hypotheses hold (with `Pₙf² ≤ 1`), so under `Pₙⁿ` the
process `√n(ℙₙ − Pₙ)` converges in `ℓ^∞` to the Brownian bridge, the shift `√n(Pₙ − P)`
converges to `P(·g)` (nonzero for the `g` of `exists_linPath_score_nontrivial`). -/
theorem weakConv_empProc_centered_linPath_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) (hg0 : ∫ x, g x ∂P = 0) :
    ∃ hB : IsPointwiseCenteredBounded P ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf ratHalfLineClass, (∀ f : ratHalfLineClass, cv f = ∫ x, (f : ℝ → ℝ) x * g x ∂P) ∧
      Tendsto (alternativeShift P (linPath P g) ratHalfLineClass) atTop (𝓝 cv) ∧
      (∀ᶠ n in atTop, ∀ (y : Fin n → ℝ) (f : ratHalfLineClass),
        (empProcLInfOf P hB y - alternativeShift P (linPath P g) ratHalfLineClass n) f =
          empProc (linPath P g n) f y) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => linPath P g n)
        (fun n y => empProcLInfOf P hB y - alternativeShift P (linPath P g) ratHalfLineClass n)
        atTop ν := by
  have := isProbabilityMeasure_linPath hgm hg1 hg0
  have hFm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker hFm (integrable_const 1) ratHalfLineClass_le_one
  have hsq : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], ∀ f ∈ ratHalfLineClass,
      ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q ≤ ENNReal.ofReal 1 := by
    intro Q _ f hf
    calc ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Q ≤ ∫⁻ _, ENNReal.ofReal 1 ∂Q :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
            have := ratHalfLineClass_le_one f hf x
            nlinarith [abs_nonneg (f x), sq_abs (f x)])
      _ = ENNReal.ofReal 1 := by simp
  exact weakConv_empProc_centered_of_differentiableInQuadraticMean hgm
    (differentiableInQuadraticMean_linPath hgm hg1) hD hFm
    (fun f hf => memLp_of_abs_le_one (hFm f hf) (ratHalfLineClass_le_one f hf) 2)
    (fun f hf => abs_integral_le_integral_of_envelope (integrable_const 1)
      ratHalfLineClass_le_one hf)
    (Eventually.of_forall fun n => hsq (linPath P g n))

end Example

end EmpiricalProcess
