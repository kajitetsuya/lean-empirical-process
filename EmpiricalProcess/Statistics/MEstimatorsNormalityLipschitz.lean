/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimatorsNormalityBracketing
import EmpiricalProcess.Statistics.MEstimatorsNormalityExamples
import EmpiricalProcess.Bracketing.Euclidean

/-!
# Criterion functions Lipschitz in the parameter (Examples 3.2.12 and 3.2.25)

van der Vaart and Wellner (2023), Example 3.2.12 (p. 402, the case `α = 1`) and
Example 3.2.25 (p. 413). Let `X₁, …, Xₙ` be i.i.d. `P` and let the criterion functions satisfy,
for `θ₁, θ₂` in the ball of radius `δ_L` around `θ₀`,
`|m_{θ₁}(x) − m_{θ₂}(x)| ≤ ṁ(x) ‖θ₁ − θ₂‖` with `P ṁ² < ∞`.

## Main results

* `uniformLocalBracketing_of_lipschitz`: the bracketing condition (3.2.9) holds (Example 3.2.12:
  "the bracketing numbers of the class `𝓜_δ` are bounded by the covering numbers of Euclidean
  balls of radius `δ` … hence polynomial"; Example 3.2.25: "the `L₂(P)`-covering numbers of the
  classes `𝓜_δ` are polynomial"). The proof rescales `𝓜_δ` to the unit ball, which makes the
  bracketing numbers at radius `u δ` independent of `δ`, and uses Theorem 2.7.17
  (`l2BracketingNumber_le_of_lipschitz`) with grid nets of a box in `ℝ^d`.
* `abs_sub_le_smul_of_lipschitz`, `eLpNorm_smul_envelope_le`, `tendsto_lindeberg_smul`: the
  envelopes `M_δ = δ ṁ` ("the envelope function `M_δ` can be taken equal to `δ ṁ`") satisfy
  `‖M_δ‖_{P,2} ≤ ‖ṁ‖_{P,2} δ` and the Lindeberg condition `P M_δ² 1{M_δ > η} = o(δ²)`.
* `integral_sq_sub_le_of_lipschitz`: the first display of Theorem 3.2.22 (Example 3.2.12: "the
  first two displayed conditions of the theorem are satisfied").
* `tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz`: **Theorem 3.2.22 for criterion
  functions Lipschitz in the parameter**: under the Lipschitz condition, the covariance condition
  along `δ = n^{-1/2}`, the two-term expansion of `P m_θ`, consistency and near-maximization,
  `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ_{n,θ₀} + o*_P(1)`; neither the rate nor any entropy or envelope
  condition is assumed.
* Non-vacuity (`gaussMean_…_of_lipschitz`, `gaussMean_…_of_bracketing`): (3.2.21),
  Theorem 3.2.22 and Corollary 3.2.24 under (3.2.9), and the Lipschitz form above, in the
  Gaussian mean model `m_θ(x) = θx − θ²/2` under `N(0, 1)`, where `ṁ(x) = |x| + 3` on the ball
  of radius `3`. In this model the remainders in the conclusions of Theorem 3.2.22 and (3.2.21)
  vanish identically (`√n X̄ₙ = 𝔾ₙ id`), so these examples show that the hypotheses can hold
  together for a non-degenerate estimator, not that the remainders tend to zero nontrivially;
  the conclusion of Corollary 3.2.24 is the central limit theorem `√n X̄ₙ ⇝ N(0, 1)`.

## Deviations and scope

* The parameter space is a finite-dimensional real inner product space `E` with an orthonormal
  basis indexed by `Fin d`; the Lipschitz condition is required on an open ball around `θ₀`
  (the book: "a neighborhood"), and `ṁ ≥ 0` is measurable.
* Example 3.2.12 for `α < 1` (rate `n^{1/(4−2α)}`) and its limit distribution through
  Theorem 3.2.10 are not formalized here; for `α = 1` the conclusion is Theorem 3.2.22 as above.
  Example 3.2.25 is formalized up to its last step: the replacement of `𝔾ₙṁ_{n,θ₀}` by
  `𝔾ₙṁ_θ₀` under differentiability in quadratic mean and the identification `Σ = P ṁ_θ₀ ṁ_θ₀'`
  are not formalized (the covariance condition is a hypothesis).
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace EmpiricalProcess.MEstimators

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The bracketing condition (3.2.9) for Lipschitz criterion functions -/

section Bracketing

variable {d : ℕ}

/-- `‖∑ᵢ vᵢ bᵢ‖ ≤ d · max_i |vᵢ|` for an orthonormal family `b` indexed by `Fin d`. -/
theorem norm_sum_smul_le_card_mul_dist (b : OrthonormalBasis (Fin d) ℝ E) (v w : Fin d → ℝ) :
    ‖∑ i, (v i - w i) • b i‖ ≤ d * dist v w := by
  calc ‖∑ i, (v i - w i) • b i‖ ≤ ∑ i, ‖(v i - w i) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |v i - w i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin d, dist v w := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.dist_eq]
        exact dist_le_pi_dist v w i
    _ = d * dist v w := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The bracketing condition (3.2.9) for criterion functions Lipschitz in the parameter**
(van der Vaart and Wellner (2023), Example 3.2.12, p. 402, `α = 1`, and Example 3.2.25, p. 413).
If `|m_{θ₁} − m_{θ₂}| ≤ ṁ ‖θ₁ − θ₂‖` on the ball of radius `δ_L` around `θ₀`, with `ṁ ≥ 0`
measurable and `P ṁ² < ∞`, then `UniformLocalBracketing P m θ₀ δ_L`.

Proof: for `0 < δ < δ_L` parametrize `𝓜_δ` by `v ↦ m_{θ₀+δ∑ vᵢbᵢ} − m_θ₀` on
`{v ∈ ℝ^d : ‖∑ vᵢ bᵢ‖ < 1} ⊆ [−1, 1]^d`; this is Lipschitz for the sup-distance with envelope
`δ d ṁ`, so Theorem 2.7.17 (`l2BracketingNumber_le_of_lipschitz`) with a grid net
(`exists_net_of_subset_box_le`) of mesh `ε = u / (2(d + 1)(‖ṁ‖_{P,2} + 1))` gives
`N_[](u δ, 𝓜_δ, L₂(P)) ≤ (K/u)^d` with `K` independent of `δ`, so that
`√(1 + log N_[](u δ, 𝓜_δ)) ≤ 1 + √(dK) u^{-1/2}`, which is integrable on `(0, 1]`. -/
theorem uniformLocalBracketing_of_lipschitz (b : OrthonormalBasis (Fin d) ℝ E)
    (m : E → 𝒳 → ℝ) (θ0 : E) (hm : ∀ θ, Measurable (m θ)) {δL : ℝ} {mdot : 𝒳 → ℝ}
    (hmdm : Measurable mdot) (hmd0 : ∀ x, 0 ≤ mdot x) (hmd2 : MemLp mdot 2 P)
    (hlip : ∀ θ1 θ2, ‖θ1 - θ0‖ < δL → ‖θ2 - θ0‖ < δL → ∀ x,
      |m θ1 x - m θ2 x| ≤ mdot x * ‖θ1 - θ2‖) :
    UniformLocalBracketing P m θ0 δL := by
  have hct : eLpNorm mdot 2 P ≠ ⊤ := hmd2.eLpNorm_ne_top
  set c := (eLpNorm mdot 2 P).toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  set Kc : ℝ := 8 * (d + 1) * (c + 1) with hKcdef
  have hKc : 0 < Kc := by positivity
  set B : ℝ := d * Kc with hBdef
  have hB : 0 ≤ B := by positivity
  -- the pointwise bound, uniform in `δ`
  have hpt : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioo 0 δL,
      entropyIntegrand (l2BracketingNumber P (ENNReal.ofReal (u * δ)) (critDiffClass m θ0 δ)) ≤
        1 + ENNReal.ofReal (Real.sqrt B) * ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
    rintro u ⟨hu0, hu1⟩ δ ⟨hδ0, hδL⟩
    set A : Set (Fin d → ℝ) := {v | ‖∑ i, v i • b i‖ < 1} with hAdef
    have hA : ∀ v ∈ A, ∀ i, |v i| ≤ 1 := by
      intro v hv i
      have h1 : ⟪b i, ∑ j, v j • b j⟫ = v i := b.orthonormal.inner_right_fintype v i
      have h2 := abs_real_inner_le_norm (b i) (∑ j, v j • b j)
      rw [h1, b.orthonormal.1 i, one_mul] at h2
      exact h2.trans (le_of_lt hv)
    have h0A : (0 : Fin d → ℝ) ∈ A := by simp [hAdef]
    set f : A → 𝒳 → ℝ := fun v x => m (θ0 + δ • ∑ i, (v : Fin d → ℝ) i • b i) x - m θ0 x
      with hfdef
    have hfm : ∀ v, Measurable (f v) := fun v => (hm _).sub (hm _)
    have hft0 : MemLp (f ⟨0, h0A⟩) 2 P := by
      have : f ⟨0, h0A⟩ = 0 := by funext x; simp [hfdef]
      rw [this]
      exact MemLp.zero
    set F : 𝒳 → ℝ := (δ * d) • mdot with hFdef
    have hFm : Measurable F := hmdm.const_smul _
    have hF0 : ∀ x, 0 ≤ F x := fun x => by
      simp only [hFdef, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hmd0 x)
    have hF2 : MemLp F 2 P := hmd2.const_smul _
    have hball : ∀ v : A, ‖(θ0 + δ • ∑ i, (v : Fin d → ℝ) i • b i) - θ0‖ < δL := by
      intro v
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      calc δ * ‖∑ i, (v : Fin d → ℝ) i • b i‖ ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt v.2) hδ0.le
        _ < δL := by rw [mul_one]; exact hδL
    have hlip' : ∀ s t : A, ∀ x, |f s x - f t x| ≤ dist s t * F x := by
      intro s t x
      have h1 := hlip _ _ (hball s) (hball t) x
      have heq : (θ0 + δ • ∑ i, (s : Fin d → ℝ) i • b i) -
          (θ0 + δ • ∑ i, (t : Fin d → ℝ) i • b i) =
            δ • ∑ i, ((s : Fin d → ℝ) i - (t : Fin d → ℝ) i) • b i := by
        rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
        simp_rw [sub_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0] at h1
      have h2 := norm_sum_smul_le_card_mul_dist b (s : Fin d → ℝ) (t : Fin d → ℝ)
      rw [← Subtype.dist_eq] at h2
      have hfx : f s x - f t x = m (θ0 + δ • ∑ i, (s : Fin d → ℝ) i • b i) x -
          m (θ0 + δ • ∑ i, (t : Fin d → ℝ) i • b i) x := by
        simp only [hfdef]; ring
      rw [hfx]
      simp only [hFdef, Pi.smul_apply, smul_eq_mul]
      calc _ ≤ mdot x * (δ * ‖∑ i, ((s : Fin d → ℝ) i - (t : Fin d → ℝ) i) • b i‖) := h1
        _ ≤ mdot x * (δ * (d * dist s t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hδ0.le) (hmd0 x)
        _ = dist s t * (δ * d * mdot x) := by ring
    -- the net
    set ε : ℝ := u / (2 * (d + 1) * (c + 1)) with hεdef
    have hε : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 2 * (d + 1) * (c + 1) := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      linarith
    obtain ⟨S, hSc, hS⟩ := exists_net_of_subset_box_le (A := A) zero_le_one hA hε hε1
    have hη : ENNReal.ofReal (2 * ε) * eLpNorm F 2 P < ENNReal.ofReal (u * δ) := by
      rw [hFdef, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity),
        ← ENNReal.ofReal_toReal hct, ← hcdef, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have key : 2 * ε * (δ * d * c) = u * δ * (d * c / ((d + 1) * (c + 1))) := by
        rw [hεdef]; field_simp
      rw [key]
      have : (d : ℝ) * c / ((d + 1) * (c + 1)) < 1 :=
        (div_lt_one (by positivity)).2 (by nlinarith)
      have huδ : 0 < u * δ := by positivity
      nlinarith
    have hN := l2BracketingNumber_le_of_lipschitz (P := P) hfm hft0 hFm hF0 hF2 hlip' hε.le hS hη
    have hsub : critDiffClass m θ0 δ ⊆ range f := by
      rintro _ ⟨θ, hθ, rfl⟩
      have hθ' : ‖θ - θ0‖ < δ := hθ
      set v : Fin d → ℝ := fun i => ⟪b i, θ - θ0⟫ / δ with hvdef
      have hsum : ∑ i, v i • b i = δ⁻¹ • (θ - θ0) := by
        simp only [hvdef, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, b.sum_repr']
      have hvA : v ∈ A := by
        show ‖∑ i, v i • b i‖ < 1
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ0, inv_mul_lt_iff₀ hδ0,
          mul_one]
        exact hθ'
      refine ⟨⟨v, hvA⟩, ?_⟩
      funext x
      simp only [hfdef]
      rw [hsum, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul, add_sub_cancel]
    refine (entropyIntegrand_mono ((bracketingNumber_mono_set hsub).trans hN)).trans ?_
    simp only [entropyIntegrand, ENat.natCast_ne_top, ite_false, ENat.toNat_natCast]
    have hKu : (2 * 1 + 2) / ε = Kc / u := by
      rw [hεdef, hKcdef]; field_simp; ring
    rw [hKu] at hSc
    have hlog : Real.log (S.card : ℝ) ≤ B / u := by
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      have hKu0 : 0 < Kc / u := by positivity
      calc Real.log (S.card : ℝ) ≤ Real.log ((Kc / u) ^ d) :=
            Real.log_le_log (by exact_mod_cast hpos) hSc
        _ = d * Real.log (Kc / u) := Real.log_pow _ _
        _ ≤ d * (Kc / u) := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos hKu0).trans (by linarith)) (by positivity)
        _ = B / u := by rw [hBdef]; ring
    have hrpow : u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by
      rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
    rw [hrpow, ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBu : Real.sqrt B * (Real.sqrt u)⁻¹ = Real.sqrt (B / u) := by
      rw [Real.sqrt_div' _ hu0.le, div_eq_mul_inv]
    rw [hBu]
    calc Real.sqrt (1 + Real.log (S.card : ℝ)) ≤ Real.sqrt (1 + B / u) :=
          Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt 1 + Real.sqrt (B / u) :=
          sqrt_add_le_add_sqrt zero_le_one (by positivity)
      _ = 1 + Real.sqrt (B / u) := by rw [Real.sqrt_one]
  -- integrability of the bound
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc fun u hu =>
    iSup₂_le fun δ hδ => hpt u hu δ hδ)
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioc_rpow_neg_half zero_le_one]
  simp only [setLIntegral_const, Real.volume_Ioc, sub_zero, Real.sqrt_one, mul_one,
    ENNReal.ofReal_one]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

end Bracketing

/-! ### Envelopes `δ ṁ` and the first display of Theorem 3.2.22 -/

section Envelope

omit [MeasurableSpace 𝒳] [InnerProductSpace ℝ E] in
/-- `M_δ = δ ṁ` is an envelope of `𝓜_δ` for `δ ≤ δ_L` (Example 3.2.12, p. 402: "the envelope
function `M_δ` can be taken equal to `δ^α ṁ`", here `α = 1`). -/
theorem abs_sub_le_smul_of_lipschitz {m : E → 𝒳 → ℝ} {θ0 : E} {δL : ℝ} {mdot : 𝒳 → ℝ}
    (hmd0 : ∀ x, 0 ≤ mdot x)
    (hlip : ∀ θ1 θ2, ‖θ1 - θ0‖ < δL → ‖θ2 - θ0‖ < δL → ∀ x,
      |m θ1 x - m θ2 x| ≤ mdot x * ‖θ1 - θ2‖)
    {δ : ℝ} (hδL : δ ≤ δL) (θ : E) (hθ : ‖θ - θ0‖ < δ) (x : 𝒳) :
    |m θ x - m θ0 x| ≤ (δ • mdot) x := by
  have hδ0 : 0 < δ := (norm_nonneg _).trans_lt hθ
  have h := hlip θ θ0 (hθ.trans_le hδL) (by simpa using hδ0.trans_le hδL) x
  simp only [Pi.smul_apply, smul_eq_mul]
  calc _ ≤ mdot x * ‖θ - θ0‖ := h
    _ ≤ mdot x * δ := mul_le_mul_of_nonneg_left hθ.le (hmd0 x)
    _ = δ * mdot x := mul_comm _ _

/-- `‖δ ṁ‖_{P,2} = ‖ṁ‖_{P,2} δ` (the book's `P*M_δ² ≲ δ²`, Example 3.2.25). -/
theorem eLpNorm_smul_envelope_le (mdot : 𝒳 → ℝ) (hmd2 : MemLp mdot 2 P) {δ : ℝ} (hδ : 0 ≤ δ) :
    eLpNorm (δ • mdot) 2 P ≤ ENNReal.ofReal ((eLpNorm mdot 2 P).toReal * δ) := by
  have h := ENNReal.ofReal_toReal hmd2.eLpNorm_ne_top
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hδ]
  refine le_of_eq ?_
  calc ENNReal.ofReal δ * eLpNorm mdot 2 P =
        ENNReal.ofReal δ * ENNReal.ofReal (eLpNorm mdot 2 P).toReal := by rw [h]
    _ = _ := by rw [← ENNReal.ofReal_mul hδ, mul_comm]

/-- **The Lindeberg condition for `M_δ = δ ṁ`**: `P M_δ² 1{M_δ > η} = o(δ²)` for every `η > 0`
when `P ṁ² < ∞` (dominated convergence: `P(δṁ)² 1{δṁ > η}/δ² = P ṁ² 1{ṁ > η/δ}`). -/
theorem tendsto_lindeberg_smul {mdot : 𝒳 → ℝ} (hmdm : Measurable mdot)
    (hmd2 : MemLp mdot 2 P) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun δ => (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) ((δ • mdot) x) ∂P) /
      δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun δ : ℝ => ∫ x, {u : ℝ | η / δ < u}.indicator (fun u => u ^ 2) (mdot x) ∂P)
      =ᶠ[𝓝[>] 0] fun δ =>
        (∫ x, {u : ℝ | η < u}.indicator (fun u => u ^ 2) ((δ • mdot) x) ∂P) / δ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : η / δ < mdot x
    · have h' : η < δ * mdot x := by rwa [div_lt_iff₀ hδ, mul_comm] at h
      simp only [h, h', ↓reduceIte]
      field_simp
    · have h' : ¬ η < δ * mdot x := fun h'' => h (by rwa [div_lt_iff₀ hδ, mul_comm])
      simp only [h, h', ↓reduceIte, zero_div]
  refine Tendsto.congr' hev ?_
  have hinf : Tendsto (fun δ : ℝ => η / δ) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hη
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝[>] (0 : ℝ))
    (F := fun δ x => {u : ℝ | η / δ < u}.indicator (fun u => u ^ 2) (mdot x))
    (f := fun _ => (0 : ℝ)) (fun x => mdot x ^ 2) ?_ ?_ hmd2.integrable_sq ?_
  · simpa using hlim
  · exact Eventually.of_forall fun δ =>
      (((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp hmdm).aestronglyMeasurable
  · refine Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun u _ => sq_nonneg u) _)]
    exact Set.indicator_le_self' (fun u _ => sq_nonneg u) _
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hinf.eventually_gt_atTop (mdot x)] with δ hδ
    simp [not_lt.2 hδ.le]

/-- **The first display of Theorem 3.2.22 for Lipschitz criterion functions** (Example 3.2.12,
p. 402): `P(m_{θ₀+δg} − m_{θ₀+δh})² ≤ δ² ‖g − h‖² P ṁ²` for `δ‖g‖, δ‖h‖ < δ_L`, so the
first display holds in the `ε`-`δ` form of `asymptoticallyEquicontinuous_localDiff_of_bracketing`
with `ε = (γ / (P ṁ² + 1))^{1/2}` and `δ₁ = δ_L / (max K 0 + 1)`. -/
theorem integral_sq_sub_le_of_lipschitz {m : E → 𝒳 → ℝ} {θ0 : E} {δL : ℝ} (hδL : 0 < δL)
    {mdot : 𝒳 → ℝ} (hmd2 : MemLp mdot 2 P)
    (hlip : ∀ θ1 θ2, ‖θ1 - θ0‖ < δL → ‖θ2 - θ0‖ < δL → ∀ x,
      |m θ1 x - m θ2 x| ≤ mdot x * ‖θ1 - θ2‖) :
    ∀ K γ : ℝ, 0 < γ → ∃ ε > 0, ∃ δ1 > 0, ∀ δ, 0 < δ → δ < δ1 → ∀ g h : E,
      ‖g‖ ≤ K → ‖h‖ ≤ K → ‖g - h‖ < ε →
        ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P ≤ γ * δ ^ 2 := by
  intro K γ hγ
  set C2 := ∫ x, mdot x ^ 2 ∂P with hC2
  have hC20 : 0 ≤ C2 := integral_nonneg fun x => sq_nonneg _
  have hK1 : 0 < max K 0 + 1 := by positivity
  refine ⟨Real.sqrt (γ / (C2 + 1)), Real.sqrt_pos.2 (by positivity), δL / (max K 0 + 1),
    by positivity, fun δ hδ hδ1 g h hg hh hgh => ?_⟩
  have hball : ∀ k : E, ‖k‖ ≤ K → ‖(θ0 + δ • k) - θ0‖ < δL := by
    intro k hk
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    rw [lt_div_iff₀ hK1] at hδ1
    nlinarith [le_max_left K 0, norm_nonneg k]
  have hpt : ∀ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ≤
      (δ ^ 2 * ‖g - h‖ ^ 2) * mdot x ^ 2 := by
    intro x
    have h1 := hlip _ _ (hball g hg) (hball h hh) x
    have heq : (θ0 + δ • g) - (θ0 + δ • h) = δ • (g - h) := by
      rw [add_sub_add_left_eq_sub, smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at h1
    rw [← sq_abs]
    calc |m (θ0 + δ • g) x - m (θ0 + δ • h) x| ^ 2 ≤ (mdot x * (δ * ‖g - h‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by ring
  have hint : Integrable (fun x => (δ ^ 2 * ‖g - h‖ ^ 2) * mdot x ^ 2) P :=
    hmd2.integrable_sq.const_mul _
  have hε2 : ‖g - h‖ ^ 2 ≤ γ / (C2 + 1) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hgh.le 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hgC : ‖g - h‖ ^ 2 * C2 ≤ γ := by
    calc ‖g - h‖ ^ 2 * C2 ≤ γ / (C2 + 1) * C2 := mul_le_mul_of_nonneg_right hε2 hC20
      _ ≤ γ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  calc ∫ x, (m (θ0 + δ • g) x - m (θ0 + δ • h) x) ^ 2 ∂P
      ≤ ∫ x, (δ ^ 2 * ‖g - h‖ ^ 2) * mdot x ^ 2 ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hint
          (Eventually.of_forall hpt)
    _ = δ ^ 2 * ‖g - h‖ ^ 2 * C2 := integral_const_mul _ _
    _ ≤ γ * δ ^ 2 := by nlinarith [sq_nonneg δ]

end Envelope

/-! ### Theorem 3.2.22 for criterion functions Lipschitz in the parameter -/

section Theorem3222

variable [IsProbabilityMeasure P] [FiniteDimensional ℝ E] {d : ℕ}

/-- **Theorem 3.2.22 for criterion functions Lipschitz in the parameter** (van der Vaart and
Wellner (2023), Example 3.2.12, p. 402, `α = 1`, and Example 3.2.25, p. 413). Let
`X₁, …, Xₙ` be i.i.d. `P`, `E` finite-dimensional with orthonormal basis `b`, `m_θ` measurable
and `P`-integrable with `|m_{θ₁} − m_{θ₂}| ≤ ṁ ‖θ₁ − θ₂‖` on the ball of radius `δ_L` around
`θ₀` (`ṁ ≥ 0` measurable, `P ṁ² < ∞`). Assume the covariance condition
`P(√n(m_{θ₀+g/√n} − m_{θ₀+h/√n}))² → ⟪Σ(g − h), g − h⟫` (the book, Example 3.2.12:
`P(m_{θ₀+δg} − m_θ₀)(m_{θ₀+δh} − m_θ₀) ≍ δ² E G(g)G(h)`), the two-term expansion
`P m_{θ₀+h} = P m_θ₀ + ½ h'Vh + o(‖h‖²)` (`V` symmetric, `h'Vh ≤ −c‖h‖²`, right inverse
`V⁻¹`), `θ̂ₙ ∈ Θ` (a neighbourhood of `θ₀`), `θ̂ₙ = θ₀ + o*_P(1)` and
`ℙₙ m_θ̂ₙ ≥ sup_Θ ℙₙ m_θ − o_P(n⁻¹)`. Then `√n(θ̂ₙ − θ₀) = −V⁻¹𝔾ₙṁ_{n,θ₀} + o*_P(1)`.

No rate, envelope or entropy condition is assumed: with `M_δ = δ ṁ` they follow from the
Lipschitz condition (`uniformLocalBracketing_of_lipschitz`, `eLpNorm_smul_envelope_le`,
`tendsto_lindeberg_smul`, `integral_sq_sub_le_of_lipschitz`), and the theorem is
`tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`. -/
theorem tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz (Θ : Set E) (θ0 : E)
    (hΘ : Θ ∈ 𝓝 θ0) (m : E → 𝒳 → ℝ) (hint : ∀ θ, Integrable (m θ) P)
    (hm : ∀ θ, Measurable (m θ)) (b : OrthonormalBasis (Fin d) ℝ E) {δL : ℝ} (hδL : 0 < δL)
    {mdot : 𝒳 → ℝ} (hmdm : Measurable mdot) (hmd0 : ∀ x, 0 ≤ mdot x) (hmd2 : MemLp mdot 2 P)
    (hlip : ∀ θ1 θ2, ‖θ1 - θ0‖ < δL → ‖θ2 - θ0‖ < δL → ∀ x,
      |m θ1 x - m θ2 x| ≤ mdot x * ‖θ1 - θ2‖)
    (S : E →L[ℝ] E)
    (hcov : ∀ g h : E, Tendsto (fun n : ℕ =>
      ∫ x, (localDiff m θ0 n g x - localDiff m θ0 n h x) ^ 2 ∂P) atTop (𝓝 ⟪S (g - h), g - h⟫))
    (X : ∀ K : ℝ, ∀ n, (Fin n → 𝒳) → LInf (Metric.closedBall (0 : E) K))
    (hX : ∀ K n y (h : Metric.closedBall (0 : E) K),
      X K n y h = empProc P (localDiff m θ0 n h) y)
    (V : E →L[ℝ] E) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {c : ℝ} (hc : 0 < c)
    (hVneg : ∀ h, ⟪V h, h⟫ ≤ -c * ‖h‖ ^ 2) (Vinv : E → E) (hVinv : ∀ z, V (Vinv z) = z)
    (hTaylor : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, ‖h‖ < δ →
      |∫ x, m (θ0 + h) x ∂P - ∫ x, m θ0 x ∂P - 1 / 2 * ⟪V h, h⟫| ≤ ε * ‖h‖ ^ 2)
    (θh : ∀ n, (Fin n → 𝒳) → E) (hθhΘ : ∀ n y, θh n y ∈ Θ)
    (hcons : TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P)
      fun n y => ‖θh n y - θ0‖)
    (hnear : ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {y | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, m (θh n y) (y i) + η / n < (n : ℝ)⁻¹ * ∑ i, m θ (y i)}) atTop (𝓝 0)) :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => P) fun n y =>
      ‖Real.sqrt n • (θh n y - θ0) + Vinv (localScore P m θ0 b y)‖ :=
  tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing Θ θ0 hΘ m hint hm b hδL
    (fun δ => δ • mdot) (fun δ _ _ => hmdm.const_smul δ)
    (fun _ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz hmd0 hlip hδ.le θ hθ x)
    (fun _ hδ _ => eLpNorm_smul_envelope_le mdot hmd2 hδ.le) (tendsto_lindeberg_smul hmdm hmd2)
    (uniformLocalBracketing_of_lipschitz b m θ0 hm hmdm hmd0 hmd2 hlip)
    (integral_sq_sub_le_of_lipschitz hδL hmd2 hlip) S hcov X hX V hV hc hVneg Vinv hVinv
    hTaylor θh hθhΘ hcons hnear

end Theorem3222

/-! ### Non-vacuity: the Gaussian mean model -/

section GaussMean

/-- The Lipschitz bound `|m_{θ₁} − m_{θ₂}| ≤ (|x| + 3)|θ₁ − θ₂|` for `|θ₁|, |θ₂| < 3` in the
Gaussian mean model `m_θ(x) = θx − θ²/2`. -/
theorem abs_gaussMeanCrit_sub_le_lipschitz (θ1 θ2 : ℝ) (h1 : ‖θ1 - 0‖ < 3) (h2 : ‖θ2 - 0‖ < 3)
    (x : ℝ) : |gaussMeanCrit θ1 x - gaussMeanCrit θ2 x| ≤ (|x| + 3) * ‖θ1 - θ2‖ := by
  rw [sub_zero, Real.norm_eq_abs, abs_lt] at h1 h2
  rw [Real.norm_eq_abs]
  have heq : gaussMeanCrit θ1 x - gaussMeanCrit θ2 x = (θ1 - θ2) * (x - (θ1 + θ2) / 2) := by
    simp only [gaussMeanCrit]
    ring
  rw [heq, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h3 : |(θ1 + θ2) / 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  calc |x - (θ1 + θ2) / 2| ≤ |x| + |(θ1 + θ2) / 2| := abs_sub _ _
    _ ≤ |x| + 3 := by linarith

theorem gaussMean_measurable_lipEnvelope : Measurable fun x : ℝ => |x| + 3 :=
  (continuous_abs.add continuous_const).measurable

theorem gaussMean_memLp_lipEnvelope : MemLp (fun x : ℝ => |x| + 3) 2 (gaussianReal 0 1) :=
  gaussMean_memLp_two_id.norm.add (memLp_const _)

/-- Consistency of the sample mean, from `√n X̄ₙ = O*_P(1)`. -/
theorem gaussMean_tendstoZero_piMean :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      fun n y => ‖piMean n y - 0‖ :=
  tendstoZero_of_boundedOuterProb_mul (r := fun n : ℕ => Real.sqrt n)
    (Y := fun n y => ‖piMean n y - 0‖) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (fun _ _ => norm_nonneg _) boundedOuterProb_sqrt_mul_piMean

/-- **Non-vacuity of `tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz`** (hence of
`tendstoZero_sqrt_mul_sub_add_localScore_of_bracketing`, `boundedOuterProb_sqrt_mul_of_bracketing`
and `asymptoticallyEquicontinuous_localDiff_of_bracketing`): in the Gaussian mean model on
`(ℝⁿ, N(0, 1)ⁿ)` (`θ₀ = 0`, `b = (1)`, `Σ = 1`, `V = −1`, `ṁ(x) = |x| + 3` on the ball of
radius `3`), all hypotheses hold for the sample mean. The `√n`-rate and the asymptotic
equicontinuity are derived, not assumed. The conclusion is an exact identity in this model:
the quantity inside the norm is identically `0`. -/
theorem gaussMean_tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n y =>
      ‖Real.sqrt n • (piMean n y - 0) + -(localScore (gaussianReal 0 1) gaussMeanCrit 0
        (OrthonormalBasis.singleton (Fin 1) ℝ) y)‖ :=
  tendstoZero_sqrt_mul_sub_add_localScore_of_lipschitz univ 0 univ_mem gaussMeanCrit
    (fun θ => (gaussMean_integrable_id.const_mul θ).sub (integrable_const _))
    (fun θ => (measurable_id.const_mul θ).sub measurable_const)
    (OrthonormalBasis.singleton (Fin 1) ℝ) (δL := 3) (by norm_num) gaussMean_measurable_lipEnvelope
    (fun x => by positivity) gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz
    (ContinuousLinearMap.id ℝ ℝ) tendsto_integral_localDiff_gaussMeanCrit_sq gaussMeanLocalProc
    (fun K _ y h => gaussMeanLocalProc_apply K y h) gaussMeanV
    (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply,
        inner_neg_left, real_inner_self_eq_norm_sq]
      linarith)
    (fun z => -z) (fun z => by simp [gaussMeanV]) gaussMean_taylor piMean
    (fun _ _ => mem_univ _) gaussMean_tendstoZero_piMean gaussMean_near_pi

/-- **Non-vacuity of `tendstoZero_localRem_of_bracketing`** ((3.2.21) under (3.2.9)): in the
Gaussian mean model with `M_δ = δ(|x| + 3)`, `δ₀ = 3` and `θ̃ₙ = X̄ₙ`, all hypotheses hold.
The remainder is identically `0` in this model (the criterion is linear in `x`). -/
theorem gaussMean_tendstoZero_localRem_of_bracketing :
    TendstoZeroOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n y =>
      empProc (gaussianReal 0 1)
          (fun x => Real.sqrt n * (gaussMeanCrit (piMean n y) x - gaussMeanCrit 0 x)) y -
        ⟪Real.sqrt n • (piMean n y - 0), localScore (gaussianReal 0 1) gaussMeanCrit 0
          (OrthonormalBasis.singleton (Fin 1) ℝ) y⟫ :=
  tendstoZero_localRem_of_bracketing gaussMeanCrit 0 (OrthonormalBasis.singleton (Fin 1) ℝ)
    (fun θ => (measurable_id.const_mul θ).sub measurable_const) (δ0 := 3) (by norm_num)
    (fun δ => δ • fun x : ℝ => |x| + 3) (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ _ => gaussMean_memLp_lipEnvelope.const_smul δ)
    (fun _ _ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz hδ.le θ hθ x)
    (tendsto_lindeberg_smul gaussMean_measurable_lipEnvelope gaussMean_memLp_lipEnvelope)
    (uniformLocalBracketing_of_lipschitz (OrthonormalBasis.singleton (Fin 1) ℝ) gaussMeanCrit 0
      (fun θ => (measurable_id.const_mul θ).sub measurable_const) gaussMean_measurable_lipEnvelope
      (fun x => by positivity) gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz)
    (integral_sq_sub_le_of_lipschitz (by norm_num) gaussMean_memLp_lipEnvelope
      abs_gaussMeanCrit_sub_le_lipschitz)
    (ContinuousLinearMap.id ℝ ℝ) tendsto_integral_localDiff_gaussMeanCrit_sq gaussMeanLocalProc
    (fun K _ y h => gaussMeanLocalProc_apply K y h) piMean boundedOuterProb_sqrt_mul_piMean

/-- **Non-vacuity of `weakConv_sqrt_mul_sub_of_bracketing`** (Corollary 3.2.24 under (3.2.9)):
in the Gaussian mean model on `(ℝⁿ, N(0, 1)ⁿ)` (`θ₀ = 0`, `b = (1)`, `Σ = 1`, `V = W = −1`,
envelopes `M_δ = δ(|x| + 3)`, `δ₀ = 3`), all hypotheses hold for the sample mean, and `√n X̄ₙ`
converges weakly to the image of `N(0, 1)` (as `multivariateGaussian` on `ℝ¹`) under
`v ↦ v₀`. The hypotheses of `weakConv_repr_sqrt_mul_sub_of_bracketing` are the same. -/
theorem gaussMean_weakConv_sqrt_mul_of_bracketing :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • (piMean n y - 0)) atTop
      ((multivariateGaussian 0 (Matrix.of fun j l =>
        (⟪ContinuousLinearMap.id ℝ ℝ (OrthonormalBasis.singleton (Fin 1) ℝ j),
            OrthonormalBasis.singleton (Fin 1) ℝ l⟫ +
          ⟪ContinuousLinearMap.id ℝ ℝ (OrthonormalBasis.singleton (Fin 1) ℝ l),
            OrthonormalBasis.singleton (Fin 1) ℝ j⟫) / 2)).map
        fun v => -gaussMeanV ((OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm v)) :=
  weakConv_sqrt_mul_sub_of_bracketing univ 0 univ_mem gaussMeanCrit
    (fun θ => (gaussMean_integrable_id.const_mul θ).sub (integrable_const _))
    (fun θ => (measurable_id.const_mul θ).sub measurable_const)
    (OrthonormalBasis.singleton (Fin 1) ℝ) (fun δ => δ • fun x : ℝ => |x| + 3)
    (fun δ _ _ => gaussMean_measurable_lipEnvelope.const_smul δ)
    (fun δ _ _ => gaussMean_memLp_lipEnvelope.const_smul δ)
    (fun δ hδ θ hθ x => abs_sub_le_smul_of_lipschitz (fun x => by positivity)
      abs_gaussMeanCrit_sub_le_lipschitz (hδ.trans (by norm_num : (2 : ℝ) ≤ 3)) θ hθ x)
    (tendsto_lindeberg_smul gaussMean_measurable_lipEnvelope gaussMean_memLp_lipEnvelope) (δ0 := 3)
    (by norm_num) (fun _ hδ _ => eLpNorm_smul_envelope_le _ gaussMean_memLp_lipEnvelope hδ.le)
    (uniformLocalBracketing_of_lipschitz (OrthonormalBasis.singleton (Fin 1) ℝ) gaussMeanCrit 0
      (fun θ => (measurable_id.const_mul θ).sub measurable_const) gaussMean_measurable_lipEnvelope
      (fun x => by positivity) gaussMean_memLp_lipEnvelope abs_gaussMeanCrit_sub_le_lipschitz)
    (integral_sq_sub_le_of_lipschitz (by norm_num) gaussMean_memLp_lipEnvelope
      abs_gaussMeanCrit_sub_le_lipschitz)
    (ContinuousLinearMap.id ℝ ℝ) tendsto_integral_localDiff_gaussMeanCrit_sq gaussMeanLocalProc
    (fun K _ y h => gaussMeanLocalProc_apply K y h) gaussMeanV
    (fun x y => by simp [gaussMeanV]) one_pos
    (fun h => by
      simp only [gaussMeanV, neg_apply, ContinuousLinearMap.id_apply,
        inner_neg_left, real_inner_self_eq_norm_sq]
      linarith)
    gaussMeanV (fun z => by simp [gaussMeanV]) gaussMean_taylor piMean
    (fun _ _ => mem_univ _) gaussMean_tendstoZero_piMean gaussMean_near_pi

end GaussMean

end EmpiricalProcess.MEstimators
