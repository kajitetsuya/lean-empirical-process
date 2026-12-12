/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianMSE

/-!
# The third-order expansion of the signed density from the median-product form

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203-2219, Supplemental Material, Section A.2
(Condition MS, p. 14; Lemma MS and the coefficients `F₀^{(i,j)}`, pp. 15-16; proof of
Lemma MS, pp. 18-19), and the median condition of the main paper, Section 4.1, p. 2211.

`MsKappaTaylorThree` asks for a third-order expansion of the signed density
`κ(v, t) = G(v, t) f(v, t)` at the band centre `t₀(v) = -⟪v, θ₀⟫`, with a jointly measurable,
bounded, monotone modulus. Two steps toward deriving it from Condition MS are proved here.

* `msKappaTaylorThree_of_isLittleO`: a pointwise little-o expansion, a global cubic bound,
  continuity in `t` and measurability give the structure, with the explicit modulus
  `msKappaModulus` (a supremum over rational increments).
* `msKappaTaylorThree_of_median_product`: if `G(v, t₀) = 0` (the median condition), `G(v, ·)`
  has a third-order and `f(v, ·)` a second-order expansion with bounded remainders, then `κ`
  has the third-order expansion with coefficients
  `a₁ = g₁f₀`, `a₂ = 2g₁f₁ + g₂f₀`, `a₃ = 3g₁f₂ + 3g₂f₁ + g₃f₀` (Leibniz).

Not proved here: the expansions of `G(v, ·)` and `f(v, ·)` from Condition MS (i)-(ii) with
`S_F ≥ 3` (Taylor's theorem with bounded derivatives) and the measurability of their
coefficients. These remain explicit hypotheses.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory Filter Topology Set Asymptotics
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The remainder of the third-order expansion of `κ(v, ·)` at `-⟪v, θ₀⟫`. -/
noncomputable def msKappaRem (κ : E → ℝ → ℝ) (θ0 : E) (a1 a2 a3 : E → ℝ) (v : E) (w : ℝ) : ℝ :=
  κ v (-⟪v, θ0⟫ + w) - (κ v (-⟪v, θ0⟫) + a1 v * w + a2 v * w ^ 2 / 2 + a3 v * w ^ 3 / 6)

/-- The modulus of the third-order expansion, clipped at `M`: the supremum over rational
increments `|q| ≤ τ` of `min M (|R(v, q)| / |q|³)`. -/
noncomputable def msKappaModulus (κ : E → ℝ → ℝ) (θ0 : E) (a1 a2 a3 : E → ℝ) (M : ℝ)
    (v : E) (τ : ℝ) : ℝ :=
  ⨆ q : ℚ, if |(q : ℝ)| ≤ τ then
    min M (|msKappaRem κ θ0 a1 a2 a3 v q| / |(q : ℝ)| ^ 3) else 0

section Modulus

variable {κ : E → ℝ → ℝ} {θ0 : E} {a1 a2 a3 : E → ℝ} {M : ℝ}

private theorem modulus_term_nonneg (hM : 0 ≤ M) (v : E) (τ : ℝ) (q : ℚ) :
    0 ≤ (if |(q : ℝ)| ≤ τ then
      min M (|msKappaRem κ θ0 a1 a2 a3 v q| / |(q : ℝ)| ^ 3) else 0) := by
  split_ifs
  · exact le_min hM (by positivity)
  · exact le_rfl

private theorem modulus_term_le (hM : 0 ≤ M) (v : E) (τ : ℝ) (q : ℚ) :
    (if |(q : ℝ)| ≤ τ then
      min M (|msKappaRem κ θ0 a1 a2 a3 v q| / |(q : ℝ)| ^ 3) else 0) ≤ M := by
  split_ifs
  · exact min_le_left _ _
  · exact hM

private theorem modulus_bdd (hM : 0 ≤ M) (v : E) (τ : ℝ) :
    BddAbove (range fun q : ℚ => if |(q : ℝ)| ≤ τ then
      min M (|msKappaRem κ θ0 a1 a2 a3 v q| / |(q : ℝ)| ^ 3) else 0) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact modulus_term_le hM v τ q

/-- The clipped modulus is nonnegative. -/
theorem msKappaModulus_nonneg (hM : 0 ≤ M) (v : E) (τ : ℝ) :
    0 ≤ msKappaModulus κ θ0 a1 a2 a3 M v τ :=
  (modulus_term_nonneg hM v τ 0).trans
    (le_ciSup (modulus_bdd (κ := κ) (θ0 := θ0) (a1 := a1) (a2 := a2) (a3 := a3) hM v τ) 0)

/-- The clipped modulus is at most `M`. -/
theorem msKappaModulus_le (hM : 0 ≤ M) (v : E) (τ : ℝ) :
    msKappaModulus κ θ0 a1 a2 a3 M v τ ≤ M :=
  ciSup_le fun q => modulus_term_le hM v τ q

/-- The clipped modulus is nondecreasing in `τ`. -/
theorem msKappaModulus_mono (hM : 0 ≤ M) (v : E) :
    Monotone (msKappaModulus κ θ0 a1 a2 a3 M v) := by
  intro τ τ' hτ
  refine ciSup_mono
    (modulus_bdd (κ := κ) (θ0 := θ0) (a1 := a1) (a2 := a2) (a3 := a3) hM v τ') fun q => ?_
  by_cases hq : |(q : ℝ)| ≤ τ
  · rw [ite_eq_left hq, ite_eq_left (hq.trans hτ)]
  · rw [ite_eq_right hq]
    exact modulus_term_nonneg hM v τ' q

/-- A rational increment is controlled by the modulus when the clipping is inactive. -/
theorem abs_msKappaRem_rat_le (hM : 0 ≤ M) {v : E} {τ : ℝ} {q : ℚ} (hq : |(q : ℝ)| ≤ τ)
    (hglob : |msKappaRem κ θ0 a1 a2 a3 v q| ≤ M * |(q : ℝ)| ^ 3) :
    |msKappaRem κ θ0 a1 a2 a3 v q| ≤ msKappaModulus κ θ0 a1 a2 a3 M v τ * |(q : ℝ)| ^ 3 := by
  rcases eq_or_ne (q : ℝ) 0 with h0 | h0
  · have : |msKappaRem κ θ0 a1 a2 a3 v q| ≤ 0 := by simpa [h0] using hglob
    exact this.trans (mul_nonneg (msKappaModulus_nonneg hM v τ) (by positivity))
  have hpos : 0 < |(q : ℝ)| ^ 3 := by positivity
  have hdiv : |msKappaRem κ θ0 a1 a2 a3 v q| / |(q : ℝ)| ^ 3 ≤ M :=
    (div_le_iff₀ hpos).2 hglob
  have hterm := le_ciSup (modulus_bdd (κ := κ) (θ0 := θ0) (a1 := a1) (a2 := a2) (a3 := a3) hM v τ) q
  simp only [ite_eq_left hq, min_eq_right hdiv] at hterm
  exact (div_le_iff₀ hpos).1 hterm

/-- The clipped modulus is jointly measurable when `κ` is jointly measurable and the
coefficients are measurable. -/
theorem measurable_msKappaModulus [MeasurableSpace E] [OpensMeasurableSpace E]
    (hκm : Measurable (Function.uncurry κ))
    (ha1 : Measurable a1) (ha2 : Measurable a2) (ha3 : Measurable a3) :
    Measurable (Function.uncurry (msKappaModulus κ θ0 a1 a2 a3 M)) := by
  have hR : ∀ w : ℝ, Measurable fun v => msKappaRem κ θ0 a1 a2 a3 v w := by
    intro w
    have hin : Measurable fun v : E => -⟪v, θ0⟫ := (continuous_id.inner continuous_const).neg
      |>.measurable
    have h1 : Measurable fun v => κ v (-⟪v, θ0⟫ + w) :=
      hκm.comp (measurable_id.prodMk (hin.add_const w))
    have h0 : Measurable fun v => κ v (-⟪v, θ0⟫) := hκm.comp (measurable_id.prodMk hin)
    unfold msKappaRem
    fun_prop
  refine Measurable.iSup fun q => ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_snd) ?_ measurable_const
  exact measurable_const.min
    (((continuous_abs.measurable.comp (hR q)).div_const _).comp measurable_fst)

end Modulus

/-- **The third-order expansion from a pointwise little-o expansion**: if `κ` is jointly
measurable and, for `Q`-almost every `v`, `κ(v, ·)` is continuous, its third-order remainder at
`-⟪v, θ₀⟫` is `o(w³)` and bounded by `M|w|³` for all `w`, and the coefficients are measurable
and bounded by `M`, then `MsKappaTaylorThree` holds with the modulus `msKappaModulus`.
Supplemental Material of Cattaneo, Jansson and Nagasawa (2020): Condition MS, p. 14; Lemma MS
(ii), pp. 15-16, and its proof, pp. 18-19 (the smoothness used for Lemma MS (ii)). -/
theorem msKappaTaylorThree_of_isLittleO [MeasurableSpace E] [OpensMeasurableSpace E]
    {Q : Measure E} {κ : E → ℝ → ℝ} {θ0 : E}
    {a1 a2 a3 : E → ℝ} {M : ℝ} (hκm : Measurable (Function.uncurry κ))
    (ha1 : Measurable a1) (ha2 : Measurable a2) (ha3 : Measurable a3)
    (hb1 : ∀ v, |a1 v| ≤ M) (hb2 : ∀ v, |a2 v| ≤ M) (hb3 : ∀ v, |a3 v| ≤ M)
    (hcont : ∀ᵐ v ∂Q, Continuous (κ v))
    (hglob : ∀ᵐ v ∂Q, ∀ w, |msKappaRem κ θ0 a1 a2 a3 v w| ≤ M * |w| ^ 3)
    (hloc : ∀ᵐ v ∂Q, msKappaRem κ θ0 a1 a2 a3 v =o[𝓝 0] fun w => w ^ 3) :
    MsKappaTaylorThree Q κ θ0 a1 a2 a3 (msKappaModulus κ θ0 a1 a2 a3 M) M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb1 0)
  refine ⟨ha1, ha2, ha3, measurable_msKappaModulus hκm ha1 ha2 ha3, hb1, hb2, hb3,
    msKappaModulus_nonneg hM, msKappaModulus_le hM,
    fun v => (msKappaModulus_mono hM v).monotoneOn _, ?_, ?_⟩
  · filter_upwards [hloc] with v hv
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun τ =>
      ha.trans_le (msKappaModulus_nonneg hM v τ), fun a ha => ?_⟩
    have hb := hv.bound (half_pos ha)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hb
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with τ hτ
    refine lt_of_le_of_lt (ciSup_le fun q => ?_) (half_lt_self ha)
    split_ifs with hq
    · refine (min_le_right _ _).trans ?_
      rcases eq_or_ne (q : ℝ) 0 with h0 | h0
      · simp [h0, (half_pos ha).le]
      have hpos : 0 < |(q : ℝ)| ^ 3 := by positivity
      rw [div_le_iff₀ hpos]
      have hq' : dist (q : ℝ) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact hq.trans_lt hτ
      have h := hδb hq'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at h
      exact h
    · exact (half_pos ha).le
  · filter_upwards [hcont, hglob] with v hc hg w
    have hRc : Continuous fun w => msKappaRem κ θ0 a1 a2 a3 v w := by
      unfold msKappaRem
      fun_prop
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw0 : 0 < |w| := abs_pos.2 hw
    have hseq : ∀ k : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ |w| ∧ |(q : ℝ) - w| ≤ |w| / (k + 2) := by
      intro k
      have hk : (0 : ℝ) < k + 2 := by positivity
      have hd : 0 < |w| / (k + 2) := div_pos hw0 hk
      have hd' : |w| / (k + 2) ≤ |w| := div_le_self hw0.le (by linarith)
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · have habs : |w| = -w := abs_of_neg hneg
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w < w + |w| / (k + 2) by linarith)
        exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · have habs : |w| = w := abs_of_pos hpos
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w - |w| / (k + 2) < w by linarith)
        exact ⟨q, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    choose q hq1 hq2 using hseq
    have hlim : Tendsto (fun k : ℕ => (q k : ℝ)) atTop (𝓝 w) := by
      have h0 : Tendsto (fun k : ℕ => |w| / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
        simpa [Real.norm_eq_abs] using hq2 k) h0
    have hleft : Tendsto (fun k => |msKappaRem κ θ0 a1 a2 a3 v (q k)|) atTop
        (𝓝 |msKappaRem κ θ0 a1 a2 a3 v w|) :=
      ((hRc.tendsto w).comp hlim).abs
    have hright : Tendsto (fun k => msKappaModulus κ θ0 a1 a2 a3 M v |w| * |(q k : ℝ)| ^ 3)
        atTop (𝓝 (msKappaModulus κ θ0 a1 a2 a3 M v |w| * |w| ^ 3)) :=
      tendsto_const_nhds.mul ((continuous_abs.tendsto w).comp hlim |>.pow 3)
    exact le_of_tendsto_of_tendsto' hleft hright fun k =>
      abs_msKappaRem_rat_le hM (hq1 k) (hg (q k))

section Product

private theorem abs_const_mul_mul {c x y : ℝ} (hc : 0 ≤ c) : |c * x * y| = c * |x * y| := by
  rw [mul_assoc, abs_mul, abs_of_nonneg hc]

/-- The median-product remainder identity behind `msKappaTaylorThree_of_median_product`. -/
private theorem median_product_identity {G f : ℝ → ℝ} {t0 g1 g2 g3 f0 f1 f2 w : ℝ}
    (hG0 : G t0 = 0) :
    G (t0 + w) * f (t0 + w) - (G t0 * f t0 + g1 * f0 * w + (2 * g1 * f1 + g2 * f0) * w ^ 2 / 2 +
      (3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6) =
    (g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4 + g3 * f2 / 12 * w ^ 5 +
      (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6) *
        (f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2)) +
      (G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)) * f (t0 + w) := by
  rw [hG0]
  ring

/-- **Global cubic bound for the median product**: if `G(t₀) = 0` is forced by a third-order
expansion of `G` at `t₀` and `f` has a second-order expansion there, with remainders bounded
by `B|w|³` and `Bw²`, and `G`, `f` and all coefficients are bounded by `B`, the product has a
third-order expansion with remainder at most `5B²|w|³` for every `w`. -/
theorem abs_median_product_sub_le {G f : ℝ → ℝ} {t0 g1 g2 g3 f0 f1 f2 B : ℝ}
    (hG : ∀ w, |G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)| ≤ B * |w| ^ 3)
    (hf : ∀ w, |f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2)| ≤ B * w ^ 2)
    (hGb : ∀ t, |G t| ≤ B) (hfb : ∀ t, |f t| ≤ B)
    (hg1 : |g1| ≤ B) (hg2 : |g2| ≤ B) (hg3 : |g3| ≤ B)
    (hf0 : |f0| ≤ B) (hf1 : |f1| ≤ B) (hf2 : |f2| ≤ B) (w : ℝ) :
    |G (t0 + w) * f (t0 + w) - (G t0 * f t0 + g1 * f0 * w +
      (2 * g1 * f1 + g2 * f0) * w ^ 2 / 2 + (3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6)|
      ≤ 5 * B ^ 2 * |w| ^ 3 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb 0)
  have hG0 : G t0 = 0 := by
    have h := hG 0
    simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, abs_zero, sub_zero] at h
    exact abs_nonpos_iff.1 h
  set a := |w| with ha
  have ha0 : 0 ≤ a := abs_nonneg w
  have hw2 : w ^ 2 = a ^ 2 := (sq_abs w).symm
  have hp : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) hB
  rcases le_or_gt a 1 with ha1 | ha1
  · rw [median_product_identity hG0]
    have h4 : a ^ 4 ≤ a ^ 3 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
    have h5 : a ^ 5 ≤ a ^ 3 := pow_le_pow_of_le_one ha0 ha1 (by norm_num)
    have h2 : a ^ 2 ≤ a := by nlinarith
    have hpoly : |(g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4 + g3 * f2 / 12 * w ^ 5|
        ≤ B ^ 2 / 2 * a ^ 3 := by
      have e1 : |(g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4| ≤ (B ^ 2 / 4 + B ^ 2 / 6) * a ^ 3 := by
        rw [abs_mul, abs_pow, ← ha]
        refine mul_le_mul ?_ h4 (by positivity) (by positivity)
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have := hp g2 f2 hg2 hf2
        have := hp g3 f1 hg3 hf1
        linarith [div_le_div_of_nonneg_right (hp g2 f2 hg2 hf2) (by norm_num : (0 : ℝ) ≤ 4),
          div_le_div_of_nonneg_right (hp g3 f1 hg3 hf1) (by norm_num : (0 : ℝ) ≤ 6)]
      have e2 : |g3 * f2 / 12 * w ^ 5| ≤ B ^ 2 / 12 * a ^ 3 := by
        rw [abs_mul, abs_pow, ← ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        exact mul_le_mul (div_le_div_of_nonneg_right (hp g3 f2 hg3 hf2) (by norm_num)) h5
          (by positivity) (by positivity)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add e1 e2
        _ = B ^ 2 / 2 * a ^ 3 := by ring
    have hpG : |g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6| ≤ 2 * B * a := by
      have e1 : |g1 * w| ≤ B * a := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg1 ha0
      have e2 : |g2 * w ^ 2 / 2| ≤ B * a / 2 := by
        rw [abs_div, abs_mul, abs_pow, ← ha, abs_two]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hg2 h2 (by positivity) hB) (by norm_num)
      have e3 : |g3 * w ^ 3 / 6| ≤ B * a / 6 := by
        rw [abs_div, abs_mul, abs_pow, ← ha, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have h3 : a ^ 3 ≤ a := by nlinarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul hg3 h3 (by positivity) hB) (by norm_num)
      calc _ ≤ |g1 * w + g2 * w ^ 2 / 2| + |g3 * w ^ 3 / 6| := abs_add_le _ _
        _ ≤ |g1 * w| + |g2 * w ^ 2 / 2| + |g3 * w ^ 3 / 6| := by
          gcongr; exact abs_add_le _ _
        _ ≤ B * a + B * a / 2 + B * a / 6 := by gcongr
        _ ≤ 2 * B * a := by nlinarith
    have hrf : |f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2)| ≤ B * a ^ 2 := by
      rw [← hw2]; exact hf w
    have hrG := hG w
    have hfw := hfb (t0 + w)
    have hprod1 : |(g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6) *
        (f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2))| ≤ 2 * B * a * (B * a ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hpG hrf (abs_nonneg _) (by positivity)
    have hprod2 : |(G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)) * f (t0 + w)|
        ≤ B * a ^ 3 * B := by
      rw [abs_mul]
      exact mul_le_mul hrG hfw (abs_nonneg _) (by positivity)
    calc _ ≤ |(g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4 + g3 * f2 / 12 * w ^ 5 +
          (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6) *
            (f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2))| +
          |(G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)) * f (t0 + w)| :=
          abs_add_le _ _
      _ ≤ |(g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4 + g3 * f2 / 12 * w ^ 5| +
          |(g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6) *
            (f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2))| +
          |(G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)) * f (t0 + w)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ B ^ 2 / 2 * a ^ 3 + 2 * B * a * (B * a ^ 2) + B * a ^ 3 * B := by gcongr
      _ ≤ 5 * B ^ 2 * a ^ 3 := by nlinarith [pow_nonneg ha0 3, sq_nonneg B]
  · have h1 : 1 ≤ a ^ 3 := one_le_pow₀ ha1.le
    have h2 : a ≤ a ^ 3 := by nlinarith
    have h3 : a ^ 2 ≤ a ^ 3 := by nlinarith
    rw [hG0, zero_mul, zero_add]
    have e0 : |G (t0 + w) * f (t0 + w)| ≤ B ^ 2 := hp _ _ (hGb _) (hfb _)
    have e1 : |g1 * f0 * w| ≤ B ^ 2 * a := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hp _ _ hg1 hf0) ha0
    have e2 : |(2 * g1 * f1 + g2 * f0) * w ^ 2 / 2| ≤ 3 * B ^ 2 * a ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_pow, ← ha, abs_two]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by norm_num)
      have := hp _ _ hg1 hf1
      have := hp _ _ hg2 hf0
      calc |2 * g1 * f1 + g2 * f0| ≤ |2 * g1 * f1| + |g2 * f0| := abs_add_le _ _
        _ = 2 * |g1 * f1| + |g2 * f0| := by rw [mul_assoc, abs_mul, abs_two]
        _ ≤ 3 * B ^ 2 := by linarith
    have e3 : |(3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6| ≤ 7 * B ^ 2 * a ^ 3 / 6 := by
      rw [abs_div, abs_mul, abs_pow, ← ha, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (by norm_num)
      have := hp _ _ hg1 hf2
      have := hp _ _ hg2 hf1
      have := hp _ _ hg3 hf0
      calc |3 * g1 * f2 + 3 * g2 * f1 + g3 * f0|
          ≤ |3 * g1 * f2| + |3 * g2 * f1| + |g3 * f0| := abs_add_three _ _ _
        _ = 3 * |g1 * f2| + 3 * |g2 * f1| + |g3 * f0| := by
          rw [abs_const_mul_mul (by norm_num), abs_const_mul_mul (by norm_num)]
        _ ≤ 7 * B ^ 2 := by linarith
    calc _ ≤ |G (t0 + w) * f (t0 + w)| + |g1 * f0 * w| +
          |(2 * g1 * f1 + g2 * f0) * w ^ 2 / 2| +
          |(3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6| := by
          have h := abs_sub (G (t0 + w) * f (t0 + w)) (g1 * f0 * w +
            (2 * g1 * f1 + g2 * f0) * w ^ 2 / 2 + (3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) *
              w ^ 3 / 6)
          have h' := abs_add_three (g1 * f0 * w) ((2 * g1 * f1 + g2 * f0) * w ^ 2 / 2)
            ((3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6)
          linarith
      _ ≤ B ^ 2 + B ^ 2 * a + 3 * B ^ 2 * a ^ 2 / 2 + 7 * B ^ 2 * a ^ 3 / 6 := by gcongr
      _ ≤ 5 * B ^ 2 * a ^ 3 := by nlinarith [sq_nonneg B]

/-- **Little-o for the median product**: if the remainder of `G` at `t₀` is `o(w³)`, that of
`f` is `o(w²)`, `G(t₀) = 0` and `f` is bounded, the product's third-order remainder is
`o(w³)`. -/
theorem median_product_sub_isLittleO {G f : ℝ → ℝ} {t0 g1 g2 g3 f0 f1 f2 B : ℝ}
    (hG0 : G t0 = 0) (hfb : ∀ t, |f t| ≤ B)
    (hGo : (fun w => G (t0 + w) - (g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6)) =o[𝓝 0]
      fun w => w ^ 3)
    (hfo : (fun w => f (t0 + w) - (f0 + f1 * w + f2 * w ^ 2 / 2)) =o[𝓝 0] fun w => w ^ 2) :
    (fun w => G (t0 + w) * f (t0 + w) - (G t0 * f t0 + g1 * f0 * w +
      (2 * g1 * f1 + g2 * f0) * w ^ 2 / 2 + (3 * g1 * f2 + 3 * g2 * f1 + g3 * f0) * w ^ 3 / 6))
      =o[𝓝 0] fun w => w ^ 3 := by
  have hpoly : (fun w : ℝ => (g2 * f2 / 4 + g3 * f1 / 6) * w ^ 4 + g3 * f2 / 12 * w ^ 5)
      =o[𝓝 0] fun w => w ^ 3 := by
    have ht : Tendsto (fun w : ℝ => (g2 * f2 / 4 + g3 * f1 / 6) * w + g3 * f2 / 12 * w ^ 2)
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun w : ℝ => (g2 * f2 / 4 + g3 * f1 / 6) * w + g3 * f2 / 12 * w ^ 2 :=
        by fun_prop
      simpa using hc.tendsto 0
    have h := (isBigO_refl (fun w : ℝ => w ^ 3) (𝓝 0)).mul_isLittleO
      (isLittleO_one_iff ℝ |>.2 ht)
    refine (h.congr_left fun w => by ring).congr_right fun w => by ring
  have hpG : (fun w : ℝ => g1 * w + g2 * w ^ 2 / 2 + g3 * w ^ 3 / 6) =O[𝓝 0] fun w => w := by
    have hc : Continuous fun w : ℝ => g1 + g2 * w / 2 + g3 * w ^ 2 / 6 := by fun_prop
    have hb : (fun w : ℝ => g1 + g2 * w / 2 + g3 * w ^ 2 / 6) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (hc.tendsto 0).isBigO_one ℝ
    refine ((isBigO_refl (fun w : ℝ => w) (𝓝 0)).mul hb).congr (fun w => by ring)
      fun w => by ring
  have hfB : (fun w => f (t0 + w)) =O[𝓝 0] fun _ => (1 : ℝ) :=
    isBigO_of_le' (c := B) _ fun w => by simpa using hfb (t0 + w)
  have h1 := hpG.mul_isLittleO hfo
  have h2 := hGo.mul_isBigO hfB
  have hsum := (hpoly.add (h1.congr_right fun w => by ring)).add
    (h2.congr_right fun w => by ring)
  exact hsum.congr_left fun w => (median_product_identity hG0).symm

end Product

/-- **The third-order expansion from the median-product form**: if `κ(v, t) = G(v, t) f(v, t)`,
where, for `Q`-almost every `v`, `G(v, ·)` and `f(v, ·)` are continuous, `G(v, ·)` has a
third-order expansion at `t₀(v) = -⟪v, θ₀⟫` with remainder `o(w³)` and at most `B|w|³`
(so `G(v, t₀) = 0`: the median condition), and `f(v, ·)` has a second-order expansion with
remainder `o(w²)` and at most `Bw²`, with `G`, `f` and all coefficients bounded by `B`
and measurable, then `MsKappaTaylorThree` holds with the Leibniz coefficients
`a₁ = g₁f₀`, `a₂ = 2g₁f₁ + g₂f₀`, `a₃ = 3g₁f₂ + 3g₂f₁ + g₃f₀`, the bound `7B²` and the modulus
`msKappaModulus`. In the paper, `G(v, t) = 1 - 2F_{u|x₁x₂}(-t - ⟪v, θ₀⟫ | t, v)` and `f` is the
conditional density of `x₁` given `x₂`; Supplemental Material of Cattaneo, Jansson and
Nagasawa (2020): Condition MS, p. 14; the coefficients `F₀^{(i,j)}`, p. 15; `S_F ≥ 3` in
Lemma MS (ii), p. 16; the form of `G` from the proof of Lemma MS, p. 18; the median condition
(main paper, Section 4.1, p. 2211) gives `G(v, t₀) = 0` by continuity of the error CDF in `x₁`. -/
theorem msKappaTaylorThree_of_median_product [MeasurableSpace E] [BorelSpace E]
    {Q : Measure E}
    {G f : E → ℝ → ℝ} {θ0 : E} {g1 g2 g3 f0 f1 f2 : E → ℝ} {B : ℝ}
    (hGm : Measurable (Function.uncurry G)) (hfm : Measurable (Function.uncurry f))
    (hg1m : Measurable g1) (hg2m : Measurable g2) (hg3m : Measurable g3)
    (hf0m : Measurable f0) (hf1m : Measurable f1) (hf2m : Measurable f2)
    (hGb : ∀ v t, |G v t| ≤ B) (hfb : ∀ v t, |f v t| ≤ B)
    (hg1 : ∀ v, |g1 v| ≤ B) (hg2 : ∀ v, |g2 v| ≤ B) (hg3 : ∀ v, |g3 v| ≤ B)
    (hf0 : ∀ v, |f0 v| ≤ B) (hf1 : ∀ v, |f1 v| ≤ B) (hf2 : ∀ v, |f2 v| ≤ B)
    (hcont : ∀ᵐ v ∂Q, Continuous (G v) ∧ Continuous (f v))
    (hG : ∀ᵐ v ∂Q, ∀ w, |G v (-⟪v, θ0⟫ + w) -
      (g1 v * w + g2 v * w ^ 2 / 2 + g3 v * w ^ 3 / 6)| ≤ B * |w| ^ 3)
    (hGo : ∀ᵐ v ∂Q, (fun w => G v (-⟪v, θ0⟫ + w) -
      (g1 v * w + g2 v * w ^ 2 / 2 + g3 v * w ^ 3 / 6)) =o[𝓝 0] fun w => w ^ 3)
    (hf : ∀ᵐ v ∂Q, ∀ w, |f v (-⟪v, θ0⟫ + w) -
      (f0 v + f1 v * w + f2 v * w ^ 2 / 2)| ≤ B * w ^ 2)
    (hfo : ∀ᵐ v ∂Q, (fun w => f v (-⟪v, θ0⟫ + w) -
      (f0 v + f1 v * w + f2 v * w ^ 2 / 2)) =o[𝓝 0] fun w => w ^ 2) :
    MsKappaTaylorThree Q (fun v t => G v t * f v t) θ0 (fun v => g1 v * f0 v)
      (fun v => 2 * g1 v * f1 v + g2 v * f0 v)
      (fun v => 3 * g1 v * f2 v + 3 * g2 v * f1 v + g3 v * f0 v)
      (msKappaModulus (fun v t => G v t * f v t) θ0 (fun v => g1 v * f0 v)
        (fun v => 2 * g1 v * f1 v + g2 v * f0 v)
        (fun v => 3 * g1 v * f2 v + 3 * g2 v * f1 v + g3 v * f0 v) (7 * B ^ 2))
      (7 * B ^ 2) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb 0 0)
  have hp : ∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |x * y| ≤ B ^ 2 := fun x y hx hy => by
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) hB
  refine msKappaTaylorThree_of_isLittleO (hGm.mul hfm) (hg1m.mul hf0m)
    (((hg1m.const_mul 2).mul hf1m).add (hg2m.mul hf0m))
    ((((hg1m.const_mul 3).mul hf2m).add ((hg2m.const_mul 3).mul hf1m)).add (hg3m.mul hf0m))
    (fun v => (hp _ _ (hg1 v) (hf0 v)).trans (by nlinarith [sq_nonneg B]))
    (fun v => ?_) (fun v => ?_) ?_ ?_ ?_
  · have := hp _ _ (hg1 v) (hf1 v)
    have := hp _ _ (hg2 v) (hf0 v)
    calc |2 * g1 v * f1 v + g2 v * f0 v| ≤ |2 * g1 v * f1 v| + |g2 v * f0 v| :=
          abs_add_le _ _
      _ = 2 * |g1 v * f1 v| + |g2 v * f0 v| := by rw [mul_assoc, abs_mul, abs_two]
      _ ≤ 7 * B ^ 2 := by nlinarith [sq_nonneg B]
  · have := hp _ _ (hg1 v) (hf2 v)
    have := hp _ _ (hg2 v) (hf1 v)
    have := hp _ _ (hg3 v) (hf0 v)
    calc |3 * g1 v * f2 v + 3 * g2 v * f1 v + g3 v * f0 v|
        ≤ |3 * g1 v * f2 v| + |3 * g2 v * f1 v| + |g3 v * f0 v| := abs_add_three _ _ _
      _ = 3 * |g1 v * f2 v| + 3 * |g2 v * f1 v| + |g3 v * f0 v| := by
          rw [abs_const_mul_mul (by norm_num), abs_const_mul_mul (by norm_num)]
      _ ≤ 7 * B ^ 2 := by linarith
  · filter_upwards [hcont] with v hv
    exact hv.1.mul hv.2
  · filter_upwards [hG, hf] with v hGv hfv w
    have h := abs_median_product_sub_le (G := G v) (f := f v) hGv hfv (hGb v) (hfb v)
      (hg1 v) (hg2 v) (hg3 v) (hf0 v) (hf1 v) (hf2 v) w
    refine (le_of_eq_of_le ?_ h).trans ?_
    · simp only [msKappaRem]
    · gcongr
      norm_num
  · filter_upwards [hG, hGo, hfo] with v hGv hGov hfov
    have hG0 : G v (-⟪v, θ0⟫) = 0 := by
      have h := hGv 0
      simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, abs_zero, sub_zero] at h
      exact abs_nonpos_iff.1 h
    refine (median_product_sub_isLittleO hG0 (hfb v) hGov hfov).congr_left fun w => ?_
    simp only [msKappaRem]

end CubeRoot

end EmpiricalProcess
