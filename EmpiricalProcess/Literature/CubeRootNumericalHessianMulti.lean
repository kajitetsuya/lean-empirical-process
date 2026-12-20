/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootNumericalHessian

/-!
# Cattaneo, Jansson and Nagasawa (2020): Lemma 1 for `d > 1`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 3.1 (the numerical derivative estimator
and Lemma 1, p. 2210), and its Supplemental Material (proof of Lemma 1, pp. 11–12).

The numerical derivative estimator of `H₀ = −∂²M₀(θ₀)/∂θ∂θ′` has element `(k, l)`

`H̃ₙ^{ND}(k, l) = −(4εₙ²)⁻¹ [M̂ₙ(θ̂ₙ + eₖεₙ + eₗεₙ) − M̂ₙ(θ̂ₙ + eₖεₙ − eₗεₙ)
  − M̂ₙ(θ̂ₙ − eₖεₙ + eₗεₙ) + M̂ₙ(θ̂ₙ − eₖεₙ − eₗεₙ)]`,

with `eₖ` the `k`-th unit vector of `ℝᵈ`. Here the unit vectors are replaced by arbitrary
directions `u, v` of a normed space `E` (`ndHessianDir`), and the matrix by the family of
directional estimators along any finite family of vectors `b : ι → E` (`ndHessianMatrix`; the
paper: `E = ℝᵈ`, `b` the standard basis). For `E = ℝ` and `u = v = 1` the estimator is the
`d = 1` estimator `ndHessian` (`ndHessianDir_one_one`).

## Main declarations

* `ndHessianDir`, `ndHessianMatrix`: the estimator along `(u, v)` and its matrix.
* `abs_ndHessianDir_add_le`: the deterministic part: if `‖θ − x₀‖ ≤ ε` and the second
  derivative of `f` oscillates by at most `C` on a ball of radius `> (1 + ‖u‖ + ‖v‖)ε`, then
  `|H̃^{ND}(f, θ, ε; u, v) + D²f(x₀)(u, v)| ≤ C(1 + ‖u‖ + ‖v‖)²`. The symmetry of `D²f(x₀)`
  (Schwarz) is used to identify the symmetrized second difference with `D²f(x₀)(u, v)`.
* `tendstoOuterProb_ndHessianDir`: **Lemma 1** (p. 2210) **for every `d`**, along any pair of
  directions: `H̃ₙ^{ND}(u, v) →_P H₀(u, v) = −D²M₀(θ₀)(u, v)` if `rₙ(θ̂ₙ − θ₀) = O_P(1)`,
  `εₙ → 0` and `rₙεₙ → ∞`.
* `tendstoOuterProb_ndHessianMatrix`: the matrix form, `H̃ₙ^{ND} →_P H₀` entrywise uniformly
  (in the sup metric on `ι → ι → ℝ`).
* `tendstoOuterProb_ndHessianMatrix_of_deterministic`, `tendstoOuterProb_ndHessianMatrix_example`:
  non-vacuity (a deterministic criterion on `ℝ × ℝ` with a nonzero mixed partial).

## Deviations

As for `tendstoOuterProb_ndHessian` (`d = 1`): Condition CRA (ii) enters through the derivatives
`DMₙ`, `D²Mₙ` on a ball, their uniform convergence `D²Mₙ → D²M₀` and continuity of `D²M₀` at
`θ₀`; Condition CRA (iii) only through Pollard's local maximal inequality (`hmax`, `hmom`).
Conditions CRA (i), (iv), (v), `rₙ∂Mₙ(θ₀) = o(1)` and positive definiteness of `H₀` are not
used. `E` is any normed space (the paper: `ℝᵈ`), and the directions are arbitrary.

## Literature input

Pollard's maximal inequality (D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4
(1989), 341–354, Theorem 4.2), in the form used in the online appendix (pp. 1, 4–5), enters as
the explicit hypothesis `hmax`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The numerical derivative estimator of Section 3.1 (p. 2210) along the directions `(u, v)`:
`−(4ε²)⁻¹ [M(θ + εu + εv) − M(θ + εu − εv) − M(θ − εu + εv) + M(θ − εu − εv)]`. With `E = ℝᵈ`
and `u = eₖ`, `v = eₗ` this is the paper's element `(k, l)` of `H̃ₙ^{ND}`. -/
noncomputable def ndHessianDir (M : E → ℝ) (θ : E) (ε : ℝ) (u v : E) : ℝ :=
  -(M (θ + ε • u + ε • v) - M (θ + ε • u - ε • v) - M (θ - ε • u + ε • v) +
    M (θ - ε • u - ε • v)) / (4 * ε ^ 2)

/-- The numerical derivative estimator of Section 3.1 (p. 2210) as a matrix indexed by a family
of directions `b : ι → E`; for `E = ℝᵈ` and `b` the standard basis, the paper's `H̃ₙ^{ND}`. -/
noncomputable def ndHessianMatrix {ι : Type*} (b : ι → E) (M : E → ℝ) (θ : E) (ε : ℝ) :
    ι → ι → ℝ :=
  fun k l => ndHessianDir M θ ε (b k) (b l)

/-- For `d = 1` and `u = v = 1` the estimator is `ndHessian`. -/
theorem ndHessianDir_one_one (M : ℝ → ℝ) (θ ε : ℝ) :
    ndHessianDir M θ ε 1 1 = ndHessian M θ ε := by
  simp only [ndHessianDir, ndHessian, smul_eq_mul, mul_one]
  have h1 : θ + ε + ε = θ + 2 * ε := by ring
  have h2 : θ + ε - ε = θ := by ring
  have h3 : θ - ε + ε = θ := by ring
  have h4 : θ - ε - ε = θ - 2 * ε := by ring
  rw [h1, h2, h3, h4]
  ring

/-- **The deterministic part of Lemma 1 along `(u, v)`**: if `‖θ − x₀‖ ≤ ε`,
`(1 + ‖u‖ + ‖v‖)ε < ρ` and the second derivative of `f` oscillates by at most `C` on
`ball x₀ ρ`, then `|H̃^{ND}(f, θ, ε; u, v) + D²f(x₀)(u, v)| ≤ C(1 + ‖u‖ + ‖v‖)²`. -/
theorem abs_ndHessianDir_add_le {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} {x0 : E} {ρ C : ℝ}
    (hf : ∀ x ∈ ball x0 ρ, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ ball x0 ρ, HasFDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ ball x0 ρ, ‖f'' x - f'' x0‖ ≤ C) {θ : E} {ε : ℝ} (hε : 0 < ε)
    (hθ : ‖θ - x0‖ ≤ ε) {u v : E} (hρ : (1 + ‖u‖ + ‖v‖) * ε < ρ) :
    |ndHessianDir f θ ε u v + f'' x0 u v| ≤ C * (1 + ‖u‖ + ‖v‖) ^ 2 := by
  set c := 1 + ‖u‖ + ‖v‖ with hcdef
  have hc1 : 1 ≤ c := by
    have := norm_nonneg u; have := norm_nonneg v; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  have h0 : x0 ∈ ball x0 ρ := mem_ball_self hρ0
  have hC0 : 0 ≤ C := by simpa using hC x0 h0
  have hsym : ∀ a b, f'' x0 a b = f'' x0 b a :=
    second_derivative_symmetric_of_eventually
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hf) (hf' x0 h0)
  set L := f' x0
  set B := f'' x0
  set R : E → ℝ := fun y => f y - f x0 - L (y - x0) - 1 / 2 * B (y - x0) (y - x0) with hRdef
  -- the four evaluation points
  have hpt : ∀ s t : ℝ, |s| ≤ ε → |t| ≤ ε →
      θ + s • u + t • v ∈ ball x0 ρ ∧ ‖θ + s • u + t • v - x0‖ ≤ c * ε := by
    intro s t hs ht
    have hn : ‖θ + s • u + t • v - x0‖ ≤ c * ε := by
      have heq : θ + s • u + t • v - x0 = (θ - x0) + s • u + t • v := by abel
      rw [heq]
      calc ‖(θ - x0) + s • u + t • v‖ ≤ ‖θ - x0‖ + ‖s • u‖ + ‖t • v‖ := norm_add₃_le
        _ = ‖θ - x0‖ + |s| * ‖u‖ + |t| * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ε + ε * ‖u‖ + ε * ‖v‖ := by
            gcongr
        _ = c * ε := by rw [hcdef]; ring
    refine ⟨?_, hn⟩
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hn hρ
  have hR : ∀ s t : ℝ, |s| ≤ ε → |t| ≤ ε → |R (θ + s • u + t • v)| ≤ C * c ^ 2 * ε ^ 2 := by
    intro s t hs ht
    obtain ⟨hm, hn⟩ := hpt s t hs ht
    have h := abs_taylor_two_le hf hf' hC hm
    calc |R (θ + s • u + t • v)| ≤ C * ‖θ + s • u + t • v - x0‖ ^ 2 := h
      _ ≤ C * (c * ε) ^ 2 := by
          gcongr
      _ = C * c ^ 2 * ε ^ 2 := by ring
  have hεa : |ε| ≤ ε := (abs_of_pos hε).le
  have hεb : |-ε| ≤ ε := by rw [abs_neg]; exact hεa
  have h1 := hR ε ε hεa hεa
  have h2 := hR ε (-ε) hεa hεb
  have h3 := hR (-ε) ε hεb hεa
  have h4 := hR (-ε) (-ε) hεb hεb
  -- the second difference of `R`
  have hexp : ∀ s t : ℝ, R (θ + s • u + t • v) = f (θ + s • u + t • v) - f x0 -
      (L (θ - x0) + s * L u + t * L v) - 1 / 2 * (B (θ - x0) (θ - x0) + s * B (θ - x0) u +
        t * B (θ - x0) v + s * B u (θ - x0) + s * s * B u u + s * t * B u v +
        t * B v (θ - x0) + t * s * B v u + t * t * B v v) := by
    intro s t
    have heq : θ + s • u + t • v - x0 = (θ - x0) + s • u + t • v := by abel
    simp only [hRdef, heq, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  have hpts1 : θ + ε • u - ε • v = θ + ε • u + (-ε) • v := by rw [neg_smul, sub_eq_add_neg]
  have hpts2 : θ - ε • u + ε • v = θ + (-ε) • u + ε • v := by rw [neg_smul, sub_eq_add_neg]
  have hpts3 : θ - ε • u - ε • v = θ + (-ε) • u + (-ε) • v := by
    rw [neg_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg]
  have hid : f (θ + ε • u + ε • v) - f (θ + ε • u - ε • v) - f (θ - ε • u + ε • v) +
      f (θ - ε • u - ε • v) - 4 * ε ^ 2 * B u v =
      R (θ + ε • u + ε • v) - R (θ + ε • u + (-ε) • v) - R (θ + (-ε) • u + ε • v) +
        R (θ + (-ε) • u + (-ε) • v) := by
    rw [hpts1, hpts2, hpts3, hexp, hexp, hexp, hexp, hsym v u]
    ring
  have hsum : |f (θ + ε • u + ε • v) - f (θ + ε • u - ε • v) - f (θ - ε • u + ε • v) +
      f (θ - ε • u - ε • v) - 4 * ε ^ 2 * B u v| ≤ 4 * (C * c ^ 2 * ε ^ 2) := by
    rw [hid]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  have heq : ndHessianDir f θ ε u v + B u v =
      -(f (θ + ε • u + ε • v) - f (θ + ε • u - ε • v) - f (θ - ε • u + ε • v) +
        f (θ - ε • u - ε • v) - 4 * ε ^ 2 * B u v) / (4 * ε ^ 2) := by
    unfold ndHessianDir; field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hε2, div_le_iff₀ hε2]
  linarith

end Directional

section Lemma1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lemma 1** (p. 2210; proof in the online appendix, pp. 11–12) **for every dimension, along
a pair of directions**: the numerical derivative estimator `H̃ₙ^{ND}(u, v) = ndHessianDir M̂ₙ θ̂ₙ
εₙ u v` is consistent for `H₀(u, v) = −D²M₀(θ₀)(u, v)` if `rₙ‖θ̂ₙ − θ₀‖ = O_P(1)`, `εₙ → 0` and
`rₙεₙ → ∞`. With `E = ℝᵈ` and `u = eₖ`, `v = eₗ` this is the paper's Lemma 1 for element
`(k, l)`; see `tendstoOuterProb_ndHessianMatrix` for the matrix.

Hypotheses: Condition CRA (ii) (`Mₙ` has derivatives `DMₙ`, `D²Mₙ` on `ball θ₀ η`,
`D²Mₙ → D²M₀` uniformly there and `D²M₀` is continuous at `θ₀`); the part of Condition CRA (iii)
used in Lemma A.3: **Pollard's maximal inequality** (D. Pollard, *Asymptotics via empirical
processes*, Statist. Sci. 4 (1989), 341–354, Theorem 4.2), in the form
`E* sup_{‖θ − θ₀‖ < δ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| ≤ C √(eₙ(δ)/n)` (`hmax`, literature
input) with `qₙ eₙ(δ) ≤ Aδ` (`hmom`) and `nqₙ = rₙ³`; and the rate `hrate` (Lemma A.3). The
paper assumes all of Condition CRA; parts (i), (iv) and (v), `rₙ∂Mₙ(θ₀) = o(1)`, positive
definiteness of `H₀` and twice differentiability of `M₀` are not used (`D²M₀` need only be the
uniform limit of `D²Mₙ`, continuous at `θ₀`). `M̂ₙ` and `θ̂ₙ` need not be measurable, and `θ̂ₙ`
need not maximize `M̂ₙ`.

Proof: on `{‖θ̂ₙ − θ₀‖ ≤ εₙ}` the four evaluation points lie within `(1 + ‖u‖ + ‖v‖)εₙ` of
`θ₀`; the deterministic part is within `(1 + ‖u‖ + ‖v‖)² sup ‖D²Mₙ − D²Mₙ(θ₀)‖` of
`−D²Mₙ(θ₀)(u, v)` (`abs_ndHessianDir_add_le`), and the stochastic part is at most
`εₙ⁻² sup_{‖θ − θ₀‖ < (2 + ‖u‖ + ‖v‖)εₙ} |(M̂ₙ − Mₙ)(θ) − (M̂ₙ − Mₙ)(θ₀)| = O_P((rₙεₙ)^{−3/2})`
by the maximal inequality.

Non-vacuity: `tendstoOuterProb_ndHessianMatrix_example`. -/
theorem tendstoOuterProb_ndHessianDir {θ0 : E} {η : ℝ} (hη : 0 < η) {r q : ℕ → ℝ}
    (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {M : ℕ → E → ℝ} {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    {Mhat : ℕ → Ω → E → ℝ} {C A : ℝ} {e : ℕ → ℝ → ℝ}
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral μ (fun ω => MEstimators.locSup (fun θ => Mhat n ω θ - M n θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n => r n * ε n) atTop atTop) (u v : E) :
    TendstoOuterProb μ (fun n ω => ndHessianDir (Mhat n ω) (θhat n ω) (ε n) u v) atTop
      fun _ => -D2M0 θ0 u v := by
  intro t ht
  set c := 1 + ‖u‖ + ‖v‖ with hcdef
  have hc1 : 1 ≤ c := by
    have := norm_nonneg u; have := norm_nonneg v; linarith
  have hc0 : 0 < c := by linarith
  set c' := c + 1 with hc'def
  have hc'0 : 0 < c' := by linarith
  -- equicontinuity of the second derivatives at `θ₀`
  obtain ⟨ρ, hρ, hosc⟩ := exists_eventually_norm_sub_le_of_uniform hη hD2unif hD2cont
    (t / (4 * c ^ 2)) (by positivity)
  set ρ' := min ρ η with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ hη
  have hosc' : ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 ρ', ‖D2M n θ - D2M n θ0‖ ≤ t / (4 * c ^ 2) :=
    hosc.mono fun n hn θ hθ => hn θ (ball_subset_ball (min_le_left _ _) hθ)
  have hlim0 : ∀ᶠ n in atTop, ‖D2M n θ0 - D2M0 θ0‖ ≤ t / (4 * (‖u‖ * ‖v‖ + 1)) :=
    (hD2unif _ (by positivity)).mono fun n hn => hn θ0 (mem_ball_self hη)
  -- the two exceptional events
  set B1 : ℕ → Set Ω := fun n => {ω | ε n < ‖θhat n ω - θ0‖} with hB1
  set B2 : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (t / 2 * ε n ^ 2) <
    MEstimators.locSup (fun θ => Mhat n ω θ - M n θ) (fun θ => ‖θ - θ0‖) θ0 (c' * ε n)}
    with hB2
  have hsmall : ∀ᶠ n in atTop, c * ε n < ρ' ∧ c' * ε n < η := by
    have h1 : Tendsto (fun n => c' * ε n) atTop (𝓝 0) := by simpa using hε0.const_mul c'
    filter_upwards [h1.eventually (gt_mem_nhds hρ'), h1.eventually (gt_mem_nhds hη), hεpos]
      with n hn1 hn2 hn3
    refine ⟨?_, hn2⟩
    have : c * ε n < c' * ε n := by rw [hc'def]; nlinarith
    linarith
  have hsub : ∀ᶠ n in atTop,
      {ω | t < dist (ndHessianDir (Mhat n ω) (θhat n ω) (ε n) u v) (-D2M0 θ0 u v)} ⊆
        B1 n ∪ B2 n := by
    filter_upwards [hosc', hlim0, hsmall, hεpos] with n hoscn hlimn hsm hεn
    intro ω hω
    by_contra hcon
    simp only [hB1, hB2, mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hω
    obtain ⟨hθ, hW⟩ := hcon
    set W : E → ℝ := fun θ => Mhat n ω θ - M n θ with hWdef
    set θh := θhat n ω
    have hWb : ∀ y, ‖y - θ0‖ ≤ c * ε n → |W y - W θ0| ≤ t / 2 * ε n ^ 2 := by
      intro y hy
      have hlt : ‖y - θ0‖ < c' * ε n := by rw [hc'def]; nlinarith
      have h := (MEstimators.ofReal_le_locSup (W := W) (d := fun θ => ‖θ - θ0‖) (θ0 := θ0)
        hlt).trans hW
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    have hpt : ∀ s s' : ℝ, |s| ≤ ε n → |s'| ≤ ε n →
        ‖θh + s • u + s' • v - θ0‖ ≤ c * ε n := by
      intro s s' hs hs'
      have heq : θh + s • u + s' • v - θ0 = (θh - θ0) + s • u + s' • v := by abel
      rw [heq]
      calc ‖(θh - θ0) + s • u + s' • v‖ ≤ ‖θh - θ0‖ + ‖s • u‖ + ‖s' • v‖ := norm_add₃_le
        _ = ‖θh - θ0‖ + |s| * ‖u‖ + |s'| * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ε n + ε n * ‖u‖ + ε n * ‖v‖ := by gcongr
        _ = c * ε n := by rw [hcdef]; ring
    have hεa : |ε n| ≤ ε n := (abs_of_pos hεn).le
    have hεb : |-ε n| ≤ ε n := by rw [abs_neg]; exact hεa
    have hpts1 : θh + ε n • u - ε n • v = θh + ε n • u + (-ε n) • v := by
      rw [neg_smul, sub_eq_add_neg]
    have hpts2 : θh - ε n • u + ε n • v = θh + (-ε n) • u + ε n • v := by
      rw [neg_smul, sub_eq_add_neg]
    have hpts3 : θh - ε n • u - ε n • v = θh + (-ε n) • u + (-ε n) • v := by
      rw [neg_smul, neg_smul, sub_eq_add_neg, sub_eq_add_neg]
    have hw1 := hWb _ (hpt _ _ hεa hεa)
    have hw2 := hWb _ (hpt _ _ hεa hεb)
    have hw3 := hWb _ (hpt _ _ hεb hεa)
    have hw4 := hWb _ (hpt _ _ hεb hεb)
    rw [← hpts1] at hw2
    rw [← hpts2] at hw3
    rw [← hpts3] at hw4
    have hdet := abs_ndHessianDir_add_le (f := M n) (x0 := θ0) (ρ := ρ') (θ := θh)
        (fun θ hθ' => hDM n θ (ball_subset_ball (min_le_right _ _) hθ'))
        (fun θ hθ' => hD2M n θ (ball_subset_ball (min_le_right _ _) hθ')) hoscn hεn hθ hsm.1
        (u := u) (v := v)
    have hdet' : |ndHessianDir (M n) θh (ε n) u v + D2M n θ0 u v| ≤ t / 4 := by
      refine hdet.trans (le_of_eq ?_)
      rw [← hcdef]; field_simp
    set Δ := (W (θh + ε n • u + ε n • v) - W θ0) - (W (θh + ε n • u - ε n • v) - W θ0) -
      (W (θh - ε n • u + ε n • v) - W θ0) + (W (θh - ε n • u - ε n • v) - W θ0) with hΔ
    have hsplit : ndHessianDir (Mhat n ω) θh (ε n) u v =
        ndHessianDir (M n) θh (ε n) u v - Δ / (4 * ε n ^ 2) := by
      simp only [ndHessianDir, hΔ, hWdef]
      field_simp
      ring
    have hε2 : 0 < 4 * ε n ^ 2 := by positivity
    have hstoch : |Δ / (4 * ε n ^ 2)| ≤ t / 2 := by
      rw [abs_div, abs_of_pos hε2, div_le_iff₀ hε2]
      rw [abs_le] at hw1 hw2 hw3 hw4 ⊢
      constructor <;> nlinarith
    have hlimuv : |D2M n θ0 u v - D2M0 θ0 u v| ≤ t / 4 := by
      have h1 : |D2M n θ0 u v - D2M0 θ0 u v| ≤ ‖D2M n θ0 - D2M0 θ0‖ * ‖u‖ * ‖v‖ := by
        rw [← sub_apply, ← sub_apply, ← Real.norm_eq_abs]
        exact (D2M n θ0 - D2M0 θ0).le_opNorm₂ u v
      have h2 : ‖D2M n θ0 - D2M0 θ0‖ * ‖u‖ * ‖v‖ ≤
          t / (4 * (‖u‖ * ‖v‖ + 1)) * (‖u‖ * ‖v‖ + 1) := by
        rw [mul_assoc]
        exact mul_le_mul hlimn (by linarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)])
          (by positivity) (by positivity)
      have h3 : t / (4 * (‖u‖ * ‖v‖ + 1)) * (‖u‖ * ‖v‖ + 1) = t / 4 := by
        field_simp
      linarith
    rw [Real.dist_eq, sub_neg_eq_add, hsplit] at hω
    have : |ndHessianDir (M n) θh (ε n) u v - Δ / (4 * ε n ^ 2) + D2M0 θ0 u v| ≤
        |ndHessianDir (M n) θh (ε n) u v + D2M n θ0 u v| + |Δ / (4 * ε n ^ 2)| +
          |D2M n θ0 u v - D2M0 θ0 u v| := by
      have e1 : ndHessianDir (M n) θh (ε n) u v - Δ / (4 * ε n ^ 2) + D2M0 θ0 u v =
          (ndHessianDir (M n) θh (ε n) u v + D2M n θ0 u v) + (-(Δ / (4 * ε n ^ 2))) +
            (-(D2M n θ0 u v - D2M0 θ0 u v)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
    linarith
  -- `P(B1) → 0` from the rate
  have hB1lim : Tendsto (fun n => μ (B1 n)) atTop (𝓝 0) := by
    refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
    obtain ⟨K, hK⟩ := hrate e he
    filter_upwards [hK, hrε.eventually_ge_atTop K, hr.eventually_gt_atTop 0] with n hn hKn hrn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    change ε n < ‖θhat n ω - θ0‖ at hω
    simp only [mem_ofPred_eq]
    rw [abs_of_nonneg (mul_nonneg hrn.le (norm_nonneg _))]
    calc K ≤ r n * ε n := hKn
      _ < r n * ‖θhat n ω - θ0‖ := mul_lt_mul_of_pos_left hω hrn
  -- `P(B2) → 0` from the maximal inequality
  have hB2lim : Tendsto (fun n => μ (B2 n)) atTop (𝓝 0) := by
    set C' := max C 0
    set A' := max A 0
    set u' : ℕ → ℝ := fun n => 2 * C' / t * Real.sqrt (c' * A' / (r n * ε n) ^ 3) with hudef
    have hu : Tendsto u' atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => c' * A' / (r n * ε n) ^ 3) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop three_ne_zero).comp hrε)
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul (2 * C' / t)
      simpa [Real.sqrt_zero] using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hu) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hmax, hmom, hrq, hq, hsmall, hεpos, hr.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with n hmaxn hmomn hrqn hqn hsm hεn hrn hn0
    have hcp : 0 < t / 2 * ε n ^ 2 := by positivity
    have hδ : 0 < c' * ε n := by positivity
    refine (measure_lt_le_outerLIntegral_div μ _ (ENNReal.ofReal_pos.2 hcp).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right (hmaxn _ hδ hsm.2) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hcp]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have he : e n (c' * ε n) / n ≤ c' * A' * ε n / r n ^ 3 := by
      rw [div_le_div_iff₀ hn0' (by positivity), ← hrqn]
      have h1 : q n * e n (c' * ε n) ≤ A' * (c' * ε n) :=
        (hmomn _ hδ hsm.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
      nlinarith
    have hsq : Real.sqrt (c' * A' * ε n / r n ^ 3) =
        Real.sqrt (c' * A' / (r n * ε n) ^ 3) * ε n ^ 2 := by
      have hε4 : (c' * A' * ε n / r n ^ 3) = c' * A' / (r n * ε n) ^ 3 * (ε n ^ 2) ^ 2 := by
        field_simp
      rw [hε4, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    calc C * Real.sqrt (e n (c' * ε n) / n) / (t / 2 * ε n ^ 2)
        ≤ C' * Real.sqrt (c' * A' * ε n / r n ^ 3) / (t / 2 * ε n ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hcp.le
          calc C * Real.sqrt (e n (c' * ε n) / n) ≤ C' * Real.sqrt (e n (c' * ε n) / n) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
            _ ≤ C' * Real.sqrt (c' * A' * ε n / r n ^ 3) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (le_max_right _ _)
      _ = u' n := by
          rw [hsq, hudef]
          field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hB1lim.add hB2lim) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub] with n hn
  exact (measure_mono hn).trans (measure_union_le _ _)

/-- **Lemma 1** (p. 2210) **in matrix form**: for any finite family of directions `b : ι → E`
(the paper: the standard basis of `ℝᵈ`), the numerical derivative matrix
`(H̃ₙ^{ND}(bₖ, bₗ))ₖₗ` converges in outer probability to `(−D²M₀(θ₀)(bₖ, bₗ))ₖₗ` in the sup metric
of `ι → ι → ℝ`, under the hypotheses of `tendstoOuterProb_ndHessianDir` (Pollard's maximal
inequality, D. Pollard, *Asymptotics via empirical processes*, Statist. Sci. 4 (1989),
341–354, Theorem 4.2, enters as the hypothesis `hmax`).

Non-vacuity: `tendstoOuterProb_ndHessianMatrix_example`. -/
theorem tendstoOuterProb_ndHessianMatrix {ι : Type*} [Fintype ι] (b : ι → E) {θ0 : E} {η : ℝ}
    (hη : 0 < η) {r q : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * q n = r n ^ 3) (hq : ∀ᶠ n in atTop, 0 < q n)
    {M : ℕ → E → ℝ} {DM : ℕ → E → E →L[ℝ] ℝ} {D2M : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (M n) (DM n θ) θ)
    (hD2M : ∀ n, ∀ θ ∈ ball θ0 η, HasFDerivAt (DM n) (D2M n θ) θ)
    (hD2unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ ball θ0 η, ‖D2M n θ - D2M0 θ‖ ≤ ε)
    (hD2cont : ContinuousAt D2M0 θ0)
    {Mhat : ℕ → Ω → E → ℝ} {C A : ℝ} {e : ℕ → ℝ → ℝ}
    (hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral μ (fun ω => MEstimators.locSup (fun θ => Mhat n ω θ - M n θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤ ENNReal.ofReal (C * Real.sqrt (e n δ / n)))
    (hmom : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η → q n * e n δ ≤ A * δ)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n => r n * ε n) atTop atTop) :
    TendstoOuterProb μ (fun n ω => ndHessianMatrix b (Mhat n ω) (θhat n ω) (ε n)) atTop
      fun _ k l => -D2M0 θ0 (b k) (b l) := by
  intro t ht
  have hkl : ∀ k l, Tendsto (fun n => μ {ω | t < dist
      (ndHessianDir (Mhat n ω) (θhat n ω) (ε n) (b k) (b l)) (-D2M0 θ0 (b k) (b l))})
      atTop (𝓝 0) := fun k l =>
    tendstoOuterProb_ndHessianDir hη hr hrq hq hDM hD2M hD2unif hD2cont hmax hmom hrate hεpos
      hε0 hrε (b k) (b l) t ht
  have hsum : Tendsto (fun n => ∑ k, ∑ l, μ {ω | t < dist
      (ndHessianDir (Mhat n ω) (θhat n ω) (ε n) (b k) (b l)) (-D2M0 θ0 (b k) (b l))})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun k _ =>
      tendsto_finsetSum (Finset.univ : Finset ι) fun l _ => hkl k l
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans
    ((measure_iUnion_fintype_le μ _).trans
      (Finset.sum_le_sum fun k _ => measure_iUnion_fintype_le μ _))
  simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hle : dist (ndHessianMatrix b (Mhat n ω) (θhat n ω) (ε n))
      (fun k l => -D2M0 θ0 (b k) (b l)) ≤ t :=
    (dist_pi_le_iff ht.le).2 fun k => (dist_pi_le_iff ht.le).2 fun l => hcon k l
  exact absurd hω (not_lt.2 hle)

end Lemma1

/-! ### Non-vacuity -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The deterministic case of Lemma 1**: if `M̂ₙ = M₀` and `θ̂ₙ = θ₀` (no sampling error),
`M₀` has derivatives `DM₀`, `D²M₀` on a ball with `D²M₀` continuous at `θ₀`, then every
hypothesis of `tendstoOuterProb_ndHessianMatrix` holds (`rₙ = n^{1/3}`, `qₙ = 1`,
`εₙ = n^{−1/6}`), and the numerical derivative matrix converges to `−D²M₀(θ₀)`. -/
theorem tendstoOuterProb_ndHessianMatrix_of_deterministic {ι : Type*} [Fintype ι] (b : ι → E)
    {θ0 : E} {η : ℝ} (hη : 0 < η) {M0 : E → ℝ} {DM0 : E → E →L[ℝ] ℝ}
    {D2M0 : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt M0 (DM0 θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM0 (D2M0 θ) θ) (hD2cont : ContinuousAt D2M0 θ0) :
    TendstoOuterProb (Measure.dirac ()) (fun (n : ℕ) (_ : Unit) =>
      ndHessianMatrix b M0 θ0 ((n : ℝ) ^ (-(1 / 6 : ℝ)))) atTop
      fun _ k l => -D2M0 θ0 (b k) (b l) := by
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hε0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hεpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have hrε : Tendsto (fun n : ℕ => r n * (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, hrdef]
    rw [← Real.rpow_add (Nat.cast_pos.2 hn)]
    norm_num
  refine tendstoOuterProb_ndHessianMatrix (μ := Measure.dirac ()) b hη hr hrq
    (Eventually.of_forall fun _ => one_pos) (M := fun _ => M0) (DM := fun _ => DM0)
    (D2M := fun _ => D2M0) (D2M0 := D2M0) (fun _ => hDM) (fun _ => hD2M)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simpa using hε.le) hD2cont
    (Mhat := fun _ _ => M0) (C := 0) (A := 0) (e := fun _ _ => 0) ?_ ?_ (θhat := fun _ _ => θ0)
    ?_ hεpos hε0 hrε
  · refine Eventually.of_forall fun n δ _ _ => ?_
    have h0 : (fun _ : Unit => MEstimators.locSup (fun θ => M0 θ - M0 θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) = fun _ => 0 := by
      funext _
      simp [MEstimators.locSup]
    rw [h0]
    rw [outerLIntegral_of_measurable measurable_const]
    simp
  · exact Eventually.of_forall fun n δ hδ _ => by simp
  · intro e he
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    simp

/-- **Non-vacuity of Lemma 1 for `d = 2`**: for `M₀(θ) = θ₁θ₂` on `ℝ × ℝ` (a criterion with a
nonzero mixed partial), with `M̂ₙ = M₀`, `θ̂ₙ = θ₀ = 0`, `εₙ = n^{−1/6}` and the standard basis
`b`, the numerical derivative matrix converges to `−D²M₀(0)`, whose `(k, l)` element is
`−(bₖ₁bₗ₂ + bₖ₂bₗ₁)` (off-diagonal entries `−1`). -/
theorem tendstoOuterProb_ndHessianMatrix_example :
    TendstoOuterProb (Measure.dirac ()) (fun (n : ℕ) (_ : Unit) =>
      ndHessianMatrix ![((1 : ℝ), (0 : ℝ)), (0, 1)] (fun θ : ℝ × ℝ => θ.1 * θ.2) 0
        ((n : ℝ) ^ (-(1 / 6 : ℝ)))) atTop
      fun _ k l => -((![((1 : ℝ), (0 : ℝ)), (0, 1)] k).1 * (![((1 : ℝ), (0 : ℝ)), (0, 1)] l).2 +
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] k).2 * (![((1 : ℝ), (0 : ℝ)), (0, 1)] l).1) := by
  set F := ContinuousLinearMap.fst ℝ ℝ ℝ
  set S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hDM : ∀ θ ∈ ball (0 : ℝ × ℝ) 1, HasFDerivAt (fun θ : ℝ × ℝ => θ.1 * θ.2)
      (θ.1 • S + θ.2 • F) θ := fun θ _ => (hasFDerivAt_fst.mul hasFDerivAt_snd)
  have hD2M : ∀ θ ∈ ball (0 : ℝ × ℝ) 1, HasFDerivAt (fun θ : ℝ × ℝ => θ.1 • S + θ.2 • F)
      (F.smulRight S + S.smulRight F) θ := fun θ _ =>
    (hasFDerivAt_fst.smul_const S).add (hasFDerivAt_snd.smul_const F)
  have h := tendstoOuterProb_ndHessianMatrix_of_deterministic ![((1 : ℝ), (0 : ℝ)), (0, 1)]
    one_pos hDM hD2M (D2M0 := fun _ => F.smulRight S + S.smulRight F) continuousAt_const
  convert h using 4 with n ω k l
  simp [F, S]

end Example

end CubeRoot

end EmpiricalProcess
