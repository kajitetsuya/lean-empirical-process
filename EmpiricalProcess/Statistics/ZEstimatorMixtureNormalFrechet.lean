/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ZEstimatorMixtureFrechet
import EmpiricalProcess.Statistics.ZEstimatorMixtureBridge

/-!
# The normal location mixture: unconditional Fréchet differentiability of `Ψ`

Example 3.3.10 of van der Vaart and Wellner (2023), pp. 422–427, for the normal kernel
`p(x | z) = φ_{z,v}(x)`, the `N(z, v)` density, with scale `θ = √v`. Theorem 3.3.1 (p. 418) needs
the map `Ψ = (Ψ₁, Ψ₂)` (p. 423) to be Fréchet differentiable at the truth as a map into
`ℝ × ℓ^∞(H)`; the book states the derivative (p. 425) and omits the verification (pp. 425–426).
The abstract theorem `frechetDirDiff_mixtureModel` reduces differentiability to `χ²`-type,
`L₂`-continuity and representation hypotheses. This file proves every one of them for the normal
kernel, so the differentiability holds with no further hypotheses
(`frechetDirDiff_gaussianMixture`).

## Setting

The parameter set is `gaussianMixtureParamSet v₁ M`: variances `v ≥ v₁ > 0` and probability
measures `η` concentrated on `[−M, M]`. The mixing law enters `ℓ^∞(H)` through
`η ↦ (h ↦ ∫ h dη)` with `H = lipUnitClass`, the `[0, 1]`-valued `1`-Lipschitz functions on `ℝ`,
which contains the book's `H` and is contained in twice it.

## Main steps

* **Gaussian envelopes.** `gEnv A B x = exp(−A x² + B|x|)`; for scales `s ∈ [a, b]` and centres
  `|z| ≤ M`, the normal density and its first two `s`-derivatives and `u`-derivatives are bounded
  by multiples of one envelope `kEnv a b M`. Mean value bounds then give first- and second-order
  expansions of the mixture density in `(θ, η)`, with the dependence on `η` controlled by
  `lipUnitDist`.
* **`χ²`-bounds.** `1/p₀` grows at most like `exp(x²/(2v₀) + M|x|/v₀)`, so `kEnv²/p₀` is
  integrable once `b² < 2v₀`; with `a = 3θ₀/4` and `b = 5θ₀/4` this yields the `χ²`-Lipschitz and
  `χ²`-differentiability hypotheses near the truth.
* **`L₂`-continuity.** `gaussianMixture_l2Continuity` is translated from the joint law to the
  density form required by `frechetDirDiff_mixtureModel`.
* **Representation through `H`.** For `f` with `f · kEnv` integrable, `z ↦ ∫ f φ_{z,v₀}` is
  bounded and Lipschitz on `[−M, M]`; after clamping and an affine change it lies in `H`. This
  represents `B*₀ℓ̇₀` and `B*₀B₀h` with a uniform bound on the constants.
* **Factorization.** A probability measure is determined by its integrals of the functions of
  `H` (`eq_of_forall_integral_lipUnitClass_eq`), so the embedding of the parameter set is
  injective (`injective_gaussianMixtureEmb`) and `Ψ` extends to `ℝ × ℓ^∞(H)` through it.

## Not covered

The continuous invertibility of `Ψ̇₀` (pp. 426–427) is proved in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormalInvertible`, and the final asymptotic
normality of Theorem 3.3.1 for this model in
`EmpiricalProcess.Statistics.ZEstimatorMixtureNormality`. Consistency of the estimators is not
proved.
-/

namespace EmpiricalProcess

namespace ZEstimator

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped NNReal ENNReal

section Envelope

/-- The Gaussian-type envelope `x ↦ exp(−A x² + B|x|)`. -/
private noncomputable def gEnv (A B x : ℝ) : ℝ := Real.exp (-A * x ^ 2 + B * |x|)

private theorem gEnv_pos (A B x : ℝ) : 0 < gEnv A B x := Real.exp_pos _

private theorem continuous_gEnv (A B : ℝ) : Continuous (gEnv A B) := by
  unfold gEnv; fun_prop

private theorem gEnv_mul (A B A' B' x : ℝ) :
    gEnv A B x * gEnv A' B' x = gEnv (A + A') (B + B') x := by
  unfold gEnv; rw [← Real.exp_add]; ring_nf

private theorem gEnv_mono {A B A' B' : ℝ} (hA : A' ≤ A) (hB : B ≤ B') (x : ℝ) :
    gEnv A B x ≤ gEnv A' B' x := by
  unfold gEnv
  refine Real.exp_le_exp.2 ?_
  nlinarith [sq_nonneg x, abs_nonneg x]

/-- `exp(−A x² + B|x|)` is integrable for `A > 0`. -/
private theorem integrable_gEnv {A : ℝ} (hA : 0 < A) (B : ℝ) : Integrable (gEnv A B) := by
  have hi := (integrable_exp_neg_mul_sq (half_pos hA)).const_mul (Real.exp (B ^ 2 / (2 * A)))
  refine hi.mono' (continuous_gEnv A B).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (gEnv_pos A B x).le, gEnv, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 : 0 ≤ (A * |x| - B) ^ 2 / (2 * A) := by positivity
  have e : B ^ 2 / (2 * A) + -(A / 2) * x ^ 2 - (-A * x ^ 2 + B * |x|) =
      (A * |x| - B) ^ 2 / (2 * A) := by
    rw [← sq_abs x]; field_simp; ring
  linarith

/-- `1 + |x − z| ≤ exp(|x| + M)` for `|z| ≤ M`. -/
private theorem one_add_abs_sub_le_exp {M x z : ℝ} (hz : |z| ≤ M) :
    1 + |x - z| ≤ Real.exp (|x| + M) := by
  have h1 := abs_sub x z
  have h2 := Real.add_one_le_exp (|x| + M)
  linarith

/-- `exp(−(x − z)²/(2w)) ≤ exp(−x²/(2w) + M|x|/w)` for `|z| ≤ M` and `w > 0`. -/
private theorem exp_neg_sub_sq_le_gEnv {w M x z : ℝ} (hw : 0 < w) (hz : |z| ≤ M) :
    Real.exp (-(x - z) ^ 2 / (2 * w)) ≤ gEnv (1 / (2 * w)) (M / w) x := by
  unfold gEnv
  refine Real.exp_le_exp.2 ?_
  have hk : 0 < 1 / (2 * w) := by positivity
  have hxz : x * z ≤ |x| * M := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg x))
  have e1 : -(x - z) ^ 2 / (2 * w) = -(1 / (2 * w)) * (x - z) ^ 2 := by ring
  have e2 : M / w = 2 * M * (1 / (2 * w)) := by field_simp
  rw [e1, e2]
  have : 0 ≤ (1 / (2 * w)) * ((x - z) ^ 2 - x ^ 2 + 2 * M * |x|) := by
    refine mul_nonneg hk.le ?_
    nlinarith [sq_nonneg z]
  nlinarith

end Envelope

section NormalKernel

/-- The normal density with standard deviation `s` at `u`: `(2π)^{−1/2} s⁻¹ exp(−u²/(2s²))`. -/
private noncomputable def nKer (s u : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * s⁻¹ * Real.exp (-u ^ 2 / (2 * s ^ 2))

/-- `∂_s nKer`. -/
private noncomputable def nKer1 (s u : ℝ) : ℝ := nKer s u * ((u ^ 2 - s ^ 2) / s ^ 3)

/-- `∂²_s nKer`. -/
private noncomputable def nKer2 (s u : ℝ) : ℝ :=
  nKer s u * ((u ^ 4 - 5 * u ^ 2 * s ^ 2 + 2 * s ^ 4) / s ^ 6)

/-- `∂_u nKer`. -/
private noncomputable def nKerU (s u : ℝ) : ℝ := nKer s u * (-u / s ^ 2)

/-- `∂_u nKer1`. -/
private noncomputable def nKer1U (s u : ℝ) : ℝ := nKer s u * (u * (3 * s ^ 2 - u ^ 2) / s ^ 5)

private theorem gaussianPDFReal_eq_nKer {v : ℝ≥0} (hv : v ≠ 0) (z x : ℝ) :
    gaussianPDFReal z v x = nKer (√(v : ℝ)) (x - z) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  rw [gaussianPDFReal_def, nKer, Real.sq_sqrt hv'.le, Real.sqrt_mul (by positivity), mul_inv]

private theorem nKer_nonneg {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : 0 ≤ nKer s u := by
  unfold nKer; positivity

private theorem hasDerivAt_nKer_s (u : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => nKer s u) (nKer1 s u) s := by
  have h1 : HasDerivAt (fun s : ℝ => -u ^ 2 / (2 * s ^ 2)) (u ^ 2 / s ^ 3) s := by
    have h := (hasDerivAt_const s (-u ^ 2)).div ((hasDerivAt_pow 2 s).const_mul 2)
      (by positivity)
    convert h using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun s => nKer s u) _ s :=
    ((hasDerivAt_inv hs).const_mul (√(2 * Real.pi))⁻¹).mul h1.exp
  refine h2.congr_deriv ?_
  unfold nKer1 nKer
  field_simp
  ring

private theorem hasDerivAt_nKer1_s (u : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => nKer1 s u) (nKer2 s u) s := by
  have h1 : HasDerivAt (fun s : ℝ => (u ^ 2 - s ^ 2) / s ^ 3)
      ((-(2 * s) * s ^ 3 - (u ^ 2 - s ^ 2) * (3 * s ^ 2)) / (s ^ 3) ^ 2) s := by
    have h := ((hasDerivAt_const s (u ^ 2)).sub (hasDerivAt_pow 2 s)).div (hasDerivAt_pow 3 s)
      (by positivity)
    convert h using 1
    simp
  have h2 : HasDerivAt (fun s => nKer1 s u) _ s := (hasDerivAt_nKer_s u hs).mul h1
  refine h2.congr_deriv ?_
  unfold nKer2 nKer1
  field_simp
  ring

private theorem hasDerivAt_nKer_u (s u : ℝ) : HasDerivAt (fun u => nKer s u) (nKerU s u) u := by
  have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / (2 * s ^ 2)) (-(2 * u) / (2 * s ^ 2)) u := by
    have h := ((hasDerivAt_pow 2 u).neg).div_const (2 * s ^ 2)
    convert h using 1
    simp
  have h2 : HasDerivAt (fun u => nKer s u) _ u :=
    h1.exp.const_mul ((√(2 * Real.pi))⁻¹ * s⁻¹)
  refine h2.congr_deriv ?_
  unfold nKerU nKer
  rcases eq_or_ne s 0 with h | h
  · subst h; simp
  · field_simp

private theorem hasDerivAt_nKer1_u (s u : ℝ) : HasDerivAt (fun u => nKer1 s u) (nKer1U s u) u := by
  have h1 : HasDerivAt (fun u : ℝ => (u ^ 2 - s ^ 2) / s ^ 3) (2 * u / s ^ 3) u := by
    have h := ((hasDerivAt_pow 2 u).sub_const (s ^ 2)).div_const (s ^ 3)
    convert h using 1
    simp
  have h2 : HasDerivAt (fun u => nKer1 s u) _ u := (hasDerivAt_nKer_u s u).mul h1
  refine h2.congr_deriv ?_
  unfold nKer1U nKerU
  rcases eq_or_ne s 0 with h | h
  · subst h; simp
  · field_simp
    ring

end NormalKernel

section KernelBounds

/-- The envelope `(2π)^{−1/2} a⁻¹ e^{4M} exp(−x²/(2b²) + (M/b² + 4)|x|)` dominating the normal
kernel and its derivatives (times `(1 + |u|)⁴`) for scales `s ∈ [a, b]` and centres `|z| ≤ M`. -/
private noncomputable def kEnv (a b M x : ℝ) : ℝ :=
  (√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (4 * M) * gEnv (1 / (2 * b ^ 2)) (M / b ^ 2 + 4) x

private theorem kEnv_pos {a : ℝ} (ha : 0 < a) (b M x : ℝ) : 0 < kEnv a b M x := by
  unfold kEnv
  have := gEnv_pos (1 / (2 * b ^ 2)) (M / b ^ 2 + 4) x
  have : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

private theorem nKer_le {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (u : ℝ) :
    nKer s u ≤ (√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (-u ^ 2 / (2 * b ^ 2)) := by
  have hs : 0 < s := ha.trans_le has
  unfold nKer
  have h1 : s⁻¹ ≤ a⁻¹ := inv_anti₀ ha has
  have h2 : -u ^ 2 / (2 * s ^ 2) ≤ -u ^ 2 / (2 * b ^ 2) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith)
  have h3 := Real.exp_le_exp.2 h2
  have : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  gcongr

private theorem nKer_mul_pow_le {a b s M x z : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b)
    (hz : |z| ≤ M) : nKer s (x - z) * (1 + |x - z|) ^ 4 ≤ kEnv a b M x := by
  have hb : 0 < b := ha.trans_le (has.trans hsb)
  have h1 := nKer_le ha has hsb (x - z)
  have h2 := exp_neg_sub_sq_le_gEnv (x := x) (pow_pos hb 2) hz
  have h3 : (1 + |x - z|) ^ 4 ≤ Real.exp (|x| + M) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (one_add_abs_sub_le_exp hz) 4
  have e : gEnv (1 / (2 * b ^ 2)) (M / b ^ 2) x * Real.exp (|x| + M) ^ 4 =
      Real.exp (4 * M) * gEnv (1 / (2 * b ^ 2)) (M / b ^ 2 + 4) x := by
    unfold gEnv
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  calc nKer s (x - z) * (1 + |x - z|) ^ 4 ≤
        ((√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (-(x - z) ^ 2 / (2 * b ^ 2))) *
          Real.exp (|x| + M) ^ 4 :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ ≤ ((√(2 * Real.pi))⁻¹ * a⁻¹ * gEnv (1 / (2 * b ^ 2)) (M / b ^ 2) x) *
          Real.exp (|x| + M) ^ 4 := by gcongr
    _ = kEnv a b M x := by
        rw [kEnv, mul_assoc, e]; ring

private theorem abs_mul_div_pow_le {n p Q Cp a s : ℝ} (hn : 0 ≤ n) (ha : 0 < a) (has : a ≤ s)
    (k : ℕ) (hp : |p| ≤ Cp * Q) : |n * (p / s ^ k)| ≤ Cp / a ^ k * (n * Q) := by
  have hs : 0 < s := ha.trans_le has
  rw [abs_mul, abs_of_nonneg hn, abs_div, abs_of_pos (pow_pos hs k)]
  have hQ : 0 ≤ Cp * Q := (abs_nonneg _).trans hp
  calc n * (|p| / s ^ k) ≤ n * (Cp * Q / a ^ k) := by
        gcongr
    _ = Cp / a ^ k * (n * Q) := by ring

private theorem abs_pow_le_one_add_pow_four (u : ℝ) {k : ℕ} (hk : k ≤ 4) :
    |u| ^ k ≤ (1 + |u|) ^ 4 :=
  (pow_le_pow_left₀ (abs_nonneg u) (by linarith) k).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hk)

/-- The derivative bounds, all in terms of `W = nKer s u · (1 + |u|)⁴`, for `s ∈ [a, b]`. -/
private theorem abs_nKer1_le {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (u : ℝ) :
    |nKer1 s u| ≤ (1 + b ^ 2) / a ^ 3 * (nKer s u * (1 + |u|) ^ 4) := by
  have hs : 0 < s := ha.trans_le has
  refine abs_mul_div_pow_le (nKer_nonneg hs.le u) ha has 3 ?_
  have h2 := abs_pow_le_one_add_pow_four u (k := 2) (by norm_num)
  have h0 := abs_pow_le_one_add_pow_four u (k := 0) (by norm_num)
  rw [sq_abs] at h2
  simp only [pow_zero] at h0
  have hsb2 : s ^ 2 ≤ b ^ 2 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg s, sq_nonneg b]

private theorem abs_nKer2_le {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (u : ℝ) :
    |nKer2 s u| ≤ (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * (nKer s u * (1 + |u|) ^ 4) := by
  have hs : 0 < s := ha.trans_le has
  refine abs_mul_div_pow_le (nKer_nonneg hs.le u) ha has 6 ?_
  have h4 := abs_pow_le_one_add_pow_four u (k := 4) (by norm_num)
  have h2 := abs_pow_le_one_add_pow_four u (k := 2) (by norm_num)
  have h0 := abs_pow_le_one_add_pow_four u (k := 0) (by norm_num)
  rw [sq_abs] at h2
  have e4 : |u| ^ 4 = u ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [e4] at h4
  simp only [pow_zero] at h0
  have hsb2 : s ^ 2 ≤ b ^ 2 := by nlinarith
  have hsb4 : s ^ 4 ≤ b ^ 4 := by nlinarith [sq_nonneg s, sq_nonneg b]
  have hu2 : u ^ 2 * s ^ 2 ≤ u ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hsb2 (sq_nonneg u)
  set Q := (1 + |u|) ^ 4
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hb4 : 0 ≤ b ^ 4 := by positivity
  have hQ1 : u ^ 2 * b ^ 2 ≤ Q * b ^ 2 := mul_le_mul_of_nonneg_right h2 hb2
  have hQ2 : b ^ 4 ≤ Q * b ^ 4 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg s, pow_two_nonneg (u * s)]

private theorem abs_nKerU_le {a s : ℝ} (ha : 0 < a) (has : a ≤ s) (u : ℝ) :
    |nKerU s u| ≤ 1 / a ^ 2 * (nKer s u * (1 + |u|) ^ 4) := by
  have hs : 0 < s := ha.trans_le has
  refine abs_mul_div_pow_le (nKer_nonneg hs.le u) ha has 2 ?_
  have h1 := abs_pow_le_one_add_pow_four u (k := 1) (by norm_num)
  rw [pow_one] at h1
  rw [abs_neg, one_mul]; exact h1

private theorem abs_nKer1U_le {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) (u : ℝ) :
    |nKer1U s u| ≤ (3 * b ^ 2 + 1) / a ^ 5 * (nKer s u * (1 + |u|) ^ 4) := by
  have hs : 0 < s := ha.trans_le has
  refine abs_mul_div_pow_le (nKer_nonneg hs.le u) ha has 5 ?_
  have h1 := abs_pow_le_one_add_pow_four u (k := 1) (by norm_num)
  have h3 := abs_pow_le_one_add_pow_four u (k := 3) (by norm_num)
  rw [pow_one] at h1
  have hsb2 : s ^ 2 ≤ b ^ 2 := by nlinarith
  have e : |u * (3 * s ^ 2 - u ^ 2)| ≤ 3 * b ^ 2 * |u| + |u| ^ 3 := by
    rw [abs_mul]
    have : |3 * s ^ 2 - u ^ 2| ≤ 3 * b ^ 2 + |u| ^ 2 := by
      rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg s]
    calc |u| * |3 * s ^ 2 - u ^ 2| ≤ |u| * (3 * b ^ 2 + |u| ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg u)
      _ = _ := by ring
  have hb : 0 ≤ 3 * b ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hb]

/-- **The mean value theorem** in the form used below. -/
private theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {C : ℝ}
    (hf : ∀ y ∈ s, HasDerivAt f (f' y) y) (hC : ∀ y ∈ s, |f' y| ≤ C) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : |f y - f x| ≤ C * |y - x| := by
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (fun y hy => (hf y hy).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hC y hy) hx hy
  simpa only [Real.norm_eq_abs] using this

/-- The first-order bound in the scale. -/
private theorem abs_nKer_sub_le {a b M x z t t₀ : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (ht₀ : t₀ ∈ Icc a b) (hz : |z| ≤ M) :
    |nKer t (x - z) - nKer t₀ (x - z)| ≤ (1 + b ^ 2) / a ^ 3 * kEnv a b M x * |t - t₀| := by
  refine abs_sub_le_of_hasDerivAt (convex_Icc a b)
    (fun s hs => hasDerivAt_nKer_s (x - z) (ha.trans_le hs.1).ne') (fun s hs => ?_) ht₀ ht
  refine (abs_nKer1_le ha hs.1 hs.2 _).trans ?_
  exact mul_le_mul_of_nonneg_left (nKer_mul_pow_le ha hs.1 hs.2 hz) (by positivity)

/-- The second-order bound in the scale. -/
private theorem abs_nKer_sub_sub_le {a b M x z t t₀ : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (ht₀ : t₀ ∈ Icc a b) (hz : |z| ≤ M) :
    |nKer t (x - z) - nKer t₀ (x - z) - (t - t₀) * nKer1 t₀ (x - z)| ≤
      (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * kEnv a b M x * |t - t₀| ^ 2 := by
  set C := (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * kEnv a b M x
  have hC0 : 0 ≤ C := by have := kEnv_pos ha b M x; positivity
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have h1 : ∀ s ∈ Icc a b, |nKer1 s (x - z) - nKer1 t₀ (x - z)| ≤ C * |s - t₀| := by
    intro s hs
    refine abs_sub_le_of_hasDerivAt (convex_Icc a b)
      (fun s hs => hasDerivAt_nKer1_s (x - z) (ha.trans_le hs.1).ne') (fun r hr => ?_) ht₀ hs
    refine (abs_nKer2_le ha hr.1 hr.2 _).trans ?_
    exact mul_le_mul_of_nonneg_left (nKer_mul_pow_le ha hr.1 hr.2 hz) (by positivity)
  have hg : ∀ s ∈ uIcc t₀ t, HasDerivAt
      (fun s => nKer s (x - z) - nKer t₀ (x - z) - (s - t₀) * nKer1 t₀ (x - z))
      (nKer1 s (x - z) - nKer1 t₀ (x - z)) s := by
    intro s hs
    have h : HasDerivAt
        (fun s => nKer s (x - z) - nKer t₀ (x - z) - (s - t₀) * nKer1 t₀ (x - z)) _ s :=
      ((hasDerivAt_nKer_s (x - z) (ha.trans_le (hsub hs).1).ne').sub_const
        (nKer t₀ (x - z))).sub (((hasDerivAt_id s).sub_const t₀).mul_const (nKer1 t₀ (x - z)))
    exact h.congr_deriv (by ring)
  have := abs_sub_le_of_hasDerivAt (convex_uIcc t₀ t) hg
    (C := C * |t - t₀|) (fun s hs => (h1 s (hsub hs)).trans
      (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hs) hC0))
    left_mem_uIcc right_mem_uIcc
  simp only [sub_self, zero_mul, sub_zero] at this
  calc _ ≤ C * |t - t₀| * |t - t₀| := this
    _ = C * |t - t₀| ^ 2 := by ring

/-- The Lipschitz bound in the centre for `z ↦ nKer t (x − z)`. -/
private theorem abs_nKer_sub_center_le {a b M x z z' t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |nKer t (x - z) - nKer t (x - z')| ≤ 1 / a ^ 2 * kEnv a b M x * |z - z'| := by
  have hI : ∀ w ∈ Icc (-M) M, |w| ≤ M := fun w hw => abs_le.2 hw
  refine abs_sub_le_of_hasDerivAt (convex_Icc (-M) M) (f := fun w => nKer t (x - w))
    (f' := fun w => -nKerU t (x - w)) (fun w _ => ?_) (fun w hw => ?_)
    (abs_le.1 hz') (abs_le.1 hz)
  · have h : HasDerivAt (fun w => nKer t (x - w)) _ w :=
      (hasDerivAt_nKer_u t (x - w)).comp w ((hasDerivAt_id w).const_sub x)
    exact h.congr_deriv (by ring)
  · rw [abs_neg]
    refine (abs_nKerU_le ha ht.1 _).trans ?_
    exact mul_le_mul_of_nonneg_left (nKer_mul_pow_le ha ht.1 ht.2 (hI w hw)) (by positivity)

/-- The Lipschitz bound in the centre for `z ↦ nKer1 t (x − z)`. -/
private theorem abs_nKer1_sub_center_le {a b M x z z' t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |nKer1 t (x - z) - nKer1 t (x - z')| ≤
      (3 * b ^ 2 + 1) / a ^ 5 * kEnv a b M x * |z - z'| := by
  have hI : ∀ w ∈ Icc (-M) M, |w| ≤ M := fun w hw => abs_le.2 hw
  refine abs_sub_le_of_hasDerivAt (convex_Icc (-M) M) (f := fun w => nKer1 t (x - w))
    (f' := fun w => -nKer1U t (x - w)) (fun w _ => ?_) (fun w hw => ?_)
    (abs_le.1 hz') (abs_le.1 hz)
  · have h : HasDerivAt (fun w => nKer1 t (x - w)) _ w :=
      (hasDerivAt_nKer1_u t (x - w)).comp w ((hasDerivAt_id w).const_sub x)
    exact h.congr_deriv (by ring)
  · rw [abs_neg]
    refine (abs_nKer1U_le ha ht.1 ht.2 _).trans ?_
    exact mul_le_mul_of_nonneg_left (nKer_mul_pow_le ha ht.1 ht.2 (hI w hw)) (by positivity)

private theorem nKer_le_kEnv {a b M x z t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b) (hz : |z| ≤ M) :
    nKer t (x - z) ≤ kEnv a b M x := by
  refine le_trans ?_ (nKer_mul_pow_le ha ht.1 ht.2 hz)
  have h0 := nKer_nonneg (ha.trans_le ht.1).le (x - z)
  exact le_mul_of_one_le_right h0 (one_le_pow₀ (by linarith [abs_nonneg (x - z)]))

private theorem abs_nKer1_le_kEnv {a b M x z t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b)
    (hz : |z| ≤ M) : |nKer1 t (x - z)| ≤ (1 + b ^ 2) / a ^ 3 * kEnv a b M x := by
  refine (abs_nKer1_le ha ht.1 ht.2 _).trans ?_
  exact mul_le_mul_of_nonneg_left (nKer_mul_pow_le ha ht.1 ht.2 hz) (by positivity)

end KernelBounds

section LipRep

/-- The clamp onto `[−M, M]`. -/
private noncomputable def clampI (M z : ℝ) : ℝ := max (-M) (min M z)

private theorem clampI_eq {M z : ℝ} (hz : |z| ≤ M) : clampI M z = z := by
  unfold clampI
  rw [min_eq_right (abs_le.1 hz).2, max_eq_right (abs_le.1 hz).1]

private theorem abs_clampI_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampI M z| ≤ M := by
  unfold clampI
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem abs_clampI_sub_le (M a b : ℝ) : |clampI M a - clampI M b| ≤ |a - b| := by
  unfold clampI
  have h1 := abs_max_sub_max_le_abs (min M a) (min M b) (-M)
  have h2 := abs_min_sub_min_le_max M a M b
  rw [max_comm, max_comm (min M b)] at h1
  simp only [sub_self, abs_zero] at h2
  exact h1.trans (h2.trans (max_le (abs_nonneg _) le_rfl))

/-- **Bounded Lipschitz functions on `[−M, M]` act on mixing laws through `lipUnitClass`**: if
`|g| ≤ L` and `g` is `L`-Lipschitz on `[−M, M]` (`L > 0`), there is `k ∈ lipUnitClass` with
`∫ g dη = 2L ∫ k dη − L` for every probability `η` concentrated on `[−M, M]`; namely
`k = (g ∘ clamp + L)/(2L)`. -/
private theorem exists_lipUnitClass_rep {M L : ℝ} (hM : 0 ≤ M) (hL : 0 < L) {g : ℝ → ℝ}
    (hgb : ∀ z, |z| ≤ M → |g z| ≤ L)
    (hgl : ∀ z z', |z| ≤ M → |z'| ≤ M → |g z - g z'| ≤ L * |z - z'|) :
    ∃ k ∈ lipUnitClass, ∀ (η : Measure ℝ) [IsProbabilityMeasure η], (∀ᵐ z ∂η, |z| ≤ M) →
      ∫ z, g z ∂η = 2 * L * ∫ z, k z ∂η - L := by
  set k : ℝ → ℝ := fun z => (g (clampI M z) + L) / (2 * L) with hkdef
  have hcb : ∀ z, |g (clampI M z)| ≤ L := fun z => hgb _ (abs_clampI_le hM z)
  have hk : k ∈ lipUnitClass := by
    refine ⟨fun z => ⟨div_nonneg (by linarith [(abs_le.1 (hcb z)).1]) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [(abs_le.1 (hcb z)).2])⟩,
      LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have e : k a - k b = (g (clampI M a) - g (clampI M b)) / (2 * L) := by
      simp only [hkdef]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * L), div_le_iff₀ (by positivity)]
    have h1 := hgl _ _ (abs_clampI_le hM a) (abs_clampI_le hM b)
    have h2 := abs_clampI_sub_le M a b
    have h3 : L * |clampI M a - clampI M b| ≤ L * |a - b| := mul_le_mul_of_nonneg_left h2 hL.le
    nlinarith [abs_nonneg (a - b)]
  refine ⟨k, hk, fun η _ hη => ?_⟩
  have hki : Integrable k η := (integrable_const (1 : ℝ)).mono'
    hk.2.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_le_one_of_mem_lipUnitClass hk z)
  have hgc : ∀ z, g (clampI M z) = 2 * L * k z - L := fun z => by
    simp only [hkdef]; field_simp; ring
  have hae : (fun z => g z) =ᵐ[η] fun z => 2 * L * k z - L := by
    filter_upwards [hη] with z hz
    rw [← hgc, clampI_eq hz]
  rw [integral_congr_ae hae, integral_sub (hki.const_mul _) (integrable_const _),
    integral_const_mul]
  simp

/-- The bounded-Lipschitz estimate: `|∫ g dη − ∫ g dη₀| ≤ 2L lipUnitDist η η₀`. -/
private theorem abs_integral_sub_le_of_lipOn {M L : ℝ} (hM : 0 ≤ M) (hL : 0 < L) {g : ℝ → ℝ}
    (hgb : ∀ z, |z| ≤ M → |g z| ≤ L)
    (hgl : ∀ z z', |z| ≤ M → |z'| ≤ M → |g z - g z'| ≤ L * |z - z'|)
    {η η₀ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure η₀]
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) :
    |∫ z, g z ∂η - ∫ z, g z ∂η₀| ≤ 2 * L * lipUnitDist η η₀ := by
  obtain ⟨k, hk, hrep⟩ := exists_lipUnitClass_rep hM hL hgb hgl
  rw [hrep η hη, hrep η₀ hη₀]
  have := abs_integral_sub_le_lipUnitDist (η := η) (η₀ := η₀) hk
  rw [show 2 * L * ∫ z, k z ∂η - L - (2 * L * ∫ z, k z ∂η₀ - L) =
    2 * L * (∫ z, k z ∂η - ∫ z, k z ∂η₀) by ring, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **A probability measure on `ℝ` is determined by its integrals of the functions of
`lipUnitClass`.** The ramps `z ↦ min(1, max(0, 1 − (n + 1)(z − a)))/(n + 1)` belong to
`lipUnitClass` and, multiplied by `n + 1`, decrease to the indicator of `(−∞, a]`. -/
theorem eq_of_forall_integral_lipUnitClass_eq {η η' : Measure ℝ} [IsProbabilityMeasure η]
    [IsProbabilityMeasure η'] (h : ∀ k ∈ lipUnitClass, ∫ z, k z ∂η = ∫ z, k z ∂η') :
    η = η' := by
  refine Measure.ext_of_Iic η η' fun a => ?_
  set f : ℕ → ℝ → ℝ := fun n z => max 0 (min 1 (1 - ((n : ℝ) + 1) * (z - a))) with hfdef
  have hf01 : ∀ n z, f n z ∈ Icc (0 : ℝ) 1 := fun n z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hfl : ∀ n x y, |f n x - f n y| ≤ ((n : ℝ) + 1) * |x - y| := by
    intro n x y
    have h1 := abs_max_sub_max_le_abs (min 1 (1 - ((n : ℝ) + 1) * (x - a)))
      (min 1 (1 - ((n : ℝ) + 1) * (y - a))) 0
    have h2 := abs_min_sub_min_le_max 1 (1 - ((n : ℝ) + 1) * (x - a)) 1
      (1 - ((n : ℝ) + 1) * (y - a))
    simp only [sub_self, abs_zero] at h2
    have e : |1 - ((n : ℝ) + 1) * (x - a) - (1 - ((n : ℝ) + 1) * (y - a))| =
        ((n : ℝ) + 1) * |x - y| := by
      rw [show 1 - ((n : ℝ) + 1) * (x - a) - (1 - ((n : ℝ) + 1) * (y - a)) =
        -(((n : ℝ) + 1) * (x - y)) by ring, abs_neg, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    simp only [hfdef]
    rw [max_comm 0, max_comm 0]
    refine h1.trans (h2.trans ?_)
    rw [e]
    exact max_le (by positivity) le_rfl
  have hfc : ∀ n, Continuous (f n) := fun n => by simp only [hfdef]; fun_prop
  have hmem : ∀ n, (fun z => f n z / ((n : ℝ) + 1)) ∈ lipUnitClass := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨fun z => ⟨div_nonneg (hf01 n z).1 hn.le, ?_⟩,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [div_le_one hn]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      linarith [(hf01 n z).2]
    · rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div,
        abs_of_pos hn, div_le_iff₀ hn, mul_comm]
      exact hfl n x y
  have hint : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ), Integrable (f n) μ :=
    fun μ _ n => (integrable_const (1 : ℝ)).mono' (hfc n).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hf01 n z).1]; exact (hf01 n z).2)
  have hfeq : ∀ n, ∫ z, f n z ∂η = ∫ z, f n z ∂η' := by
    intro n
    have := h _ (hmem n)
    rw [integral_div, integral_div] at this
    exact (div_left_inj₀ (by positivity)).1 this
  have hlim : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 (μ.real (Iic a))) := by
    intro μ _
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
      (f := (Iic a).indicator 1) (fun _ => (1 : ℝ))
      (fun n => (hfc n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hf01 n z).1]; exact (hf01 n z).2)
      (Eventually.of_forall fun z => ?_)
    · rwa [integral_indicator_one measurableSet_Iic] at this
    · by_cases hz : z ≤ a
      · have e : ∀ n, f n z = 1 := fun n => by
          simp only [hfdef]
          have : 0 ≤ ((n : ℝ) + 1) * (a - z) := mul_nonneg (by positivity) (by linarith)
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simp only [e, indicator_of_mem (show z ∈ Iic a from hz), Pi.one_apply]
        exact tendsto_const_nhds
      · rw [not_le] at hz
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (z - a))
        rw [indicator_of_notMem (show z ∉ Iic a from not_le.2 hz)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simp only [hfdef]
        have h1 : 1 / (z - a) < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h2 : 1 ≤ ((n : ℝ) + 1) * (z - a) := by
          rw [div_lt_iff₀ (by linarith)] at h1; linarith
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have := tendsto_nhds_unique (hlim η) ((hlim η').congr fun n => (hfeq n).symm)
  rwa [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at this

end LipRep

section GaussianDensityBounds

variable {η : Measure ℝ} [IsProbabilityMeasure η]

private theorem integrable_gauss_left (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z => gaussianPDFReal z v x) η := by
  refine (integrable_const (√(2 * Real.pi * v))⁻¹).mono'
    (by simp only [gaussianPDFReal_def]; fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ (x - z) ^ 2 / (2 * v) := by positivity
  rw [neg_div]; linarith

private theorem coe_pos_of_ne {v : ℝ≥0} (hv : v ≠ 0) : (0 : ℝ) < v :=
  lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))

private theorem gaussianPDFReal_le_gEnv {v : ℝ≥0} (hv : v ≠ 0) {M z : ℝ} (hz : |z| ≤ M)
    (x : ℝ) : gaussianPDFReal z v x ≤ (√(2 * Real.pi * v))⁻¹ * gEnv (1 / (2 * v)) (M / v) x := by
  rw [gaussianPDFReal_def]
  exact mul_le_mul_of_nonneg_left (exp_neg_sub_sq_le_gEnv (coe_pos_of_ne hv) hz) (by positivity)

private theorem mixtureDensity_le_gEnv {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ}
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    mixtureDensity (fun x z => gaussianPDFReal z v x) η x ≤
      (√(2 * Real.pi * v))⁻¹ * gEnv (1 / (2 * v)) (M / v) x := by
  rw [mixtureDensity]
  calc ∫ z, gaussianPDFReal z v x ∂η ≤
        ∫ _z, (√(2 * Real.pi * v))⁻¹ * gEnv (1 / (2 * v)) (M / v) x ∂η :=
        integral_mono_ae (integrable_gauss_left v x) (integrable_const _)
          (by filter_upwards [hη] with z hz; exact gaussianPDFReal_le_gEnv hv hz x)
    _ = _ := by simp

private theorem mixtureDensity_ge {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ}
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    (√(2 * Real.pi * v))⁻¹ * Real.exp (-(|x| + M) ^ 2 / (2 * v)) ≤
      mixtureDensity (fun x z => gaussianPDFReal z v x) η x := by
  have hvp := coe_pos_of_ne hv
  rw [mixtureDensity]
  calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(|x| + M) ^ 2 / (2 * v)) =
        ∫ _z, (√(2 * Real.pi * v))⁻¹ * Real.exp (-(|x| + M) ^ 2 / (2 * v)) ∂η := by simp
    _ ≤ ∫ z, gaussianPDFReal z v x ∂η := by
        refine integral_mono_ae (integrable_const _) (integrable_gauss_left v x) ?_
        filter_upwards [hη] with z hz
        rw [gaussianPDFReal_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have h1 : |x - z| ≤ |x| + M := (abs_sub _ _).trans (by linarith)
        have h2 : (x - z) ^ 2 ≤ (|x| + M) ^ 2 := by
          rw [← sq_abs (x - z)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right h2 (by positivity)

/-- The reciprocal of the normal mixture density grows at most like a Gaussian:
`p(x | η)⁻¹ ≤ √(2πv) e^{M²/(2v)} exp(x²/(2v) + M|x|/v)`. -/
private theorem inv_mixtureDensity_le {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ}
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    (mixtureDensity (fun x z => gaussianPDFReal z v x) η x)⁻¹ ≤
      √(2 * Real.pi * v) * Real.exp (M ^ 2 / (2 * v)) * gEnv (-(1 / (2 * v))) (M / v) x := by
  have hvp := coe_pos_of_ne hv
  have hs : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  have hL : 0 < (√(2 * Real.pi * v))⁻¹ * Real.exp (-(|x| + M) ^ 2 / (2 * v)) := by positivity
  refine (inv_anti₀ hL (mixtureDensity_ge hv hη x)).trans_eq ?_
  have e : Real.exp (-(-(|x| + M) ^ 2 / (2 * v))) =
      Real.exp (M ^ 2 / (2 * v)) * gEnv (-(1 / (2 * v))) (M / v) x := by
    rw [gEnv, ← Real.exp_add]
    congr 1
    rw [← sq_abs x]
    field_simp
    ring
  rw [mul_inv, inv_inv, ← Real.exp_neg, e]
  ring

/-- **The `θ`-score grows at most quadratically**: `|ℓ̇_{v,η}(x)| ≤ ((|x| + M)²/v + 1)/√v` for
`η` concentrated on `[−M, M]`. -/
private theorem abs_gaussianScaleScore_le {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ}
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    |gaussianScaleScore v η x| ≤ ((|x| + M) ^ 2 / v + 1) / √(v : ℝ) := by
  have hvp := coe_pos_of_ne hv
  have hp := mixtureDensity_gaussianPDFReal_pos (η := η) hv x
  set A := ((|x| + M) ^ 2 / v + 1) / √(v : ℝ)
  have hA : ∀ z, |z| ≤ M → |((x - z) ^ 2 / v - 1) / √(v : ℝ)| ≤ A := by
    intro z hz
    have h1 : |x - z| ≤ |x| + M := (abs_sub _ _).trans (by linarith)
    have h2 : (x - z) ^ 2 ≤ (|x| + M) ^ 2 := by
      rw [← sq_abs (x - z)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 hvp
    rw [abs_div, abs_of_pos hsv]
    refine div_le_div_of_nonneg_right ?_ hsv.le
    have h3 : (x - z) ^ 2 / v ≤ (|x| + M) ^ 2 / v := div_le_div_of_nonneg_right h2 hvp.le
    have h4 : 0 ≤ (x - z) ^ 2 / v := by positivity
    rw [abs_le]; constructor <;> linarith
  have hm : AEStronglyMeasurable
      (fun z => ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x) η := by
    simp only [gaussianPDFReal_def]; fun_prop
  have hint : Integrable
      (fun z => ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x) η := by
    refine (integrable_const (A * (√(2 * Real.pi * v))⁻¹)).mono' hm ?_
    filter_upwards [hη] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    refine mul_le_mul (hA z hz) ?_ (gaussianPDFReal_nonneg _ _ _)
      ((abs_nonneg _).trans (hA z hz))
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    have : 0 ≤ (x - z) ^ 2 / (2 * v) := by positivity
    rw [neg_div]; linarith
  rw [gaussianScaleScore, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc |∫ z, ((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x ∂η| ≤
        ∫ z, |((x - z) ^ 2 / v - 1) / √(v : ℝ) * gaussianPDFReal z v x| ∂η :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, A * gaussianPDFReal z v x ∂η := by
        refine integral_mono_ae hint.abs ((integrable_gauss_left v x).const_mul A) ?_
        filter_upwards [hη] with z hz
        rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_right (hA z hz) (gaussianPDFReal_nonneg _ _ _)
    _ = A * mixtureDensity (fun x z => gaussianPDFReal z v x) η x := by
        rw [integral_const_mul, mixtureDensity]

private theorem abs_gaussianScaleScore_le_gEnv {v : ℝ≥0} (hv : v ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    |gaussianScaleScore v η x| ≤ (1 / v + 1) / √(v : ℝ) * Real.exp (2 * M) * gEnv 0 2 x := by
  have hvp := coe_pos_of_ne hv
  have hsv : 0 < √(v : ℝ) := Real.sqrt_pos.2 hvp
  refine (abs_gaussianScaleScore_le hv hη x).trans ?_
  set E := Real.exp (2 * M) * gEnv 0 2 x
  have hE : E = Real.exp (|x| + M) ^ 2 := by
    simp only [E, gEnv]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have h1 : (|x| + M) ^ 2 ≤ E := by
    rw [hE]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (|x| + M)]) 2
  have h2 : 1 ≤ E := by
    rw [hE]; exact one_le_pow₀ (Real.one_le_exp (by positivity))
  rw [show (1 / (v : ℝ) + 1) / √(v : ℝ) * Real.exp (2 * M) * gEnv 0 2 x =
    (E / v + E) / √(v : ℝ) by simp only [E]; field_simp]
  refine div_le_div_of_nonneg_right ?_ hsv.le
  have : (|x| + M) ^ 2 / v ≤ E / v := div_le_div_of_nonneg_right h1 hvp.le
  linarith

end GaussianDensityBounds

section Integrability

/-- Functions dominated by `K exp(−A x² + B|x|)`, `A > 0`, are integrable. -/
private theorem integrable_of_abs_le_gEnv {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume)
    {K A B : ℝ} (hA : 0 < A) (h : ∀ x, |F x| ≤ K * gEnv A B x) : Integrable F :=
  ((integrable_gEnv hA B).const_mul K).mono' hF
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

variable {v₀ : ℝ≥0} {η₀ : Measure ℝ} [IsProbabilityMeasure η₀]

/-- **`kEnv² / p₀` is integrable** when `b² < 2v₀`: the envelope decays like
`exp(−x²/(2b²))` and `1/p₀` grows like `exp(x²/(2v₀))`. -/
private theorem integrable_kEnv_sq_div (hv₀ : v₀ ≠ 0) {M a b : ℝ} (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M)
    (hb : 0 < b) (hb2 : b ^ 2 < 2 * v₀) :
    Integrable (fun x => kEnv a b M x ^ 2 /
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) := by
  have hvp := coe_pos_of_ne hv₀
  set c := (√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (4 * M)
  set A := 1 / (2 * b ^ 2)
  set B := M / b ^ 2 + 4
  have hA : 0 < A + A + -(1 / (2 * v₀)) := by
    simp only [A]
    have : 1 / (2 * (v₀ : ℝ)) < 1 / (2 * b ^ 2) + 1 / (2 * b ^ 2) := by
      rw [← add_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hpm := (isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureDensity (η := η₀)
  have hkm : Continuous (kEnv a b M) := by
    unfold kEnv; exact continuous_const.mul (continuous_gEnv _ _)
  refine integrable_of_abs_le_gEnv ((hkm.measurable.pow_const 2).div hpm).aestronglyMeasurable
    (K := c ^ 2 * (√(2 * Real.pi * v₀) * Real.exp (M ^ 2 / (2 * v₀)))) hA
    (B := B + B + M / v₀) fun x => ?_
  have hp := mixtureDensity_gaussianPDFReal_pos (η := η₀) hv₀ x
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
  have hk : kEnv a b M x ^ 2 = c ^ 2 * gEnv (A + A) (B + B) x := by
    simp only [kEnv, c, A, B]; rw [mul_pow, sq, sq, gEnv_mul]
  rw [hk]
  calc c ^ 2 * gEnv (A + A) (B + B) x *
        (mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x)⁻¹ ≤
      c ^ 2 * gEnv (A + A) (B + B) x *
        (√(2 * Real.pi * v₀) * Real.exp (M ^ 2 / (2 * v₀)) *
          gEnv (-(1 / (2 * v₀))) (M / v₀) x) :=
        mul_le_mul_of_nonneg_left (inv_mixtureDensity_le hv₀ hη₀ x)
          (mul_nonneg (sq_nonneg _) (gEnv_pos _ _ _).le)
    _ = _ := by rw [← gEnv_mul (A + A) (B + B) (-(1 / (2 * v₀))) (M / v₀) x]; ring

/-- **The `χ²` bound from an envelope**: if `|F| ≤ K · kEnv`, then `F²/p₀` is integrable and
`∫ F²/p₀ ≤ K² ∫ kEnv²/p₀`. -/
private theorem chiSq_le_of_abs_le (hv₀ : v₀ ≠ 0) {M a b : ℝ}
    (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) (hb : 0 < b) (hb2 : b ^ 2 < 2 * v₀) {F : ℝ → ℝ}
    (hF : Measurable F) {K : ℝ} (hK : ∀ x, |F x| ≤ K * kEnv a b M x) :
    Integrable (fun x => F x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ∧
      ∫ x, F x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤
        K ^ 2 * ∫ x, kEnv a b M x ^ 2 /
          mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x := by
  have hI := integrable_kEnv_sq_div hv₀ (a := a) hη₀ hb hb2
  have hpm := (isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureDensity (η := η₀)
  have hle : ∀ x, F x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤
      K ^ 2 * (kEnv a b M x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) := by
    intro x
    have hp := mixtureDensity_gaussianPDFReal_pos (η := η₀) hv₀ x
    rw [← mul_div_assoc, ← mul_pow]
    refine div_le_div_of_nonneg_right ?_ hp.le
    rw [← sq_abs (F x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
  have h0 : ∀ x, 0 ≤ F x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x :=
    fun x => div_nonneg (sq_nonneg _)
      (mixtureDensity_gaussianPDFReal_pos (η := η₀) hv₀ x).le
  have hFi : Integrable
      (fun x => F x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) :=
    (hI.const_mul (K ^ 2)).mono' ((hF.pow_const 2).div hpm).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hle x)
  refine ⟨hFi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hFi (hI.const_mul _) hle

end Integrability

section MixtureBounds

variable {M : ℝ} {η η₀ : Measure ℝ} [IsProbabilityMeasure η] [IsProbabilityMeasure η₀]

private theorem integral_gauss_eq_nKer {v : ℝ≥0} (hv : v ≠ 0) (μ : Measure ℝ) (x : ℝ) :
    ∫ z, gaussianPDFReal z v x ∂μ = ∫ z, nKer (√(v : ℝ)) (x - z) ∂μ := by
  simp_rw [gaussianPDFReal_eq_nKer hv]

private theorem integrable_nKer_left {v : ℝ≥0} (hv : v ≠ 0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (x : ℝ) : Integrable (fun z => nKer (√(v : ℝ)) (x - z)) μ := by
  have := integrable_gauss_left (η := μ) v x
  simp_rw [gaussianPDFReal_eq_nKer hv] at this
  exact this

/-- **The pointwise `χ²`-Lipschitz bound** for the normal location mixture: for scales
`√v, √v₀ ∈ [a, b]` and mixing laws on `[−M, M]`,
`|p_{v,η}(x) − p_{v₀,η₀}(x)| ≤ K kEnv(x) (|√v − √v₀| + lipUnitDist η η₀)`. -/
private theorem abs_mixtureDensity_sub_le {v₀ v : ℝ≥0} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (hM : 0 ≤ M) (hη : ∀ᵐ z ∂η, |z| ≤ M) (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {a b : ℝ} (ha : 0 < a)
    (ht : √(v : ℝ) ∈ Icc a b) (ht₀ : √(v₀ : ℝ) ∈ Icc a b) (x : ℝ) :
    |mixtureDensity (fun x z => gaussianPDFReal z v x) η x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x| ≤
      ((1 + b ^ 2) / a ^ 3 + 2 * (1 + 1 / a ^ 2)) * kEnv a b M x *
        (|√(v : ℝ) - √(v₀ : ℝ)| + lipUnitDist η η₀) := by
  rw [mixtureDensity, mixtureDensity, integral_gauss_eq_nKer hv, integral_gauss_eq_nKer hv₀]
  set t := √(v : ℝ)
  set t₀ := √(v₀ : ℝ)
  set K := kEnv a b M x
  have hK := kEnv_pos ha b M x
  have hd := lipUnitDist_nonneg (η := η) (η₀ := η₀)
  have hA : |∫ z, nKer t (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η| ≤
      (1 + b ^ 2) / a ^ 3 * K * |t - t₀| := by
    rw [← integral_sub (integrable_nKer_left hv η x) (integrable_nKer_left hv₀ η x)]
    have := norm_integral_le_of_norm_le_const (μ := η)
      (f := fun z => nKer t (x - z) - nKer t₀ (x - z)) (C := (1 + b ^ 2) / a ^ 3 * K * |t - t₀|)
      (by
        filter_upwards [hη] with z hz
        rw [Real.norm_eq_abs]; exact abs_nKer_sub_le ha ht ht₀ hz)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this
  have hB : |∫ z, nKer t₀ (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η₀| ≤
      2 * ((1 + 1 / a ^ 2) * K) * lipUnitDist η η₀ := by
    refine abs_integral_sub_le_of_lipOn hM (by positivity) (fun z hz => ?_)
      (fun z z' hz hz' => ?_) hη hη₀
    · rw [abs_of_nonneg (nKer_nonneg (ha.trans_le ht₀.1).le _)]
      have := nKer_le_kEnv ha ht₀ hz (x := x)
      have : 0 ≤ 1 / a ^ 2 * K := by positivity
      nlinarith
    · refine (abs_nKer_sub_center_le ha ht₀ hz hz').trans ?_
      have : 0 ≤ K * |z - z'| := by positivity
      nlinarith
  have e : ∫ z, nKer t (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η₀ =
      (∫ z, nKer t (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η) +
        (∫ z, nKer t₀ (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hA hB).trans ?_)
  have h1 : 0 ≤ (1 + b ^ 2) / a ^ 3 * K := by positivity
  have h2 : 0 ≤ 2 * ((1 + 1 / a ^ 2) * K) := by positivity
  have := abs_nonneg (t - t₀)
  nlinarith [mul_nonneg h1 hd, mul_nonneg h2 this]

/-- The `θ`-derivative of the normal mixture density at `(√v₀, η₀)`:
`d₀(x) = ∫ ((x − z)²/v₀ − 1)/√v₀ φ_{z,v₀}(x) dη₀(z)`. -/
private theorem integrand_d₀_eq {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (x z : ℝ) :
    ((x - z) ^ 2 / v₀ - 1) / √(v₀ : ℝ) * gaussianPDFReal z v₀ x =
      nKer1 (√(v₀ : ℝ)) (x - z) := by
  have hvp := coe_pos_of_ne hv₀
  rw [gaussianPDFReal_eq_nKer hv₀, nKer1]
  set s := √(v₀ : ℝ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hvp
  have hv : (v₀ : ℝ) = s ^ 2 := by rw [hsdef, Real.sq_sqrt hvp.le]
  rw [hv]
  field_simp

private theorem integrable_nKer1_left {s : ℝ} {a b : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b)
    (hM : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) : Integrable (fun z => nKer1 s (x - z)) η := by
  refine (integrable_const ((1 + b ^ 2) / a ^ 3 * kEnv a b M x)).mono'
    (by unfold nKer1 nKer; fun_prop) ?_
  filter_upwards [hM] with z hz
  rw [Real.norm_eq_abs]; exact abs_nKer1_le_kEnv ha hs hz

/-- **The pointwise `χ²`-differentiability bound** for the normal location mixture:
`|p_{v,η}(x) − p_{v₀,η}(x) − (√v − √v₀) d₀(x)| ≤ K kEnv(x) |√v − √v₀| (|√v − √v₀| +
lipUnitDist η η₀)`. -/
private theorem abs_mixtureDensity_sub_sub_le {v₀ v : ℝ≥0} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    (hM : 0 ≤ M) (hη : ∀ᵐ z ∂η, |z| ≤ M) (hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M) {a b : ℝ} (ha : 0 < a)
    (ht : √(v : ℝ) ∈ Icc a b) (ht₀ : √(v₀ : ℝ) ∈ Icc a b) (x : ℝ) :
    |mixtureDensity (fun x z => gaussianPDFReal z v x) η x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η x -
        (√(v : ℝ) - √(v₀ : ℝ)) *
          ∫ z, ((x - z) ^ 2 / v₀ - 1) / √(v₀ : ℝ) * gaussianPDFReal z v₀ x ∂η₀| ≤
      ((1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 + 2 * ((1 + b ^ 2) / a ^ 3 + (3 * b ^ 2 + 1) / a ^ 5))
        * kEnv a b M x * (|√(v : ℝ) - √(v₀ : ℝ)| *
          (|√(v : ℝ) - √(v₀ : ℝ)| + lipUnitDist η η₀)) := by
  simp_rw [integrand_d₀_eq hv₀]
  rw [mixtureDensity, mixtureDensity, integral_gauss_eq_nKer hv, integral_gauss_eq_nKer hv₀]
  set t := √(v : ℝ)
  set t₀ := √(v₀ : ℝ)
  set K := kEnv a b M x
  have hK := kEnv_pos ha b M x
  have hd := lipUnitDist_nonneg (η := η) (η₀ := η₀)
  have i1 := integrable_nKer_left hv η x
  have i0 := integrable_nKer_left hv₀ η x
  have i2 := integrable_nKer1_left ha ht₀ hη x
  have hA : |∫ z, (nKer t (x - z) - nKer t₀ (x - z) - (t - t₀) * nKer1 t₀ (x - z)) ∂η| ≤
      (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * K * |t - t₀| ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := η)
      (f := fun z => nKer t (x - z) - nKer t₀ (x - z) - (t - t₀) * nKer1 t₀ (x - z))
      (C := (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * K * |t - t₀| ^ 2)
      (by
        filter_upwards [hη] with z hz
        rw [Real.norm_eq_abs]; exact abs_nKer_sub_sub_le ha ht ht₀ hz)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this
  have hB : |∫ z, nKer1 t₀ (x - z) ∂η - ∫ z, nKer1 t₀ (x - z) ∂η₀| ≤
      2 * (((1 + b ^ 2) / a ^ 3 + (3 * b ^ 2 + 1) / a ^ 5) * K) * lipUnitDist η η₀ := by
    refine abs_integral_sub_le_of_lipOn hM (by positivity) (fun z hz => ?_)
      (fun z z' hz hz' => ?_) hη hη₀
    · have := abs_nKer1_le_kEnv ha ht₀ hz (x := x)
      have : 0 ≤ (3 * b ^ 2 + 1) / a ^ 5 * K := by positivity
      nlinarith
    · refine (abs_nKer1_sub_center_le ha ht₀ hz hz').trans ?_
      have : 0 ≤ (1 + b ^ 2) / a ^ 3 * K * |z - z'| := by positivity
      nlinarith
  have e : ∫ z, nKer t (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η -
      (t - t₀) * ∫ z, nKer1 t₀ (x - z) ∂η₀ =
      ∫ z, (nKer t (x - z) - nKer t₀ (x - z) - (t - t₀) * nKer1 t₀ (x - z)) ∂η +
        (t - t₀) * (∫ z, nKer1 t₀ (x - z) ∂η - ∫ z, nKer1 t₀ (x - z) ∂η₀) := by
    have j1 : ∫ z, (nKer t (x - z) - nKer t₀ (x - z) - (t - t₀) * nKer1 t₀ (x - z)) ∂η =
        ∫ z, (nKer t (x - z) - nKer t₀ (x - z)) ∂η - ∫ z, (t - t₀) * nKer1 t₀ (x - z) ∂η :=
      integral_sub (i1.sub i0) (i2.const_mul _)
    have j2 : ∫ z, (nKer t (x - z) - nKer t₀ (x - z)) ∂η =
        ∫ z, nKer t (x - z) ∂η - ∫ z, nKer t₀ (x - z) ∂η := integral_sub i1 i0
    rw [j1, j2, integral_const_mul]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hB' := mul_le_mul_of_nonneg_left hB (abs_nonneg (t - t₀))
  have h1 : 0 ≤ (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 * K := by positivity
  have h2 : 0 ≤ ((1 + b ^ 2) / a ^ 3 + (3 * b ^ 2 + 1) / a ^ 5) * K := by positivity
  have h3 := abs_nonneg (t - t₀)
  nlinarith [mul_nonneg (mul_nonneg h1 h3) hd, mul_nonneg (mul_nonneg h2 h3) h3]

end MixtureBounds

section Adjoint

private theorem integrable_kEnv {a b : ℝ} (hb : 0 < b) (M : ℝ) : Integrable (kEnv a b M) := by
  unfold kEnv
  exact (integrable_gEnv (by positivity) _).const_mul _

/-- **`B*₀f` acts on mixing laws through `lipUnitClass`**: for `f` with `f · kEnv` integrable,
`z ↦ ∫ f(x) φ_{z,v₀}(x) dx` is bounded by `I = ∫ |f kEnv|` and `I/a²`-Lipschitz on `[−M, M]`,
so with `L = (1 + 1/a²)(I + 1)` there is `k ∈ lipUnitClass` with
`∫ B*₀f dη = 2L ∫ k dη − L` for every probability `η` on `[−M, M]`. -/
private theorem exists_adjoint_rep {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) {M a b : ℝ} (hM : 0 ≤ M)
    (ha : 0 < a) (ht₀ : √(v₀ : ℝ) ∈ Icc a b) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfi : Integrable (fun x => f x * kEnv a b M x)) :
    ∃ k ∈ lipUnitClass, ∀ (η : Measure ℝ) [IsProbabilityMeasure η], (∀ᵐ z ∂η, |z| ≤ M) →
      ∫ z, (∫ x, f x * gaussianPDFReal z v₀ x) ∂η =
        2 * ((1 + 1 / a ^ 2) * ((∫ x, |f x * kEnv a b M x|) + 1)) * ∫ z, k z ∂η -
          (1 + 1 / a ^ 2) * ((∫ x, |f x * kEnv a b M x|) + 1) := by
  set I := ∫ x, |f x * kEnv a b M x|
  have hI : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  have hfk : ∀ x, |f x * kEnv a b M x| = |f x| * kEnv a b M x := fun x => by
    rw [abs_mul, abs_of_pos (kEnv_pos ha b M x)]
  have hφ : ∀ z, |z| ≤ M → ∀ x, gaussianPDFReal z v₀ x ≤ kEnv a b M x := fun z hz x => by
    rw [gaussianPDFReal_eq_nKer hv₀]; exact nKer_le_kEnv ha ht₀ hz
  have hint : ∀ z, |z| ≤ M → Integrable (fun x => f x * gaussianPDFReal z v₀ x) := by
    intro z hz
    refine hfi.norm.mono' (hf.mul (by simp only [gaussianPDFReal_def]; fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfk, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hφ z hz x) (abs_nonneg _)
  refine exists_lipUnitClass_rep hM (by positivity) (fun z hz => ?_) (fun z z' hz hz' => ?_)
  · calc |∫ x, f x * gaussianPDFReal z v₀ x| ≤ ∫ x, |f x * gaussianPDFReal z v₀ x| :=
          abs_integral_le_integral_abs
      _ ≤ I := by
          refine integral_mono (hint z hz).abs hfi.abs fun x => ?_
          rw [hfk, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_left (hφ z hz x) (abs_nonneg _)
      _ ≤ (1 + 1 / a ^ 2) * (I + 1) := by nlinarith [show 0 ≤ 1 / a ^ 2 by positivity]
  · rw [← integral_sub (hint z hz) (hint z' hz')]
    calc |∫ x, (f x * gaussianPDFReal z v₀ x - f x * gaussianPDFReal z' v₀ x)| ≤
          ∫ x, |f x * gaussianPDFReal z v₀ x - f x * gaussianPDFReal z' v₀ x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, 1 / a ^ 2 * |z - z'| * |f x * kEnv a b M x| := by
          refine integral_mono ((hint z hz).sub (hint z' hz')).abs (hfi.abs.const_mul _)
            fun x => ?_
          rw [← mul_sub, abs_mul, hfk, gaussianPDFReal_eq_nKer hv₀,
            gaussianPDFReal_eq_nKer hv₀]
          have := abs_nKer_sub_center_le (x := x) ha ht₀ hz hz'
          calc |f x| * |nKer √↑v₀ (x - z) - nKer √↑v₀ (x - z')| ≤
                |f x| * (1 / a ^ 2 * kEnv a b M x * |z - z'|) :=
                mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = _ := by ring
      _ = 1 / a ^ 2 * |z - z'| * I := integral_const_mul _ _
      _ ≤ (1 + 1 / a ^ 2) * (I + 1) * |z - z'| := by
          have h0 : 0 ≤ 1 / a ^ 2 := by positivity
          have h1 := abs_nonneg (z - z')
          nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) hI]

end Adjoint

section Translation

/-- `t ↦ (fun _ : Fin 1 => t)` is a measurable embedding. -/
private theorem measurableEmbedding_const_fin_one :
    MeasurableEmbedding fun t : ℝ => fun _ : Fin 1 => t where
  injective t s h := congr_fun h 0
  measurable := measurable_const_fun_fin_one
  measurableSet_image' s hs := by
    have e : (fun t : ℝ => fun _ : Fin 1 => t) '' s = (fun g : Fin 1 → ℝ => g 0) ⁻¹' s := by
      ext g
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hg
        exact ⟨g 0, hg, funext fun i => by rw [Subsingleton.elim i 0]⟩
    rw [e]
    exact (measurable_pi_apply 0) hs

/-- **Integrals against the true joint law in density form**:
`∫ F(x) d(P_{v,η} ⊗ η')(x, y) = ∫ F(x) p(x | η) dx`. -/
private theorem integral_prod_gaussianMixtureLaw {v : ℝ≥0} (hv : v ≠ 0) (η η' : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure η'] (F : ℝ → ℝ) :
    ∫ q, F (q.1 0) ∂((gaussianMixtureLaw v η).prod η') =
      ∫ x, F x * mixtureDensity (fun x z => gaussianPDFReal z v x) η x := by
  have : Fact (v ≠ 0) := ⟨hv⟩
  rw [integral_fun_fst (fun y : Fin 1 → ℝ => F (y 0))]
  simp only [probReal_univ, one_smul]
  rw [gaussianMixtureLaw, measurableEmbedding_const_fin_one.integral_map,
    integral_withDensity_eq_integral_toReal_smul (by
      have : Measurable fun q : ℝ × ℝ => gaussianPDFReal q.2 v q.1 := by
        simp only [gaussianPDFReal_def]; fun_prop
      exact (this.stronglyMeasurable.integral_prod_right' (ν := η)).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal
    ((isDensityKernel_gaussianPDFReal hv).mixtureDensity_nonneg (η := η) x), mul_comm]

end Translation

section ScoreIntegrability

variable {M : ℝ} {η : Measure ℝ} [IsProbabilityMeasure η]

/-- Products with the normal mixture density of functions of at most `exp(4|x|)` growth are
integrable. -/
private theorem integrable_mul_mixtureDensity_of_le {F : ℝ → ℝ}
    (hF : AEStronglyMeasurable F volume) {K : ℝ} (hK : ∀ x, |F x| ≤ K * gEnv 0 4 x)
    {v : ℝ≥0} (hv : v ≠ 0) (hη : ∀ᵐ z ∂η, |z| ≤ M) :
    Integrable (fun x => F x * mixtureDensity (fun x z => gaussianPDFReal z v x) η x) := by
  have hvp := coe_pos_of_ne hv
  have hpm := (isDensityKernel_gaussianPDFReal hv).measurable_mixtureDensity (η := η)
  refine integrable_of_abs_le_gEnv (hF.mul hpm.aestronglyMeasurable)
    (K := K * (√(2 * Real.pi * v))⁻¹) (A := 0 + 1 / (2 * v)) (B := 4 + M / v)
    (by positivity) fun x => ?_
  have hp0 := (isDensityKernel_gaussianPDFReal hv).mixtureDensity_nonneg (η := η) x
  rw [abs_mul, abs_of_nonneg hp0, ← gEnv_mul]
  have hK0 : 0 ≤ K * gEnv 0 4 x := (abs_nonneg _).trans (hK x)
  calc |F x| * mixtureDensity (fun x z => gaussianPDFReal z v x) η x ≤
        (K * gEnv 0 4 x) * ((√(2 * Real.pi * v))⁻¹ * gEnv (1 / (2 * v)) (M / v) x) :=
        mul_le_mul (hK x) (mixtureDensity_le_gEnv hv hη x) hp0 hK0
    _ = _ := by ring

private theorem abs_gaussianScaleScore_le_gEnv4 {v : ℝ≥0} (hv : v ≠ 0) (hM : 0 ≤ M)
    (hη : ∀ᵐ z ∂η, |z| ≤ M) (x : ℝ) :
    |gaussianScaleScore v η x| ≤ (1 / v + 1) / √(v : ℝ) * Real.exp (2 * M) * gEnv 0 4 x :=
  (abs_gaussianScaleScore_le_gEnv hv hM hη x).trans
    (mul_le_mul_of_nonneg_left (gEnv_mono le_rfl (by norm_num) x) (by positivity))

end ScoreIntegrability

section NormalFrechet

private theorem one_le_gEnv_zero {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : 1 ≤ gEnv 0 B x :=
  Real.one_le_exp (by simp only [neg_zero, zero_mul, zero_add]; positivity)

private theorem abs_sq_le_of_le_gEnv2 {F : ℝ → ℝ} {K : ℝ} (h : ∀ x, |F x| ≤ K * gEnv 0 2 x)
    (x : ℝ) : |F x ^ 2| ≤ K ^ 2 * gEnv 0 4 x := by
  rw [abs_pow, show gEnv 0 4 x = gEnv 0 2 x * gEnv 0 2 x by rw [gEnv_mul]; norm_num]
  calc |F x| ^ 2 ≤ (K * gEnv 0 2 x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = _ := by ring

private theorem integrable_mul_kEnv_of_le {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume)
    {K : ℝ} (hK : ∀ x, |F x| ≤ K * gEnv 0 4 x) {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x => F x * kEnv a b M x) := by
  have hkc : Continuous (kEnv a b M) := by
    unfold kEnv; exact continuous_const.mul (continuous_gEnv _ _)
  refine integrable_of_abs_le_gEnv (hF.mul hkc.aestronglyMeasurable)
    (K := K * ((√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (4 * M)))
    (A := 0 + 1 / (2 * b ^ 2)) (B := 4 + (M / b ^ 2 + 4)) (by positivity) fun x => ?_
  rw [abs_mul, abs_of_pos (kEnv_pos ha b M x), ← gEnv_mul]
  have hK0 : 0 ≤ K * gEnv 0 4 x := (abs_nonneg _).trans (hK x)
  calc |F x| * kEnv a b M x ≤ (K * gEnv 0 4 x) * kEnv a b M x :=
        mul_le_mul_of_nonneg_right (hK x) (kEnv_pos ha b M x).le
    _ = _ := by unfold kEnv; ring

/-- **The embedding of the normal-mixture parameter set** into `ℝ × ℓ^∞(H)`:
`(v, η) ↦ (√v, h ↦ ∫ h dη)`, the scale `θ = √v` and the mixing law as an element of
`ℓ^∞(lipUnitClass)` (Example 3.3.10, p. 423). -/
noncomputable def gaussianMixtureEmb {v₁ M : ℝ} (q : gaussianMixtureParamSet v₁ M) :
    ℝ × LInf lipUnitClass :=
  letI := q.2.2.1
  (√(q.1.1 : ℝ), lipUnitEmb q.1.2)

theorem gaussianMixtureEmb_fst {v₁ M : ℝ} (q : gaussianMixtureParamSet v₁ M) :
    (gaussianMixtureEmb q).1 = √(q.1.1 : ℝ) := rfl

theorem gaussianMixtureEmb_snd_apply {v₁ M : ℝ} (q : gaussianMixtureParamSet v₁ M)
    (h : lipUnitClass) : (gaussianMixtureEmb q).2 h = ∫ z, (h : ℝ → ℝ) z ∂q.1.2 := rfl

/-- **The embedding is injective**: the scale is recovered from `√v`, and the mixing law from its
integrals of the functions of `lipUnitClass` (`eq_of_forall_integral_lipUnitClass_eq`). -/
theorem injective_gaussianMixtureEmb {v₁ M : ℝ} :
    Function.Injective (gaussianMixtureEmb (v₁ := v₁) (M := M)) := by
  intro q q' hqq
  have := q.2.2.1
  have := q'.2.2.1
  have h1 : √(q.1.1 : ℝ) = √(q'.1.1 : ℝ) := congrArg Prod.fst hqq
  have h2 : ∀ k ∈ lipUnitClass, ∫ z, k z ∂q.1.2 = ∫ z, k z ∂q'.1.2 := fun k hk => by
    have := congrArg (fun e => e.2 ⟨k, hk⟩) hqq
    simpa only [gaussianMixtureEmb_snd_apply] using this
  have hv : q.1.1 = q'.1.1 := by
    rw [Real.sqrt_inj (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)] at h1
    exact NNReal.coe_injective h1
  exact Subtype.ext (Prod.ext hv (eq_of_forall_integral_lipUnitClass_eq h2))

/-- **Fréchet differentiability of `Ψ` for the normal location mixture of Example 3.3.10**
(pp. 422–427; Theorem 3.3.1, p. 418), with no further hypotheses. The parameter set is
`gaussianMixtureParamSet v₁ M`: variances `v ≥ v₁ > 0` (scale `θ = √v`) and probability measures
`η` concentrated on `[−M, M]`; the truth `(v₀, η₀)` is any point of it. Write `p_{v,η}` for the
mixture density, `p₀ = p_{v₀,η₀}`, `ℓ̇_{v,η}` for the `θ`-score (`gaussianScaleScore`),
`ℓ₀ = ℓ̇_{v₀,η₀}`, `B_{v,η}` for the score operator and `B₀ = B_{v₀,η₀}`.

There is a map `Ψ_E` on `ℝ × ℓ^∞(H)` (`H = lipUnitClass`, which contains the book's `H` and is
contained in `2H`) that agrees, on the embedded parameter set `(v, η) ↦ (√v, h ↦ ∫ h dη)`
(`gaussianMixtureEmb`), with the book's `Ψ(θ, η) = (P₀ℓ̇_{θ,η}, h ↦ P₀A_{θ,η}h − P_{θ,η}A_{θ,η}h)`
(p. 423), and a bounded linear map `L` such that `Ψ_E` is Fréchet differentiable at the truth within
the embedded parameter set (`FrechetDirDiff`, the notion of Theorem 3.3.1) with derivative `L`,
where `L` is the book's `Ψ̇₀` (p. 425) on parameter differences:
`L(θ − θ₀, η − η₀) = (−(θ − θ₀) I₀ − ∫ B*₀ℓ₀ d(η − η₀),
  h ↦ −(θ − θ₀) P₀(B₀h ℓ₀) − ∫ (h + B*₀B₀h) d(η − η₀))`,
with `I₀ = ∫ ℓ₀² p₀` and `B*₀f(z) = ∫ f(x) φ_{z,v₀}(x) dx`.

Proof: `frechetDirDiff_mixtureModel`, with every hypothesis discharged for the normal kernel:
the `χ²`-bounds through Gaussian envelopes (`b² = 25v₀/16 < 2v₀` near the truth), the
`L₂`-continuity from `gaussianMixture_l2Continuity`, the representation of `B*₀ℓ₀` and `B*₀B₀h`
through `H` by their Lipschitz bounds on `[−M, M]`, and the factorization through the injective
embedding. -/
theorem frechetDirDiff_gaussianMixture {v₁ M : ℝ} (hv₁ : 0 < v₁)
    (q₀ : gaussianMixtureParamSet v₁ M) :
    ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
      (∀ q : gaussianMixtureParamSet v₁ M,
        (ΨE (gaussianMixtureEmb q)).1 = ∫ x, gaussianScaleScore q.1.1 q.1.2 x *
          mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x ∧
        ∀ h : lipUnitClass, (ΨE (gaussianMixtureEmb q)).2 h =
          ∫ p, mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 p.1 *
              (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
                (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod q₀.1.2) -
            ∫ p, mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 p.1 *
              (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
                (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod q.1.2)) ∧
      ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
        FrechetDirDiff ΨE (range (gaussianMixtureEmb (v₁ := v₁) (M := M)))
          (gaussianMixtureEmb q₀) L ∧
        ∀ q : gaussianMixtureParamSet v₁ M,
          (L (gaussianMixtureEmb q - gaussianMixtureEmb q₀)).1 =
            -((√(q.1.1 : ℝ) - √(q₀.1.1 : ℝ)) * ∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x ^ 2 *
              mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x) -
            (∫ z, (∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x * gaussianPDFReal z q₀.1.1 x)
                ∂q.1.2 -
              ∫ z, (∫ x, gaussianScaleScore q₀.1.1 q₀.1.2 x * gaussianPDFReal z q₀.1.1 x)
                ∂q₀.1.2) ∧
          ∀ h : lipUnitClass, (L (gaussianMixtureEmb q - gaussianMixtureEmb q₀)).2 h =
            -((√(q.1.1 : ℝ) - √(q₀.1.1 : ℝ)) *
              ∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 h x *
                (gaussianScaleScore q₀.1.1 q₀.1.2 x *
                  mixtureDensity (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2 x)) -
            ((∫ z, (h : ℝ → ℝ) z ∂q.1.2 - ∫ z, (h : ℝ → ℝ) z ∂q₀.1.2) +
              (∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2
                  h x * gaussianPDFReal z q₀.1.1 x) ∂q.1.2 -
                ∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z q₀.1.1 x) q₀.1.2
                  h x * gaussianPDFReal z q₀.1.1 x) ∂q₀.1.2)) := by
  classical
  have hP : ∀ q : gaussianMixtureParamSet v₁ M, IsProbabilityMeasure q.1.2 :=
    fun q => q.2.2.1
  have : Nonempty (gaussianMixtureParamSet v₁ M) := ⟨q₀⟩
  have hvne : ∀ q : gaussianMixtureParamSet v₁ M, q.1.1 ≠ 0 := fun q h => by
    have := q.2.1
    rw [h, NNReal.coe_zero] at this
    linarith
  have hηM : ∀ q : gaussianMixtureParamSet v₁ M, ∀ᵐ z ∂q.1.2, |z| ≤ M := fun q => q.2.2.2
  obtain ⟨⟨v₀, η₀⟩, hq₀⟩ := q₀
  simp only at *
  have hv₀ : v₀ ≠ 0 := hvne ⟨(v₀, η₀), hq₀⟩
  have hη₀ : ∀ᵐ z ∂η₀, |z| ≤ M := hq₀.2.2
  have : IsProbabilityMeasure η₀ := hq₀.2.1
  have : Fact (v₀ ≠ 0) := ⟨hv₀⟩
  have hM : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hη₀.exists
    exact (abs_nonneg z).trans hz
  have hvp := coe_pos_of_ne hv₀
  have hθ₀ : 0 < √(v₀ : ℝ) := Real.sqrt_pos.2 hvp
  have hθ₀sq : √(v₀ : ℝ) ^ 2 = v₀ := Real.sq_sqrt hvp.le
  set a := 3 * √(v₀ : ℝ) / 4 with hadef
  set b := 5 * √(v₀ : ℝ) / 4 with hbdef
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hb2 : b ^ 2 < 2 * v₀ := by rw [← hθ₀sq, hbdef]; nlinarith
  have ht₀ : √(v₀ : ℝ) ∈ Icc a b := ⟨by rw [hadef]; linarith, by rw [hbdef]; linarith⟩
  have hIcc : ∀ q : gaussianMixtureParamSet v₁ M,
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < √(v₀ : ℝ) / 4 →
        √(q.1.1 : ℝ) ∈ Icc a b := fun q hq => by
    have h1 := lipUnitDist_nonneg (η := q.1.2) (η₀ := η₀)
    have h2 := abs_lt.1 (show |√(q.1.1 : ℝ) - √(v₀ : ℝ)| < √(v₀ : ℝ) / 4 by linarith)
    exact ⟨by rw [hadef]; linarith [h2.1], by rw [hbdef]; linarith [h2.2]⟩
  have hp₀pos := fun x => mixtureDensity_gaussianPDFReal_pos (η := η₀) hv₀ x
  have hpm : ∀ q : gaussianMixtureParamSet v₁ M,
      Measurable (mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2) := fun q =>
    (isDensityKernel_gaussianPDFReal (hvne q)).measurable_mixtureDensity
  have hp₀m : Measurable (mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀) :=
    (isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureDensity
  have hℓm : ∀ q : gaussianMixtureParamSet v₁ M, Measurable (gaussianScaleScore q.1.1 q.1.2) :=
    fun q => measurable_gaussianScaleScore (hvne q) q.1.2
  have hℓ₀m : Measurable (gaussianScaleScore v₀ η₀) := measurable_gaussianScaleScore hv₀ η₀
  -- the score bounds
  have hℓb : ∀ q : gaussianMixtureParamSet v₁ M, ∀ x, |gaussianScaleScore q.1.1 q.1.2 x| ≤
      (1 / q.1.1 + 1) / √(q.1.1 : ℝ) * Real.exp (2 * M) * gEnv 0 2 x := fun q x =>
    abs_gaussianScaleScore_le_gEnv (hvne q) hM (hηM q) x
  have hℓ₀b : ∀ x, |gaussianScaleScore v₀ η₀ x| ≤
      (1 / v₀ + 1) / √(v₀ : ℝ) * Real.exp (2 * M) * gEnv 0 2 x := fun x =>
    abs_gaussianScaleScore_le_gEnv hv₀ hM hη₀ x
  have hℓb4 : ∀ q : gaussianMixtureParamSet v₁ M, ∀ x, |gaussianScaleScore q.1.1 q.1.2 x| ≤
      (1 / q.1.1 + 1) / √(q.1.1 : ℝ) * Real.exp (2 * M) * gEnv 0 4 x := fun q x =>
    abs_gaussianScaleScore_le_gEnv4 (hvne q) hM (hηM q) x
  have hℓ₀b4 : ∀ x, |gaussianScaleScore v₀ η₀ x| ≤
      (1 / v₀ + 1) / √(v₀ : ℝ) * Real.exp (2 * M) * gEnv 0 4 x := fun x =>
    abs_gaussianScaleScore_le_gEnv4 hv₀ hM hη₀ x
  -- the derivative of the density in `θ`
  set d₀ : ℝ → ℝ := fun x =>
    ∫ z, ((x - z) ^ 2 / v₀ - 1) / √(v₀ : ℝ) * gaussianPDFReal z v₀ x ∂η₀ with hd₀def
  have hd₀eq : ∀ x, d₀ x = gaussianScaleScore v₀ η₀ x *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x := fun x => by
    rw [gaussianScaleScore, div_mul_cancel₀ _ (hp₀pos x).ne']
  have hd₀fun : d₀ = fun x => gaussianScaleScore v₀ η₀ x *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x := funext hd₀eq
  have hd₀m : Measurable d₀ := by rw [hd₀fun]; exact hℓ₀m.mul hp₀m
  have hℓp₀ : Integrable (fun x => gaussianScaleScore v₀ η₀ x *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) :=
    integrable_mul_mixtureDensity_of_le hℓ₀m.aestronglyMeasurable hℓ₀b4 hv₀ hη₀
  have hI : Integrable (fun x => gaussianScaleScore v₀ η₀ x ^ 2 *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) :=
    integrable_mul_mixtureDensity_of_le (hℓ₀m.pow_const 2).aestronglyMeasurable
      (abs_sq_le_of_le_gEnv2 hℓ₀b) hv₀ hη₀
  have hd₀ : Integrable d₀ := by rw [hd₀fun]; exact hℓp₀
  have hℓd : Integrable (fun x => gaussianScaleScore v₀ η₀ x * d₀ x) := by
    refine hI.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [hd₀eq]; ring
  -- `χ²`-Lipschitz
  set Iχ := ∫ x, kEnv a b M x ^ 2 / mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x
    with hIχdef
  have hIχ : 0 ≤ Iχ := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hp₀pos x).le
  set Kχ := (1 + b ^ 2) / a ^ 3 + 2 * (1 + 1 / a ^ 2) with hKχdef
  have hKχ : 0 ≤ Kχ := by positivity
  have hχ : ∃ K, 0 ≤ K ∧ ∃ δ > 0, ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < δ →
      Integrable (fun x => (mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ^ 2 /
          mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ∧
      ∫ x, (mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ^ 2 /
          mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤
        (K * (|√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀)) ^ 2 := by
    refine ⟨Kχ * √Iχ, by positivity, √(v₀ : ℝ) / 4, by positivity, fun q _ hq => ?_⟩
    have hF := chiSq_le_of_abs_le hv₀ hη₀ hb hb2 (a := a)
      (F := fun x => mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ((hpm q).sub hp₀m)
      (K := Kχ * (|√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀))
      (fun x => (abs_mixtureDensity_sub_le hv₀ (hvne q) hM (hηM q) hη₀ ha (hIcc q hq) ht₀
        x).trans_eq (by ring))
    refine ⟨hF.1, hF.2.trans (le_of_eq ?_)⟩
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hIχ]
    ring
  -- `χ²`-differentiability
  set Kd := (1 + 5 * b ^ 2 + 2 * b ^ 4) / a ^ 6 +
    2 * ((1 + b ^ 2) / a ^ 3 + (3 * b ^ 2 + 1) / a ^ 5) with hKddef
  have hKd : 0 ≤ Kd := by positivity
  have hdiff : ∀ ε > 0, ∃ δ > 0, ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < δ →
      Integrable (fun x => (mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) q.1.2 x -
          (√(q.1.1 : ℝ) - √(v₀ : ℝ)) * d₀ x) ^ 2 /
            mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ∧
      ∫ x, (mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) q.1.2 x -
          (√(q.1.1 : ℝ) - √(v₀ : ℝ)) * d₀ x) ^ 2 /
            mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤
        (ε * (|√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀)) ^ 2 := by
    intro ε hε
    set C := Kd * √Iχ with hCdef
    have hC : 0 ≤ C := by positivity
    refine ⟨min (√(v₀ : ℝ) / 4) (ε / (C + 1)), by positivity, fun q _ hq => ?_⟩
    set t := |√(q.1.1 : ℝ) - √(v₀ : ℝ)|
    set dv := |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀
    have hdv : 0 ≤ dv := add_nonneg (abs_nonneg _) lipUnitDist_nonneg
    have htd : t ≤ dv := le_add_of_nonneg_right lipUnitDist_nonneg
    have hq1 : dv < √(v₀ : ℝ) / 4 := lt_of_lt_of_le hq (min_le_left _ _)
    have hq2 : dv < ε / (C + 1) := lt_of_lt_of_le hq (min_le_right _ _)
    have hpm₁ : Measurable (mixtureDensity (fun x z => gaussianPDFReal z v₀ x) q.1.2) :=
      (isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureDensity
    have hF := chiSq_le_of_abs_le hv₀ hη₀ hb hb2 (a := a)
      (F := fun x => mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x -
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) q.1.2 x -
          (√(q.1.1 : ℝ) - √(v₀ : ℝ)) * d₀ x)
      (((hpm q).sub hpm₁).sub (hd₀m.const_mul _))
      (K := Kd * (t * dv))
      (fun x => (abs_mixtureDensity_sub_sub_le hv₀ (hvne q) hM (hηM q) hη₀ ha (hIcc q hq1)
        ht₀ x).trans_eq (by ring))
    refine ⟨hF.1, hF.2.trans ?_⟩
    have hCt : C * t ≤ ε := by
      have h1 : t < ε / (C + 1) := lt_of_le_of_lt htd hq2
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg (√(q.1.1 : ℝ) - √(v₀ : ℝ))]
    have e : (Kd * (t * dv)) ^ 2 * Iχ = (C * t * dv) ^ 2 := by
      rw [hCdef, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hIχ]; ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCt hdv) 2
  -- `L₂`-continuity
  have hL2 : ∀ ε > 0, ∃ δ > 0, ∀ q : gaussianMixtureParamSet v₁ M,
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < δ →
      ∫ x, (gaussianScaleScore q.1.1 q.1.2 x - gaussianScaleScore v₀ η₀ x) ^ 2 *
          mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤ ε ^ 2 ∧
      ∀ h ∈ lipUnitClass,
        ∫ x, (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h x -
          mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x) ^ 2 *
            mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨ρ, hρ, H⟩ := gaussianMixture_l2Continuity v₀ hη₀ (pow_pos hε 2)
    refine ⟨min 1 (ρ / (2 * √(v₀ : ℝ) + 1)), by positivity, fun q hq => ?_⟩
    have hd0 := lipUnitDist_nonneg (η := q.1.2) (η₀ := η₀)
    have hq1 : |√(q.1.1 : ℝ) - √(v₀ : ℝ)| < 1 := by
      have := lt_of_lt_of_le hq (min_le_left _ _); linarith
    have hq2 : |√(q.1.1 : ℝ) - √(v₀ : ℝ)| < ρ / (2 * √(v₀ : ℝ) + 1) := by
      have := lt_of_lt_of_le hq (min_le_right _ _); linarith
    have hq3 : lipUnitDist q.1.2 η₀ < ρ / (2 * √(v₀ : ℝ) + 1) := by
      have := lt_of_lt_of_le hq (min_le_right _ _); linarith [abs_nonneg (√(q.1.1 : ℝ) -
        √(v₀ : ℝ))]
    have hdist : dist q.1.1 v₀ < ρ := by
      rw [NNReal.dist_eq]
      have e : (q.1.1 : ℝ) - v₀ = (√(q.1.1 : ℝ) - √(v₀ : ℝ)) * (√(q.1.1 : ℝ) + √(v₀ : ℝ)) := by
        have h1 := Real.sq_sqrt (NNReal.coe_nonneg q.1.1)
        nlinarith [hθ₀sq]
      rw [e, abs_mul]
      have hs : |√(q.1.1 : ℝ) + √(v₀ : ℝ)| ≤ 2 * √(v₀ : ℝ) + 1 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [(abs_lt.1 hq1).2]
      calc |√(q.1.1 : ℝ) - √(v₀ : ℝ)| * |√(q.1.1 : ℝ) + √(v₀ : ℝ)| ≤
            |√(q.1.1 : ℝ) - √(v₀ : ℝ)| * (2 * √(v₀ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        _ < ρ / (2 * √(v₀ : ℝ) + 1) * (2 * √(v₀ : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hq2 (by positivity)
        _ = ρ := div_mul_cancel₀ _ (by positivity)
    have hd : lipUnitDist q.1.2 η₀ < ρ :=
      hq3.trans_le (div_le_self hρ.le (by linarith [hθ₀.le]))
    obtain ⟨hA, hS⟩ := H q.1.1 q.1.2 (hηM q) hdist hd
    constructor
    · rw [integral_prod_gaussianMixtureLaw hv₀ η₀ η₀
        (fun x => (gaussianScaleScore q.1.1 q.1.2 x - gaussianScaleScore v₀ η₀ x) ^ 2)] at hS
      exact hS.le
    · intro h hh
      have h1 := hA h hh
      have e : ∫ p, ((mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h
            (p.1 0) + h p.2) - (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h
            (p.1 0) + h p.2)) ^ 2 ∂((gaussianMixtureLaw v₀ η₀).prod η₀) =
          ∫ p, (fun x => (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h x -
            mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x) ^ 2) (p.1 0)
              ∂((gaussianMixtureLaw v₀ η₀).prod η₀) :=
        integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
      rw [e, integral_prod_gaussianMixtureLaw hv₀ η₀ η₀
        (fun x => (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h x -
          mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x) ^ 2)] at h1
      exact h1.le
  have hL2ℓ : ∀ ε > 0, ∃ δ > 0, ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < δ →
      Integrable (fun x => (gaussianScaleScore q.1.1 q.1.2 x - gaussianScaleScore v₀ η₀ x) ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ∧
      ∫ x, (gaussianScaleScore q.1.1 q.1.2 x - gaussianScaleScore v₀ η₀ x) ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hL2 ε hε
    refine ⟨δ, hδ, fun q _ hq => ⟨?_, (H q hq).1⟩⟩
    refine integrable_mul_mixtureDensity_of_le
      (((hℓm q).sub hℓ₀m).pow_const 2).aestronglyMeasurable
      (abs_sq_le_of_le_gEnv2 (F := fun x => gaussianScaleScore q.1.1 q.1.2 x -
        gaussianScaleScore v₀ η₀ x) (K := (1 / (q.1.1 : ℝ) + 1) / √(q.1.1 : ℝ) *
          Real.exp (2 * M) + (1 / (v₀ : ℝ) + 1) / √(v₀ : ℝ) * Real.exp (2 * M))
        fun x => ?_) hv₀ hη₀
    refine (abs_sub _ _).trans ?_
    have := add_le_add (hℓb q x) (hℓ₀b x)
    exact this.trans_eq (by ring)
  have hL2B : ∀ ε > 0, ∃ δ > 0, ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀ < δ → ∀ h ∈ lipUnitClass,
        ∫ x, (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h x -
          mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x) ^ 2 *
            mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hL2 ε hε
    exact ⟨δ, hδ, fun q _ hq => (H q hq).2⟩
  -- integrability of the scores against the densities
  have hint : ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      Integrable (fun x => gaussianScaleScore q.1.1 q.1.2 x *
        mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x) ∧
      Integrable (fun x => gaussianScaleScore q.1.1 q.1.2 x *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x) ∧
      Integrable (fun x => gaussianScaleScore v₀ η₀ x *
        mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 x) ∧
      Integrable (fun x => gaussianScaleScore v₀ η₀ x *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) q.1.2 x) := fun q _ =>
    ⟨integrable_mul_mixtureDensity_of_le (hℓm q).aestronglyMeasurable (hℓb4 q) (hvne q)
        (hηM q),
      integrable_mul_mixtureDensity_of_le (hℓm q).aestronglyMeasurable (hℓb4 q) hv₀ hη₀,
      integrable_mul_mixtureDensity_of_le hℓ₀m.aestronglyMeasurable hℓ₀b4 (hvne q) (hηM q),
      integrable_mul_mixtureDensity_of_le hℓ₀m.aestronglyMeasurable hℓ₀b4 hv₀ (hηM q)⟩
  -- the representation of `B*₀ℓ₀` through `H`
  have hℓ₀k : Integrable (fun x => gaussianScaleScore v₀ η₀ x * kEnv a b M x) :=
    integrable_mul_kEnv_of_le hℓ₀m.aestronglyMeasurable hℓ₀b4 ha hb
  obtain ⟨k₁, hk₁, hrep₁'⟩ :=
    exists_adjoint_rep hv₀ hM ha ht₀ hℓ₀m.aestronglyMeasurable hℓ₀k
  set L₁ := (1 + 1 / a ^ 2) * ((∫ x, |gaussianScaleScore v₀ η₀ x * kEnv a b M x|) + 1)
    with hL₁def
  have hrep₁ : ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      ∫ z, (∫ x, gaussianScaleScore v₀ η₀ x * gaussianPDFReal z v₀ x) ∂q.1.2 -
          ∫ z, (∫ x, gaussianScaleScore v₀ η₀ x * gaussianPDFReal z v₀ x) ∂η₀ =
        -(-(2 * L₁) * (∫ z, ((⟨k₁, hk₁⟩ : lipUnitClass) : ℝ → ℝ) z ∂q.1.2 -
          ∫ z, ((⟨k₁, hk₁⟩ : lipUnitClass) : ℝ → ℝ) z ∂η₀)) := fun q _ => by
    rw [hrep₁' q.1.2 (hηM q), hrep₁' η₀ hη₀]
    ring
  -- the representation of `B*₀B₀h` through `H`
  have hBm : ∀ h : lipUnitClass,
      Measurable (mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h) := fun h =>
    (isDensityKernel_gaussianPDFReal hv₀).measurable_mixtureScoreOperator
      (measurable_of_mem_lipUnitClass h.2)
  have hBb : ∀ h : lipUnitClass, ∀ x,
      |mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x| ≤ 1 := fun h x =>
    (isDensityKernel_gaussianPDFReal hv₀).abs_mixtureScoreOperator_le (η := η₀)
      (abs_le_one_of_mem_lipUnitClass h.2) x
  have hBk : ∀ h : lipUnitClass, Integrable (fun x =>
      mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x * kEnv a b M x) :=
    fun h => integrable_mul_kEnv_of_le (hBm h).aestronglyMeasurable (K := 1)
      (fun x => (hBb h x).trans (by rw [one_mul]; exact one_le_gEnv_zero (by norm_num) x))
      ha hb
  have hBrep := fun h : lipUnitClass =>
    exists_adjoint_rep hv₀ hM ha ht₀ (hBm h).aestronglyMeasurable (hBk h)
  choose kB hkB hrepB using hBrep
  set LB : lipUnitClass → ℝ := fun h => (1 + 1 / a ^ 2) *
    ((∫ x, |mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x *
      kEnv a b M x|) + 1) with hLBdef
  have hcB : ∀ h : lipUnitClass, |-(2 * LB h)| ≤
      2 * ((1 + 1 / a ^ 2) * ((∫ x, kEnv a b M x) + 1)) := by
    intro h
    have h1 : ∫ x, |mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x *
        kEnv a b M x| ≤ ∫ x, kEnv a b M x := by
      refine integral_mono (hBk h).abs (integrable_kEnv hb M) fun x => ?_
      rw [abs_mul, abs_of_pos (kEnv_pos ha b M x)]
      exact mul_le_of_le_one_left (kEnv_pos ha b M x).le (hBb h x)
    have h0 : 0 ≤ ∫ x, |mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x *
        kEnv a b M x| := integral_nonneg fun x => abs_nonneg _
    have hc : 0 ≤ 1 + 1 / a ^ 2 := by positivity
    rw [abs_neg, abs_of_nonneg (by simp only [hLBdef]; positivity)]
    simp only [hLBdef]
    nlinarith
  have hrep₂ : ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)), ∀ h : lipUnitClass,
      ∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x *
          gaussianPDFReal z v₀ x) ∂q.1.2 -
        ∫ z, (∫ x, mixtureScoreOperator (fun x z => gaussianPDFReal z v₀ x) η₀ h x *
          gaussianPDFReal z v₀ x) ∂η₀ =
        -(-(2 * LB h) * (∫ z, ((⟨kB h, hkB h⟩ : lipUnitClass) : ℝ → ℝ) z ∂q.1.2 -
          ∫ z, ((⟨kB h, hkB h⟩ : lipUnitClass) : ℝ → ℝ) z ∂η₀)) := fun q _ h => by
    rw [hrepB h q.1.2 (hηM q), hrepB h η₀ hη₀]
    ring
  -- the map `Ψ` and its extension through the injective embedding
  set Ψ₁ : gaussianMixtureParamSet v₁ M → ℝ := fun q =>
    ∫ x, gaussianScaleScore q.1.1 q.1.2 x *
      mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x with hΨ₁def
  set Ψ₂ : gaussianMixtureParamSet v₁ M → LInf lipUnitClass := fun q =>
    lInfOfBound (fun h : lipUnitClass =>
      ∫ p, mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ p.1 *
          (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod η₀) -
        ∫ p, mixtureDensity (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 p.1 *
          (mixtureScoreOperator (fun x z => gaussianPDFReal z q.1.1 x) q.1.2 h p.1 +
            (h : ℝ → ℝ) p.2) ∂((volume : Measure ℝ).prod q.1.2))
      (fun h => abs_integral_prod_mixtureScore_sub_le
        (isDensityKernel_gaussianPDFReal (hvne q))
        (isDensityKernel_gaussianPDFReal hv₀) _ _ (measurable_of_mem_lipUnitClass h.2)
        (abs_le_one_of_mem_lipUnitClass h.2)) with hΨ₂def
  set ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass := fun e =>
    (Ψ₁ (Function.invFun gaussianMixtureEmb e), Ψ₂ (Function.invFun gaussianMixtureEmb e))
    with hΨEdef
  have hinv : ∀ q : gaussianMixtureParamSet v₁ M,
      Function.invFun gaussianMixtureEmb (gaussianMixtureEmb q) = q :=
    Function.leftInverse_invFun injective_gaussianMixtureEmb
  have hfac : ∀ q ∈ (univ : Set (gaussianMixtureParamSet v₁ M)),
      ΨE (√(q.1.1 : ℝ), lipUnitEmb q.1.2) = (Ψ₁ q, Ψ₂ q) := fun q _ => by
    have := hinv q
    simp only [hΨEdef]
    exact Prod.ext (congrArg Ψ₁ this) (congrArg Ψ₂ this)
  have hmain := frechetDirDiff_mixtureModel (μ := (volume : Measure ℝ))
    (univ : Set (gaussianMixtureParamSet v₁ M)) ⟨(v₀, η₀), hq₀⟩ (mem_univ _)
    (fun q => |√(q.1.1 : ℝ) - √(v₀ : ℝ)| + lipUnitDist q.1.2 η₀) (fun q => √(q.1.1 : ℝ))
    (fun q x z => gaussianPDFReal z q.1.1 x) (fun q => q.1.2)
    (fun q => gaussianScaleScore q.1.1 q.1.2) d₀ lipUnitClass
    (fun q => isDensityKernel_gaussianPDFReal (hvne q)) hp₀pos
    (fun q _ => add_nonneg (abs_nonneg _) lipUnitDist_nonneg)
    (fun h hh => ⟨measurable_of_mem_lipUnitClass hh, abs_le_one_of_mem_lipUnitClass hh⟩)
    (fun q _ => hℓm q) hℓ₀m hd₀m hd₀ hI hℓp₀ hℓd hint
    (fun q _ => integral_gaussianScaleScore_mul_eq_zero (hvne q) q.1.2)
    hχ hdiff hL2ℓ hL2B (fun q => lipUnitEmb q.1.2) (fun _ _ => rfl) Ψ₂ (fun _ _ _ => rfl)
    one_pos (fun q _ => by rw [one_mul, norm_lipUnitEmb_sub])
    (-(2 * L₁)) ⟨k₁, hk₁⟩ hrep₁ (fun h => -(2 * LB h)) (fun h => ⟨kB h, hkB h⟩) hcB hrep₂
    ΨE hfac
  rw [image_univ] at hmain
  refine ⟨ΨE, fun q => ⟨?_, fun h => ?_⟩, _, hmain, fun q => ⟨?_, fun h => ?_⟩⟩
  · simp only [hΨEdef, hinv, hΨ₁def]
  · simp only [hΨEdef, hinv, hΨ₂def, lInfOfBound_apply]
  · rw [mixtureDerivCLM_apply_fst, Prod.fst_sub, Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply,
      gaussianMixtureEmb_snd_apply, gaussianMixtureEmb_snd_apply, gaussianMixtureEmb_fst,
      gaussianMixtureEmb_fst]
    simp only
    rw [hrep₁' q.1.2 (hηM q), hrep₁' η₀ hη₀]
    have e : ∫ x, gaussianScaleScore v₀ η₀ x * d₀ x = ∫ x, gaussianScaleScore v₀ η₀ x ^ 2 *
        mixtureDensity (fun x z => gaussianPDFReal z v₀ x) η₀ x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [hd₀eq]; ring)
    rw [e]
    ring
  · rw [mixtureDerivCLM_apply_snd, Prod.fst_sub, Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply,
      Pi.sub_apply, gaussianMixtureEmb_snd_apply, gaussianMixtureEmb_snd_apply,
      gaussianMixtureEmb_snd_apply, gaussianMixtureEmb_snd_apply, gaussianMixtureEmb_fst,
      gaussianMixtureEmb_fst]
    simp only
    rw [hrepB h q.1.2 (hηM q), hrepB h η₀ hη₀, hd₀fun]
    simp only
    ring

/-- A two-point mixing law `(δ₋₁ + δ₁)/2`, used in the non-vacuity check below. -/
private noncomputable def twoPointMixingLaw : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

private instance : IsProbabilityMeasure twoPointMixingLaw := by
  constructor
  simp only [twoPointMixingLaw, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private theorem twoPoint_mem :
    ((1 : ℝ≥0), twoPointMixingLaw) ∈ gaussianMixtureParamSet (1 / 2) 1 := by
  refine ⟨by norm_num, inferInstance, ?_⟩
  have hs : MeasurableSet {z : ℝ | |z| ≤ 1} := measurableSet_le (by fun_prop) (by fun_prop)
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨?_, ?_⟩) _
  · exact (ae_dirac_iff hs).2 (by norm_num)
  · exact (ae_dirac_iff hs).2 (by norm_num)

/-- Non-vacuity: at the genuine two-component normal mixture `½N(−1, 1) + ½N(1, 1)`, inside a
parameter set that contains every variance `v ≥ 1/2` and every mixing law on `[−1, 1]`, the
conclusion of `frechetDirDiff_gaussianMixture` holds. -/
example : ∃ ΨE : ℝ × LInf lipUnitClass → ℝ × LInf lipUnitClass,
    ∃ L : (ℝ × LInf lipUnitClass) →L[ℝ] (ℝ × LInf lipUnitClass),
      FrechetDirDiff ΨE (range (gaussianMixtureEmb (v₁ := 1 / 2) (M := 1)))
        (gaussianMixtureEmb ⟨_, twoPoint_mem⟩) L := by
  obtain ⟨ΨE, -, L, hL, -⟩ := frechetDirDiff_gaussianMixture (by norm_num) ⟨_, twoPoint_mem⟩
  exact ⟨ΨE, L, hL⟩

/-- The parameter set of the example is not a singleton: it also contains the variance-two
model with a point mass at `1/2`. -/
example : ((2 : ℝ≥0), Measure.dirac (1 / 2 : ℝ)) ∈ gaussianMixtureParamSet (1 / 2) 1 := by
  refine ⟨by norm_num, inferInstance, ?_⟩
  exact (ae_dirac_iff (measurableSet_le (by fun_prop) (by fun_prop))).2
    (by rw [abs_of_pos (by norm_num)]; norm_num)

end NormalFrechet

end ZEstimator

end EmpiricalProcess
