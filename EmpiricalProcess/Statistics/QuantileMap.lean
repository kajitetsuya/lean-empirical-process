/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethod
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.Elliptical
import EmpiricalProcess.Bracketing.Monotone

/-!
# The inverse map and the quantile process (van der Vaart and Wellner (2023), §3.10.5.2)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.2 "Inverse Map", pp. 531–533: Lemma 3.10.21 (p. 531), Example 3.10.22 (pp. 531–532),
Example 3.10.23 (p. 532), Lemma 3.10.24 (pp. 532–533) and Example 3.10.25 (p. 533).

## Encoding (the library's own conventions)

* The generalized inverse of any `B : ℝ → ℝ` is `genInv B p = inf {x : p ≤ B x}` (Lean's `sInf`,
  so an empty or unbounded set gives a junk value that never enters the results). The book's
  `φ(A)` is any solution of `A(φ(A)−) ≤ p ≤ A(φ(A))` for nondecreasing `A ∈ D[a, b]`, and in
  Example 3.10.22 and from Lemma 3.10.24 on it is this left-continuous inverse.
* The input space is `ℓ^∞(ℝ)` (`LInf ℝ`, uniform norm on the whole line) instead of `D[a, b]`,
  and the domain is all of `ℓ^∞(ℝ)`: no monotonicity of the perturbed functions is needed.
* The quantile process lives in `ℓ^∞(T)` for an arbitrary set of levels `T` (the book:
  `T = [p, q] ⊂ (0, 1)`); `genInvLInf T B` is `p ↦ B⁻(p)` when this is bounded on `T` and `0`
  otherwise (`linfOfFun`).
* The tangent set is `unifContAtSubmodule (ξ '' T)`: bounded functions equicontinuous at the
  points `ξ_p = A⁻(p)`, `p ∈ T` (for `T = {p}` this is continuity at `ξ_p`,
  `mem_unifContAtSubmodule_singleton`; for compact `ξ(T)` it is continuity at every point of
  `ξ(T)`, `mem_unifContAtSubmodule_of_isCompact`). It contains the book's `C[a, b]`.

## Main declarations

* `abs_genInv_sub_le`, `eventually_abs_genInv_sub_le`: the analytic core of the proofs of
  Lemmas 3.10.21 and 3.10.24 (deterministic bound and its uniform version).
* **Lemma 3.10.24 (i)**, general form: `hadamardDirDiff_genInvLInf`, `hadamardDiff_genInvLInf`.
  Hypotheses: a uniform first-order expansion `A(x) = p + a_p (x − ξ_p) + o(|x − ξ_p|)` uniformly
  in `p ∈ T`, slopes bounded below `a_p ≥ a₀ > 0`, and a uniform left separation condition
  (`A ≤ p − c` left of `ξ_p − ε`; implied by monotonicity, `genInvSep_of_monotone`). The
  quantiles are then bounded (`exists_abs_le_of_sep`). Derivative `α ↦ −α(ξ_p)/a_p`. Dropped
  from the book: monotonicity of the domain, continuity of the derivative, and the compact
  interval (boundedness of `f` from above, implied by the book's hypotheses, is not used). The
  book's statement: `hadamardDiff_genInvLInf_of_deriv`
  (monotone `A` with continuous positive derivative on `[l − ε, u + ε] ⊇ ξ(T)`, through
  `uniform_expansion_of_hasDerivAt`).
* **Lemma 3.10.21 and Example 3.10.22** (the analytic part): `hadamardDiff_genInvAt` (derivative
  at `ξ` and left separation), `hadamardDiff_genInvAt_of_monotone` (the book's hypotheses);
  `hadamardDirDiff_genInvAt`. `quantileLevel_eq_genInv` identifies the quantiles of
  `Bracketing/Monotone.lean` with `genInv`.
* **Directional version (not in the book)**: `hadamardDirDiff_genInvAt_of_slopes`. At a point
  with left and right inverse slopes `ℓ, r ≥ 0` (`r = 0` allows a jump of `A` at `ξ` above `p`,
  `ℓ = 0` a jump below; `ℓ ≠ r` a kink), the quantile map is Hadamard directionally
  differentiable with derivative `α ↦ −(ℓ α(ξ)⁺ − r α(ξ)⁻)` (`quantileDirDeriv`), which is not
  linear unless `ℓ = r` (`hadamardDiff_genInvAt_of_slope`). At a flat part of `A` at level `p`
  the map is not differentiable (it is not even continuous) and nothing is claimed.
* **Example 3.10.23 / 3.10.25** for a general estimator: `weakConv_genInvLInf` (the delta method,
  any rate `r_n → ∞`, any estimator with `r_n(X_n − A) ⇝ L`, `L` tight with almost all paths in
  the tangent set).
* **Example 3.10.25** (empirical quantile process): `weakConv_empiricalQuantileProcess`.
  `√n(𝔽ₙ⁻ − F⁻) ⇝ −𝔾(F⁻)/f(F⁻)` in `ℓ^∞(T)`, where `𝔾 = ν ∘ iicEval⁻¹` is the limit of
  `√n(𝔽ₙ − F)` in `ℓ^∞(ℝ)` and `ν` (the limit of the empirical process indexed by
  `{1_{(−∞, t]}}`) is identified by its centered Gaussian marginals. Hypotheses: the uniform
  expansion of `F` at the quantiles with slopes `a_p ≥ a₀ > 0`. The book's assertion that
  almost all sample paths of the limit are continuous at the quantiles (with only a one-line
  justification on p. 531 and without proof on p. 533) is proved here:
  `ae_iicEval_mem_unifContAtSubmodule`,
  through `truncDist_iicFn_le` and Lemma 1.5.9
  (`totallyBounded_and_ae_uniformContinuous_truncDist`).
  Tools: `iicIndicatorClass` (Donsker by bracketing, `isDonskerL2_iicIndicatorClass`), `iicEval`,
  `cdfLInf`, `empCdfLInf`, `iicEval_empProcLInf` (`𝔾ₙ` indexed by half-lines is `√n(𝔽ₙ − F)`).

## Not formalized

* Lemma 3.10.24 (ii) (uniformity over all of `(0, 1)` for compactly supported `F`, with the
  domain `D₂` of distributions concentrated on `(a, b]`): the uniform expansion fails at the
  edges of the support, and the restricted domain is not encoded.
* (Formalized elsewhere.) The explicit covariance `(s ∧ t − st)/(f(F⁻¹(s)) f(F⁻¹(t)))` of the
  limit in Example 3.10.25, and with one level the variance `p(1 − p)/f²(F⁻¹(p))` of Example
  3.10.22, are in `Statistics/QuantileProcessCovariance.lean`
  (`weakConv_empiricalQuantileProcess_marginals`).
* The Nelson–Aalen and Kaplan–Meier applications mentioned in Example 3.10.23.
* L-functionals and the integrated quantile (Lorenz) map. Of the later subsections of §3.10.5,
  Composition (§3.10.5.3, Lemma 3.10.26 and Example 3.10.27) is in
  `Statistics/CompositionMap.lean`, the copula map (§3.10.5.4, Lemma 3.10.30 and Example
  3.10.31) in `Statistics/CopulaMap.lean` and Z-functionals (§3.10.5.7) in
  `Statistics/ZEstimatorMap.lean`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal BoundedContinuousFunction

section GenInv

/-- The generalized (left-continuous) inverse `B⁻(p) = inf {x : p ≤ B(x)}` (§3.10.5.2, p. 531,
and Example 3.10.22). -/
noncomputable def genInv (B : ℝ → ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ B x}

variable {B : ℝ → ℝ} {p : ℝ}

/-- Below the generalized inverse, `B < p`. -/
theorem lt_of_lt_genInv (hb : BddBelow {x | p ≤ B x}) {y : ℝ} (hy : y < genInv B p) :
    B y < p := by
  by_contra h
  exact absurd (csInf_le hb (not_lt.1 h)) (not_le.2 hy)

/-- The generalized inverse is below every solution of `p ≤ B(x)`. -/
theorem genInv_le (hb : BddBelow {x | p ≤ B x}) {x : ℝ} (hx : p ≤ B x) : genInv B p ≤ x :=
  csInf_le hb hx

/-- A lower bound for the generalized inverse. -/
theorem le_genInv {m : ℝ} (hne : {x | p ≤ B x}.Nonempty) (h : ∀ x, x < m → B x < p) :
    m ≤ genInv B p :=
  le_csInf hne fun x hx => not_lt.1 fun hlt => absurd hx (not_le.2 (h x hlt))

/-- Bounded below when `B < p` on a half-line. -/
theorem genInv_bddBelow_of_lt {m : ℝ} (h : ∀ x, x < m → B x < p) : BddBelow {x | p ≤ B x} :=
  ⟨m, fun x hx => not_lt.1 fun hlt => absurd hx (not_le.2 (h x hlt))⟩

/-- Identification of the generalized inverse. -/
theorem genInv_eq_of {ξ : ℝ} (hξ : p ≤ B ξ) (h : ∀ x, x < ξ → B x < p) : genInv B p = ξ :=
  le_antisymm (genInv_le (genInv_bddBelow_of_lt h) hξ) (le_genInv ⟨ξ, hξ⟩ h)

/-- The quantiles `quantileLevel Q m j = inf {t : F(t) ≥ j/m}` of `Bracketing/Monotone.lean` are
values of the generalized inverse of the distribution function. -/
theorem quantileLevel_eq_genInv (Q : Measure ℝ) [IsProbabilityMeasure Q] (m j : ℕ) :
    quantileLevel Q m j = genInv (fun t => ProbabilityTheory.cdf Q t) ((j : ℝ) / m) :=
  rfl

/-- The deterministic estimate behind Lemma 3.10.21. -/
theorem abs_genInv_sub_le {A g : ℝ → ℝ} {ξ a t τ δ η₁ η₂ e : ℝ} (ha : 0 < a) (hη₁0 : 0 ≤ η₁)
    (hη₁ : η₁ < a) (ht : 0 < t) (hτ : 0 < τ)
    (hne : {x | p ≤ A x + t * g x}.Nonempty) (hb : BddBelow {x | p ≤ A x + t * g x})
    (hloc : |genInv (fun x => A x + t * g x) p - ξ| + τ < δ)
    (hexp : ∀ x, |x - ξ| < δ → |A x - p - a * (x - ξ)| ≤ η₁ * |x - ξ|)
    (hg : ∀ x, |x - ξ| < δ → |g x - e| ≤ η₂) :
    |genInv (fun x => A x + t * g x) p - ξ + t * e / a| ≤
      t * ((η₁ * (|e| / a) + η₂) / (a - η₁)) + τ := by
  set Q := genInv (fun x => A x + t * g x) p with hQ
  obtain ⟨c, hc⟩ : ∃ c, c = -e / a := ⟨_, rfl⟩
  have hce : e = -(a * c) := by rw [hc]; field_simp
  have hcabs : |c| = |e| / a := by rw [hc, abs_div, abs_neg, abs_of_pos ha]
  rw [← hcabs]
  have hη₂ : 0 ≤ η₂ := (abs_nonneg _).trans
    (hg ξ (by rw [sub_self, abs_zero]; linarith [abs_nonneg (Q - ξ)]))
  have haη : 0 < a - η₁ := by linarith
  have hE : 0 ≤ (η₁ * |c| + η₂) / (a - η₁) := by positivity
  obtain ⟨E, hEdef⟩ : ∃ E, E = (η₁ * |c| + η₂) / (a - η₁) := ⟨_, rfl⟩
  rw [← hEdef] at hE ⊢
  -- the point just to the left of `Q`
  have hy := lt_of_lt_genInv hb (show Q - τ < Q by linarith)
  obtain ⟨x', hx'S, hx'lt⟩ := exists_lt_of_csInf_lt hne (show Q < Q + τ by linarith)
  have hQx' : Q ≤ x' := genInv_le hb hx'S
  have hx'S' : p ≤ A x' + t * g x' := hx'S
  have hyloc : |Q - τ - ξ| < δ := by
    calc |Q - τ - ξ| = |(Q - ξ) + -τ| := by ring_nf
      _ ≤ |Q - ξ| + |-τ| := abs_add_le _ _
      _ = |Q - ξ| + τ := by rw [abs_neg, abs_of_pos hτ]
      _ < δ := hloc
  have hxloc : |x' - ξ| < δ := by
    calc |x' - ξ| = |(Q - ξ) + (x' - Q)| := by ring_nf
      _ ≤ |Q - ξ| + |x' - Q| := abs_add_le _ _
      _ < |Q - ξ| + τ := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x' - Q)]; linarith
      _ < δ := hloc
  -- upper bound
  set v := Q - τ - ξ with hv
  have h1 := hexp _ hyloc
  have h2 := hg _ hyloc
  have hAy : a * v - η₁ * |v| ≤ A (Q - τ) - p := by
    have := (abs_le.1 h1).1; linarith
  have hgy : e - η₂ ≤ g (Q - τ) := by have := (abs_le.1 h2).1; linarith
  have hy' : A (Q - τ) + t * g (Q - τ) < p := hy
  have hkey1 : a * v - η₁ * |v| < t * (a * c) + t * η₂ := by
    have : t * (e - η₂) ≤ t * g (Q - τ) := mul_le_mul_of_nonneg_left hgy ht.le
    rw [hce] at this; nlinarith
  have hup : v - t * c ≤ t * E := by
    rcases le_or_gt (v - t * c) 0 with h | h
    · have : 0 ≤ t * E := mul_nonneg ht.le hE
      linarith
    · have hvabs : |v| ≤ (v - t * c) + t * |c| := by
        calc |v| = |(v - t * c) + t * c| := by ring_nf
          _ ≤ |v - t * c| + |t * c| := abs_add_le _ _
          _ = (v - t * c) + t * |c| := by rw [abs_of_pos h, abs_mul, abs_of_pos ht]
      have : (a - η₁) * (v - t * c) ≤ t * (η₁ * |c| + η₂) := by nlinarith
      rw [hEdef, ← mul_div_assoc, le_div_iff₀ haη]; linarith
  -- lower bound
  set u := x' - ξ with hu
  have h3 := hexp _ hxloc
  have h4 := hg _ hxloc
  have hAx : A x' - p ≤ a * u + η₁ * |u| := by
    have := (abs_le.1 h3).2; linarith
  have hgx : g x' ≤ e + η₂ := by have := (abs_le.1 h4).2; linarith
  have hkey2 : t * (a * c) - t * η₂ ≤ a * u + η₁ * |u| := by
    have : t * g x' ≤ t * (e + η₂) := mul_le_mul_of_nonneg_left hgx ht.le
    rw [hce] at this; nlinarith
  have hlow : -(t * E) ≤ u - t * c := by
    rcases le_or_gt 0 (u - t * c) with h | h
    · have : 0 ≤ t * E := mul_nonneg ht.le hE
      linarith
    · have huabs : |u| ≤ (t * c - u) + t * |c| := by
        calc |u| = |(u - t * c) + t * c| := by ring_nf
          _ ≤ |u - t * c| + |t * c| := abs_add_le _ _
          _ = (t * c - u) + t * |c| := by
            rw [abs_of_neg h, abs_mul, abs_of_pos ht]; ring
      have : (a - η₁) * (t * c - u) ≤ t * (η₁ * |c| + η₂) := by nlinarith
      have : t * c - u ≤ t * E := by
        rw [hEdef, ← mul_div_assoc, le_div_iff₀ haη]; linarith
      linarith
  have hfinal : Q - ξ + t * e / a = (Q - ξ) - t * c := by rw [hc]; ring
  rw [hfinal, abs_le]
  constructor <;> linarith


/-- Choice of constants in `eventually_abs_genInv_sub_le`. -/
theorem genInv_aux_bound {a a₀ η₁ η₂ e M ε : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hM : |e| ≤ M)
    (hε : 0 < ε) (hη₁0 : 0 ≤ η₁) (hη₁a : η₁ ≤ a₀ / 2) (hη₁ : η₁ * (M + 1) ≤ ε * a₀ ^ 2 / 8)
    (hη₂ : η₂ = ε * a₀ / 8) :
    (η₁ * (|e| / a) + η₂) / (a - η₁) ≤ ε / 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hpos : a₀ / 2 ≤ a - η₁ := by linarith
  have h1 : |e| / a ≤ M / a₀ := by
    rw [div_le_div_iff₀ (by linarith) ha₀]
    nlinarith [abs_nonneg e]
  have h2 : η₁ * (M / a₀) ≤ ε * a₀ / 8 := by
    rw [mul_div_assoc', div_le_iff₀ ha₀]
    have : η₁ * M ≤ ε * a₀ ^ 2 / 8 := by nlinarith
    nlinarith
  have hnum : η₁ * (|e| / a) + η₂ ≤ ε * a₀ / 4 := by
    have := mul_le_mul_of_nonneg_left h1 hη₁0
    rw [hη₂]; linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Uniform estimate for the generalized inverse** (the analytic core of Lemmas 3.10.21 and
3.10.24 (i), vdV&W (2023), pp. 531–533). -/
theorem eventually_abs_genInv_sub_le {T : Set ℝ} {ξ a A : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p)
    {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) (hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |g n x - h x| ≤ ε)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M)
    (hcont : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ → |h x - h (ξ p)| ≤ η) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ T,
      |genInv (fun x => A x + t n * g n x) p - ξ p + t n * h (ξ p) / a p| ≤ t n * ε := by
  intro ε hε
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set η₁ := min (a₀ / 2) (ε * a₀ ^ 2 / 8 / (M + 1)) with hη₁def
  set η₂ := ε * a₀ / 8 with hη₂def
  have hη₁pos : 0 < η₁ := lt_min (by linarith) (by positivity)
  have hη₂pos : 0 < η₂ := by positivity
  have hη₁a : η₁ ≤ a₀ / 2 := min_le_left _ _
  have hη₁M : η₁ * (M + 1) ≤ ε * a₀ ^ 2 / 8 := by
    have := min_le_right (a₀ / 2) (ε * a₀ ^ 2 / 8 / (M + 1))
    rw [← hη₁def, le_div_iff₀ (by linarith)] at this
    exact this
  obtain ⟨δ₁, hδ₁, hexp₁⟩ := hexp η₁ hη₁pos
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := hcont (η₂ / 2) (by positivity)
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨c₀, hc₀, hsepc⟩ := hsep (δ / 2) (by positivity)
  set c := min c₀ (a₀ * δ / 4) with hcdef
  have hc : 0 < c := lt_min hc₀ (by positivity)
  have hK : 0 < M + η₂ / 2 := by positivity
  have hev1 : ∀ᶠ n in atTop, t n * (M + η₂ / 2) < c := by
    have := (ht0.mul_const (M + η₂ / 2)).eventually (gt_mem_nhds (show 0 * (M + η₂ / 2) < c by
      simpa using hc))
    exact this
  have hev2 : ∀ᶠ n in atTop, t n * (ε / 2) < δ / 2 := by
    have := (ht0.mul_const (ε / 2)).eventually (gt_mem_nhds (show 0 * (ε / 2) < δ / 2 by
      simp only [zero_mul]; positivity))
    exact this
  filter_upwards [hev1, hev2, hg (η₂ / 2) (by positivity)] with n hn1 hn2 hn3 p hp
  have htn := ht n
  have hgb : ∀ x, |g n x| ≤ M + η₂ / 2 := fun x => by
    calc |g n x| = |(g n x - h x) + h x| := by ring_nf
      _ ≤ |g n x - h x| + |h x| := abs_add_le _ _
      _ ≤ η₂ / 2 + M := add_le_add (hn3 x) (hM x)
      _ = M + η₂ / 2 := by ring
  have htg : ∀ x, |t n * g n x| < c := fun x => by
    rw [abs_mul, abs_of_pos htn]
    calc t n * |g n x| ≤ t n * (M + η₂ / 2) := mul_le_mul_of_nonneg_left (hgb x) htn.le
      _ < c := hn1
  have hleft : ∀ x, x < ξ p - δ / 2 → A x + t n * g n x < p := fun x hx => by
    have h1 := hsepc p hp x hx.le
    have := (abs_lt.1 (htg x)).2
    linarith [min_le_left c₀ (a₀ * δ / 4)]
  have hright : p ≤ A (ξ p + δ / 2) + t n * g n (ξ p + δ / 2) := by
    have hx : |ξ p + δ / 2 - ξ p| < δ₁ := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith [min_le_left δ₁ δ₂]
    have h1 := hexp₁ p hp _ hx
    rw [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)] at h1
    have h2 := (abs_le.1 h1).1
    have hap := ha p hp
    have h3 : a₀ * δ / 4 ≤ A (ξ p + δ / 2) - p := by nlinarith
    have := (abs_lt.1 (htg (ξ p + δ / 2))).1
    linarith [min_le_right c₀ (a₀ * δ / 4)]
  have hne : {x | p ≤ A x + t n * g n x}.Nonempty := ⟨_, hright⟩
  have hb := genInv_bddBelow_of_lt hleft
  have hQl := le_genInv hne hleft
  have hQr := genInv_le hb hright
  have hloc : |genInv (fun x => A x + t n * g n x) p - ξ p| + t n * (ε / 2) < δ := by
    have : |genInv (fun x => A x + t n * g n x) p - ξ p| ≤ δ / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := min_le_right _ _
  have key := abs_genInv_sub_le (A := A) (g := g n) (p := p) (ξ := ξ p) (a := a p)
    (t := t n) (τ := t n * (ε / 2)) (δ := δ) (η₁ := η₁) (η₂ := η₂) (e := h (ξ p))
    (by linarith [ha p hp]) hη₁pos.le (by linarith [ha p hp]) htn (by positivity) hne hb hloc
    (fun x hx => hexp₁ p hp x (lt_of_lt_of_le hx hδ1))
    (fun x hx => by
      calc |g n x - h (ξ p)| = |(g n x - h x) + (h x - h (ξ p))| := by ring_nf
        _ ≤ |g n x - h x| + |h x - h (ξ p)| := abs_add_le _ _
        _ ≤ η₂ / 2 + η₂ / 2 := add_le_add (hn3 x) (hcont₂ p hp x (lt_of_lt_of_le hx hδ2))
        _ = η₂ := by ring)
  have hE := genInv_aux_bound ha₀ (ha p hp) (hM (ξ p)) hε hη₁pos.le hη₁a hη₁M hη₂def
  calc _ ≤ t n * ((η₁ * (|h (ξ p)| / a p) + η₂) / (a p - η₁)) + t n * (ε / 2) := key
    _ ≤ t n * (ε / 2) + t n * (ε / 2) := by gcongr
    _ = t n * ε := by ring

/-- Under the expansion and separation conditions, `A⁻(p) = ξ_p`. -/
theorem genInv_eq_of_expansion {A : ℝ → ℝ} {p ξ a δ c ε : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hεδ : ε ≤ δ)
    (hexp : ∀ x, |x - ξ| < δ → |A x - p - a * (x - ξ)| ≤ a / 2 * |x - ξ|)
    (hc : 0 < c) (hsep : ∀ x, x ≤ ξ - ε → A x + c ≤ p) : genInv A p = ξ := by
  have hAξ : A ξ = p := by
    have := hexp ξ (by simpa using hδ)
    simp only [sub_self, mul_zero, abs_zero, sub_zero] at this
    linarith [abs_nonpos_iff.1 this]
  refine genInv_eq_of hAξ.ge fun x hx => ?_
  rcases le_or_gt x (ξ - ε) with h | h
  · linarith [hsep x h]
  · have hxl : |x - ξ| < δ := by
      rw [abs_lt]; constructor <;> linarith
    have := (abs_le.1 (hexp x hxl)).2
    rw [abs_of_neg (by linarith : x - ξ < 0)] at this
    nlinarith

end GenInv

section LInfMaps

/-- An element of `ℓ^∞(T)` from a function: the function itself when it is bounded, `0`
otherwise (the library's encoding of a possibly unbounded output). -/
noncomputable def linfOfFun {T : Type*} (f : T → ℝ) : LInf T := by
  classical exact if h : Memℓp f ⊤ then ⟨f, h⟩ else 0

/-- `linfOfFun f = f` for bounded `f`. -/
theorem linfOfFun_apply {T : Type*} {f : T → ℝ} {M : ℝ} (hf : ∀ t, |f t| ≤ M) (t : T) :
    linfOfFun f t = f t := by
  have h : Memℓp f ⊤ := memℓp_infty_iff.2 ⟨M, by rintro _ ⟨s, rfl⟩; exact hf s⟩
  simp [linfOfFun, h]

/-- `linfOfFun` of the coercion of an element of `ℓ^∞(T)` is the element. -/
theorem linfOfFun_coe_LInf {T : Type*} (f : LInf T) : linfOfFun (⇑f : T → ℝ) = f :=
  lp.ext (funext fun x => linfOfFun_apply (abs_apply_le_norm f) x)

/-- `linfOfFun` of a constant. -/
theorem coe_linfOfFun_const {T : Type*} (c : ℝ) : ⇑(linfOfFun fun _ : T => c) = fun _ => c :=
  funext fun x => linfOfFun_apply (M := |c|) (fun _ => le_rfl) x

/-- `linfOfFun` of a measurable function is measurable (also in the unbounded case, where it is
`0`). -/
theorem measurable_linfOfFun {T : Type*} [MeasurableSpace T] {f : T → ℝ} (hf : Measurable f) :
    Measurable (⇑(linfOfFun f) : T → ℝ) := by
  by_cases h : Memℓp f ⊤
  · have : ⇑(linfOfFun f) = f := by
      funext x
      obtain ⟨C, hC⟩ := memℓp_infty_iff.1 h
      exact linfOfFun_apply (M := C) (fun y => by
        rw [← Real.norm_eq_abs]; exact hC ⟨y, rfl⟩) x
    rw [this]; exact hf
  · have : linfOfFun f = 0 := by simp [linfOfFun, h]
    rw [this, FunLike.coe_zero]; exact measurable_const

end LInfMaps


section InverseMap

/-- Coordinates of `A + t • h` in `ℓ^∞(T)`, for any index set `T`. -/
theorem linf_add_smul_apply {T : Type*} (A h : LInf T) (t : ℝ) (x : T) :
    (A + t • h) x = A x + t * h x := by
  rw [FunLike.coe_add, FunLike.coe_smul]; rfl

/-- Left separation from monotonicity: if `A` is nondecreasing and has the uniform expansion, then
`A ≤ p − c` left of `ξ_p − ε`, uniformly in `p ∈ T`. -/
theorem genInvSep_of_monotone {T : Set ℝ} {ξ a A : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|) (hA : Monotone A) :
    ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p := by
  intro ε hε
  obtain ⟨δ, hδ, hδe⟩ := hexp (a₀ / 2) (by positivity)
  set s := min ε (δ / 2) with hs
  have hs0 : 0 < s := lt_min hε (by positivity)
  have hsε : s ≤ ε := min_le_left _ _
  have hsδ : s < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨a₀ / 2 * s, by positivity, fun p hp x hx => ?_⟩
  · have h1 := hδe p hp (ξ p - s) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs0]; exact hsδ)
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs0] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := hA (show x ≤ ξ p - s by linarith)
    have := ha p hp
    nlinarith

/-- `A⁻(p) = ξ_p` on `T` under the uniform expansion and separation conditions. -/
theorem genInv_eq_of_uniform {T : Set ℝ} {ξ a A : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p) {p : ℝ}
    (hp : p ∈ T) :
    genInv A p = ξ p := by
  obtain ⟨δ, hδ, hδe⟩ := hexp (a₀ / 2) (by positivity)
  obtain ⟨c, hc, hcs⟩ := hsep (δ / 2) (by positivity)
  have hap := ha p hp
  exact genInv_eq_of_expansion (by linarith) hδ (by linarith)
    (fun x hx => (hδe p hp x hx).trans (by gcongr))
    hc (fun x hx => hcs p hp x hx)

/-- The inverse map `ℓ^∞(ℝ) → ℓ^∞(T)`, `B ↦ (p ↦ B⁻(p))`, `B⁻(p) = inf {x : B(x) ≥ p}`
(`0` when the result is unbounded on `T`). -/
noncomputable def genInvLInf (T : Set ℝ) (B : LInf ℝ) : LInf T :=
  linfOfFun fun p : T => genInv B p

/-- The derivative `α ↦ −α(ξ_p)/a_p` of the inverse map. -/
noncomputable def genInvDeriv (T : Set ℝ) (ξ a : ℝ → ℝ) (α : LInf ℝ) : LInf T :=
  linfOfFun fun p : T => -α (ξ p) / a p

/-- `genInvDeriv` evaluated at a level. -/
theorem genInvDeriv_apply {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p) (α : LInf ℝ) (p : T) :
    genInvDeriv T ξ a α p = -α (ξ p) / a p := by
  refine linfOfFun_apply (M := ‖α‖ / a₀) (fun q => ?_) p
  have hq := ha q q.2
  rw [abs_div, abs_neg, abs_of_pos (show 0 < a q by linarith),
    div_le_div_iff₀ (show 0 < a q by linarith) ha₀]
  have := abs_apply_le_norm α (ξ q)
  nlinarith [abs_nonneg (α (ξ q)), norm_nonneg α]

/-- The derivative is `1/a₀`-Lipschitz. -/
theorem norm_genInvDeriv_sub_le {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p) (α β : LInf ℝ) :
    ‖genInvDeriv T ξ a α - genInvDeriv T ξ a β‖ ≤ ‖α - β‖ / a₀ := by
  refine lp.norm_le_of_forall_le (by positivity) fun p => ?_
  have hp := ha p p.2
  rw [FunLike.coe_sub, Pi.sub_apply, genInvDeriv_apply ha₀ ha, genInvDeriv_apply ha₀ ha,
    Real.norm_eq_abs, show -α (ξ p) / a p - -β (ξ p) / a p = -((α (ξ p) - β (ξ p)) / a p) by
      ring, abs_neg, abs_div, abs_of_pos (show 0 < a p by linarith),
    div_le_div_iff₀ (show 0 < a p by linarith) ha₀]
  have := abs_apply_sub_le α β (ξ p)
  nlinarith [abs_nonneg (α (ξ p) - β (ξ p)), norm_nonneg (α - β)]

/-- Continuity of the derivative on all of `ℓ^∞(ℝ)`. -/
theorem continuous_genInvDeriv {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p) : Continuous (genInvDeriv T ξ a) :=
  Metric.continuous_iff.2 fun b ε hε => ⟨ε * a₀, by positivity, fun c hc => by
    rw [dist_eq_norm] at hc ⊢
    calc _ ≤ ‖c - b‖ / a₀ := norm_genInvDeriv_sub_le ha₀ ha c b
      _ < ε := by rw [div_lt_iff₀ ha₀]; exact hc⟩

/-- Linearity of the derivative. -/
theorem isLinearOn_genInvDeriv {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ p ∈ T, a₀ ≤ a p) (D₀ : Set (LInf ℝ)) : IsLinearOn (genInvDeriv T ξ a) D₀ := by
  refine ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩
  · ext p
    simp only [FunLike.coe_add, Pi.add_apply, genInvDeriv_apply ha₀ ha]
    ring
  · ext p
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, genInvDeriv_apply ha₀ ha]
    ring

/-- The bounded functions that are equicontinuous at the points of `S`: for every `η > 0` there is
`δ > 0` with `|α(x) − α(y)| ≤ η` whenever `y ∈ S` and `|x − y| < δ`. For a compact `S` this is
continuity at every point of `S` (`mem_unifContAtSubmodule_of_isCompact`); for `S = {ξ}` it is
continuity at `ξ` (`mem_unifContAtSubmodule_singleton`). -/
def unifContAtSubmodule (S : Set ℝ) : Submodule ℝ (LInf ℝ) where
  carrier := {α | ∀ η > 0, ∃ δ > 0, ∀ y ∈ S, ∀ x, |x - y| < δ → |α x - α y| ≤ η}
  add_mem' := by
    intro α β hα hβ η hη
    obtain ⟨δ₁, hδ₁, h₁⟩ := hα (η / 2) (by positivity)
    obtain ⟨δ₂, hδ₂, h₂⟩ := hβ (η / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy x hx => ?_⟩
    simp only [FunLike.coe_add, Pi.add_apply]
    have e1 := h₁ y hy x (lt_of_lt_of_le hx (min_le_left _ _))
    have e2 := h₂ y hy x (lt_of_lt_of_le hx (min_le_right _ _))
    calc |α x + β x - (α y + β y)| = |(α x - α y) + (β x - β y)| := by ring_nf
      _ ≤ |α x - α y| + |β x - β y| := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add e1 e2
      _ = η := by ring
  zero_mem' := fun η hη => ⟨1, one_pos, fun y _ x _ => by simpa using hη.le⟩
  smul_mem' := by
    intro c α hα η hη
    obtain ⟨δ, hδ, h⟩ := hα (η / (|c| + 1)) (by positivity)
    refine ⟨δ, hδ, fun y hy x hx => ?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul]
    have := h y hy x hx
    calc |c| * |α x - α y| ≤ (|c| + 1) * (η / (|c| + 1)) := by
          gcongr
          linarith
      _ = η := by field_simp

/-- For a single point, equicontinuity is continuity. -/
theorem mem_unifContAtSubmodule_singleton {ξ : ℝ} {α : LInf ℝ} :
    α ∈ unifContAtSubmodule {ξ} ↔ ContinuousAt α ξ := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := h (ε / 2) (by positivity)
    exact ⟨δ, hδ, fun {x} hx => by
      rw [Real.dist_eq] at hx ⊢
      exact lt_of_le_of_lt (hd ξ rfl x hx) (half_lt_self hε)⟩
  · intro h η hη
    obtain ⟨δ, hδ, hd⟩ := h η hη
    refine ⟨δ, hδ, fun y hy x hx => ?_⟩
    rw [mem_singleton_iff.1 hy]
    rw [mem_singleton_iff.1 hy] at hx
    have := @hd x (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    exact this.le

/-- **Equicontinuity at a compact set** (Heine–Cantor at the points of `S`): a bounded function
continuous at every point of a compact `S` belongs to `unifContAtSubmodule S`. -/
theorem mem_unifContAtSubmodule_of_isCompact {S : Set ℝ} (hS : IsCompact S) {α : LInf ℝ}
    (hα : ∀ y ∈ S, ContinuousAt (fun x => α x) y) : α ∈ unifContAtSubmodule S := by
  intro η hη
  have hU := hS.uniformContinuousAt_of_continuousAt (fun x => α x) hα
    (Metric.dist_mem_uniformity hη)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨δ, hδ, fun y hy x hx => ?_⟩
  have h1 : (y, x).1 ∈ S → ((fun x => α x) (y, x).1, (fun x => α x) (y, x).2) ∈
      {q : ℝ × ℝ | dist q.1 q.2 < η} := hd (by rw [Real.dist_eq, abs_sub_comm]; exact hx)
  have h2 := h1 hy
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at h2
  rw [abs_sub_comm]
  exact h2.le

/-- The expansion at `x = ξ_p` gives `A(ξ_p) = p`. -/
theorem apply_eq_of_expansion {T : Set ℝ} {ξ a A : ℝ → ℝ}
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|) {p : ℝ} (hp : p ∈ T) : A (ξ p) = p := by
  obtain ⟨δ, hδ, hd⟩ := hexp 1 one_pos
  have := hd p hp (ξ p) (by simpa using hδ)
  simp only [sub_self, mul_zero, abs_zero, sub_zero] at this
  linarith [abs_nonpos_iff.1 this]

/-- **Bounded quantiles**: if `A ∈ ℓ^∞(ℝ)`, `A(ξ_p) = p` and `A ≤ p − c` left of `ξ_p − ε`
uniformly in `p ∈ T`, then `ξ` is bounded on `T` (an unbounded `ξ` would give levels `p ∈ T`
increasing, or decreasing, by at least `c` along a chain, contradicting `|p| ≤ ‖A‖`). -/
theorem exists_abs_le_of_sep {T : Set ℝ} {ξ : ℝ → ℝ} {A : LInf ℝ}
    (hAξ : ∀ p ∈ T, A (ξ p) = p)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p) :
    ∃ M, ∀ p ∈ T, |ξ p| ≤ M := by
  obtain ⟨c, hc, hcs⟩ := hsep 1 one_pos
  have hpA : ∀ p ∈ T, |p| ≤ ‖A‖ := fun p hp => by
    have := abs_apply_le_norm A (ξ p)
    rwa [hAξ p hp] at this
  have key : ∀ p ∈ T, ∀ q ∈ T, ξ q ≤ ξ p - 1 → q + c ≤ p := fun p hp q hq h => by
    have := hcs p hp (ξ q) h
    rwa [hAξ q hq] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖A‖ / c)
  have hkc : 2 * ‖A‖ < k * c := by rwa [div_lt_iff₀ hc] at hk
  have hU : ∃ U, ∀ p ∈ T, ξ p ≤ U := by
    by_contra hcon
    simp only [not_exists, not_forall, not_le, exists_prop] at hcon
    have chain : ∀ m : ℕ, ∃ p ∈ T, (m : ℝ) * c - ‖A‖ ≤ p := by
      intro m
      induction m with
      | zero =>
        obtain ⟨p, hp', -⟩ := hcon 0
        exact ⟨p, hp', by simpa using (abs_le.1 (hpA p hp')).1⟩
      | succ m ih =>
        obtain ⟨p, hp', hpm⟩ := ih
        obtain ⟨q, hq', hqp⟩ := hcon (ξ p + 1)
        have := key q hq' p hp' (by linarith)
        exact ⟨q, hq', by push_cast; linarith⟩
    obtain ⟨p, hp', hpk⟩ := chain k
    linarith [(abs_le.1 (hpA p hp')).2]
  have hL : ∃ L, ∀ p ∈ T, L ≤ ξ p := by
    by_contra hcon
    simp only [not_exists, not_forall, not_le, exists_prop] at hcon
    have chain : ∀ m : ℕ, ∃ p ∈ T, p ≤ ‖A‖ - (m : ℝ) * c := by
      intro m
      induction m with
      | zero =>
        obtain ⟨p, hp', -⟩ := hcon 0
        exact ⟨p, hp', by simpa using (abs_le.1 (hpA p hp')).2⟩
      | succ m ih =>
        obtain ⟨p, hp', hpm⟩ := ih
        obtain ⟨q, hq', hqp⟩ := hcon (ξ p - 1)
        have := key p hp' q hq' hqp.le
        exact ⟨q, hq', by push_cast; linarith⟩
    obtain ⟨p, hp', hpk⟩ := chain k
    linarith [(abs_le.1 (hpA p hp')).1]
  obtain ⟨U, hU⟩ := hU
  obtain ⟨L, hL⟩ := hL
  exact ⟨|U| + |L|, fun p hp => abs_le.2 ⟨by linarith [hL p hp, neg_abs_le L, abs_nonneg U],
    by linarith [hU p hp, le_abs_self U, abs_nonneg L]⟩⟩

/-- **Lemma 3.10.24 (i), general form** (vdV&W (2023), pp. 532–533; Lemma 3.10.21, p. 531, is
the case `T = {p}`): the inverse map `B ↦ (p ↦ B⁻(p)) : ℓ^∞(ℝ) → ℓ^∞(T)` is Hadamard directionally
differentiable at `A` tangentially to the functions equicontinuous at `ξ(T)`, with derivative
`α ↦ −α(ξ_p)/a_p`, if `A(x) = p + a_p(x − ξ_p) + o(|x − ξ_p|)` uniformly in `p ∈ T`,
`a_p ≥ a₀ > 0`, and `A ≤ p − c` left of `ξ_p − ε` uniformly in `p` (left separation; the
quantiles are then bounded, `exists_abs_le_of_sep`). Dropped from the book: the domain of
distribution functions (here all of `ℓ^∞(ℝ)`), monotonicity of `A` (replaced by left
separation), continuity of the derivative, and `T = [p, q] ⊂ (0, 1)` (boundedness of the
derivative from above, implied by the book's hypotheses, is not used); the tangent set is larger
than `C[a, b]`. -/
theorem hadamardDirDiff_genInvLInf {T : Set ℝ} {ξ a : ℝ → ℝ} {A : LInf ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p) :
    HadamardDirDiff (genInvLInf T) univ A (unifContAtSubmodule (ξ '' T)) (genInvDeriv T ξ a) := by
  obtain ⟨Mξ, hξ⟩ := exists_abs_le_of_sep (fun p hp => apply_eq_of_expansion hexp hp) hsep
  refine ⟨(continuous_genInvDeriv ha₀ ha).continuousOn, fun t h h₀ hh₀ ht ht0 hh _ => ?_⟩
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |h n x - h₀ x| ≤ ε := fun ε hε =>
    (Metric.tendsto_nhds.1 hh ε hε).mono fun n hn x => by
      rw [dist_eq_norm] at hn
      exact (abs_apply_sub_le _ _ x).trans hn.le
  have hcont : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ → |h₀ x - h₀ (ξ p)| ≤ η :=
    fun η hη => by
      obtain ⟨δ, hδ, hd⟩ := hh₀ η hη
      exact ⟨δ, hδ, fun p hp x hx => hd (ξ p) ⟨p, hp, rfl⟩ x hx⟩
  have key := eventually_abs_genInv_sub_le (g := fun n => ⇑(h n)) ha₀ ha hexp hsep ht ht0 hg
    (fun x => abs_apply_le_norm h₀ x) hcont
  have hA : ∀ p : T, genInvLInf T A p = ξ p := fun p => by
    rw [genInvLInf, linfOfFun_apply (M := Mξ)]
    · exact genInv_eq_of_uniform ha₀ ha hexp hsep p.2
    · intro q; rw [genInv_eq_of_uniform ha₀ ha hexp hsep q.2]; exact hξ q q.2
  refine Metric.tendsto_nhds.2 fun ε hε => ((key (ε / 2) (by positivity)).and
    (ht0.eventually (gt_mem_nhds one_pos))).mono fun n ⟨hn, hn1⟩ => ?_
  have htn := ht n
  have hfun : (fun x => (A + t n • h n) x) = fun x => A x + t n * h n x :=
    funext fun x => linf_add_smul_apply A (h n) (t n) x
  have hB : ∀ p : T, genInvLInf T (A + t n • h n) p =
      genInv (fun x => A x + t n * h n x) p := fun p => by
    rw [genInvLInf, linfOfFun_apply (M := Mξ + (ε / 2 + ‖h₀‖ / a₀))]
    · rw [← hfun]
    · intro q
      have e1 := hn q q.2
      have hq := ha q q.2
      have e2 : |t n * h₀ (ξ q) / a q| ≤ ‖h₀‖ / a₀ := by
        rw [abs_div, abs_mul, abs_of_pos htn, abs_of_pos (show 0 < a q by linarith),
          div_le_div_iff₀ (show 0 < a q by linarith) ha₀]
        have := abs_apply_le_norm h₀ (ξ q)
        have : t n * |h₀ (ξ q)| ≤ ‖h₀‖ := by nlinarith [abs_nonneg (h₀ (ξ q))]
        nlinarith [norm_nonneg h₀]
      have e3 : t n * (ε / 2) ≤ ε / 2 := by nlinarith
      have e4 := hξ q q.2
      show |genInv (fun x => (A + t n • h n) x) q| ≤ _
      rw [hfun]
      have hsplit : genInv (fun x => A x + t n * h n x) q =
          (genInv (fun x => A x + t n * h n x) q - ξ q + t n * h₀ (ξ q) / a q) + ξ q -
            t n * h₀ (ξ q) / a q := by ring
      rw [hsplit]
      have := abs_sub (genInv (fun x => A x + t n * h n x) q - ξ q + t n * h₀ (ξ q) / a q + ξ q)
        (t n * h₀ (ξ q) / a q)
      have := abs_add_le (genInv (fun x => A x + t n * h n x) q - ξ q + t n * h₀ (ξ q) / a q)
        (ξ q)
      linarith
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity) fun p => ?_) (half_lt_self hε)
  have hp := ha p p.2
  rw [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    hB, hA, genInvDeriv_apply ha₀ ha, smul_eq_mul, Real.norm_eq_abs]
  have e1 := hn p p.2
  have : (t n)⁻¹ * (genInv (fun x => A x + t n * h n x) p - ξ p) - -h₀ (ξ p) / a p =
      (t n)⁻¹ * (genInv (fun x => A x + t n * h n x) p - ξ p + t n * h₀ (ξ p) / a p) := by
    field_simp
    ring
  rw [this, abs_mul, abs_inv, abs_of_pos htn, inv_mul_le_iff₀ htn]
  exact e1

/-- **Lemma 3.10.24 (i), general form** (vdV&W (2023), pp. 532–533): Hadamard differentiability
(two-sided, linear derivative) under the hypotheses of `hadamardDirDiff_genInvLInf`, through
Fang and Santos (2019), Proposition 2.1 (`hadamardDirDiff_and_isLinearOn_iff`). -/
theorem hadamardDiff_genInvLInf {T : Set ℝ} {ξ a : ℝ → ℝ} {A : LInf ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p) :
    HadamardDiff (genInvLInf T) univ A (unifContAtSubmodule (ξ '' T)) (genInvDeriv T ξ a) :=
  (hadamardDirDiff_and_isLinearOn_iff (unifContAtSubmodule (ξ '' T))).1
    ⟨hadamardDirDiff_genInvLInf ha₀ ha hexp hsep, isLinearOn_genInvDeriv ha₀ ha _⟩

end InverseMap

section Pointwise

/-- A derivative gives the local expansion used by the inverse map. -/
theorem expansion_of_hasDerivAt {A : ℝ → ℝ} {a ξ p : ℝ} (hA : HasDerivAt A a ξ)
    (hAξ : A ξ = p) : ∀ η > 0, ∃ δ > 0, ∀ x, |x - ξ| < δ →
      |A x - p - a * (x - ξ)| ≤ η * |x - ξ| := by
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO.1 hA).def hη)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := hd (show dist x ξ < δ by rwa [Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hAξ] at this
  rwa [mul_comm a]

/-- **Uniform expansion from a continuous derivative** (the smoothness used in Lemma 3.10.24 (i),
p. 532): if `A` has derivative `f(x)` at every `x ∈ [l, u]` and `f` is continuous on `[l, u]`,
then `A(x) − A(y) − f(y)(x − y) = o(|x − y|)` uniformly in `y ∈ [l + ε, u − ε]`. -/
theorem uniform_expansion_of_hasDerivAt {A f : ℝ → ℝ} {l u ε : ℝ} (hε : 0 < ε)
    (hA : ∀ x ∈ Icc l u, HasDerivAt A (f x) x) (hf : ContinuousOn f (Icc l u)) :
    ∀ η > 0, ∃ δ > 0, ∀ y ∈ Icc (l + ε) (u - ε), ∀ x, |x - y| < δ →
      |A x - A y - f y * (x - y)| ≤ η * |x - y| := by
  intro η hη
  obtain ⟨δ', hδ', hd⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨min δ' ε, lt_min hδ' hε, fun y hy x hx => ?_⟩
  have hsub : Ioo (y - min δ' ε) (y + min δ' ε) ⊆ Icc l u := fun z hz => by
    have := min_le_right δ' ε
    exact ⟨by linarith [hz.1, hy.1], by linarith [hz.2, hy.2]⟩
  have hball : ∀ z ∈ Ioo (y - min δ' ε) (y + min δ' ε), dist z y < δ' := fun z hz => by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left δ' ε
    constructor <;> linarith [hz.1, hz.2]
  have hy' : y ∈ Ioo (y - min δ' ε) (y + min δ' ε) := ⟨by linarith [lt_min hδ' hε],
    by linarith [lt_min hδ' hε]⟩
  have hx' : x ∈ Ioo (y - min δ' ε) (y + min δ' ε) := by
    rw [abs_lt] at hx; exact ⟨by linarith, by linarith⟩
  have key := (convex_Ioo (y - min δ' ε) (y + min δ' ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => A z - f y * z) (f' := fun z => f z - f y) (C := η)
    (fun z hz => (((hA z (hsub hz)).sub ((hasDerivAt_id z).const_mul (f y))).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hd z (hsub hz) y (hsub hy') (hball z hz)).le) hy' hx'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |A x - A y - f y * (x - y)| = |A x - f y * x - (A y - f y * y)| := by ring_nf
    _ ≤ η * |x - y| := key

/-- The quantile `B ↦ B⁻(p)` as a map `ℓ^∞(ℝ) → ℝ`. -/
noncomputable def genInvAt (p : ℝ) (B : LInf ℝ) : ℝ := genInv B p

/-- Continuity of `α ↦ −α(ξ)/a`. -/
theorem continuous_neg_apply_div (ξ a : ℝ) (ha : 0 < a) :
    Continuous fun α : LInf ℝ => -α ξ / a :=
  Metric.continuous_iff.2 fun b ε hε => ⟨ε * a, by positivity, fun c hc => by
    rw [dist_eq_norm] at hc
    rw [Real.dist_eq, show -c ξ / a - -b ξ / a = -((c ξ - b ξ) / a) by ring, abs_neg,
      abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    have := abs_apply_sub_le c b ξ
    linarith⟩

/-- **Lemma 3.10.21** (vdV&W (2023), p. 531), directional form. -/
theorem hadamardDirDiff_genInvAt {A : LInf ℝ} {p ξ a : ℝ} (ha : 0 < a)
    (hA : HasDerivAt (fun x => A x) a ξ) (hAξ : A ξ = p)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p) :
    HadamardDirDiff (genInvAt p) univ A {α | ContinuousAt (fun x => α x) ξ}
      (fun α => -α ξ / a) := by
  have hexp := expansion_of_hasDerivAt hA hAξ
  have hexpT : ∀ η > 0, ∃ δ > 0, ∀ q ∈ ({p} : Set ℝ), ∀ x, |x - (fun _ => ξ) q| < δ →
      |A x - q - (fun _ => a) q * (x - (fun _ => ξ) q)| ≤ η * |x - (fun _ => ξ) q| :=
    fun η hη => by
      obtain ⟨δ, hδ, hd⟩ := hexp η hη
      exact ⟨δ, hδ, fun q hq x hx => by rw [mem_singleton_iff.1 hq]; exact hd x hx⟩
  have hsepT : ∀ ε > 0, ∃ c > 0, ∀ q ∈ ({p} : Set ℝ), ∀ x,
      x ≤ (fun _ => ξ) q - ε → A x + c ≤ q :=
    fun ε hε => by
      obtain ⟨c, hc, hd⟩ := hsep ε hε
      exact ⟨c, hc, fun q hq x => by rw [mem_singleton_iff.1 hq]; exact hd x⟩
  have hAp : genInvAt p A = ξ :=
    genInv_eq_of_uniform (T := {p}) (ξ := fun _ => ξ) (a := fun _ => a) ha (fun _ _ => le_rfl)
      hexpT hsepT rfl
  refine ⟨(continuous_neg_apply_div ξ a ha).continuousOn, fun t h h₀ hh₀ ht ht0 hh _ => ?_⟩
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |h n x - h₀ x| ≤ ε := fun ε hε =>
    (Metric.tendsto_nhds.1 hh ε hε).mono fun n hn x => by
      rw [dist_eq_norm] at hn
      exact (abs_apply_sub_le _ _ x).trans hn.le
  have hcont : ∀ η > 0, ∃ δ > 0, ∀ q ∈ ({p} : Set ℝ), ∀ x, |x - (fun _ => ξ) q| < δ →
      |h₀ x - h₀ ((fun _ => ξ) q)| ≤ η := fun η hη => by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hh₀ η hη
    exact ⟨δ, hδ, fun q _ x hx => by
      have := @hd x (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at this
      exact this.le⟩
  have key := eventually_abs_genInv_sub_le (T := {p}) (ξ := fun _ => ξ) (a := fun _ => a)
    (A := fun x => A x) (g := fun n => ⇑(h n)) ha (fun _ _ => le_rfl) hexpT hsepT ht ht0 hg
    (fun x => abs_apply_le_norm h₀ x) hcont
  refine Metric.tendsto_nhds.2 fun ε hε => (key (ε / 2) (by positivity)).mono fun n hn => ?_
  have htn := ht n
  have e1 := hn p rfl
  have hfun : (⇑(A + t n • h n) : ℝ → ℝ) = fun x => A x + t n * h n x :=
    funext fun x => linf_add_smul_apply A (h n) (t n) x
  rw [Real.dist_eq, smul_eq_mul, hAp, genInvAt, hfun]
  have : (t n)⁻¹ * (genInv (fun x => A x + t n * h n x) p - ξ) - -h₀ ξ / a =
      (t n)⁻¹ * (genInv (fun x => A x + t n * h n x) p - ξ + t n * h₀ ξ / a) := by
    field_simp
    ring
  rw [this, abs_mul, abs_inv, abs_of_pos htn, inv_mul_lt_iff₀ htn]
  linarith [mul_lt_mul_of_pos_left (half_lt_self hε) htn]

/-- **Lemma 3.10.21** (vdV&W (2023), p. 531) and the analytic part of **Example 3.10.22**
(p. 531): the quantile map `B ↦ B⁻(p) : ℓ^∞(ℝ) → ℝ` is Hadamard differentiable at `A`
tangentially to the functions continuous at `ξ`, with derivative `α ↦ −α(ξ)/a`, if `A` has
derivative `a > 0` at `ξ`, `A(ξ) = p`, and `A ≤ p − c` left of `ξ − ε` (left separation).
Dropped from the book: monotonicity of `A` (replaced by left separation;
`hadamardDiff_genInvAt_of_monotone` is the book's form) and the restriction of the domain to
nondecreasing functions in `D[a, b]`. -/
theorem hadamardDiff_genInvAt {A : LInf ℝ} {p ξ a : ℝ} (ha : 0 < a)
    (hA : HasDerivAt (fun x => A x) a ξ) (hAξ : A ξ = p)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p) :
    HadamardDiff (genInvAt p) univ A {α | ContinuousAt (fun x => α x) ξ}
      (fun α => -α ξ / a) := by
  have hset : {α : LInf ℝ | ContinuousAt (fun x => α x) ξ} = unifContAtSubmodule {ξ} := by
    ext α; exact mem_unifContAtSubmodule_singleton.symm
  rw [hset] at ⊢
  refine (hadamardDirDiff_and_isLinearOn_iff (unifContAtSubmodule {ξ})).1
    ⟨?_, fun x _ y _ => ?_, fun c x _ => ?_⟩
  · rw [← hset]; exact hadamardDirDiff_genInvAt ha hA hAξ hsep
  · simp only [FunLike.coe_add, Pi.add_apply]; ring
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- **Lemma 3.10.21 with the book's hypotheses** (p. 531): `A` nondecreasing, differentiable at
`ξ` with `A(ξ) = p` and `A'(ξ) > 0`. -/
theorem hadamardDiff_genInvAt_of_monotone {A : LInf ℝ} {p ξ a : ℝ} (ha : 0 < a)
    (hmono : Monotone fun x => A x) (hA : HasDerivAt (fun x => A x) a ξ) (hAξ : A ξ = p) :
    HadamardDiff (genInvAt p) univ A {α | ContinuousAt (fun x => α x) ξ}
      (fun α => -α ξ / a) := by
  refine hadamardDiff_genInvAt ha hA hAξ fun ε hε => ?_
  have hexp := expansion_of_hasDerivAt hA hAξ
  obtain ⟨c, hc, hd⟩ := genInvSep_of_monotone (T := {p}) (ξ := fun _ => ξ) (a := fun _ => a)
    (A := fun x => A x) ha (fun _ _ => le_rfl) (fun η hη => by
      obtain ⟨δ, hδ, hd⟩ := hexp η hη
      exact ⟨δ, hδ, fun q hq x hx => by rw [mem_singleton_iff.1 hq]; exact hd x hx⟩)
    hmono ε hε
  exact ⟨c, hc, fun x hx => hd p rfl x hx⟩

/-- **Lemma 3.10.24 (i)** (vdV&W (2023), p. 532) in the book's setting: monotone `A` with a
continuous positive derivative on a neighbourhood `[l − ε, u + ε]` of the quantiles. -/
theorem hadamardDiff_genInvLInf_of_deriv {T : Set ℝ} {ξ : ℝ → ℝ} {A : LInf ℝ} {f : ℝ → ℝ}
    {l u ε : ℝ} (hε : 0 < ε) (hmono : Monotone fun x => A x)
    (hA : ∀ x ∈ Icc (l - ε) (u + ε), HasDerivAt (fun x => A x) (f x) x)
    (hf : ContinuousOn f (Icc (l - ε) (u + ε))) (hfpos : ∀ x ∈ Icc (l - ε) (u + ε), 0 < f x)
    (hξ : ∀ p ∈ T, ξ p ∈ Icc l u) (hAξ : ∀ p ∈ T, A (ξ p) = p) :
    HadamardDiff (genInvLInf T) univ A (unifContAtSubmodule (ξ '' T))
      (genInvDeriv T ξ fun p => f (ξ p)) := by
  -- a positive lower bound for `f` on the compact interval
  obtain ⟨a₀, ha₀, hfa₀⟩ : ∃ a₀ > 0, ∀ x ∈ Icc (l - ε) (u + ε), a₀ ≤ f x := by
    rcases (Icc (l - ε) (u + ε)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
      exact ⟨f x₀, hfpos x₀ hx₀, fun x hx => hmin hx⟩
  have hsub : ∀ p ∈ T, ξ p ∈ Icc (l - ε + ε) (u + ε - ε) := fun p hp => by
    rw [sub_add_cancel, add_sub_cancel_right]; exact hξ p hp
  have hu := uniform_expansion_of_hasDerivAt hε hA hf
  have hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - f (ξ p) * (x - ξ p)| ≤ η * |x - ξ p| := fun η hη => by
    obtain ⟨δ, hδ, hd⟩ := hu η hη
    exact ⟨δ, hδ, fun p hp x hx => by
      have := hd (ξ p) (hsub p hp) x hx
      rwa [hAξ p hp] at this⟩
  have ha : ∀ p ∈ T, a₀ ≤ f (ξ p) := fun p hp => hfa₀ _ ⟨by linarith [(hξ p hp).1],
    by linarith [(hξ p hp).2]⟩
  exact hadamardDiff_genInvLInf ha₀ ha hexp (genInvSep_of_monotone ha₀ ha hexp hmono)

end Pointwise

section QuantileProcess

/-- The tangent set is closed in `ℓ^∞(ℝ)`. -/
theorem isClosed_unifContAtSubmodule (S : Set ℝ) :
    IsClosed (unifContAtSubmodule S : Set (LInf ℝ)) := by
  refine isClosed_of_closure_subset fun α hα η hη => ?_
  obtain ⟨β, hβ, hαβ⟩ := Metric.mem_closure_iff.1 hα (η / 3) (by positivity)
  have hβ' : ∀ η > 0, ∃ δ > 0, ∀ y ∈ S, ∀ x, |x - y| < δ → |β x - β y| ≤ η := hβ
  obtain ⟨δ, hδ, hd⟩ := hβ' (η / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy x hx => ?_⟩
  rw [dist_eq_norm] at hαβ
  have h1 := abs_apply_sub_le α β x
  have h2 := abs_apply_sub_le α β y
  have h3 := hd y hy x hx
  have : |α x - α y| ≤ |α x - β x| + |β x - β y| + |α y - β y| := by
    have e : α x - α y = (α x - β x) + (β x - β y) - (α y - β y) := by ring
    rw [e]
    have := abs_sub ((α x - β x) + (β x - β y)) (α y - β y)
    have := abs_add_le (α x - β x) (β x - β y)
    linarith
  linarith

/-- From tightness in the library's form and almost sure membership in a closed set `D₀`, the
compact-concentration hypothesis of `HadamardDiff.deltaMethod`. -/
theorem exists_isCompact_subset_measure_compl_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {L : Measure X} [IsProbabilityMeasure L] {D₀ : Set X}
    (hD₀ : IsClosed D₀)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, z ∈ D₀) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hK, hLK⟩ := htight η hη
  refine ⟨K ∩ D₀, hK.inter_right hD₀, inter_subset_right, ?_⟩
  have hD : L D₀ᶜ = 0 := ae_iff.1 hpath
  have hKc : L Kᶜ ≤ ENNReal.ofReal η := by
    rw [prob_compl_eq_one_sub hK.isClosed.measurableSet]
    rcases le_or_gt η 1 with h | h
    · rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal η + ENNReal.ofReal (1 - η) := by
            rw [← ENNReal.ofReal_add hη.le (by linarith)]; simp
        _ ≤ ENNReal.ofReal η + L K := add_le_add le_rfl hLK
    · exact tsub_le_self.trans (by rw [ENNReal.one_le_ofReal]; exact h.le)
  calc L (K ∩ D₀)ᶜ = L (Kᶜ ∪ D₀ᶜ) := by rw [compl_inter]
    _ ≤ L Kᶜ + L D₀ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal η := by rw [hD, add_zero]; exact hKc

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Example 3.10.25** (vdV&W (2023), p. 533) for a general estimator, as suggested in
Example 3.10.23 (p. 532): if `r_n(X_n − A) ⇝ L` in `ℓ^∞(ℝ)` for some `r_n → ∞`, with `L` tight
and almost all its paths equicontinuous at the quantiles `ξ(T)`, then
`r_n(X_n⁻ − A⁻) − φ'(r_n(X_n − A)) → 0` in outer probability and
`r_n(X_n⁻ − A⁻) ⇝ L ∘ φ'⁻¹` in `ℓ^∞(T)`, `φ'(α)(p) = −α(ξ_p)/a_p` (Theorem 3.10.4 through
`HadamardDiff.deltaMethod` and `hadamardDiff_genInvLInf`). -/
theorem weakConv_genInvLInf {T : Set ℝ} {ξ a : ℝ → ℝ} {A : LInf ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |A x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ p ∈ T, ∀ x, x ≤ ξ p - ε → A x + c ≤ p)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Ω n → LInf ℝ} {L : Measure (LInf ℝ)} [IsProbabilityMeasure L]
    (hconv : WeakConv μ (fun n ω => r n • (X n ω - A)) atTop L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, z ∈ unifContAtSubmodule (ξ '' T)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (genInvLInf T (X n ω) -
      genInvLInf T A) - genInvDeriv T ξ a (r n • (X n ω - A))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (genInvLInf T (X n ω) - genInvLInf T A)) atTop
      (L.map (genInvDeriv T ξ a)) :=
  (hadamardDiff_genInvLInf ha₀ ha hexp hsep).deltaMethod (continuous_genInvDeriv ha₀ ha) hr
    (fun _ _ => mem_univ _) hconv
    (exists_isCompact_subset_measure_compl_le (isClosed_unifContAtSubmodule _) htight hpath)

end QuantileProcess

section EmpiricalQuantile

open ProbabilityTheory

/-- The class `{1_{(−∞, t]} : t ∈ ℝ}` indexing the empirical distribution function. -/
noncomputable def iicIndicatorClass : Set (ℝ → ℝ) := range fun t : ℝ => (Iic t).indicator fun _ => (1 : ℝ)

/-- Half-line indicators are monotone with values in `[0, 1]`. -/
theorem iicIndicatorClass_subset : iicIndicatorClass ⊆ monotoneUnitClass := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Or.inr fun x y hxy => ?_, fun x => ?_⟩
  · dsimp only
    by_cases hy : y ∈ Iic t
    · rw [indicator_of_mem hy, indicator_of_mem (mem_Iic.2 (hxy.trans hy))]
    · rw [indicator_of_notMem hy]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases hx : x ∈ Iic t <;> simp [hx]

/-- Members of `iicIndicatorClass` are measurable. -/
theorem measurable_of_mem_iicIndicatorClass {f : ℝ → ℝ} (hf : f ∈ iicIndicatorClass) :
    Measurable f := by
  obtain ⟨t, rfl⟩ := hf
  exact measurable_const.indicator measurableSet_Iic

/-- The envelope `1` of `iicIndicatorClass`. -/
theorem abs_le_one_of_mem_iicIndicatorClass {f : ℝ → ℝ} (hf : f ∈ iicIndicatorClass) (z : ℝ) :
    |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z := by
  obtain ⟨t, rfl⟩ := hf
  by_cases hz : z ∈ Iic t <;> simp [hz]

/-- The half-line indicators `1_{(−∞, t]}` are `L₂`-Donsker under every law on `ℝ`
(Theorem 2.5.6, p. 194, through the bracketing bound for monotone functions). -/
theorem isDonskerL2_iicIndicatorClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsDonskerL2 P iicIndicatorClass :=
  isDonskerL2_of_l2Bracketing (fun _ hf => measurable_of_mem_iicIndicatorClass hf)
    (ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set iicIndicatorClass_subset))

/-- `1_{(−∞, t]}` as a member of `iicIndicatorClass`. -/
noncomputable def iicFn (t : ℝ) : iicIndicatorClass := ⟨_, t, rfl⟩

/-- The map `ℓ^∞(iicIndicatorClass) → ℓ^∞(ℝ)`, `z ↦ (t ↦ z(1_{(−∞, t]}))`. -/
noncomputable def iicEval (z : LInf iicIndicatorClass) : LInf ℝ :=
  linfOfFun fun t => z (iicFn t)

/-- `iicEval` evaluated at `t`. -/
theorem iicEval_apply (z : LInf iicIndicatorClass) (t : ℝ) : iicEval z t = z (iicFn t) :=
  linfOfFun_apply (M := ‖z‖) (fun _ => abs_apply_le_norm z _) t

/-- `iicEval` is `1`-Lipschitz, hence continuous. -/
theorem continuous_iicEval : Continuous iicEval :=
  Metric.continuous_iff.2 fun b ε hε => ⟨ε, hε, fun c hc => by
    rw [dist_eq_norm] at hc ⊢
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (norm_nonneg _) fun t => ?_) hc
    rw [FunLike.coe_sub, Pi.sub_apply, iicEval_apply, iicEval_apply, Real.norm_eq_abs]
    exact abs_apply_sub_le c b _⟩

/-- The distribution function of `P` as an element of `ℓ^∞(ℝ)`. -/
noncomputable def cdfLInf (P : Measure ℝ) : LInf ℝ := linfOfFun fun t => cdf P t

/-- `cdfLInf` evaluated at `t`. -/
theorem cdfLInf_apply (P : Measure ℝ) (t : ℝ) : cdfLInf P t = cdf P t :=
  linfOfFun_apply (M := 1) (fun s => abs_le.2 ⟨by linarith [cdf_nonneg P s], cdf_le_one P s⟩) t

/-- The empirical distribution function of `y₁, …, yₙ` as an element of `ℓ^∞(ℝ)`. -/
noncomputable def empCdfLInf {n : ℕ} (y : Fin n → ℝ) : LInf ℝ :=
  linfOfFun fun t => (n : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i)

/-- `empCdfLInf` evaluated at `t`. -/
theorem empCdfLInf_apply {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    empCdfLInf y t = (n : ℝ)⁻¹ * ∑ i, (Iic t).indicator (fun _ => (1 : ℝ)) (y i) := by
  refine linfOfFun_apply (M := (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ)) (fun s => ?_) t
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
  by_cases h : y i ∈ Iic s <;> simp [h]

/-- The empirical process indexed by half-lines is `√n (𝔽ₙ − F)`. -/
theorem iicEval_empProcLInf (P : Measure ℝ) [IsProbabilityMeasure P]
    (hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P)
    (hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z) {n : ℕ}
    (y : Fin n → ℝ) :
    iicEval (empProcLInf P hGi hG y) = Real.sqrt n • (empCdfLInf y - cdfLInf P) := by
  ext t
  rw [iicEval_apply, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, empCdfLInf_apply,
    cdfLInf_apply, smul_eq_mul]
  show empProc P ((Iic t).indicator fun _ => (1 : ℝ)) y = _
  rw [empProc, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    ← cdf_eq_real, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt n := ⟨_, rfl⟩
    rw [← hr] at hs hsq ⊢
    rw [← hsq]
    field_simp

end EmpiricalQuantile

section EmpiricalQuantileProcess

open ProbabilityTheory

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- `P(1_{(−∞,x]} − 1_{(−∞,y]})² = F(y) − F(x)` for `x ≤ y`. -/
theorem integral_sq_iic_sub_of_le {x y : ℝ} (hxy : x ≤ y) :
    ∫ z, ((Iic x).indicator (fun _ => (1 : ℝ)) z - (Iic y).indicator (fun _ => (1 : ℝ)) z) ^ 2
      ∂P = cdf P y - cdf P x := by
  have hpt : ∀ z, ((Iic x).indicator (fun _ => (1 : ℝ)) z -
      (Iic y).indicator (fun _ => (1 : ℝ)) z) ^ 2 =
      (Iic y).indicator (fun _ => (1 : ℝ)) z - (Iic x).indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hzx : z ≤ x
    · have hzy : z ≤ y := hzx.trans hxy
      simp [indicator, hzx, hzy]
    · by_cases hzy : z ≤ y <;> simp [indicator, hzx, hzy]
  simp_rw [hpt]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iic),
    integral_indicator_const _ measurableSet_Iic, integral_indicator_const _ measurableSet_Iic,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← cdf_eq_real, ← cdf_eq_real]

/-- `P(1_{(−∞,x]} − 1_{(−∞,y]})² = |F(x) − F(y)|`. -/
theorem integral_sq_iic_sub (x y : ℝ) :
    ∫ z, ((Iic x).indicator (fun _ => (1 : ℝ)) z - (Iic y).indicator (fun _ => (1 : ℝ)) z) ^ 2
      ∂P = |cdf P x - cdf P y| := by
  rcases le_total x y with h | h
  · rw [integral_sq_iic_sub_of_le P h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (monotone_cdf P h))]
  · have e : ∀ z, ((Iic x).indicator (fun _ => (1 : ℝ)) z -
        (Iic y).indicator (fun _ => (1 : ℝ)) z) ^ 2 =
        ((Iic y).indicator (fun _ => (1 : ℝ)) z - (Iic x).indicator (fun _ => (1 : ℝ)) z) ^ 2 :=
      fun z => by ring
    simp_rw [e]
    rw [integral_sq_iic_sub_of_le P h, abs_of_nonneg (sub_nonneg.2 (monotone_cdf P h))]

private lemma integral_sq_empProc_iic_diff_le
    (hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z)
    (n : ℕ) (x y : ℝ) :
    (∫ z : Fin n → ℝ, (empProc P (iicFn x : ℝ → ℝ) z - empProc P (iicFn y : ℝ → ℝ) z) ^ 2
      ∂(Measure.pi fun _ => P)) ≤ |cdf P x - cdf P y| := by
  set s := iicFn x
  set t := iicFn y
  set D : (Fin n → ℝ) → ℝ := fun y => empProc P (s : ℝ → ℝ) y - empProc P (t : ℝ → ℝ) y
    with hD
  have hsm : Measurable (s : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass s.2
  have htm : Measurable (t : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass t.2
  have hsi : Integrable (s : ℝ → ℝ) P :=
    (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG s s.2 z)
  have hti : Integrable (t : ℝ → ℝ) P :=
    (integrable_const (1 : ℝ)).mono' htm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG t t.2 z)
  have hDeq : D = fun y => empProc P (fun z => (s : ℝ → ℝ) z - (t : ℝ → ℝ) z) y := by
    funext y
    simp only [hD, empProc]
    rw [integral_sub hsi hti, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmem : MemLp (fun z => (s : ℝ → ℝ) z - (t : ℝ → ℝ) z) 2 P :=
    MemLp.of_bound (hsm.sub htm).aestronglyMeasurable 2 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hG s s.2 z, hG t t.2 z]))
  change (∫ z, D z ^ 2 ∂(Measure.pi fun _ => P)) ≤ _
  rw [hDeq]
  exact (integral_empProc_sq_le hmem n).trans_eq (integral_sq_iic_sub P x y)

private lemma integral_min_abs_le_second_moment {Y : Type*} [MeasurableSpace Y]
    {Pn : Measure Y} [IsProbabilityMeasure Pn] {D : Y → ℝ} {v c : ℝ} (hc : 0 < c)
    (hφm : Measurable fun y => min |D y| 1) (hDi2 : Integrable (fun y => D y ^ 2) Pn)
    (h2 : ∫ y, D y ^ 2 ∂Pn ≤ v) : ∫ y, min |D y| 1 ∂Pn ≤ v / (2 * c) + c / 2 := by
  have hφi : Integrable (fun y => min |D y| 1) Pn :=
    (integrable_const (1 : ℝ)).mono' hφm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _)
  have hpt : ∀ y, min |D y| 1 ≤ D y ^ 2 / (2 * c) + c / 2 := fun y => by
    refine (min_le_left _ _).trans ?_
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|D y| - c), sq_abs (D y), abs_nonneg (D y)]
  calc ∫ y, min |D y| 1 ∂Pn ≤ ∫ y, (D y ^ 2 / (2 * c) + c / 2) ∂Pn :=
        integral_mono hφi ((hDi2.div_const (2 * c)).add (integrable_const (c / 2))) hpt
    _ = (∫ y, D y ^ 2 ∂Pn) / (2 * c) + c / 2 := by
        rw [integral_add (hDi2.div_const (2 * c)) (integrable_const (c / 2)), integral_div,
          integral_const, probReal_univ, one_smul]
    _ ≤ v / (2 * c) + c / 2 := by gcongr

private lemma integral_min_abs_empProc_diff_le
    (hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P)
    (hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z)
    (n : ℕ) (x y c : ℝ) (hc : 0 < c) :
    (∫ z : Fin n → ℝ, min |empProc P (iicFn x : ℝ → ℝ) z - empProc P (iicFn y : ℝ → ℝ) z| 1
      ∂(Measure.pi fun _ => P)) ≤ |cdf P x - cdf P y| / (2 * c) + c / 2 := by
  set s := iicFn x
  set t := iicFn y
  set D : (Fin n → ℝ) → ℝ := fun y => empProc P (s : ℝ → ℝ) y - empProc P (t : ℝ → ℝ) y
    with hD
  have hsm : Measurable (s : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass s.2
  have htm : Measurable (t : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass t.2
  have hDm : Measurable D :=
    (measurable_empProc (P := P) hsm n).sub (measurable_empProc (P := P) htm n)
  have hφm : Measurable fun y => min |D y| 1 :=
    (continuous_abs.measurable.comp hDm).min measurable_const
  -- bounds
  set K : ℝ := 2 * ((Real.sqrt n)⁻¹ * ∑ _i : Fin n, (1 + ∫ z, (1 : ℝ) ∂P)) with hK
  have hDb : ∀ y, |D y| ≤ K := fun y => by
    have h1 := abs_empProc_le_envelope hGi (hG s s.2) y
    have h2 := abs_empProc_le_envelope hGi (hG t t.2) y
    calc |D y| ≤ |empProc P (s : ℝ → ℝ) y| + |empProc P (t : ℝ → ℝ) y| := abs_sub _ _
      _ ≤ K := by rw [hK]; linarith
  set Pn := Measure.pi fun _ : Fin n => P
  have hDi2 : Integrable (fun y => D y ^ 2) Pn :=
    (integrable_const (K ^ 2)).mono' (hDm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hDb y) 2)
  have h2 : ∫ y, D y ^ 2 ∂Pn ≤ |cdf P x - cdf P y| :=
    integral_sq_empProc_iic_diff_le P hG n x y
  exact integral_min_abs_le_second_moment hc hφm hDi2 h2

/-- The truncated `L₁` semimetric of the limit of the empirical process at two half-lines is
controlled by the distribution function: `ρ₀(1_{(−∞,x]}, 1_{(−∞,y]}) ≤ |F(x) − F(y)|/(2c) + c/2`
for every `c > 0`. -/
theorem truncDist_iicFn_le (hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P)
    (hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z)
    {ν : Measure (LInf iicIndicatorClass)}
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν)
    (x y c : ℝ) (hc : 0 < c) :
    truncDist ν (iicFn x) (iicFn y) ≤ |cdf P x - cdf P y| / (2 * c) + c / 2 := by
  set s := iicFn x
  set t := iicFn y
  let g : LInf iicIndicatorClass →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min |z s - z t| 1, continuous_min_abs_sub_one s t⟩ 1 (fun z w => by
      show dist (min |z s - z t| 1) (min |w s - w t| 1) ≤ 1
      rw [Real.dist_eq, abs_sub_le_iff]
      have := min_le_right |z s - z t| 1
      have := min_le_right |w s - w t| 1
      have := le_min (abs_nonneg (z s - z t)) zero_le_one
      have := le_min (abs_nonneg (w s - w t)) zero_le_one
      constructor <;> linarith)
  have hlim := hw g
  refine le_of_tendsto' hlim fun n => ?_
  -- the function of the sample
  set D : (Fin n → ℝ) → ℝ := fun y => empProc P (s : ℝ → ℝ) y - empProc P (t : ℝ → ℝ) y
    with hD
  have hsm : Measurable (s : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass s.2
  have htm : Measurable (t : ℝ → ℝ) := measurable_of_mem_iicIndicatorClass t.2
  have hDm : Measurable D :=
    (measurable_empProc (P := P) hsm n).sub (measurable_empProc (P := P) htm n)
  have hφm : Measurable fun y => min |D y| 1 :=
    (continuous_abs.measurable.comp hDm).min measurable_const
  have hsample : Measurable fun ω : ℕ → ℝ => fun i : Fin n => canonSample i ω :=
    measurable_pi_iff.2 fun i => measurable_canonSample _
  have hmap := map_sample_eq_pi (fun i => measurable_canonSample (𝒳 := ℝ) i)
    (iIndepFun_canonSample P) (map_canonSample P) n
  have hgeq : (fun ω => g (empProcLInf P hGi hG (fun i : Fin n => canonSample i ω))) =
      fun ω => min |D (fun i : Fin n => canonSample i ω)| 1 := rfl
  rw [hgeq, outerExp_eq_integral (T := fun ω => min |D (fun i : Fin n => canonSample i ω)| 1)
    ⟨1, fun ω => by
      rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _⟩
    (hφm.comp hsample), ← integral_map hsample.aemeasurable hφm.aestronglyMeasurable, hmap]
  exact integral_min_abs_empProc_diff_le P hGi hG n x y c hc

end EmpiricalQuantileProcess

section EmpiricalQuantileProcess2

open ProbabilityTheory

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **Continuity of the sample paths of the limit** (asserted without proof in Examples 3.10.22
and 3.10.25, vdV&W (2023), pp. 531–533): if `F` is equicontinuous at the points of `S`, almost
every path `t ↦ z(1_{(−∞, t]})` of a tight limit `ν` of the empirical process is equicontinuous
at the points of `S`. -/
theorem ae_iicEval_mem_unifContAtSubmodule (hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P)
    (hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z)
    {ν : Measure (LInf iicIndicatorClass)} [IsProbabilityMeasure ν]
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf iicIndicatorClass), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P hGi hG (fun i : Fin n => canonSample i ω)) atTop ν)
    {S : Set ℝ} (hF : ∀ η > 0, ∃ δ > 0, ∀ y ∈ S, ∀ x, |x - y| < δ → |cdf P x - cdf P y| ≤ η) :
    ∀ᵐ z ∂ν, iicEval z ∈ unifContAtSubmodule S := by
  filter_upwards [(totallyBounded_and_ae_uniformContinuous_truncDist htight).2] with z hz
  intro η hη
  let _ := truncPseudoMetric ν
  obtain ⟨δ', hδ', hd⟩ := Metric.uniformContinuous_iff.1 hz η hη
  obtain ⟨δ, hδ, hFd⟩ := hF (δ' ^ 2 / 4) (by positivity)
  refine ⟨δ, hδ, fun y hy x hx => ?_⟩
  rw [iicEval_apply, iicEval_apply]
  have hT := truncDist_iicFn_le P hGi hG hw x y (δ' / 2) (by positivity)
  have hdist : dist (iicFn x) (iicFn y) < δ' := by
    show truncDist ν (iicFn x) (iicFn y) < δ'
    have := hFd y hy x hx
    have e : δ' ^ 2 / 4 / (2 * (δ' / 2)) = δ' / 4 := by field_simp
    calc _ ≤ |cdf P x - cdf P y| / (2 * (δ' / 2)) + δ' / 2 / 2 := hT
      _ ≤ δ' ^ 2 / 4 / (2 * (δ' / 2)) + δ' / 2 / 2 := by gcongr
      _ < δ' := by rw [e]; linarith
  have := hd hdist
  rw [Real.dist_eq] at this
  exact this.le

/-- `iicIndicatorClass` is nonempty. -/
instance : Nonempty iicIndicatorClass := ⟨iicFn 0⟩

/-- **Example 3.10.25** (empirical quantile process, vdV&W (2023), p. 533) and, with `T = {p}`,
**Example 3.10.22** (pp. 531–532): for i.i.d. observations from `P` with distribution function
`F`, `√n(𝔽ₙ⁻ − F⁻) ⇝ −𝔾(ξ_p)/a_p` in `ℓ^∞(T)`, where `𝔾 = ν ∘ iicEval⁻¹` is the limit of
`√n(𝔽ₙ − F)` and `ν`, the limit of the empirical process indexed by half-lines, has the stated
centered Gaussian marginals (the book's `G ∘ F` for a Brownian bridge `G`). Hypotheses:
`F(x) = p + a_p(x − ξ_p) + o(|x − ξ_p|)` uniformly in `p ∈ T` and `a_p ≥ a₀ > 0` (the book: `F`
with continuous positive derivative on `[F⁻¹(p) − ε, F⁻¹(q) + ε]`); boundedness of `ξ` and of
`a_p` from above follow (`exists_abs_le_of_sep`, and `a_p ≤ 2/δ + 1` from the expansion).
The continuity of the limit's paths at the quantiles is proved
(`ae_iicEval_mem_unifContAtSubmodule`), not assumed. -/
theorem weakConv_empiricalQuantileProcess {T : Set ℝ} {ξ a : ℝ → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ p ∈ T, a₀ ≤ a p)
    (hexp : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |cdf P x - p - a p * (x - ξ p)| ≤ η * |x - ξ p|) :
    ∃ ν : Measure (LInf iicIndicatorClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf iicIndicatorClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (integrable_const 1)
        (fun _ hf z => abs_le_one_of_mem_iicIndicatorClass hf z)
        (fun i : Fin n => canonSample i ω)) atTop ν ∧
      (∀ k (φ : Fin k → iicIndicatorClass) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec φ z) ∂ν = ∫ v, g v ∂(multivariateGaussian 0
          (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : ℝ → ℝ)))) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n •
        (genInvLInf T (empCdfLInf (fun i : Fin n => canonSample i ω)) -
          genInvLInf T (cdfLInf P))) atTop ((ν.map iicEval).map (genInvDeriv T ξ a)) := by
  have hGi : Integrable (fun _ : ℝ => (1 : ℝ)) P := integrable_const 1
  have hG : ∀ f ∈ iicIndicatorClass, ∀ z, |f z| ≤ (fun _ : ℝ => (1 : ℝ)) z :=
    fun _ hf z => abs_le_one_of_mem_iicIndicatorClass hf z
  obtain ⟨ν, hν, htight, hw, hmarg⟩ := (isDonskerL2_iicIndicatorClass P).exists_weakConv
    (fun _ hf => measurable_of_mem_iicIndicatorClass hf) hGi hG
  refine ⟨ν, hν, htight, hw, hmarg, ?_⟩
  have hexpA : ∀ η > 0, ∃ δ > 0, ∀ p ∈ T, ∀ x, |x - ξ p| < δ →
      |cdfLInf P x - p - a p * (x - ξ p)| ≤ η * |x - ξ p| := by
    simpa only [cdfLInf_apply] using hexp
  have hmono : Monotone fun x => cdfLInf P x := fun x y hxy => by
    simp only [cdfLInf_apply]; exact monotone_cdf P hxy
  have hsep := genInvSep_of_monotone ha₀ ha hexpA hmono
  -- the limit in `ℓ^∞(ℝ)`
  have hL : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n •
      (empCdfLInf (fun i : Fin n => canonSample i ω) - cdfLInf P)) atTop (ν.map iicEval) := by
    have h1 := hw.map continuous_iicEval
    simp only [iicEval_empProcLInf] at h1
    exact h1
  have htight' : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ℝ), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν.map iicEval K := fun ε hε => by
    obtain ⟨K, hK, hνK⟩ := htight ε hε
    refine ⟨iicEval '' K, hK.image continuous_iicEval, ?_⟩
    rw [Measure.map_apply continuous_iicEval.measurable
      (hK.image continuous_iicEval).isClosed.measurableSet]
    exact hνK.trans (measure_mono (subset_preimage_image _ _))
  -- equicontinuity of the distribution function at the quantiles
  have hF : ∀ η > 0, ∃ δ > 0, ∀ y ∈ ξ '' T, ∀ x, |x - y| < δ → |cdf P x - cdf P y| ≤ η := by
    intro η hη
    obtain ⟨δ₁, hδ₁, hd⟩ := hexp 1 one_pos
    set a₁ := 2 / δ₁ + 1 with ha₁def
    have ha₁0 : 0 ≤ a₁ := by positivity
    refine ⟨min δ₁ (η / (a₁ + 1)), lt_min hδ₁ (by positivity), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ x hx
    have hx1 : |x - ξ p| < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x - ξ p| ≤ η / (a₁ + 1) := hx.le.trans (min_le_right _ _)
    have hfix : cdf P (ξ p) = p := by
      have := hd p hp (ξ p) (by simpa using hδ₁)
      simp only [sub_self, mul_zero, abs_zero, sub_zero] at this
      linarith [abs_nonpos_iff.1 this]
    have h1 := hd p hp x hx1
    -- the slopes are bounded above: `a_p ≤ 2/δ₁ + 1`
    have hap : |a p| ≤ a₁ := by
      have hpos : 0 < a p := lt_of_lt_of_le ha₀ (ha p hp)
      rw [abs_of_pos hpos]
      have h2 := hd p hp (ξ p + δ₁ / 2) (by
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
      rw [add_sub_cancel_left, abs_of_pos (by positivity : (0 : ℝ) < δ₁ / 2)] at h2
      have h3 := (abs_le.1 h2).1
      have hF1 : cdf P (ξ p + δ₁ / 2) - p ≤ 1 := by
        have e1 := cdf_le_one P (ξ p + δ₁ / 2)
        have e2 := cdf_nonneg P (ξ p)
        rw [hfix] at e2
        linarith
      have h4 : a p * δ₁ ≤ 2 + δ₁ := by linarith
      rw [ha₁def, div_add_one hδ₁.ne', le_div_iff₀ hδ₁]
      linarith
    rw [hfix]
    calc |cdf P x - p| = |(cdf P x - p - a p * (x - ξ p)) + a p * (x - ξ p)| := by ring_nf
      _ ≤ |cdf P x - p - a p * (x - ξ p)| + |a p * (x - ξ p)| := abs_add_le _ _
      _ ≤ 1 * |x - ξ p| + a₁ * |x - ξ p| := by
          rw [abs_mul]; gcongr
      _ = (a₁ + 1) * |x - ξ p| := by ring
      _ ≤ (a₁ + 1) * (η / (a₁ + 1)) := by gcongr
      _ = η := by field_simp
  have hpath : ∀ᵐ z ∂(ν.map iicEval), z ∈ unifContAtSubmodule (ξ '' T) :=
    (ae_map_iff continuous_iicEval.aemeasurable
      (isClosed_unifContAtSubmodule _).measurableSet).2
      (ae_iicEval_mem_unifContAtSubmodule P hGi hG htight hw hF)
  exact (weakConv_genInvLInf (A := cdfLInf P) ha₀ ha hexpA hsep
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hL htight' hpath).2

end EmpiricalQuantileProcess2

section Directional

/-- The directional derivative `e ↦ −(ℓ e⁺ − r e⁻)`, `e⁺ = max(e, 0)`, `e⁻ = max(−e, 0)`, of the
quantile at a point with one-sided inverse slopes `ℓ` (left) and `r` (right). -/
def quantileDirDeriv (ℓ r e : ℝ) : ℝ := -(ℓ * max e 0 + r * min e 0)

variable {A : ℝ → ℝ} {p ξ ℓ r : ℝ} {g : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {e : ℝ}

/-- Upper bound for the directional analysis. -/
theorem eventually_genInv_le_dir (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hR1 : ∀ κ, κ * r < 1 → ∀ᶠ x in 𝓝[>] ξ, p + κ * (x - ξ) ≤ A x)
    (hL2 : ∀ κ, 1 < κ * ℓ → ∀ᶠ x in 𝓝[<] ξ, p + κ * (x - ξ) ≤ A x)
    (hsepL : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hloc : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, |x - ξ| < δ → |g n x - e| ≤ η)
    {M : ℝ} (hbd : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ M) :
    ∀ η > 0, ∀ᶠ n in atTop,
      genInv (fun x => A x + t n * g n x) p ≤ ξ + t n * (quantileDirDeriv ℓ r e + η) := by
  intro η hη
  set d := quantileDirDeriv ℓ r e with hd
  -- bounded below
  obtain ⟨c, hc, hcs⟩ := hsepL 1 one_pos
  have hM : ∀ᶠ n in atTop, t n * M < c :=
    (ht0.mul_const M).eventually (gt_mem_nhds (by simpa using hc))
  have hbb : ∀ᶠ n in atTop, BddBelow {x | p ≤ A x + t n * g n x} := by
    filter_upwards [hM, hbd] with n hn hb
    refine genInv_bddBelow_of_lt (m := ξ - 1) fun x hx => ?_
    have h1 := hcs x hx.le
    have h2 : t n * g n x ≤ t n * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x)) (ht n).le
    linarith
  -- a point where `B ≥ p`
  suffices hpt : ∃ k ≤ d + η, ∀ᶠ n in atTop, p ≤ A (ξ + t n * k) + t n * g n (ξ + t n * k) by
    obtain ⟨k, hk, hev⟩ := hpt
    filter_upwards [hev, hbb] with n hn hb
    exact (genInv_le hb hn).trans (by
      have := mul_le_mul_of_nonneg_left hk (ht n).le
      linarith)
  by_cases hpos : 0 < d + η
  · -- a point to the right of `ξ`
    have her : -e * r < d + η := by
      rcases le_or_gt 0 e with he | he
      · have : -e * r ≤ 0 := by nlinarith
        linarith
      · have : d = -e * r := by
          rw [hd, quantileDirDeriv, max_eq_right he.le, min_eq_left he.le]; ring
        linarith
    set η' := (d + η + e * r) / (2 * (r + 1)) with hη'
    have hη'pos : 0 < η' := by rw [hη']; apply div_pos <;> linarith
    have hη'r : (-e + η') * r < d + η := by
      have : η' * r ≤ (d + η + e * r) / 2 := by
        rw [hη', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    set κ := (-e + η') / (d + η) with hκ
    have hκr : κ * r < 1 := by
      rw [hκ, div_mul_eq_mul_div, div_lt_one hpos]; exact hη'r
    obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hR1 κ hκr)
    obtain ⟨δ, hδ, hev⟩ := hloc η' hη'pos
    refine ⟨d + η, le_rfl, ?_⟩
    have hsmall : ∀ᶠ n in atTop, t n * (d + η) < min (u - ξ) δ :=
      (ht0.mul_const (d + η)).eventually (gt_mem_nhds (by
        rw [zero_mul]; exact lt_min (by linarith [mem_Ioi.1 hu]) hδ))
    filter_upwards [hsmall, hev] with n hn hg
    have htn := ht n
    have hx1 : ξ + t n * (d + η) ∈ Ioo ξ u := ⟨by nlinarith, by
      linarith [min_le_left (u - ξ) δ]⟩
    have hA := hus hx1
    have habs : |ξ + t n * (d + η) - ξ| < δ := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      exact lt_of_lt_of_le hn (min_le_right _ _)
    have hg' := (abs_le.1 (hg _ habs)).1
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at hA
    have e1 : κ * (t n * (d + η)) = t n * (-e + η') := by
      have := hpos.ne'
      rw [hκ]; field_simp
    have e2 : t n * (e - η') ≤ t n * g n (ξ + t n * (d + η)) :=
      mul_le_mul_of_nonneg_left (by linarith) htn.le
    nlinarith
  · -- a point to the left of `ξ`
    have he : 0 < e := by
      by_contra hne
      replace hne := not_lt.1 hne
      have : d = -(r * e) := by
        rw [hd, quantileDirDeriv, max_eq_right hne, min_eq_left hne]; ring
      have : 0 ≤ d := by rw [this]; nlinarith
      linarith
    have hdℓ : d = -(ℓ * e) := by
      rw [hd, quantileDirDeriv, max_eq_left he.le, min_eq_right he.le]; ring
    have hℓe : η ≤ ℓ * e := by linarith
    set η' := η / (4 * (ℓ + 1)) with hη'
    have hη'pos : 0 < η' := by positivity
    have hη'ℓ : η' * ℓ < η / 2 := by
      rw [hη', div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hden : 0 < ℓ * e - η / 2 := by linarith
    set κ := (e - η') / (ℓ * e - η / 2) with hκ
    have hκℓ : 1 < κ * ℓ := by
      rw [hκ, div_mul_eq_mul_div, one_lt_div hden]; nlinarith
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hL2 κ hκℓ)
    obtain ⟨δ, hδ, hev⟩ := hloc η' hη'pos
    refine ⟨d + η / 2, by linarith, ?_⟩
    have hsmall : ∀ᶠ n in atTop, t n * (ℓ * e - η / 2) < min (ξ - l) δ :=
      (ht0.mul_const _).eventually (gt_mem_nhds (by
        rw [zero_mul]; exact lt_min (by linarith [mem_Iio.1 hl]) hδ))
    filter_upwards [hsmall, hev] with n hn hg
    have htn := ht n
    have hk : d + η / 2 = -(ℓ * e - η / 2) := by rw [hdℓ]; ring
    rw [hk]
    have hpos' : 0 < t n * (ℓ * e - η / 2) := by positivity
    have hx1 : ξ + t n * -(ℓ * e - η / 2) ∈ Ioo l ξ := ⟨by
      nlinarith [min_le_left (ξ - l) δ], by nlinarith⟩
    have hA := hls hx1
    have habs : |ξ + t n * -(ℓ * e - η / 2) - ξ| < δ := by
      rw [add_sub_cancel_left, mul_neg, abs_neg, abs_of_pos hpos']
      exact lt_of_lt_of_le hn (min_le_right _ _)
    have hg' := (abs_le.1 (hg _ habs)).1
    simp only [Set.mem_ofPred_eq, add_sub_cancel_left] at hA
    have e1 : κ * (t n * -(ℓ * e - η / 2)) = -(t n * (e - η')) := by
      have hk : κ * (ℓ * e - η / 2) = e - η' := by
        rw [hκ]; exact div_mul_cancel₀ _ hden.ne'
      calc κ * (t n * -(ℓ * e - η / 2)) = -(t n * (κ * (ℓ * e - η / 2))) := by ring
        _ = _ := by rw [hk]
    have e2 : t n * (e - η') ≤ t n * g n (ξ + t n * -(ℓ * e - η / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) htn.le
    nlinarith

/-- Lower bound for the directional analysis. -/
theorem eventually_le_genInv_dir (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hL1 : ∀ κ, κ * ℓ < 1 → ∀ᶠ x in 𝓝[<] ξ, A x ≤ p + κ * (x - ξ))
    (hR2 : ∀ κ, 1 < κ * r → ∀ᶠ x in 𝓝[≥] ξ, A x ≤ p + κ * (x - ξ))
    (hR1 : ∀ κ, κ * r < 1 → ∀ᶠ x in 𝓝[>] ξ, p + κ * (x - ξ) ≤ A x)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hloc : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, |x - ξ| < δ → |g n x - e| ≤ η)
    {M : ℝ} (hbd : ∀ᶠ n in atTop, ∀ x, |g n x| ≤ M) :
    ∀ η > 0, ∀ᶠ n in atTop,
      ξ + t n * (quantileDirDeriv ℓ r e - η) ≤ genInv (fun x => A x + t n * g n x) p := by
  intro η hη
  set d := quantileDirDeriv ℓ r e with hd
  -- separation at a scale `ε`
  have hsepn : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, x ≤ ξ - ε → A x + t n * g n x < p :=
    fun ε hε => by
      obtain ⟨c, hc, hcs⟩ := hsep ε hε
      have hM : ∀ᶠ n in atTop, t n * M < c :=
        (ht0.mul_const M).eventually (gt_mem_nhds (by simpa using hc))
      filter_upwards [hM, hbd] with n hn hb x hx
      have hb' : |t n * g n x| ≤ t n * M := by
        rw [abs_mul, abs_of_pos (ht n)]; exact mul_le_mul_of_nonneg_left (hb x) (ht n).le
      linarith [hcs x hx, (abs_le.1 hb').2]
  -- a point to the right of `ξ` where `B ≥ p`, from `hR1`
  obtain ⟨y, hy⟩ : ∃ y, ∀ᶠ n in atTop, p ≤ A y + t n * g n y := by
    have hκ : 1 / (r + 1) * r < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
    obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hR1 _ hκ)
    have hu' : ξ < u := hu
    have hyI : (ξ + u) / 2 ∈ Ioo ξ u := ⟨by linarith, by linarith⟩
    have hA := hus hyI
    simp only [Set.mem_ofPred_eq] at hA
    have hpos : 0 < 1 / (r + 1) * ((ξ + u) / 2 - ξ) :=
      mul_pos (by positivity) (by linarith)
    refine ⟨(ξ + u) / 2, ?_⟩
    have hM : ∀ᶠ n in atTop, t n * M < 1 / (r + 1) * ((ξ + u) / 2 - ξ) :=
      (ht0.mul_const M).eventually (gt_mem_nhds (by simpa using hpos))
    filter_upwards [hM, hbd] with n hn hb
    have hb' : |t n * g n ((ξ + u) / 2)| ≤ t n * M := by
      rw [abs_mul, abs_of_pos (ht n)]
      exact mul_le_mul_of_nonneg_left (hb _) (ht n).le
    linarith [(abs_le.1 hb').1]
  -- it suffices to show `B < p` on a left neighbourhood `(ξ - δ, m)` with `m ≤ ξ + t(d - η)`
  suffices hloc' : ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ξ - δ < x → x < ξ + t n * (d - η) →
      A x + t n * g n x < p by
    obtain ⟨δ, hδ, hev⟩ := hloc'
    filter_upwards [hev, hsepn (δ / 2) (by positivity), hy] with n hn hl hrt
    refine le_genInv ⟨_, hrt⟩ fun x hx => ?_
    rcases le_or_gt x (ξ - δ / 2) with h | h
    · exact hl x h
    · exact hn x (by linarith) hx
  rcases le_or_gt 0 e with he | he
  · -- `e ≥ 0`: the bound lies to the left of `ξ`
    have hdℓ : d = -(ℓ * e) := by
      rw [hd, quantileDirDeriv, max_eq_left he, min_eq_right he]; ring
    set η' := η / (2 * (ℓ + 1)) with hη'
    have hη'pos : 0 < η' := by positivity
    have hη'ℓ : η' * ℓ < η := by
      rw [hη', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have hden : 0 < η + ℓ * e := by nlinarith
    set κ := (e + η') / (η + ℓ * e) with hκ
    have hκℓ : κ * ℓ < 1 := by
      rw [hκ, div_mul_eq_mul_div, div_lt_one hden]; nlinarith
    have hκ0 : 0 < κ := div_pos (by linarith) hden
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hL1 κ hκℓ)
    obtain ⟨δ, hδ, hev⟩ := hloc η' hη'pos
    refine ⟨min (ξ - l) δ, lt_min (by linarith [mem_Iio.1 hl]) hδ, ?_⟩
    filter_upwards [hev] with n hg x hx1 hx2
    have htn := ht n
    have hxξ : x < ξ := by rw [hdℓ] at hx2; nlinarith
    have hA := hls ⟨by linarith [min_le_left (ξ - l) δ], hxξ⟩
    simp only [Set.mem_ofPred_eq] at hA
    have habs : |x - ξ| < δ := by
      rw [abs_lt]; constructor <;> linarith [min_le_right (ξ - l) δ]
    have hg' := (abs_le.1 (hg x habs)).2
    have e2 : t n * g n x ≤ t n * (e + η') := mul_le_mul_of_nonneg_left (by linarith) htn.le
    have e3 : κ * (t n * (η + ℓ * e)) = t n * (e + η') := by
      have := hden.ne'
      rw [hκ]; field_simp
    have e4 : t n * (η + ℓ * e) < ξ - x := by rw [hdℓ] at hx2; linarith
    nlinarith
  · -- `e < 0`
    have hdr : d = -(r * e) := by
      rw [hd, quantileDirDeriv, max_eq_right he.le, min_eq_left he.le]; ring
    obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (hL1 0 (by rw [zero_mul]; exact one_pos))
    by_cases hpos : 0 < -(r * e) - η
    · -- the bound lies to the right of `ξ`
      have hrpos : 0 < r := by
        by_contra h0; replace h0 := not_lt.1 h0
        have : r = 0 := le_antisymm h0 hr
        rw [this] at hpos; linarith
      set η' := min (-e / 2) (η / (2 * (r + 1))) with hη'
      have hη'pos : 0 < η' := lt_min (by linarith) (by positivity)
      have hη'e : η' < -e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hη'r : η' * r < η := by
        have h1 : η' ≤ η / (2 * (r + 1)) := min_le_right _ _
        have h2 : η / (2 * (r + 1)) * r < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        nlinarith
      set κ := (-e - η') / (-(r * e) - η) with hκ
      have hκr : 1 < κ * r := by
        rw [hκ, div_mul_eq_mul_div, one_lt_div hpos]; nlinarith
      have hκ0 : 0 < κ := div_pos (by linarith) hpos
      obtain ⟨u, hu, hus⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hR2 κ hκr)
      obtain ⟨δ, hδ, hev⟩ := hloc η' hη'pos
      have hsmall : ∀ᶠ n in atTop, t n * (-(r * e) - η) < min (u - ξ) δ :=
        (ht0.mul_const _).eventually (gt_mem_nhds (by
          rw [zero_mul]; exact lt_min (by linarith [mem_Ioi.1 hu]) hδ))
      refine ⟨min (ξ - l) δ, lt_min (by linarith [mem_Iio.1 hl]) hδ, ?_⟩
      filter_upwards [hev, hsmall] with n hg hn x hx1 hx2
      have htn := ht n
      rw [hdr] at hx2
      have habs : |x - ξ| < δ := by
        rw [abs_lt]; constructor
        · linarith [min_le_right (ξ - l) δ]
        · linarith [min_le_right (u - ξ) δ]
      have hg' := (abs_le.1 (hg x habs)).2
      have e2 : t n * g n x ≤ t n * (e + η') := mul_le_mul_of_nonneg_left (by linarith) htn.le
      rcases lt_or_ge x ξ with hxξ | hxξ
      · have hA := hls ⟨by linarith [min_le_left (ξ - l) δ], hxξ⟩
        simp only [Set.mem_ofPred_eq, zero_mul, add_zero] at hA
        nlinarith
      · have hA := hus ⟨hxξ, by linarith [min_le_left (u - ξ) δ]⟩
        simp only [Set.mem_ofPred_eq] at hA
        have e3 : κ * (t n * (-(r * e) - η)) = t n * (-e - η') := by
          have hk : κ * (-(r * e) - η) = -e - η' := by
            rw [hκ]; exact div_mul_cancel₀ _ hpos.ne'
          calc κ * (t n * (-(r * e) - η)) = t n * (κ * (-(r * e) - η)) := by ring
            _ = _ := by rw [hk]
        have e4 : κ * (x - ξ) < κ * (t n * (-(r * e) - η)) :=
          mul_lt_mul_of_pos_left (by linarith) hκ0
        nlinarith
    · -- the bound lies weakly to the left of `ξ`
      replace hpos := not_lt.1 hpos
      obtain ⟨δ, hδ, hev⟩ := hloc (-e / 2) (by linarith)
      refine ⟨min (ξ - l) δ, lt_min (by linarith [mem_Iio.1 hl]) hδ, ?_⟩
      filter_upwards [hev] with n hg x hx1 hx2
      have htn := ht n
      rw [hdr] at hx2
      have hxξ : x < ξ := by nlinarith
      have hA := hls ⟨by linarith [min_le_left (ξ - l) δ], hxξ⟩
      simp only [Set.mem_ofPred_eq, zero_mul, add_zero] at hA
      have habs : |x - ξ| < δ := by
        rw [abs_lt]; constructor <;> linarith [min_le_right (ξ - l) δ]
      have hg' := (abs_le.1 (hg x habs)).2
      have e2 : t n * g n x ≤ t n * (e / 2) := mul_le_mul_of_nonneg_left (by linarith) htn.le
      nlinarith

end Directional

section Directional2

/-- Continuity of the directional derivative. -/
theorem continuous_quantileDirDeriv (ℓ r : ℝ) : Continuous (quantileDirDeriv ℓ r) := by
  unfold quantileDirDeriv
  exact ((continuous_const.mul (continuous_id.max continuous_const)).add
    (continuous_const.mul (continuous_id.min continuous_const))).neg

/-- **Directional extension of Lemma 3.10.21** (vdV&W (2023), p. 531; not in the book): if `A`
has left inverse slope `ℓ ≥ 0` and right inverse slope `r ≥ 0` at `ξ`, in the following sense
(with the convention `1/0 = ∞`, so that `κ ℓ < 1` holds for every `κ` when `ℓ = 0`):
* `hL1`: for every `κ < 1/ℓ`, `A(x) ≤ p + κ(x − ξ)` for `x < ξ` near `ξ`;
* `hL2`: for every `κ > 1/ℓ`, `A(x) ≥ p + κ(x − ξ)` for `x < ξ` near `ξ`;
* `hR1`: for every `κ < 1/r`, `A(x) ≥ p + κ(x − ξ)` for `x > ξ` near `ξ`;
* `hR2`: for every `κ > 1/r`, `A(x) ≤ p + κ(x − ξ)` for `x ≥ ξ` near `ξ` (including `x = ξ`);
and `A ≤ p − c` left of `ξ − ε` (left separation). Then `B ↦ B⁻(p)` is Hadamard directionally
differentiable at `A` tangentially to the functions continuous at `ξ`, with the nonlinear
derivative `α ↦ −(ℓ α(ξ)⁺ − r α(ξ)⁻)`, where `α⁺ = max(α, 0)` and `α⁻ = max(−α, 0)`. A slope
`0` allows a jump of `A` at `ξ`; for instance `ℓ = r = 0` when `A(ξ−) < p < A(ξ+)`, where the
derivative is `0`. -/
theorem hadamardDirDiff_genInvAt_of_slopes {A : LInf ℝ} {p ξ ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hL1 : ∀ κ, κ * ℓ < 1 → ∀ᶠ x in 𝓝[<] ξ, A x ≤ p + κ * (x - ξ))
    (hL2 : ∀ κ, 1 < κ * ℓ → ∀ᶠ x in 𝓝[<] ξ, p + κ * (x - ξ) ≤ A x)
    (hR1 : ∀ κ, κ * r < 1 → ∀ᶠ x in 𝓝[>] ξ, p + κ * (x - ξ) ≤ A x)
    (hR2 : ∀ κ, 1 < κ * r → ∀ᶠ x in 𝓝[≥] ξ, A x ≤ p + κ * (x - ξ))
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p) :
    HadamardDirDiff (genInvAt p) univ A {α | ContinuousAt (fun x => α x) ξ}
      (fun α => quantileDirDeriv ℓ r (α ξ)) := by
  -- the value at `A`
  have hAξ : genInvAt p A = ξ := by
    set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with htdef
    have ht : ∀ n, 0 < t n := fun n => by positivity
    have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hloc : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, |x - ξ| < δ →
        |(fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) n x - 0| ≤ η :=
      fun η hη => ⟨1, one_pos, Eventually.of_forall fun n x _ => by simpa using hη.le⟩
    have hbd : ∀ᶠ n in atTop, ∀ x, |(fun (_ : ℕ) (_ : ℝ) => (0 : ℝ)) n x| ≤ 0 :=
      Eventually.of_forall fun n x => by simp
    have hq0 : quantileDirDeriv ℓ r 0 = 0 := by simp [quantileDirDeriv]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_)
      (le_of_forall_pos_le_add fun η hη => ?_)
    · obtain ⟨n, hn⟩ := (eventually_genInv_le_dir hℓ hr hR1 hL2 hsep ht ht0 hloc hbd η hη).exists
      simp only [mul_zero, add_zero, hq0, zero_add] at hn
      have : t n * η ≤ η := by
        have : t n ≤ 1 := by
          rw [htdef]; dsimp only
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      exact hn.trans (by linarith)
    · obtain ⟨n, hn⟩ :=
        (eventually_le_genInv_dir hℓ hr hL1 hR2 hR1 hsep ht ht0 hloc hbd η hη).exists
      simp only [mul_zero, add_zero, hq0, zero_sub] at hn
      have : t n * η ≤ η := by
        have : t n ≤ 1 := by
          rw [htdef]; dsimp only
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      show ξ ≤ genInv A p + η
      have : genInv (fun x => A x) p = genInv A p := rfl
      nlinarith
  refine ⟨((continuous_quantileDirDeriv ℓ r).comp (continuous_apply_linf ξ)).continuousOn,
    fun t h h₀ hh₀ ht ht0 hh _ => ?_⟩
  have hhξ : ContinuousAt (fun x => h₀ x) ξ := hh₀
  have hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, |h n x - h₀ x| ≤ ε := fun ε hε =>
    (Metric.tendsto_nhds.1 hh ε hε).mono fun n hn x => by
      rw [dist_eq_norm] at hn
      exact (abs_apply_sub_le _ _ x).trans hn.le
  have hloc : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, |x - ξ| < δ →
      |(fun n => ⇑(h n)) n x - h₀ ξ| ≤ η := fun η hη => by
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hhξ (η / 2) (by positivity)
    refine ⟨δ, hδ, (hg (η / 2) (by positivity)).mono fun n hn x hx => ?_⟩
    have h1 := hn x
    have h2 := @hd x (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h2
    calc |h n x - h₀ ξ| = |(h n x - h₀ x) + (h₀ x - h₀ ξ)| := by ring_nf
      _ ≤ |h n x - h₀ x| + |h₀ x - h₀ ξ| := abs_add_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1 h2.le
      _ = η := by ring
  have hbd : ∀ᶠ n in atTop, ∀ x, |(fun n => ⇑(h n)) n x| ≤ ‖h₀‖ + 1 :=
    (hg 1 one_pos).mono fun n hn x => by
      calc |h n x| = |(h n x - h₀ x) + h₀ x| := by ring_nf
        _ ≤ |h n x - h₀ x| + |h₀ x| := abs_add_le _ _
        _ ≤ 1 + ‖h₀‖ := add_le_add (hn x) (abs_apply_le_norm h₀ x)
        _ = ‖h₀‖ + 1 := by ring
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_genInv_le_dir hℓ hr hR1 hL2 hsep ht ht0 hloc hbd (ε / 2)
      (by positivity),
    eventually_le_genInv_dir hℓ hr hL1 hR2 hR1 hsep ht ht0 hloc hbd (ε / 2) (by positivity)]
    with n hu hl
  have htn := ht n
  have hfun : (⇑(A + t n • h n) : ℝ → ℝ) = fun x => A x + t n * h n x :=
    funext fun x => linf_add_smul_apply A (h n) (t n) x
  rw [Real.dist_eq, smul_eq_mul, hAξ, genInvAt, hfun]
  set Q := genInv (fun x => A x + t n * h n x) p
  set d := quantileDirDeriv ℓ r (h₀ ξ)
  have : (t n)⁻¹ * (Q - ξ) - d = (t n)⁻¹ * (Q - ξ - t n * d) := by field_simp
  rw [this, abs_mul, abs_inv, abs_of_pos htn, inv_mul_lt_iff₀ htn, abs_lt]
  constructor <;> nlinarith

/-- **Lemma 3.10.21, linear case, from one-sided slopes**: when `ℓ = r` the directional
derivative is linear, so the map is Hadamard differentiable. -/
theorem hadamardDiff_genInvAt_of_slope {A : LInf ℝ} {p ξ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hL1 : ∀ κ, κ * ℓ < 1 → ∀ᶠ x in 𝓝[<] ξ, A x ≤ p + κ * (x - ξ))
    (hL2 : ∀ κ, 1 < κ * ℓ → ∀ᶠ x in 𝓝[<] ξ, p + κ * (x - ξ) ≤ A x)
    (hR1 : ∀ κ, κ * ℓ < 1 → ∀ᶠ x in 𝓝[>] ξ, p + κ * (x - ξ) ≤ A x)
    (hR2 : ∀ κ, 1 < κ * ℓ → ∀ᶠ x in 𝓝[≥] ξ, A x ≤ p + κ * (x - ξ))
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ x, x ≤ ξ - ε → A x + c ≤ p) :
    HadamardDiff (genInvAt p) univ A {α | ContinuousAt (fun x => α x) ξ}
      (fun α => -(ℓ * α ξ)) := by
  have hq : ∀ e, quantileDirDeriv ℓ ℓ e = -(ℓ * e) := fun e => by
    unfold quantileDirDeriv
    rw [← mul_add, max_add_min, add_zero]
  have hset : {α : LInf ℝ | ContinuousAt (fun x => α x) ξ} = unifContAtSubmodule {ξ} := by
    ext α; exact mem_unifContAtSubmodule_singleton.symm
  rw [hset]
  refine (hadamardDirDiff_and_isLinearOn_iff (unifContAtSubmodule {ξ})).1
    ⟨?_, fun x _ y _ => ?_, fun c x _ => ?_⟩
  · rw [← hset]
    have := hadamardDirDiff_genInvAt_of_slopes hℓ hℓ hL1 hL2 hR1 hR2 hsep
    simpa only [hq] using this
  · simp only [FunLike.coe_add, Pi.add_apply]; ring
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

end Directional2
end EmpiricalProcess
