/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Symmetrization.HoffmannJorgensenApps

/-!
# Fixed-point lemmas for entropy integrals and moment bounds for `‖𝔾ₙ‖_𝓕`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14
"Maximal Inequalities and Tail Bounds" (pp. 329–363), the parts not already in the library
(Theorem 2.14.18′, p. 339, and its consequences are in `EmpiricalProcess.Bracketing.Maximal`,
`…Bracketing.L2Bounded`).

## Part I: the fixed-point lemmas (§2.14.1, pp. 331–336)

* `le_of_sq_le_add_mul_rpow`: the library's general form of Lemmas 2.14.6 and 2.14.14, with
  constant `1`: for `J, G` nondecreasing, nonnegative, with `J(Ct) ≤ C J(t)` and
  `G(Ct) ≤ C^r G(t)` (`C ≥ 1`, `0 ≤ r < 2`), `z² ≤ A² + B² G(z)` implies
  `J(z) ≤ J(A) (1 + G(A)(B/A)²)^{1/(2−r)}` and `G(z) ≤ G(A) (1 + G(A)(B/A)²)^{r/(2−r)}`.
* `le_of_sq_le_add_mul`: the case `r = 1`.
* `le_mul_rpow_of_sq_le_add_mul_concave_rpow` (p. 332), `le_mul_of_sq_le_add_mul_concave_comp` (p.
  336): the book's statements for concave nondecreasing `J` with `J(0) = 0`, with constant `1` (the
  book's are unspecified).
* `bound_of_fixedPoint`: the deterministic last step of the proof of Theorem 2.14.2
  (pp. 331–332): (2.14.3) and (2.14.5) imply the bound of Theorem 2.14.2.

## Part II: moments of the supremum (§2.14.5, pp. 344–345)

* `lintegral_supNorm_rpow_le_of_meanZero_mean`: Proposition A.1.6 (p. 599), first part, for
  `p ≥ 1`, for mean-zero independent processes with countable index set, with a constant of the
  "inferior" Hoffmann-Jørgensen type of the book's proof (not the improved `K p / log p`):
  `E‖S_n‖^p ≤ 2·6^p ((16·3^p E‖S_n‖)^p + E max_k ‖X_k‖^p)`, from the library's Proposition
  A.1.5 with the quantile replaced through Markov's inequality; effective constants
  `96·2^{1/p}·3^p` on `‖S_n‖₁` and `6·2^{1/p}` on `‖max_k ‖X_k‖‖_p`.
* `lintegral_empProcSup_rpow_le_envelope`, `lintegral_empProcSup_rpow_le`: **Theorem 2.14.23**,
  first line, for every `p ≥ 1` (the book: `p ≥ 2`):
  `‖‖𝔾ₙ‖_𝓗‖_{P,p} ≤ 2^{1/p}·6·(16·3^p E‖𝔾ₙ‖_𝓗 + 2 n^{1/p−1/2} ‖F‖_{P,p})`.

## Conventions and deviations (the library's own)

* All constants are the library's; the book's `≲` constants are unspecified.
* In Part I, `J` is a function `ℝ → ℝ`; only its values on `[0, ∞)` (Part I lemmas for concave
  `J`) or `(0, ∞)` (general forms) matter. The book's `B > 0` is not needed.
* In Part II the class `𝓗` is countable, all functions are measurable, and the observations are
  an i.i.d. sequence `X : ℕ → Ω → 𝒳` with law `P`; outer expectations are then ordinary
  expectations. The book's arbitrary class with outer expectations is not formalized.
  Expectations are lower Lebesgue integrals in `[0, ∞]`, so no integrability of the envelope is
  assumed (the bounds are trivial when `P|F|^p = ∞`).
* The envelope step uses `max_k ‖Zₖ‖^p ≤ ∑_k ‖Zₖ‖^p`, which gives the factor `n^{1/p}` of the
  book directly (the book invokes Lemma 2.2.2).

## Not formalized here

* Theorem 2.14.1 (for `p = 1`, and an `L_p` form via `lintegral_empProcSup_rpow_le`) is in
  `EmpiricalProcess.Maximal.UniformEntropy`; Theorem 2.14.17′
  (derived from 2.14.18′) is in `EmpiricalProcess.Bracketing.L2Bounded`.
* The probabilistic steps (2.14.3)–(2.14.5) of Theorem 2.14.2, Example 2.14.7, Theorems
  2.14.8–2.14.9 and the function `k` of their proof, Example 2.14.15. Missing: the contraction
  principle (Proposition A.1.11) and Jensen's inequality for the concave perspective functions.
* Lemma 2.14.19 for general `p`, Example 2.14.20; Theorem 2.14.21 (mixed entropy). Elsewhere:
  Theorem 2.14.16 in `EmpiricalProcess.Bracketing.MaximalEnvelope`; Theorem 2.14.18′ in
  `EmpiricalProcess.Bracketing.Maximal`; Theorems 2.14.17′ (general `M`), 2.14.17 and 2.14.18
  in `EmpiricalProcess.Bracketing.MaximalStandardized`; Lemma 2.14.22 in
  `EmpiricalProcess.Maximal.VCLemma` (with deviations).
* Theorem 2.14.23, second and third lines (`ψ_p`-Orlicz norms): in
  `EmpiricalProcess.Maximal.OrliczMoments`, with the `ψ_p` parts of Proposition A.1.6 as
  hypotheses (the second line only for Young functions, so for `ψ_p` only at `p = 1`).
* §2.14.6: Theorem 2.14.38 and Lemma 2.14.40 are in `EmpiricalProcess.Maximal.TailBoundsTalagrand`
  (pointwise separable classes), and the fourth (Massart) inequality of Lemma 2.14.42 is in
  `EmpiricalProcess.Maximal.SamplingWithoutReplacement`. The first (Hoeffding) inequality of
  Lemma 2.14.42 for `N = mn` is in `EmpiricalProcess.Maximal.SamplingWithoutReplacementHoeffding`,
  Lemma 2.14.41 in `EmpiricalProcess.Maximal.SamplingSymmetrization`, the chaining step
  (2.14.43)–(2.14.44) in `EmpiricalProcess.Maximal.SamplingWithoutReplacementChaining`,
  Theorem 2.14.28 (power `3V + δ`, under (2.14.25)) in
  `EmpiricalProcess.Maximal.TailBoundsHoeffding` and Theorem 2.14.29 in
  `EmpiricalProcess.Maximal.TailBoundsHoeffdingExp`. The printed Theorem 2.14.28 fails for small
  `t` (and the printed Theorem 2.14.33 for `W = 0`); its corrected form with the power `V`,
  conditional on the cited bound of Talagrand (1994), is in
  `EmpiricalProcess.Maximal.TailBoundsPowerV`, and Lemma 2.14.49 in
  `EmpiricalProcess.Maximal.TailBoundsPartitioning`. Not done: the power `V` of Theorem 2.14.28
  without the cited hypothesis (the book refers to Talagrand 1994), Theorem 2.14.28 under the
  bracketing condition (2.14.26), Theorems 2.14.32 and 2.14.33, the Serfling inequality of
  Lemma 2.14.42, Theorem 2.14.47 and Lemma 2.14.48; also the Problems and Complements.
  The Hoeffding inequality of Lemma 2.14.42 for general `N` and the Hoeffding–Bernstein
  inequality are in `EmpiricalProcess.Maximal.SamplingWithoutReplacementBernstein`. Theorems
  2.14.36 and 2.14.37 are in `EmpiricalProcess.Maximal.TailBoundsBernsteinPoly` and
  `EmpiricalProcess.Maximal.TailBoundsBernsteinExp` (their master inequality is in
  `EmpiricalProcess.Maximal.TailBoundsBernstein`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace EmpiricalProcess

/-! ### Part I: the fixed-point lemmas 2.14.6 and 2.14.14 -/

section FixedPoint

/-- A concave function `J` on `[0, ∞)` with `J(0) = 0` is subhomogeneous:
`J(C t) ≤ C J(t)` for `C ≥ 1` and `t ≥ 0` (first paragraph of the proof of Lemma 2.14.6,
p. 332: "`t ↦ J(t)/t` is decreasing"). -/
theorem concaveOn_le_mul_of_one_le {J : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J) (hJ0 : J 0 = 0)
    {C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) : J (C * t) ≤ C * J t := by
  have hC0 : 0 < C := by linarith
  have hct : (0 : ℝ) ≤ C * t := by positivity
  have h := hJ.2 (show C * t ∈ Ici (0 : ℝ) from hct)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_refl (0 : ℝ))
    (inv_nonneg.2 hC0.le) (show (0 : ℝ) ≤ 1 - C⁻¹ by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hC) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hJ0] at h
  rw [← mul_assoc, inv_mul_cancel₀ hC0.ne', one_mul] at h
  calc J (C * t) = C * (C⁻¹ * J (C * t)) := by field_simp
    _ ≤ C * J t := by gcongr

/-- The elementary step of the proofs of Lemmas 2.14.6 and 2.14.14 for exponent `1`, with
constant `1` (the library's): if `0 ≤ a`, `0 ≤ u` and `g ≤ a √(1 + u g)`, then
`g ≤ a + u a²`. -/
theorem le_add_mul_sq_of_le_mul_sqrt {a u g : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h : g ≤ a * √(1 + u * g)) : g ≤ a + u * a ^ 2 := by
  by_contra hc
  push Not at hc
  have hga : a < g := by nlinarith
  have hg0 : 0 < g := lt_of_le_of_lt ha hga
  have hs : 0 ≤ 1 + u * g := by positivity
  have h2 : g ^ 2 ≤ a ^ 2 * (1 + u * g) := by
    have := mul_self_le_mul_self hg0.le h
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hs] at this
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hga.le ha]

/-- The elementary step of the proof of Lemma 2.14.6 for a general exponent `r ∈ [0, 2)`
(constants the library's): if `0 ≤ a`, `0 ≤ u`, `0 ≤ g` and `g ≤ a (1 + u g)^{r/2}`, then
`g ≤ 2 a + (2u)^{r/(2−r)} a^{2/(2−r)}`. -/
theorem le_two_mul_add_of_le_mul_rpow {a u g r : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (hr0 : 0 ≤ r) (hr2 : r < 2) (h : g ≤ a * (1 + u * g) ^ (r / 2)) :
    g ≤ 2 * a + (2 * u) ^ (r / (2 - r)) * a ^ (2 / (2 - r)) := by
  have hq : 0 < 2 - r := by linarith
  have hB : 0 ≤ (2 * u) ^ (r / (2 - r)) * a ^ (2 / (2 - r)) := by positivity
  rcases le_or_gt (u * g) 1 with hug | hug
  · have h1 : (1 + u * g) ^ (r / 2) ≤ 2 := by
      calc (1 + u * g) ^ (r / 2) ≤ 2 ^ (r / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  · have hg0 : 0 < g := by
      rcases hg.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hug; simp at hug; linarith
    have hu0 : 0 < u := by
      rcases hu.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hug; simp at hug; linarith
    have h1 : (1 + u * g) ^ (r / 2) ≤ (2 * u) ^ (r / 2) * g ^ (r / 2) := by
      rw [← Real.mul_rpow (by positivity) hg]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
    have h2 : g ^ (1 - r / 2) ≤ a * (2 * u) ^ (r / 2) := by
      have hgr : 0 < g ^ (r / 2) := Real.rpow_pos_of_pos hg0 _
      have : g ^ (1 - r / 2) * g ^ (r / 2) ≤ a * (2 * u) ^ (r / 2) * g ^ (r / 2) := by
        rw [← Real.rpow_add hg0, sub_add_cancel, Real.rpow_one, mul_assoc]
        exact h.trans (mul_le_mul_of_nonneg_left h1 ha)
      exact le_of_mul_le_mul_right this hgr
    have h3 : g ≤ (a * (2 * u) ^ (r / 2)) ^ (2 / (2 - r)) := by
      calc g = (g ^ (1 - r / 2)) ^ (2 / (2 - r)) := by
            rw [← Real.rpow_mul hg]
            rw [show (1 - r / 2) * (2 / (2 - r)) = 1 by field_simp, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by positivity)
    have h4 : (a * (2 * u) ^ (r / 2)) ^ (2 / (2 - r)) =
        (2 * u) ^ (r / (2 - r)) * a ^ (2 / (2 - r)) := by
      rw [Real.mul_rpow ha (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
      congr 2
      field_simp
    linarith

/-- The first step shared by the proofs of Lemmas 2.14.6 and 2.14.14 (p. 332, p. 336): if
`z² ≤ A² + B² g` with `A > 0` and `g ≥ 0`, then `z ≤ s A` for `s = √(1 + (B/A)² g) ≥ 1`. -/
theorem le_sqrt_mul_of_sq_le {z A B g : ℝ} (hA : 0 < A) (hg : 0 ≤ g)
    (h : z ^ 2 ≤ A ^ 2 + B ^ 2 * g) : z ≤ √(1 + (B / A) ^ 2 * g) * A := by
  rw [← div_le_iff₀ hA]
  rcases le_or_gt (z / A) 0 with hz | hz
  · exact hz.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
  calc z ^ 2 ≤ A ^ 2 + B ^ 2 * g := h
    _ = (1 + B ^ 2 / A ^ 2 * g) * A ^ 2 := by field_simp

/-- The library's general form of **Lemmas 2.14.6 and 2.14.14** (van der Vaart and Wellner
2023, pp. 332–333 and p. 336), with constant `1`. Let `J, G : ℝ → ℝ` be nondecreasing and
nonnegative on `(0, ∞)`, with `J(C t) ≤ C J(t)` and `G(C t) ≤ C^r G(t)` for `C ≥ 1`, `t > 0`,
where `0 ≤ r < 2`. If `z² ≤ A² + B² G(z)` for some `z, A > 0`, then
`G(z) ≤ G(A) (1 + G(A) (B/A)²)^{r/(2−r)}` and `J(z) ≤ J(A) (1 + G(A) (B/A)²)^{1/(2−r)}`.
Proof: with `s = √(1 + (B/A)² G(z)) ≥ 1`, `z ≤ s A`, so `G(z) ≤ s^r G(A)` and
`s^{2−r} = s^{−r} (1 + (B/A)² G(z)) ≤ s^{−r} + (B/A)² G(A) ≤ 1 + (B/A)² G(A)`.
Lemma 2.14.6 is the case `G(t) = J(t^r)` (`le_mul_rpow_of_sq_le_add_mul_concave_rpow`); Lemma
2.14.14 is the case `G = J ∘ k`, `r = 1` (`le_of_sq_le_add_mul`,
`le_mul_of_sq_le_add_mul_concave_comp`). The two-term bound
`G(z) ≲ G(A) + G(A)^{2/(2−r)} (B/A)^{2r/(2−r)}` of the book's proof follows from the first
conclusion, or directly from `le_two_mul_add_of_le_mul_rpow`. -/
theorem le_of_sq_le_add_mul_rpow {J G : ℝ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2)
    (hJm : MonotoneOn J (Ioi 0)) (hJs : ∀ C, 1 ≤ C → ∀ t, 0 < t → J (C * t) ≤ C * J t)
    (hJ0 : ∀ t, 0 < t → 0 ≤ J t) (hGm : MonotoneOn G (Ioi 0))
    (hGs : ∀ C, 1 ≤ C → ∀ t, 0 < t → G (C * t) ≤ C ^ r * G t) (hG0 : ∀ t, 0 < t → 0 ≤ G t)
    {z A B : ℝ} (hz : 0 < z) (hA : 0 < A) (h : z ^ 2 ≤ A ^ 2 + B ^ 2 * G z) :
    G z ≤ G A * (1 + G A * (B / A) ^ 2) ^ (r / (2 - r)) ∧
      J z ≤ J A * (1 + G A * (B / A) ^ 2) ^ (1 / (2 - r)) := by
  set u := (B / A) ^ 2 with hu_def
  set g := G z
  set a := G A
  have hu : 0 ≤ u := sq_nonneg _
  have hg : 0 ≤ g := hG0 z hz
  have ha : 0 ≤ a := hG0 A hA
  set s := √(1 + u * g) with hs_def
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hzs : z ≤ s * A := le_sqrt_mul_of_sq_le hA hg h
  have hsA : 0 < s * A := by positivity
  have hq : 0 < 2 - r := by linarith
  have hgs : g ≤ s ^ r * a := (hGm hz hsA hzs).trans (hGs s hs1 A hA)
  have hsr1 : 1 ≤ s ^ r := Real.one_le_rpow hs1 hr0
  have hsr0 : 0 < s ^ r := by linarith
  -- `s^{2−r} ≤ 1 + u a`
  have hss : s ^ (2 - r) * s ^ r = 1 + u * g := by
    rw [← Real.rpow_add hs0, sub_add_cancel, Real.rpow_two, hs_def,
      Real.sq_sqrt (by positivity)]
  have hkey : s ^ (2 - r) ≤ 1 + a * u := by
    have : s ^ (2 - r) * s ^ r ≤ (1 + a * u) * s ^ r := by
      rw [hss]
      nlinarith [mul_le_mul_of_nonneg_left hgs hu]
    exact le_of_mul_le_mul_right this hsr0
  have hw : 0 ≤ 1 + a * u := by positivity
  have hpow : ∀ e : ℝ, 0 ≤ e → s ^ ((2 - r) * e) ≤ (1 + a * u) ^ e := fun e he => by
    rw [Real.rpow_mul hs0.le]
    exact Real.rpow_le_rpow (by positivity) hkey he
  constructor
  · have h1 : s ^ r ≤ (1 + a * u) ^ (r / (2 - r)) := by
      have := hpow (r / (2 - r)) (by positivity)
      rwa [show (2 - r) * (r / (2 - r)) = r by field_simp] at this
    calc g ≤ s ^ r * a := hgs
      _ ≤ (1 + a * u) ^ (r / (2 - r)) * a := mul_le_mul_of_nonneg_right h1 ha
      _ = _ := by rw [mul_comm]
  · have h1 : s ≤ (1 + a * u) ^ (1 / (2 - r)) := by
      have := hpow (1 / (2 - r)) (by positivity)
      rwa [show (2 - r) * (1 / (2 - r)) = 1 by field_simp, Real.rpow_one] at this
    calc J z ≤ s * J A := (hJm hz hsA hzs).trans (hJs s hs1 A hA)
      _ ≤ (1 + a * u) ^ (1 / (2 - r)) * J A := mul_le_mul_of_nonneg_right h1 (hJ0 A hA)
      _ = _ := by rw [mul_comm]

/-- The case `r = 1` of `le_of_sq_le_add_mul_rpow`, the library's general form of
**Lemma 2.14.14** (p. 336) with constant `1`: let `J, G` be nondecreasing and nonnegative on
`(0, ∞)` with `J(C t) ≤ C J(t)` and `G(C t) ≤ C G(t)` for `C ≥ 1`, `t > 0`. If
`z² ≤ A² + B² G(z)` for some `z, A > 0`, then `G(z) ≤ G(A) + G(A)² (B/A)²` and
`J(z) ≤ J(A) (1 + G(A) (B/A)²)`. The book's Lemma 2.14.14 is the case `G = J ∘ k`
(`le_mul_of_sq_le_add_mul_concave_comp`), with an unspecified constant; Lemma 2.14.6 with `r = 1` is
the case `G = J`. -/
theorem le_of_sq_le_add_mul {J G : ℝ → ℝ}
    (hJm : MonotoneOn J (Ioi 0)) (hJs : ∀ C, 1 ≤ C → ∀ t, 0 < t → J (C * t) ≤ C * J t)
    (hJ0 : ∀ t, 0 < t → 0 ≤ J t) (hGm : MonotoneOn G (Ioi 0))
    (hGs : ∀ C, 1 ≤ C → ∀ t, 0 < t → G (C * t) ≤ C * G t) (hG0 : ∀ t, 0 < t → 0 ≤ G t)
    {z A B : ℝ} (hz : 0 < z) (hA : 0 < A) (h : z ^ 2 ≤ A ^ 2 + B ^ 2 * G z) :
    G z ≤ G A + G A ^ 2 * (B / A) ^ 2 ∧ J z ≤ J A * (1 + G A * (B / A) ^ 2) := by
  set u := (B / A) ^ 2 with hu_def
  set g := G z
  set a := G A
  have hu : 0 ≤ u := sq_nonneg _
  have hg : 0 ≤ g := hG0 z hz
  have ha : 0 ≤ a := hG0 A hA
  set s := √(1 + u * g) with hs_def
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by nlinarith)
  have hzs : z ≤ s * A := le_sqrt_mul_of_sq_le hA hg h
  have hsA : 0 < s * A := by positivity
  have hgs : g ≤ a * s := by
    calc g ≤ G (s * A) := hGm hz hsA hzs
      _ ≤ s * a := hGs s hs1 A hA
      _ = a * s := mul_comm _ _
  have hG := le_add_mul_sq_of_le_mul_sqrt ha hu hgs
  refine ⟨by linarith [hG], ?_⟩
  have hs : s ≤ 1 + a * u := by
    rw [hs_def, Real.sqrt_le_left (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hG hu]
  calc J z ≤ s * J A := (hJm hz hsA hzs).trans (hJs s hs1 A hA)
    _ ≤ (1 + a * u) * J A := mul_le_mul_of_nonneg_right hs (hJ0 A hA)
    _ = _ := by ring

/-- The hypotheses on `J` in Lemmas 2.14.6 and 2.14.14 (p. 332, p. 336): a concave function
on `[0, ∞)`, nondecreasing, with `J(0) = 0`, is nonnegative, nondecreasing and subhomogeneous on
`(0, ∞)`. -/
theorem subhom_of_concaveOn {J : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J)
    (hJm : MonotoneOn J (Ici 0)) (hJ0 : J 0 = 0) :
    MonotoneOn J (Ioi 0) ∧ (∀ C, 1 ≤ C → ∀ t, 0 < t → J (C * t) ≤ C * J t) ∧
      ∀ t, 0 < t → 0 ≤ J t := by
  refine ⟨hJm.mono Ioi_subset_Ici_self, fun _ hC _ ht => concaveOn_le_mul_of_one_le hJ hJ0 hC ht.le,
    fun t ht => ?_⟩
  have := hJm (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_refl (0 : ℝ))
    (show t ∈ Ici (0 : ℝ) from ht.le) ht.le
  rwa [hJ0] at this

/-- **Lemma 2.14.6** (van der Vaart and Wellner 2023, p. 332), with constant `1` (the library's;
the book's is unspecified): let `J` be concave and nondecreasing on `[0, ∞)` with `J(0) = 0`.
If `z² ≤ A² + B² J(z^r)` for some `r ∈ [0, 2)` and `z, A > 0`, then
`J(z) ≤ J(A) (1 + J(A^r) (B/A)²)^{1/(2−r)}`.
The book has `r ∈ (0, 2)` and `B > 0`; `B` is arbitrary here. The intermediate bound on
`J(z^r)` of the proof is the first component of `le_of_sq_le_add_mul_rpow`. -/
theorem le_mul_rpow_of_sq_le_add_mul_concave_rpow {J : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J)
    (hJm : MonotoneOn J (Ici 0))
    (hJ0 : J 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) {z A B : ℝ} (hz : 0 < z) (hA : 0 < A)
    (h : z ^ 2 ≤ A ^ 2 + B ^ 2 * J (z ^ r)) :
    J z ≤ J A * (1 + J (A ^ r) * (B / A) ^ 2) ^ (1 / (2 - r)) := by
  obtain ⟨hJm', hJs, hJn⟩ := subhom_of_concaveOn hJ hJm hJ0
  have hGm : MonotoneOn (fun t : ℝ => J (t ^ r)) (Ioi 0) := fun x hx y hy hxy =>
    hJm (show x ^ r ∈ Ici (0 : ℝ) from Real.rpow_nonneg (le_of_lt hx) r)
      (show y ^ r ∈ Ici (0 : ℝ) from Real.rpow_nonneg (le_of_lt hy) r)
      (Real.rpow_le_rpow (le_of_lt hx) hxy hr0)
  have hGs : ∀ C, 1 ≤ C → ∀ t, 0 < t → J ((C * t) ^ r) ≤ C ^ r * J (t ^ r) := by
    intro C hC t ht
    rw [Real.mul_rpow (by linarith) ht.le]
    exact concaveOn_le_mul_of_one_le hJ hJ0 (Real.one_le_rpow hC hr0) (Real.rpow_nonneg ht.le r)
  have hG0 : ∀ t, 0 < t → 0 ≤ J (t ^ r) := fun t ht => by
    rcases (Real.rpow_nonneg ht.le r).lt_or_eq with h' | h'
    · exact hJn _ h'
    · rw [← h', hJ0]
  exact (le_of_sq_le_add_mul_rpow (G := fun t => J (t ^ r)) hr0 hr2 hJm' hJs hJn hGm hGs hG0
    hz hA h).2

/-- **Lemma 2.14.14** (van der Vaart and Wellner 2023, p. 336), with constant `1` (the book's
constant is unspecified): let `J` be concave and nondecreasing on `[0, ∞)` with `J(0) = 0`, and
let `k : (0, ∞) → (0, ∞)` be nondecreasing with `k(C z) ≤ C k(z)` for `C ≥ 1`, `z > 0`. If
`z² ≤ A² + B² J(k(z))` for some `z, A > 0`, then `J(z) ≤ J(A) (1 + J(k(A)) (B/A)²)`. -/
theorem le_mul_of_sq_le_add_mul_concave_comp {J k : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J)
    (hJm : MonotoneOn J (Ici 0))
    (hJ0 : J 0 = 0) (hkm : MonotoneOn k (Ioi 0)) (hkpos : ∀ t, 0 < t → 0 < k t)
    (hks : ∀ C, 1 ≤ C → ∀ t, 0 < t → k (C * t) ≤ C * k t) {z A B : ℝ} (hz : 0 < z)
    (hA : 0 < A) (h : z ^ 2 ≤ A ^ 2 + B ^ 2 * J (k z)) :
    J z ≤ J A * (1 + J (k A) * (B / A) ^ 2) := by
  obtain ⟨hJm', hJs, hJn⟩ := subhom_of_concaveOn hJ hJm hJ0
  have hGm : MonotoneOn (fun t => J (k t)) (Ioi 0) := fun x hx y hy hxy =>
    hJm' (show k x ∈ Ioi (0 : ℝ) from hkpos x hx) (show k y ∈ Ioi (0 : ℝ) from hkpos y hy)
      (hkm hx hy hxy)
  have hGs : ∀ C, 1 ≤ C → ∀ t, 0 < t → J (k (C * t)) ≤ C * J (k t) := fun C hC t ht => by
    have hk := hkpos t ht
    have hC0 : 0 < C := by linarith
    exact (hJm' (show k (C * t) ∈ Ioi (0 : ℝ) from hkpos _ (mul_pos hC0 ht))
      (show C * k t ∈ Ioi (0 : ℝ) from mul_pos hC0 hk) (hks C hC t ht)).trans
      (hJs C hC _ hk)
  exact (le_of_sq_le_add_mul (G := fun t => J (k t)) hJm' hJs hJn hGm hGs
    (fun t ht => hJn _ (hkpos t ht)) hz hA h).2

/-- The last step of the proof of **Theorem 2.14.2** (van der Vaart and Wellner 2023,
pp. 331–332), as a deterministic statement with explicit constants (the library's form): if
`E ≤ K₁ J(z) ‖F‖` (display (2.14.3), with `z² = E* σₙ² / ‖F‖²_{P,2}`) and
`z² ≤ δ² + K₂ J(z) / (√n ‖F‖)` (display (2.14.5)), where `J` is concave and nondecreasing on
`[0, ∞)` with `J(0) = 0`, then `E ≤ K₁ J(δ) (1 + K₂ J(δ) / (δ² √n ‖F‖)) ‖F‖`, the bound of
Theorem 2.14.2. If (2.14.5) holds with a constant `K₀ ≥ 1` also in front of `δ²`, apply this
with `√K₀ δ` in place of `δ` and use `J(√K₀ δ) ≤ √K₀ J(δ)`. The probabilistic inputs (2.14.3)
and (2.14.5) are not formalized here. -/
theorem bound_of_fixedPoint {J : ℝ → ℝ} (hJ : ConcaveOn ℝ (Ici 0) J)
    (hJm : MonotoneOn J (Ici 0)) (hJ0 : J 0 = 0) {E z δ F K₁ K₂ n : ℝ} (hz : 0 ≤ z)
    (hδ : 0 < δ) (hF : 0 < F) (hn : 0 < n) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hE : E ≤ K₁ * J z * F) (hfix : z ^ 2 ≤ δ ^ 2 + K₂ * J z / (√n * F)) :
    E ≤ K₁ * J δ * (1 + K₂ * J δ / (δ ^ 2 * √n * F)) * F := by
  obtain ⟨-, -, hJn⟩ := subhom_of_concaveOn hJ hJm hJ0
  rcases hz.lt_or_eq with hz | hz
  swap
  · rw [← hz, hJ0, mul_zero, zero_mul] at hE
    refine hE.trans ?_
    have := hJn δ hδ
    positivity
  have hB : (√(K₂ / (√n * F))) ^ 2 = K₂ / (√n * F) :=
    Real.sq_sqrt (div_nonneg hK₂ (by positivity))
  have h := le_mul_of_sq_le_add_mul_concave_comp (k := id) hJ hJm hJ0 monotoneOn_id (fun _ h => h)
    (fun C _ t _ => le_rfl) hz hδ (B := √(K₂ / (√n * F))) (by
      rw [hB]; simp only [id]; convert hfix using 2; ring)
  simp only [id, div_pow, hB] at h
  calc E ≤ K₁ * J z * F := hE
    _ ≤ K₁ * (J δ * (1 + J δ * (K₂ / (√n * F) / δ ^ 2))) * F := by gcongr
    _ = K₁ * J δ * (1 + K₂ * J δ / (δ ^ 2 * √n * F)) * F := by
        field_simp

end FixedPoint

/-! ### Part II: moments of `‖𝔾ₙ‖_𝓕` (Theorem 2.14.23, first line) -/

section MeanZeroMoment

variable {Ω T : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Countable T] {X : ℕ → Ω → T → ℝ}

omit [IsProbabilityMeasure μ] [Countable T] in
/-- Markov's inequality in the form used to replace the quantile of Proposition A.1.5 by the
mean: for a measurable `S ≥ 0` and `c ≠ 0, ∞`, `c P(S > c E S) ≤ 1`. -/
theorem mul_measure_lt_mul_lintegral_le_one {S : Ω → ℝ≥0∞} (hS : Measurable S) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) : c * μ {ω | c * ∫⁻ ω, S ω ∂μ < S ω} ≤ 1 := by
  set m := ∫⁻ ω, S ω ∂μ
  by_cases hm0 : m = 0
  · have hae : S =ᵐ[μ] 0 := (lintegral_eq_zero_iff hS).1 hm0
    have : μ {ω | c * m < S ω} = 0 := by
      rw [hm0, mul_zero]
      refine measure_mono_null (fun ω (hω : 0 < S ω) => ?_) (ae_iff.1 hae)
      exact (ne_of_gt hω : S ω ≠ 0)
    simp [this]
  by_cases hmt : m = ⊤
  · have : {ω | c * m < S ω} = ∅ := by
      ext ω
      simp [hmt, ENNReal.mul_top hc0]
    simp [this]
  have hcm0 : c * m ≠ 0 := mul_ne_zero hc0 hm0
  have hcmt : c * m ≠ ⊤ := ENNReal.mul_ne_top hct hmt
  have hmk := mul_meas_ge_le_lintegral₀ hS.aemeasurable (μ := μ) (c * m)
  have h0 : c * m * μ {ω | c * m < S ω} ≤ c * m * μ {ω | c * m ≤ S ω} :=
    mul_le_mul_of_nonneg_left (measure_mono (Set.ofPred_subset_ofPred.2 fun _ hω => le_of_lt hω))
      bot_le
  have h1 : c * m * μ {ω | c * m < S ω} ≤ m := h0.trans hmk
  have h2 : c * μ {ω | c * m < S ω} * m ≤ 1 * m := by
    rw [one_mul]; calc _ = c * m * μ {ω | c * m < S ω} := by ring
      _ ≤ m := h1
  exact (ENNReal.mul_le_mul_iff_left hm0 hmt).1 h2

/-- **Proposition A.1.6** (van der Vaart and Wellner 2023, p. 599), first part, for `p ≥ 1`
(the book: `p > 1`), for mean-zero independent processes indexed by a countable set, with
explicit constants (the library's):
`E ‖S_n‖^p ≤ 2 · 6^p ((16 · 3^p · E ‖S_n‖)^p + E max_{k ≤ n} ‖X_k‖^p)`,
hence `‖S_n‖_p ≤ 96 · 2^{1/p} · 3^p ‖S_n‖_1 + 6 · 2^{1/p} ‖max_k ‖X_k‖‖_p`. The constant on
`‖S_n‖_1` is `4` times the book's `24 · 2^{1/p} · 3^p`, because the library's mean-zero A.1.5
uses the threshold `1 − 3^{−p}/16` (Problems and Complements A.1.1) where the book's proof sketch
uses `1 − 3^{−p}/8`. Independence is `iIndepFun` over the whole sequence `X : ℕ → Ω → (T → ℝ)`,
inherited from the library's A.1.5; a finite family is padded with zeros. As in the book's proof
of the first part "with the inferior constant", it follows from Hoffmann-Jørgensen's inequality
(here the library's mean-zero Proposition A.1.5, `lintegral_supNorm_rpow_le_of_meanZero`) with
the quantile bounded through the mean, here by Markov's inequality with
`τ = 16 · 3^p · E ‖S_n‖`. The improved constant `K p / log p` and the `ψ_p` parts (which the
book attributes to Talagrand's isoperimetric methods) are not formalized. -/
theorem lintegral_supNorm_rpow_le_of_meanZero_mean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hint : ∀ i t, Integrable (fun ω => X i ω t) μ)
    (hmean : ∀ i t, ∫ ω, X i ω t ∂μ = 0) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, supNorm (partialSum X n ω) ^ p ∂μ ≤
      2 * 6 ^ p * ((3 ^ p * 16 * ∫⁻ ω, supNorm (partialSum X n ω) ∂μ) ^ p +
        ∫⁻ ω, maxTerm supNorm X n ω ^ p ∂μ) := by
  have hSm : Measurable fun ω => supNorm (partialSum X n ω) :=
    isSupNormLike_supNorm.measurable.comp (measurable_partialSum hXm n)
  have hc0 : (3 : ℝ≥0∞) ^ p * 16 ≠ 0 :=
    mul_ne_zero (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne' (by norm_num)
  have hct : (3 : ℝ≥0∞) ^ p * 16 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) (by norm_num)
  exact lintegral_supNorm_rpow_le_of_meanZero hXm hX hint hmean n hp
    (mul_measure_lt_mul_lintegral_le_one hSm hc0 hct)

end MeanZeroMoment

section EmpProcMoment

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

/-- **Theorem 2.14.23**, first line, before the envelope bound (van der Vaart and Wellner 2023,
p. 344, first display of the proof, `p ≥ 1`), for a countable class `𝓗` of measurable
`P`-integrable functions and an i.i.d. sequence with law `P`, with explicit constants (the
library's):
`E ‖𝔾ₙ‖_𝓗^p ≤ 2 · 6^p ((16 · 3^p · E ‖𝔾ₙ‖_𝓗)^p + n^{-p/2} E max_{1 ≤ k ≤ n} ‖Zₖ‖_𝓗^p)`,
`Zₖ(h) = h(Xₖ) − P h`. The sample of `𝔾ₙ` is `X₀, …, X_{n−1}`; the maximal term is written for
`X₁, …, Xₙ`, which has the same law. -/
theorem lintegral_empProcSup_rpow_le_of_mean (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)}
    (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (hi : ∀ h ∈ 𝓗, Integrable h P) (n : ℕ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ^ p ∂μ ≤
      2 * 6 ^ p * ((3 ^ p * 16 * ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ) ^ p +
        ENNReal.ofReal (√(n : ℝ))⁻¹ ^ p *
          ∫⁻ ω, (Finset.Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ^ p ∂μ) := by
  have : Countable 𝓗 := hc.to_subtype
  set Z := centeredEval P 𝓗 X
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun h => ((hm h h.2).comp (hX i)).sub_const _
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ z (h : 𝓗) => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P)
      fun _ => measurable_pi_iff.2 fun h => (hm h h.2).sub_const _
  have hcomp : ∀ i (h : 𝓗), Integrable (fun ω => (h : 𝒳 → ℝ) (X i ω)) μ := fun i h => by
    have := hi h h.2
    rw [← hlaw i] at this
    exact (integrable_map_measure (hm h h.2).aestronglyMeasurable (hX i).aemeasurable).1 this
  have hint : ∀ i (h : 𝓗), Integrable (fun ω => Z i ω h) μ := fun i h =>
    (hcomp i h).sub (integrable_const _)
  have hmean : ∀ i (h : 𝓗), ∫ ω, Z i ω h ∂μ = 0 := fun i h => by
    simp only [Z, centeredEval]
    rw [integral_sub (hcomp i h) (integrable_const _), integral_const, ← hlaw i,
      integral_map (hX i).aemeasurable (hm h h.2).aestronglyMeasurable]
    simp
  have hp0 : 0 ≤ p := by linarith
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹
  have hFm := measurable_empProcSup (P := P) hc hm n
  have hSm : Measurable fun ω => supNorm (partialSum Z n ω) :=
    isSupNormLike_supNorm.measurable.comp (measurable_partialSum hZm n)
  have hHJ := lintegral_supNorm_rpow_le_of_meanZero_mean hZm hZind hint hmean n hp
  rw [← lintegral_sample_succ_eq hX hind hlaw (hFm.pow_const p),
    ← lintegral_sample_succ_eq hX hind hlaw hFm]
  simp_rw [empProcSup_succ_eq, ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (√(n : ℝ))⁻¹) _ hp0]
  rw [lintegral_const_mul _ (hSm.pow_const p), lintegral_const_mul _ hSm]
  calc c ^ p * ∫⁻ ω, supNorm (partialSum Z n ω) ^ p ∂μ
      ≤ c ^ p * (2 * 6 ^ p * ((3 ^ p * 16 * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ) ^ p +
        ∫⁻ ω, maxTerm supNorm Z n ω ^ p ∂μ)) := by gcongr
    _ = 2 * 6 ^ p * ((3 ^ p * 16 * (c * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ)) ^ p +
        c ^ p * ∫⁻ ω, maxTerm supNorm Z n ω ^ p ∂μ) := by
        have e1 : (3 ^ p * 16 * (c * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ)) ^ p =
            c ^ p * (3 ^ p * 16 * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ) ^ p := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0]
          ring_nf
        rw [e1]
        ring
    _ = _ := rfl

/-- The envelope bound in the proof of **Theorem 2.14.23** (p. 344–345, "Lemma 2.2.2 can be used
to further bound the maxima"; here a direct `L_p` bound by a sum, with the library's constant):
if `|h| ≤ F` on `𝓗` with `F` measurable, then
`E max_{1 ≤ k ≤ n} ‖Zₖ‖_𝓗^p ≤ 2^p n P|F|^p` for `p ≥ 1`. -/
theorem lintegral_sup_centeredEval_rpow_le (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hFenv : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, (Finset.Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ^ p ∂μ ≤
      2 ^ p * (n * ∫⁻ x, ‖F x‖ₑ ^ p ∂P) := by
  have hp0 : 0 ≤ p := by linarith
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  set a := ∫⁻ x, ‖F x‖ₑ ∂P
  have hpt : ∀ k ω, supNorm (centeredEval P 𝓗 X k ω) ≤ ‖F (X k ω)‖ₑ + a := by
    intro k ω
    refine iSup_le fun h => ?_
    simp only [centeredEval]
    refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hFenv h h.2 _).trans (le_abs_self _))
    · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hFenv h h.2 _).trans (le_abs_self _))
  have hFe : Measurable fun x => ‖F x‖ₑ := hFm.eNorm
  have hJ : a ^ p ≤ ∫⁻ x, ‖F x‖ₑ ^ p ∂P := (isNondecConvex_rpow hp).map_lintegral_le hFe
  have hk : ∀ k, ∫⁻ ω, ‖F (X k ω)‖ₑ ^ p ∂μ = ∫⁻ x, ‖F x‖ₑ ^ p ∂P := fun k => by
    rw [← hlaw k, lintegral_map (hFe.pow_const p) (hX k)]
  calc ∫⁻ ω, (Finset.Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ^ p ∂μ
      ≤ ∫⁻ ω, ∑ k ∈ Finset.Icc 1 n, 2 ^ (p - 1) * (‖F (X k ω)‖ₑ ^ p + a ^ p) ∂μ := by
        refine lintegral_mono fun ω => ?_
        set g := fun k => 2 ^ (p - 1) * (‖F (X k ω)‖ₑ ^ p + a ^ p)
        have h1 : (Finset.Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ≤
            (∑ k ∈ Finset.Icc 1 n, g k) ^ p⁻¹ :=
          Finset.sup_le fun k hk => (ENNReal.le_rpow_inv_iff (by linarith)).2
            ((ENNReal.rpow_le_rpow (hpt k ω) hp0).trans
              ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp).trans
                (Finset.single_le_sum (f := g) (fun _ _ => bot_le) hk)))
        calc _ ≤ ((∑ k ∈ Finset.Icc 1 n, g k) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp0
          _ = ∑ k ∈ Finset.Icc 1 n, g k := ENNReal.rpow_inv_rpow (by linarith) _
    _ = ∑ k ∈ Finset.Icc 1 n, 2 ^ (p - 1) * (∫⁻ x, ‖F x‖ₑ ^ p ∂P + a ^ p) := by
        rw [lintegral_finsetSum' (f := fun k ω => 2 ^ (p - 1) * (‖F (X k ω)‖ₑ ^ p + a ^ p)) _
          fun k _ =>
          (measurable_const.mul ((((hFe.comp (hX k)).pow_const p)).add_const _)).aemeasurable]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
          ENNReal.ofNat_ne_top), lintegral_add_left (f := fun ω => ‖F (X k ω)‖ₑ ^ p)
          ((hFe.comp (hX k)).pow_const p),
          lintegral_const, measure_univ,
          mul_one, hk]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 ^ (p - 1) * (2 * ∫⁻ x, ‖F x‖ₑ ^ p ∂P) := by
        gcongr
        rw [two_mul]
        gcongr
    _ = 2 ^ p * (n * ∫⁻ x, ‖F x‖ₑ ^ p ∂P) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]
        ring_nf

/-- `n^{-p/2} · n = n^{1 − p/2}` in `[0, ∞]`, for `n ≥ 1`. -/
theorem ofReal_inv_sqrt_rpow_mul_natCast {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) :
    ENNReal.ofReal (√(n : ℝ))⁻¹ ^ p * (n : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn'.le, ← Real.rpow_mul hn'.le]
  conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn']
  ring_nf

/-- **Theorem 2.14.23**, first line, in `p`-th moments (van der Vaart and Wellner 2023, p. 344),
for every `p ≥ 1` (the book: `p ≥ 2`), with explicit constants (the library's): for an i.i.d.
sequence with law `P`, a countable class `𝓗` of measurable functions with a measurable envelope
`F` (`|h| ≤ F` on `𝓗`), and `n ≥ 1`,
`E ‖𝔾ₙ‖_𝓗^p ≤ 2 · 6^p ((16 · 3^p · E ‖𝔾ₙ‖_𝓗)^p + 2^p n^{1 − p/2} P|F|^p)`.
The `p`-th root of this is the book's `‖‖𝔾ₙ‖_𝓗‖_{P,p} ≲ E‖𝔾ₙ‖_𝓗 + n^{−1/2+1/p} ‖F‖_{P,p}`
(`lintegral_empProcSup_rpow_le`). Countability of `𝓗` replaces the book's outer expectations. No
integrability is assumed: if `P|F|^p = ∞` the bound is trivial, and otherwise
`|h| ≤ F ∈ L_p(P) ⊆ L₁(P)`. The statement holds for `1 ≤ p < 2`, but there the factor
`n^{1/p − 1/2}` grows with `n`, which is why the book restricts to `p ≥ 2`. -/
theorem lintegral_empProcSup_rpow_le_envelope (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)}
    (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFenv : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ^ p ∂μ ≤
      2 * 6 ^ p * ((3 ^ p * 16 * ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ) ^ p +
        2 ^ p * ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) * ∫⁻ x, ‖F x‖ₑ ^ p ∂P) := by
  have hp0 : 0 ≤ p := by linarith
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  by_cases hFt : ∫⁻ x, ‖F x‖ₑ ^ p ∂P = ⊤
  · have hpos : ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).ne'
    rw [hFt, ENNReal.mul_top (mul_ne_zero (by positivity) hpos), add_top,
      ENNReal.mul_top (by positivity)]
    exact le_top
  -- every `h ∈ 𝓗` is integrable, as `|h| ≤ F ∈ L_p(P) ⊆ L₁(P)`
  have hFp : MemLp F (ENNReal.ofReal p) P := by
    rw [memLp_iff_eLpNorm_of_isFiniteMeasure, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      hFm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hFt
  have hF1 : Integrable F P := hFp.integrable (by simpa using hp)
  have hi : ∀ h ∈ 𝓗, Integrable h P := fun h hh =>
    hF1.mono' (hm h hh).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hFenv h hh z)
  refine (lintegral_empProcSup_rpow_le_of_mean hX hind hlaw hc hm hi n hp).trans ?_
  gcongr 2 * 6 ^ p * (_ + ?_)
  calc ENNReal.ofReal (√(n : ℝ))⁻¹ ^ p *
        ∫⁻ ω, (Finset.Icc 1 n).sup (fun k => supNorm (centeredEval P 𝓗 X k ω)) ^ p ∂μ
      ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ ^ p * (2 ^ p * (n * ∫⁻ x, ‖F x‖ₑ ^ p ∂P)) := by
        gcongr
        exact lintegral_sup_centeredEval_rpow_le hX hlaw hFm hFenv n hp
    _ = 2 ^ p * (ENNReal.ofReal (√(n : ℝ))⁻¹ ^ p * n) * ∫⁻ x, ‖F x‖ₑ ^ p ∂P := by ring
    _ = _ := by rw [ofReal_inv_sqrt_rpow_mul_natCast hn (by linarith)]

/-- **Theorem 2.14.23**, first line (van der Vaart and Wellner 2023, p. 344), in the book's
`L_p`-norm form, for every `p ≥ 1` (the book: `p ≥ 2`), with explicit constants (the library's):
under the hypotheses of `lintegral_empProcSup_rpow_le_envelope`,
`‖‖𝔾ₙ‖_𝓗‖_{P,p} ≤ 2^{1/p} · 6 · (16 · 3^p · E ‖𝔾ₙ‖_𝓗 + 2 n^{1/p − 1/2} ‖F‖_{P,p})`,
where `‖Y‖_{P,p} = (E Y^p)^{1/p}`. For `p < 2` the factor `n^{1/p − 1/2}` grows with `n` (the
book states the line for `p ≥ 2`). -/
theorem lintegral_empProcSup_rpow_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)}
    (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hFenv : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ^ p ∂μ) ^ p⁻¹ ≤
      2 ^ p⁻¹ * 6 * (3 ^ p * 16 * ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ +
        2 * ENNReal.ofReal ((n : ℝ) ^ (p⁻¹ - 1 / 2)) * (∫⁻ x, ‖F x‖ₑ ^ p ∂P) ^ p⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpi : 0 ≤ p⁻¹ := inv_nonneg.2 hp0.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := lintegral_empProcSup_rpow_le_envelope hX hind hlaw hc hm hFm hFenv hn hp
  set E := ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ
  set I := ∫⁻ x, ‖F x‖ₑ ^ p ∂P
  have hrr : ∀ x : ℝ≥0∞, (x ^ p) ^ p⁻¹ = x := fun x => ENNReal.rpow_rpow_inv hp0.ne' x
  have h6 : ((2 : ℝ≥0∞) * 6 ^ p) ^ p⁻¹ = 2 ^ p⁻¹ * 6 := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, hrr]
  have hB : (2 ^ p * ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) * I) ^ p⁻¹ =
      2 * ENNReal.ofReal ((n : ℝ) ^ (p⁻¹ - 1 / 2)) * I ^ p⁻¹ := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, ENNReal.mul_rpow_of_nonneg _ _ hpi, hrr,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hpi, ← Real.rpow_mul hn'.le]
    congr 3
    field_simp
  calc (∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ^ p ∂μ) ^ p⁻¹
      ≤ (2 * 6 ^ p * ((3 ^ p * 16 * E) ^ p +
          2 ^ p * ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) * I)) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow h hpi
    _ = 2 ^ p⁻¹ * 6 * ((3 ^ p * 16 * E) ^ p +
          2 ^ p * ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) * I) ^ p⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpi, h6]
    _ ≤ 2 ^ p⁻¹ * 6 * ((((3 ^ p * 16 * E) ^ p) ^ p⁻¹) +
          (2 ^ p * ENNReal.ofReal ((n : ℝ) ^ (1 - p / 2)) * I) ^ p⁻¹) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ hpi (inv_le_one_of_one_le₀ hp)
    _ = _ := by rw [hrr, hB]

end EmpProcMoment

end EmpiricalProcess
