/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.QuantileMap

/-!
# The copula map (van der Vaart and Wellner (2023), §3.10.5.4)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023),
§3.10.5.4 "Copula Function", pp. 534–538: display (3.10.29) (p. 534), Lemma 3.10.30 (p. 535,
proof pp. 535–537) and Example 3.10.31 (pp. 537–538).

## Encoding

* The book's `ℝ̄` is replaced by arbitrary complete, densely ordered linear orders `X`, `Y` with
  the order topology (`EReal` is the book's case). The input space is `ℓ^∞(X × Y)`
  (`LInf (X × Y)`, uniform norm; the book: `D(ℝ̄²)`), the output space `ℓ^∞((0, 1)²)`
  (`LInf (Ioo 0 1 × Ioo 0 1)`).
* The marginals of `H` are `F(x) = H(x, ⊤)` and `G(y) = H(⊤, y)`, and the left-continuous
  quantile is `ordQuantile B u = inf {x : u ≤ B(x)}` (an infimum in a complete lattice, always
  defined). The map (3.10.29) is `copulaMap H (u, v) = H(F_H⁻¹(u), G_H⁻¹(v))`.
* The domain `copulaDomain X Y` is the set of all `H ∈ ℓ^∞(X × Y)` with
  `H(⊥, ⊤) = H(⊤, ⊥) = 0` and `H(⊤, ⊤) = 1`.
* The tangent set `copulaTangent F G` is the subspace of `h(x, y) = k(F(x), G(y))` with `k`
  continuous on `[0, 1]²`.
* The copula enters through `H(x, y) = C(F(x), G(y))` (Sklar's representation, which is part of
  the hypotheses of Lemma 3.10.30); `Ċ₁`, `Ċ₂` are given functions that are the partial
  derivatives of `C` (`HasDerivAt` of the sections).

## Main declarations

* **Lemma 3.10.30**: `hadamardDirDiff_copulaMap` (directional) and `hadamardDiff_copulaMap`
  (two-sided, through Fang and Santos (2019), Proposition 2.1): Hadamard differentiability of
  `copulaMap` at `H` on `copulaDomain X Y`, tangentially to `copulaTangent F G`, with derivative
  `copulaDeriv F G Ċ₁ Ċ₂ h (u, v) = h(F⁻¹(u), G⁻¹(v)) − Ċ₁(u, v) h(F⁻¹(u), ⊤) −
  Ċ₂(u, v) h(⊤, G⁻¹(v))`; the derivative is linear and `(1 + 2M)`-Lipschitz on the whole space
  (`norm_copulaDeriv_sub_le`, `continuous_copulaDeriv`, `isLinearOn_copulaDeriv`).
  `copulaMap_apply_eq_copula`: `φ(H) = C` on `(0, 1)²`.
* Steps of the proof: `abs_sub_le_of_ordQuantile` (the quantile estimate: if `B` is within `e`
  of a continuous `ψ` with `ψ(⊥) ≤ u + e` and `u − e ≤ ψ(⊤)`, then `|ψ(B⁻(u)) − u| ≤ e`; no
  monotonicity), `apply_ordQuantile_eq`, `exists_copula_mvt` (mean value step),
  `copula_partial_bound` and `copula_expansion` (part (iii) of the book's proof, stated p. 536,
  proved p. 537, including the treatment of the edges `u → 0, 1` through `a(0) = a(1) = 0`).
* The tangent set: `copulaTangent F G` is equal to the book's tangent set without the condition
  `h(F⁻¹(1), G⁻¹(1)) = 0` (continuous `h` constant on the flats of `F` and `G`):
  `mem_copulaTangent_of_continuous` and `continuous_of_mem_copulaTangent`;
  `isClosed_copulaTangent`.
* **Example 3.10.31** for a general estimator: `weakConv_copulaMap` (the delta method: if
  `r_n(ℍ_n − H) ⇝ L` with `L` tight and almost all paths in the tangent set, then
  `r_n(φ(ℍ_n) − C) ⇝ L ∘ φ'_H⁻¹`; for the empirical distribution function `ℍ_n` of an i.i.d.
  sample, `φ(ℍ_n)` is the empirical (pseudo) copula `ℂ_n`). The book's simplification of the
  limit (p. 538), `φ'_H(𝔾_H) = φ'_C(𝔾_C)` for `𝔾_H = 𝔾_C(F, G)`, holds pathwise:
  `copulaDeriv_eq_copulaDerivUnit`, `φ'_H(k(F, G)) = φ'_C(k)` with `φ'_C` the derivative at `C`
  as a map of functions on `[0, 1]²` (`copulaDerivUnit`).
* Non-vacuity: the uniform distribution on `[0, 1]²` on `EReal²` (`erealUnitCdf₂`), with the
  independence copula `C(u, v) = uv`.

## Deviations and generality

* The book's proof reduces to the copula `C` by the quantile transformation and then uses the
  chain rule with Lemma 3.10.24 (ii) and a composition step. The proof here is direct: the
  quantile estimate `abs_sub_le_of_ordQuantile` replaces Lemma 3.10.24 (ii) (not formalized in
  the library), and part (iii) of the book's proof is `copula_expansion`.
* Neither `H` nor `C` is required to be a distribution function or a copula. The three added
  assumptions below (continuity of `C` on `[0, 1]²`, `|Ċᵢ| ≤ M`, `F, G ∈ [0, 1]`) replace that,
  which is why none of them is derivable here. All hold for a genuine copula with `M = 1`.
* The domain is larger than the book's (cumulative distribution functions on `ℝ̄²` whose
  marginals give probability one to an open interval inside the convex hulls of the supports):
  no monotonicity or other distribution-function property of the perturbed `H` is used, only the
  values at the three corners `(⊥, ⊤)`, `(⊤, ⊥)`, `(⊤, ⊤)`.
* The tangent set is equal to the book's set without the condition `h(F⁻¹(1), G⁻¹(1)) = 0`
  (`mem_copulaTangent_of_continuous`, `continuous_of_mem_copulaTangent`): the condition holds
  automatically for the limits of admissible directions (as do `h(⊥, ⊤) = h(⊤, ⊥) = 0`, which
  the proof uses).
* Assumptions added to the book's statement, all of which hold for every copula `C` and every
  pair of continuous marginal distribution functions: `C` is continuous on `[0, 1]²`; the partial
  derivatives are bounded, `|Ċ₁| ≤ M` on `(0, 1) × [0, 1]` and `|Ċ₂| ≤ M` on `[0, 1] × (0, 1)`
  (the book derives the bound `M = 1` from the uniform marginals of `C`, p. 537; here `C` is only
  a function on `[0, 1]²` with `H = C(F, G)`, so the bound is assumed); `F`, `G` take values in
  `[0, 1]`. The book's continuity of the marginals is used as continuity on `X`, `Y`.

## Not formalized

* The empirical form of Example 3.10.31: the weak convergence `√n(ℍ_n − H) ⇝ 𝔾_H` in `ℓ^∞(ℝ̄²)` and
  the fact that almost all paths of `𝔾_H` lie in the tangent set are hypotheses of
  `weakConv_copulaMap`, and remain hypotheses of that theorem; the bivariate end-to-end result is
  proved separately, with `ℝ̄²` encoded as `Fin 2 → ℝ̄`, by `weakConv_empiricalCopulaPi` in
  `Statistics/CopulaMapPiEmpirical.lean`. The representation of the limit as `𝔾_C(φ̇_{u, v})` and
  its covariance (p. 538) are not formalized. The second route of p. 538 (the probability integral
  transform `(F(X_i), G(Y_i))` and the identity of the resulting empirical pseudo copula with `ℂ_n`)
  is not formalized. (Problems 3.10.13 (i), (iii) and 3.10.14 (Sklar's theorem, corrected
  distribution of `(F(X), G(Y))`) are in `Statistics/CopulaSklar.lean`, 3.10.15 (normal copula) in
  `Statistics/CopulaGaussian.lean`, 3.10.16 (Clayton copula) in `Statistics/CopulaClayton.lean`;
  Problem 3.10.13 (ii) in `Statistics/CopulaSklarConverse.lean`, and the extension to dimension
  `> 2`, Problem 3.10.17, in `Statistics/CopulaMapPi.lean`.) The remarks on the nonuniqueness of
  copulas (pp. 534–535) and the smooth-case formula for `Ċ₁`, `Ċ₂` (p. 537) are not formalized.
* The other examples of §3.10.5 are in other files: the product integral and Kaplan–Meier
  (§3.10.5.5, Lemma 3.10.32 and Example 3.10.33; `Statistics/ProductIntegral.lean`,
  `Statistics/ProductIntegralMap.lean`, `Statistics/KaplanMeier.lean`, with the parts not
  formalized listed in `Statistics/DeltaMethod.lean`) and multivariate trimming (§3.10.5.6,
  Lemma 3.10.34, Example 3.10.35 and Problem 3.10.11; `Statistics/TrimmingMap.lean`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric

section OrdQuantile

variable {X : Type*} [CompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
  [DenselyOrdered X]

/-- The left-continuous quantile `B⁻(u) = inf {x : u ≤ B(x)}` of a real function on a complete
linear order (display (3.10.29), p. 534, with `X = ℝ̄`; the infimum always exists). -/
noncomputable def ordQuantile (B : X → ℝ) (u : ℝ) : X := sInf {x | u ≤ B x}

/-- **The quantile estimate** behind Lemma 3.10.30: if `B` is within `e` of a continuous `ψ` and
`ψ(⊥) ≤ u + e`, `u − e ≤ ψ(⊤)`, then `ψ` at the quantile `B⁻(u)` is within `e` of `u`. No
monotonicity of `B` or `ψ` is needed. -/
theorem abs_sub_le_of_ordQuantile {B ψ : X → ℝ} (hψ : Continuous ψ) {e u : ℝ}
    (hB : ∀ x, |B x - ψ x| ≤ e) (hbot : ψ ⊥ ≤ u + e) (htop : u - e ≤ ψ ⊤) :
    |ψ (ordQuantile B u) - u| ≤ e := by
  set ξ := ordQuantile B u with hξ
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    have hlt' : ψ ξ < u - e := by linarith
    rcases eq_or_lt_of_le (le_top : ξ ≤ ⊤) with h | h
    · rw [h] at hlt'; linarith
    · have hmem : {x | ψ x < u - e} ∈ 𝓝 ξ :=
        hψ.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt')
      obtain ⟨y, hy, hsub⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨⊤, h⟩
      obtain ⟨x, hx, hxy⟩ := sInf_lt_iff.1 hy
      have hξx : ξ ≤ x := sInf_le hx
      have h1 : ψ x < u - e := hsub ⟨hξx, hxy⟩
      have h2 := (abs_le.1 (hB x)).2
      have h3 : u ≤ B x := hx
      linarith
  · by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ ξ) with h | h
    · rw [← h] at hlt; linarith
    · have hmem : {x | u + e < ψ x} ∈ 𝓝 ξ :=
        hψ.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (show u + e < ψ ξ by linarith))
      obtain ⟨z, hz, hsub⟩ := exists_Ioc_subset_of_mem_nhds hmem ⟨⊥, h⟩
      obtain ⟨x, hzx, hxξ⟩ := exists_between hz
      have h1 : u + e < ψ x := hsub ⟨hzx, hxξ.le⟩
      have hx : ¬ u ≤ B x := fun hx =>
        absurd (sInf_le (s := {x | u ≤ B x}) hx : ξ ≤ x) (not_le.2 hxξ)
      have h2 := (abs_le.1 (hB x)).1
      linarith

/-- At a continuous `B` with `B(⊥) ≤ u ≤ B(⊤)`, `B(B⁻(u)) = u`. -/
theorem apply_ordQuantile_eq {B : X → ℝ} (hB : Continuous B) {u : ℝ} (h0 : B ⊥ ≤ u)
    (h1 : u ≤ B ⊤) : B (ordQuantile B u) = u := by
  have := abs_sub_le_of_ordQuantile (B := B) hB (e := 0) (u := u) (fun x => by simp)
    (by linarith) (by linarith)
  have := abs_nonpos_iff.1 this
  linarith

end OrdQuantile

section CopulaExpansion

/-- The mean value step in the first coordinate: for `u, p ∈ [0, 1]`, `q ∈ [0, 1]`, there is
`c ∈ (0, 1)` within `|p − u|` of `u` with `C(p, q) − C(u, q) = Ċ₁(c, q)(p − u)` (any `c` works
when `p = u`). -/
theorem exists_copula_mvt {C C₁ : ℝ × ℝ → ℝ} (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    {u p q : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpu : p ≠ u) :
    ∃ c ∈ Ioo (0 : ℝ) 1, |c - u| ≤ |p - u| ∧ C (p, q) - C (u, q) = C₁ (c, q) * (p - u) := by
  have hcont : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ContinuousOn (fun s => C (s, q)) (Icc a b) := fun a b ha hb =>
    hC.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs =>
      ⟨⟨ha.1.trans hs.1, hs.2.trans hb.2⟩, hq⟩
  rcases lt_or_gt_of_ne hpu with h | h
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => C (s, q)) (fun s => C₁ (s, q)) h
      (hcont p u hp hu) fun s hs => hd s ⟨hp.1.trans_lt hs.1, hs.2.trans_le hu.2⟩ q hq
    refine ⟨c, ⟨hp.1.trans_lt hc.1, hc.2.trans_le hu.2⟩, ?_, ?_⟩
    · rw [abs_of_neg (by linarith [hc.2] : c - u < 0), abs_of_neg (by linarith : p - u < 0)]
      linarith [hc.1]
    · rw [hcd]
      field_simp
      ring
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => C (s, q)) (fun s => C₁ (s, q)) h
      (hcont u p hu hp) fun s hs => hd s ⟨hu.1.trans_lt hs.1, hs.2.trans_le hp.2⟩ q hq
    refine ⟨c, ⟨hu.1.trans_lt hc.1, hc.2.trans_le hp.2⟩, ?_, ?_⟩
    · rw [abs_of_pos (by linarith [hc.1] : 0 < c - u), abs_of_pos (by linarith : 0 < p - u)]
      linarith [hc.2]
    · rw [hcd]
      field_simp

/-- **The one-coordinate expansion** in the proof of Lemma 3.10.30 (p. 537): with `Ċ₁`
continuous on `(0, 1) × [0, 1]` and bounded by `M` there, and `a` continuous on `[0, 1]` with
`a(0) = a(1) = 0` (the book's `𝔼₀`), `(C(p, q) − C(u, q))/t → Ċ₁(u, v) a(u)` uniformly in
`u ∈ (0, 1)`, `v ∈ [0, 1]`, as `t ↓ 0`, `(p − u)/t → a(u)` and `q → v`. -/
theorem copula_partial_bound {C C₁ : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {M : ℝ}
    (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    (hc : ContinuousOn C₁ (Ioo 0 1 ×ˢ Icc 0 1))
    (hM : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (ha : ContinuousOn a (Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, |q - v| ≤ δ → |(p - u) / t - a u| ≤ δ →
      |(C (p, q) - C (u, q)) / t - C₁ (u, v) * a u| ≤ ε := by
  intro ε hε
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hK' : ∀ x ∈ Icc (0 : ℝ) 1, |a x| ≤ K := fun x hx => by
    rw [← Real.norm_eq_abs]; exact hK x hx
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK' 0 ⟨le_rfl, zero_le_one⟩)
  set η' := ε / (3 * (2 * M + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hη'e : 6 * M * η' + 3 * η' = ε := by rw [hη']; field_simp; ring
  obtain ⟨ρ₀, hρ₀, hρ₀a⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous ha) η' hη'0
  set ρ := min ρ₀ (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hedge : ∀ u ∈ Icc (0 : ℝ) 1, (u < ρ ∨ 1 - ρ < u) → |a u| < η' := by
    intro u hu h
    rcases h with h | h
    · have := hρ₀a u hu 0 ⟨le_rfl, zero_le_one⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith)
      rwa [Real.dist_eq, ha0, sub_zero] at this
    · have := hρ₀a u hu 1 ⟨zero_le_one, le_rfl⟩
        (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]; linarith)
      rwa [Real.dist_eq, ha1, sub_zero] at this
  set S := Icc (ρ / 2) (1 - ρ / 2) ×ˢ Icc (0 : ℝ) 1 with hS
  have hSsub : S ⊆ Ioo 0 1 ×ˢ Icc 0 1 := fun x hx =>
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  set η := ε / (3 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηe : 3 * η * K + 3 * η = ε := by rw [hη]; field_simp
  obtain ⟨γ, hγ, hγC⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hc.mono hSsub)) η hη0
  set m := min (γ / 2) (ρ / 2) with hm
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  set δ := min (min 1 (ε / (3 * (M + 1)))) (m / (K + 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδM : M * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (3 * (M + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hδK : δ * (K + 1) < m := by
    have h1 : δ ≤ m / (K + 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨δ, hδ0, fun t ht htδ u hu v hv p hp q hq hqv hpu => ?_⟩
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hau : |a u| ≤ K := hK' u hu'
  have hpu' : |p - u| ≤ δ * (K + 1) := by
    have h1 : |(p - u) / t| ≤ K + δ := by
      have := abs_sub_abs_le_abs_sub ((p - u) / t) (a u); linarith
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h1
    calc |p - u| ≤ (K + δ) * t := h1
      _ ≤ (K + 1) * δ := mul_le_mul (by linarith) htδ ht.le (by linarith)
      _ = δ * (K + 1) := by ring
  by_cases hpu0 : p = u
  · subst hpu0
    simp only [sub_self, zero_div, zero_sub, abs_neg] at hpu ⊢
    rw [abs_mul]
    calc |C₁ (p, v)| * |a p| ≤ M * δ := mul_le_mul (hM p hu v hv) hpu (abs_nonneg _) hM0
      _ ≤ ε := by linarith
  obtain ⟨c, hc, hcu, hmv⟩ := exists_copula_mvt hC hd hu' hp hq hpu0
  rw [hmv]
  have e : C₁ (c, q) * (p - u) / t - C₁ (u, v) * a u =
      C₁ (c, q) * ((p - u) / t - a u) + (C₁ (c, q) - C₁ (u, v)) * a u := by ring
  rw [e]
  have h1 : |C₁ (c, q) * ((p - u) / t - a u)| ≤ ε / 3 := by
    rw [abs_mul]
    calc _ ≤ M * δ := mul_le_mul (hM c hc q hq) hpu (abs_nonneg _) hM0
      _ ≤ ε / 3 := hδM
  have h2 : |(C₁ (c, q) - C₁ (u, v)) * a u| ≤ ε / 3 := by
    rw [abs_mul]
    by_cases hmid : u < ρ ∨ 1 - ρ < u
    · have hae := hedge u hu' hmid
      have hdiff : |C₁ (c, q) - C₁ (u, v)| ≤ 2 * M := by
        have := abs_sub (C₁ (c, q)) (C₁ (u, v)); linarith [hM c hc q hq, hM u hu v hv]
      calc _ ≤ 2 * M * η' := mul_le_mul hdiff hae.le (abs_nonneg _) (by positivity)
        _ ≤ ε / 3 := by nlinarith
    · push Not at hmid
      have hmγ : m ≤ γ / 2 := min_le_left _ _
      have hmρ : m ≤ ρ / 2 := min_le_right _ _
      have hcu' : |c - u| < m := hcu.trans_lt (hpu'.trans_lt hδK)
      have hδγ : δ < γ := by nlinarith
      have hcS : (c, q) ∈ S :=
        ⟨⟨by linarith [(abs_lt.1 hcu').1], by linarith [(abs_lt.1 hcu').2]⟩, hq⟩
      have huS : (u, v) ∈ S := ⟨⟨by linarith, by linarith⟩, hv⟩
      have hdist : dist (c, q) (u, v) < γ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (by linarith) (by linarith)
      have := hγC (c, q) hcS (u, v) huS hdist
      rw [Real.dist_eq] at this
      calc _ ≤ η * K := mul_le_mul this.le hau (abs_nonneg _) hη0.le
        _ ≤ ε / 3 := by nlinarith
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add h1 h2
    _ ≤ ε := by linarith

/-- **The two-coordinate expansion** in the proof of Lemma 3.10.30 (part (iii), stated p. 536,
proved p. 537): under
the hypotheses on the partial derivatives, `(C(p, q) − C(u, v))/t → Ċ₁(u, v) a(u) + Ċ₂(u, v) b(v)`
uniformly in `(u, v) ∈ (0, 1)²` as `t ↓ 0`, `(p − u)/t → a(u)` and `(q − v)/t → b(v)`, for `a, b`
continuous on `[0, 1]` and vanishing at `0` and `1`. -/
theorem copula_expansion {C C₁ C₂ : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {M : ℝ}
    (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    (hd₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => C (w, s)) (C₂ (w, s)) s)
    (hc₁ : ContinuousOn C₁ (Ioo 0 1 ×ˢ Icc 0 1)) (hc₂ : ContinuousOn C₂ (Icc 0 1 ×ˢ Ioo 0 1))
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |C₂ (w, s)| ≤ M)
    (ha : ContinuousOn a (Icc 0 1)) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hb : ContinuousOn b (Icc 0 1)) (hb0 : b 0 = 0) (hb1 : b 1 = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, |(p - u) / t - a u| ≤ δ →
      |(q - v) / t - b v| ≤ δ →
      |(C (p, q) - C (u, v)) / t - (C₁ (u, v) * a u + C₂ (u, v) * b v)| ≤ ε := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := copula_partial_bound hC hd₁ hc₁ hM₁ ha ha0 ha1 (ε / 2) (by positivity)
  have hCs : ContinuousOn (fun z : ℝ × ℝ => C z.swap) (Icc 0 1 ×ˢ Icc 0 1) :=
    hC.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩
  have hc₂s : ContinuousOn (fun z : ℝ × ℝ => C₂ z.swap) (Ioo 0 1 ×ˢ Icc 0 1) :=
    hc₂.comp continuous_swap.continuousOn fun z hz => ⟨hz.2, hz.1⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := copula_partial_bound (C := fun z => C z.swap)
    (C₁ := fun z => C₂ z.swap) hCs (fun s hs w hw => hd₂ w hw s hs) hc₂s
    (fun s hs w hw => hM₂ w hw s hs) hb hb0 hb1 (ε / 2) (by positivity)
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  set K := max Kb 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set δ := min (min δ₁ δ₂) (min 1 (δ₁ / (K + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min one_pos (by positivity))
  have hδδ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδδ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ * (K + 1) ≤ δ₁ := by
    have h1 : δ ≤ δ₁ / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h1
  refine ⟨δ, hδ0, fun t ht htδ u hu v hv p hp q hq hpu hqv => ?_⟩
  have hbv : |b v| ≤ K := by
    rw [← Real.norm_eq_abs]; exact (hKb v (Ioo_subset_Icc_self hv)).trans (le_max_left _ _)
  have hqv' : |q - v| ≤ δ₁ := by
    have h1 : |(q - v) / t| ≤ K + δ := by
      have := abs_sub_abs_le_abs_sub ((q - v) / t) (b v); linarith
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht] at h1
    calc |q - v| ≤ (K + δ) * t := h1
      _ ≤ (K + 1) * δ := mul_le_mul (by linarith) htδ ht.le (by linarith)
      _ = δ * (K + 1) := by ring
      _ ≤ δ₁ := hδK
  have e1 := h₁ t ht (htδ.trans hδδ₁) u hu v (Ioo_subset_Icc_self hv) p hp q hq hqv'
    (hpu.trans hδδ₁)
  have e2 := h₂ t ht (htδ.trans hδδ₂) v hv u (Ioo_subset_Icc_self hu) q hq u
    (Ioo_subset_Icc_self hu) (by rw [sub_self, abs_zero]; exact hδ₂.le) (hqv.trans hδδ₂)
  simp only [Prod.swap_prod_mk] at e2
  have e : (C (p, q) - C (u, v)) / t - (C₁ (u, v) * a u + C₂ (u, v) * b v) =
      ((C (p, q) - C (u, q)) / t - C₁ (u, v) * a u) +
        ((C (u, q) - C (u, v)) / t - C₂ (u, v) * b v) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add e1 e2
    _ = ε := by ring

end CopulaExpansion

section CopulaMap

variable {X Y : Type*} [CompleteLinearOrder X] [CompleteLinearOrder Y]

/-- **The (pseudo) copula map** (3.10.29), p. 534: `φ(H)(u, v) = H(F⁻¹(u), G⁻¹(v))` for
`(u, v) ∈ (0, 1)²`, with the marginals `F(x) = H(x, ⊤)`, `G(y) = H(⊤, y)` and left-continuous
quantiles `ordQuantile`. -/
noncomputable def copulaMap (H : LInf (X × Y)) : LInf (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => H (ordQuantile (fun x => H (x, ⊤)) z.1, ordQuantile (fun y => H (⊤, y)) z.2)

theorem copulaMap_apply (H : LInf (X × Y)) (z : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :
    copulaMap H z =
      H (ordQuantile (fun x => H (x, ⊤)) z.1, ordQuantile (fun y => H (⊤, y)) z.2) :=
  linfOfFun_apply (M := ‖H‖) (fun _ => abs_apply_le_norm H _) z

/-- The domain of the copula map: bounded `H` on `X × Y` with `H(⊥, ⊤) = H(⊤, ⊥) = 0` and
`H(⊤, ⊤) = 1` (it contains all bivariate distribution functions on `ℝ̄²`). -/
def copulaDomain (X Y : Type*) [CompleteLinearOrder X] [CompleteLinearOrder Y] :
    Set (LInf (X × Y)) :=
  {H | H (⊥, ⊤) = 0 ∧ H (⊤, ⊥) = 0 ∧ H (⊤, ⊤) = 1}

/-- The tangent set of Lemma 3.10.30: the functions `h(x, y) = k(F(x), G(y))` with `k`
continuous on `[0, 1]²` (the book's continuous `h` that are constant on the flats of `F` and `G`,
`h = h(F₊⁻¹ ∘ F, G₊⁻¹ ∘ G)`, p. 535). A subspace of `ℓ^∞(X × Y)`. -/
def copulaTangent (F : X → ℝ) (G : Y → ℝ) : Submodule ℝ (LInf (X × Y)) where
  carrier := {h | ∃ k : ℝ × ℝ → ℝ, ContinuousOn k (Icc 0 1 ×ˢ Icc 0 1) ∧
    ∀ x y, h (x, y) = k (F x, G y)}
  add_mem' := by
    rintro a b ⟨k, hk, hak⟩ ⟨l, hl, hbl⟩
    exact ⟨k + l, hk.add hl, fun x y => by
      rw [FunLike.coe_add, Pi.add_apply, hak, hbl, Pi.add_apply]⟩
  zero_mem' := ⟨0, continuousOn_const, fun x y => by rw [FunLike.coe_zero]; rfl⟩
  smul_mem' := by
    rintro c a ⟨k, hk, hak⟩
    exact ⟨c • k, hk.const_smul c, fun x y => by
      rw [FunLike.coe_smul, Pi.smul_apply, hak, Pi.smul_apply]⟩

/-- **The derivative** of Lemma 3.10.30:
`φ'(h)(u, v) = h(F⁻¹(u), G⁻¹(v)) − Ċ₁(u, v) h(F⁻¹(u), ⊤) − Ċ₂(u, v) h(⊤, G⁻¹(v))` (the book
writes `G⁻¹(1)`, `F⁻¹(1)` for `⊤`; the values agree on the tangent set). -/
noncomputable def copulaDeriv (F : X → ℝ) (G : Y → ℝ) (C₁ C₂ : ℝ × ℝ → ℝ) (h : LInf (X × Y)) :
    LInf (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => h (ordQuantile F z.1, ordQuantile G z.2) -
    C₁ ((z.1 : ℝ), (z.2 : ℝ)) * h (ordQuantile F z.1, ⊤) -
    C₂ ((z.1 : ℝ), (z.2 : ℝ)) * h (⊤, ordQuantile G z.2)

variable {F : X → ℝ} {G : Y → ℝ} {C C₁ C₂ : ℝ × ℝ → ℝ} {M : ℝ}

theorem copulaDeriv_apply (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₂ (s, w)| ≤ M) (h : LInf (X × Y))
    (z : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :
    copulaDeriv F G C₁ C₂ h z = h (ordQuantile F z.1, ordQuantile G z.2) -
      C₁ ((z.1 : ℝ), (z.2 : ℝ)) * h (ordQuantile F z.1, ⊤) -
      C₂ ((z.1 : ℝ), (z.2 : ℝ)) * h (⊤, ordQuantile G z.2) := by
  refine linfOfFun_apply (M := ‖h‖ + M * ‖h‖ + M * ‖h‖) (fun w => ?_) z
  have e1 := abs_apply_le_norm h (ordQuantile F w.1, ordQuantile G w.2)
  have e2 := abs_apply_le_norm h (ordQuantile F w.1, ⊤)
  have e3 := abs_apply_le_norm h (⊤, ordQuantile G w.2)
  have m1 := hM₁ w.1 w.1.2 w.2 w.2.2
  have m2 := hM₂ w.1 w.1.2 w.2 w.2.2
  have f2 : |C₁ ((w.1 : ℝ), (w.2 : ℝ)) * h (ordQuantile F w.1, ⊤)| ≤ M * ‖h‖ := by
    rw [abs_mul]; exact mul_le_mul m1 e2 (abs_nonneg _) ((abs_nonneg _).trans m1)
  have f3 : |C₂ ((w.1 : ℝ), (w.2 : ℝ)) * h (⊤, ordQuantile G w.2)| ≤ M * ‖h‖ := by
    rw [abs_mul]; exact mul_le_mul m2 e3 (abs_nonneg _) ((abs_nonneg _).trans m2)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ |h (ordQuantile F w.1, ordQuantile G w.2)| +
        |C₁ ((w.1 : ℝ), (w.2 : ℝ)) * h (ordQuantile F w.1, ⊤)| +
        |C₂ ((w.1 : ℝ), (w.2 : ℝ)) * h (⊤, ordQuantile G w.2)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ _ := by linarith

/-- The derivative is `(1 + 2M)`-Lipschitz on all of `ℓ^∞(X × Y)`. -/
theorem norm_copulaDeriv_sub_le
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₂ (s, w)| ≤ M) (h h' : LInf (X × Y)) :
    ‖copulaDeriv F G C₁ C₂ h - copulaDeriv F G C₁ C₂ h'‖ ≤ (1 + 2 * M) * ‖h - h'‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM₁ (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩)
  refine lp.norm_le_of_forall_le (by positivity) fun w => ?_
  rw [FunLike.coe_sub, Pi.sub_apply, copulaDeriv_apply hM₁ hM₂, copulaDeriv_apply hM₁ hM₂,
    Real.norm_eq_abs]
  have e1 := abs_apply_sub_le h h' (ordQuantile F w.1, ordQuantile G w.2)
  have e2 := abs_apply_sub_le h h' (ordQuantile F w.1, ⊤)
  have e3 := abs_apply_sub_le h h' (⊤, ordQuantile G w.2)
  have m1 := hM₁ w.1 w.1.2 w.2 w.2.2
  have m2 := hM₂ w.1 w.1.2 w.2 w.2.2
  set c₁ := C₁ ((w.1 : ℝ), (w.2 : ℝ))
  set c₂ := C₂ ((w.1 : ℝ), (w.2 : ℝ))
  have e : h (ordQuantile F w.1, ordQuantile G w.2) - c₁ * h (ordQuantile F w.1, ⊤) -
      c₂ * h (⊤, ordQuantile G w.2) - (h' (ordQuantile F w.1, ordQuantile G w.2) -
      c₁ * h' (ordQuantile F w.1, ⊤) - c₂ * h' (⊤, ordQuantile G w.2)) =
      (h (ordQuantile F w.1, ordQuantile G w.2) - h' (ordQuantile F w.1, ordQuantile G w.2)) -
      c₁ * (h (ordQuantile F w.1, ⊤) - h' (ordQuantile F w.1, ⊤)) -
      c₂ * (h (⊤, ordQuantile G w.2) - h' (⊤, ordQuantile G w.2)) := by ring
  rw [e]
  set d₁ := h (ordQuantile F w.1, ordQuantile G w.2) - h' (ordQuantile F w.1, ordQuantile G w.2)
  set d₂ := h (ordQuantile F w.1, ⊤) - h' (ordQuantile F w.1, ⊤)
  set d₃ := h (⊤, ordQuantile G w.2) - h' (⊤, ordQuantile G w.2)
  have f2 : |c₁ * d₂| ≤ M * ‖h - h'‖ := by
    rw [abs_mul]; exact mul_le_mul m1 e2 (abs_nonneg _) hM0
  have f3 : |c₂ * d₃| ≤ M * ‖h - h'‖ := by
    rw [abs_mul]; exact mul_le_mul m2 e3 (abs_nonneg _) hM0
  calc |d₁ - c₁ * d₂ - c₂ * d₃| ≤ |d₁ - c₁ * d₂| + |c₂ * d₃| := abs_sub _ _
    _ ≤ |d₁| + |c₁ * d₂| + |c₂ * d₃| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (1 + 2 * M) * ‖h - h'‖ := by linarith

theorem continuous_copulaDeriv
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₂ (s, w)| ≤ M) :
    Continuous (copulaDeriv F G C₁ C₂ : LInf (X × Y) → _) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM₁ (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩)
  refine Metric.continuous_iff.2 fun b ε hε => ⟨ε / (1 + 2 * M), by positivity, fun c hc => ?_⟩
  rw [dist_eq_norm] at hc ⊢
  calc _ ≤ (1 + 2 * M) * ‖c - b‖ := norm_copulaDeriv_sub_le hM₁ hM₂ c b
    _ < (1 + 2 * M) * (ε / (1 + 2 * M)) := mul_lt_mul_of_pos_left hc (by positivity)
    _ = ε := by field_simp

theorem isLinearOn_copulaDeriv
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₂ (s, w)| ≤ M)
    (D₀ : Set (LInf (X × Y))) : IsLinearOn (copulaDeriv F G C₁ C₂) D₀ := by
  refine ⟨fun x _ y _ => ?_, fun c x _ => ?_⟩
  · ext w
    simp only [FunLike.coe_add, Pi.add_apply, copulaDeriv_apply hM₁ hM₂]
    ring
  · ext w
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, copulaDeriv_apply hM₁ hM₂]
    ring

variable [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [TopologicalSpace Y]
  [OrderTopology Y] [DenselyOrdered Y]

/-- **Lemma 3.10.30** (vdV&W (2023), p. 535), general form: the copula map
`H ↦ H(F_H⁻¹, G_H⁻¹)` from `ℓ^∞(X × Y)` to `ℓ^∞((0, 1)²)` is Hadamard directionally
differentiable at `H` on the domain `copulaDomain X Y` tangentially to `copulaTangent F G`, with
derivative `φ'_H(h)(u, v) = h(F⁻¹(u), G⁻¹(v)) − Ċ₁(u, v) h(F⁻¹(u), ⊤) − Ċ₂(u, v) h(⊤, G⁻¹(v))`
(`copulaDeriv`). Hypotheses: `H(x, y) = C(F(x), G(y))` with continuous marginals
`F = H(·, ⊤)`, `G = H(⊤, ·)` taking values in `[0, 1]`, `H ∈ copulaDomain X Y`, `C` continuous on
`[0, 1]²`, partial derivatives `Ċ₁` on `(0, 1) × [0, 1]` and `Ċ₂` on `[0, 1] × (0, 1)` that are
continuous and bounded there. `X`, `Y` are complete, densely ordered linear orders with the order
topology (the book: `X = Y = ℝ̄`). -/
theorem hadamardDirDiff_copulaMap {H : LInf (X × Y)}
    (hF : ∀ x, H (x, ⊤) = F x) (hG : ∀ y, H (⊤, y) = G y)
    (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1)
    (hH : H ∈ copulaDomain X Y) (hHC : ∀ x y, H (x, y) = C (F x, G y))
    (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    (hd₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => C (w, s)) (C₂ (w, s)) s)
    (hc₁ : ContinuousOn C₁ (Ioo 0 1 ×ˢ Icc 0 1)) (hc₂ : ContinuousOn C₂ (Icc 0 1 ×ˢ Ioo 0 1))
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |C₂ (w, s)| ≤ M) :
    HadamardDirDiff copulaMap (copulaDomain X Y) H (copulaTangent F G)
      (copulaDeriv F G C₁ C₂) := by
  obtain ⟨hH1, hH2, hH3⟩ := hH
  have hF0 : F ⊥ = 0 := by rw [← hF]; exact hH1
  have hF1 : F ⊤ = 1 := by rw [← hF]; exact hH3
  have hG0 : G ⊥ = 0 := by rw [← hG]; exact hH2
  have hG1 : G ⊤ = 1 := by rw [← hG]; exact hH3
  have hM₁' : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₁ (s, w)| ≤ M :=
    fun s hs w hw => hM₁ s hs w (Ioo_subset_Icc_self hw)
  have hM₂' : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, |C₂ (s, w)| ≤ M :=
    fun s hs w hw => hM₂ s (Ioo_subset_Icc_self hs) w hw
  refine ⟨(continuous_copulaDeriv hM₁' hM₂').continuousOn,
    fun t h h₀ hh₀ ht ht0 hh hdom => ?_⟩
  obtain ⟨k, hk, hkh⟩ := hh₀
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the directions vanish at the corners `(⊥, ⊤)`, `(⊤, ⊥)`, `(⊤, ⊤)`
  have hcorner : ∀ n, h n (⊥, ⊤) = 0 ∧ h n (⊤, ⊥) = 0 ∧ h n (⊤, ⊤) = 0 := by
    intro n
    obtain ⟨d1, d2, d3⟩ := hdom n
    rw [linf_add_smul_apply] at d1 d2 d3
    rw [hH1, zero_add] at d1
    rw [hH2, zero_add] at d2
    rw [hH3, add_eq_left] at d3
    exact ⟨(mul_eq_zero.1 d1).resolve_left (ht n).ne',
      (mul_eq_zero.1 d2).resolve_left (ht n).ne', (mul_eq_zero.1 d3).resolve_left (ht n).ne'⟩
  have hlim : ∀ z, (∀ n, h n z = 0) → h₀ z = 0 := fun z hz =>
    tendsto_nhds_unique (tendsto_apply_of_tendsto_linf hh z)
      (by simp only [hz]; exact tendsto_const_nhds)
  have hk01 : k (0, 1) = 0 := by
    have := hlim (⊥, ⊤) fun n => (hcorner n).1
    rwa [hkh, hF0, hG1] at this
  have hk10 : k (1, 0) = 0 := by
    have := hlim (⊤, ⊥) fun n => (hcorner n).2.1
    rwa [hkh, hF1, hG0] at this
  have hk11 : k (1, 1) = 0 := by
    have := hlim (⊤, ⊤) fun n => (hcorner n).2.2
    rwa [hkh, hF1, hG1] at this
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Kk, hKk⟩ := hsq.exists_bound_of_continuousOn hk
  set K := max Kk 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hkK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |k z| ≤ K := fun z hz => by
    rw [← Real.norm_eq_abs]; exact (hKk z hz).trans (le_max_left _ _)
  have hkuc := Metric.uniformContinuousOn_iff.1 (hsq.uniformContinuousOn_of_continuous hk)
  -- the directions of the marginals, `a(u) = −k(u, 1)` and `b(v) = −k(1, v)`
  have ha : ContinuousOn (fun u => -k (u, 1)) (Icc 0 1) :=
    (hk.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, h01⟩).neg
  have hb : ContinuousOn (fun v => -k (1, v)) (Icc 0 1) :=
    (hk.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨h01, hv⟩).neg
  have hexp := copula_expansion hC hd₁ hd₂ hc₁ hc₂ hM₁ hM₂ ha (by simp [hk01])
    (by simp [hk11]) hb (by simp [hk10]) (by simp [hk11])
  have hFξ : ∀ u ∈ Icc (0 : ℝ) 1, F (ordQuantile F u) = u := fun u hu =>
    apply_ordQuantile_eq hFc (by rw [hF0]; exact hu.1) (by rw [hF1]; exact hu.2)
  have hGη : ∀ v ∈ Icc (0 : ℝ) 1, G (ordQuantile G v) = v := fun v hv =>
    apply_ordQuantile_eq hGc (by rw [hG0]; exact hv.1) (by rw [hG1]; exact hv.2)
  have hkF : Continuous fun x => k (F x, 1) :=
    hk.comp_continuous (hFc.prodMk continuous_const) fun x => ⟨hF01 x, h01⟩
  have hkG : Continuous fun y => k (1, G y) :=
    hk.comp_continuous (continuous_const.prodMk hGc) fun y => ⟨h01, hG01 y⟩
  have hnorm : Tendsto (fun n => ‖h n - h₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hh
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδe⟩ := hexp (ε / 4) (by positivity)
  obtain ⟨γ, hγ, hγk⟩ := hkuc (min (δ / 2) (ε / 4)) (lt_min (by positivity) (by positivity))
  have hev := (ht0.eventually (gt_mem_nhds (show (0 : ℝ) < min δ (γ / (K + 1)) from
    lt_min hδ (by positivity)))).and (hnorm.eventually (gt_mem_nhds
      (show (0 : ℝ) < min 1 (min (δ / 2) (ε / 4)) from
        lt_min one_pos (lt_min (by positivity) (by positivity)))))
  refine hev.mono fun n ⟨htn, hhn⟩ => ?_
  have hs0 : 0 < t n := ht n
  set s := t n with hs
  set e := ‖h n - h₀‖ with he
  have he0 : 0 ≤ e := norm_nonneg _
  have hsδ : s ≤ δ := (htn.trans_le (min_le_left _ _)).le
  have hsγ : s * (K + 1) < γ := by
    have := htn.trans_le (min_le_right _ _); rwa [lt_div_iff₀ (by positivity)] at this
  have he1 : e < 1 := hhn.trans_le (min_le_left _ _)
  have heδ : e < δ / 2 := hhn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heε : e < ε / 4 := hhn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdiff : ∀ z, |h n z - h₀ z| ≤ e := fun z => abs_apply_sub_le _ _ z
  -- the marginal step: from `|p + s c(p) − u| ≤ s e` to `|p − u| < γ` and
  -- `|(p − u)/s + c(u)| ≤ δ`
  have hmarg : ∀ c : ℝ → ℝ, (∀ p ∈ Icc (0 : ℝ) 1, |c p| ≤ K) →
      (∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |p - u| < γ →
        |c p - c u| < min (δ / 2) (ε / 4)) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, |p + s * c p - u| ≤ s * e →
        |p - u| < γ ∧ |(p - u) / s - -c u| ≤ δ := by
    intro c hcK hcuc u hu p hp hpu
    have hpu' : |p - u| < γ := by
      have h1 : |p - u| ≤ s * e + s * |c p| := by
        have := abs_sub (p + s * c p - u) (s * c p)
        rw [show p + s * c p - u - s * c p = p - u by ring, abs_mul, abs_of_pos hs0] at this
        linarith
      have h2 : s * e + s * |c p| ≤ s * (K + 1) := by
        nlinarith [hcK p hp]
      linarith
    refine ⟨hpu', ?_⟩
    have e1 : (p - u) / s - -c u = (p + s * c p - u) / s + (c u - c p) := by
      field_simp; ring
    rw [e1]
    have f1 : |(p + s * c p - u) / s| ≤ e := by
      rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]; linarith
    have f2 : |c u - c p| < δ / 2 := by
      rw [abs_sub_comm]; exact (hcuc p hp u hu hpu').trans_le (min_le_left _ _)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ δ := by linarith
  have hkuc1 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |p - u| < γ →
      |k (p, 1) - k (u, 1)| < min (δ / 2) (ε / 4) := fun p hp u hu hpu => by
    have := hγk (p, 1) ⟨hp, h01⟩ (u, 1) ⟨hu, h01⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hpu hγ)
    rwa [Real.dist_eq] at this
  have hkuc2 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |p - u| < γ →
      |k (1, p) - k (1, u)| < min (δ / 2) (ε / 4) := fun p hp u hu hpu => by
    have := hγk (1, p) ⟨h01, hp⟩ (1, u) ⟨h01, hu⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hγ hpu)
    rwa [Real.dist_eq] at this
  -- the quantile estimates for the perturbed marginals
  have hq1 : ∀ u ∈ Icc (0 : ℝ) 1,
      |F (ordQuantile (fun x => F x + s * h n (x, ⊤)) u) +
        s * k (F (ordQuantile (fun x => F x + s * h n (x, ⊤)) u), 1) - u| ≤ s * e := by
    intro u hu
    refine abs_sub_le_of_ordQuantile (ψ := fun x => F x + s * k (F x, 1))
      (hFc.add (continuous_const.mul hkF)) (fun x => ?_)
      (by show F ⊥ + s * k (F ⊥, 1) ≤ _; rw [hF0, hk01, mul_zero, add_zero]; nlinarith [hu.1])
      (by show _ ≤ F ⊤ + s * k (F ⊤, 1); rw [hF1, hk11, mul_zero, add_zero]; nlinarith [hu.2])
    have := hdiff (x, ⊤)
    rw [hkh, hG1] at this
    rw [show F x + s * h n (x, ⊤) - (F x + s * k (F x, 1)) = s * (h n (x, ⊤) - k (F x, 1)) by
      ring, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left this hs0.le
  have hq2 : ∀ v ∈ Icc (0 : ℝ) 1,
      |G (ordQuantile (fun y => G y + s * h n (⊤, y)) v) +
        s * k (1, G (ordQuantile (fun y => G y + s * h n (⊤, y)) v)) - v| ≤ s * e := by
    intro v hv
    refine abs_sub_le_of_ordQuantile (ψ := fun y => G y + s * k (1, G y))
      (hGc.add (continuous_const.mul hkG)) (fun y => ?_)
      (by show G ⊥ + s * k (1, G ⊥) ≤ _; rw [hG0, hk10, mul_zero, add_zero]; nlinarith [hv.1])
      (by show _ ≤ G ⊤ + s * k (1, G ⊤); rw [hG1, hk11, mul_zero, add_zero]; nlinarith [hv.2])
    have := hdiff (⊤, y)
    rw [hkh, hF1] at this
    rw [show G y + s * h n (⊤, y) - (G y + s * k (1, G y)) = s * (h n (⊤, y) - k (1, G y)) by
      ring, abs_mul, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left this hs0.le
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : (0 : ℝ) ≤ 3 * ε / 4) ?_)
    (by linarith)
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  rw [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sub, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply,
    copulaMap_apply, copulaMap_apply, copulaDeriv_apply hM₁' hM₂', smul_eq_mul,
    Real.norm_eq_abs]
  simp only [linf_add_smul_apply, hF, hG]
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hv' : v ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hv
  set ξn := ordQuantile (fun x => F x + s * h n (x, ⊤)) u with hξn
  set ηn := ordQuantile (fun y => G y + s * h n (⊤, y)) v with hηn
  rw [hHC ξn ηn, hHC, hkh, hkh, hkh]
  simp only [hFξ u hu', hGη v hv', hF1, hG1]
  set p := F ξn with hp_def
  set q := G ηn with hq_def
  have hp : p ∈ Icc (0 : ℝ) 1 := hF01 _
  have hq : q ∈ Icc (0 : ℝ) 1 := hG01 _
  obtain ⟨hpγ, hpδ⟩ := hmarg (fun p => k (p, 1)) (fun p hp => hkK _ ⟨hp, h01⟩) hkuc1 u hu' p hp
    (hq1 u hu')
  obtain ⟨hqγ, hqδ⟩ := hmarg (fun q => k (1, q)) (fun q hq => hkK _ ⟨h01, hq⟩) hkuc2 v hv' q hq
    (hq2 v hv')
  have T1 := hδe s hs0 hsδ u hu v hv p hp q hq hpδ hqδ
  have T2 : |h n (ξn, ηn) - k (p, q)| ≤ e := by
    have := hdiff (ξn, ηn); rwa [hkh] at this
  have T3 : |k (p, q) - k (u, v)| < ε / 4 := by
    have := hγk (p, q) ⟨hp, hq⟩ (u, v) ⟨hu', hv'⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hpγ hqγ)
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_right _ _)
  have e : s⁻¹ * (C (p, q) + s * h n (ξn, ηn) - C (u, v)) -
      (k (u, v) - C₁ (u, v) * k (u, 1) - C₂ (u, v) * k (1, v)) =
      ((C (p, q) - C (u, v)) / s - (C₁ (u, v) * -k (u, 1) + C₂ (u, v) * -k (1, v))) +
        (h n (ξn, ηn) - k (p, q)) + (k (p, q) - k (u, v)) := by
    field_simp; ring
  rw [e]
  have := abs_add_le ((C (p, q) - C (u, v)) / s - (C₁ (u, v) * -k (u, 1) + C₂ (u, v) * -k (1, v)))
    (h n (ξn, ηn) - k (p, q))
  have := abs_add_le (((C (p, q) - C (u, v)) / s -
    (C₁ (u, v) * -k (u, 1) + C₂ (u, v) * -k (1, v))) + (h n (ξn, ηn) - k (p, q)))
    (k (p, q) - k (u, v))
  linarith

/-- **Lemma 3.10.30** (vdV&W (2023), p. 535), two-sided form: under the hypotheses of
`hadamardDirDiff_copulaMap`, the copula map is Hadamard differentiable at `H` tangentially to the
subspace `copulaTangent F G`, through Fang and Santos (2019), Proposition 2.1
(`hadamardDirDiff_and_isLinearOn_iff`). -/
theorem hadamardDiff_copulaMap {H : LInf (X × Y)}
    (hF : ∀ x, H (x, ⊤) = F x) (hG : ∀ y, H (⊤, y) = G y)
    (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1)
    (hH : H ∈ copulaDomain X Y) (hHC : ∀ x y, H (x, y) = C (F x, G y))
    (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    (hd₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => C (w, s)) (C₂ (w, s)) s)
    (hc₁ : ContinuousOn C₁ (Ioo 0 1 ×ˢ Icc 0 1)) (hc₂ : ContinuousOn C₂ (Icc 0 1 ×ˢ Ioo 0 1))
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |C₂ (w, s)| ≤ M) :
    HadamardDiff copulaMap (copulaDomain X Y) H (copulaTangent F G)
      (copulaDeriv F G C₁ C₂) :=
  (hadamardDirDiff_and_isLinearOn_iff (copulaTangent F G)).1
    ⟨hadamardDirDiff_copulaMap hF hG hFc hGc hF01 hG01 hH hHC hC hd₁ hd₂ hc₁ hc₂ hM₁ hM₂,
      isLinearOn_copulaDeriv (fun s hs w hw => hM₁ s hs w (Ioo_subset_Icc_self hw))
        (fun s hs w hw => hM₂ s (Ioo_subset_Icc_self hs) w hw) _⟩

/-- At `H` itself the copula map returns the copula: `φ(H)(u, v) = C(u, v)` on `(0, 1)²`. -/
theorem copulaMap_apply_eq_copula {H : LInf (X × Y)}
    (hF : ∀ x, H (x, ⊤) = F x) (hG : ∀ y, H (⊤, y) = G y)
    (hFc : Continuous F) (hGc : Continuous G) (hH : H ∈ copulaDomain X Y)
    (hHC : ∀ x y, H (x, y) = C (F x, G y)) (z : Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :
    copulaMap H z = C ((z.1 : ℝ), (z.2 : ℝ)) := by
  obtain ⟨hH1, hH2, hH3⟩ := hH
  rw [copulaMap_apply, hHC, show (fun x => H (x, ⊤)) = F from funext hF,
    show (fun y => H (⊤, y)) = G from funext hG,
    apply_ordQuantile_eq hFc (by rw [← hF, hH1]; exact z.1.2.1.le)
      (by rw [← hF, hH3]; exact z.1.2.2.le),
    apply_ordQuantile_eq hGc (by rw [← hG, hH2]; exact z.2.2.1.le)
      (by rw [← hG, hH3]; exact z.2.2.2.le)]

/-- The tangent set `copulaTangent F G` is closed in `ℓ^∞(X × Y)` (for continuous `F`, `G` from
`⊥ ↦ 0` to `⊤ ↦ 1` with values in `[0, 1]`): a uniform limit of `k_n(F, G)` is `k(F, G)` with
`k(a, b) = h(F⁻¹(a), G⁻¹(b))` the uniform limit of the `k_n` on `[0, 1]²`. -/
theorem isClosed_copulaTangent (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1)
    (hF0 : F ⊥ = 0) (hF1 : F ⊤ = 1) (hG0 : G ⊥ = 0) (hG1 : G ⊤ = 1) :
    IsClosed (copulaTangent F G : Set (LInf (X × Y))) := by
  have hFξ : ∀ a ∈ Icc (0 : ℝ) 1, F (ordQuantile F a) = a := fun a ha =>
    apply_ordQuantile_eq hFc (by rw [hF0]; exact ha.1) (by rw [hF1]; exact ha.2)
  have hGη : ∀ b ∈ Icc (0 : ℝ) 1, G (ordQuantile G b) = b := fun b hb =>
    apply_ordQuantile_eq hGc (by rw [hG0]; exact hb.1) (by rw [hG1]; exact hb.2)
  refine IsSeqClosed.isClosed fun h h₀ hmem hlim => ?_
  have hdep : ∀ x y, h₀ (x, y) = h₀ (ordQuantile F (F x), ordQuantile G (G y)) := by
    intro x y
    refine tendsto_nhds_unique (tendsto_apply_of_tendsto_linf hlim (x, y)) ?_
    refine (tendsto_apply_of_tendsto_linf hlim
      (ordQuantile F (F x), ordQuantile G (G y))).congr fun n => ?_
    obtain ⟨k, -, hk⟩ := hmem n
    rw [hk, hk, hFξ _ (hF01 x), hGη _ (hG01 y)]
  refine ⟨fun z => h₀ (ordQuantile F z.1, ordQuantile G z.2), ?_, fun x y => hdep x y⟩
  refine TendstoUniformlyOn.continuousOn
    (F := fun n z => h n (ordQuantile F z.1, ordQuantile G z.2)) (p := atTop) ?_
    (Eventually.of_forall fun n => ?_).frequently
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with n hn z _
    rw [Real.dist_eq]
    exact (abs_apply_sub_le h₀ (h n) _).trans_lt (by rw [← dist_eq_norm, dist_comm]; exact hn)
  · obtain ⟨k, hk, hkh⟩ := hmem n
    refine hk.congr fun z hz => ?_
    rw [hkh, hFξ _ hz.1, hGη _ hz.2]

/-- **The book's tangent set is contained in `copulaTangent F G`** (Lemma 3.10.30, p. 535): a
bounded `h` that is continuous on `X × Y` and constant on the flats of `F` and `G`
(`h(x, y) = h(x', y')` whenever `F(x) = F(x')` and `G(y) = G(y')`) is of the form
`k(F(x), G(y))` with `k` continuous on `[0, 1]²`. The proof: `k(a, b) = h(F⁻¹(a), G⁻¹(b))`, and
`k⁻¹(S) ∩ [0, 1]² = (F × G)(h⁻¹(S)) ∩ [0, 1]²` is closed for closed `S` (`X × Y` is compact). -/
theorem mem_copulaTangent_of_continuous (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1)
    (hF0 : F ⊥ = 0) (hF1 : F ⊤ = 1) (hG0 : G ⊥ = 0) (hG1 : G ⊤ = 1) {h : LInf (X × Y)}
    (hc : Continuous (⇑h : X × Y → ℝ))
    (hflat : ∀ x x' y y', F x = F x' → G y = G y' → h (x, y) = h (x', y')) :
    h ∈ copulaTangent F G := by
  have hFξ : ∀ a ∈ Icc (0 : ℝ) 1, F (ordQuantile F a) = a := fun a ha =>
    apply_ordQuantile_eq hFc (by rw [hF0]; exact ha.1) (by rw [hF1]; exact ha.2)
  have hGη : ∀ b ∈ Icc (0 : ℝ) 1, G (ordQuantile G b) = b := fun b hb =>
    apply_ordQuantile_eq hGc (by rw [hG0]; exact hb.1) (by rw [hG1]; exact hb.2)
  refine ⟨fun z => h (ordQuantile F z.1, ordQuantile G z.2), ?_, fun x y =>
    hflat x (ordQuantile F (F x)) y (ordQuantile G (G y)) (hFξ _ (hF01 x)).symm
      (hGη _ (hG01 y)).symm⟩
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨(fun p : X × Y => (F p.1, G p.2)) '' (⇑h ⁻¹' S),
    ((hS.preimage hc).isCompact.image
      ((hFc.comp continuous_fst).prodMk (hGc.comp continuous_snd))).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzI⟩
    exact ⟨⟨(ordQuantile F z.1, ordQuantile G z.2), hz,
      Prod.ext (hFξ _ hzI.1) (hGη _ hzI.2)⟩, hzI⟩
  · rintro ⟨⟨p, hp, hpz⟩, hzI⟩
    refine ⟨?_, hzI⟩
    show h (ordQuantile F z.1, ordQuantile G z.2) ∈ S
    have e : h (ordQuantile F z.1, ordQuantile G z.2) = h p := by
      rw [← hpz]
      exact hflat _ _ _ _ (hFξ _ (hF01 p.1)) (hGη _ (hG01 p.2))
    rw [e]
    exact hp

omit [CompleteLinearOrder X] [CompleteLinearOrder Y] [OrderTopology X] [DenselyOrdered X]
  [OrderTopology Y] [DenselyOrdered Y] in
/-- The converse of `mem_copulaTangent_of_continuous`: an element `k(F, G)` of the tangent set,
with `F`, `G` continuous into `[0, 1]`, is continuous on `X × Y` and constant on the flats of `F`
and `G`. -/
theorem continuous_of_mem_copulaTangent (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1) {h : LInf (X × Y)}
    (hh : h ∈ copulaTangent F G) :
    Continuous (⇑h : X × Y → ℝ) ∧
      ∀ x x' y y', F x = F x' → G y = G y' → h (x, y) = h (x', y') := by
  obtain ⟨k, hk, hkh⟩ := hh
  refine ⟨?_, fun x x' y y' hx hy => by rw [hkh, hkh, hx, hy]⟩
  have e : (⇑h : X × Y → ℝ) = fun p => k (F p.1, G p.2) := funext fun p => hkh p.1 p.2
  rw [e]
  exact hk.comp_continuous ((hFc.comp continuous_fst).prodMk (hGc.comp continuous_snd))
    fun p => ⟨hF01 p.1, hG01 p.2⟩

/-- **The derivative at the copula** (Example 3.10.31, p. 538), as a map of functions on
`[0, 1]²`: `φ'_C(k)(u, v) = k(u, v) − Ċ₁(u, v) k(u, 1) − Ċ₂(u, v) k(1, v)` on `(0, 1)²`. -/
noncomputable def copulaDerivUnit (C₁ C₂ : ℝ × ℝ → ℝ) (k : ℝ × ℝ → ℝ) :
    LInf (Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) 1) :=
  linfOfFun fun z => k ((z.1 : ℝ), (z.2 : ℝ)) - C₁ ((z.1 : ℝ), (z.2 : ℝ)) * k ((z.1 : ℝ), 1) -
    C₂ ((z.1 : ℝ), (z.2 : ℝ)) * k (1, (z.2 : ℝ))

/-- **The book's simplification of the limit in Example 3.10.31** (p. 538), pathwise: for
continuous marginals with `F(⊥) = G(⊥) = 0` and `F(⊤) = G(⊤) = 1`, `φ'_H(k(F, G)) = φ'_C(k)`, by
`F(F⁻¹(u)) = u` and `G(G⁻¹(v)) = v`. Applied to `𝔾_H = 𝔾_C(F, G)` it gives
`φ'_H(𝔾_H) = φ'_C(𝔾_C)`. -/
theorem copulaDeriv_eq_copulaDerivUnit (hFc : Continuous F) (hGc : Continuous G)
    (hF0 : F ⊥ = 0) (hF1 : F ⊤ = 1) (hG0 : G ⊥ = 0) (hG1 : G ⊤ = 1) {h : LInf (X × Y)}
    {k : ℝ × ℝ → ℝ} (hkh : ∀ x y, h (x, y) = k (F x, G y)) :
    copulaDeriv F G C₁ C₂ h = copulaDerivUnit C₁ C₂ k := by
  have hFξ : ∀ a ∈ Icc (0 : ℝ) 1, F (ordQuantile F a) = a := fun a ha =>
    apply_ordQuantile_eq hFc (by rw [hF0]; exact ha.1) (by rw [hF1]; exact ha.2)
  have hGη : ∀ b ∈ Icc (0 : ℝ) 1, G (ordQuantile G b) = b := fun b hb =>
    apply_ordQuantile_eq hGc (by rw [hG0]; exact hb.1) (by rw [hG1]; exact hb.2)
  unfold copulaDeriv copulaDerivUnit
  congr 1
  funext z
  rw [hkh, hkh, hkh, hFξ _ (Ioo_subset_Icc_self z.1.2), hGη _ (Ioo_subset_Icc_self z.2.2), hF1,
    hG1]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **Example 3.10.31** (empirical copula function, vdV&W (2023), p. 537) for a general
estimator: under the hypotheses of Lemma 3.10.30 (`hadamardDiff_copulaMap`), if
`r_n(ℍ_n − H) ⇝ L` in `ℓ^∞(X × Y)` for some `r_n → ∞` and estimators `ℍ_n` in the domain
(for instance the empirical distribution function of an i.i.d. sample with `r_n = √n`), with `L`
tight and almost all its paths in the tangent set `copulaTangent F G` (for the empirical
distribution function, `L` is the law of `𝔾_H = 𝔾_C(F, G)` with `𝔾_C` a Brownian bridge on
`[0, 1]²`, continuous paths), then `r_n(φ(ℍ_n) − φ(H)) − φ'_H(r_n(ℍ_n − H)) → 0` in outer
probability and `r_n(φ(ℍ_n) − C) ⇝ L ∘ φ'_H⁻¹` in `ℓ^∞((0, 1)²)`; `φ(H) = C` on `(0, 1)²`
(`copulaMap_apply_eq_copula`). The weak convergence of the input is a hypothesis. -/
theorem weakConv_copulaMap {H : LInf (X × Y)}
    (hF : ∀ x, H (x, ⊤) = F x) (hG : ∀ y, H (⊤, y) = G y)
    (hFc : Continuous F) (hGc : Continuous G)
    (hF01 : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG01 : ∀ y, G y ∈ Icc (0 : ℝ) 1)
    (hH : H ∈ copulaDomain X Y) (hHC : ∀ x y, H (x, y) = C (F x, G y))
    (hC : ContinuousOn C (Icc 0 1 ×ˢ Icc 0 1))
    (hd₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => C (s, w)) (C₁ (s, w)) s)
    (hd₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => C (w, s)) (C₂ (w, s)) s)
    (hc₁ : ContinuousOn C₁ (Ioo 0 1 ×ˢ Icc 0 1)) (hc₂ : ContinuousOn C₂ (Icc 0 1 ×ˢ Ioo 0 1))
    (hM₁ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, |C₁ (s, w)| ≤ M)
    (hM₂ : ∀ w ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |C₂ (w, s)| ≤ M)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {Hn : ∀ n, Ω n → LInf (X × Y)}
    (hHn : ∀ n ω, Hn n ω ∈ copulaDomain X Y) {L : Measure (LInf (X × Y))}
    [IsProbabilityMeasure L] (hconv : WeakConv μ (fun n ω => r n • (Hn n ω - H)) atTop L)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (X × Y)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K)
    (hpath : ∀ᵐ z ∂L, z ∈ copulaTangent F G) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < ‖r n • (copulaMap (Hn n ω) -
      copulaMap H) - copulaDeriv F G C₁ C₂ (r n • (Hn n ω - H))‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (copulaMap (Hn n ω) - copulaMap H)) atTop
      (L.map (copulaDeriv F G C₁ C₂)) := by
  exact (hadamardDiff_copulaMap hF hG hFc hGc hF01 hG01 hH hHC hC hd₁ hd₂ hc₁ hc₂ hM₁
    hM₂).deltaMethod (continuous_copulaDeriv
      (fun s hs w hw => hM₁ s hs w (Ioo_subset_Icc_self hw))
      (fun s hs w hw => hM₂ s (Ioo_subset_Icc_self hs) w hw)) hr hHn hconv
    (exists_isCompact_subset_measure_compl_le
      (isClosed_copulaTangent hFc hGc hF01 hG01 (by rw [← hF]; exact hH.1)
        (by rw [← hF]; exact hH.2.2) (by rw [← hG]; exact hH.2.1) (by rw [← hG]; exact hH.2.2))
      htight hpath)

end CopulaMap

section CopulaExamples

/-- The distribution function of the uniform law on `[0, 1]`, on the extended line
`ℝ̄ = EReal`: `x ↦ max (min x 1) 0`, as a real number. -/
noncomputable def erealUnitCdf (x : EReal) : ℝ := (max (min x 1) 0 : EReal).toReal

theorem continuous_erealUnitCdf : Continuous erealUnitCdf := by
  have hg : Continuous fun x : EReal => max (min x 1) 0 :=
    (continuous_id.min continuous_const).max continuous_const
  refine EReal.continuousOn_toReal.comp_continuous hg fun x => ?_
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨ne_bot_of_le_ne_bot (by simp) (le_max_right _ _),
    ne_top_of_le_ne_top (EReal.coe_ne_top 1) (max_le (min_le_right _ _) zero_le_one)⟩

theorem erealUnitCdf_mem_Icc (x : EReal) : erealUnitCdf x ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : EReal) ≤ max (min x 1) 0 := le_max_right _ _
  have h1 : max (min x 1) 0 ≤ (1 : EReal) := max_le (min_le_right _ _) zero_le_one
  refine ⟨EReal.toReal_nonneg h0, ?_⟩
  have := EReal.toReal_le_toReal h1 (ne_bot_of_le_ne_bot (by simp) h0) (EReal.coe_ne_top 1)
  exact this.trans_eq (by simp)

@[simp] theorem erealUnitCdf_bot : erealUnitCdf ⊥ = 0 := by simp [erealUnitCdf]

@[simp] theorem erealUnitCdf_top : erealUnitCdf ⊤ = 1 := by simp [erealUnitCdf]

/-- The distribution function of the uniform law on `[0, 1]²` on `ℝ̄²` (independence copula
`C(u, v) = uv` with uniform marginals). -/
noncomputable def erealUnitCdf₂ : LInf (EReal × EReal) :=
  linfOfFun fun z => erealUnitCdf z.1 * erealUnitCdf z.2

theorem erealUnitCdf₂_apply (z : EReal × EReal) :
    erealUnitCdf₂ z = erealUnitCdf z.1 * erealUnitCdf z.2 := by
  refine linfOfFun_apply (M := 1) (fun w => ?_) z
  have h1 := erealUnitCdf_mem_Icc w.1
  have h2 := erealUnitCdf_mem_Icc w.2
  rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Non-vacuity of Lemma 3.10.30 (`hadamardDiff_copulaMap`): the uniform distribution on
`[0, 1]²`, on `ℝ̄²`, with the independence copula `C(u, v) = uv`, `Ċ₁(u, v) = v`,
`Ċ₂(u, v) = u`. -/
example : HadamardDiff copulaMap (copulaDomain EReal EReal) erealUnitCdf₂
    (copulaTangent erealUnitCdf erealUnitCdf)
    (copulaDeriv erealUnitCdf erealUnitCdf (fun z => z.2) (fun z => z.1)) := by
  refine hadamardDiff_copulaMap (C := fun z => z.1 * z.2) (M := 1)
    (fun x => by simp [erealUnitCdf₂_apply]) (fun y => by simp [erealUnitCdf₂_apply])
    continuous_erealUnitCdf continuous_erealUnitCdf erealUnitCdf_mem_Icc erealUnitCdf_mem_Icc
    ⟨by simp [erealUnitCdf₂_apply], by simp [erealUnitCdf₂_apply],
      by simp [erealUnitCdf₂_apply]⟩
    (fun x y => erealUnitCdf₂_apply (x, y)) (continuous_fst.mul continuous_snd).continuousOn
    (fun s _ w _ => by simpa using (hasDerivAt_id s).mul_const w)
    (fun w _ s _ => by simpa using (hasDerivAt_id s).const_mul w)
    continuous_snd.continuousOn continuous_fst.continuousOn
    (fun s _ w hw => abs_le.2 ⟨by linarith [hw.1], hw.2⟩)
    (fun w hw s _ => abs_le.2 ⟨by linarith [hw.1], hw.2⟩)

end CopulaExamples

end EmpiricalProcess
