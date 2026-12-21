/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.WeightedEmpiricalDF

/-!
# Directional quasi-Hadamard derivative of concave distortion functionals

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15).
Definitions and encodings as in `Statistics/DistortionFunctional.lean`,
`Literature/QuasiHadamardRisk.lean` and `Literature/WeightedEmpiricalDF.lean`:
`distortionFunctional ν g b F = ∫ (g(F(x)) − b(x)) dν(x)`, `distortionOfCDF g F` its case
`ν` Lebesgue, `b = 1_{[0,∞)}` (KSZ15, (3), p. 27), increments `weightedEmbedOf w e`,
`h ↦ w e(h)`, along a bounded measurable evaluation `e : E₀ → (α → ℝ)` (`IsBoundedEval`), and
`distortionSlope g γ a = (g(γ a) − g(0))/(γ a)`.

## The source

KSZ15, Theorem 2.7 (p. 29): for a continuous concave distortion `g`, the functional `R_g` is
quasi-Hadamard differentiable at `F₀` tangentially to `C_{ϕ,F₀}⟨D_{ϕ,F₀}⟩`, with derivative
`v ↦ ∫ g′(F₀(x)) v(x) dx` (`g′` the right derivative, KSZ15, (9)), under Assumption 2.6:
(a) the set of `x ∈ (F₀^→(0), F₀^←(1))` at which `g` is not differentiable at `F₀(x)` is
Lebesgue-null, and (b) `∫ g(γ F₀)/(F₀ ϕ) dx < ∞` for some `γ ∈ (0, 1)` (Assumption 2.3 (b),
p. 28). Quasi-Hadamard differentiability is KSZ15, Definition A.1 (p. 43), with increments
`h_n ∈ (0, ∞)`, i.e. `QuasiHadamardDirDiff`, and the derivative need not be linear. KSZ15,
Theorem 2.4 (p. 28), treats `R_ρ = sup_{g ∈ 𝒢_ρ} R_g` for a law-invariant coherent `ρ` with
Kusuoka set `𝒢_ρ` (the Kusuoka representation is KSZ15, Theorem 2.2, p. 27), with derivative
`v ↦ lim_{ε ↓ 0} sup_{g ∈ 𝒢_ρ(F₀, ε)} ∫ g′(F₀) v` (KSZ15, (7)), equal to
`sup_{g ∈ 𝒢_ρ(F₀)} ∫ g′(F₀) v` under an extra integrability condition (KSZ15, (8)).

## Main declarations

* `distortionRightDeriv g a = g′(a+)` (derivative within `[a, 1]`), `distortionLeftDeriv g a =
  g′(a−)` (within `[0, a]`), and `concaveDirDeriv g a v = g′(a+) v⁺ − g′(a−) v⁻`. For `g`
  concave and nondecreasing on `[0, 1]` both exist (`hasDerivWithinAt_distortionRightDeriv` on
  `(0, 1)`, `hasDerivWithinAt_distortionLeftDeriv` on `(0, 1]`) and are bounded by
  `distortionSlope g γ a/(1 − γ)`; if `g` is differentiable at `a`, then
  `concaveDirDeriv g a v = g′(a) v` (`concaveDirDeriv_of_hasDerivAt`).
* `tendsto_quot_concaveDirDeriv`: `(g(a + t_n v_n) − g(a))/t_n → concaveDirDeriv g a v` for
  `t_n ↓ 0`, `v_n → v`, `a + t_n v_n ∈ [0, 1]`, `a ∈ (0, 1]`, with no differentiability of `g`.
* `quasiHadamardDirDiff_distortionFunctional_concave_eval` (**KSZ15, Theorem 2.7, without
  Assumption 2.6 (a)**): under the hypotheses of `quasiHadamardDiff_distortionFunctional_concave`
  minus the differentiability hypothesis, the functional is quasi-Hadamard directionally
  differentiable along any bounded measurable evaluation, tangentially to every `C₀`, with the
  derivative `h ↦ ∫ concaveDirDeriv g (F x) (w(x) e(h)(x)) dν(x)`, continuous on all of `E₀`.
  `quasiHadamardDirDiff_distortionOfCDF_concave_eval` is the case of distribution functions.
* `distortionFunctional_concave_dirDeltaMethod_eval` (KSZ15, Theorem 3.1, p. 31, with this
  derivative) and `distortionOfCDF_empiricalCDF_concave_dirDeltaMethod` (the same at the
  empirical distribution function, with the weighted Donsker property as a hypothesis, KSZ15,
  Example 3.3, p. 32).
* `QuasiHadamardDirDiff.finset_sup'`: the maximum of finitely many quasi-Hadamard directionally
  differentiable functionals, with derivative the maximum of the derivatives over the active
  indices (`activeIndices`); `quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval`
  is **KSZ15, Theorem 2.4, for a finite Kusuoka family**, with derivative (8).
* Non-vacuity: `quasiHadamardDirDiff_distortionOfCDF_sqrtKink_flatStep` (the distortion
  `g(u) = min(2√u, 1)`, not Lipschitz and with a kink at `1/4`, at a distribution function that
  is flat at level `1/4` on `[1/4, 1/2]`, so that Assumption 2.6 (a) fails and the derivative is
  not linear, `sqrtKink_flatStep_deriv_flatIndicator`);
  `quasiHadamardDirDiff_sup_sqrtKinkOrMean_flatStep` (the maximum of that distortion functional
  and minus the mean); `quasiHadamardDirDiff_abs_eq_finset_sup'` (`|x| = max(x, −x)` at `0`,
  both indices active).

## Generality relative to the source

* No differentiability of `g` is assumed anywhere (Assumption 2.6 (a) is dropped). Without
  it, KSZ15's formula (9) with the right derivative is not the derivative in directions
  `v(x) < 0` at points where `F₀(x)` is a kink of `g`; the correct derivative replaces `g′`
  by `g′(F₀+)` on `{v ≥ 0}` and `g′(F₀−)` on `{v < 0}`; it is linear when
  `g′(F₀(x)+) = g′(F₀(x)−)` for a.e. `x` with `w(x) ≠ 0`.
* The increments range over any bounded measurable evaluation; with `E₀ = B_m(ℝ)` this contains
  KSZ15's `D_{ϕ,F₀}` and `C_{ϕ,F₀}` (càdlàg increments with jumps, p. 28), and the tangent set
  `C₀` is arbitrary (no restriction of the jumps of the limit direction to those of `F₀`).
* The rest is as in `quasiHadamardDiff_distortionFunctional_concave`: `g` concave and
  nondecreasing on `[0, 1]` only (no continuity at `0`, no normalization), arbitrary measure
  space, reference function `b` and weight `w` (KSZ15: `w = 1_{0 < F₀ < 1}/ϕ`), with `w = 0`
  a.e. on `{F = 0}`. Where `F = 1` only directions `v ≤ 0` are admissible (the domain has values
  in `[0, 1]`), and the convention `g′(1+) = 0` (`distortionRightDeriv_one`) only fixes the
  value of the derivative at directions that are not limits of admissible ones.
* The finite-family theorem needs neither KSZ15's Assumption 2.3 (a) (piecewise `C¹`
  strictly increasing `F₀`) nor Assumption 2.1 nor the condition behind (8): for finitely many
  functionals the `ε`-active sets of (7) stabilize at the active set.

## Deviations and what is not formalized

* KSZ15, Theorem 2.4, for infinite (compact) Kusuoka families is in
  `Literature/QuasiHadamardRiskKusuoka.lean`: the Hadamard directional derivative of the
  supremum map on `ℓ^∞(𝒢_ρ)` (cited by KSZ15 from W. Römisch, 2004, Proposition 1) is proved
  there for an arbitrary index set, and the uniformity over the family of the convergence of
  the difference quotients is proved under a continuity condition on the one-sided derivatives
  in place of KSZ15's Assumption 2.3 (a), and in `Literature/QuasiHadamardRiskLevelSet.lean`
  under a level-set condition implied by Assumption 2.3 (a), which covers families whose kinks
  sweep an interval of levels; KSZ15's own route (Steps 1–4, via the Hadamard
  differentiability of the quantile map) is not formalized. The Kusuoka
  representation itself (KSZ15, Theorem 2.2, cited there from Belomestny and Krätschmer (2012)
  and Krätschmer and Zähle (2011)) and the identification of `distortionOfCDF g F` with
  `ρ_g(X)` are not formalized.
* At the empirical distribution function, `F > 0` a.e. is assumed (support unbounded below), as
  in `distortionOfCDF_empiricalCDF_concave_deltaMethod`; the case of supports bounded below
  (increments vanishing where `F = 0` only almost surely) is not formalized. The limit law of
  the weighted empirical process is identified with the weighted `F`-Brownian bridge in
  `Literature/WeightedBrownianBridge.lean`.
* A gap in the source's proof (checked on the rendered pages; not an error in the statement):
  KSZ15, Section 4.4 (p. 41), proves (42) "exactly in the same way as (31) was shown in
  Steps 3–4 in Section 4.3". Of these, only Step 3 (p. 40) uses Assumption 2.3 (a) (the change
  of variables `y = F₀⁻¹(s)`), which Assumption 2.6 does not include, so the reference is
  formally a gap. It is avoidable: `G_k(x) → 0` pointwise already follows from the first line of
  the p. 40 display (for `F₀(x) ∈ (t_k, 1 − t_k)` the interval `I_n(x)` eventually lies in
  `(t_k, 1 − t_k)`). The proofs here do not use that route (dominated convergence with the slope
  bound `abs_sub_le_distortionSlope` and the pointwise limit `tendsto_quot_concaveDirDeriv`).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set

section OneSided

variable {g : ℝ → ℝ} {γ : ℝ}

/-- The right derivative of `g` at `a` within `[a, 1]`, `g′(a+)`; it depends only on the values
of `g` on `[0, 1]`, and it is `0` at `a = 1` (`distortionRightDeriv_one`). For `g` concave and
nondecreasing on `[0, 1]` and `a ∈ (0, 1)` it exists and is finite
(`hasDerivWithinAt_distortionRightDeriv`). -/
noncomputable def distortionRightDeriv (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin g (Icc a 1) a

/-- The left derivative of `g` at `a` within `[0, a]`, `g′(a−)`; it depends only on the values
of `g` on `[0, 1]`. For `g` concave and nondecreasing on `[0, 1]` and `a ∈ (0, 1]` it exists and
is finite (`hasDerivWithinAt_distortionLeftDeriv`). -/
noncomputable def distortionLeftDeriv (g : ℝ → ℝ) (a : ℝ) : ℝ :=
  derivWithin g (Icc 0 a) a

/-- The one-sided directional derivative of `g` at `a` in the direction `v`:
`g′(a+) v⁺ − g′(a−) v⁻`, i.e. `g′(a+) v` for `v ≥ 0` and `g′(a−) v` for `v ≤ 0`. Positively
homogeneous and continuous in `v`; linear in `v` iff `g′(a+) = g′(a−)`. -/
noncomputable def concaveDirDeriv (g : ℝ → ℝ) (a v : ℝ) : ℝ :=
  distortionRightDeriv g a * max v 0 + distortionLeftDeriv g a * min v 0

theorem concaveDirDeriv_zero (a : ℝ) : concaveDirDeriv g a 0 = 0 := by
  simp [concaveDirDeriv]

theorem concaveDirDeriv_of_nonneg {a v : ℝ} (hv : 0 ≤ v) :
    concaveDirDeriv g a v = distortionRightDeriv g a * v := by
  rw [concaveDirDeriv, max_eq_left hv, min_eq_right hv, mul_zero, add_zero]

theorem concaveDirDeriv_of_nonpos {a v : ℝ} (hv : v ≤ 0) :
    concaveDirDeriv g a v = distortionLeftDeriv g a * v := by
  rw [concaveDirDeriv, max_eq_right hv, min_eq_left hv, mul_zero, zero_add]

theorem continuous_concaveDirDeriv (a : ℝ) : Continuous (concaveDirDeriv g a) := by
  unfold concaveDirDeriv
  fun_prop

/-- `|g′(a±)| ≤ B` gives `|concaveDirDeriv g a v| ≤ B |v|`. -/
theorem abs_concaveDirDeriv_le {a v B : ℝ} (hR : |distortionRightDeriv g a| ≤ B)
    (hL : |distortionLeftDeriv g a| ≤ B) : |concaveDirDeriv g a v| ≤ B * |v| := by
  rcases le_total 0 v with hv | hv
  · rw [concaveDirDeriv_of_nonneg hv, abs_mul]
    exact mul_le_mul_of_nonneg_right hR (abs_nonneg v)
  · rw [concaveDirDeriv_of_nonpos hv, abs_mul]
    exact mul_le_mul_of_nonneg_right hL (abs_nonneg v)

/-- At `a = 1` the right derivative within `[1, 1] = {1}` is `0` by convention. -/
theorem distortionRightDeriv_one (g : ℝ → ℝ) : distortionRightDeriv g 1 = 0 := by
  rw [distortionRightDeriv, Icc_self]
  refine derivWithin_zero_of_not_accPt fun h => ?_
  rw [accPt_principal_iff_nhdsWithin, sdiff_self, nhdsWithin_empty] at h
  exact h.ne rfl

/-- Slopes of a concave nondecreasing `g` on `[0, 1]` through `a ∈ (0, 1]` are bounded by
`distortionSlope g γ a/(1 − γ)`. -/
theorem abs_slope_le_distortionSlope (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {a y : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |slope g a y| ≤ distortionSlope g γ a / (1 - γ) := by
  rcases eq_or_ne y a with rfl | hya
  · rw [slope_same, abs_zero]
    exact div_nonneg (distortionSlope_nonneg hm (mul_pos hγ0 ha) (by nlinarith))
      (by linarith)
  have h := abs_sub_le_distortionSlope hg hm hγ0 hγ1 (δ := y - a) ha ha1
    (by linarith [hy.1]) (by linarith [hy.2])
  rw [add_sub_cancel] at h
  have hpos : 0 < |y - a| := abs_pos.2 (sub_ne_zero.2 hya)
  rw [slope_def_field, abs_div, div_le_iff₀ hpos]
  calc |g y - g a| ≤ |y - a| * distortionSlope g γ a / (1 - γ) := h
    _ = distortionSlope g γ a / (1 - γ) * |y - a| := by ring

/-- Right slopes of a function concave on `[0, 1]` converge at `a ∈ (0, 1)` to `g′(a+)`. -/
theorem tendsto_slope_distortionRightDeriv (hg : ConcaveOn ℝ (Icc 0 1) g) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (slope g a) (𝓝[>] a) (𝓝 (distortionRightDeriv g a)) := by
  have hanti : AntitoneOn (slope g a) (Ioo a 1) :=
    (hg.slope_anti ⟨ha.le, ha1.le⟩).mono fun y hy =>
      ⟨⟨by linarith [hy.1], hy.2.le⟩, ne_of_gt hy.1⟩
  have hbdd : BddAbove (slope g a '' Ioo a 1) := ⟨(g a - g 0) / a, by
    rintro _ ⟨y, hy, rfl⟩
    rw [slope_def_field]
    exact slope_le_of_concaveOn hg ha le_rfl hy.1 hy.2.le⟩
  have hL := hanti.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ha1) hbdd
  have hd : HasDerivWithinAt g (sSup (slope g a '' Ioo a 1)) (Ioi a) a :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).2 hL
  have hd' := hd.Ici_of_Ioi.mono (Icc_subset_Ici_self : Icc a 1 ⊆ Ici a)
  rw [distortionRightDeriv, hd'.derivWithin (uniqueDiffOn_Icc ha1 a (left_mem_Icc.2 ha1.le))]
  exact hL

/-- Left slopes of a concave nondecreasing `g` converge at `a ∈ (0, 1]` to `g′(a−)`. -/
theorem tendsto_slope_distortionLeftDeriv (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (slope g a) (𝓝[<] a) (𝓝 (distortionLeftDeriv g a)) := by
  have hanti : AntitoneOn (slope g a) (Ioo 0 a) :=
    (hg.slope_anti ⟨ha.le, ha1⟩).mono fun y hy =>
      ⟨⟨hy.1.le, by linarith [hy.2]⟩, ne_of_lt hy.2⟩
  have hbdd : BddBelow (slope g a '' Ioo 0 a) := ⟨0, by
    rintro _ ⟨y, hy, rfl⟩
    rw [slope_def_field]
    exact div_nonneg_of_nonpos
      (sub_nonpos.2 (hm ⟨hy.1.le, by linarith [hy.2]⟩ ⟨ha.le, ha1⟩ hy.2.le))
      (by linarith [hy.2])⟩
  have hL := hanti.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 ha) hbdd
  have hd : HasDerivWithinAt g (sInf (slope g a '' Ioo 0 a)) (Iio a) a :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Iio a) (lt_irrefl a)).2 hL
  have hd' := hd.Iic_of_Iio.mono (Icc_subset_Iic_self : Icc 0 a ⊆ Iic a)
  rw [distortionLeftDeriv, hd'.derivWithin (uniqueDiffOn_Icc ha a (right_mem_Icc.2 ha.le))]
  exact hL

/-- **Existence of the right derivative** of a function concave on `[0, 1]` at `a ∈ (0, 1)`. -/
theorem hasDerivWithinAt_distortionRightDeriv (hg : ConcaveOn ℝ (Icc 0 1) g) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) :
    HasDerivWithinAt g (distortionRightDeriv g a) (Icc a 1) a :=
  ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).2
    (tendsto_slope_distortionRightDeriv hg ha ha1)).Ici_of_Ioi.mono
    (Icc_subset_Ici_self : Icc a 1 ⊆ Ici a)

/-- **Existence of the left derivative** of a concave nondecreasing `g` at `a ∈ (0, 1]`. -/
theorem hasDerivWithinAt_distortionLeftDeriv (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    HasDerivWithinAt g (distortionLeftDeriv g a) (Icc 0 a) a :=
  ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio a) (lt_irrefl a)).2
    (tendsto_slope_distortionLeftDeriv hg hm ha ha1)).Iic_of_Iio.mono
    (Icc_subset_Iic_self : Icc 0 a ⊆ Iic a)

/-- Under KSZ15's Assumption 2.6 (a) at `a`: if `g` is differentiable at `a ∈ (0, 1)` with
derivative `d`, both one-sided derivatives equal `d` and the directional derivative is linear. -/
theorem concaveDirDeriv_of_hasDerivAt {a d : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hd : HasDerivAt g d a) (v : ℝ) : concaveDirDeriv g a v = d * v := by
  have hR : distortionRightDeriv g a = d :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha1 a (left_mem_Icc.2 ha1.le))
  have hL : distortionLeftDeriv g a = d :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha a (right_mem_Icc.2 ha.le))
  rw [concaveDirDeriv, hR, hL, ← mul_add, max_add_min, add_zero]

theorem tendsto_const_div_natCast_add_two (c : ℝ) :
    Tendsto (fun k : ℕ => c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_const_nhds (x := c)).div_atTop
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- Measurable right-slope approximants `slope g a (a + (1 − a)/(k + 2))` (with `g` clamped to
`[0, 1]` for measurability). -/
noncomputable def rightSlopeApprox (g : ℝ → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  slope (distortionClamp g) a (a + (1 - a) / ((k : ℝ) + 2))

/-- Measurable left-slope approximants `slope g a (a − a/(k + 2))`. -/
noncomputable def leftSlopeApprox (g : ℝ → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  slope (distortionClamp g) a (a - a / ((k : ℝ) + 2))

theorem measurable_rightSlopeApprox (hm : MonotoneOn g (Icc 0 1)) (k : ℕ) :
    Measurable (rightSlopeApprox g k) := by
  have hc := measurable_distortionClamp hm
  have hy : Measurable fun a : ℝ => a + (1 - a) / ((k : ℝ) + 2) := by fun_prop
  unfold rightSlopeApprox
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  exact (hy.sub measurable_id).inv.mul ((hc.comp hy).sub hc)

theorem measurable_leftSlopeApprox (hm : MonotoneOn g (Icc 0 1)) (k : ℕ) :
    Measurable (leftSlopeApprox g k) := by
  have hc := measurable_distortionClamp hm
  have hy : Measurable fun a : ℝ => a - a / ((k : ℝ) + 2) := by fun_prop
  unfold leftSlopeApprox
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  exact (hy.sub measurable_id).inv.mul ((hc.comp hy).sub hc)

theorem slope_distortionClamp {a y : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    slope (distortionClamp g) a y = slope g a y := by
  simp only [slope_def_field, distortionClamp_of_mem ha, distortionClamp_of_mem hy]

theorem add_div_natCast_add_two_mem_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    a + (1 - a) / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := k.cast_nonneg (α := ℝ); linarith
  have h1 : 0 ≤ (1 - a) / ((k : ℝ) + 2) := div_nonneg (by linarith [ha.2]) (by linarith)
  have h2 : (1 - a) / ((k : ℝ) + 2) ≤ 1 - a := div_le_self (by linarith [ha.2]) hk
  exact ⟨by linarith [ha.1], by linarith⟩

theorem sub_div_natCast_add_two_mem_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    a - a / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := k.cast_nonneg (α := ℝ); linarith
  have h1 : 0 ≤ a / ((k : ℝ) + 2) := div_nonneg ha.1 (by linarith)
  have h2 : a / ((k : ℝ) + 2) ≤ a := div_le_self ha.1 hk
  exact ⟨by linarith, by linarith [ha.2]⟩

theorem tendsto_rightSlopeApprox (hg : ConcaveOn ℝ (Icc 0 1) g) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) :
    Tendsto (fun k => rightSlopeApprox g k a) atTop (𝓝 (distortionRightDeriv g a)) := by
  rcases ha1.lt_or_eq with ha1 | rfl
  · have hseq : Tendsto (fun k : ℕ => a + (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_add_two (1 - a))
      · show a < a + (1 - a) / ((k : ℝ) + 2)
        have : 0 < (1 - a) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
    refine ((tendsto_slope_distortionRightDeriv hg ha ha1).comp hseq).congr fun k => ?_
    simp only [Function.comp_apply, rightSlopeApprox]
    rw [slope_distortionClamp ⟨ha.le, ha1.le⟩ (add_div_natCast_add_two_mem_Icc ⟨ha.le, ha1.le⟩ k)]
  · simp only [rightSlopeApprox, sub_self, zero_div, add_zero, slope_same,
      distortionRightDeriv_one]
    exact tendsto_const_nhds

theorem tendsto_leftSlopeApprox (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Tendsto (fun k => leftSlopeApprox g k a) atTop (𝓝 (distortionLeftDeriv g a)) := by
  have hseq : Tendsto (fun k : ℕ => a - a / ((k : ℝ) + 2)) atTop (𝓝[<] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast_add_two a)
    · show a - a / ((k : ℝ) + 2) < a
      have : 0 < a / ((k : ℝ) + 2) := div_pos ha (by positivity)
      linarith
  refine ((tendsto_slope_distortionLeftDeriv hg hm ha ha1).comp hseq).congr fun k => ?_
  simp only [Function.comp_apply, leftSlopeApprox]
  rw [slope_distortionClamp ⟨ha.le, ha1⟩ (sub_div_natCast_add_two_mem_Icc ⟨ha.le, ha1⟩ k)]

/-- `|g′(a+)| ≤ distortionSlope g γ a/(1 − γ)` for `a ∈ (0, 1]`. -/
theorem abs_distortionRightDeriv_le (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : |distortionRightDeriv g a| ≤ distortionSlope g γ a / (1 - γ) := by
  refine le_of_tendsto' (tendsto_rightSlopeApprox hg ha ha1).abs fun k => ?_
  have hy := add_div_natCast_add_two_mem_Icc ⟨ha.le, ha1⟩ k
  rw [rightSlopeApprox, slope_distortionClamp ⟨ha.le, ha1⟩ hy]
  exact abs_slope_le_distortionSlope hg hm hγ0 hγ1 ha ha1 hy

/-- `|g′(a−)| ≤ distortionSlope g γ a/(1 − γ)` for `a ∈ (0, 1]`. -/
theorem abs_distortionLeftDeriv_le (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) : |distortionLeftDeriv g a| ≤ distortionSlope g γ a / (1 - γ) := by
  refine le_of_tendsto' (tendsto_leftSlopeApprox hg hm ha ha1).abs fun k => ?_
  have hy := sub_div_natCast_add_two_mem_Icc ⟨ha.le, ha1⟩ k
  rw [leftSlopeApprox, slope_distortionClamp ⟨ha.le, ha1⟩ hy]
  exact abs_slope_le_distortionSlope hg hm hγ0 hγ1 ha ha1 hy

/-- **The pointwise directional limit**: for `a ∈ (0, 1]`, `t_n ↓ 0` (`t_n > 0`) and
`v_n → v₀` with `a + t_n v_n ∈ [0, 1]`, `(g(a + t_n v_n) − g(a))/t_n → concaveDirDeriv g a v₀`.
No differentiability of `g` at `a` is needed. -/
theorem tendsto_quot_concaveDirDeriv (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) {t v : ℕ → ℝ} {v₀ : ℝ} (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 v₀)) (hdom : ∀ n, a + t n * v n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (t n)⁻¹ * (g (a + t n * v n) - g a)) atTop
      (𝓝 (concaveDirDeriv g a v₀)) := by
  have hq : ∀ n, (t n)⁻¹ * (g (a + t n * v n) - g a) = v n * slope g a (a + t n * v n) := by
    intro n
    rcases eq_or_ne (v n) 0 with h0 | h0
    · simp [h0]
    rw [slope_def_field, add_sub_cancel_left]
    field_simp [(ht n).ne', h0]
  simp only [hq]
  have hy : Tendsto (fun n => a + t n * v n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (ht0.mul hv)
  rcases lt_trichotomy v₀ 0 with hv0 | rfl | hv0
  · have hev : ∀ᶠ n in atTop, v n < 0 := hv.eventually (gt_mem_nhds hv0)
    have hy' : Tendsto (fun n => a + t n * v n) atTop (𝓝[<] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hy, hev.mono fun n hn => by
        show a + t n * v n < a
        nlinarith [ht n]⟩
    rw [concaveDirDeriv_of_nonpos hv0.le, mul_comm]
    exact hv.mul ((tendsto_slope_distortionLeftDeriv hg hm ha ha1).comp hy')
  · rw [concaveDirDeriv_zero]
    refine squeeze_zero_norm (a := fun n => |v n| * (distortionSlope g γ a / (1 - γ)))
      (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_slope_le_distortionSlope hg hm hγ0 hγ1 ha ha1 (hdom n)) (abs_nonneg _)
    · simpa using hv.abs.mul_const (distortionSlope g γ a / (1 - γ))
  · have hev : ∀ᶠ n in atTop, 0 < v n := hv.eventually (lt_mem_nhds hv0)
    have ha1' : a < 1 := by
      obtain ⟨n, hn⟩ := hev.exists
      have := (hdom n).2
      nlinarith [mul_pos (ht n) hn]
    have hy' : Tendsto (fun n => a + t n * v n) atTop (𝓝[>] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hy, hev.mono fun n hn => by
        show a < a + t n * v n
        nlinarith [ht n]⟩
    rw [concaveDirDeriv_of_nonneg hv0.le, mul_comm]
    exact hv.mul ((tendsto_slope_distortionRightDeriv hg ha ha1').comp hy')

end OneSided

section General

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ℝ → ℝ} {γ : ℝ} {w F b : α → ℝ}

/-- Measurability of the derivative integrand `x ↦ concaveDirDeriv g (F x) (w x e(h)(x))`, as
the a.e. limit of the measurable slope approximants. -/
theorem aestronglyMeasurable_concaveDirDeriv (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1))
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0) (h : E₀) :
    AEStronglyMeasurable (fun x => concaveDirDeriv g (F x) (w x * e h x)) ν := by
  have hv : AEMeasurable (fun x => w x * e h x) ν :=
    (hw.mul (he.aestronglyMeasurable h)).aemeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k x => rightSlopeApprox g k (F x) * max (w x * e h x) 0 +
      leftSlopeApprox g k (F x) * min (w x * e h x) 0) (fun k => ?_) ?_
  · exact ((((measurable_rightSlopeApprox hm k).comp_aemeasurable hFm.aemeasurable).mul
      (hv.max aemeasurable_const)).add (((measurable_leftSlopeApprox hm k).comp_aemeasurable
      hFm.aemeasurable).mul (hv.min aemeasurable_const))).aestronglyMeasurable
  · filter_upwards [hF01, hw0] with x hx hx0
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hwx, zero_mul, max_self, min_self, mul_zero, add_zero]
      rw [concaveDirDeriv_zero]
      exact tendsto_const_nhds
    have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
    exact ((tendsto_rightSlopeApprox hg hFpos hx.2).mul_const _).add
      ((tendsto_leftSlopeApprox hg hm hFpos hx.2).mul_const _)

/-- The domination of the derivative integrand:
`|concaveDirDeriv g (F x) (w x e(h)(x))| ≤ |w x| distortionSlope g γ (F x)/(1 − γ) ‖h‖` a.e. -/
theorem abs_concaveDirDeriv_le_distortionSlope (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0) (h : E₀) :
    ∀ᵐ x ∂ν, |concaveDirDeriv g (F x) (w x * e h x)| ≤
      |w x| * distortionSlope g γ (F x) / (1 - γ) * ‖h‖ := by
  filter_upwards [hF01, hw0] with x hx hx0
  rcases eq_or_ne (w x) 0 with hwx | hwx
  · simp [hwx, concaveDirDeriv_zero]
  have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
  have hS : 0 ≤ distortionSlope g γ (F x) / (1 - γ) :=
    div_nonneg (distortionSlope_nonneg hm (mul_pos hγ0 hFpos) (by nlinarith [hx.2]))
      (by linarith)
  refine (abs_concaveDirDeriv_le (abs_distortionRightDeriv_le hg hm hγ0 hγ1 hFpos hx.2)
    (abs_distortionLeftDeriv_le hg hm hγ0 hγ1 hFpos hx.2)).trans ?_
  rw [abs_mul]
  calc distortionSlope g γ (F x) / (1 - γ) * (|w x| * |e h x|)
      ≤ distortionSlope g γ (F x) / (1 - γ) * (|w x| * ‖h‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.abs_le h x) (abs_nonneg _)) hS
    _ = |w x| * distortionSlope g γ (F x) / (1 - γ) * ‖h‖ := by ring

/-- Continuity of the directional derivative `h ↦ ∫ concaveDirDeriv g (F x) (w x e(h)(x)) dν`
on all of `E₀`. -/
theorem continuous_integral_concaveDirDeriv (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν) :
    Continuous fun h : E₀ => ∫ x, concaveDirDeriv g (F x) (w x * e h x) ∂ν := by
  refine continuous_iff_continuousAt.2 fun h₀ => continuousAt_of_dominated
    (bound := fun x => |w x| * distortionSlope g γ (F x) / (1 - γ) * (‖h₀‖ + 1))
    (Eventually.of_forall fun h =>
      aestronglyMeasurable_concaveDirDeriv he hg hm hF01 hFm hw hw0 h) ?_
    ((hint.div_const _).mul_const _) ?_
  · filter_upwards [(continuous_norm.tendsto h₀).eventually (gt_mem_nhds (lt_add_one ‖h₀‖))]
      with h hh
    filter_upwards [abs_concaveDirDeriv_le_distortionSlope he hg hm hγ0 hγ1 hF01 hw0 h,
      hF01, hw0] with x hx hxF hx0
    rw [Real.norm_eq_abs]
    refine hx.trans (mul_le_mul_of_nonneg_left hh.le ?_)
    exact div_nonneg (abs_mul_distortionSlope_nonneg hm hγ0 hγ1 hxF hx0) (by linarith)
  · exact Eventually.of_forall fun x => ((continuous_concaveDirDeriv (F x)).comp
      (continuous_const.mul (he.continuous_apply x))).continuousAt

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.7, without Assumption 2.6 (a)**:
concave distortion functionals are quasi-Hadamard *directionally* differentiable
(KSZ15, Definition A.1, p. 43) with no differentiability hypothesis on `g`. Hypotheses: `g`
concave and nondecreasing on `[0, 1]`; `γ ∈ (0, 1)`; `F` a.e. strongly measurable with values
in `[0, 1]` a.e. and `g ∘ F − b` integrable; `w` a.e. strongly measurable, `w = 0` a.e. on
`{F = 0}`, `|w| · distortionSlope g γ ∘ F` integrable (KSZ15, Assumption 2.3 (b), p. 28);
`e` a bounded measurable evaluation (e.g. `B_m(α)`, increments with jumps); the domain `V_φ`
has values in `[0, 1]` a.e. Conclusion, for every tangent set `C₀ ⊆ E₀`: derivative
`h ↦ ∫ (g′(F(x)+) (w e(h))⁺(x) − g′(F(x)−) (w e(h))⁻(x)) dν(x)`, continuous on `E₀`. Under
Assumption 2.6 (a) this is KSZ15, (9) (`concaveDirDeriv_of_hasDerivAt`); in general it is
positively homogeneous but in general not linear (`sqrtKink_flatStep_deriv_flatIndicator`).
-/
theorem quasiHadamardDirDiff_distortionFunctional_concave_eval (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (distortionFunctional ν g b) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, concaveDirDeriv g (F x) (w x * e h x) ∂ν) := by
  refine ⟨(continuous_integral_concaveDirDeriv he hg hm hγ0 hγ1 hF01 hFm hw hw0
    hint).continuousOn, fun t h h₀ _ ht ht0 hh hdom => ?_⟩
  have hG : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := fun n => by
    simpa [weightedEmbedOf_apply] using hV _ (hdom n)
  have hG' : ∀ᵐ x ∂ν, ∀ n, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := ae_all_iff.2 hG
  simp only [inv_smul_distortionFunctional_sub_concave_eval he hg hm hγ0 hγ1 hF01 hFm hw hw0
    hint hF (ht _).ne' (hG _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (‖h₀‖ + 1) * (|w x| * distortionSlope g γ (F x)) / (1 - γ))
    (Eventually.of_forall fun n =>
      aestronglyMeasurable_quot_concave_eval he hm hF01 hFm hw (hG n)) ?_
    ((hint.const_mul _).div_const _) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    filter_upwards [hF01, hw0, hG n] with x hx hx0 hxG
    rw [Real.norm_eq_abs]
    refine (abs_quot_le_distortionSlope hg hm hγ0 hγ1 hx hx0 (ht n).ne' hxG).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [mul_comm (‖h₀‖ + 1)]
    exact mul_le_mul_of_nonneg_left ((he.abs_le (h n) x).trans hn.le)
      (abs_mul_distortionSlope_nonneg hm hγ0 hγ1 hx hx0)
  · filter_upwards [hF01, hw0, hG'] with x hx hx0 hxG
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hwx, zero_mul, mul_zero, add_zero, sub_self]
      rw [concaveDirDeriv_zero]
      exact tendsto_const_nhds
    have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
    exact tendsto_quot_concaveDirDeriv hg hm hγ0 hγ1 hFpos hx.2 ht ht0
      ((((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x)) hxG

end General

section DeltaMethod

variable {α E₀ : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ℝ → ℝ} {γ : ℝ} {w F b : α → ℝ}
  [MeasurableSpace E₀] [BorelSpace E₀]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- **The delta method for concave distortion functionals without Assumption 2.6 (a)**
(KSZ15, Theorem 3.1, p. 31, for the directional derivative of
`quasiHadamardDirDiff_distortionFunctional_concave_eval`), through
`QuasiHadamardDirDiff.deltaMethod_sub`. Hypotheses as there, plus `r_n → ∞`, `T_n ∈ V_φ` and
`r_n(T_n − F) = w e(Z_n)` for all large `n`, `Z_n ⇝ L` in `E₀` (Hoffmann-Jørgensen), `L` tight.
Conclusions: the remainder `r_n(ρ(T_n) − ρ(F)) − ρ̇(Z_n)` tends to `0` in outer probability and
`r_n(ρ(T_n) − ρ(F)) ⇝ L ∘ ρ̇⁻¹` with the possibly nonlinear `ρ̇`. -/
theorem distortionFunctional_concave_dirDeltaMethod_eval (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν)
    (hF : Integrable (fun x => g (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {T : ∀ n, Ω n → α → ℝ} (hT : ∀ᶠ n in atTop, ∀ ω, T n ω ∈ Vφ) {Z : ∀ n, Ω n → E₀}
    (hZ : ∀ᶠ n in atTop, ∀ ω, weightedEmbedOf w e (Z n ω) = r n • (T n ω - F))
    {L : Measure E₀} (hconv : WeakConv μ Z atTop L)
    (hcpt : ∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε <
      ‖r n • (distortionFunctional ν g b (T n ω) - distortionFunctional ν g b F) -
        ∫ x, concaveDirDeriv g (F x) (w x * e (Z n ω) x) ∂ν‖}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n • (distortionFunctional ν g b (T n ω) -
      distortionFunctional ν g b F)) atTop
      (L.map fun h => ∫ x, concaveDirDeriv g (F x) (w x * e h x) ∂ν) :=
  (quasiHadamardDirDiff_distortionFunctional_concave_eval he hg hm hγ0 hγ1 hF01 hFm hw hw0 hint
    hF hV univ).deltaMethod_sub
    (fun _ _ => (continuous_integral_concaveDirDeriv he hg hm hγ0 hγ1 hF01 hFm hw hw0
      hint).continuousAt) hr hT hZ hconv
    fun η hη => let ⟨C, hC, hL⟩ := hcpt η hη; ⟨C, hC, subset_univ _, hL⟩

end DeltaMethod

section CDF

open ProbabilityTheory

/-- **KSZ15, Theorem 2.7, without Assumption 2.6 (a), for distribution functions on `ℝ`**:
`distortionOfCDF g` is quasi-Hadamard directionally differentiable at `F` along `w e`
with derivative `h ↦ ∫ concaveDirDeriv g (F x) (w(x) e(h)(x)) dx`, under the hypotheses of
`quasiHadamardDirDiff_distortionFunctional_concave_eval` with `ν` Lebesgue and
`b = 1_{[0,∞)}` (KSZ15: `w = 1_{0 < F < 1}/ϕ`, `E₀ ⊇ D_{ϕ,F₀}` with `E₀ = B_m(ℝ)`). -/
theorem quasiHadamardDirDiff_distortionOfCDF_concave_eval {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {e : E₀ →ₗ[ℝ] (ℝ → ℝ)} (he : IsBoundedEval volume e) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) {F w : ℝ → ℝ} (hF01 : ∀ᵐ x, F x ∈ Icc (0 : ℝ) 1)
    (hFm : AEStronglyMeasurable F volume) (hw : AEStronglyMeasurable w volume)
    (hw0 : ∀ᵐ x, F x = 0 → w x = 0)
    (hint : Integrable fun x => |w x| * distortionSlope g γ (F x))
    (hF : Integrable fun t => g (F t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    {Vφ : Set (ℝ → ℝ)} (hV : ∀ G ∈ Vφ, ∀ᵐ x, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (distortionOfCDF g) Vφ F (weightedEmbedOf w e) C₀
      (fun h => ∫ x, concaveDirDeriv g (F x) (w x * e h x)) :=
  quasiHadamardDirDiff_distortionFunctional_concave_eval he hg hm hγ0 hγ1 hF01 hFm hw hw0 hint
    hF hV C₀

variable (P : Measure ℝ) [IsProbabilityMeasure P]

/-- **The delta method for concave distortion risk measures at the empirical distribution
function, without Assumption 2.6 (a)**
(KSZ15, Theorem 3.1, p. 31, with Example 3.3, p. 32). As
`distortionOfCDF_empiricalCDF_concave_deltaMethod`, without the differentiability hypothesis:
`X₁, X₂, …` i.i.d. with law `P`, `F = cdf P > 0` a.e., a measurable weight `φ > 0` such that
`weightedIndicatorClass φ` is `P`-Donsker, `g` concave and nondecreasing on `[0, 1]`,
`∫ (1/φ) distortionSlope g γ ∘ F < ∞` and `g ∘ F − 1_{[0,∞)}` integrable. Then
`Zₙ = φ √n (𝔽ₙ − F) ⇝ L` (tight) in `B_m(ℝ)`, the remainder tends to `0` in outer probability, and
`√n (ρ_g(𝔽ₙ) − ρ_g(F)) ⇝ L ∘ ρ̇⁻¹` with `ρ̇(h) = ∫ concaveDirDeriv g (F x) (h(x)/φ(x)) dx`. -/
theorem distortionOfCDF_empiricalCDF_concave_dirDeltaMethod {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ0 : ∀ t, 0 < φ t) (hDon : IsDonsker P (weightedIndicatorClass φ)) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hFpos : ∀ᵐ x, cdf P x ≠ 0)
    (hint : Integrable fun x => |(φ x)⁻¹| * distortionSlope g γ (cdf P x))
    (hF : Integrable fun t => g (cdf P t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t) :
    ∃ L : Measure (BoundedMeasurable ℝ), IsProbabilityMeasure L ∧
      (∀ η : ℝ, 0 < η → ∃ C, IsCompact C ∧ L Cᶜ ≤ ENNReal.ofReal η) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (weightedEmpProc P φ) atTop L ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => canonLaw P {ω | ε <
        ‖Real.sqrt n * (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P)) -
          ∫ x, concaveDirDeriv g (cdf P x)
            ((φ x)⁻¹ * boundedMeasurableEval ℝ (weightedEmpProc P φ n ω) x)‖})
        atTop (𝓝 0)) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => Real.sqrt n *
        (distortionOfCDF g (empiricalCDF n ω) - distortionOfCDF g (cdf P))) atTop
        (L.map fun h => ∫ x, concaveDirDeriv g (cdf P x)
          ((φ x)⁻¹ * boundedMeasurableEval ℝ h x)) := by
  obtain ⟨L, hL, hcpt, hconv⟩ := exists_weakConv_weightedEmpProc P hφ hDon
  obtain ⟨hB, -⟩ := hDon
  have := distortionFunctional_concave_dirDeltaMethod_eval
    (b := (Ici (0 : ℝ)).indicator fun _ => 1)
    (isBoundedEval_boundedMeasurableEval volume) hg hm hγ0 hγ1
    (Eventually.of_forall fun x => ⟨cdf_nonneg P x, cdf_le_one P x⟩)
    (monotone_cdf P).measurable.aestronglyMeasurable hφ.inv.aestronglyMeasurable
    (hFpos.mono fun x hx h0 => absurd h0 hx) hint hF
    (Vφ := {G | ∀ x, G x ∈ Icc (0 : ℝ) 1}) (fun G hG => Eventually.of_forall hG)
    tendsto_sqrt_natCast_atTop_atTop (T := fun n ω => empiricalCDF n ω)
    (Eventually.of_forall fun n ω => empiricalCDF_mem_Icc n ω) (Eventually.of_forall fun n ω =>
      weightedEmbedOf_weightedEmpProc P hφ (fun t => (hφ0 t).ne') hB n ω) hconv hcpt
  exact ⟨L, hL, hcpt, hconv, this⟩

end CDF

section FiniteSup

variable {V E₀ ι : Type*} {s : Finset ι} {φ : ι → V → ℝ} {θ : V}

open Classical in
/-- The active indices `{i ∈ s | φ_i(θ) = max_{k ∈ s} φ_k(θ)}` of a finite family at `θ`. -/
noncomputable def activeIndices (s : Finset ι) (hs : s.Nonempty) (φ : ι → V → ℝ) (θ : V) :
    Finset ι :=
  s.filter fun i => φ i θ = s.sup' hs fun k => φ k θ

theorem mem_activeIndices {hs : s.Nonempty} {i : ι} :
    i ∈ activeIndices s hs φ θ ↔ i ∈ s ∧ φ i θ = s.sup' hs fun k => φ k θ := by
  classical
  unfold activeIndices
  convert Finset.mem_filter

theorem activeIndices_nonempty (hs : s.Nonempty) : (activeIndices s hs φ θ).Nonempty := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs fun k => φ k θ
  exact ⟨i, mem_activeIndices.2 ⟨hi, heq.symm⟩⟩

theorem activeIndices_subset (hs : s.Nonempty) : activeIndices s hs φ θ ⊆ s :=
  fun _ hi => (mem_activeIndices.1 hi).1

variable [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {φ' : ι → E₀ → ℝ} {Vφ : Set V} {j : E₀ →ₗ[ℝ] V} {C₀ : Set E₀}

/-- **The maximum of finitely many quasi-Hadamard directionally differentiable functionals** is
quasi-Hadamard directionally differentiable, with derivative the maximum of the derivatives
over the active indices: `(max_{i ∈ s} φ_i)′_θ(h) = max_{i ∈ A(θ)} φ′_i(h)`,
`A(θ) = {i ∈ s | φ_i(θ) = max_{k ∈ s} φ_k(θ)}`. This is the finite case of the
Hadamard directional derivative of the supremum map on `ℓ^∞(𝒢)` combined with the chain rule
(the route of Krätschmer, Schied and Zähle (2015), Section 4.3, p. 37); for a finite index set
the limit `ε ↓ 0` over the `ε`-active sets in their (7) is attained, giving their (8). -/
theorem QuasiHadamardDirDiff.finset_sup' (hs : s.Nonempty)
    (hφ : ∀ i ∈ s, QuasiHadamardDirDiff (φ i) Vφ θ j C₀ (φ' i)) :
    QuasiHadamardDirDiff (fun x => s.sup' hs fun i => φ i x) Vφ θ j C₀
      (fun h => (activeIndices s hs φ θ).sup' (activeIndices_nonempty hs) fun i => φ' i h) := by
  set A := activeIndices s hs φ θ with hAdef
  have hA : A.Nonempty := activeIndices_nonempty hs
  have hAs : A ⊆ s := activeIndices_subset hs
  refine ⟨fun h₀ h₀C => ?_, fun t h h₀ h₀C ht ht0 hh hdom => ?_⟩
  · exact Tendsto.finset_sup'_nhds_apply hA fun i hi => (hφ i (hAs hi)).continuousOn h₀ h₀C
  set M := s.sup' hs fun i => φ i θ with hMdef
  set x : ℕ → V := fun n => θ + t n • j (h n) with hxdef
  have hq : ∀ i ∈ s, Tendsto (fun n => (t n)⁻¹ • (φ i (x n) - φ i θ)) atTop (𝓝 (φ' i h₀)) :=
    fun i hi => (hφ i hi).tendsto t h h₀ h₀C ht ht0 hh hdom
  have hval : ∀ i ∈ s, Tendsto (fun n => φ i (x n)) atTop (𝓝 (φ i θ)) := by
    intro i hi
    have h1 := ht0.smul (hq i hi)
    rw [zero_smul] at h1
    have h2 : Tendsto (fun n => φ i (x n) - φ i θ) atTop (𝓝 0) := h1.congr fun n => by
      rw [smul_smul, mul_inv_cancel₀ (ht n).ne', one_smul]
    simpa using h2.add_const (φ i θ)
  have hAM : (A.sup' hA fun i => φ i θ) = M := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hA fun i => φ i θ
    rw [he]
    exact (mem_activeIndices.1 hi).2
  have hsupA : Tendsto (fun n => A.sup' hA fun i => φ i (x n)) atTop (𝓝 M) := by
    rw [← hAM]
    exact Tendsto.finset_sup'_nhds_apply hA fun i hi => hval i (hAs hi)
  have hev : ∀ᶠ n in atTop,
      (s.sup' hs fun i => φ i (x n)) = A.sup' hA fun i => φ i (x n) := by
    have hle : ∀ i ∈ s, ∀ᶠ n in atTop, φ i (x n) ≤ A.sup' hA fun i => φ i (x n) := by
      intro i hi
      by_cases hiA : i ∈ A
      · exact Eventually.of_forall fun n => Finset.le_sup' (fun i => φ i (x n)) hiA
      · have hlt : φ i θ < M := lt_of_le_of_ne (Finset.le_sup' (fun i => φ i θ) hi)
          fun heq => hiA (mem_activeIndices.2 ⟨hi, heq⟩)
        exact ((hval i hi).eventually_lt hsupA hlt).mono fun n hn => hn.le
    filter_upwards [(eventually_all_finset s).2 hle] with n hn
    exact le_antisymm (Finset.sup'_le hs _ hn) (Finset.sup'_mono _ hAs hA)
  refine (Tendsto.finset_sup'_nhds_apply hA fun i hi => hq i (hAs hi)).congr' ?_
  filter_upwards [hev] with n hn
  show (A.sup' hA fun i => (t n)⁻¹ • (φ i (x n) - φ i θ)) =
    (t n)⁻¹ • ((s.sup' hs fun i => φ i (x n)) - M)
  have hmono : Monotone fun y : ℝ => (t n)⁻¹ • (y - M) := fun a b hab =>
    smul_le_smul_of_nonneg_left (sub_le_sub_right hab M) (inv_nonneg.2 (ht n).le)
  have key := Finset.apply_sup'_eq_sup'_comp hA (f := fun i => φ i (x n))
    (fun y : ℝ => (t n)⁻¹ • (y - M)) fun a b => hmono.map_max
  rw [hn]
  refine (Finset.sup'_congr hA rfl fun i hi => ?_).trans key.symm
  rw [Function.comp_apply, (mem_activeIndices.1 hi).2, ← hMdef]

/-- The family `(x ↦ x, x ↦ −x)` indexed by `Bool`. -/
def absPair (b : Bool) (y : ℝ) : ℝ := if b then y else -y

theorem finset_univ_sup'_bool (f : Bool → ℝ) :
    (Finset.univ : Finset Bool).sup' Finset.univ_nonempty f = max (f true) (f false) := by
  simp [Fintype.univ_bool, Finset.sup'_insert]

/-- Non-vacuity of `QuasiHadamardDirDiff.finset_sup'` with two active indices:
`|x| = max(x, −x)` on `ℝ` at `0` has the directional derivative `h ↦ max(h, −h) = |h|`. -/
theorem quasiHadamardDirDiff_abs_eq_finset_sup' :
    QuasiHadamardDirDiff (fun x : ℝ => (Finset.univ : Finset Bool).sup' Finset.univ_nonempty
      fun b => absPair b x) univ 0 LinearMap.id univ (fun h => |h|) := by
  have hφ : ∀ b ∈ (Finset.univ : Finset Bool),
      QuasiHadamardDirDiff (absPair b) univ (0 : ℝ) LinearMap.id univ (absPair b) := by
    intro b _
    cases b
    · refine ⟨continuous_neg.continuousOn, fun t h h₀ _ ht _ hh _ => ?_⟩
      simpa [absPair, (ht _).ne'] using hh.neg
    · refine ⟨continuousOn_id, fun t h h₀ _ ht _ hh _ => ?_⟩
      simpa [absPair, (ht _).ne'] using hh
  have h := QuasiHadamardDirDiff.finset_sup' Finset.univ_nonempty hφ
  have hA : activeIndices (Finset.univ : Finset Bool) Finset.univ_nonempty absPair (0 : ℝ) =
      Finset.univ := by
    ext b
    simp only [mem_activeIndices, Finset.mem_univ, true_and, iff_true, finset_univ_sup'_bool]
    cases b <;> simp [absPair]
  convert h using 2 with k
  simp only [hA, finset_univ_sup'_bool, absPair, ite_true, Bool.false_eq_true, ite_false]
  exact abs_eq_max_neg

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.4, for a finite Kusuoka family**
(p. 28, formula (8)): the risk functional `G ↦ max_{i ∈ s} ρ_{g_i}(G)` of a finite family of
concave distortions `g_i` (each as in `quasiHadamardDirDiff_distortionFunctional_concave_eval`,
with its own `γ_i`, common `F`, `w`, `b`) is quasi-Hadamard directionally differentiable at
`F`, with derivative the maximum, over the indices `i` with `ρ_{g_i}(F) = max_k ρ_{g_k}(F)`, of
`h ↦ ∫ concaveDirDeriv g_i (F x) (w(x) e(h)(x)) dν(x)`. Compared with KSZ15: the Kusuoka family
is finite (KSZ15: compact `𝒢_ρ` from Theorem 2.2); no Assumption 2.3 (a) or 2.6 (a) is needed,
and one-sided derivatives replace `g′`. -/
theorem quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} (he : IsBoundedEval ν e)
    {w F b : α → ℝ} (hs : s.Nonempty) {g : ι → ℝ → ℝ} {γ : ι → ℝ}
    (hg : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i ∈ s, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : ∀ i ∈ s, 0 < γ i) (hγ1 : ∀ i ∈ s, γ i < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i ∈ s, Integrable (fun x => |w x| * distortionSlope (g i) (γ i) (F x)) ν)
    (hF : ∀ i ∈ s, Integrable (fun x => g i (F x) - b x) ν) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (fun G => s.sup' hs fun i => distortionFunctional ν (g i) b G) Vφ F
      (weightedEmbedOf w e) C₀
      (fun h => (activeIndices s hs (fun i => distortionFunctional ν (g i) b) F).sup'
        (activeIndices_nonempty hs) fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν) :=
  QuasiHadamardDirDiff.finset_sup' hs fun i hi =>
    quasiHadamardDirDiff_distortionFunctional_concave_eval he (hg i hi) (hm i hi) (hγ0 i hi)
      (hγ1 i hi) hF01 hFm hw hw0 (hint i hi) (hF i hi) hV C₀

end FiniteSup

section Witness

/-- The concave distortion `g(u) = min(2√u, 1)`: derivative unbounded at `0` (so `g` is not
Lipschitz on `[0, 1]`) and a kink at `u = 1/4` (`g′(1/4−) = 2`, `g′(1/4+) = 0`). -/
noncomputable def sqrtKinkDistortion (u : ℝ) : ℝ := min (2 * Real.sqrt u) 1

/-- A continuous distribution function with a flat part at level `1/4`:
`F(x) = 0` (`x ≤ 0`), `x` (`0 ≤ x ≤ 1/4`), `1/4` (`1/4 ≤ x ≤ 1/2`), `x − 1/4`
(`1/2 ≤ x ≤ 5/4`), `1` (`x ≥ 5/4`). -/
noncomputable def flatStepCDF (x : ℝ) : ℝ :=
  min 1 (max 0 x - max 0 (min (x - 1 / 4) (1 / 4)))

theorem continuous_flatStepCDF : Continuous flatStepCDF := by
  unfold flatStepCDF
  fun_prop

theorem flatStepCDF_mem (x : ℝ) : flatStepCDF x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, min_le_left _ _⟩
  simp only [flatStepCDF, min_def, max_def]
  split_ifs <;> linarith

theorem flatStepCDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : flatStepCDF x = 0 := by
  simp only [flatStepCDF, min_def, max_def]
  split_ifs <;> linarith

theorem flatStepCDF_of_ge {x : ℝ} (hx : 5 / 4 ≤ x) : flatStepCDF x = 1 := by
  simp only [flatStepCDF, min_def, max_def]
  split_ifs <;> linarith

theorem flatStepCDF_of_mem_flat {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    flatStepCDF x = 1 / 4 := by
  obtain ⟨h1, h2⟩ := hx
  simp only [flatStepCDF, min_def, max_def]
  split_ifs <;> linarith

theorem le_flatStepCDF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : x / 4 ≤ flatStepCDF x := by
  obtain ⟨h1, h2⟩ := hx
  simp only [flatStepCDF, min_def, max_def]
  split_ifs <;> linarith

theorem concaveOn_sqrtKinkDistortion : ConcaveOn ℝ (Icc 0 1) sqrtKinkDistortion := by
  have h1 : ConcaveOn ℝ (Icc 0 1) fun u : ℝ => (2 : ℝ) • Real.sqrt u :=
    ((Real.strictConcaveOn_sqrt.concaveOn).subset Icc_subset_Ici_self (convex_Icc 0 1)).smul
      (by norm_num)
  exact h1.inf (concaveOn_const 1 (convex_Icc 0 1))

theorem monotoneOn_sqrtKinkDistortion : MonotoneOn sqrtKinkDistortion (Icc 0 1) :=
  fun _ _ _ _ hxy => min_le_min (by have := Real.sqrt_le_sqrt hxy; linarith) le_rfl

theorem continuous_sqrtKinkDistortion : Continuous sqrtKinkDistortion := by
  unfold sqrtKinkDistortion
  fun_prop

theorem sqrtKinkDistortion_zero : sqrtKinkDistortion 0 = 0 := by
  simp [sqrtKinkDistortion]

theorem sqrtKinkDistortion_one : sqrtKinkDistortion 1 = 1 := by
  norm_num [sqrtKinkDistortion]

/-- `distortionSlope g (1/4) a = 4/√a` for `g = sqrtKinkDistortion`, `0 < a ≤ 1`. -/
theorem distortionSlope_sqrtKinkDistortion {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    distortionSlope sqrtKinkDistortion (1 / 4) a = 4 / Real.sqrt a := by
  have hs : Real.sqrt (1 / 4 * a) = 1 / 2 * Real.sqrt a := by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hle : Real.sqrt a ≤ 1 := Real.sqrt_le_one.2 ha1
  have hval : sqrtKinkDistortion (1 / 4 * a) = Real.sqrt a := by
    rw [sqrtKinkDistortion, hs, show 2 * (1 / 2 * Real.sqrt a) = Real.sqrt a by ring,
      min_eq_left hle]
  rw [distortionSlope, hval, sqrtKinkDistortion_zero, sub_zero, div_eq_div_iff (by positivity)
    hsa.ne']
  have h2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  nlinarith [h2]

/-- At the kink `u = 1/4`: `g′(1/4+) = 0`. -/
theorem distortionRightDeriv_sqrtKinkDistortion :
    distortionRightDeriv sqrtKinkDistortion (1 / 4) = 0 := by
  have h : HasDerivWithinAt sqrtKinkDistortion 0 (Icc (1 / 4) 1) (1 / 4) := by
    refine (hasDerivWithinAt_const (1 / 4 : ℝ) (Icc (1 / 4 : ℝ) 1) (1 : ℝ)).congr
      (fun y hy => ?_) ?_
    · have : 1 ≤ 2 * Real.sqrt y := by
        have h4 : Real.sqrt (1 / 4) ≤ Real.sqrt y := Real.sqrt_le_sqrt hy.1
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
        linarith
      exact min_eq_right this
    · have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [sqrtKinkDistortion, this]
      norm_num
  exact h.derivWithin (uniqueDiffOn_Icc (by norm_num) _ (left_mem_Icc.2 (by norm_num)))

/-- At the kink `u = 1/4`: `g′(1/4−) = 2`. -/
theorem distortionLeftDeriv_sqrtKinkDistortion :
    distortionLeftDeriv sqrtKinkDistortion (1 / 4) = 2 := by
  have hq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : HasDerivAt (fun u => 2 * Real.sqrt u) 2 (1 / 4) := by
    have := (Real.hasDerivAt_sqrt (by norm_num : (1 / 4 : ℝ) ≠ 0)).const_mul 2
    rw [hq] at this
    convert this using 1
    norm_num
  have h : HasDerivWithinAt sqrtKinkDistortion 2 (Icc 0 (1 / 4)) (1 / 4) := by
    refine hd.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · have : 2 * Real.sqrt y ≤ 1 := by
        have h4 : Real.sqrt y ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hy.2
        rw [hq] at h4
        linarith
      exact min_eq_left this
    · simp only [sqrtKinkDistortion, hq]
      norm_num
  exact h.derivWithin (uniqueDiffOn_Icc (by norm_num) _ (right_mem_Icc.2 (by norm_num)))

/-- The directional derivative at the kink is `v ↦ 2 min(v, 0)`: not linear. -/
theorem concaveDirDeriv_sqrtKinkDistortion_quarter (v : ℝ) :
    concaveDirDeriv sqrtKinkDistortion (1 / 4) v = 2 * min v 0 := by
  rw [concaveDirDeriv, distortionRightDeriv_sqrtKinkDistortion,
    distortionLeftDeriv_sqrtKinkDistortion, zero_mul, zero_add]

/-- `sqrtKinkDistortion` is not Lipschitz on `[0, 1]`. -/
theorem not_lipschitzOnWith_sqrtKinkDistortion (K : NNReal) :
    ¬ LipschitzOnWith K sqrtKinkDistortion (Icc 0 1) := by
  intro hK
  set c : ℝ := (K : ℝ) + 1 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : 1 ≤ c := by rw [hc]; linarith [K.coe_nonneg]
  set x : ℝ := (2 * c) ^ 2 with hx
  have hx1 : x⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩
  have hsx : Real.sqrt x⁻¹ = (2 * c)⁻¹ := by
    rw [Real.sqrt_inv, hx, Real.sqrt_sq (by positivity)]
  have hval : sqrtKinkDistortion x⁻¹ = c⁻¹ := by
    rw [sqrtKinkDistortion, hsx, mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero),
      one_mul, min_eq_left (inv_le_one_of_one_le₀ hc1)]
  have h := hK.dist_le_mul _ hx1 _ ⟨le_rfl, zero_le_one⟩
  rw [hval, sqrtKinkDistortion_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_pos (inv_pos.2 hc0), abs_of_pos (by positivity)] at h
  have hK' : (K : ℝ) = c - 1 := by rw [hc]; ring
  rw [hK', hx] at h
  have h2 : c⁻¹ * ((2 * c) ^ 2) ≤ (c - 1) := by
    have hpos : 0 < (2 * c) ^ 2 := by positivity
    calc c⁻¹ * (2 * c) ^ 2 ≤ (c - 1) * ((2 * c) ^ 2)⁻¹ * (2 * c) ^ 2 :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = c - 1 := by field_simp
  have h3 : c⁻¹ * (2 * c) ^ 2 = 4 * c := by field_simp; ring
  rw [h3] at h2
  linarith

/-- The weight `w = 1_{(0,1)}` (KSZ15's weight `ϕ = 1` restricted to `(0, 1)`; for
`F = flatStepCDF` KSZ15's increments may be nonzero on `(0, 5/4)`, so this is a strict
restriction). -/
noncomputable def unitIntervalWeight (x : ℝ) : ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ => 1) x

/-- The integrability condition (KSZ15, Assumption 2.3 (b)) for the witness:
`∫_0^1 distortionSlope g (1/4) (F x) dx < ∞`, with `distortionSlope g (1/4) (F x) = 4/√(F x)`
and `F x ≥ x/4` on `(0, 1)`, dominated by `8 x^{−1/2}`. -/
theorem integrable_sqrtKink_flatStep :
    Integrable fun x => |unitIntervalWeight x| *
      distortionSlope sqrtKinkDistortion (1 / 4) (flatStepCDF x) := by
  have hmeas : Measurable fun x => distortionSlope sqrtKinkDistortion (1 / 4) (flatStepCDF x) := by
    unfold distortionSlope
    have hc : Continuous fun x => sqrtKinkDistortion (1 / 4 * flatStepCDF x) -
        sqrtKinkDistortion 0 :=
      (continuous_sqrtKinkDistortion.comp (continuous_const.mul continuous_flatStepCDF)).sub
        continuous_const
    exact hc.measurable.div (continuous_const.mul continuous_flatStepCDF).measurable
  have hI : IntegrableOn (fun x : ℝ => 8 * x ^ (-(1 / 2 : ℝ))) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by norm_num)).const_mul 8
  have hOn : IntegrableOn (fun x => distortionSlope sqrtKinkDistortion (1 / 4) (flatStepCDF x))
      (Ioo 0 1) := by
    refine Integrable.mono' hI hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hF := le_flatStepCDF hx
    have hFpos : 0 < flatStepCDF x := by linarith [hx.1]
    rw [distortionSlope_sqrtKinkDistortion hFpos (flatStepCDF_mem x).2, Real.norm_eq_abs,
      abs_of_pos (by positivity), Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.sqrt_pos.2 hFpos) (Real.sqrt_pos.2 hx.1)]
    have h4 : Real.sqrt x ≤ Real.sqrt (4 * flatStepCDF x) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at h4
    linarith
  refine (hOn.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall fun x => ?_)
  dsimp only [unitIntervalWeight]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx, abs_one, one_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero, zero_mul]

/-- For continuous `g` with `g(0) = 0`, `g(1) = 1`, `g ∘ F − 1_{[0,∞)}` is integrable at
`F = flatStepCDF` (it vanishes off `[0, 5/4]`). -/
theorem integrable_comp_flatStepCDF_sub {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : g 0 = 0)
    (hg1 : g 1 = 1) :
    Integrable fun t => g (flatStepCDF t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  have hc : IntegrableOn (fun t => g (flatStepCDF t) - 1) (Icc 0 (5 / 4)) :=
    ((hgc.comp continuous_flatStepCDF).sub continuous_const).continuousOn.integrableOn_Icc
  refine (hc.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rcases lt_or_ge t 0 with h0 | h0
  · rw [indicator_of_notMem (show t ∉ Icc (0 : ℝ) (5 / 4) from fun h => (not_le.2 h0) h.1), flatStepCDF_of_nonpos h0.le, hg0,
      indicator_of_notMem (show t ∉ Ici (0 : ℝ) from fun h => (not_le.2 h0) h), sub_zero]
  · rcases le_or_gt t (5 / 4) with h1 | h1
    · rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) (5 / 4) from ⟨h0, h1⟩),
        indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0)]
    · rw [indicator_of_notMem (show t ∉ Icc (0 : ℝ) (5 / 4) from fun h => (not_le.2 h1) h.2), flatStepCDF_of_ge h1.le, hg1,
        indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0), sub_self]

theorem integrable_sqrtKink_flatStep_sub :
    Integrable fun t => sqrtKinkDistortion (flatStepCDF t) -
      (Ici (0 : ℝ)).indicator (fun _ => 1) t :=
  integrable_comp_flatStepCDF_sub continuous_sqrtKinkDistortion sqrtKinkDistortion_zero
    sqrtKinkDistortion_one

theorem unitIntervalWeight_eq_zero_of_flatStepCDF_eq_zero (x : ℝ) :
    flatStepCDF x = 0 → unitIntervalWeight x = 0 := by
  intro hx
  refine indicator_of_notMem (fun hmem => ?_) _
  have := le_flatStepCDF hmem
  linarith [hmem.1]

/-- **Non-vacuity of `quasiHadamardDirDiff_distortionOfCDF_concave_eval`** with every hypothesis
discharged, in a case outside both earlier theorems,
`quasiHadamardDiff_distortionFunctional_concave` (which needs Assumption 2.6 (a)) and
`quasiHadamardDirDiff_distortionFunctional_of_oneSided` (which needs Lipschitz `g`): the
distortion `g(u) = min(2√u, 1)` is
concave, not Lipschitz on `[0, 1]` (`not_lipschitzOnWith_sqrtKinkDistortion`) and has a kink at
`1/4`, and the distribution function `F = flatStepCDF` equals `1/4` on `[1/4, 1/2]`
(`flatStepCDF_of_mem_flat`), so KSZ15's Assumption 2.6 (a) fails there; the weight is
`w = 1_{(0,1)}` (`ϕ = 1`, support of `dF` compact, KSZ15, Remark 2.12, p. 30; a strict
restriction of KSZ15's increments, which for this `F` may be nonzero on all of
`(F^→(0), F^←(1)) = (0, 5/4)`), `γ = 1/4`, and increments range over the bounded measurable
functions (jumps allowed). The derivative is `h ↦ ∫_0^1 concaveDirDeriv g (F x) h(x) dx`, whose
integrand on `[1/4, 1/2]` is `2 min(h(x), 0)` (`concaveDirDeriv_sqrtKinkDistortion_quarter`);
it is not linear (`sqrtKink_flatStep_deriv_flatIndicator`). -/
theorem quasiHadamardDirDiff_distortionOfCDF_sqrtKink_flatStep :
    QuasiHadamardDirDiff (distortionOfCDF sqrtKinkDistortion)
      {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1} flatStepCDF
      (weightedEmbedOf unitIntervalWeight (boundedMeasurableEval ℝ)) univ
      (fun h => ∫ x, concaveDirDeriv sqrtKinkDistortion (flatStepCDF x)
        (unitIntervalWeight x * boundedMeasurableEval ℝ h x)) := by
  exact quasiHadamardDirDiff_distortionOfCDF_concave_eval
    (isBoundedEval_boundedMeasurableEval volume) concaveOn_sqrtKinkDistortion
    monotoneOn_sqrtKinkDistortion (γ := 1 / 4) (by norm_num) (by norm_num)
    (Eventually.of_forall flatStepCDF_mem) continuous_flatStepCDF.aestronglyMeasurable
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    (Eventually.of_forall unitIntervalWeight_eq_zero_of_flatStepCDF_eq_zero)
    integrable_sqrtKink_flatStep integrable_sqrtKink_flatStep_sub
    (fun G hG => Eventually.of_forall hG) univ

/-- The indicator of `[1/4, 1/2]` as a bounded measurable function. -/
noncomputable def flatIndicatorBM : BoundedMeasurable ℝ :=
  ⟨⟨fun x => (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x,
    memℓp_infty_iff.2 ⟨1, by
      rintro _ ⟨x, rfl⟩
      exact (norm_indicator_le_norm_self _ _).trans (by simp)⟩⟩,
    (measurable_const.indicator measurableSet_Icc : Measurable fun x : ℝ =>
      (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x)⟩

theorem boundedMeasurableEval_flatIndicatorBM (x : ℝ) :
    boundedMeasurableEval ℝ flatIndicatorBM x =
      (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) x := rfl

/-- **The derivative of the kinked example is not linear**: with `h = 1_{[1/4, 1/2]}`, the
derivative of `quasiHadamardDirDiff_distortionOfCDF_sqrtKink_flatStep` takes the value `0` at
`h` and `−1/2` at `−h`, so `ρ̇(h) + ρ̇(−h) ≠ 0`. -/
theorem sqrtKink_flatStep_deriv_flatIndicator :
    (∫ x, concaveDirDeriv sqrtKinkDistortion (flatStepCDF x)
        (unitIntervalWeight x * boundedMeasurableEval ℝ flatIndicatorBM x)) = 0 ∧
    (∫ x, concaveDirDeriv sqrtKinkDistortion (flatStepCDF x)
        (unitIntervalWeight x * boundedMeasurableEval ℝ (-flatIndicatorBM) x)) = -1 / 2 := by
  have hw : ∀ x ∈ Icc (1 / 4 : ℝ) (1 / 2), unitIntervalWeight x = 1 := fun x hx =>
    indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hx.1], by linarith [hx.2]⟩) _
  constructor
  · have h0 : (fun x => concaveDirDeriv sqrtKinkDistortion (flatStepCDF x)
        (unitIntervalWeight x * boundedMeasurableEval ℝ flatIndicatorBM x)) = fun _ => 0 := by
      funext x
      rw [boundedMeasurableEval_flatIndicatorBM]
      by_cases hx : x ∈ Icc (1 / 4 : ℝ) (1 / 2)
      · rw [indicator_of_mem hx, hw x hx, flatStepCDF_of_mem_flat hx, mul_one,
          concaveDirDeriv_sqrtKinkDistortion_quarter]
        norm_num
      · rw [indicator_of_notMem hx, mul_zero, concaveDirDeriv_zero]
    rw [h0, integral_zero]
  · have h1 : (fun x => concaveDirDeriv sqrtKinkDistortion (flatStepCDF x)
        (unitIntervalWeight x * boundedMeasurableEval ℝ (-flatIndicatorBM) x)) =
        (Icc (1 / 4 : ℝ) (1 / 2)).indicator (fun _ => (-2 : ℝ)) := by
      funext x
      rw [map_neg, Pi.neg_apply, boundedMeasurableEval_flatIndicatorBM]
      by_cases hx : x ∈ Icc (1 / 4 : ℝ) (1 / 2)
      · rw [indicator_of_mem hx, indicator_of_mem hx, hw x hx, flatStepCDF_of_mem_flat hx,
          concaveDirDeriv_sqrtKinkDistortion_quarter]
        norm_num
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, neg_zero, mul_zero,
          concaveDirDeriv_zero]
    rw [h1, integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num

/-- The pair of concave distortions `(min(2√u, 1), u)` indexed by `Bool`. -/
noncomputable def sqrtKinkOrMean (b : Bool) (u : ℝ) : ℝ := if b then sqrtKinkDistortion u else u

/-- **Non-vacuity of `quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval`**:
the risk functional `max(ρ_g, ρ_id)` with `g = sqrtKinkDistortion` (a Kusuoka family of two
concave distortions; `ρ_id` is minus the mean) at `F = flatStepCDF`, weight `1_{(0,1)}`,
bounded measurable increments, every hypothesis discharged. Here only the index of
`sqrtKinkDistortion` is active (`g(u) > u` on `(0, 1)` and `F ∈ (0, 1)` on a set of positive
measure; this is not formalized), so the maximum over active indices is trivial; for two active
indices see `quasiHadamardDirDiff_abs_eq_finset_sup'`. -/
theorem quasiHadamardDirDiff_sup_sqrtKinkOrMean_flatStep :
    QuasiHadamardDirDiff (fun G => (Finset.univ : Finset Bool).sup' Finset.univ_nonempty
        fun b => distortionOfCDF (sqrtKinkOrMean b) G)
      {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1} flatStepCDF
      (weightedEmbedOf unitIntervalWeight (boundedMeasurableEval ℝ)) univ
      (fun h => (activeIndices Finset.univ Finset.univ_nonempty
          (fun b => distortionOfCDF (sqrtKinkOrMean b)) flatStepCDF).sup'
        (activeIndices_nonempty Finset.univ_nonempty) fun b => ∫ x,
          concaveDirDeriv (sqrtKinkOrMean b) (flatStepCDF x)
            (unitIntervalWeight x * boundedMeasurableEval ℝ h x)) := by
  have hm1 : Integrable fun x => |unitIntervalWeight x| *
      distortionSlope (sqrtKinkOrMean false) (1 / 4) (flatStepCDF x) := by
    refine ((integrableOn_const (s := Ioo (0 : ℝ) 1) (C := (1 : ℝ))
      (by simp)).integrable_indicator measurableSet_Ioo).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only [unitIntervalWeight]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hFpos : 0 < flatStepCDF x := by linarith [le_flatStepCDF hx, hx.1]
      simp only [indicator_of_mem hx, abs_one, one_mul, distortionSlope, sqrtKinkOrMean,
        Bool.false_eq_true, ite_false, sub_zero]
      rw [div_self (by positivity)]
    · simp only [indicator_of_notMem hx, abs_zero, zero_mul]
  refine quasiHadamardDirDiff_finset_sup'_distortionFunctional_concave_eval
    (isBoundedEval_boundedMeasurableEval volume) Finset.univ_nonempty (γ := fun _ => 1 / 4)
    (fun b _ => ?_) (fun b _ => ?_) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (Eventually.of_forall flatStepCDF_mem) continuous_flatStepCDF.aestronglyMeasurable
    (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable
    (Eventually.of_forall unitIntervalWeight_eq_zero_of_flatStepCDF_eq_zero) (fun b _ => ?_)
    (fun b _ => ?_)
    (fun G hG => Eventually.of_forall hG) univ
  · cases b
    · exact concaveOn_id (convex_Icc 0 1)
    · exact concaveOn_sqrtKinkDistortion
  · cases b
    · exact monotone_id.monotoneOn _
    · exact monotoneOn_sqrtKinkDistortion
  · cases b
    · exact hm1
    · exact integrable_sqrtKink_flatStep
  · cases b
    · exact integrable_comp_flatStepCDF_sub continuous_id rfl rfl
    · exact integrable_sqrtKink_flatStep_sub

end Witness

end EmpiricalProcess
