/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosLocal
import EmpiricalProcess.Statistics.ZEstimators
import EmpiricalProcess.Literature.FangSantosDerivEstimator
import EmpiricalProcess.Literature.FangSantosEfronPretest

/-!
# Fang and Santos (2019): convex set projections (Sections 4 and 5)

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Section 4 "Convex set projections" (pp. 397–404) and Section 5 "Residual
wage inequality" (pp. 404–409); Supplementary Appendix, proofs of Propositions 4.1–4.3
(pp. 11–13).

## Setting

For a closed convex `Λ` in a Hilbert space `H` the paper tests `H₀ : θ₀ ∈ Λ` (display (38)) with
the statistic `r_n φ(θ̂_n)`, `φ(θ) = ‖θ − Π_Λ θ‖_H` (display (39)), where `Π_Λ` is the metric
projection. The tangent cone of `Λ` at `θ` is `T_θ = closure (⋃_{α ≥ 0} α{Λ − θ})` (display
(40), `convexTangentCone`). Here `H` is any real normed space `D`, `Λ ⊆ D` any convex set (not
necessarily closed), and `φ(θ) = d(θ, Λ)` (`Metric.infDist`), which is `‖θ − Π_Λ θ‖` when the
projection exists (`exists_mem_infDist_eq_norm_sub`: nonempty complete convex sets in real inner
product spaces). Correspondingly the derivative (41), `‖h − Π_{T_{θ₀}} h‖`, is written
`d(h, T_{θ₀})`.

## Main results

* `hadamardDirDiff_infDist` — **Proposition 4.1, Assumption 1 part** (p. 400): for `θ₀ ∈ Λ`,
  `φ` is Hadamard directionally differentiable at `θ₀` tangentially to all of `D` with
  `φ'(h) = d(h, T_{θ₀})` (display (41)). `weakConv_mul_infDist` — **display (42)**: under
  Assumption 2, `r_n φ(θ̂_n) ⇝ d(G₀, T_{θ₀})`, with the remainder (10) of Theorem 2.1.
* `convexOn_infDist_convexTangentCone` — **Proposition 4.2** (p. 401): `φ'` is convex
  (from `convexOn_infDist_of_convex`: the distance to a convex set is convex).
  `infDist_convexTangentCone_le_of_cone`, `measure_lt_infDist_convexTangentCone_le_of_cone` —
  the remark after Proposition 4.2 (p. 401): for a convex cone `Λ`, `d(h, T_{θ₀}) ≤ d(h, Λ)`, so
  the law of `d(G₀, Λ)` dominates that of `φ'(G₀)` stochastically.
* `projDerivEst` — the estimator (43) (p. 401). `derivEstConsistent_projDerivEst` —
  **Proposition 4.3** (p. 402): (43) satisfies Assumption 4 (with `κ_n/r_n → 0`, see below);
  `derivEstConsistent_projDerivEst_of_tendsto` allows a random threshold `κ_n` (Remark 4.1).
  `exists_eventually_measure_mul_norm_centre_gt_le` — the centre `Π_Λ θ̂_n` of (43) is
  `r_n`-consistent (display (S.56)). `abs_projDerivEst_sub_le` — display (S.54).
* `limsup_rejection_local_le_projection` — local size control of the projection test with the
  bootstrap critical value of p. 402 (p. 401: "Together, Propositions 4.1 and 4.2 and
  Corollary 3.2 imply ..."), from Corollary 3.2 (`HadamardDirDiff.limsup_rejection_local_le`).
* `convexTangentCone_polyhedron` — the tangent cone of a polyhedron (Remark 4.2, p. 402);
  `derivEstConsistent_polySelected` — the estimated tangent cone (44) gives an estimator
  satisfying Assumption 4 (Remark 4.2, p. 402, stated there as "straightforward to verify").
* Non-vacuity, in Example 4.1 (p. 399) with `d = 1` (`Λ = (−∞, 0]`, `θ₀ = 0` on the boundary,
  `φ'(h) = max{h, 0}` not linear) in the normal location model `N(λ/√n, 1)ⁿ` with the sample
  mean and the Efron bootstrap: `not_isLinearOn_infDist_convexTangentCone_Iic_zero`,
  `weakConv_mul_infDist_Iic_finMean`, `derivEstConsistent_projDerivEst_Iic_finMean`,
  `derivEstConsistent_polySelected_finMean`, `limsup_rejection_projection_Iic_efron`
  (`limsup_rejection_local_le_projection` at `λ = 0`), and
  `limsup_rejection_local_projection_Iic_efron` (local size control along every null path
  `λ ≤ 0`, through the contiguity results of `Literature/FangSantosQMD.lean`), every hypothesis
  discharged, with the instance `limsup_rejection_local_projection_Iic_efron_example`; and
  `convexTangentCone_polyhedron_Icc_one`, `exists_mem_infDist_Iic_eq_norm_sub`,
  `measure_lt_infDist_convexTangentCone_Iic_le`, `measure_lt_infDist_convexTangentCone_quadrant_le`
  for the deterministic statements.
* `not_derivEstConsistent_projDerivEst_of_div_sqrt` — **a misprint in Proposition 4.3**: the
  proposition assumes `κ_n/√n → 0` while Assumption 2 allows any rate `r_n` and the proof
  ((S.57), p. 12) uses `κ_n/r_n → 0`; with `r_n = n^{1/4}` and `κ_n = n^{3/8}` the printed
  hypotheses hold and Assumption 4 fails.

## Generality and deviations

* **Space and set.** The paper's `H` is a Hilbert space and `Λ` is closed. Neither is used:
  every result holds in a real normed space, and for any convex `Λ` (then `φ = d(·, Λ̄)`).
  Proposition 4.3 and its counterexample need neither convexity of `Λ` nor any structure of the
  norm. The paper's proof of Proposition 4.1 composes the Hadamard directional derivative of
  `Π_Λ` (Zarantonello (1971), Lemma 4.6) with the norm (Shapiro (1990), Proposition 3.6); the
  proof here is direct: `t⁻¹ d(θ₀ + t h, Λ) = d(h, t⁻¹(Λ − θ₀))` decreases to `d(h, T_{θ₀})` as
  `t ↓ 0` (`infDist_convexTangentCone_le_inv_mul`, `exists_inv_mul_infDist_lt`), and `d(·, Λ)` is
  `1`-Lipschitz. Proposition 4.2 is proved without Zeidler (1984), Proposition 46.5.
* **Proposition 4.3.** The lower semicontinuity of `θ ↦ T_θ` (Aubin and Frankowska (1990),
  Theorem 4.2.2, cited on p. 12) enters only in the uniform form
  `exists_forall_infDist_convexTangentCone_lt`, proved directly. The centre `θ̃_n` of (43) is any
  random point with `r_n‖θ̃_n − θ₀‖ = O_P(1)` (outer probability); the paper's `Π_Λ θ̂_n` is
  covered by `exists_eventually_measure_mul_norm_centre_gt_le`, which needs only
  `‖θ̂_n − θ̃_n‖ ≤ ‖θ̂_n − θ₀‖` (true for any nearest point of `Λ`, since `θ₀ ∈ Λ`) and gives the
  bound `2‖θ̂_n − θ₀‖` in place of the non-expansiveness of `Π_Λ`. The threshold condition is
  `κ_n → ∞`, `κ_n/r_n → 0` (the paper prints `κ_n/√n`, see above); monotonicity of `κ_n` is not
  needed. Assumption 4 is proved tangentially to all of `D`.
* **Remark 4.1** (the bootstrap-quantile threshold) is a suggestion without a claim; the random
  threshold theorem `derivEstConsistent_projDerivEst_of_tendsto` reduces it to
  `P*(κ_n < r_n‖θ̃_n − θ₀‖) → 0` and `P*(κ_n > δ r_n) → 0` for every `δ > 0`. Sufficient
  conditions for the suggested quantile (with `α_n r_n² → ∞`, which the remark does not state)
  are in `Literature/FangSantosQuantileThreshold.lean`
  (`derivEstConsistent_projDerivEst_bootQuantile`).
* **Remark 4.2.** The constraints are continuous linear functionals `ℓ_j` on a normed space (the
  paper: `⟨·, a_j⟩_H`), finitely many. The scale estimators `σ̂_j` are only required to lie in a
  fixed interval `[s, S]`, `s > 0`, with outer probability tending to one (implied by
  consistency for positive asymptotic standard deviations; the paper says "any estimator of the
  asymptotic variance"). The estimator is `d(h, T̂_n)`, i.e. `‖h − Π_{T̂_n} h‖`. The quantile
  choice (45) of `κ_n` is in `Literature/FangSantosQuantileThreshold.lean`
  (`derivEstConsistent_polySelected_bootQuantile`), under added sufficient conditions
  (`α_n r_n² → ∞`, conditional second moments `O_P(1)`, unbounded limit support).
* **Local size control.** As in `HadamardDirDiff.limsup_rejection_local_le`: Gaussianity of
  `G₀` is replaced by the quantile condition and continuity of the cdf of `φ'(G₀)` at `c`; the
  local laws are arbitrary; Assumption 2, the bootstrap consistency (Assumption 3 (ii)) and the
  tightness of `G₀` are hypotheses under the local laws, Assumption 4 is derived from
  Proposition 4.3; the null is `θ_n ∈ Λ̄`.
* **Examples 4.2 and 4.3** (quantile regression processes, p. 399–400) rest on weak convergence
  results from the cited literature (Angrist et al. (2006); Escanciano and Zhu (2013)), which
  enter as Assumption 2; the shape tests themselves are in
  `Literature/FangSantosShapeTests.lean` and, for vector-valued functions,
  `Literature/FangSantosMonotoneVector.lean`. **Section 4.3** (simulations) and **Section 5**
  (empirical application) contain no formal results: the tests (49) and (50) of Section 5 are
  instances of Remark 4.2 in `D = ℝ^T` with constraints `ℓ_t(θ) = θ(t₀) − θ(t)` resp.
  `θ(t + 1) − θ(t)`, covered by
  `convexTangentCone_polyhedron` and `derivEstConsistent_polySelected`; their block bootstrap
  and data are outside the scope of a formalization.
* Probabilities are outer probabilities; no measurability of the estimators is assumed.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

section TangentCone

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Λ : Set D} {θ : D}

/-- The tangent cone (40) of Fang and Santos (2019), p. 398:
`T_θ = closure (⋃_{α ≥ 0} α{Λ − θ})`. -/
def convexTangentCone (Λ : Set D) (θ : D) : Set D :=
  closure {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ)}

/-- `α(x − θ) ∈ T_θ` for `x ∈ Λ`, `α ≥ 0`. -/
theorem smul_sub_mem_convexTangentCone {x : D} (hx : x ∈ Λ) {α : ℝ} (hα : 0 ≤ α) :
    α • (x - θ) ∈ convexTangentCone Λ θ :=
  subset_closure ⟨α, hα, x, hx, rfl⟩

/-- `0 ∈ T_θ` when `θ ∈ Λ`. -/
theorem zero_mem_convexTangentCone (hθ : θ ∈ Λ) : (0 : D) ∈ convexTangentCone Λ θ := by
  simpa using smul_sub_mem_convexTangentCone (θ := θ) hθ le_rfl

/-- `d(h, T_θ) ≤ ‖h‖` when `θ ∈ Λ`. -/
theorem infDist_convexTangentCone_le_norm (hθ : θ ∈ Λ) (h : D) :
    infDist h (convexTangentCone Λ θ) ≤ ‖h‖ := by
  simpa [dist_zero_right] using infDist_le_dist_of_mem (x := h) (zero_mem_convexTangentCone hθ)

/-- The lower bound behind Proposition 4.1: `d(h, T_θ) ≤ t⁻¹ d(θ + t h, Λ)` for every `t > 0`
and `θ ∈ Λ` (no convexity needed). -/
theorem infDist_convexTangentCone_le_inv_mul (hθ : θ ∈ Λ) (h : D) {t : ℝ} (ht : 0 < t) :
    infDist h (convexTangentCone Λ θ) ≤ t⁻¹ * infDist (θ + t • h) Λ := by
  rw [le_inv_mul_iff₀ ht]
  refine (le_infDist ⟨θ, hθ⟩).2 fun y hy => ?_
  have h1 := infDist_le_dist_of_mem (x := h)
    (smul_sub_mem_convexTangentCone (θ := θ) hy (inv_nonneg.2 ht.le))
  have h2 : dist (θ + t • h) y = t * dist h (t⁻¹ • (y - θ)) := by
    have e : θ + t • h - y = t • (h - t⁻¹ • (y - θ)) := by
      rw [smul_sub, smul_inv_smul₀ ht.ne']; abel
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht.le]
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 ht.le

/-- The upper bound behind Proposition 4.1: for convex `Λ ∋ θ`, `t⁻¹ d(θ + t h, Λ)` is within
`ε` of `d(h, T_θ)` for all small `t > 0`. -/
theorem exists_inv_mul_infDist_lt (hΛ : Convex ℝ Λ) (hθ : θ ∈ Λ) (h : D) {ε : ℝ}
    (hε : 0 < ε) : ∃ τ > 0, ∀ t : ℝ, 0 < t → t ≤ τ →
      t⁻¹ * infDist (θ + t • h) Λ < infDist h (convexTangentCone Λ θ) + ε := by
  have hne : {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ)}.Nonempty :=
    ⟨0, 0, le_rfl, θ, hθ, by simp⟩
  obtain ⟨y, ⟨α, hα, x, hx, rfl⟩, hy⟩ :=
    (infDist_lt_iff hne).1 (show infDist h _ < infDist h (convexTangentCone Λ θ) + ε by
      rw [convexTangentCone, infDist_closure]; linarith)
  refine ⟨(α + 1)⁻¹, by positivity, fun t ht htτ => ?_⟩
  have htα : t * α ≤ 1 := by
    have : t * (α + 1) ≤ 1 := by
      have h1 : (0 : ℝ) < α + 1 := by positivity
      calc t * (α + 1) ≤ (α + 1)⁻¹ * (α + 1) := mul_le_mul_of_nonneg_right htτ h1.le
        _ = 1 := inv_mul_cancel₀ h1.ne'
    nlinarith
  have hz : θ + (t * α) • (x - θ) ∈ Λ :=
    hΛ.add_smul_sub_mem hθ hx ⟨mul_nonneg ht.le hα, htα⟩
  have hd : infDist (θ + t • h) Λ ≤ t * dist h (α • (x - θ)) := by
    refine (infDist_le_dist_of_mem hz).trans_eq ?_
    have e : θ + t • h - (θ + (t * α) • (x - θ)) = t • (h - α • (x - θ)) := by
      rw [smul_sub t h, smul_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg ht.le]
  calc t⁻¹ * infDist (θ + t • h) Λ ≤ t⁻¹ * (t * dist h (α • (x - θ))) :=
        mul_le_mul_of_nonneg_left hd (inv_nonneg.2 ht.le)
    _ = dist h (α • (x - θ)) := inv_mul_cancel_left₀ ht.ne' _
    _ < _ := hy

/-- **Proposition 4.1, Assumption 1 part** (Fang and Santos (2019), p. 400, display (41); proof
Supplementary Appendix p. 11): for a convex `Λ` in a real normed space and `θ₀ ∈ Λ`,
`φ(θ) = d(θ, Λ)` is Hadamard directionally differentiable at `θ₀` tangentially to the whole
space, with derivative `φ'(h) = d(h, T_{θ₀})` (`= ‖h − Π_{T_{θ₀}} h‖` in a Hilbert space).
The paper assumes `Λ` closed in a Hilbert space and derives the result from Zarantonello (1971),
Lemma 4.6, and the chain rule; the proof here is direct. -/
theorem hadamardDirDiff_infDist (hΛ : Convex ℝ Λ) (hθ : θ ∈ Λ) :
    HadamardDirDiff (fun x => infDist x Λ) univ θ univ
      (fun h => infDist h (convexTangentCone Λ θ)) where
  continuousOn := continuous_infDist_pt _ |>.continuousOn
  tendsto := fun t h h₀ _ ht ht0 hh _ => by
    rw [infDist_zero_of_mem hθ]
    simp only [sub_zero, smul_eq_mul]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨τ, hτ, hup⟩ := exists_inv_mul_infDist_lt hΛ hθ h₀ (half_pos hε)
    filter_upwards [ht0.eventually (gt_mem_nhds hτ), Metric.tendsto_nhds.1 hh (ε / 2)
      (half_pos hε)] with n htn hhn
    have hlo := infDist_convexTangentCone_le_inv_mul hθ h₀ (ht n)
    have hup' := hup (t n) (ht n) htn.le
    have hlip : |(t n)⁻¹ * infDist (θ + t n • h n) Λ - (t n)⁻¹ * infDist (θ + t n • h₀) Λ|
        ≤ dist (h n) h₀ := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (ht n))]
      have hl := (lipschitz_infDist_pt Λ).dist_le_mul (θ + t n • h n) (θ + t n • h₀)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_add_left, dist_smul₀, Real.norm_eq_abs,
        abs_of_pos (ht n)] at hl
      calc (t n)⁻¹ * |infDist (θ + t n • h n) Λ - infDist (θ + t n • h₀) Λ|
          ≤ (t n)⁻¹ * (t n * dist (h n) h₀) :=
            mul_le_mul_of_nonneg_left hl (inv_nonneg.2 (ht n).le)
        _ = dist (h n) h₀ := inv_mul_cancel_left₀ (ht n).ne' _
    rw [Real.dist_eq, abs_lt] at *
    rw [abs_le] at hlip
    constructor <;> linarith [hlip.1, hlip.2]

end TangentCone

section Convexity

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Λ : Set D} {θ : D}

/-- The cone `⋃_{α ≥ 0} α{Λ − θ}` is closed under addition when `Λ` is convex. -/
theorem add_mem_convexTangentCone_aux (hΛ : Convex ℝ Λ) {u v : D}
    (hu : u ∈ {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ)})
    (hv : v ∈ {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ)}) :
    u + v ∈ {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ)} := by
  obtain ⟨a, ha, x, hx, rfl⟩ := hu
  obtain ⟨b, hb, y, hy, rfl⟩ := hv
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact ⟨0, le_rfl, x, hx, by simp [ha0, hb0]⟩
  · refine ⟨a + b, hs.le, (a / (a + b)) • x + (b / (a + b)) • y,
      hΛ hx hy (div_nonneg ha hs.le) (div_nonneg hb hs.le) (by field_simp), ?_⟩
    have e1 : (a + b) * (a / (a + b)) = a := by field_simp
    have e2 : (a + b) * (b / (a + b)) = b := by field_simp
    simp only [smul_sub, smul_add, smul_smul, e1, e2, add_smul]
    abel

/-- `T_θ` is convex when `Λ` is (it is a closed convex cone, used in the proof of
Proposition 4.2, Supplementary Appendix p. 11). -/
theorem convex_convexTangentCone (hΛ : Convex ℝ Λ) : Convex ℝ (convexTangentCone Λ θ) := by
  refine Convex.closure fun u hu v hv a b ha hb _ => add_mem_convexTangentCone_aux hΛ ?_ ?_
  · obtain ⟨α, hα, x, hx, rfl⟩ := hu
    exact ⟨a * α, mul_nonneg ha hα, x, hx, by rw [smul_smul]⟩
  · obtain ⟨α, hα, x, hx, rfl⟩ := hv
    exact ⟨b * α, mul_nonneg hb hα, x, hx, by rw [smul_smul]⟩

/-- The distance to a convex set is a convex function, in any real normed space. -/
theorem convexOn_infDist_of_convex {s : Set D} (hs : Convex ℝ s) :
    ConvexOn ℝ univ fun x => infDist x s := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  simp only [smul_eq_mul]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu, hxu⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist x s) (half_pos hε))
  obtain ⟨v, hv, hyv⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist y s) (half_pos hε))
  have hd : dist (a • x + b • y) (a • u + b • v) ≤ a * dist x u + b * dist y v := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc infDist (a • x + b • y) s ≤ dist (a • x + b • y) (a • u + b • v) :=
        infDist_le_dist_of_mem (hs hu hv ha hb hab)
    _ ≤ a * dist x u + b * dist y v := hd
    _ ≤ a * (infDist x s + ε / 2) + b * (infDist y s + ε / 2) := by
        gcongr
    _ = a * infDist x s + b * infDist y s + ε / 2 := by linear_combination ε / 2 * hab
    _ < a * infDist x s + b * infDist y s + ε := by linarith

/-- **Proposition 4.2** (Fang and Santos (2019), p. 401; proof Supplementary Appendix p. 11):
the directional derivative `φ'(h) = ‖h − Π_{T_θ} h‖ = d(h, T_θ)` of (41) is convex, for any
convex `Λ` in a real normed space (the paper: closed, in a Hilbert space). -/
theorem convexOn_infDist_convexTangentCone (hΛ : Convex ℝ Λ) :
    ConvexOn ℝ univ fun h => infDist h (convexTangentCone Λ θ) :=
  convexOn_infDist_of_convex (convex_convexTangentCone hΛ)

/-- **The remark after Proposition 4.2** (Fang and Santos (2019), p. 401): if `Λ` is a convex
cone containing `θ`, then `Λ ⊆ T_θ`, so `d(h, T_θ) ≤ d(h, Λ)`. -/
theorem infDist_convexTangentCone_le_of_cone (hθ : θ ∈ Λ)
    (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ) (h : D) :
    infDist h (convexTangentCone Λ θ) ≤ infDist h Λ := by
  refine infDist_le_infDist_of_subset (fun x hx => ?_) ⟨θ, hθ⟩
  simpa using smul_sub_mem_convexTangentCone (θ := θ) (hadd x hx θ hθ) zero_le_one

/-- **Stochastic dominance remark after Proposition 4.2** (Fang and Santos (2019), p. 401):
for a convex cone `Λ ∋ θ` and any law `L`, `L{d(·, T_θ) > c} ≤ L{d(·, Λ) > c}`, so the
quantiles of `d(G₀, Λ)` give conservative critical values. -/
theorem measure_lt_infDist_convexTangentCone_le_of_cone (hθ : θ ∈ Λ)
    (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ) [MeasurableSpace D] (L : Measure D) (c : ℝ) :
    L {h | c < infDist h (convexTangentCone Λ θ)} ≤ L {h | c < infDist h Λ} :=
  measure_mono fun h hh =>
    lt_of_lt_of_le (show c < infDist h (convexTangentCone Λ θ) from hh)
      (infDist_convexTangentCone_le_of_cone hθ hadd h)

end Convexity

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The metric projection of (39) (Fang and Santos (2019), p. 398): in a real inner product
space, a nonempty complete convex `K` has a point `Π_K h` at which `d(h, K) = ‖h − Π_K h‖`,
characterized by `⟨h − Π_K h, k − Π_K h⟩ ≤ 0` for `k ∈ K`. Hence the derivative (41),
`‖h − Π_{T_θ} h‖`, is `d(h, T_θ)`. -/
theorem exists_mem_infDist_eq_norm_sub {K : Set H} (hne : K.Nonempty) (hK : IsComplete K)
    (hc : Convex ℝ K) (h : H) :
    ∃ p ∈ K, infDist h K = ‖h - p‖ ∧ ∀ k ∈ K, inner ℝ (h - p) (k - p) ≤ 0 := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hK hc h
  refine ⟨p, hp, ?_, (norm_eq_iInf_iff_real_inner_le_zero hc hp).1 hmin⟩
  rw [hmin, infDist_eq_iInf]
  simp only [dist_eq_norm]

end Hilbert

section Proposition41

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Λ : Set D} {θ₀ : D}

/-- **Proposition 4.1** (Fang and Santos (2019), p. 400, display (42)): if `Λ` is convex,
`θ₀ ∈ Λ`, `r_n → ∞` and `r_n(θ̂_n − θ₀) ⇝ G₀ ∼ L` with `L` tight (Assumption 2; the support
condition is void since `D₀ = D`), then `r_n d(θ̂_n, Λ) − d(r_n(θ̂_n − θ₀), T_{θ₀}) → 0` in outer
probability and `r_n d(θ̂_n, Λ) ⇝ d(G₀, T_{θ₀})`. The paper's `D = H` Hilbert and `Λ` closed are
not needed. -/
theorem weakConv_mul_infDist (hΛ : Convex ℝ Λ) (hθ₀ : θ₀ ∈ Λ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θh : ∀ n, Ω n → D} {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ L K) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε < |r n * infDist (θh n ω) Λ -
      infDist (r n • (θh n ω - θ₀)) (convexTangentCone Λ θ₀)|}) atTop (𝓝 0)) ∧
    WeakConv μ (fun n ω => r n * infDist (θh n ω) Λ) atTop
      (L.map fun h => infDist h (convexTangentCone Λ θ₀)) := by
  have h := (hadamardDirDiff_infDist hΛ hθ₀).deltaMethod (continuous_infDist_pt _) hr
    (fun _ _ => trivial) hconv hLt ⟨univ, isClosed_univ, subset_rfl, by simp⟩
  simp only [infDist_zero_of_mem hθ₀, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h
  exact h

end Proposition41

section Estimator

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {Λ : Set D}

/-- The derivative estimator (43) of Fang and Santos (2019), p. 401:
`φ̂'_n(h) = sup {‖h − Π_{T_θ} h‖ : θ ∈ Λ, r_n‖θ − θ̃_n‖ ≤ κ_n}` with `‖h − Π_{T_θ} h‖`
written `d(h, T_θ)`; the paper's centre is `θ̃_n = Π_Λ θ̂_n`. The supremum of the empty set is
`0` (Lean's convention for `sSup` on `ℝ`). -/
noncomputable def projDerivEst (Λ : Set D) (r κ : ℝ) (θc h : D) : ℝ :=
  sSup ((fun θ => infDist h (convexTangentCone Λ θ)) '' {θ | θ ∈ Λ ∧ r * ‖θ - θc‖ ≤ κ})

/-- The set whose supremum defines (43) is bounded above by `‖h‖`. -/
theorem bddAbove_projDerivEst_aux (r κ : ℝ) (θc h : D) :
    BddAbove ((fun θ => infDist h (convexTangentCone Λ θ)) '' {θ | θ ∈ Λ ∧ r * ‖θ - θc‖ ≤ κ}) :=
  ⟨‖h‖, fun _ ⟨_, hθ, he⟩ => he ▸ infDist_convexTangentCone_le_norm hθ.1 h⟩

/-- Each `d(h, T_θ)` over the region of (43) is below the estimator. -/
theorem infDist_convexTangentCone_le_projDerivEst {r κ : ℝ} {θc θ : D} (hθ : θ ∈ Λ)
    (hθc : r * ‖θ - θc‖ ≤ κ) (h : D) :
    infDist h (convexTangentCone Λ θ) ≤ projDerivEst Λ r κ θc h :=
  le_csSup (bddAbove_projDerivEst_aux r κ θc h) ⟨θ, ⟨hθ, hθc⟩, rfl⟩

/-- An upper bound for (43) from a bound over its (nonempty) region. -/
theorem projDerivEst_le {r κ : ℝ} {θc : D} (h : D) {v : ℝ}
    (hne : {θ | θ ∈ Λ ∧ r * ‖θ - θc‖ ≤ κ}.Nonempty)
    (hv : ∀ θ ∈ Λ, r * ‖θ - θc‖ ≤ κ → infDist h (convexTangentCone Λ θ) ≤ v) :
    projDerivEst Λ r κ θc h ≤ v :=
  csSup_le (hne.image _) fun _ ⟨θ, hθ, he⟩ => he ▸ hv θ hθ.1 hθ.2

/-- Display (S.54) (Fang and Santos (2019), Supplementary Appendix p. 12): the estimator (43) is
`1`-Lipschitz in `h`. -/
theorem abs_projDerivEst_sub_le (r κ : ℝ) (θc h₁ h₂ : D) :
    |projDerivEst Λ r κ θc h₁ - projDerivEst Λ r κ θc h₂| ≤ dist h₁ h₂ := by
  rcases Set.eq_empty_or_nonempty {θ | θ ∈ Λ ∧ r * ‖θ - θc‖ ≤ κ} with he | hne
  · simp [projDerivEst, he, dist_nonneg]
  have key : ∀ a b : D, projDerivEst Λ r κ θc a ≤ projDerivEst Λ r κ θc b + dist a b :=
    fun a b => projDerivEst_le a hne fun θ hθ hθc =>
      (infDist_le_infDist_add_dist (x := a) (y := b)).trans
        (add_le_add_left (infDist_convexTangentCone_le_projDerivEst hθ hθc b) _)
  rw [abs_sub_le_iff]
  constructor
  · linarith [key h₁ h₂]
  · linarith [key h₂ h₁, dist_comm h₁ h₂]

/-- The `1`-Lipschitz property (S.54) as `LipschitzWith`. -/
theorem lipschitzWith_projDerivEst (r κ : ℝ) (θc : D) :
    LipschitzWith 1 (projDerivEst Λ r κ θc) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_projDerivEst_sub_le r κ θc x y

/-- Lower semicontinuity of the tangent cone (the step citing Aubin and Frankowska (1990),
Theorem 4.2.2, in the proof of Proposition 4.3, Supplementary Appendix p. 12), in the uniform
form used there: `d(h, T_θ) < d(h, T_{θ₀}) + ε` for all `θ ∈ Λ` near `θ₀`. Proved directly; no
convexity is needed. -/
theorem exists_forall_infDist_convexTangentCone_lt {θ₀ : D} (hθ₀ : θ₀ ∈ Λ) (h : D) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ θ ∈ Λ, ‖θ - θ₀‖ ≤ δ →
      infDist h (convexTangentCone Λ θ) < infDist h (convexTangentCone Λ θ₀) + ε := by
  have hne : {h | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ Λ, h = α • (x - θ₀)}.Nonempty :=
    ⟨0, 0, le_rfl, θ₀, hθ₀, by simp⟩
  obtain ⟨y, ⟨α, hα, x, hx, rfl⟩, hy⟩ :=
    (infDist_lt_iff hne).1 (show infDist h _ < infDist h (convexTangentCone Λ θ₀) + ε / 2 by
      rw [convexTangentCone, infDist_closure]; linarith)
  refine ⟨ε / 2 / (α + 1), by positivity, fun θ hθ hθθ => ?_⟩
  have hmem := smul_sub_mem_convexTangentCone (θ := θ) hx hα
  have hd : dist h (α • (x - θ)) ≤ dist h (α • (x - θ₀)) + α * ‖θ - θ₀‖ := by
    refine (dist_triangle _ (α • (x - θ₀)) _).trans (add_le_add le_rfl (le_of_eq ?_))
    have e : α • (x - θ₀) - α • (x - θ) = α • (θ - θ₀) := by
      rw [← smul_sub]; congr 1; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hα]
  have hαδ : α * ‖θ - θ₀‖ < ε / 2 := by
    have h1 : (0 : ℝ) < α + 1 := by positivity
    calc α * ‖θ - θ₀‖ ≤ α * (ε / 2 / (α + 1)) := mul_le_mul_of_nonneg_left hθθ hα
      _ < (α + 1) * (ε / 2 / (α + 1)) := by
          apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ h1.ne'
  linarith [infDist_le_dist_of_mem (x := h) hmem]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Convergence to `0` in `ℝ≥0∞` from eventual bounds `ofReal η`. -/
private theorem tendsto_atTop_zero_of_eventually_le_ofReal_aux {f : ℕ → ℝ≥0∞}
    (hf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  exact (hf η (ENNReal.ofReal_pos.1 hη)).mono fun n hn => hn.trans hηε.le

/-- **Proposition 4.3** (Fang and Santos (2019), p. 402; proof Supplementary Appendix
pp. 12–13), with a random threshold: for any `Λ ∋ θ₀`, rates with `r_n > 0` eventually, random
centres `θ̃_n` and random thresholds `κ_n` with `P*(κ_n < r_n‖θ̃_n − θ₀‖) → 0` (the region
`{θ ∈ Λ : r_n‖θ − θ̃_n‖ ≤ κ_n}` covers `θ₀`, display (S.56)) and `P*(κ_n > δ r_n) → 0` for every
`δ > 0` (the region shrinks, (S.57)), the estimator (43) satisfies Assumption 4 tangentially to
all of `D`. Convexity of `Λ` is not needed. -/
theorem derivEstConsistent_projDerivEst_of_tendsto {θ₀ : D} (hθ₀ : θ₀ ∈ Λ) {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) {κ : ∀ n, Ω n → ℝ} {θc : ∀ n, Ω n → D}
    (hcov : Tendsto (fun n => μ n {ω | κ n ω < r n * ‖θc n ω - θ₀‖}) atTop (𝓝 0))
    (hsmall : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => μ n {ω | δ * r n < κ n ω}) atTop (𝓝 0)) :
    DerivEstConsistent μ (fun n ω h => projDerivEst Λ (r n) (κ n ω) (θc n ω) h)
      (fun h => infDist h (convexTangentCone Λ θ₀)) univ := by
  refine derivEstConsistent_of_equicontinuous (fun k _ => (continuous_infDist_pt _).continuousAt)
    (fun h _ ε hε => ?_) (fun ε hε η hη => ⟨ε, hε, Eventually.of_forall fun n => ?_⟩)
  · obtain ⟨δ, hδ, hup⟩ := exists_forall_infDist_convexTangentCone_lt hθ₀ h (half_pos hε)
    have hsum := hcov.add (hsmall (δ / 2) (half_pos hδ))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hr] with n hrn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hω'
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hω'
    obtain ⟨h1, h2⟩ := hω'
    have hrad : ∀ θ, r n * ‖θ - θc n ω‖ ≤ κ n ω → ‖θ - θc n ω‖ ≤ δ / 2 := fun θ hθ =>
      le_of_mul_le_mul_left (by linarith) hrn
    have h1' : r n * ‖θ₀ - θc n ω‖ ≤ κ n ω := by rwa [norm_sub_rev]
    have hlo := infDist_convexTangentCone_le_projDerivEst (θc := θc n ω) hθ₀ h1' h
    have hhi : projDerivEst Λ (r n) (κ n ω) (θc n ω) h ≤
        infDist h (convexTangentCone Λ θ₀) + ε / 2 :=
      projDerivEst_le h ⟨θ₀, hθ₀, h1'⟩ fun θ hθ hθc => by
        refine (hup θ hθ ?_).le
        have h3 := hrad θ₀ h1'
        rw [norm_sub_rev] at h3
        calc ‖θ - θ₀‖ ≤ ‖θ - θc n ω‖ + ‖θc n ω - θ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ / 2 + δ / 2 := add_le_add (hrad θ hθc) h3
          _ = δ := by ring
    have : ε < dist (projDerivEst Λ (r n) (κ n ω) (θc n ω) h)
        (infDist h (convexTangentCone Λ θ₀)) := hω
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at this
    linarith
  · have he : {ω | ∃ x y, dist x y < ε ∧ ε < dist (projDerivEst Λ (r n) (κ n ω) (θc n ω) x)
        (projDerivEst Λ (r n) (κ n ω) (θc n ω) y)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω ⟨x, y, hxy, hlt⟩ => ?_
      rw [Real.dist_eq] at hlt
      linarith [abs_projDerivEst_sub_le (Λ := Λ) (r n) (κ n ω) (θc n ω) x y]
    rw [he, measure_empty]
    exact zero_le

/-- **Proposition 4.3** (Fang and Santos (2019), p. 402) with a deterministic threshold:
if `θ₀ ∈ Λ`, `r_n(θ̃_n − θ₀) = O_P(1)` (outer probability), `κ_n → ∞` and `κ_n/r_n → 0`, then
the estimator (43) centred at `θ̃_n` satisfies Assumption 4 tangentially to all of `D`. The paper
prints `κ_n/√n → 0` (see `not_derivEstConsistent_projDerivEst_of_div_sqrt`) and assumes
`κ_n` increasing, `Λ` closed convex in a Hilbert space, Assumption 2 and `θ̃_n = Π_Λ θ̂_n` (for
which `exists_eventually_measure_mul_norm_centre_gt_le` gives `hO`). -/
theorem derivEstConsistent_projDerivEst {θ₀ : D} (hθ₀ : θ₀ ∈ Λ) {r κ : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0)) {θc : ∀ n, Ω n → D}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θc n ω - θ₀‖} ≤ ENNReal.ofReal η) :
    DerivEstConsistent μ (fun n ω h => projDerivEst Λ (r n) (κ n) (θc n ω) h)
      (fun h => infDist h (convexTangentCone Λ θ₀)) univ := by
  refine derivEstConsistent_projDerivEst_of_tendsto (κ := fun n _ => κ n) hθ₀ hr ?_
    fun δ hδ => ?_
  · refine tendsto_atTop_zero_of_eventually_le_ofReal_aux fun η hη => ?_
    obtain ⟨M, hM⟩ := hO η hη
    filter_upwards [hM, hκ.eventually_gt_atTop M] with n hn hκn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hκn.trans hω
  · refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hr, (tendsto_order.1 hκr).2 δ hδ] with n hrn hn
    have : ¬ δ * r n < κ n := by
      rw [div_lt_iff₀ hrn] at hn
      linarith
    simp [this]

end Estimator

section Centre

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Λ : Set D}

/-- **The centre of (43)** (Fang and Santos (2019), p. 401 and display (S.56)): a centre
`θ̃_n` at least as close to `θ̂_n` as `θ₀` is (e.g. the projection `Π_Λ θ̂_n` when `θ₀ ∈ Λ`, see
`exists_mem_infDist_eq_norm_sub`) satisfies `r_n(θ̃_n − θ₀) = O_P(1)` whenever
`r_n(θ̂_n − θ_n) ⇝ L` and `r_n(θ_n − θ₀) → θ'`; with `θ_n = θ₀` this is the paper's situation
under Assumption 2. No tightness of `L` is needed. -/
theorem exists_eventually_measure_mul_norm_centre_gt_le {θ₀ : D} {r : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, 0 < r n) {θs : ℕ → D} {θ' : D}
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ')) {θh : ∀ n, Ω n → D}
    {L : Measure D} (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    {θc : ∀ n, Ω n → D} (hnear : ∀ n ω, ‖θh n ω - θc n ω‖ ≤ ‖θh n ω - θ₀‖) :
    ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θc n ω - θ₀‖} ≤ ENNReal.ofReal η := by
  have := WeakConv.isProbabilityMeasure hconv
  intro η hη
  obtain ⟨M₀, hM₀⟩ := hconv.exists_eventually_measure_norm_gt_le hη
  have hb : ∀ᶠ n in atTop, ‖r n • (θs n - θ₀)‖ < ‖θ'‖ + 1 :=
    (continuous_norm.tendsto _).comp hlim |>.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨2 * (M₀ + (‖θ'‖ + 1)), ?_⟩
  filter_upwards [hM₀, hb, hr] with n hn hbn hrn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  change 2 * (M₀ + (‖θ'‖ + 1)) < r n * ‖θc n ω - θ₀‖ at hω
  show M₀ < ‖r n • (θh n ω - θs n)‖
  have e : r n • (θh n ω - θ₀) = r n • (θh n ω - θs n) + r n • (θs n - θ₀) := by
    rw [← smul_add]; congr 1; abel
  have h1 : ‖θc n ω - θ₀‖ ≤ 2 * ‖θh n ω - θ₀‖ := by
    calc ‖θc n ω - θ₀‖ ≤ ‖θc n ω - θh n ω‖ + ‖θh n ω - θ₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖θh n ω - θ₀‖ + ‖θh n ω - θ₀‖ := by rw [norm_sub_rev]; gcongr; exact hnear n ω
      _ = 2 * ‖θh n ω - θ₀‖ := by ring
  have h2 : r n * ‖θh n ω - θ₀‖ ≤ ‖r n • (θh n ω - θs n)‖ + ‖r n • (θs n - θ₀)‖ := by
    have h3 : r n * ‖θh n ω - θ₀‖ = ‖r n • (θh n ω - θ₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hrn.le]
    rw [h3, e]
    exact norm_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 hrn.le]

end Centre

section TestCorollary

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Λ : Set D} {θ₀ : D}

/-- **Local size control of the projection test** (Fang and Santos (2019), p. 401: Propositions
4.1 and 4.2 and Corollary 3.2 imply that the quantiles of `φ'(G₀)` give size control; p. 402:
the bootstrap critical value built from (43), justified by Proposition 4.3 and Theorem 3.2).
Under local laws `μ_n` with local parameters `θ_n ∈ Λ̄` (the null of (38)),
`r_n(θ_n − θ₀) → θ'` and `r_n(θ̂_n − θ_n) ⇝ G₀ ∼ L`, `L` tight, if the bootstrap draws
`G*_n = r_n(θ̂*_n − θ̂_n)` are consistent for `L` (Assumption 3 (ii), under `μ_n`) and `ĉ_n` is
the conditional `1 − α` quantile of `φ̂'_n(G*_n)` with (43) centred at a nearest point `θ̃_n` of
`Λ` (e.g. `Π_Λ θ̂_n`) and `κ_n → ∞`, `κ_n/r_n → 0`, then
`limsup P*(r_n d(θ̂_n, Λ) > ĉ_n) ≤ α`, provided the cdf of `d(G₀, T_{θ₀})` is continuous at, and
strictly increasing through `1 − α` at, its quantile `c`. Gaussianity of `G₀` (assumed in
Corollary 3.2) is not used; see `HadamardDirDiff.limsup_rejection_local_le`. -/
theorem limsup_rejection_local_le_projection (hΛ : Convex ℝ Λ) (hθ₀ : θ₀ ∈ Λ) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {θs : ℕ → D} (hnull : ∀ᶠ n in atTop, θs n ∈ closure Λ)
    {θ' : D} (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} {L : Measure D}
    (hconv : WeakConv μ (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (hLt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    {θc : ∀ n, Ω n → D} (hnear : ∀ n ω, ‖θh n ω - θc n ω‖ ≤ ‖θh n ω - θ₀‖)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω n → W n → D}
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0)) {α c : ℝ}
    (hq : ∀ ε : ℝ, 0 < ε →
      (L.map fun h => infDist h (convexTangentCone Λ θ₀)).real (Iic (c - ε)) < 1 - α ∧
      1 - α < (L.map fun h => infDist h (convexTangentCone Λ θ₀)).real (Iic (c + ε)))
    (hcont : (L.map fun h => infDist h (convexTangentCone Λ θ₀)) {c} = 0) :
    limsup (fun n => μ n {ω |
      genInv (fun x => ((ξ n).map fun w =>
        projDerivEst Λ (r n) (κ n) (θc n ω) (Gs n ω w)).real (Iic x)) (1 - α) <
        r n * infDist (θh n ω) Λ}) atTop ≤ ENNReal.ofReal α := by
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ univ ∧ L Kᶜ ≤ ENNReal.ofReal η :=
    fun η hη => (hLt η hη).imp fun K hK => ⟨hK.1, subset_univ K, hK.2⟩
  have hO := exists_eventually_measure_mul_norm_centre_gt_le hrpos hlim hconv hnear
  exact (hadamardDirDiff_infDist hΛ hθ₀).limsup_rejection_local_le_of_cone
    (continuous_infDist_pt _) (infDist_zero_of_mem hθ₀) hr
    (Eventually.of_forall fun _ => trivial)
    (hnull.mono fun n hn => (infDist_zero_of_mem_closure hn).le) trivial hlim
    (fun _ _ => trivial) hconv hcpt (exists_isCompact_map_add_compl_le (fun _ _ => trivial) hcpt)
    hGm (hGm.mono fun n hn ω => (lipschitzWith_projDerivEst (r n) (κ n) (θc n ω)).continuous
      |>.measurable.comp_aemeasurable (hn ω))
    hboot (derivEstConsistent_projDerivEst hθ₀ hrpos hκ hκr hO) hq hcont
    ((convexOn_infDist_convexTangentCone hΛ).subset (subset_univ _) convex_univ)
    (fun _ _ => trivial) (fun _ _ => Eventually.of_forall fun _ => trivial)

end TestCorollary

section Polyhedron

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {ι : Type*}

/-- The polyhedral cone `{h : ℓ_j(h) ≤ 0 for j ∈ S}` (Remark 4.2 of Fang and Santos (2019),
p. 402, with `ℓ_j = ⟨·, a_j⟩`). -/
def polyCone (ℓ : ι → StrongDual ℝ D) (S : Set ι) : Set D :=
  {h | ∀ j ∈ S, ℓ j h ≤ 0}

/-- The constraints of `{x : ℓ_j(x) ≤ b_j}` that bind at `θ`. -/
def polyBinding (ℓ : ι → StrongDual ℝ D) (b : ι → ℝ) (θ : D) : Set ι :=
  {j | ℓ j θ = b j}

/-- The constraints selected by the rule (44) of Fang and Santos (2019), p. 402:
`r_n(ℓ_j(θ̂_n) − b_j)/σ̂_j ≥ −κ_n`. -/
def polySelected (ℓ : ι → StrongDual ℝ D) (b : ι → ℝ) (r κ : ℝ) (θh : D) (σ : ι → ℝ) :
    Set ι :=
  {j | -κ ≤ r * (ℓ j θh - b j) / σ j}

/-- **The tangent cone of a polyhedron** (Remark 4.2 of Fang and Santos (2019), p. 402): for
`Λ = {x : ℓ_j(x) ≤ b_j, j ∈ ι}` with finitely many constraints and `θ₀ ∈ Λ`,
`T_{θ₀} = {h : ℓ_j(h) ≤ 0 for every binding j}`. -/
theorem convexTangentCone_polyhedron [Finite ι] (ℓ : ι → StrongDual ℝ D) (b : ι → ℝ) {θ₀ : D}
    (hθ₀ : ∀ j, ℓ j θ₀ ≤ b j) :
    convexTangentCone {x | ∀ j, ℓ j x ≤ b j} θ₀ = polyCone ℓ (polyBinding ℓ b θ₀) := by
  apply Subset.antisymm
  · have hcl : IsClosed (polyCone ℓ (polyBinding ℓ b θ₀)) := by
      have : polyCone ℓ (polyBinding ℓ b θ₀) = ⋂ j ∈ polyBinding ℓ b θ₀, {h | ℓ j h ≤ 0} := by
        ext h; simp [polyCone]
      rw [this]
      exact isClosed_biInter fun j _ => isClosed_le (ℓ j).continuous continuous_const
    refine closure_minimal ?_ hcl
    rintro _ ⟨α, hα, x, hx, rfl⟩ j hj
    have hj' : ℓ j θ₀ = b j := hj
    rw [map_smul, map_sub, smul_eq_mul, hj']
    exact mul_nonpos_of_nonneg_of_nonpos hα (by linarith [hx j])
  · intro h hh
    have hev : ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ j (θ₀ + t • h) ≤ b j := by
      intro j
      by_cases hj : ℓ j θ₀ = b j
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [map_add, map_smul, smul_eq_mul, hj]
        linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (hh j hj)]
      · have hlt : ℓ j θ₀ < b j := lt_of_le_of_ne (hθ₀ j) hj
        have hc : Continuous fun t : ℝ => ℓ j (θ₀ + t • h) :=
          (ℓ j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hlt))
    obtain ⟨t, ht, ht0⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
    have : h = t⁻¹ • ((θ₀ + t • h) - θ₀) := by
      rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt ht0)]
    rw [this]
    exact smul_sub_mem_convexTangentCone (Λ := {x | ∀ j, ℓ j x ≤ b j}) (θ := θ₀)
      (show θ₀ + t • h ∈ {x | ∀ j, ℓ j x ≤ b j} from ht) (inv_nonneg.2 (le_of_lt ht0))

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

omit [NormedSpace ℝ D] in
/-- Assumption 4 for an estimator that coincides with `φ'` with outer probability tending to
one. -/
theorem derivEstConsistent_of_tendsto_measure_ne {E : Type*} [PseudoMetricSpace E]
    {φh : ∀ n, Ω n → D → E} {φ' : D → E} (D₀ : Set D)
    (h : Tendsto (fun n => μ n {ω | φh n ω ≠ φ'}) atTop (𝓝 0)) :
    DerivEstConsistent μ φh φ' D₀ := by
  intro K _ _ ε hε η hη
  refine ⟨1, one_pos, ((ENNReal.tendsto_nhds_zero.1 h) _ (ENNReal.ofReal_pos.2 hη)).mono
    fun n hn => (measure_mono fun ω hω => ?_).trans hn⟩
  obtain ⟨x, _, hx⟩ := hω
  intro he
  rw [he, dist_self] at hx
  exact absurd hx (not_lt.2 hε.le)

/-- **Remark 4.2 of Fang and Santos (2019)** (p. 402, display (44)): for the polyhedron
`Λ = {x : ℓ_j(x) ≤ b_j}` with finitely many constraints and `θ₀ ∈ Λ`, the estimated tangent cone
`T̂_n = {h : ℓ_j(h) ≤ 0 for j with r_n(ℓ_j(θ̂_n) − b_j)/σ̂_j ≥ −κ_n}` gives an estimator
`φ̂'_n(h) = ‖h − Π_{T̂_n} h‖ = d(h, T̂_n)` that satisfies Assumption 4 (on any `D₀`), with limit
`d(h, T_{θ₀})` by `convexTangentCone_polyhedron`; the paper calls this straightforward to verify.
Hypotheses: `r_n(θ̂_n − θ₀) = O_P(1)`, `κ_n → ∞`, `κ_n/r_n → 0`, and all `σ̂_j ∈ [s, S]`
(`s > 0`) with outer probability tending to one. In fact the selected constraints are the
binding ones with outer probability tending to one, so `φ̂'_n = φ'` on that event. -/
theorem derivEstConsistent_polySelected [Finite ι] (ℓ : ι → StrongDual ℝ D) (b : ι → ℝ)
    {θ₀ : D} (hθ₀ : ∀ j, ℓ j θ₀ ≤ b j) {r κ : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / r n) atTop (𝓝 0))
    {θh : ∀ n, Ω n → D} (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      μ n {ω | M < r n * ‖θh n ω - θ₀‖} ≤ ENNReal.ofReal η)
    {σh : ∀ n, Ω n → ι → ℝ}
    (hσ : ∃ s > 0, ∃ S : ℝ, Tendsto (fun n => μ n {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j})
      atTop (𝓝 0)) (D₀ : Set D) :
    DerivEstConsistent μ
      (fun n ω h => infDist h (polyCone ℓ (polySelected ℓ b (r n) (κ n) (θh n ω) (σh n ω))))
      (fun h => infDist h (polyCone ℓ (polyBinding ℓ b θ₀))) D₀ := by
  obtain ⟨s, hs, S, hσS⟩ := hσ
  have hrinf : Tendsto r atTop atTop := tendsto_atTop_of_tendsto_div hκ hr hκr
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range fun j => ‖ℓ j‖).bddAbove
  set C := max C₀ 0 with hCdef
  have hC : ∀ j, ‖ℓ j‖ ≤ C := fun j => (hC₀ ⟨j, rfl⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbd : ∀ j (x : D) n, 0 < r n → |r n * ℓ j (x - θ₀)| ≤ C * (r n * ‖x - θ₀‖) := by
    intro j x n hrn
    rw [abs_mul, abs_of_pos hrn, ← Real.norm_eq_abs]
    calc r n * ‖ℓ j (x - θ₀)‖ ≤ r n * (‖ℓ j‖ * ‖x - θ₀‖) :=
          mul_le_mul_of_nonneg_left ((ℓ j).le_opNorm _) hrn.le
      _ ≤ r n * (C * ‖x - θ₀‖) := by gcongr; exact hC j
      _ = C * (r n * ‖x - θ₀‖) := by ring
  refine derivEstConsistent_of_tendsto_measure_ne D₀ ?_
  refine tendsto_atTop_zero_of_eventually_le_ofReal_aux fun η hη => ?_
  obtain ⟨M₀, hM₀⟩ := hO (η / 2) (half_pos hη)
  set M := max M₀ 0 with hMdef
  have hM : ∀ᶠ n in atTop, μ n {ω | M < r n * ‖θh n ω - θ₀‖} ≤ ENNReal.ofReal (η / 2) :=
    hM₀.mono fun n hn => by
      refine le_trans (measure_mono ?_) hn
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hω
  have hση := (ENNReal.tendsto_nhds_zero.1 hσS) _ (ENNReal.ofReal_pos.2 (half_pos hη))
  -- deterministic selection consistency on the good event
  have hsel : ∀ j, ∀ᶠ n in atTop, ∀ x : D, ∀ σ : ℝ, r n * ‖x - θ₀‖ ≤ M → s ≤ σ → σ ≤ S →
      (-κ n ≤ r n * (ℓ j x - b j) / σ ↔ ℓ j θ₀ = b j) := by
    intro j
    by_cases hj : ℓ j θ₀ = b j
    · filter_upwards [hr, hκ.eventually_ge_atTop (C * M / s)] with n hrn hκn x σ hx hsσ _
      simp only [hj, iff_true]
      have hσ0 : 0 < σ := hs.trans_le hsσ
      have e : r n * (ℓ j x - b j) = r n * ℓ j (x - θ₀) := by rw [map_sub, hj]
      rw [e, le_div_iff₀ hσ0]
      have h1 := neg_abs_le (r n * ℓ j (x - θ₀))
      have h2 := hbd j x n hrn
      have h3 : C * (r n * ‖x - θ₀‖) ≤ C * M := mul_le_mul_of_nonneg_left hx hC0
      have h4 : C * M ≤ κ n * s := by rwa [div_le_iff₀ hs] at hκn
      have h5 : κ n * s ≤ κ n * σ :=
        mul_le_mul_of_nonneg_left hsσ ((div_nonneg (mul_nonneg hC0 (le_max_right _ _))
          hs.le).trans hκn)
      linarith
    · have hg : 0 < b j - ℓ j θ₀ := sub_pos.2 (lt_of_le_of_ne (hθ₀ j) hj)
      set S' := max S 1 with hS'
      have hS'0 : 0 < S' := lt_of_lt_of_le one_pos (le_max_right _ _)
      filter_upwards [hr, hκ.eventually_ge_atTop 0,
        (tendsto_order.1 hκr).2 _ (div_pos hg (mul_pos two_pos hS'0)),
        hrinf.eventually_gt_atTop (2 * C * M / (b j - ℓ j θ₀))] with n hrn hκ0 hκn hrM
        x σ hx hsσ hσS'
      simp only [hj, iff_false, not_le]
      have hσ0 : 0 < σ := hs.trans_le hsσ
      rw [div_lt_iff₀ hσ0]
      have e : r n * (ℓ j x - b j) = -(r n * (b j - ℓ j θ₀)) + r n * ℓ j (x - θ₀) := by
        rw [map_sub]; ring
      have h1 := le_abs_self (r n * ℓ j (x - θ₀))
      have h2 := hbd j x n hrn
      have h3 : C * (r n * ‖x - θ₀‖) ≤ C * M := mul_le_mul_of_nonneg_left hx hC0
      have h4 : κ n * S' < r n * (b j - ℓ j θ₀) / 2 := by
        rw [div_lt_iff₀ hrn] at hκn
        have := mul_lt_mul_of_pos_right hκn hS'0
        have e2 : (b j - ℓ j θ₀) / (2 * S') * r n * S' = r n * (b j - ℓ j θ₀) / 2 := by
          field_simp
        linarith
      have h5 : C * M < r n * (b j - ℓ j θ₀) / 2 := by
        rw [div_lt_iff₀ hg] at hrM
        linarith
      have h6 : κ n * σ ≤ κ n * S' :=
        mul_le_mul_of_nonneg_left (hσS'.trans (le_max_left _ _)) hκ0
      rw [e]
      linarith
  filter_upwards [hM, hση, eventually_all.2 hsel] with n hMn hσn hseln
  calc μ n {ω | (fun h => infDist h (polyCone ℓ (polySelected ℓ b (r n) (κ n) (θh n ω)
        (σh n ω)))) ≠ fun h => infDist h (polyCone ℓ (polyBinding ℓ b θ₀))}
      ≤ μ n ({ω | M < r n * ‖θh n ω - θ₀‖} ∪ {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists] at hc
        obtain ⟨h1, h2⟩ := hc
        apply hω
        have : polySelected ℓ b (r n) (κ n) (θh n ω) (σh n ω) = polyBinding ℓ b θ₀ := by
          ext j
          exact hseln j (θh n ω) (σh n ω j) h1 (h2 j).1 (h2 j).2
        rw [this]
    _ ≤ μ n {ω | M < r n * ‖θh n ω - θ₀‖} +
          μ n {ω | ∃ j, σh n ω j < s ∨ S < σh n ω j} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hMn hσn
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

end Polyhedron

section Examples

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- The distance to the negative half-line: `d(x, (−∞, 0]) = max{x, 0}`. -/
theorem infDist_Iic_zero (x : ℝ) : infDist x (Iic 0) = max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [infDist_zero_of_mem (show x ∈ Iic (0 : ℝ) from hx), max_eq_right hx]
  · rw [max_eq_left hx]
    refine le_antisymm ?_ ?_
    · simpa [Real.dist_eq, abs_of_nonneg hx] using
        infDist_le_dist_of_mem (x := x) (self_mem_Iic : (0 : ℝ) ∈ Iic 0)
    · refine (le_infDist ⟨0, self_mem_Iic⟩).2 fun y (hy : y ≤ 0) => ?_
      rw [Real.dist_eq]
      exact (by linarith : x ≤ x - y).trans (le_abs_self _)

/-- Example 4.1 of Fang and Santos (2019) (p. 399) with `d = 1`: the tangent cone of the
negative half-line at `0` is the half-line itself. -/
theorem convexTangentCone_Iic_zero : convexTangentCone (Iic (0 : ℝ)) 0 = Iic 0 := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_Iic) fun h (hh : h ≤ 0) => ?_
  · rintro _ ⟨α, hα, x, hx, rfl⟩
    simp only [sub_zero, smul_eq_mul, mem_Iic]
    exact mul_nonpos_of_nonneg_of_nonpos hα hx
  · simpa using smul_sub_mem_convexTangentCone (θ := (0 : ℝ)) (show h ∈ Iic (0 : ℝ) from hh)
      zero_le_one

/-- The derivative (41) for Example 4.1 with `d = 1` at `θ₀ = 0`: `φ'(h) = max{h, 0}`. -/
theorem infDist_convexTangentCone_Iic_zero :
    (fun h : ℝ => infDist h (convexTangentCone (Iic (0 : ℝ)) 0)) = fun h => max h 0 :=
  funext fun h => by rw [convexTangentCone_Iic_zero, infDist_Iic_zero]

/-- Non-vacuity of `hadamardDirDiff_infDist`: for Example 4.1 (`d = 1`, `θ₀ = 0` on the
boundary), the derivative (41) is not linear, so `φ` is not Hadamard differentiable. -/
theorem not_isLinearOn_infDist_convexTangentCone_Iic_zero :
    ¬ IsLinearOn (fun h : ℝ => infDist h (convexTangentCone (Iic (0 : ℝ)) 0)) univ := by
  rw [infDist_convexTangentCone_Iic_zero]
  intro h
  have := h.1 1 trivial (-1) trivial
  norm_num at this

/-- Tightness of `N(0, 1)` in the form of Assumption 2 (ii) of `weakConv_mul_infDist`. -/
theorem gaussianReal_exists_isCompact_le_measure (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ gaussianReal 0 1 K := by
  obtain ⟨K, hK, -, hKc⟩ := gaussianReal_exists_isCompact_compl_le ε hε
  refine ⟨K, hK, ?_⟩
  have e : gaussianReal 0 1 K = 1 - gaussianReal 0 1 Kᶜ := by
    rw [← prob_compl_eq_one_sub hK.isClosed.measurableSet.compl, compl_compl]
  rw [e, ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hKc 1

/-- The null limit of the sample mean in the normal location model: `√n(ȳ − 0) ⇝ N(0, 1)`
under `N(0, 1)ⁿ`. -/
theorem weakConv_smul_finMean_gaussianReal :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • (finMean y - 0)) atTop (gaussianReal 0 1) := by
  have h := weakConv_finMean_score.map continuous_fst
  rw [map_fst_gaussPair] at h
  simpa only [smul_eq_mul, sub_zero] using h

/-- `√n > 0` for all large `n`. -/
theorem eventually_sqrt_natCast_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.sqrt_pos.2 (by exact_mod_cast hn)

/-- Non-vacuity of `weakConv_mul_infDist` (Proposition 4.1): in the normal location model
under `N(0, 1)ⁿ`, `√n d(ȳ, (−∞, 0]) ⇝ max{Z, 0}`, `Z ∼ N(0, 1)`. -/
theorem weakConv_mul_infDist_Iic_finMean :
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n * infDist (finMean y) (Iic 0)) atTop
      ((gaussianReal 0 1).map fun h => max h 0) := by
  have h := (weakConv_mul_infDist (convex_Iic 0) self_mem_Iic tendsto_sqrt_natCast_atTop
    weakConv_smul_finMean_gaussianReal gaussianReal_exists_isCompact_le_measure).2
  rwa [infDist_convexTangentCone_Iic_zero] at h

/-- `min{x, 0}` is the projection of `x` on `(−∞, 0]`, at least as close to `x` as `0` is. -/
theorem abs_sub_min_zero_le (x : ℝ) : ‖x - min x 0‖ ≤ ‖x - 0‖ := by
  rcases le_total x 0 with hx | hx
  · rw [min_eq_left hx, sub_self, norm_zero]; exact norm_nonneg _
  · rw [min_eq_right hx]

/-- Non-vacuity of `derivEstConsistent_projDerivEst` (Proposition 4.3): in the normal location
model under `N(0, 1)ⁿ`, the estimator (43) for Example 4.1 (`d = 1`, `θ₀ = 0`) centred at the
projection `min{ȳ, 0}` is consistent for `φ'(h) = max{h, 0}`, for any `κ_n → ∞`,
`κ_n/√n → 0`. -/
theorem derivEstConsistent_projDerivEst_Iic_finMean {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y h => projDerivEst (Iic 0) (Real.sqrt n) (κ n) (min (finMean y) 0) h)
      (fun h => max h 0) univ := by
  have hO := exists_eventually_measure_mul_norm_centre_gt_le eventually_sqrt_natCast_pos
    (θs := fun _ => (0 : ℝ)) (θ' := 0) (by simp) weakConv_smul_finMean_gaussianReal
    (θc := fun n y => min (finMean y) 0) fun n y => abs_sub_min_zero_le _
  have h := derivEstConsistent_projDerivEst (Λ := Iic (0 : ℝ)) self_mem_Iic
    eventually_sqrt_natCast_pos hκ hκr hO
  rwa [infDist_convexTangentCone_Iic_zero] at h

/-- Non-vacuity of `derivEstConsistent_polySelected` (Remark 4.2): Example 4.1 with `d = 1` as
the polyhedron `{x : x ≤ 0}`, the sample mean, the known scale `σ̂ = 1`, under `N(0, 1)ⁿ`. -/
theorem derivEstConsistent_polySelected_finMean {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    DerivEstConsistent (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y h => infDist h (polyCone (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ)
        (polySelected (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0) (Real.sqrt n) (κ n)
          (finMean y) fun _ => 1)))
      (fun h => infDist h (polyCone (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ)
        (polyBinding (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0) 0))) univ := by
  refine derivEstConsistent_polySelected _ _ (fun _ => le_rfl) eventually_sqrt_natCast_pos hκ hκr
    (fun η hη => ?_) ⟨1 / 2, by norm_num, 2, ?_⟩ univ
  · obtain ⟨M, hM⟩ := weakConv_smul_finMean_gaussianReal.exists_eventually_measure_norm_gt_le hη
    refine ⟨M, hM.mono fun n hn => le_trans (measure_mono ?_) hn⟩
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    show M < ‖Real.sqrt n • (finMean y - 0)‖
    rwa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · have : ∀ n, {y : Fin n → ℝ | ∃ _ : Unit, (1 : ℝ) < 1 / 2 ∨ (2 : ℝ) < 1} = ∅ := fun n => by
      ext y; norm_num
    simp only [this, measure_empty, tendsto_const_nhds]

/-- **Non-vacuity of `limsup_rejection_local_le_projection`** at `λ = 0`: the projection test of
Example 4.1 (`d = 1`) in the normal location model `N(0, 1)ⁿ`, with the sample mean, the Efron
bootstrap and the estimator (43) centred at `min{ȳ, 0}`; every hypothesis discharged. -/
theorem limsup_rejection_projection_Iic_efron {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst (Iic 0) (Real.sqrt n) (κ n) (min (finMean y) 0)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * infDist (finMean y) (Iic 0)}) atTop ≤ ENNReal.ofReal α := by
  refine limsup_rejection_local_le_projection (Λ := Iic (0 : ℝ)) (θ₀ := 0) (convex_Iic 0)
    self_mem_Iic tendsto_sqrt_natCast_atTop (θs := fun _ => 0)
    (Eventually.of_forall fun _ => subset_closure self_mem_Iic) (θ' := 0) (by simp)
    weakConv_smul_finMean_gaussianReal (fun η hη => ?_) (θc := fun n y => min (finMean y) 0)
    (fun n y => abs_sub_min_zero_le _) hκ hκr
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    tendsto_measure_dBL_efron_finMean_gaussianReal (c := cα) ?_ ?_
  · obtain ⟨K, hK, -, hKc⟩ := gaussianReal_exists_isCompact_compl_le η hη
    exact ⟨K, hK, hKc⟩
  · rw [infDist_convexTangentCone_Iic_zero]
    exact measureReal_map_max_zero_gaussianReal_Iic hc hα
  · rw [infDist_convexTangentCone_Iic_zero]
    exact map_max_zero_gaussianReal_singleton hc

/-- **Local size control of the projection test along the null paths `N(λ/√n, 1)`, `λ ≤ 0`**
(Fang and Santos (2019), p. 401, Corollary 3.2 with Propositions 4.1–4.3), for Example 4.1 with
`d = 1`, the Efron bootstrap and the estimator (43); every hypothesis discharged. -/
theorem limsup_rejection_local_projection_Iic_efron {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {c : ℝ} (hc0 : c ≤ 0) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop atTop) (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (c / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst (Iic 0) (Real.sqrt n) (κ n) (min (finMean y) 0)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x)) (1 - α) <
          Real.sqrt n * infDist (finMean y) (Iic 0)}) atTop ≤ ENNReal.ofReal α := by
  have hφ := hadamardDirDiff_infDist (convex_Iic (0 : ℝ)) self_mem_Iic
  rw [infDist_convexTangentCone_Iic_zero] at hφ
  have hcvx : ConvexOn ℝ univ fun h : ℝ => max h 0 :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hhom : ∀ x ∈ (univ : Set ℝ), max ((2 : ℝ) • x) 0 = 2 * max x 0 := by
    intro x _
    rw [smul_eq_mul]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hnull : ∀ᶠ n : ℕ in atTop, infDist (c / Real.sqrt n) (Iic 0) ≤ 0 :=
    Eventually.of_forall fun n => (infDist_zero_of_mem (show c / Real.sqrt n ∈ Iic 0 from
      div_nonpos_of_nonpos_of_nonneg hc0 (Real.sqrt_nonneg _))).le
  exact hφ.limsup_rejection_local_le_of_qmdPath (φ := fun θ : ℝ => infDist θ (Iic 0))
    (continuous_id.max continuous_const) (infDist_zero_of_mem self_mem_Iic) measurable_id
    differentiableInQuadraticMeanPath_gaussShift gaussShift_zero c tendsto_sqrt_natCast_atTop
    (Eventually.of_forall fun _ => trivial) hnull trivial
    (tendsto_sqrt_smul_div_sqrt c) (fun _ _ => trivial) (gaussPair 1) (integral_gaussPair 1)
    (mul_covariance_gaussPair_one c) weakConv_finMean_score
    (by rw [map_fst_gaussPair]; exact gaussianReal_exists_isCompact_compl_le)
    (W := fun n => Fin n → Fin n) (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (φh := fun n y h => projDerivEst (Iic 0) (Real.sqrt n) (κ n) (min (finMean y) 0) h)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (by rw [map_fst_gaussPair]; exact tendsto_measure_dBL_efron_finMean_gaussianReal)
    (derivEstConsistent_projDerivEst_Iic_finMean hκ hκr)
    (by rw [map_fst_gaussPair]; exact measureReal_map_max_zero_gaussianReal_Iic hc hα)
    (by rw [map_fst_gaussPair]; exact map_max_zero_gaussianReal_singleton hc) hcvx hhom

/-- Non-vacuity of `limsup_rejection_local_projection_Iic_efron` with `κ_n = n^{1/4}`,
`α = 1 − Φ(1)` and `λ = −1`. -/
theorem limsup_rejection_local_projection_Iic_efron_example :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussShift (-1 / Real.sqrt n)) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst (Iic 0) (Real.sqrt n) (Real.sqrt (Real.sqrt n)) (min (finMean y) 0)
            (Real.sqrt n * (finMean (y ∘ I) - finMean y))).real (Iic x))
            (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * infDist (finMean y) (Iic 0)}) atTop ≤
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic 1)) :=
  limsup_rejection_local_projection_Iic_efron one_pos (by ring) (by norm_num)
    tendsto_sqrt_sqrt_atTop tendsto_sqrt_sqrt_div_sqrt

end Examples

section RateCounterexample

/-- **The rate condition of Proposition 4.3 is misprinted** (Fang and Santos (2019), p. 402):
the proposition assumes `κ_n/√n → 0`, while the estimator (43) uses the rate `r_n` of
Assumption 2 and the proof (display (S.57), Supplementary Appendix p. 12) uses
`κ_n/r_n → 0`. For a rate `r_n ≠ √n` the printed condition does not suffice: with
`Λ = [−1, 1] ⊆ ℝ`, `θ₀ = 0` (interior, so `φ' = 0`), `θ̂_n = θ₀` (so Assumption 2 holds with
`G₀ = 0`), `r_n = n^{1/4} ↑ ∞` and `κ_n = n^{3/8} ↑ ∞` with `κ_n/√n = n^{−1/8} ↓ 0` (every
printed monotonicity holds, the last for `n ≥ 1`), the
estimator (43), centred at `Π_Λ θ̂_n = 0`, has `φ̂'_n(1) = 1` for all `n ≥ 1`, so Assumption 4
fails. -/
theorem not_derivEstConsistent_projDerivEst_of_div_sqrt :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop ∧
    Monotone (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    Monotone (fun n : ℕ => (n : ℝ) ^ (3 / 8 : ℝ)) ∧
    AntitoneOn (fun n : ℕ => (n : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt n) (Ici 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 8 : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt n) atTop (𝓝 0) ∧
    WeakConv (fun _ : ℕ => Measure.dirac ()) (fun n (_ : Unit) =>
      (n : ℝ) ^ (1 / 4 : ℝ) • ((0 : ℝ) - 0)) atTop (Measure.dirac 0) ∧
    ¬ DerivEstConsistent (fun _ : ℕ => Measure.dirac ())
      (fun n (_ : Unit) h => projDerivEst (Icc (-1 : ℝ) 1) ((n : ℝ) ^ (1 / 4 : ℝ))
        ((n : ℝ) ^ (3 / 8 : ℝ)) 0 h)
      (fun h => infDist h (convexTangentCone (Icc (-1 : ℝ) 1) 0)) univ := by
  have hpow : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (3 / 8 : ℝ) / Real.sqrt n = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
    norm_num
  refine ⟨(tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop,
    fun a b hab => Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hab) (by norm_num),
    fun a b hab => Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hab) (by norm_num),
    fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) hab => ?_,
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop, ?_, ?_, ?_⟩
  · dsimp only
    rw [hpow a ha, hpow b hb]
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha) (Nat.cast_le.2 hab) (by norm_num)
  · have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
    norm_num
  · simpa only [sub_self, smul_zero] using
      weakConv_const_dirac (μ := fun _ : ℕ => Measure.dirac ()) (l := atTop) (0 : ℝ)
  · intro hA4
    obtain ⟨δ, hδ, hev⟩ := hA4 {1} isCompact_singleton (subset_univ _) (1 / 2) (by norm_num)
      (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
    -- `φ'(1) = 0`: the tangent cone at the interior point `0` contains `1`
    have h0 : infDist (1 : ℝ) (convexTangentCone (Icc (-1 : ℝ) 1) 0) = 0 := by
      refine infDist_zero_of_mem ?_
      simpa using smul_sub_mem_convexTangentCone (θ := (0 : ℝ))
        (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) zero_le_one
    -- `d(1, T_1) = 1`: the tangent cone at `1` lies in `(−∞, 0]`
    have hT1 : convexTangentCone (Icc (-1 : ℝ) 1) 1 ⊆ Iic 0 := by
      refine closure_minimal ?_ isClosed_Iic
      rintro _ ⟨α, hα, x, hx, rfl⟩
      simp only [smul_eq_mul, mem_Iic]
      exact mul_nonpos_of_nonneg_of_nonpos hα (by linarith [hx.2])
    have h1 : 1 ≤ infDist (1 : ℝ) (convexTangentCone (Icc (-1 : ℝ) 1) 1) := by
      have := infDist_le_infDist_of_subset (x := (1 : ℝ)) hT1
        ⟨0, zero_mem_convexTangentCone (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)⟩
      rw [infDist_Iic_zero] at this
      simpa using this
    have hr : (n : ℝ) ^ (1 / 4 : ℝ) * ‖(1 : ℝ) - 0‖ ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [sub_zero, norm_one, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hψ := infDist_convexTangentCone_le_projDerivEst
      (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hr 1
    have hset : {ω : Unit | ∃ h ∈ thickening δ {(1 : ℝ)}, 1 / 2 < dist
        (projDerivEst (Icc (-1 : ℝ) 1) ((n : ℝ) ^ (1 / 4 : ℝ)) ((n : ℝ) ^ (3 / 8 : ℝ)) 0 h)
        (infDist h (convexTangentCone (Icc (-1 : ℝ) 1) 0))} = univ := by
      refine eq_univ_of_forall fun _ => ⟨1, self_subset_thickening hδ _ rfl, ?_⟩
      rw [h0, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (by norm_num) (h1.trans hψ |>.trans (le_abs_self _))
    have := hn.1
    rw [hset, measure_univ] at this
    have h2 : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
    exact absurd this (not_le.2 h2)

end RateCounterexample

section MoreExamples

/-- Non-vacuity of `convexTangentCone_polyhedron`: `[−1, 1] = {x ≤ 1, −x ≤ 1}` at the boundary
point `1`, where only the first constraint binds; the tangent cone is `(−∞, 0]`. -/
theorem convexTangentCone_polyhedron_Icc_one :
    convexTangentCone {x : ℝ | ∀ j, (![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ] :
      Fin 2 → StrongDual ℝ ℝ) j x ≤ (![1, 1] : Fin 2 → ℝ) j} 1 = Iic 0 := by
  rw [convexTangentCone_polyhedron _ _ (fun j => by fin_cases j <;> simp)]
  ext h
  simp only [polyCone, polyBinding, mem_ofPred_eq, Fin.forall_fin_two, mem_Iic]
  norm_num

/-- Non-vacuity of `exists_mem_infDist_eq_norm_sub`, for `(−∞, 0] ⊆ ℝ`. -/
theorem exists_mem_infDist_Iic_eq_norm_sub (h : ℝ) :
    ∃ p ∈ Iic (0 : ℝ), infDist h (Iic 0) = ‖h - p‖ ∧
      ∀ k ∈ Iic (0 : ℝ), inner ℝ (h - p) (k - p) ≤ 0 :=
  exists_mem_infDist_eq_norm_sub ⟨0, self_mem_Iic⟩ isClosed_Iic.isComplete (convex_Iic 0) h

/-- Non-vacuity of `measure_lt_infDist_convexTangentCone_le_of_cone`, for the convex cone
`(−∞, 0]` at the interior point `−1`. -/
theorem measure_lt_infDist_convexTangentCone_Iic_le (c : ℝ) :
    gaussianReal 0 1 {h | c < infDist h (convexTangentCone (Iic (0 : ℝ)) (-1))} ≤
      gaussianReal 0 1 {h | c < infDist h (Iic 0)} :=
  measure_lt_infDist_convexTangentCone_le_of_cone (show (-1 : ℝ) ∈ Iic 0 by norm_num)
    (fun _ hx _ hy => show _ ≤ (0 : ℝ) from add_nonpos hx hy) _ c

/-- Non-vacuity of `measure_lt_infDist_convexTangentCone_le_of_cone` at a boundary point of a
two-dimensional cone: the negative quadrant of `ℝ × ℝ` at its vertex `0`, for any law `L`. -/
theorem measure_lt_infDist_convexTangentCone_quadrant_le (L : Measure (ℝ × ℝ)) (c : ℝ) :
    L {h | c < infDist h (convexTangentCone {x : ℝ × ℝ | x.1 ≤ 0 ∧ x.2 ≤ 0} 0)} ≤
      L {h | c < infDist h {x : ℝ × ℝ | x.1 ≤ 0 ∧ x.2 ≤ 0}} :=
  measure_lt_infDist_convexTangentCone_le_of_cone (Λ := {x : ℝ × ℝ | x.1 ≤ 0 ∧ x.2 ≤ 0})
    (θ := 0) ⟨le_rfl, le_rfl⟩ (fun x hx y hy => ⟨by rw [Prod.fst_add]; exact add_nonpos hx.1 hy.1,
      by rw [Prod.snd_add]; exact add_nonpos hx.2 hy.2⟩) L c

end MoreExamples

end EmpiricalProcess
