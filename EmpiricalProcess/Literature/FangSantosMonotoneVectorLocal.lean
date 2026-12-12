/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosMonotoneVector
import EmpiricalProcess.Literature.FangSantosDonskerBootstrap

/-!
# Fang and Santos (2019): a discharged local size instance of the projection test for cones

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412: Section 4.2 (pp. 400–402), the test statistic `r_n d(θ̂_n, Λ)` of
Proposition 4.1 (display (42)), the bootstrap critical value built from the derivative estimator
(43) (p. 401) and Proposition 4.3 (p. 402); Example 4.3 (pp. 399–400) for the vector-valued
instance.

## Setting

`H` is a real Hilbert space and `Λ ⊆ H` a closed convex cone. The model is a Gaussian sample in
a direction `u ∈ H`: the observations are `X_i = θ_n + ε_i u`, `i < n`, with `ε_i` i.i.d.
`N(0, 1)` (the data are the vector `ε = (ε_i)`, of law `N(0, 1)ⁿ`), so the sample mean is
`θ̂_n = n⁻¹ ∑ X_i = θ_n + ε̄ u`. The local parameters are
`θ_n = θ₀ + (λ/√n) u` with `λ ≤ 0`, `θ₀` a point of `Λ` whose tangent cone is `Λ` itself (for
example a point of the lineality space of `Λ`), and `−u ∈ Λ`, `u ∉ Λ`. Thus `θ_n ∈ Λ` (the null
of (38) holds along the path) and `√n(θ_n − θ₀) → λu`.

The test rejects when `√n d(θ̂_n, Λ)` exceeds the `1 − α` quantile of the Efron bootstrap law of
`φ̂'_n(√n(θ̂*_n − θ̂_n))`, with `θ̂*_n` the mean of a resample drawn with replacement, and the
estimator (43) with `r_n = √n`, any threshold `κ_n → ∞` with `κ_n/√n → 0`, and centre a nearest
point of `Λ` to `θ̂_n` (`nearestPointOrSelf`; the paper's `Π_Λ θ̂_n`).

## Main results

* `limsup_rejection_local_cone_efron` — for any closed convex cone in any real Hilbert space:
  `limsup P(√n d(θ̂_n, Λ) > ĉ_n) ≤ α`, with `1 − α = Φ(c_α)`, `c_α > 0` (so `α < 1/2`). Every
  hypothesis of `limsup_rejection_local_le_projection` is discharged: the weak limit
  `G₀ = Z u`, `Z ∼ N(0, 1)`, its tightness, the bootstrap consistency (Assumption 3 (ii)), the
  nearest-point condition of the centre, and the quantile and continuity conditions for the law
  of `d(G₀, Λ) = max{Z, 0} d(u, Λ)` at `c = c_α d(u, Λ)`.
* `limsup_rejection_local_coordMonotoneLp_efron` — **the vector-valued instance** (Example 4.3)
  of `limsup_rejection_local_le_monotoneLpAlong`, every hypothesis discharged:
  `H = L²([1/4, 3/4]; ℝ²)` with Lebesgue measure, `Λ` the functions whose first coordinate is
  nondecreasing (the second coordinate unrestricted), `θ₀ = (0, 1{τ ≤ 1/2})` (not constant;
  in the lineality space of `Λ`) and `u = (1{τ ≤ 1/2}, 0)`. The derivative `d(·, Λ)` is not
  linear (`weakConv_mul_infDist_coordMonotoneLp_example`), not even on the support `ℝu` of
  `G₀`, where `d(tu, Λ) = max{t, 0} d(u, Λ)` with `d(u, Λ) > 0`; by Theorem 3.1 of the paper
  the standard bootstrap is then not consistent (that consequence is not restated here).
* `limsup_rejection_local_coordMonotoneLp_efron_example` — the same with `κ_n = n^{1/4}`,
  `α = 1 − Φ(1)` and `λ = −1` (a genuine local path inside the null, not at `θ₀`).

## Deviations and limits

* The noise is one-dimensional (a Gaussian sample along the single direction `u`); the
  estimator is an exact sample mean in `H` and the bootstrap is the Efron bootstrap of that
  sample, but the limit `G₀` is degenerate in the directions orthogonal to `u`. In the
  vector-valued instance `θ₀` lies in the lineality space of `Λ` and the noise lies along
  `u = (1{τ ≤ 1/2}, 0)`, so `d(θ₀ + t u, Λ) = max{t, 0} d(u, Λ)`: the statistic, its bootstrap
  law and the critical value coincide with those of the scalar problem along `u`, and the second
  coordinate does not affect the test. The instance shows that the hypotheses of
  `limsup_rejection_local_le_monotoneLpAlong` can be discharged in `L²(T; ℝ²)`; it does not
  exhibit a genuinely multivariate limit. An instance with an infinite-dimensional Gaussian
  limit in `L²(T; ℝ^d)` (as for the estimator of Escanciano and Zhu (2013) used in the paper) is
  not given.
* Probabilities are outer probabilities (the rejection events need not be measurable).

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section NearestPoint

variable {D : Type*} [NormedAddCommGroup D]

open Classical in
/-- A nearest point of `K` to `x` when one exists (for a nonempty closed convex set of a Hilbert
space it does, `exists_mem_infDist_eq_norm_sub`), and `x` itself otherwise. -/
noncomputable def nearestPointOrSelf (K : Set D) (x : D) : D :=
  if h : ∃ p ∈ K, infDist x K = ‖x - p‖ then h.choose else x

/-- When a nearest point exists, `nearestPointOrSelf K x` is at least as close to `x` as any
point of `K`. -/
theorem norm_sub_nearestPointOrSelf_le {K : Set D} {x : D}
    (hex : ∃ p ∈ K, infDist x K = ‖x - p‖) {y : D} (hy : y ∈ K) :
    ‖x - nearestPointOrSelf K x‖ ≤ ‖x - y‖ := by
  classical
  unfold nearestPointOrSelf
  split_ifs
  rw [← hex.choose_spec.2, ← dist_eq_norm]
  exact infDist_le_dist_of_mem hy

end NearestPoint

section Helpers

/-- The cdf of `x ↦ x d`, `d > 0`, under `M` at `y` is the cdf of `M` at `y / d`. -/
private theorem measureReal_map_mul_const_Iic (M : Measure ℝ) {d : ℝ} (hd : 0 < d) (y : ℝ) :
    (M.map fun x => x * d).real (Iic y) = M.real (Iic (y / d)) := by
  rw [map_measureReal_apply ((by fun_prop : Measurable fun x : ℝ => x * d)) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [le_div_iff₀ hd]

/-- The law of `max{Z, 0} d`, `Z ∼ N(0, 1)`, `d > 0`, has the unique `1 − α` quantile `c_α d`
when `1 − α = Φ(c_α)`, `c_α > 0`, and no atom there. -/
private theorem quantile_map_max_zero_mul {cα α d : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) (hd : 0 < d) :
    (∀ ε : ℝ, 0 < ε →
      ((gaussianReal 0 1).map fun x => max x 0 * d).real (Iic (cα * d - ε)) < 1 - α ∧
      1 - α < ((gaussianReal 0 1).map fun x => max x 0 * d).real (Iic (cα * d + ε))) ∧
    ((gaussianReal 0 1).map fun x => max x 0 * d) {cα * d} = 0 := by
  have hm : Measurable fun h : ℝ => max h 0 := by fun_prop
  have e : ((gaussianReal 0 1).map fun x => max x 0 * d) =
      ((gaussianReal 0 1).map fun h => max h 0).map fun x => x * d := by
    rw [Measure.map_map ((by fun_prop : Measurable fun x : ℝ => x * d)) hm]; rfl
  rw [e]
  refine ⟨fun ε hε => ?_, ?_⟩
  · rw [measureReal_map_mul_const_Iic _ hd, measureReal_map_mul_const_Iic _ hd,
      show (cα * d - ε) / d = cα - ε / d by field_simp,
      show (cα * d + ε) / d = cα + ε / d by field_simp]
    exact measureReal_map_max_zero_gaussianReal_Iic hc hα (ε / d) (div_pos hε hd)
  · rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x * d)
      (measurableSet_singleton _)]
    have : (fun x : ℝ => x * d) ⁻¹' {cα * d} = {cα} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => mul_right_cancel₀ hd.ne' h, fun h => by rw [h]⟩
    rw [this]
    exact map_max_zero_gaussianReal_singleton hc

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A convex set closed under nonnegative scaling is closed under addition. -/
private theorem add_mem_of_convex_cone {Λ : Set H} (hΛ : Convex ℝ Λ)
    (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) {x y : H} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    x + y ∈ Λ := by
  have h := hsm 2 (by norm_num) _ (hΛ hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h

/-- The law of `d(Z u, Λ)`, `Z ∼ N(0, 1)`, for a cone `Λ` with `−u ∈ Λ`: that of
`max{Z, 0} d(u, Λ)`. -/
private theorem map_smul_infDist_eq [MeasurableSpace H] [BorelSpace H] {Λ : Set H}
    (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) {u : H} (hneg : -u ∈ Λ) :
    ((gaussianReal 0 1).map fun x : ℝ => x • u).map (fun h => infDist h Λ) =
      (gaussianReal 0 1).map fun x => max x 0 * infDist u Λ := by
  have hfc : Continuous fun x : ℝ => x • u := continuous_id.smul continuous_const
  rw [Measure.map_map (continuous_infDist_pt _).measurable hfc.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rcases lt_or_ge 0 x with hx | hx
  · rw [infDist_smul_of_cone hsm hx, max_eq_left hx.le]
  · rw [max_eq_right hx, zero_mul]
    refine infDist_zero_of_mem ?_
    have e : x • u = (-x) • -u := by rw [smul_neg, neg_smul, neg_neg]
    rw [e]
    exact hsm _ (by linarith) _ hneg

end Helpers

section General

variable {D : Type*} [NormedAddCommGroup D] [Module ℝ D]

/-- The sample mean of `X_i = θ + ε_i u`, `i < n`, `n ≥ 1`, is `θ + ε̄ u`. -/
private theorem sum_div_eq_add_finMean_smul {n : ℕ} (hn : n ≠ 0) (θ u : D) (y : Fin n → ℝ) :
    ((n : ℝ)⁻¹) • ∑ i, (θ + y i • u) = θ + finMean y • u := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_smul, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    inv_mul_cancel₀ hn', one_smul, finMean, div_eq_inv_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- The hypotheses of the local size theorems, discharged for the Gaussian sample along `u`. -/
private theorem cone_efron_hyps {Λ : Set H} (hΛ : Convex ℝ Λ) (hcl : IsClosed Λ)
    (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) {θ₀ u : H} (hθ₀ : θ₀ ∈ Λ) (hneg : -u ∈ Λ)
    (hu : u ∉ Λ) {cα α : ℝ} (hc : 0 < cα) (hα : 1 - α = (gaussianReal 0 1).real (Iic cα))
    {lam : ℝ} (hlam : lam ≤ 0) :
    (∀ n : ℕ, θ₀ + (lam / Real.sqrt n) • u ∈ Λ) ∧
    Tendsto (fun n : ℕ => Real.sqrt n • (θ₀ + (lam / Real.sqrt n) • u - θ₀)) atTop
      (𝓝 (lam • u)) ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
      (fun n y => Real.sqrt n • ((θ₀ + (lam / Real.sqrt n) • u + finMean y • u) -
        (θ₀ + (lam / Real.sqrt n) • u))) atTop ((gaussianReal 0 1).map fun x => x • u) ∧
    (∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      (gaussianReal 0 1).map (fun x => x • u) Kᶜ ≤ ENNReal.ofReal η) ∧
    (∀ (n : ℕ) (y : Fin n → ℝ), ‖(θ₀ + (lam / Real.sqrt n) • u + finMean y • u) -
      nearestPointOrSelf Λ (θ₀ + (lam / Real.sqrt n) • u + finMean y • u)‖ ≤
        ‖(θ₀ + (lam / Real.sqrt n) • u + finMean y • u) - θ₀‖) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
      ε < dBL ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
        (Real.sqrt n * (finMean (y ∘ I) - finMean y)) • u)
        ((gaussianReal 0 1).map fun x => x • u)}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      (((gaussianReal 0 1).map fun x => x • u).map fun h => infDist h Λ).real
        (Iic (cα * infDist u Λ - ε)) < 1 - α ∧
      1 - α < (((gaussianReal 0 1).map fun x => x • u).map fun h => infDist h Λ).real
        (Iic (cα * infDist u Λ + ε))) ∧
    (((gaussianReal 0 1).map fun x => x • u).map fun h => infDist h Λ)
      {cα * infDist u Λ} = 0 := by
  have : ∀ n, IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw_indexMap
  set N := gaussianReal 0 1 with hN
  set A : ℝ → H := fun x => x • u with hAdef
  have hAc : Continuous A := continuous_id.smul continuous_const
  have hA : LipschitzWith ‖u‖₊ A := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [hAdef, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnnorm]
    exact (mul_comm _ _).le
  have hpos : 0 < infDist u Λ := (hcl.notMem_iff_infDist_pos ⟨θ₀, hθ₀⟩).1 hu
  have hlaw := map_smul_infDist_eq hsm hneg
  obtain ⟨hq, hcont⟩ := quantile_map_max_zero_mul hc hα hpos
  -- the local parameters lie in the null
  have hnull : ∀ n : ℕ, θ₀ + (lam / Real.sqrt n) • u ∈ Λ := by
    intro n
    refine add_mem_of_convex_cone hΛ hsm hθ₀ ?_
    have e : (lam / Real.sqrt n) • u = (-(lam / Real.sqrt n)) • -u := by
      rw [smul_neg, neg_smul, neg_neg]
    rw [e]
    exact hsm _ (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hlam (Real.sqrt_nonneg _))) _ hneg
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n • (θ₀ + (lam / Real.sqrt n) • u - θ₀)) atTop
      (𝓝 (lam • u)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hs]
  have hconv : WeakConv (fun n => Measure.pi fun _ : Fin n => N)
      (fun n y => Real.sqrt n • ((θ₀ + (lam / Real.sqrt n) • u + finMean y • u) -
        (θ₀ + (lam / Real.sqrt n) • u))) atTop (N.map A) := by
    have h := weakConv_smul_finMean_gaussianReal.map hAc
    have e : (fun (n : ℕ) (y : Fin n → ℝ) => Real.sqrt n • ((θ₀ + (lam / Real.sqrt n) • u +
        finMean y • u) - (θ₀ + (lam / Real.sqrt n) • u))) =
        fun (n : ℕ) (y : Fin n → ℝ) => A (Real.sqrt n • (finMean y - 0)) := by
      funext n y
      simp only [hAdef, add_sub_cancel_left, sub_zero, smul_smul, smul_eq_mul]
    rw [e]
    exact h
  have hLt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ N.map A Kᶜ ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K, hK, -, hKc⟩ := gaussianReal_exists_isCompact_compl_le η hη
    have hK' : IsCompact (A '' K) := hK.image hAc
    refine ⟨A '' K, hK', ?_⟩
    rw [Measure.map_apply hAc.measurable hK'.isClosed.measurableSet.compl]
    exact (measure_mono fun x (hx : A x ∉ A '' K) (hxK : x ∈ K) => hx ⟨x, hxK, rfl⟩).trans hKc
  have hex : ∀ x : H, ∃ p ∈ Λ, infDist x Λ = ‖x - p‖ := fun x =>
    (exists_mem_infDist_eq_norm_sub ⟨θ₀, hθ₀⟩ hcl.isComplete hΛ x).imp fun _ hp => ⟨hp.1, hp.2.1⟩
  have hboot := tendsto_measure_dBL_map_of_lipschitzWith (μ := fun n =>
      Measure.pi fun _ : Fin n => N) (W := fun n => Fin n → Fin n)
    (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _)) (ν := N) hA
    (Gb := fun n y I => Real.sqrt n * (finMean (y ∘ I) - finMean y))
    (Gs := fun n y I => A (Real.sqrt n * (finMean (y ∘ I) - finMean y)))
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable)
    tendsto_measure_dBL_efron_finMean_gaussianReal (fun ε hε η hη => by
      simp only [dist_self, not_lt.2 hε.le, ofPred_false, measure_empty, ENNReal.not_lt_zero,
        tendsto_const_nhds])
  rw [hlaw]
  exact ⟨hnull, hlim, hconv, hLt, fun n y => norm_sub_nearestPointOrSelf_le (hex _) hθ₀, hboot,
    hq, hcont⟩

/-- **Local size control of the projection test for a closed convex cone, every hypothesis
discharged** (Fang and Santos (2019), Section 4.2, pp. 400–402: Propositions 4.1–4.3 with the
bootstrap critical value from (43)). Data `ε ∼ N(0, 1)ⁿ`, observations `X_i = θ_n + ε_i u` in a
real Hilbert space `H`, sample mean `θ̂_n = θ_n + ε̄ u`, local parameters
`θ_n = θ₀ + (λ/√n) u` with `λ ≤ 0`; `Λ` a closed convex cone with `T_{θ₀} = Λ`, `−u ∈ Λ`,
`u ∉ Λ`. The test rejects when `√n d(θ̂_n, Λ)` exceeds the `1 − α` quantile of the Efron
bootstrap law of `φ̂'_n(√n(θ̂*_n − θ̂_n))`, `θ̂*_n − θ̂_n = (ε̄* − ε̄) u`, with the estimator (43)
centred at a nearest point of `Λ` to `θ̂_n` and any `κ_n → ∞`, `κ_n/√n → 0`. If
`1 − α = Φ(c_α)` with `c_α > 0`, the asymptotic rejection probability is at most `α`. -/
theorem limsup_rejection_local_cone_efron {Λ : Set H} (hΛ : Convex ℝ Λ) (hcl : IsClosed Λ)
    (hsm : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ Λ, a • x ∈ Λ) {θ₀ u : H} (hθ₀ : θ₀ ∈ Λ)
    (hT : convexTangentCone Λ θ₀ = Λ) (hneg : -u ∈ Λ) (hu : u ∉ Λ) {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {lam : ℝ} (hlam : lam ≤ 0)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst Λ (Real.sqrt n) (κ n)
            (nearestPointOrSelf Λ (θ₀ + (lam / Real.sqrt n) • u + finMean y • u))
            ((Real.sqrt n * (finMean (y ∘ I) - finMean y)) • u)).real (Iic x)) (1 - α) <
          Real.sqrt n * infDist (θ₀ + (lam / Real.sqrt n) • u + finMean y • u) Λ}) atTop ≤
      ENNReal.ofReal α := by
  have : ∀ n, IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw_indexMap
  obtain ⟨hnull, hlim, hconv, hLt, hnear, hboot, hq, hcont⟩ :=
    cone_efron_hyps hΛ hcl hsm hθ₀ hneg hu hc hα hlam
  refine limsup_rejection_local_le_projection (D := H) (Λ := Λ) (θ₀ := θ₀) hΛ hθ₀
    tendsto_sqrt_natCast_atTop (θs := fun n => θ₀ + (lam / Real.sqrt n) • u)
    (Eventually.of_forall fun n => subset_closure (hnull n)) (θ' := lam • u) hlim
    (θh := fun n y => θ₀ + (lam / Real.sqrt n) • u + finMean y • u) hconv hLt
    (θc := fun n y => nearestPointOrSelf Λ (θ₀ + (lam / Real.sqrt n) • u + finMean y • u))
    hnear hκ hκr (W := fun n => Fin n → Fin n)
    (ξ := fun n => unifLaw (id : (Fin n → Fin n) → _))
    (Gs := fun n y I => (Real.sqrt n * (finMean (y ∘ I) - finMean y)) • u)
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable) hboot
    (c := cα * infDist u Λ) ?_ ?_
  · rw [hT]; exact hq
  · rw [hT]; exact hcont

end General

section Vector

/-- The restriction set of the vector example: the first coordinate is nondecreasing. -/
private noncomputable abbrev cmLocSet : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  (fun j => (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) '' {0}

/-- The facts about the vector example used below: `θ₀ = (0, 1{τ ≤ 1/2})` lies in the lineality
space of `Λ` = "first coordinate nondecreasing", `u = (1{τ ≤ 1/2}, 0) ∉ Λ` and `−u ∈ Λ`. -/
private theorem coordMonoLoc_facts :
    coordMonoExampleCentre ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet ∧
    -coordMonoExampleCentre ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet ∧
    coordMonoExampleDir ∉ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet ∧
    -coordMonoExampleDir ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet := by
  have hAm : MeasurableSet (lowerHalfIcc (1 / 4)) := measurableSet_lowerHalfIcc _
  have hA := comap_val_lowerHalfIcc_ne_zero (ε := 1 / 4) (by norm_num)
  have hlow := isLowerSet_lowerHalfIcc (1 / 4)
  have hfin : lebesgueIcc (1 / 4) (lowerHalfIcc (1 / 4)) ≠ ∞ := measure_ne_top _ _
  have hℓ0 :
      (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∈ cmLocSet :=
    mem_image_of_mem _ (mem_singleton 0)
  have hlin := mem_and_neg_mem_monotoneLpAlong_of_ae_eq (ν := lebesgueIcc (1 / 4))
    (S := cmLocSet) (θ := coordMonoExampleCentre)
    (g := (lowerHalfIcc (1 / 4)).indicator fun _ => EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (fun ℓ hℓ s t => by
      obtain ⟨j, hj, rfl⟩ := hℓ
      rw [mem_singleton_iff] at hj
      subst hj
      by_cases hs : s ∈ lowerHalfIcc (1 / 4) <;> by_cases ht : t ∈ lowerHalfIcc (1 / 4) <;>
        simp [hs, ht])
    (indicatorConstLp_coeFn (p := 2) (μ := lebesgueIcc (1 / 4)) (hs := hAm) (hμs := hfin)
      (c := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hnotmem : coordMonoExampleDir ∉ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet :=
    indicatorConstLp_notMem_monotoneLpAlong (ν := lebesgueIcc (1 / 4)) (S := cmLocSet)
      hAm hfin hlow hA.1 hA.2 hℓ0 (by simp)
  have hneg : -coordMonoExampleDir ∈ monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet :=
    neg_indicatorConstLp_mem_monotoneLpAlong (ν := lebesgueIcc (1 / 4)) (S := cmLocSet)
      hAm hfin hlow (by
        rintro ℓ ⟨j, hj, rfl⟩
        rw [mem_singleton_iff] at hj
        subst hj
        simp)
  exact ⟨hlin.1, hlin.2, hnotmem, hneg⟩

variable [MeasurableSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)))]
  [BorelSpace (Lp (EuclideanSpace ℝ (Fin 2)) 2 (lebesgueIcc (1 / 4)))]

/-- **A vector-valued instance of the local size theorem for the monotonicity test of Example
4.3** (Fang and Santos (2019), pp. 399–402), every hypothesis discharged: `T = [1/4, 3/4]` with
Lebesgue measure, `H = L²(T; ℝ²)`, the null `Λ` "the first coordinate is nondecreasing, the
second unrestricted" (`coordMonotoneLp _ {0}`), `θ₀ = (0, 1{τ ≤ 1/2})`
(`coordMonoExampleCentre`, not constant, in the lineality space of `Λ`) and the noise direction
`u = (1{τ ≤ 1/2}, 0)` (`coordMonoExampleDir`). Observations `X_i = θ_n + ε_i u`,
`ε_i ∼ N(0, 1)` i.i.d., along the local null path `θ_n = θ₀ + (λ/√n) u`, `λ ≤ 0`; sample mean
`θ̂_n`, Efron bootstrap, estimator (43) centred at a nearest point of `Λ`, `κ_n → ∞`,
`κ_n/√n → 0`, `1 − α = Φ(c_α)`, `c_α > 0`. Then `limsup P(√n d(θ̂_n, Λ) > ĉ_n) ≤ α`. The proof
applies `limsup_rejection_local_le_monotoneLpAlong` with every hypothesis discharged, so this is
a vector-valued non-vacuity instance of that theorem. Since `θ₀` lies in the lineality space and
the noise lies along `u`, `d(θ₀ + t u, Λ) = max{t, 0} d(u, Λ)`: the statistic, its bootstrap law
and the critical value coincide with those of the scalar problem along `u`, and the second
coordinate does not affect the test. The instance shows that the hypotheses can be discharged in
`L²(T; ℝ²)`; it does not exhibit a genuinely multivariate limit. -/
theorem limsup_rejection_local_coordMonotoneLp_efron {cα α : ℝ} (hc : 0 < cα)
    (hα : 1 - α = (gaussianReal 0 1).real (Iic cα)) {lam : ℝ} (hlam : lam ≤ 0)
    {κ : ℕ → ℝ} (hκ : Tendsto κ atTop atTop)
    (hκr : Tendsto (fun n => κ n / Real.sqrt n) atTop (𝓝 0)) :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))
            (Real.sqrt n) (κ n)
            (nearestPointOrSelf (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))
              (coordMonoExampleCentre + (lam / Real.sqrt n) • coordMonoExampleDir +
                finMean y • coordMonoExampleDir))
            ((Real.sqrt n * (finMean (y ∘ I) - finMean y)) • coordMonoExampleDir)).real
              (Iic x)) (1 - α) <
          Real.sqrt n * infDist (coordMonoExampleCentre +
            (lam / Real.sqrt n) • coordMonoExampleDir + finMean y • coordMonoExampleDir)
            (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))}) atTop ≤
      ENNReal.ofReal α := by
  have : ∀ n, IsProbabilityMeasure (unifLaw (id : (Fin n → Fin n) → _)) :=
    isProbabilityMeasure_unifLaw_indexMap
  obtain ⟨h1, h2, h3, h4⟩ := coordMonoLoc_facts
  obtain ⟨hnull, hlim, hconv, hLt, hnear, hboot, hq, hcont⟩ :=
    cone_efron_hyps (Λ := monotoneLpAlong (lebesgueIcc (1 / 4)) cmLocSet) convex_monotoneLpAlong
      isClosed_monotoneLpAlong (fun _ ha _ hx => smul_mem_monotoneLpAlong ha hx) h1 h4 h3 hc hα
      hlam
  exact limsup_rejection_local_le_monotoneLpAlong (S := cmLocSet) h1 h2
    tendsto_sqrt_natCast_atTop (Eventually.of_forall hnull) hlim hconv
    (fun η hη => (hLt η hη).imp fun K hK => ⟨hK.1, hK.2⟩) hnear hκ hκr
    (Eventually.of_forall fun _ _ => (measurable_of_countable _).aemeasurable) hboot hq hcont

/-- Non-vacuity of `limsup_rejection_local_coordMonotoneLp_efron` with `κ_n = n^{1/4}`,
`α = 1 − Φ(1)` and the local path `λ = −1`. -/
theorem limsup_rejection_local_coordMonotoneLp_efron_example :
    limsup (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1) {y |
        genInv (fun x => ((unifLaw (id : (Fin n → Fin n) → _)).map fun I =>
          projDerivEst (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))
            (Real.sqrt n) (Real.sqrt (Real.sqrt n))
            (nearestPointOrSelf (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))
              (coordMonoExampleCentre + (-1 / Real.sqrt n) • coordMonoExampleDir +
                finMean y • coordMonoExampleDir))
            ((Real.sqrt n * (finMean (y ∘ I) - finMean y)) • coordMonoExampleDir)).real
              (Iic x)) (1 - (1 - (gaussianReal 0 1).real (Iic 1))) <
          Real.sqrt n * infDist (coordMonoExampleCentre +
            (-1 / Real.sqrt n) • coordMonoExampleDir + finMean y • coordMonoExampleDir)
            (coordMonotoneLp (lebesgueIcc (1 / 4)) ({0} : Set (Fin 2)))}) atTop ≤
      ENNReal.ofReal (1 - (gaussianReal 0 1).real (Iic 1)) :=
  limsup_rejection_local_coordMonotoneLp_efron one_pos (by ring) (by norm_num)
    tendsto_sqrt_sqrt_atTop tendsto_sqrt_sqrt_div_sqrt

end Vector

end EmpiricalProcess
