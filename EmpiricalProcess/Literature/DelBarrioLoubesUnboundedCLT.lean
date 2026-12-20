/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesMomentCLT
import EmpiricalProcess.Literature.DelBarrioLoubesPrimal
import EmpiricalProcess.Literature.DelBarrioLoubesDuality
import Mathlib.Analysis.Convex.Integral

/-!
# del Barrio and Loubes (2019): the CLT for `W₂²(Pₙ, Q)` with unbounded supports

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 3.2 (p. 940) states that, if `P` and `Q` satisfy (3) and have finite moments of order
`4 + δ`, the remainder `Rₙ = W₂²(Pₙ, Q) − ∫ (‖x‖² − 2φ₀(x)) dPₙ(x)` satisfies `n Var Rₙ → 0`;
Theorem 4.1 (p. 944) deduces `n Var W₂²(Pₙ, Q) → σ²(P, Q)` and
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₁‖² − 2φ₀(X₁))`. The
supports are not assumed bounded. The proof (pp. 940–942) uses the Efron–Stein inequality, a
dual sandwich for the increments `n (Rₙ − Rₙ')`, the almost sure convergence (9) of the
potentials (from Theorem 2.8, p. 935), and uniform integrability of `n² (Rₙ − Rₙ')²₊` from the
primal bound of the proof of Theorem 3.1 and the moments of order `4 + δ` (p. 941).

This file proves these statements for the transport cost itself, with everything except the
stability (9) derived:

1. **Dual representation with potentials that may be infinite.** For `Q` with unbounded support
   the optimal sample-side potential `φₙ = ψₙ*` is `+∞` off the closed convex hull of the sample,
   so the abstract framework of the library (`IsDualRep`, real potentials on the whole space)
   does not apply. Here the target-side potential `ψₙ(y) = min_j (d(xⱼ, y)² − gⱼ)` of an optimal
   semi-discrete dual vector `g` (`empiricalTargetPot`) is kept, and the sample-side potential is
   its `c`-transform `hₙ(z) = inf_{y ∈ S} (d(z, y)² − ψₙ(y))` relative to a set `S` carrying `Q`
   (`cTransformOn`), which is finite exactly on `cTransformDom S ψₙ` (in the paper's notation
   `ψₙ = ‖·‖² − 2 × (potential from `Q` to `Pₙ`)`, and for `S` the whole space `hₙ = ‖·‖² − 2φₙ`;
   for a smaller `S`, `hₙ ≥ ‖·‖² − 2φₙ` and the domain is larger). The sandwich
   `n (W₂²(Pₙ, Q) − W₂²(Pₙ', Q)) ≤ hₙ(xᵢ) − hₙ(z)` holds whenever `hₙ(z)` is finite
   (`natCast_mul_sub_update_le_cTransformOn`), by strong semi-discrete duality for the sample and
   weak duality for the modified sample. No measurable selection of potentials is needed.
2. **An abstract moment CLT for partial sandwiches.** The abstract Theorems 3.2 and 4.1 under
   moment conditions are restated with `IsDualRep` replaced by a sandwich valid only for
   replacements in a domain `dom n x`, and with the stability (9) asking that a set `K` of
   almost full probability be eventually contained in the domain
   (`tendsto_mul_variance_remainder_of_sandwich`, `tendsto_mul_variance_of_sandwich`,
   `tendstoInDistribution_sqrt_mul_sub_of_sandwich`). The probability estimate uses the
   measurable scaled remainder increments directly, so measurability of the potentials is not
   assumed either (unlike `tendsto_mul_variance_remainder_of_moment`, which assumes the
   measurability hypothesis `hθm`). `IsDualRep.sandwich` shows that the `IsDualRep` framework is
   the special case `dom = univ`; `tendsto_mul_variance_remainder_absMean_of_sandwich` applies
   the generalized theorem to the absolute empirical mean, whose remainder is not zero.
3. **The moment bound.** The primal bound of the proof of Theorem 3.2 with a near-optimal plan
   for the sample (used for all replaced coordinates at once) and Jensen's inequality for a part
   of mass `1/n` of `Q` (the paper's `(∫_{C₁'} ‖y‖ dQ)^{4+δ} ≤ n^{-(3+δ)} ∫_{C₁'} ‖y‖^{4+δ} dQ`,
   p. 941) give `n⁻¹ ∑ᵢ E (n (W₂²(Pₙⁱ, Q) − W₂²(Pₙ, Q)))₊^p ≤ C` from moments of order `2p` of
   `P` and `Q` (`avg_rpow_max_update_sub_le`, `empiricalTransportCost_moment_hyps`).

## Main declarations

* `tendsto_mul_variance_remainder_empiricalTransportCost` — **Theorem 3.2 for `W₂²(Pₙ, Q)` with
  unbounded supports**: i.i.d. observations in a pseudometric space, moments of order `2p > 4`
  of `P` and `Q`, `a₀` with `E|a₀(X₀)|^p < ∞`, and the stability condition `hstab` (for every
  `η > 0` a measurable `K` with `P(X₀ ∉ K) ≤ η` such that, almost surely, for large `n`, `K` lies
  in the domain of `hₙ` and `hₙ − a₀` is uniformly within `ε` of a constant on `K`). Then
  `n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0`.
* `tendsto_mul_variance_empiricalTransportCost`,
  `tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub` — **Theorem 4.1**:
  `n Var W₂²(Pₙ, Q) → Var a₀(X₀)` and `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, Var a₀(X₀))`
  under the same hypotheses.
* `empiricalTransportCost_eq_semiDiscreteCost` — the plan-based empirical cost is the
  semi-discrete cost with weights `1/n`.
* Non-vacuity, with unbounded observations: `tendsto_mul_variance_empiricalTransportCost_dirac`,
  `tendstoInDistribution_empiricalTransportCost_dirac` (`Q = δ_{y₀}`, `S = {y₀}`, any law with a
  moment of order `2p > 4`; every hypothesis discharged) and
  `tendstoInDistribution_empiricalTransportCost_dirac_univ` (`Q = δ₀` on `ℝ` with `S = ℝ`: the
  domain of `hₙ` contains the sample hull `[min Xⱼ, max Xⱼ]`, off which the infimum is `−∞`
  (not needed, not formalized), and `hstab` holds with `K = [−N, N]` because the sample hull
  eventually covers `K` almost surely, for laws charging every half-line), instantiated for
  i.i.d. `N(1, 1)` observations (`tendstoInDistribution_empiricalTransportCost_gaussian`,
  `tendstoInDistribution_empiricalTransportCost_gaussian_univ`). In these examples the statistic
  is the linear statistic `n⁻¹ ∑ d(Xⱼ, y₀)²`, so the remainder vanishes; they exercise the
  unbounded setting, the moment bound and (in the second) an unbounded `S`, for which the
  domain condition of `hstab` is checked, but not a nonzero remainder.
* `tendsto_mul_variance_remainder_absMean_of_sandwich` — the generalized abstract theorem
  (through `IsDualRep.sandwich`, `dom = univ`, no measurability of potentials) for the absolute
  empirical mean `|m̂ₙ|` of unbounded real observations, whose remainder is nonzero whenever
  `m̂ₙ ≠ 0` has the wrong sign.

## Deviations from the paper

* **Stability is a hypothesis.** `hstab` is the paper's (9) in uniform-on-`K` form, stated for the
  concrete potentials. It is not derived here: deriving it requires Theorem 2.8 along almost
  every sample path (almost sure `W₂` convergence of `Pₙ`, a strong law for empirical measures in
  `W₂`), the uniqueness of the optimal potential under (3), and the locally uniform convergence of
  convex potentials on the interior of the support together with the eventual inclusion of
  compact subsets of the interior in the sample hull. The uniform form is needed because the
  copy `X_{n+i}` changes with `n` (see `EmpiricalProcess.Literature.DelBarrioLoubesMomentCLT`).
  With `a₀ = ‖·‖² − 2φ₀`, `Var a₀(X₀) = σ²(P, Q)`.
* **Selection.** `hstab` is stated for the maximizer `g` of the empirical dual objective chosen
  by `Classical.epsilon`, so in general it depends on that selection. When the dual maximizer
  is unique up to an additive constant, `ψₙ` and `hₙ` are determined up to a constant, which is
  absorbed by `c n`, and `hstab` does not depend on the selection.
* **Moments.** `P` and `Q` have moments of order `2p > 4` (the paper's `4 + δ`, `δ = 2p − 4`) and
  `E|a₀(X₀)|^p < ∞` is assumed (for the transport potential `a₀ = ‖·‖² − 2φ₀` this follows from
  the moments under (3), a domination proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`). Condition (3) is used by the paper
  only for (9) and the uniqueness of `φ₀`, so it does not appear.
* **The statistic.** `empiricalTransportCost Q n x` is the infimum over transport plans
  `π₀, …, π_{n-1}` (`πᵢ(E) = 1/n`, `∑ πᵢ = Q`) of `∑ᵢ ∫ d(xᵢ, y)² dπᵢ`, which equals `W₂²(Pₙ, Q)`
  for `Q` with a finite second moment by the correspondence between such plans and couplings of
  `Pₙ` and `Q`; for a finite-dimensional real inner product space this identification is
  `quadTransportCost_empiricalMeasure` in
  `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability`. The space is any second
  countable pseudometric space (`‖x‖` is `d(x, o)`).
* **Copies.** The copy of `Xᵢ` is the coordinate `X_{n+i}` of the same i.i.d. sequence and the
  increments are averaged over `i < n`.

## Not formalized

* The derivation of `hstab` from Theorem 2.8 (see above) is not in this file; it is in
  `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability`
  (`exists_stability_empiricalTransportCost`), which also proves the identification of
  `empiricalTransportCost` with the coupling form of `W₂²(Pₙ, Q)`
  (`quadTransportCost_empiricalMeasure`) and gives examples with a nonzero remainder.
* The two-sample statement under moment conditions is in
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleMoment` (abstract form) and
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded` (for `W₂²(Pₙ, Qₘ)`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

/-! ### The abstract moment CLT with a partial dual sandwich -/

section Partial

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a₀ : 𝒳 → ℝ}

/-- The scaled remainder increment `n (Rₙ(x) − Rₙ(xⁱ))`, where `xⁱ` is `x` with `xᵢ` replaced
by `x_{n+i}` (the copy of `xᵢ` used in the Efron–Stein inequality). -/
noncomputable def remainderIncr (T : ℕ → (ℕ → 𝒳) → ℝ) (a₀ : 𝒳 → ℝ) (n i : ℕ)
    (x : ℕ → 𝒳) : ℝ :=
  (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i (x (n + i))))

theorem measurable_remainderIncr (hTm : ∀ n, Measurable (T n)) (ha₀m : Measurable a₀)
    (n i : ℕ) : Measurable (remainderIncr T a₀ n i) :=
  measurable_const.mul ((measurable_remainder hTm ha₀m n).sub
    ((measurable_remainder hTm ha₀m n).comp (measurable_update_copy n i)))

/-- **Theorem 3.2 under moment conditions, core form**: the conclusion `n Var Rₙ → 0` from the
Efron–Stein inequality, the moment bound `hmom` and the convergence in probability `hprob` of
the scaled remainder increments, averaged over the replaced coordinate. No dual representation
and no measurability of potentials is involved. -/
theorem tendsto_mul_variance_remainder_of_tendsto_measureReal (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTm : ∀ n, Measurable (T n)) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hprob : ∀ ε > 0, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      μ.real {ω | ε < remainderIncr T a₀ n i (fun j => X j ω)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hp2 : 2 ≤ p := hp.le
  have hp0 : 0 ≤ p := by linarith
  have ha₀2 : Integrable (fun ω => a₀ (X 0 ω) ^ 2) μ :=
    integrable_sq_of_integrable_abs_rpow (ha₀m.comp (hXm 0)).aestronglyMeasurable hp2 ha₀p
  set ca := ∫ ω, |a₀ (X 0 ω)| ^ p ∂μ with hca
  have hgam : Measurable fun y => |a₀ y| ^ p := (continuous_abs.measurable.comp ha₀m).pow_const p
  have hak : ∀ k, Integrable (fun ω => |a₀ (X k ω)| ^ p) μ ∧
      ∫ ω, |a₀ (X k ω)| ^ p ∂μ = ca := fun k =>
    ⟨((hident k).comp hgam).symm.integrable_snd ha₀p, ((hident k).comp hgam).integral_eq⟩
  have hcopy : ∀ n, ∀ i < n, μ.map (X (n + i)) = μ.map (X i) := fun n i _ =>
    (hident (n + i)).map_eq.trans (hident i).map_eq.symm
  set V : ℕ → ℕ → Ω → ℝ := fun n i ω => remainderIncr T a₀ n i (fun j => X j ω) with hV
  set Y : ℕ → ℕ → Ω → ℝ := fun n i ω => max (V n i ω) 0 with hY
  set A : ℕ → ℕ → Ω → ℝ := fun n i ω => max ((n : ℝ) * (T n (fun j => X j ω) -
    T n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0 with hA
  have hY0 : ∀ n i ω, 0 ≤ Y n i ω := fun n i ω => le_max_right _ _
  have hA0 : ∀ n i ω, 0 ≤ A n i ω := fun n i ω => le_max_right _ _
  have hVm : ∀ n i, Measurable (V n i) := fun n i =>
    (measurable_remainderIncr hTm ha₀m n i).comp hsample
  have hYm : ∀ n i, Measurable (Y n i) := fun n i => (hVm n i).max measurable_const
  have hYA : ∀ n, ∀ i < n, ∀ ω, Y n i ω ≤ A n i ω + |a₀ (X i ω)| + |a₀ (X (n + i) ω)| := by
    intro n i hi ω
    have he := natCast_mul_remainder_sub_update (T := T) a₀ hi (fun j => X j ω) (X (n + i) ω)
    refine max_le ?_ (by positivity)
    simp only [hV, remainderIncr]
    rw [he]
    have h1 := le_max_left ((n : ℝ) * (T n (fun j => X j ω) -
      T n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0
    have h2 := neg_abs_le (a₀ (X i ω))
    have h3 := le_abs_self (a₀ (X (n + i) ω))
    simp only [hA]
    linarith
  -- the `p`-th moments of `A` by the exchange of `Xᵢ` and its copy
  have hgm : ∀ n : ℕ, Measurable fun t : ℝ => max ((n : ℝ) * t) 0 ^ p := fun n =>
    ((measurable_const.mul measurable_id).max measurable_const).pow_const p
  have hAp : ∀ n, ∀ i < n, Integrable (fun ω => A n i ω ^ p) μ ∧
      ∫ ω, A n i ω ^ p ∂μ = ∫ ω, max ((n : ℝ) * (T n (Function.update (fun j => X j ω) i
        (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p ∂μ := fun n i hi =>
    ⟨integrable_comp_sub_update_comm hXm hX hi (hcopy n i hi) (hTm n) (hTd n) (hgm n)
      (hmomi n i hi),
      integral_comp_sub_update_comm hXm hX hi (hcopy n i hi) (hTm n) (hTd n) (hgm n)⟩
  have hYp : ∀ n, ∀ i < n, Integrable (fun ω => Y n i ω ^ p) μ ∧
      ∫ ω, Y n i ω ^ p ∂μ ≤ 3 ^ p * (∫ ω, A n i ω ^ p ∂μ + 2 * ca) := by
    intro n i hi
    have hb : ∀ ω, Y n i ω ^ p ≤ 3 ^ p * (A n i ω ^ p + |a₀ (X i ω)| ^ p +
        |a₀ (X (n + i) ω)| ^ p) := fun ω =>
      rpow_le_three_rpow_mul_add (hY0 n i ω) (hA0 n i ω) (abs_nonneg _) (abs_nonneg _)
        (hYA n i hi ω) hp0
    have hi3 : Integrable (fun ω => 3 ^ p * (A n i ω ^ p + |a₀ (X i ω)| ^ p +
        |a₀ (X (n + i) ω)| ^ p)) μ :=
      ((((hAp n i hi).1.add (hak i).1).add (hak (n + i)).1)).const_mul _
    have hint : Integrable (fun ω => Y n i ω ^ p) μ :=
      hi3.mono' ((hYm n i).pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY0 n i ω) _)]
        exact hb ω)
    refine ⟨hint, (integral_mono hint hi3 hb).trans (le_of_eq ?_)⟩
    have i1 : Integrable (fun ω => A n i ω ^ p + |a₀ (X i ω)| ^ p) μ :=
      (hAp n i hi).1.add (hak i).1
    rw [integral_const_mul, integral_add i1 (hak (n + i)).1,
      integral_add (hAp n i hi).1 (hak i).1, (hak i).2, (hak (n + i)).2]
    ring
  -- the key bound
  set Cp := 3 ^ p * (Cm + 2 * ca) with hCp
  have hkey : ∀ n : ℕ, 0 < n → ∀ ε > 0, ∀ M > 0,
      (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
        ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ ≤
      ε ^ 2 + M ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < V n i ω}) +
        Cp / M ^ (p - 2) := by
    intro n hn ε hε M hM
    have hM' : 0 < M ^ (p - 2) := Real.rpow_pos_of_pos hM _
    have h1 := mul_integral_sq_remainder_le hXm hX hident hTm hTd hT2 ha₀m ha₀2 n
    have h2 : ∀ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ ≤ ε ^ 2 + M ^ 2 * μ.real {ω | ε < V n i ω} +
        3 ^ p * (∫ ω, A n i ω ^ p ∂μ + 2 * ca) / M ^ (p - 2) := by
      intro i hi
      have hi' := mem_range.1 hi
      refine (integral_sq_le_add_measureReal_add (hYm n i) (hY0 n i) ε hM hp2
        (hYp n i hi').1).trans ?_
      have m0 : μ.real {ω | ε < Y n i ω} ≤ μ.real {ω | ε < V n i ω} :=
        measureReal_mono (fun ω hω => (lt_max_iff.1 hω).resolve_right (not_lt.2 hε.le))
          (measure_ne_top _ _)
      have m1 := mul_le_mul_of_nonneg_left m0 (sq_nonneg M)
      have m2 := div_le_div_of_nonneg_right (hYp n i hi').2 hM'.le
      linarith
    have h3 : (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, A n i ω ^ p ∂μ ≤ Cm := by
      refine le_of_eq_of_le ?_ (hmom n)
      congr 1
      exact sum_congr rfl fun i hi => (hAp n i (mem_range.1 hi)).2
    have h1' : (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
        ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ ≤
        (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ := h1
    calc _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ := h1'
      _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (ε ^ 2 + M ^ 2 * μ.real {ω | ε < V n i ω} +
          3 ^ p * (∫ ω, A n i ω ^ p ∂μ + 2 * ca) / M ^ (p - 2)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum h2) (by positivity)
      _ = ε ^ 2 + M ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < V n i ω}) +
          3 ^ p * ((n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, A n i ω ^ p ∂μ + 2 * ca) /
            M ^ (p - 2) := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
            ← mul_sum, ← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_range,
            nsmul_eq_mul]
          field_simp
      _ ≤ _ := by
          have h4 : 3 ^ p * ((n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, A n i ω ^ p ∂μ + 2 * ca) ≤ Cp :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have := div_le_div_of_nonneg_right h4 hM'.le
          linarith
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ := fun n =>
    mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω => sq_nonneg _)
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n => hl.trans_le (hnn n),
    fun δ hδ => ?_⟩
  set ε := min 1 (δ / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε2 : ε ^ 2 ≤ δ / 4 :=
    (pow_le_of_le_one hε0.le (min_le_left _ _) two_ne_zero).trans (min_le_right _ _)
  have hlimM : Tendsto (fun M : ℝ => Cp / M ^ (p - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith))
  obtain ⟨M, hM1, hM0⟩ := ((hlimM.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).and
    (eventually_gt_atTop 0)).exists
  have hP := (hprob ε hε0).const_mul (M ^ 2)
  rw [mul_zero] at hP
  filter_upwards [(tendsto_order.1 hP).2 (δ / 4) (by positivity), eventually_gt_atTop 0]
    with n hn hn0
  have := hkey n hn0 ε hε0 M hM0
  linarith

/-- **The partial dual sandwich gives convergence in probability of the increments.** Let
`D n x : 𝒳 → ℝ` and `dom n x ⊆ 𝒳` be such that replacing `xᵢ` by any `z ∈ dom n x` changes the
scaled remainder by at most `D n x (xᵢ) − D n x z` (`hsand`), and suppose (`hstab`) that for
every `η > 0` there is a measurable `K` with `P(X₀ ∉ K) ≤ η` such that, almost surely, `K` is
eventually contained in `dom n X` and `D n X` converges uniformly on `K` up to constants. Then
the averaged probabilities `n⁻¹ ∑_{i<n} P(n (Rₙ(X) − Rₙ(Xⁱ)) > ε)` tend to `0`. -/
theorem tendsto_avg_measureReal_remainderIncr_lt (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hTm : ∀ n, Measurable (T n))
    (ha₀m : Measurable a₀) {D : ℕ → (ℕ → 𝒳) → 𝒳 → ℝ} {dom : ℕ → (ℕ → 𝒳) → Set 𝒳}
    (hsand : ∀ n i (x : ℕ → 𝒳) (z : 𝒳), i < n → z ∈ dom n x →
      (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
        D n x (x i) - D n x z)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ dom n (fun j => X j ω) ∧ |D n (fun j => X j ω) y - c n| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      μ.real {ω | ε < remainderIncr T a₀ n i (fun j => X j ω)}) atTop (𝓝 0) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  set V : ℕ → ℕ → Ω → ℝ := fun n i ω => remainderIncr T a₀ n i (fun j => X j ω) with hV
  have hVm : ∀ n i, Measurable (V n i) := fun n i =>
    (measurable_remainderIncr hTm ha₀m n i).comp hsample
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < V n i ω} :=
    fun n => mul_nonneg (by positivity) (sum_nonneg fun i _ => measureReal_nonneg)
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n => hl.trans_le (hnn n),
    fun δ hδ => ?_⟩
  obtain ⟨K, hK, hKη, hae⟩ := hstab (δ / 4) (by positivity)
  set B : ℕ → ℕ → Set Ω := fun n i =>
    {ω | X i ω ∈ K} ∩ {ω | X (n + i) ω ∈ K} ∩ {ω | ε < V n i ω} with hB
  have hBm : ∀ n i, MeasurableSet (B n i) := fun n i =>
    ((hXm i hK).inter (hXm (n + i) hK)).inter (measurableSet_lt measurable_const (hVm n i))
  set g : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, (B n i).indicator 1 ω with hg
  have hgm : ∀ n, Measurable (g n) := fun n => measurable_const.mul
    (Finset.measurable_sum (range n) fun i _ => measurable_one.indicator (hBm n i))
  have hind01 : ∀ n i ω, 0 ≤ (B n i).indicator (1 : Ω → ℝ) ω ∧
      (B n i).indicator (1 : Ω → ℝ) ω ≤ 1 := by
    intro n i ω
    by_cases h : ω ∈ B n i <;> simp [Set.indicator, h]
  have hg1 : ∀ n ω, ‖g n ω‖ ≤ 1 := by
    intro n ω
    have h0 : 0 ≤ ∑ i ∈ range n, (B n i).indicator (1 : Ω → ℝ) ω :=
      sum_nonneg fun i _ => (hind01 n i ω).1
    have h1 : ∑ i ∈ range n, (B n i).indicator (1 : Ω → ℝ) ω ≤ n := by
      calc _ ≤ ∑ _i ∈ range n, (1 : ℝ) := sum_le_sum fun i _ => (hind01 n i ω).2
        _ = n := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) h0)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [inv_mul_le_iff₀ hn']
      linarith
  have hglim : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω ⟨c, hc⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc (ε / 3) (by positivity)] with n hn
    have : ∀ i ∈ range n, (B n i).indicator (1 : Ω → ℝ) ω = 0 := by
      intro i hi
      refine Set.indicator_of_notMem (fun hω => ?_) _
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      obtain ⟨-, e1⟩ := hn _ h1
      obtain ⟨hdom, e2⟩ := hn _ h2
      have hs := hsand n i (fun j => X j ω) (X (n + i) ω) (mem_range.1 hi) hdom
      have e1 := abs_le.1 e1
      have e2 := abs_le.1 e2
      simp only [Set.mem_ofPred_eq, hV, remainderIncr] at h3
      linarith [e1.1, e1.2, e2.1, e2.2]
    show (0 : ℝ) = g n ω
    simp only [hg, sum_eq_zero this, mul_zero]
  have hint : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hgm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hg1 n)) hglim
    simpa using this
  have hgint : ∀ n, ∫ ω, g n ω ∂μ = (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real (B n i) := by
    intro n
    simp only [hg]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact sum_congr rfl fun i _ => integral_indicator_one (hBm n i)
    · intro i _
      exact (integrable_const (1 : ℝ)).indicator (hBm n i)
  have hX0 : ∀ k, μ.real {ω | X k ω ∉ K} = μ.real {ω | X 0 ω ∉ K} := by
    intro k
    have := (hident k).measure_mem_eq hK.compl
    simp only [measureReal_def]
    exact congrArg ENNReal.toReal this
  have hle : ∀ n i, μ.real {ω | ε < V n i ω} ≤ δ / 4 + δ / 4 + μ.real (B n i) := by
    intro n i
    have hsub : {ω | ε < V n i ω} ⊆
        ({ω | X i ω ∉ K} ∪ {ω | X (n + i) ω ∉ K}) ∪ B n i := by
      intro ω hω
      by_cases h1 : X i ω ∈ K
      · by_cases h2 : X (n + i) ω ∈ K
        · exact Or.inr ⟨⟨h1, h2⟩, hω⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    calc μ.real {ω | ε < V n i ω}
        ≤ μ.real (({ω | X i ω ∉ K} ∪ {ω | X (n + i) ω ∉ K}) ∪ B n i) :=
          measureReal_mono hsub
      _ ≤ μ.real ({ω | X i ω ∉ K} ∪ {ω | X (n + i) ω ∉ K}) + μ.real (B n i) :=
          measureReal_union_le _ _
      _ ≤ μ.real {ω | X i ω ∉ K} + μ.real {ω | X (n + i) ω ∉ K} + μ.real (B n i) := by
          gcongr
          exact measureReal_union_le _ _
      _ ≤ _ := by rw [hX0 i, hX0 (n + i)]; linarith
  filter_upwards [(tendsto_order.1 hint).2 (δ / 4) (by positivity)] with n hn
  have hn1 : (n : ℝ)⁻¹ * ∑ _i ∈ range n, (δ / 4 + δ / 4) ≤ δ / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [CharP.cast_eq_zero, inv_zero, mul_zero, zero_mul]
      positivity
    · rw [inv_mul_cancel₀ (by exact_mod_cast hn0.ne')]
      linarith
  calc (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < V n i ω}
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (δ / 4 + δ / 4 + μ.real (B n i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle n i) (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ _i ∈ range n, (δ / 4 + δ / 4) + ∫ ω, g n ω ∂μ := by
        rw [hgint, sum_add_distrib, mul_add]
    _ < δ := by linarith

end Partial

/-! ### Theorems 3.2 and 4.1 with a partial dual sandwich -/

section PartialCLT

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a₀ : 𝒳 → ℝ}
  {D : ℕ → (ℕ → 𝒳) → 𝒳 → ℝ} {dom : ℕ → (ℕ → 𝒳) → Set 𝒳}

omit [MeasurableSpace 𝒳] in
/-- A dual representation (`IsDualRep`) gives the partial dual sandwich with `dom = univ` and
`D n x = pdiff a a₀ (θ̂ₙ(x))`, so the theorems of this section generalize those of the
abstract moment framework. -/
theorem IsDualRep.sandwich {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}
    (hrep : IsDualRep T a b θhat) (a₀ : 𝒳 → ℝ) (n i : ℕ) (x : ℕ → 𝒳) (z : 𝒳) (hi : i < n) :
    (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
      pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z :=
  natCast_mul_remainder_sub_update_le hrep a₀ hi x z

/-- **Theorem 3.2** (p. 940) **under moment conditions, with a partial dual sandwich**:
`n Var Rₙ → 0` under the moment hypotheses of the abstract framework, the sandwich `hsand`
valid for replacements `z ∈ dom n x`, and the stability `hstab` (on a set `K` of almost full
probability, `K ⊆ dom n X` eventually and `D n X` converges uniformly up to constants). No
measurability of the potentials is assumed. -/
theorem tendsto_mul_variance_remainder_of_sandwich (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTm : ∀ n, Measurable (T n)) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hsand : ∀ n i (x : ℕ → 𝒳) (z : 𝒳), i < n → z ∈ dom n x →
      (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
        D n x (x i) - D n x z)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ dom n (fun j => X j ω) ∧ |D n (fun j => X j ω) y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) :=
  tendsto_mul_variance_remainder_of_tendsto_measureReal hXm hX hident hTm hTd hT2 ha₀m hp ha₀p
    hmomi hmom fun _ hε =>
      tendsto_avg_measureReal_remainderIncr_lt hXm hident hTm ha₀m hsand hstab hε

/-- **Theorem 4.1** (p. 944), **variance limit**, with a partial dual sandwich:
`n Var Tₙ → Var a₀(X₀)` under the hypotheses of `tendsto_mul_variance_remainder_of_sandwich`. -/
theorem tendsto_mul_variance_of_sandwich (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTm : ∀ n, Measurable (T n)) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hsand : ∀ n i (x : ℕ → 𝒳) (z : 𝒳), i < n → z ∈ dom n x →
      (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
        D n x (x i) - D n x z)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ dom n (fun j => X j ω) ∧ |D n (fun j => X j ω) y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have ha₀2 := integrable_sq_of_integrable_abs_rpow (ha₀m.comp (hXm 0)).aestronglyMeasurable
    hp.le ha₀p
  exact tendsto_mul_variance_of_remainder hX hident
    (fun n => memLp_two_of_integrable_sq ((hTm n).comp hsample).aestronglyMeasurable (hT2 n))
    ha₀m (memLp_two_of_integrable_sq (ha₀m.comp (hXm 0)).aestronglyMeasurable ha₀2)
    (tendsto_mul_variance_remainder_of_sandwich hXm hX hident hTm hTd hT2 ha₀m hp ha₀p hmomi
      hmom hsand hstab)

/-- **Theorem 4.1** (p. 944), **CLT**, with a partial dual sandwich:
`√n (Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))` under the hypotheses of
`tendsto_mul_variance_remainder_of_sandwich`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_sandwich (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTm : ∀ n, Measurable (T n)) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hsand : ∀ n i (x : ℕ → 𝒳) (z : 𝒳), i < n → z ∈ dom n x →
      (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
        D n x (x i) - D n x z)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ dom n (fun j => X j ω) ∧ |D n (fun j => X j ω) y - c n| ≤ ε)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have ha₀2 := integrable_sq_of_integrable_abs_rpow (ha₀m.comp (hXm 0)).aestronglyMeasurable
    hp.le ha₀p
  exact tendstoInDistribution_sqrt_mul_sub_of_remainder hXm hX hident hTm
    (fun n => memLp_two_of_integrable_sq ((hTm n).comp hsample).aestronglyMeasurable (hT2 n))
    ha₀m (memLp_two_of_integrable_sq (ha₀m.comp (hXm 0)).aestronglyMeasurable ha₀2)
    (tendsto_mul_variance_remainder_of_sandwich hXm hX hident hTm hTd hT2 ha₀m hp ha₀p hmomi
      hmom hsand hstab) hY

end PartialCLT

/-! ### The empirical transport cost as a semi-discrete transport cost -/

section Transport

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The quadratic costs `c j y = d(xⱼ, y)²` of the first `n` atoms of the sample. -/
def sampleCost (n : ℕ) (x : ℕ → E) : Fin n → E → ℝ := fun j y => dist (x j) y ^ 2

theorem measurable_sampleCost (n : ℕ) (x : ℕ → E) (j : Fin n) :
    Measurable (sampleCost n x j) :=
  (continuous_const.dist continuous_id).measurable.pow_const 2

theorem integrable_sampleCost {Q : Measure E} [IsFiniteMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) (n : ℕ) (x : ℕ → E) (j : Fin n) :
    Integrable (sampleCost n x j) Q :=
  integrable_dist_sq hQ2 (x j)

omit [OpensMeasurableSpace E] in
private theorem sum_inv_natCast_fin {n : ℕ} (hn : 0 < n) : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast hn.ne')]

/-- The plan-based empirical transport cost is the semi-discrete transport cost with weights
`1/n` and costs `d(xⱼ, ·)²`. -/
theorem empiricalTransportCost_eq_semiDiscreteCost {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} [NeZero n] (x : ℕ → E) :
    empiricalTransportCost Q n x =
      semiDiscreteCost Q (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : ∀ _j : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => by positivity
  have hcm := measurable_sampleCost n x
  have hci := integrable_sampleCost hQ2 n x
  have hmass : ENNReal.ofReal (n : ℝ)⁻¹ = (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
  have hto : ∀ π : ℕ → Measure E, IsTransportPlan Q n π →
      IsSemiDiscretePlan Q (fun _ : Fin n => (n : ℝ)⁻¹) (fun j => π j) := fun π hπ =>
    { mass := fun j => by rw [hπ.mass j j.2, hmass]
      sum := by rw [Fin.sum_univ_eq_sum_range (fun i => π i) n]; exact hπ.sum }
  have hof : ∀ σ : Fin n → Measure E, IsSemiDiscretePlan Q (fun _ : Fin n => (n : ℝ)⁻¹) σ →
      IsTransportPlan Q n (fun i => if h : i < n then σ ⟨i, h⟩ else 0) := fun σ hσ =>
    { mass := fun i hi => by simp only [hi, dite_true]; rw [hσ.mass, hmass]
      sum := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then σ ⟨i, h⟩ else 0) n]
        simpa using hσ.sum }
  have hcost : ∀ π : ℕ → Measure E, planCost π n x =
      semiDiscretePlanCost (sampleCost n x) (fun j => π j) := fun π => by
    rw [planCost, semiDiscretePlanCost, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hcost' : ∀ σ : Fin n → Measure E,
      planCost (fun i => if h : i < n then σ ⟨i, h⟩ else 0) n x =
        semiDiscretePlanCost (sampleCost n x) σ := fun σ => by
    rw [hcost]
    simp
  have := nonempty_transportPlan Q hn
  have : Nonempty {σ : Fin n → Measure E //
      IsSemiDiscretePlan Q (fun _ : Fin n => (n : ℝ)⁻¹) σ} :=
    ⟨⟨_, isSemiDiscretePlan_smul hp (sum_inv_natCast_fin hn)⟩⟩
  refine le_antisymm (le_ciInf fun σ => ?_) (le_ciInf fun π => ?_)
  · exact (empiricalTransportCost_le_planCost (hof σ.1 σ.2) x).trans_eq (hcost' σ.1)
  · exact (semiDiscreteCost_le_planCost hcm hci hp (hto π.1 π.2)).trans_eq (hcost π.1).symm

/-! ### The dual sandwich with conjugate potentials that may be infinite -/

open Classical in
/-- A maximizer of the empirical dual objective
`g ↦ n⁻¹ ∑_{j<n} gⱼ + ∫ min_j (d(xⱼ, y)² − gⱼ) dQ(y)` (chosen by `Classical.epsilon`; `0` for
`n = 0`). -/
noncomputable def empiricalDualWeights (Q : Measure E) (n : ℕ) (x : ℕ → E) : Fin n → ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    Classical.epsilon fun g =>
      IsMaxOn (semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q) Set.univ g

open Classical in
/-- The optimal target-side potential of `W₂²(Pₙ, Q)`, `ψₙ(y) = min_j (d(xⱼ, y)² − gⱼ)` for the
selected maximizer `g` (`0` for `n = 0`). In the paper's notation `ψₙ = ‖y‖² − 2 × (the
optimal potential from `Q` to `Pₙ`)`. Its `c`-transform relative to the whole space is
`‖·‖² − 2φₙ` with `φₙ` the conjugate sample-side potential; relative to a smaller `S` it is at
least that, with a larger domain. -/
noncomputable def empiricalTargetPot (Q : Measure E) (n : ℕ) (x : ℕ → E) : E → ℝ :=
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    cMin (sampleCost n x) (empiricalDualWeights Q n x)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The `c`-transform `z ↦ inf_{y ∈ S} (d(z, y)² − ψ(y))` of a target potential `ψ` relative to a
set `S` (a junk value where the infimum is `−∞`, see `cTransformDom`). -/
noncomputable def cTransformOn (S : Set E) (ψ : E → ℝ) (z : E) : ℝ :=
  ⨅ y : S, (dist z y ^ 2 - ψ y)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The points where the `c`-transform relative to `S` is finite (for `S` unbounded this is in
general a proper subset, e.g. the convex hull of the sample for the quadratic cost on `ℝᵈ`). -/
def cTransformDom (S : Set E) (ψ : E → ℝ) : Set E :=
  {z | BddBelow (Set.range fun y : S => dist z y ^ 2 - ψ y)}

omit [OpensMeasurableSpace E] in
theorem empiricalTargetPot_eq (Q : Measure E) {n : ℕ} [NeZero n] (x : ℕ → E) :
    empiricalTargetPot Q n x = cMin (sampleCost n x) (empiricalDualWeights Q n x) := by
  simp [empiricalTargetPot, NeZero.ne n]

theorem isMaxOn_empiricalDualWeights {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {n : ℕ} [NeZero n] (x : ℕ → E) :
    IsMaxOn (semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q) Set.univ
      (empiricalDualWeights Q n x) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨g, hg, -⟩ := semiDiscreteCost_eq_max_of_pos (measurable_sampleCost n x)
    (integrable_sampleCost hQ2 n x) (fun _ => by positivity) (sum_inv_natCast_fin hn)
  simp only [empiricalDualWeights, NeZero.ne n, ↓reduceDIte]
  exact Classical.epsilon_spec ⟨g, hg⟩

/-- **The dual sandwich of the proof of Theorem 3.2** (pp. 940–941) with possibly infinite
sample-side potentials: replacing `xᵢ` by any `z` at which the `c`-transform `h` of the optimal
target potential `ψₙ` (relative to a set `S` carrying `Q`) is finite changes the cost by at most
`n (W₂²(Pₙ, Q) − W₂²(Pₙ', Q)) ≤ h(xᵢ) − h(z)`. -/
theorem natCast_mul_sub_update_le_cTransformOn {Q : Measure E} [IsProbabilityMeasure Q] {o : E}
    (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {S : Set E} (hS : Q Sᶜ = 0) {n i : ℕ}
    (hi : i < n) (x : ℕ → E) {z : E} (hz : z ∈ cTransformDom S (empiricalTargetPot Q n x)) :
    (n : ℝ) * (empiricalTransportCost Q n x - empiricalTransportCost Q n (Function.update x i z))
      ≤ cTransformOn S (empiricalTargetPot Q n x) (x i) -
        cTransformOn S (empiricalTargetPot Q n x) z := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hSne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at h
    rw [h, Set.compl_empty, measure_univ] at hS
    exact one_ne_zero hS
  set x' := Function.update x i z with hx'
  set g := empiricalDualWeights Q n x with hg
  set ψ := empiricalTargetPot Q n x with hψdef
  have hψ : ψ = cMin (sampleCost n x) g := empiricalTargetPot_eq Q x
  set h := cTransformOn S ψ with hh
  set k : Fin n := ⟨i, hi⟩ with hk
  set g' := Function.update g k (h z) with hg'
  have hp : ∀ _j : Fin n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ => by positivity
  have hpos : ∀ _j : Fin n, (0 : ℝ) < (n : ℝ)⁻¹ := fun _ => by positivity
  have hp1 := sum_inv_natCast_fin (show 0 < n by omega)
  have hT : empiricalTransportCost Q n x =
      semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q g :=
    (empiricalTransportCost_eq_semiDiscreteCost hQ2 x).trans
      (semiDiscreteCost_eq_semiDiscreteDual (measurable_sampleCost n x)
        (integrable_sampleCost hQ2 n x) hpos hp1 (isMaxOn_empiricalDualWeights hQ2 x))
  have hT' : semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x') Q g' ≤
      empiricalTransportCost Q n x' :=
    (semiDiscreteDual_le_semiDiscreteCost (measurable_sampleCost n x')
      (integrable_sampleCost hQ2 n x') hp hp1 g').trans_eq
      (empiricalTransportCost_eq_semiDiscreteCost hQ2 x').symm
  -- the new target potential dominates `ψ` on `S`
  have hmin : ∀ y ∈ S, ψ y ≤ cMin (sampleCost n x') g' y := by
    intro y hy
    refine le_cMin_iff.2 fun j => ?_
    by_cases hj : j = k
    · subst hj
      have h1 : h z ≤ dist z y ^ 2 - ψ y := ciInf_le hz ⟨y, hy⟩
      simp only [hg', Function.update_self, sampleCost, hx', hk, Function.update_self]
      linarith
    · have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
      have h1 := cMin_le (sampleCost n x) g y j
      simp only [hg', Function.update_of_ne hj, sampleCost, hx', Function.update_of_ne hji]
      rw [hψ]
      exact h1
  have hae : ∀ᵐ y ∂Q, y ∈ S := by
    rw [ae_iff]
    exact hS
  have hint : ∫ y, ψ y ∂Q ≤ ∫ y, cMin (sampleCost n x') g' y ∂Q := by
    refine integral_mono_ae ?_ (integrable_cMin (measurable_sampleCost n x')
      (integrable_sampleCost hQ2 n x') g') (hae.mono hmin)
    rw [hψ]
    exact integrable_cMin (measurable_sampleCost n x) (integrable_sampleCost hQ2 n x) g
  have hsum : ∑ j, (n : ℝ)⁻¹ * g' j = ∑ j, (n : ℝ)⁻¹ * g j + (n : ℝ)⁻¹ * (h z - g k) := by
    rw [← mul_sum, ← mul_sum, ← mul_add]
    congr 1
    rw [hg', sum_update_of_mem (mem_univ k), sdiff_singleton_eq_erase,
      ← add_sum_erase univ g (mem_univ k)]
    ring
  have hgk : g k ≤ h (x i) := by
    refine le_ciInf fun y => ?_
    have h1 := cMin_le (sampleCost n x) g y k
    rw [← hψ] at h1
    simp only [sampleCost, hk] at h1
    linarith
  have hD : semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x) Q g +
      (n : ℝ)⁻¹ * (h z - g k) ≤
      semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) (sampleCost n x') Q g' := by
    simp only [semiDiscreteDual]
    rw [hsum, ← hψ]
    linarith
  have key : empiricalTransportCost Q n x - empiricalTransportCost Q n x' ≤
      (n : ℝ)⁻¹ * (g k - h z) := by
    rw [hT]
    have : (n : ℝ)⁻¹ * (g k - h z) = -((n : ℝ)⁻¹ * (h z - g k)) := by ring
    linarith
  calc (n : ℝ) * (empiricalTransportCost Q n x - empiricalTransportCost Q n x')
      ≤ (n : ℝ) * ((n : ℝ)⁻¹ * (g k - h z)) := mul_le_mul_of_nonneg_left key hn.le
    _ = g k - h z := by field_simp
    _ ≤ h (x i) - h z := by linarith

end Transport


/-! ### The moment bound from the primal sandwich -/

section Moment

/-- `f^r ≤ 1 + f^q` for `0 ≤ r ≤ q`: a finite `q`-th moment gives a finite `r`-th moment. -/
private theorem integrable_rpow_of_rpow_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hfm : AEStronglyMeasurable f ν) (hf0 : ∀ y, 0 ≤ f y)
    {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hq : Integrable (fun y => f y ^ q) ν) :
    Integrable (fun y => f y ^ r) ν := by
  refine ((integrable_const 1).add hq).mono' (hfm.aemeasurable.pow_const r).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hf0 y) r)]
  show f y ^ r ≤ 1 + f y ^ q
  rcases le_total (f y) 1 with h | h
  · linarith [Real.rpow_le_one (hf0 y) h hr, Real.rpow_nonneg (hf0 y) q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h hrq]

/-- **Jensen's inequality for a part of mass `1/n`**: `(n ∫ f dν)^q ≤ n ∫ f^q dν` for
`ν(univ) = 1/n`, `f ≥ 0` and `q ≥ 1` (p. 941: `(∫_{C₁'} ‖y‖ dQ)^{4+δ} ≤ n^{-(3+δ)}
∫_{C₁'} ‖y‖^{4+δ} dQ`). -/
private theorem rpow_natCast_mul_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {n : ℕ} (hn : 0 < n) (hν : ν Set.univ = (n : ℝ≥0∞)⁻¹) {f : α → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hfi : Integrable f ν) {q : ℝ} (hq : 1 ≤ q)
    (hfq : Integrable (fun y => f y ^ q) ν) :
    ((n : ℝ) * ∫ y, f y ∂ν) ^ q ≤ (n : ℝ) * ∫ y, f y ^ q ∂ν := by
  set ν' := (n : ℝ≥0∞) • ν with hν'
  have : IsProbabilityMeasure ν' := ⟨by
    rw [hν', Measure.smul_apply, hν, smul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]⟩
  have hj := (convexOn_rpow hq).map_integral_le (μ := ν') (f := f)
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (Eventually.of_forall fun y => (hf0 y : f y ∈ Set.Ici 0))
    (hfi.smul_measure (ENNReal.natCast_ne_top n)) (hfq.smul_measure (ENNReal.natCast_ne_top n))
  simpa [hν', integral_smul_measure] using hj

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem integrable_dist_sq_of_rpow {Q : Measure E} [IsFiniteMeasure Q] {o : E} {q : ℝ}
    (hq : 2 ≤ q) (hQq : Integrable (fun y => dist y o ^ q) Q) :
    Integrable (fun y => dist y o ^ 2) Q := by
  have hm : Measurable fun y : E => dist y o := (continuous_id.dist continuous_const).measurable
  have := integrable_rpow_of_rpow_le hm.aestronglyMeasurable (fun _ => dist_nonneg)
    (by norm_num : (0 : ℝ) ≤ 2) hq hQq
  simpa only [Real.rpow_two] using this

/-- **The primal bound of the proof of Theorem 3.2** (pp. 941–942), deterministic form: with
`Zᵢ` the cost after replacing `xᵢ` by `x_{n+i}`,
`n⁻¹ ∑_{i<n} (n (Zᵢ − Z))₊^p ≤ 3^p (2^p 3^{2p} n⁻¹ ∑_{i<n} (d(x_{n+i}, o)^{2p} + d(xᵢ, o)^{2p})
+ ∫ d(y, o)^{2p} dQ + 1)`. A near-optimal plan for `x` is used for all `i` at once, so no
measurable selection of plans is needed. -/
theorem avg_rpow_max_update_sub_le {Q : Measure E} [IsProbabilityMeasure Q] {o : E} {p : ℝ}
    (hp : 1 ≤ p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q) {n : ℕ} (hn : 0 < n)
    (x : ℕ → E) :
    (n : ℝ)⁻¹ * ∑ i ∈ range n, max ((n : ℝ) * (empiricalTransportCost Q n
      (Function.update x i (x (n + i))) - empiricalTransportCost Q n x)) 0 ^ p ≤
    3 ^ p * (2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
      (dist (x (n + i)) o ^ (2 * p) + dist (x i) o ^ (2 * p))) +
      ∫ y, dist y o ^ (2 * p) ∂Q + 1) := by
  have hQ2 : Integrable (fun y => dist y o ^ 2) Q := integrable_dist_sq_of_rpow (by linarith) hQq
  have hQ1 : Integrable (fun y => dist y o) Q := integrable_dist_of_sq hQ2
  have := nonempty_transportPlan Q hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : 0 ≤ p := by linarith
  have h2p : (0 : ℝ) < 2 * p := by linarith
  set ε : ℝ := ((n : ℝ) ^ 2)⁻¹ with hε
  obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    (empiricalTransportCost Q n x) (show 0 < ε by positivity))
  set T := empiricalTransportCost Q n with hT
  set s : ℕ → ℝ := fun i => ∫ y, dist y o ∂(π i) with hs
  set I : ℕ → ℝ := fun i => ∫ y, dist y o ^ (2 * p) ∂(π i) with hI
  set a : ℕ → ℝ := fun i => dist (x (n + i)) o + dist (x i) o with ha
  set G : ℕ → ℝ := fun i => dist (x (n + i)) o ^ (2 * p) + dist (x i) o ^ (2 * p) with hG
  have hs0 : ∀ i, 0 ≤ s i := fun i => integral_nonneg fun _ => dist_nonneg
  have ha0 : ∀ i, 0 ≤ a i := fun i => add_nonneg dist_nonneg dist_nonneg
  have hstep : ∀ i < n, max ((n : ℝ) * (T (Function.update x i (x (n + i))) - T x)) 0 ^ p ≤
      3 ^ p * (2 ^ p * 3 ^ (2 * p) * G i + (n : ℝ) * I i + 1) := by
    intro i hi
    have hπi := hπ.isFiniteMeasure hi
    have h1 : T (Function.update x i (x (n + i))) ≤ planCost π n (Function.update x i (x (n + i)))
      := empiricalTransportCost_le_planCost hπ _
    have h2 := planCost_update_sub_le hπ hQ2 hi x (x (n + i))
    have hd : dist (x (n + i)) (x i) ≤ a i := dist_triangle_right _ _ _
    have hd0 : 0 ≤ dist (x (n + i)) (x i) := dist_nonneg
    have hns : 0 ≤ (n : ℝ) * s i := mul_nonneg hn'.le (hs0 i)
    have e1 : (n : ℝ) * (T (Function.update x i (x (n + i))) - T x) ≤
        (n : ℝ) * (dist (x (n + i)) (x i) * (a i * (n : ℝ)⁻¹ + 2 * s i) + ε) := by
      refine mul_le_mul_of_nonneg_left ?_ hn'.le
      simp only [ha, hs] at h2 ⊢
      linarith
    have e2 : (n : ℝ) * (dist (x (n + i)) (x i) * (a i * (n : ℝ)⁻¹ + 2 * s i) + ε) =
        dist (x (n + i)) (x i) * a i + 2 * dist (x (n + i)) (x i) * ((n : ℝ) * s i) +
          (n : ℝ)⁻¹ := by
      rw [hε]
      field_simp
    have e3 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have e4 : dist (x (n + i)) (x i) * a i ≤ a i ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hd (ha0 i)]
    have e5 : 2 * dist (x (n + i)) (x i) * ((n : ℝ) * s i) ≤ a i ^ 2 + ((n : ℝ) * s i) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hd hns, sq_nonneg (a i - (n : ℝ) * s i)]
    have hmax : max ((n : ℝ) * (T (Function.update x i (x (n + i))) - T x)) 0 ≤
        2 * a i ^ 2 + ((n : ℝ) * s i) ^ 2 + 1 :=
      max_le (by linarith) (by positivity)
    have h3 := rpow_le_three_rpow_mul_add (le_max_right _ _) (by positivity) (by positivity)
      zero_le_one hmax hp0
    have h4 : (2 * a i ^ 2) ^ p = 2 ^ p * a i ^ (2 * p) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (ha0 i)]
      norm_num
    have h5 : (((n : ℝ) * s i) ^ 2) ^ p ≤ (n : ℝ) * I i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hns]
      push_cast
      exact rpow_natCast_mul_integral_le hn (hπ.mass i hi) (fun _ => dist_nonneg)
        (hQ1.mono_measure (hπ.le hi)) (by linarith) (hQq.mono_measure (hπ.le hi))
    have h6 : a i ^ (2 * p) ≤ 3 ^ (2 * p) * G i := by
      have := rpow_le_three_rpow_mul_add (add_nonneg dist_nonneg dist_nonneg)
        (dist_nonneg (x := x (n + i)) (y := o)) (dist_nonneg (x := x i) (y := o)) le_rfl
        (show a i ≤ dist (x (n + i)) o + dist (x i) o + 0 by simp [ha]) h2p.le
      rw [Real.zero_rpow h2p.ne', add_zero] at this
      simpa [ha, hG] using this
    have h7 : (0 : ℝ) ≤ 2 ^ p := by positivity
    calc max ((n : ℝ) * (T (Function.update x i (x (n + i))) - T x)) 0 ^ p
        ≤ 3 ^ p * ((2 * a i ^ 2) ^ p + (((n : ℝ) * s i) ^ 2) ^ p + 1 ^ p) := h3
      _ ≤ 3 ^ p * (2 ^ p * 3 ^ (2 * p) * G i + (n : ℝ) * I i + 1) := by
          rw [h4, Real.one_rpow]
          have h8 : 2 ^ p * a i ^ (2 * p) ≤ 2 ^ p * 3 ^ (2 * p) * G i := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left h6 h7
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  have hsumI : ∑ i ∈ range n, I i = ∫ y, dist y o ^ (2 * p) ∂Q := by
    conv_rhs => rw [← hπ.sum]
    rw [integral_finsetSum_measure fun i hi => hQq.mono_measure (hπ.le (mem_range.1 hi))]
  calc (n : ℝ)⁻¹ * ∑ i ∈ range n,
        max ((n : ℝ) * (T (Function.update x i (x (n + i))) - T x)) 0 ^ p
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, 3 ^ p * (2 ^ p * 3 ^ (2 * p) * G i + (n : ℝ) * I i + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => hstep i (mem_range.1 hi))
          (by positivity)
    _ = 3 ^ p * (2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n, G i) +
        ∑ i ∈ range n, I i + 1) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
          card_range, nsmul_eq_mul]
        field_simp
    _ = _ := by rw [hsumI]

end Moment

/-! ### Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` under moment conditions -/

section TransportCLT

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E}

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
theorem empiricalTransportCost_zero (Q : Measure E) [IsProbabilityMeasure Q] (x : ℕ → E) :
    empiricalTransportCost Q 0 x = 0 := by
  have : IsEmpty {π : ℕ → Measure E // IsTransportPlan Q 0 π} := ⟨fun π => by
    have h := π.2.sum
    simp only [range_zero, sum_empty] at h
    have h1 := congrArg (fun ν : Measure E => ν Set.univ) h
    simp at h1⟩
  simp [empiricalTransportCost]

omit [SecondCountableTopology E] [IsProbabilityMeasure μ] in
private theorem integrable_dist_rpow_of_identDistrib (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {o : E} {q : ℝ} (hPq : Integrable (fun ω => dist (X 0 ω) o ^ q) μ) (k : ℕ) :
    Integrable (fun ω => dist (X k ω) o ^ q) μ ∧
      ∫ ω, dist (X k ω) o ^ q ∂μ = ∫ ω, dist (X 0 ω) o ^ q ∂μ := by
  have hm : Measurable fun y : E => dist y o ^ q :=
    (continuous_id.dist continuous_const).measurable.pow_const q
  exact ⟨((hident k).comp hm).integrable_iff.2 hPq, ((hident k).comp hm).integral_eq⟩

/-- `W₂²(Pₙ, Q)` is square integrable under moments of order `4` of `P` and `Q`. -/
theorem integrable_sq_empiricalTransportCost (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q)
    (hP4 : Integrable (fun ω => dist (X 0 ω) o ^ (4 : ℝ)) μ) (n : ℕ) :
    Integrable (fun ω => empiricalTransportCost Q n (fun j => X j ω) ^ 2) μ := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalTransportCost_zero]
  have hdk : ∀ k, MemLp (fun ω => dist (X k ω) o ^ 2) 2 μ := fun k => by
    refine (memLp_two_iff_integrable_sq
      (((hXm k).dist measurable_const).pow_const 2).aestronglyMeasurable).2 ?_
    refine ((integrable_dist_rpow_of_identDistrib hident hP4 k).1).congr
      (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← pow_mul, ← Real.rpow_natCast]
    norm_num
  have hU : MemLp (fun ω => ∑ i ∈ range n, (n : ℝ)⁻¹ * (2 * dist (X i ω) o ^ 2 +
      2 * ∫ y, dist y o ^ 2 ∂Q)) 2 μ :=
    memLp_finsetSum _ fun i _ => (((hdk i).const_mul 2).add (memLp_const _)).const_mul _
  refine (hU.of_le ((measurable_empiricalTransportCost hQ2 n).comp
    hsample).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)).integrable_sq
  have h0 := empiricalTransportCost_nonneg Q n (fun j => X j ω)
  have h1 := empiricalTransportCost_le hQ2 hn (fun j => X j ω)
  simp only [Real.norm_eq_abs, Function.comp_apply]
  rw [abs_of_nonneg h0]
  exact h1.trans (le_abs_self _)

/-- The moment input `hmom` of the abstract theorem for `Tₙ = W₂²(Pₙ, Q)`: under moments of order
`2p` of `P` and `Q`, the averaged `p`-th moments of `n (W₂²(Pₙ', Q) − W₂²(Pₙ, Q))₊` are bounded,
and each is finite. -/
theorem empiricalTransportCost_moment_hyps (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} {p : ℝ} (hp : 1 ≤ p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) :
    (∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) *
      (empiricalTransportCost Q n (Function.update (fun j => X j ω) i (X (n + i) ω)) -
        empiricalTransportCost Q n (fun j => X j ω))) 0 ^ p) μ) ∧
    ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (empiricalTransportCost Q n (Function.update (fun j => X j ω) i (X (n + i) ω)) -
        empiricalTransportCost Q n (fun j => X j ω))) 0 ^ p ∂μ ≤
      3 ^ p * (2 ^ p * 3 ^ (2 * p) * (2 * ∫ ω, dist (X 0 ω) o ^ (2 * p) ∂μ) +
        ∫ y, dist y o ^ (2 * p) ∂Q + 1) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hQ2 : Integrable (fun y => dist y o ^ 2) Q := integrable_dist_sq_of_rpow (by linarith) hQq
  set m := ∫ ω, dist (X 0 ω) o ^ (2 * p) ∂μ with hm
  set MQ := ∫ y, dist y o ^ (2 * p) ∂Q with hMQ
  have hGk := integrable_dist_rpow_of_identDistrib hident hPq
  set F : ℕ → ℕ → Ω → ℝ := fun n i ω => max ((n : ℝ) *
      (empiricalTransportCost Q n (Function.update (fun j => X j ω) i (X (n + i) ω)) -
        empiricalTransportCost Q n (fun j => X j ω))) 0 ^ p with hF
  set B : ℕ → Ω → ℝ := fun n ω => 3 ^ p * (2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ *
      ∑ i ∈ range n, (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) + MQ + 1)
    with hB
  have hF0 : ∀ n i ω, 0 ≤ F n i ω := fun n i ω => Real.rpow_nonneg (le_max_right _ _) _
  have hFm : ∀ n i, Measurable (F n i) := fun n i =>
    ((measurable_const.mul (((measurable_empiricalTransportCost hQ2 n).comp
      ((measurable_update_copy n i).comp hsample)).sub
      ((measurable_empiricalTransportCost hQ2 n).comp hsample))).max measurable_const).pow_const p
  have hBi : ∀ n, Integrable (B n) μ := fun n =>
    (((((integrable_finsetSum _ fun i _ => (hGk (n + i)).1.add (hGk i).1).const_mul
      _).const_mul _).add (integrable_const _)).add (integrable_const _)).const_mul _
  have hFB : ∀ n : ℕ, 0 < n → ∀ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, F n i ω ≤ B n ω := fun n hn ω =>
    avg_rpow_max_update_sub_le hp hQq hn (fun j => X j ω)
  have hFi : ∀ n : ℕ, ∀ i < n, Integrable (F n i) μ := by
    intro n i hi
    have hn : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ((hBi n).const_mul (n : ℝ)).mono' (hFm n i).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 n i ω)]
    have h1 : F n i ω ≤ ∑ j ∈ range n, F n j ω :=
      single_le_sum (fun j _ => hF0 n j ω) (mem_range.2 hi)
    have h2 := hFB n hn ω
    have h3 : ∑ j ∈ range n, F n j ω ≤ (n : ℝ) * B n ω := by
      rw [← inv_mul_le_iff₀ hn']
      exact h2
    linarith
  refine ⟨hFi, fun n => ?_⟩
  have hm0 : 0 ≤ m := integral_nonneg fun ω => Real.rpow_nonneg dist_nonneg _
  have hMQ0 : 0 ≤ MQ := integral_nonneg fun y => Real.rpow_nonneg dist_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, range_zero, sum_empty, mul_zero]
    positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, F n i ω ∂μ =
      ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, F n i ω ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun i hi => hFi n i (mem_range.1 hi)]
  have hGs : ∀ i, Integrable (fun ω => dist (X (n + i) ω) o ^ (2 * p) +
      dist (X i ω) o ^ (2 * p)) μ := fun i => (hGk (n + i)).1.add (hGk i).1
  have hSi : Integrable (fun ω => ∑ i ∈ range n,
      (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) μ :=
    integrable_finsetSum _ fun i _ => hGs i
  have hGi : ∀ i, ∫ ω, (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)) ∂μ =
      2 * m := fun i => by
    rw [integral_add (hGk (n + i)).1 (hGk i).1, (hGk (n + i)).2, (hGk i).2]
    ring
  have hSint : ∫ ω, ∑ i ∈ range n,
      (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)) ∂μ = n * (2 * m) := by
    rw [integral_finsetSum _ fun i _ => hGs i,
      sum_congr rfl fun i _ => hGi i, sum_const, card_range, nsmul_eq_mul]
  have hBint : ∫ ω, B n ω ∂μ = 3 ^ p * (2 ^ p * 3 ^ (2 * p) * (2 * m) + MQ + 1) := by
    have h1 : Integrable (fun ω => 2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
        (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p)))) μ :=
      (hSi.const_mul _).const_mul _
    have h2 : Integrable (fun ω => 2 ^ p * 3 ^ (2 * p) * ((n : ℝ)⁻¹ * ∑ i ∈ range n,
        (dist (X (n + i) ω) o ^ (2 * p) + dist (X i ω) o ^ (2 * p))) + MQ) μ :=
      h1.add (integrable_const _)
    simp only [hB]
    rw [integral_const_mul, integral_add h2 (integrable_const _),
      integral_add h1 (integrable_const _), integral_const_mul, integral_const_mul, hSint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
  rw [hint, ← hBint]
  exact integral_mono ((integrable_finsetSum _ fun i hi => hFi n i (mem_range.1 hi)).const_mul _)
    (hBi n) (hFB n hn)

end TransportCLT


/-! ### Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` with unbounded supports -/

section TransportMain

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → E}

omit [SecondCountableTopology E] in
/-- The partial dual sandwich for the remainder of `W₂²(Pₙ, Q)`: with
`h = cTransformOn S ψₙ` and `D = h − a₀`, replacing `xᵢ` by `z ∈ cTransformDom S ψₙ` gives
`n (Rₙ(x) − Rₙ(xⁱ)) ≤ D(xᵢ) − D(z)`. -/
theorem natCast_mul_remainder_sub_update_le_cTransformOn {Q : Measure E}
    [IsProbabilityMeasure Q] {o : E} (hQ2 : Integrable (fun y => dist y o ^ 2) Q) {S : Set E}
    (hS : Q Sᶜ = 0) (a₀ : E → ℝ) {n i : ℕ} (hi : i < n) (x : ℕ → E) {z : E}
    (hz : z ∈ cTransformDom S (empiricalTargetPot Q n x)) :
    (n : ℝ) * (remainder (empiricalTransportCost Q) a₀ n x -
      remainder (empiricalTransportCost Q) a₀ n (Function.update x i z)) ≤
      (cTransformOn S (empiricalTargetPot Q n x) (x i) - a₀ (x i)) -
        (cTransformOn S (empiricalTargetPot Q n x) z - a₀ z) := by
  rw [natCast_mul_remainder_sub_update a₀ hi x z]
  have := natCast_mul_sub_update_le_cTransformOn hQ2 hS hi x hz
  linarith

/-- The hypotheses `hT2`, `hmom` and the sandwich, for `W₂²(Pₙ, Q)` under moments of order
`2p > 4`. -/
theorem empiricalTransportCost_clt_hyps (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) :
    Integrable (fun y => dist y o ^ 2) Q ∧
      ∀ n, Integrable (fun ω => empiricalTransportCost Q n (fun j => X j ω) ^ 2) μ := by
  have hQ2 : Integrable (fun y => dist y o ^ 2) Q := integrable_dist_sq_of_rpow (by linarith) hQq
  have hm : Measurable fun ω => dist (X 0 ω) o := (hXm 0).dist measurable_const
  have hP4 : Integrable (fun ω => dist (X 0 ω) o ^ (4 : ℝ)) μ :=
    integrable_rpow_of_rpow_le hm.aestronglyMeasurable (fun _ => dist_nonneg) (by norm_num)
      (by linarith) hPq
  exact ⟨hQ2, integrable_sq_empiricalTransportCost hXm hident hQ2 hP4⟩

/-- **Theorem 3.2** (p. 940) **for `W₂²(Pₙ, Q)` with unbounded supports**: for i.i.d.
`X₀, X₁, …` with values in a pseudometric space, a probability `Q`, moments of order `2p > 4`
of `P` and `Q` (the paper's `4 + δ`), a set `S` carrying `Q`, and a measurable `a₀` with
`E|a₀(X₀)|^p < ∞`, if the stability condition `hstab` holds for the `c`-transforms
`hₙ = cTransformOn S ψₙ` of the optimal target potentials (finite on `K` and uniformly close to
`a₀` up to constants on `K`, eventually, almost surely), then
`n Var (W₂²(Pₙ, Q) − n⁻¹ ∑ a₀(Xⱼ)) → 0`. The dual representation, the sandwich and the moment
bound are proved; only `hstab` (the paper's (9), from Theorem 2.8) is assumed. -/
theorem tendsto_mul_variance_remainder_empiricalTransportCost (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E}
    [IsProbabilityMeasure Q] {o : E} {p : ℝ} (hp : 2 < p)
    (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    {a₀ : E → ℝ} (ha₀m : Measurable a₀) (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hstab : ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ cTransformDom S (empiricalTargetPot Q n (fun j => X j ω)) ∧
        |cTransformOn S (empiricalTargetPot Q n (fun j => X j ω)) y - a₀ y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder (empiricalTransportCost Q) a₀ n
      (fun j => X j ω) - ∫ ω', remainder (empiricalTransportCost Q) a₀ n
        (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨hQ2, hT2⟩ := empiricalTransportCost_clt_hyps hXm hident hp hQq hPq
  obtain ⟨hmomi, hmom⟩ := empiricalTransportCost_moment_hyps hXm hident (by linarith) hQq hPq
  exact tendsto_mul_variance_remainder_of_sandwich
    (D := fun n x y => cTransformOn S (empiricalTargetPot Q n x) y - a₀ y)
    (dom := fun n x => cTransformDom S (empiricalTargetPot Q n x)) hXm hX hident
    (measurable_empiricalTransportCost hQ2) (empiricalTransportCost_dependsOn Q) hT2 ha₀m hp
    ha₀p hmomi hmom
    (fun n i x z hi hz => natCast_mul_remainder_sub_update_le_cTransformOn hQ2 hS a₀ hi x hz)
    hstab

/-- **Theorem 4.1** (p. 944), **variance limit, for `W₂²(Pₙ, Q)` with unbounded supports**:
under the hypotheses of `tendsto_mul_variance_remainder_empiricalTransportCost`,
`n Var W₂²(Pₙ, Q) → Var a₀(X₀)`. -/
theorem tendsto_mul_variance_empiricalTransportCost (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E}
    [IsProbabilityMeasure Q] {o : E} {p : ℝ} (hp : 2 < p)
    (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    {a₀ : E → ℝ} (ha₀m : Measurable a₀) (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hstab : ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ cTransformDom S (empiricalTargetPot Q n (fun j => X j ω)) ∧
        |cTransformOn S (empiricalTargetPot Q n (fun j => X j ω)) y - a₀ y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost Q n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  obtain ⟨hQ2, hT2⟩ := empiricalTransportCost_clt_hyps hXm hident hp hQq hPq
  obtain ⟨hmomi, hmom⟩ := empiricalTransportCost_moment_hyps hXm hident (by linarith) hQq hPq
  exact tendsto_mul_variance_of_sandwich
    (D := fun n x y => cTransformOn S (empiricalTargetPot Q n x) y - a₀ y)
    (dom := fun n x => cTransformDom S (empiricalTargetPot Q n x)) hXm hX hident
    (measurable_empiricalTransportCost hQ2) (empiricalTransportCost_dependsOn Q) hT2 ha₀m hp
    ha₀p hmomi hmom
    (fun n i x z hi hz => natCast_mul_remainder_sub_update_le_cTransformOn hQ2 hS a₀ hi x hz)
    hstab

/-- **Theorem 4.1** (p. 944), **CLT, for `W₂²(Pₙ, Q)` with unbounded supports**: under the
hypotheses of `tendsto_mul_variance_remainder_empiricalTransportCost`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {Q : Measure E} [IsProbabilityMeasure Q]
    {o : E} {p : ℝ} (hp : 2 < p) (hQq : Integrable (fun y => dist y o ^ (2 * p)) Q)
    (hPq : Integrable (fun ω => dist (X 0 ω) o ^ (2 * p)) μ) {S : Set E} (hS : Q Sᶜ = 0)
    {a₀ : E → ℝ} (ha₀m : Measurable a₀) (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hstab : ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        y ∈ cTransformDom S (empiricalTargetPot Q n (fun j => X j ω)) ∧
        |cTransformOn S (empiricalTargetPot Q n (fun j => X j ω)) y - a₀ y - c n| ≤ ε)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost Q n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' := by
  obtain ⟨hQ2, hT2⟩ := empiricalTransportCost_clt_hyps hXm hident hp hQq hPq
  obtain ⟨hmomi, hmom⟩ := empiricalTransportCost_moment_hyps hXm hident (by linarith) hQq hPq
  exact tendstoInDistribution_sqrt_mul_sub_of_sandwich
    (D := fun n x y => cTransformOn S (empiricalTargetPot Q n x) y - a₀ y)
    (dom := fun n x => cTransformDom S (empiricalTargetPot Q n x)) hXm hX hident
    (measurable_empiricalTransportCost hQ2) (empiricalTransportCost_dependsOn Q) hT2 ha₀m hp
    ha₀p hmomi hmom
    (fun n i x z hi hz => natCast_mul_remainder_sub_update_le_cTransformOn hQ2 hS a₀ hi x hz)
    hstab hY

end TransportMain


/-! ### Non-vacuity: a point-mass target and unbounded observations -/

section Example

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [MeasurableSingletonClass E] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E}

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [MeasurableSingletonClass E] in
theorem cTransformOn_singleton (ψ : E → ℝ) (y₀ z : E) :
    cTransformOn {y₀} ψ z = dist z y₀ ^ 2 - ψ y₀ := by
  simp [cTransformOn]

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [MeasurableSingletonClass E] in
theorem mem_cTransformDom_singleton (ψ : E → ℝ) (y₀ z : E) : z ∈ cTransformDom {y₀} ψ :=
  (Set.finite_range _).bddBelow

omit [SecondCountableTopology E] [IsProbabilityMeasure μ] in
/-- All hypotheses of the `W₂²` CLT for `Q = δ_{y₀}`, `S = {y₀}`, `a₀ = d(·, y₀)²`.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem empiricalTransportCost_dirac_hyps (y₀ : E) {p : ℝ}
    (hPq : Integrable (fun ω => dist (X 0 ω) y₀ ^ (2 * p)) μ) :
    Integrable (fun y => dist y y₀ ^ (2 * p)) (Measure.dirac y₀) ∧
      Measure.dirac y₀ ({y₀} : Set E)ᶜ = 0 ∧ Measurable (fun y : E => dist y y₀ ^ 2) ∧
      Integrable (fun ω => |dist (X 0 ω) y₀ ^ 2| ^ p) μ ∧
      ∀ η > 0, ∃ K : Set E, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
        ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
          y ∈ cTransformDom {y₀} (empiricalTargetPot (Measure.dirac y₀) n (fun j => X j ω)) ∧
          |cTransformOn {y₀} (empiricalTargetPot (Measure.dirac y₀) n (fun j => X j ω)) y -
            dist y y₀ ^ 2 - c n| ≤ ε := by
  refine ⟨integrable_dirac eNorm_lt_top, by simp, ?_, ?_, fun η hη => ⟨Set.univ,
    MeasurableSet.univ, by simpa using hη.le, Eventually.of_forall fun ω =>
      ⟨fun n => -empiricalTargetPot (Measure.dirac y₀) n (fun j => X j ω) y₀,
        fun ε hε => Eventually.of_forall fun n y _ => ⟨mem_cTransformDom_singleton _ _ _, ?_⟩⟩⟩⟩
  · exact (continuous_id.dist continuous_const).measurable.pow_const 2
  · refine hPq.congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    norm_num
  · rw [cTransformOn_singleton]
    simp only [sub_neg_eq_add]
    rw [show dist y y₀ ^ 2 -
        empiricalTargetPot (Measure.dirac y₀) n (fun j => X j ω) y₀ - dist y y₀ ^ 2 +
        empiricalTargetPot (Measure.dirac y₀) n (fun j => X j ω) y₀ = 0 by ring, abs_zero]
    exact hε.le

/-- **Non-vacuity (variance limit)**: for `Q = δ_{y₀}` and i.i.d. observations with a finite
moment of order `2p > 4` (no boundedness), `n Var W₂²(Pₙ, δ_{y₀}) → Var d(X₀, y₀)²`. Every
hypothesis of `tendsto_mul_variance_empiricalTransportCost` is discharged.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem tendsto_mul_variance_empiricalTransportCost_dirac (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (y₀ : E) {p : ℝ}
    (hp : 2 < p) (hPq : Integrable (fun ω => dist (X 0 ω) y₀ ^ (2 * p)) μ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      Var[fun ω => empiricalTransportCost (Measure.dirac y₀) n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => dist (X 0 ω) y₀ ^ 2; μ])) := by
  obtain ⟨hQq, hS, ha₀m, ha₀p, hstab⟩ := empiricalTransportCost_dirac_hyps y₀ hPq
  exact tendsto_mul_variance_empiricalTransportCost (o := y₀) (S := {y₀})
    (a₀ := fun y => dist y y₀ ^ 2) hXm hX hident hp hQq hPq hS ha₀m ha₀p hstab

/-- **Non-vacuity (CLT)**: for `Q = δ_{y₀}` and i.i.d. observations with a finite moment of
order `2p > 4`, `√n (W₂²(Pₙ, δ_{y₀}) − E W₂²(Pₙ, δ_{y₀})) ⇝ N(0, Var d(X₀, y₀)²)`.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem tendstoInDistribution_empiricalTransportCost_dirac (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (y₀ : E) {p : ℝ}
    (hp : 2 < p) (hPq : Integrable (fun ω => dist (X 0 ω) y₀ ^ (2 * p)) μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => dist (X 0 ω) y₀ ^ 2; μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost (Measure.dirac y₀) n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost (Measure.dirac y₀) n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hQq, hS, ha₀m, ha₀p, hstab⟩ := empiricalTransportCost_dirac_hyps y₀ hPq
  exact tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub (o := y₀) (S := {y₀})
    (a₀ := fun y => dist y y₀ ^ 2) hXm hX hident hp hQq hPq hS ha₀m ha₀p hstab hY

/-- The sixth absolute moment of i.i.d. `N(1, 1)` observations is finite. -/
theorem iidGaussianLaw_sixth_moment :
    Integrable (fun ω : ℕ → ℝ => dist (ω 0) 0 ^ (2 * 3 : ℝ)) iidGaussianLaw := by
  obtain ⟨-, -, -, hmap⟩ := iidGaussianLaw_hyps
  have h0 : AEMeasurable (fun ω : ℕ → ℝ => ω 0) iidGaussianLaw :=
    (measurable_pi_apply 0).aemeasurable
  have h := (memLp_id_gaussianReal (μ := 1) (v := 1) 6).integrable_norm_rpow
    (by norm_num) (by simp)
  have h' : Integrable (fun x : ℝ => dist x 0 ^ (2 * 3 : ℝ)) (gaussianReal 1 1) := by
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [id, Real.norm_eq_abs, Real.dist_eq, sub_zero]
    norm_num
  rw [← hmap] at h'
  exact (integrable_map_measure ((continuous_id.dist continuous_const).rpow_const
    fun _ => Or.inr (by norm_num)).aestronglyMeasurable h0).1 h'

/-- **Non-vacuity with Gaussian observations**: for i.i.d. `N(1, 1)` observations `X₀, X₁, …`
and `Q = δ₀`, `√n (W₂²(Pₙ, δ₀) − E W₂²(Pₙ, δ₀)) ⇝ N(0, Var X₀²)`.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem tendstoInDistribution_empiricalTransportCost_gaussian {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω : ℕ → ℝ => dist (ω 0) 0 ^ 2; iidGaussianLaw]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => ω j) -
        ∫ ω', empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => ω' j) ∂iidGaussianLaw))
      atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, -⟩ := iidGaussianLaw_hyps
  exact tendstoInDistribution_empiricalTransportCost_dirac (X := fun i (ω : ℕ → ℝ) => ω i)
    hXm hX hident 0 (p := 3) (by norm_num) iidGaussianLaw_sixth_moment hY

end Example


/-! ### Non-vacuity of the domain: potentials infinite outside the sample hull -/

section HullExample

/-- For `Q = δ_{y₀}`, every maximizer `g` of the empirical dual objective has
`d(xⱼ, y₀)² − gⱼ = min_k (d(x_k, y₀)² − g_k)` for all `j`. -/
theorem sampleCost_sub_eq_cMin_of_isMaxOn_dirac {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {n : ℕ} [NeZero n] {x : ℕ → E} {y₀ : E}
    {g : Fin n → ℝ} (hg : IsMaxOn (semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹)
      (sampleCost n x) (Measure.dirac y₀)) Set.univ g) (j : Fin n) :
    sampleCost n x j y₀ - g j = cMin (sampleCost n x) g y₀ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  set c := sampleCost n x with hc
  set m := cMin c g y₀ with hm
  have hΦ : ∀ g', semiDiscreteDual (fun _ : Fin n => (n : ℝ)⁻¹) c (Measure.dirac y₀) g' =
      ∑ k, (n : ℝ)⁻¹ * g' k + cMin c g' y₀ := fun g' => by
    simp [semiDiscreteDual, integral_dirac]
  have h1 : 0 ≤ cMin c (fun k => c k y₀) y₀ := le_cMin_iff.2 fun k => by simp
  have h2 := hg (Set.mem_univ fun k => c k y₀)
  simp only [Set.mem_ofPred_eq, hΦ] at h2
  have ht : ∀ k, 0 ≤ c k y₀ - g k - m := fun k => by
    have := cMin_le c g y₀ k
    linarith
  have hsum : ∑ k, (n : ℝ)⁻¹ * (c k y₀ - g k - m) =
      ∑ k, (n : ℝ)⁻¹ * c k y₀ - ∑ k, (n : ℝ)⁻¹ * g k - m := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_inv_natCast_fin hn, one_mul]
  have h0 : ∑ k, (n : ℝ)⁻¹ * (c k y₀ - g k - m) = 0 :=
    le_antisymm (by rw [hsum]; linarith) (sum_nonneg fun k _ => mul_nonneg hinv.le (ht k))
  have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg hinv.le (ht k)).1 h0 j (mem_univ j)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hinv.ne'
  · linarith

/-- For `Q = δ₀` on `ℝ` and `S = ℝ`, the `c`-transform of the optimal target potential is finite
on the sample hull, where it equals `z² − ψₙ(0)`: here, for `z` between two sample points. (The
converse, that it is `−∞` off the hull, holds but is not proved here.) -/
theorem cTransformOn_univ_dirac_zero {n : ℕ} [NeZero n] (x : ℕ → ℝ) {z : ℝ} {a b : ℕ}
    (ha : a < n) (hb : b < n) (hza : x a ≤ z) (hzb : z ≤ x b) :
    z ∈ cTransformDom Set.univ (empiricalTargetPot (Measure.dirac (0 : ℝ)) n x) ∧
      cTransformOn Set.univ (empiricalTargetPot (Measure.dirac (0 : ℝ)) n x) z =
        z ^ 2 - empiricalTargetPot (Measure.dirac (0 : ℝ)) n x 0 := by
  set ψ := empiricalTargetPot (Measure.dirac (0 : ℝ)) n x with hψdef
  have hQ2 : Integrable (fun y : ℝ => dist y 0 ^ 2) (Measure.dirac (0 : ℝ)) :=
    integrable_dirac eNorm_lt_top
  have hg := isMaxOn_empiricalDualWeights (n := n) hQ2 x
  have hψ : ψ = cMin (sampleCost n x) (empiricalDualWeights (Measure.dirac (0 : ℝ)) n x) :=
    empiricalTargetPot_eq _ x
  set m := ψ 0 with hm
  have hdist : ∀ u v : ℝ, dist u v ^ 2 = (u - v) ^ 2 := fun u v => by
    rw [Real.dist_eq, sq_abs]
  have hkey : ∀ j : Fin n, ∀ y : ℝ, ψ y ≤ y ^ 2 - 2 * x j * y + m := by
    intro j y
    have e1 := cMin_le (sampleCost n x) (empiricalDualWeights (Measure.dirac (0 : ℝ)) n x) y j
    have e2 := sampleCost_sub_eq_cMin_of_isMaxOn_dirac hg j
    rw [← hψ] at e1 e2
    simp only [sampleCost, hdist] at e1 e2
    rw [hm]
    nlinarith
  have hlow : ∀ y : ℝ, z ^ 2 - m ≤ dist z y ^ 2 - ψ y := by
    intro y
    rw [hdist]
    rcases le_total 0 y with hy | hy
    · have := hkey ⟨b, hb⟩ y
      simp only at this
      nlinarith [mul_nonneg (sub_nonneg.2 hzb) hy]
    · have := hkey ⟨a, ha⟩ y
      simp only at this
      nlinarith [mul_nonneg (sub_nonneg.2 hza) (neg_nonneg.2 hy)]
  have hbdd : BddBelow (Set.range fun y : (Set.univ : Set ℝ) => dist z y ^ 2 - ψ y) :=
    ⟨z ^ 2 - m, by rintro _ ⟨y, rfl⟩; exact hlow y⟩
  refine ⟨hbdd, le_antisymm ?_ (le_ciInf fun y => hlow y)⟩
  refine (ciInf_le hbdd ⟨0, Set.mem_univ _⟩).trans (le_of_eq ?_)
  show dist z (0 : ℝ) ^ 2 - ψ 0 = z ^ 2 - m
  rw [hdist, sub_zero]

/-- For i.i.d. real observations and a measurable `s` with `P(X₀ ∈ s) > 0`, almost surely some
observation lies in `s`. -/
private theorem ae_exists_mem_of_measure_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {s : Set ℝ} (hs : MeasurableSet s)
    (hpos : 0 < μ (X 0 ⁻¹' s)) : ∀ᵐ ω ∂μ, ∃ j, X j ω ∈ s := by
  rw [ae_iff]
  set q := μ (X 0 ⁻¹' sᶜ) with hq
  have hq1 : q < 1 := by
    rw [hq, Set.preimage_compl, prob_compl_eq_one_sub (hXm 0 hs)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have hle : ∀ n : ℕ, μ {ω | ¬∃ j, X j ω ∈ s} ≤ q ^ n := by
    intro n
    have hsub : {ω | ¬∃ j, X j ω ∈ s} ⊆ ⋂ j ∈ range n, X j ⁻¹' sᶜ := by
      intro ω hω
      simp only [not_exists, Set.mem_ofPred_eq] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      exact fun j _ => hω j
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hX.measure_inter_preimage_eq_mul (range n) (sets := fun _ => sᶜ)
      fun _ _ => hs.compl]
    rw [prod_congr rfl fun j _ => (hident j).measure_mem_eq hs.compl, prod_const, card_range]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1) hle)
    (zero_le)

/-- **Non-vacuity of the partial sandwich with an unbounded `S`**: for i.i.d. real observations
with a finite moment of order `2p > 4` whose law charges `[M, ∞)` and `(−∞, −M]` for every
`M`, `Q = δ₀` and `S = ℝ`, the `c`-transforms `hₙ` are finite on the sample hull (that they
are `−∞` off it is not proved here), the stability condition holds with `K = [−N, N]`, and
`√n (W₂²(Pₙ, δ₀) − E W₂²(Pₙ, δ₀)) ⇝ N(0, Var X₀²)`.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem tendstoInDistribution_empiricalTransportCost_dirac_univ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {p : ℝ} (hp : 2 < p)
    (hPq : Integrable (fun ω => dist (X 0 ω) 0 ^ (2 * p)) μ)
    (hunb : ∀ M : ℝ, 0 < μ (X 0 ⁻¹' Set.Ici M) ∧ 0 < μ (X 0 ⁻¹' Set.Iic (-M)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => dist (X 0 ω) 0 ^ 2; μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => X j ω) -
        ∫ ω', empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨hQq, -, ha₀m, ha₀p, -⟩ := empiricalTransportCost_dirac_hyps (0 : ℝ) hPq
  refine tendstoInDistribution_sqrt_mul_empiricalTransportCost_sub (o := 0) (S := Set.univ)
    (a₀ := fun y => dist y 0 ^ 2) hXm hX hident hp hQq hPq (by simp) ha₀m ha₀p ?_ hY
  intro η hη
  -- a compact `K = [−N, N]` of probability at least `1 − η`
  set s : ℕ → Set Ω := fun N => {ω | X 0 ω ∉ Set.Icc (-(N : ℝ)) N} with hs
  have hsm : ∀ N, MeasurableSet (s N) := fun N => (hXm 0 measurableSet_Icc).compl
  have hanti : Antitone s := by
    intro N N' hNN' ω hω h
    refine hω ⟨le_trans (neg_le_neg (by exact_mod_cast hNN')) h.1,
      le_trans h.2 (by exact_mod_cast hNN')⟩
  have hinter : ⋂ N, s N = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, not_not, hs,
      Set.mem_ofPred_eq]
    obtain ⟨N, hN⟩ := exists_nat_ge |X 0 ω|
    exact ⟨N, ⟨by linarith [neg_abs_le (X 0 ω)], (le_abs_self _).trans hN⟩⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hsm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨Set.Icc (-(N : ℝ)) N, measurableSet_Icc, ?_, ?_⟩
  · exact ENNReal.toReal_le_of_le_ofReal hη.le hN.le
  have h1 := ae_exists_mem_of_measure_pos hXm hX hident measurableSet_Ici (hunb N).1
  have h2 := ae_exists_mem_of_measure_pos hXm hX hident measurableSet_Iic (hunb N).2
  filter_upwards [h1, h2] with ω ⟨j1, hj1⟩ ⟨j2, hj2⟩
  refine ⟨fun n => -empiricalTargetPot (Measure.dirac (0 : ℝ)) n (fun j => X j ω) 0,
    fun ε hε => ?_⟩
  filter_upwards [eventually_gt_atTop (max j1 j2)] with n hn y hy
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hdom, heq⟩ := cTransformOn_univ_dirac_zero (n := n) (fun j => X j ω) (a := j2) (b := j1)
    (by omega) (by omega) (le_trans (Set.mem_Iic.1 hj2) hy.1)
    (le_trans hy.2 (Set.mem_Ici.1 hj1))
  refine ⟨hdom, ?_⟩
  rw [heq, Real.dist_eq, sub_zero, sq_abs]
  simp only [sub_neg_eq_add]
  rw [show y ^ 2 - empiricalTargetPot (Measure.dirac (0 : ℝ)) n (fun j => X j ω) 0 - y ^ 2 +
      empiricalTargetPot (Measure.dirac (0 : ℝ)) n (fun j => X j ω) 0 = 0 by ring, abs_zero]
  exact hε.le

/-- I.i.d. `N(1, 1)` observations charge every half-line. -/
theorem iidGaussianLaw_unbounded (M : ℝ) :
    0 < iidGaussianLaw ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Set.Ici M) ∧
      0 < iidGaussianLaw ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Set.Iic (-M)) := by
  obtain ⟨-, -, -, hmap⟩ := iidGaussianLaw_hyps
  have hac := gaussianReal_absolutelyContinuous' (1 : ℝ) (v := 1) one_ne_zero
  have hpos : ∀ t : Set ℝ, MeasurableSet t → volume t ≠ 0 →
      0 < iidGaussianLaw ((fun ω : ℕ → ℝ => ω 0) ⁻¹' t) := by
    intro t ht hvol
    rw [← Measure.map_apply (measurable_pi_apply 0) ht, hmap]
    exact pos_iff_ne_zero.2 fun h => hvol (hac h)
  exact ⟨hpos _ measurableSet_Ici (by simp [Real.volume_Ici]),
    hpos _ measurableSet_Iic (by simp [Real.volume_Iic])⟩

/-- **Non-vacuity with Gaussian observations and `S = ℝ`**: for i.i.d. `N(1, 1)` observations and
`Q = δ₀`, with the `c`-transform taken over all of `ℝ` (finite on the sample hull),
`√n (W₂²(Pₙ, δ₀) − E W₂²(Pₙ, δ₀)) ⇝ N(0, Var X₀²)`.
Here the statistic is linear and the remainder is identically zero, so this checks the
hypotheses but not the remainder estimate. -/
theorem tendstoInDistribution_empiricalTransportCost_gaussian_univ {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω : ℕ → ℝ => dist (ω 0) 0 ^ 2; iidGaussianLaw]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => ω j) -
        ∫ ω', empiricalTransportCost (Measure.dirac (0 : ℝ)) n (fun j => ω' j) ∂iidGaussianLaw))
      atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, -⟩ := iidGaussianLaw_hyps
  exact tendstoInDistribution_empiricalTransportCost_dirac_univ
    (X := fun i (ω : ℕ → ℝ) => ω i) hXm hX hident (p := 3) (by norm_num)
    iidGaussianLaw_sixth_moment iidGaussianLaw_unbounded hY

end HullExample

/-! ### Non-vacuity of the generalized abstract theorem with a nonzero remainder -/

section AbsMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- **Theorem 3.2 with a partial sandwich, non-degenerate instance**: for i.i.d. real
observations with `E|X₀|^p < ∞` (`p > 2`) and `E X₀ ≠ 0`, the absolute empirical mean
`Tₙ = |m̂ₙ|` satisfies `n Var Rₙ → 0` with `a₀ = sign(E X₀) · id`, obtained from
`tendsto_mul_variance_remainder_of_sandwich` through `IsDualRep.sandwich` (`dom = univ`) and
without any measurability hypothesis on the selected potentials. The remainder
`|m̂ₙ| − sign(E X₀) m̂ₙ` is nonzero whenever `m̂ₙ ≠ 0` has the wrong sign. -/
theorem tendsto_mul_variance_remainder_absMean_of_sandwich (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {p : ℝ} (hp : 2 < p)
    (hXp : Integrable (fun ω => |X 0 ω| ^ p) μ) (hm : ∫ ω, X 0 ω ∂μ ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω,
      (remainder absMean (signPot (decide (0 ≤ ∫ ω, X 0 ω ∂μ))) n (fun j => X j ω) -
        ∫ ω', remainder absMean (signPot (decide (0 ≤ ∫ ω, X 0 ω ∂μ))) n (fun j => X j ω') ∂μ)
          ^ 2 ∂μ) atTop (𝓝 0) := by
  set θ₀ := decide (0 ≤ ∫ ω, X 0 ω ∂μ) with hθ₀
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hp0 : 0 ≤ p := by linarith
  have hX2 : MemLp (X 0) 2 μ := memLp_two_of_integrable_sq (hXm 0).aestronglyMeasurable
    (integrable_sq_of_integrable_abs_rpow (hXm 0).aestronglyMeasurable hp.le hXp)
  have hXL : ∀ j, MemLp (X j) 2 μ := fun j => (hident j).symm.memLp_snd hX2
  have hgam : Measurable fun y : ℝ => |y| ^ p := continuous_abs.measurable.pow_const p
  set c := ∫ ω, |X 0 ω| ^ p ∂μ with hc
  have hak : ∀ k, Integrable (fun ω => |X k ω| ^ p) μ ∧ ∫ ω, |X k ω| ^ p ∂μ = c := fun k =>
    ⟨((hident k).comp hgam).symm.integrable_snd hXp, ((hident k).comp hgam).integral_eq⟩
  have hc0 : 0 ≤ c := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hT2 : ∀ n, Integrable (fun ω => absMean n (fun j => X j ω) ^ 2) μ := by
    intro n
    have hL : MemLp (fun ω => empiricalMean id n (fun j => X j ω)) 2 μ :=
      (memLp_finsetSum _ fun j _ => hXL j).const_mul _
    exact hL.integrable_sq.congr (Eventually.of_forall fun ω => by simp [absMean, sq_abs])
  -- the moment bound
  set F : ℕ → ℕ → Ω → ℝ := fun n i ω => max ((n : ℝ) * (absMean n (Function.update
    (fun j => X j ω) i (X (n + i) ω)) - absMean n (fun j => X j ω))) 0 ^ p with hF
  have hFb : ∀ n, ∀ i < n, ∀ ω, F n i ω ≤ 3 ^ p * (|X (n + i) ω| ^ p + |X i ω| ^ p) := by
    intro n i hi ω
    have h0 := max_natCast_mul_absMean_update_sub_le hi (fun j => X j ω) (X (n + i) ω)
    have h := rpow_le_three_rpow_mul_add (le_max_right _ _) (abs_nonneg (X (n + i) ω))
      (abs_nonneg (X i ω)) le_rfl (by simpa using h0) hp0
    rwa [Real.zero_rpow (by linarith), add_zero] at h
  have hFm : ∀ n i, Measurable (F n i) := fun n i =>
    ((measurable_const.mul (((measurable_absMean n).comp ((measurable_update_copy n i).comp
      hsample)).sub ((measurable_absMean n).comp hsample))).max measurable_const).pow_const p
  have hsum : ∀ n i, Integrable (fun ω => |X (n + i) ω| ^ p + |X i ω| ^ p) μ := fun n i =>
    (hak (n + i)).1.add (hak i).1
  have hFi : ∀ n : ℕ, ∀ i < n, Integrable (F n i) μ := fun n i hi =>
    ((hsum n i).const_mul _).mono' (hFm n i).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
        exact hFb n i hi ω)
  have hFint : ∀ n : ℕ, ∀ i < n, ∫ ω, F n i ω ∂μ ≤ 3 ^ p * (2 * c) := by
    intro n i hi
    refine (integral_mono (hFi n i hi) ((hsum n i).const_mul _)
      (hFb n i hi)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hak (n + i)).1 (hak i).1, (hak i).2, (hak (n + i)).2]
    ring
  have hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, F n i ω ∂μ ≤ 3 ^ p * (2 * c) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, inv_zero, zero_mul]
      positivity
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, F n i ω ∂μ
        ≤ (n : ℝ)⁻¹ * ∑ _i ∈ range n, 3 ^ p * (2 * c) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => hFint n i (mem_range.1 hi))
            (by positivity)
      _ = 3 ^ p * (2 * c) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  -- the stability condition, from the strong law of large numbers
  have hstab : ∀ η > 0, ∃ K : Set ℝ, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K, y ∈ (Set.univ : Set ℝ) ∧
        |pdiff signPot (signPot θ₀) (absMeanSign n (fun j => X j ω)) y - c n| ≤ ε := by
    intro η hη
    refine ⟨Set.univ, MeasurableSet.univ, by simpa using hη.le, ?_⟩
    have hslln := strong_law_ae X (hX2.integrable one_le_two)
      (fun i j hij => hX.indepFun hij) hident
    filter_upwards [hslln] with ω hω
    refine ⟨fun _ => 0, fun ε hε => ?_⟩
    have hconv : Tendsto (fun n => empiricalMean id n (fun j => X j ω)) atTop
        (𝓝 (∫ ω, X 0 ω ∂μ)) :=
      hω.congr fun n => by simp [empiricalMean, smul_eq_mul]
    have hev : ∀ᶠ n in atTop, absMeanSign n (fun j => X j ω) = θ₀ := by
      rcases lt_or_gt_of_ne hm with hneg | hpos
      · filter_upwards [hconv.eventually (gt_mem_nhds hneg)] with n hn
        simp [absMeanSign, hθ₀, not_le.2 hn, not_le.2 hneg]
      · filter_upwards [hconv.eventually (lt_mem_nhds hpos)] with n hn
        simp [absMeanSign, hθ₀, hn.le, hpos.le]
    filter_upwards [hev] with n hn y _
    simp [pdiff, hn, hε.le]
  exact tendsto_mul_variance_remainder_of_sandwich
    (D := fun n x => pdiff signPot (signPot θ₀) (absMeanSign n x))
    (dom := fun _ _ => Set.univ) hXm hX hident measurable_absMean absMean_dependsOn hT2
    (measurable_signPot θ₀) hp (by simpa [abs_signPot] using hXp) hFi hmom
    (fun n i x z hi _ => IsDualRep.sandwich isDualRep_absMean _ n i x z hi) hstab

end AbsMean

end EmpiricalProcess.DelBarrioLoubes
