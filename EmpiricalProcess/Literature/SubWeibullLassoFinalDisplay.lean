/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.SubWeibullRSCPaper

/-!
# The final error bound of Theorem 4.5 is false for `1 < γ < 2`

Kuchibhotla, A. K. and Chakrabortty, A. (2022), *Moving beyond sub-Gaussianity in
high-dimensional statistics: applications in covariance estimation and linear regression*,
Information and Inference: A Journal of the IMA 11, 1389–1456.

Section 4.4 (pp. 1417–1419). Let `(X₁, Y₁), …, (Xₙ, Yₙ)` be independent pairs in `ℝ^p × ℝ`,
`Yᵢ = Xᵢᵀβ₀ + εᵢ` with `n⁻¹ ∑ᵢ E εᵢ Xᵢ = 0` (display (4.28), p. 1417), and let `β̂ₙ(λ)` minimize
the Lasso objective `(2n)⁻¹ ∑ᵢ (Yᵢ - Xᵢᵀβ)² + λ ‖β‖₁` (display (4.29), p. 1418). Theorem 4.5
(p. 1419) assumes `‖β₀‖₀ ≤ k`, `max {‖Xᵢ(j)‖_{ψ_α}, ‖εᵢ‖_{ψ_ϑ}} ≤ K` with `0 < α ≤ 2`,
`1/γ = 1/α + 1/ϑ`, `n ≥ 2`, `k ≥ 1`, `σ² = max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0`, and the restricted
eigenvalue condition (4.30) `λ_min(Σₙ) ≥ 54 min_{1 ≤ s ≤ p} (Ξ_{n,s} + 32 k Ξ_{n,s} / s)` with
`Ξ_{n,s} = 14√2 √(Υ_{n,s} s log (36np/s) / n) + C_α K² s (log (2n)) ^ (2/α)
(s log (36np/s)) ^ (2/α) / n`. It asserts that with probability at least `1 - 3(np)⁻¹ - 3n⁻¹`,
for `λₙ = 14√2 σ √(log (np) / n) + C_γ K² (log (2n)) ^ (1/γ) (2 log (np)) ^ (1/γ) / n` (4.31),
`‖β̂ₙ(λₙ) - β₀‖₂ ≤ (84√2 / λ_min(Σₙ)) (σ √(k log (np) / n) + C_γ K² √k (log (np)) ^ (2/γ) / n)`.
The proof (pp. 1447–1448) combines display (E.3) with a deterministic Lasso bound (Lemma E.1)
that holds for every minimizer. It obtains (E.3) from Theorem 3.4 (p. 1399), a tail bound for
`‖n⁻¹ ∑ᵢ Xᵢ‖_∞` whose second term carries `(t + log q) ^ (1/γ*)` with `γ* = min {γ, 1}`; with
`t = log (np)` this gives the factor `(2 log (np)) ^ (1 / min {γ, 1})`, so the exponent `1/γ`
printed in (E.3) and (4.31) is justified only for `γ ≤ 1`.

## Main results

* `LassoFinalDisplay`: the final display of Theorem 4.5 with arbitrary constants `c₁`, `C₁` in
  `λₙ`, `c₂`, `C₂` in the error bound and `C'` in `Ξ_{n,s}`, under all hypotheses of the theorem;
  the paper's statement implies it with `c₁ = 14√2`, `C₁ = C_γ`, `c₂ = 84√2`,
  `C₂ = 84√2 C_γ` and `C' = C_α`.
* `not_lassoFinalDisplay`: for every `1 < γ < 2`, `c₁ > 0`, `C₁ ≥ 0` and all `c₂`, `C₂`, `C'`,
  `LassoFinalDisplay γ c₁ C₁ c₂ C₂ C'` is false. The counterexample has `p = 2` and satisfies
  (4.30) at `s = 2`.
* `LassoGradientDisplayMax`, `not_lassoGradientDisplayMax`: display (E.3) of the proof
  (p. 1447), `‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ ≤ 7√2 σ √(log (np) / n) + C_γ K² (log (2n)) ^ (1/γ)
  (2 log (np)) ^ (1/γ) / n` with probability at least `1 - 3(np)⁻¹`, with arbitrary constants
  and `σ²` the maximum over `j`, is false for every `1 < γ < 2` under the hypotheses of
  Theorem 4.5 with (4.30) at `s = 2`, by the same design.
* `exists_lasso_error_spike_paper`: the same kind of design with `a = b = 1` (so `γ = 1`)
  instantiates the case `γ ≤ 1`, which holds with the paper's constants `7√2`, `14√2`, `84√2`,
  with this library's `C_γ`, and (4.30) at some
  `s ≥ 2` (`meas_exists_lasso_error_gt_le_paper_rsc`): (4.30) holds at `s = 2` for all large
  `n`, and the probability bound is below `1`.

## The counterexample

`p = 2`, `α = 2`, `ϑ = 2γ / (2 - γ)`, `K = 2`, `k = 1`, `β₀ = 0`. The observations are i.i.d.;
each draws `(u, ξ, ξ')` uniformly from `{0, …, n - 1} × {±1} × {±1}`. A *spike* (`u = 0`,
probability `1/n`) has `X = (a ξ, 0)` and `ε = b`; otherwise `X = (ξ, ξ')` and `ε = 0`; here
`a = √(log n)` and `b = 2 (log n) ^ (1/ϑ)`, so `a b = 2 (log n) ^ (1/γ)`. Then
`‖X(j)‖_{ψ₂} ≤ 2`, `‖ε‖_{ψ_ϑ} ≤ 2`, `E X ε = 0`, `σ² = a² b² / n` (attained at `j = 0`),
`Σₙ = diag ((a² + n - 1) / n, (n - 1) / n)`, so `λ_min(Σₙ) ≥ 1/2`, and `Υ_{n,2} ≤ 5` once
`(log n)² ≤ n`; (4.30) holds at `s = 2` for large `n`.

On the event that exactly `r` observations are spikes, all with `ξ = 1`, whose probability
`C(n, r) (2n)⁻ʳ (1 - 1/n) ^ (n - r)` exceeds `3/(np) + 3/n` once `n ≥ 13 (4r) ^ r`, one has
`n⁻¹ ∑ᵢ Xᵢ(0) εᵢ = r a b / n` and `n⁻¹ ∑ᵢ Xᵢ(1) εᵢ = 0`. Comparing the objective at a
minimizer with its value at a point `(t, 0)` shows that every minimizer is at distance more
than the printed bound from `β₀` when `r ≈ M (log (2n)) ^ (1/γ)` with `M` large in terms of the
constants: the gradient `r a b / n` is then of order `M (log n) ^ (2/γ) / n`, while `λₙ` and the
bound are `O((log n) ^ (2/γ) / n)` with constants not depending on `M`, because
`1/γ > 1/2`. Since `1/γ < 1`, `(4r) ^ r = n ^ {o(1)}`, so `n ≥ 13 (4r) ^ r` holds for large
`n`; this is where `γ > 1` is used. Thus `r ≍ (log n) ^ (1/γ)` simultaneous spikes, an event of
probability `n ^ {-o(1)}`, push the gradient beyond the paper's rate.

## Implementation notes

* `λ_min(Σₙ)` is replaced by any `κ > 0` with `θᵀ Σₙ θ ≥ κ ‖θ‖₂²`, `Υ_{n,s}` by any upper bound
  `Υ`, and the minimum in (4.30) by its value at one `s`; each weakens the hypotheses or the
  conclusion, so the paper's statement implies `LassoFinalDisplay`.
* The failure event is that a Lasso minimizer exists and every minimizer violates the bound,
  so the refutation also covers the weaker claim that some minimizer satisfies it.
* `not_lassoFinalDisplay` requires `c₁ > 0` and `C₁ ≥ 0`, so that `λₙ > 0` and a minimizer
  exists; the paper's constants satisfy this.
* The final display of Theorem 4.6 for `α > 1` is refuted (with the moment order `r` growing
  with `n`; open for fixed `r`) in `EmpiricalProcess.Literature.SubWeibullLassoMomentFinalDisplay`.
* Not formalized here: Theorem 4.5 when the minimum in (4.30) is attained only at `s = 1`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Real ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace LassoSpikeExample

/-- The Lasso objective with a positive penalty attains its minimum: it is continuous and
exceeds its value at `0` outside the `ℓ^∞` ball of radius `F(0) / λ`. -/
private theorem exists_isMin_lassoObjective {n p : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ β : Fin p → ℝ, ∀ β', lassoObjective X Y lam β ≤ lassoObjective X Y lam β' := by
  set F := lassoObjective X Y lam with hF
  have hF0 : 0 ≤ F 0 := by
    rw [hF]; unfold lassoObjective; positivity
  have hcont : Continuous F := by
    rw [hF]; unfold lassoObjective
    have : ∀ i, Continuous fun β : Fin p → ℝ => X i ⬝ᵥ β := fun i =>
      continuous_const.dotProduct continuous_id
    fun_prop
  set R := F 0 / lam with hR
  have hR0 : 0 ≤ R := div_nonneg hF0 hlam.le
  obtain ⟨β, hβ, hmin⟩ := (isCompact_closedBall (0 : Fin p → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hcont.continuousOn
  refine ⟨β, fun β' => ?_⟩
  by_cases hβ' : β' ∈ Metric.closedBall (0 : Fin p → ℝ) R
  · exact hmin hβ'
  · have h0 : F β ≤ F 0 := hmin (Metric.mem_closedBall_self hR0)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hβ'
    have hnorm : ‖β'‖ ≤ ∑ j, |β' j| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun j => |β' j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h1 : lam * ∑ j, |β' j| ≤ F β' := by
      rw [hF]; unfold lassoObjective
      have : 0 ≤ (∑ i, (Y i - X i ⬝ᵥ β') ^ 2) / (2 * n) := by positivity
      linarith
    have h2 : F 0 < lam * ∑ j, |β' j| := by
      have : F 0 = lam * R := by rw [hR]; field_simp
      rw [this]
      exact mul_lt_mul_of_pos_left (hβ'.trans_le hnorm) hlam
    linarith

/-- A deterministic lower bound for every Lasso minimizer with two covariates. Write
`S = ∑ᵢ Xᵢ(0)²` and `G = n⁻¹ ∑ᵢ Xᵢ(0) Yᵢ`, and suppose `∑ᵢ Xᵢ(1) Yᵢ = 0`. If
`2 (S / n) B < G - λ`, then every minimizer `β` of the Lasso objective with penalty `λ ≥ 0`
has `‖β‖₂ > B`. Proof: the objective is at least `F(0) - |β(0)| (G - λ)` everywhere and equals
`F(0) - n (G - λ)² / (2S)` at `(n (G - λ) / S, 0)`, so `|β(0)| ≥ n (G - λ) / (2S)`. -/
private theorem lasso_two_far {n : ℕ} (hn : 0 < n) (X : Fin n → Fin 2 → ℝ) (Y : Fin n → ℝ)
    {lam B : ℝ} (hlam : 0 ≤ lam) (hB : 0 ≤ B) (h1 : ∑ i, X i 1 * Y i = 0)
    (hS : 0 < ∑ i, X i 0 ^ 2)
    (hfar : 2 * ((∑ i, X i 0 ^ 2) / n) * B < (∑ i, X i 0 * Y i) / n - lam)
    {β : Fin 2 → ℝ} (hmin : ∀ β', lassoObjective X Y lam β ≤ lassoObjective X Y lam β') :
    B < √(β ⬝ᵥ β) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set S := ∑ i, X i 0 ^ 2 with hSdef
  set G := (∑ i, X i 0 * Y i) / n with hG
  set D := G - lam with hD
  have hSn : 0 ≤ 2 * (S / n) * B := by positivity
  have hD0 : 0 < D := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hdot : ∀ (v : Fin 2 → ℝ) i, X i ⬝ᵥ v = X i 0 * v 0 + X i 1 * v 1 := by
    intro v i; simp [dotProduct, Fin.sum_univ_two]
  have hl1 : ∀ v : Fin 2 → ℝ, ∑ j, |v j| = |v 0| + |v 1| := by
    intro v; simp [Fin.sum_univ_two]
  have hG' : (∑ i, X i 0 * Y i) = G * n := by rw [hG]; field_simp
  set F0 := (∑ i, Y i ^ 2) / (2 * n) with hF0
  -- lower bound for every `β`
  have hlow : F0 - |β 0| * D ≤ lassoObjective X Y lam β := by
    unfold lassoObjective
    rw [hl1]
    have hsum : ∑ i, (Y i ^ 2 - 2 * Y i * (X i 0 * β 0 + X i 1 * β 1)) ≤
        ∑ i, (Y i - X i ⬝ᵥ β) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hdot]
      nlinarith [sq_nonneg (X i 0 * β 0 + X i 1 * β 1)]
    have heq : ∑ i, (Y i ^ 2 - 2 * Y i * (X i 0 * β 0 + X i 1 * β 1)) =
        ∑ i, Y i ^ 2 - 2 * β 0 * ∑ i, X i 0 * Y i - 2 * β 1 * ∑ i, X i 1 * Y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq, h1, hG'] at hsum
    have h2 : (∑ i, Y i ^ 2 - 2 * β 0 * (G * n) - 2 * β 1 * 0) / (2 * n) ≤
        (∑ i, (Y i - X i ⬝ᵥ β) ^ 2) / (2 * n) := by gcongr
    have e : (∑ i, Y i ^ 2 - 2 * β 0 * (G * n) - 2 * β 1 * 0) / (2 * n) = F0 - β 0 * G := by
      rw [hF0]; field_simp; ring
    rw [e] at h2
    have h3 : β 0 * G ≤ |β 0| * G := mul_le_mul_of_nonneg_right (le_abs_self _) hG0
    have h4 : 0 ≤ lam * |β 1| := mul_nonneg hlam (abs_nonneg _)
    have e2 : |β 0| * D = |β 0| * G - lam * |β 0| := by rw [hD]; ring
    rw [e2]
    nlinarith
  -- the value at `(t, 0)`
  set t := D * n / S with ht
  have ht0 : 0 ≤ t := by positivity
  have hval : lassoObjective X Y lam ![t, 0] = F0 - D ^ 2 * n / (2 * S) := by
    unfold lassoObjective
    rw [hl1]
    have hsq : ∀ i, (Y i - X i ⬝ᵥ ![t, 0]) ^ 2 = Y i ^ 2 - 2 * t * (X i 0 * Y i) +
        t ^ 2 * X i 0 ^ 2 := by
      intro i; rw [hdot]; simp; ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hG', ← hSdef]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, add_zero, abs_of_nonneg ht0]
    rw [hF0, ht, hD]
    field_simp
    ring
  have hle := (hmin ![t, 0]).trans_eq hval
  have hb0 : D * n / (2 * S) ≤ |β 0| := by
    have h5 : D ^ 2 * n / (2 * S) ≤ |β 0| * D := by linarith
    have e : D ^ 2 * n / (2 * S) = (D * n / (2 * S)) * D := by ring
    rw [e] at h5
    exact le_of_mul_le_mul_right h5 hD0
  have hBlt : B < D * n / (2 * S) := by
    rw [lt_div_iff₀ (by positivity)]
    have : 2 * (S / n) * B * n = B * (2 * S) := by field_simp
    nlinarith
  have hsqrt : |β 0| ≤ √(β ⬝ᵥ β) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (β 1)]
  linarith

/-- `3 / (2n) + 3 / n < C(n, r) (2n)⁻ʳ (1 - 1/n) ^ (n - r)` when `r ≥ 1` and
`n ≥ 13 (4r) ^ r`. -/
private theorem spike_prob_lower {n r : ℕ} (hr : 1 ≤ r) (hn : 13 * (4 * r : ℝ) ^ r ≤ n) :
    3 / (n * 2) + 3 / n < (n.choose r : ℝ) * (1 / (2 * n)) ^ r * ((n - 1) / n) ^ (n - r) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h4r : 4 * (r : ℝ) ≤ (4 * r) ^ r := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 4 * r) hr
    simpa using this
  have hn52 : 52 * (r : ℝ) ≤ n := by nlinarith
  have hrn : r ≤ n := by exact_mod_cast (show (r : ℝ) ≤ n by linarith)
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  -- the binomial coefficient
  have hch := Nat.pow_le_choose (α := ℝ) r n
  have hsub : ((n + 1 - r : ℕ) : ℝ) = n + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub] at hch
  have hfact : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hfact0 : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hhalf : (n : ℝ) / 2 ≤ n + 1 - r := by linarith
  have hc1 : 1 / (4 * (r : ℝ)) ^ r ≤ (n.choose r : ℝ) * (1 / (2 * n)) ^ r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hch (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ hfact0]
    calc 1 / (4 * (r : ℝ)) ^ r * r.factorial ≤ 1 / (4 * (r : ℝ)) ^ r * (r : ℝ) ^ r := by
          gcongr
      _ = (1 / 4 : ℝ) ^ r := by
          rw [div_mul_eq_mul_div, one_mul, ← div_pow]
          congr 1
          field_simp
      _ = ((n : ℝ) / 2 * (1 / (2 * n))) ^ r := by
          congr 1
          field_simp
          ring
      _ = ((n : ℝ) / 2) ^ r * (1 / (2 * n)) ^ r := mul_pow _ _ _
      _ ≤ (n + 1 - r) ^ r * (1 / (2 * n)) ^ r := by gcongr
  -- the probability that no other row is a spike
  have hc2 : Real.exp (-1) ≤ (((n : ℝ) - 1) / n) ^ (n - r) := by
    have hq0 : (0 : ℝ) < ((n : ℝ) - 1) / n := by
      apply div_pos <;> linarith
    have hq1 : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    have hmono : (((n : ℝ) - 1) / n) ^ (n - 1) ≤ (((n : ℝ) - 1) / n) ^ (n - r) :=
      pow_le_pow_of_le_one hq0.le hq1 (by omega)
    refine le_trans ?_ hmono
    have hm : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hm0 : (0 : ℝ) < n - 1 := by linarith
    have hexp : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
      calc (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) ^ (n - 1) := by
            gcongr
            linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
        _ = Real.exp 1 := by
            rw [← Real.exp_natCast_mul, hm]
            congr 1
            field_simp
    have hrecip : ((n : ℝ) - 1) / n = (1 + 1 / ((n : ℝ) - 1))⁻¹ := by
      field_simp
      ring
    rw [hrecip, inv_pow, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hprod : Real.exp (-1) / (4 * (r : ℝ)) ^ r ≤
      (n.choose r : ℝ) * (1 / (2 * n)) ^ r * ((n - 1) / n) ^ (n - r) := by
    have := mul_le_mul hc1 hc2 (by positivity) (by positivity)
    calc Real.exp (-1) / (4 * (r : ℝ)) ^ r = 1 / (4 * (r : ℝ)) ^ r * Real.exp (-1) := by ring
      _ ≤ _ := this
  refine lt_of_lt_of_le ?_ hprod
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h13 : 13 / (n : ℝ) ≤ 1 / (4 * (r : ℝ)) ^ r := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    linarith
  have hlt : 3 / ((n : ℝ) * 2) + 3 / n < Real.exp (-1) * (13 / n) := by
    rw [Real.exp_neg]
    have e1 : 3 / ((n : ℝ) * 2) + 3 / n = 9 / 2 * (1 / n) := by field_simp; ring
    have e2 : (Real.exp 1)⁻¹ * (13 / n) = 13 / Real.exp 1 * (1 / n) := by field_simp
    rw [e1, e2]
    have : (9 : ℝ) / 2 < 13 / Real.exp 1 := by
      rw [lt_div_iff₀ he0]; linarith
    exact mul_lt_mul_of_pos_right this (by positivity)
  calc 3 / ((n : ℝ) * 2) + 3 / n < Real.exp (-1) * (13 / n) := hlt
    _ ≤ Real.exp (-1) * (1 / (4 * (r : ℝ)) ^ r) := by gcongr
    _ = Real.exp (-1) / (4 * (r : ℝ)) ^ r := by ring

/-- The choice `r ≤ (M + 1) L ^ q` with `L = log (2n) ≥ A ^ (1/δ)` gives
`13 (4r) ^ r ≤ n` and `r ≤ log n`. -/
private theorem spike_count_le {q δ M A L : ℝ} {n r : ℕ} (hq0 : 0 < q) (hq1 : q < 1)
    (hδ : δ = (1 - q) / 2) (hM1 : 1 ≤ M)
    (hA : A = (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) + 4) (hn0 : (0 : ℝ) < n)
    (hL : L = Real.log (2 * n)) (hLA : A ^ (1 / δ) ≤ L) (hr1 : (1 : ℝ) ≤ r)
    (hr3 : (r : ℝ) ≤ (M + 1) * L ^ q) :
    13 * (4 * r : ℝ) ^ r ≤ n ∧ (r : ℝ) ≤ Real.log n := by
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hqδ : q + δ + δ = 1 := by rw [hδ]; ring
  have hlogM : 0 ≤ Real.log (4 * (M + 1)) := Real.log_nonneg (by linarith)
  have hA4 : 4 ≤ A := by
    have : 0 ≤ (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) := by positivity
    linarith
  have hAL : A ≤ A ^ (1 / δ) := by
    have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0, hδ]; linarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ A) h1
  have hL0 : 0 < L := by linarith
  have hLq1 : 1 ≤ L ^ q := Real.one_le_rpow (by linarith) hq0.le
  have hr0 : (0 : ℝ) < r := by linarith
  have hlog4r : Real.log (4 * r) ≤ Real.log (4 * (M + 1)) + L ^ δ / δ := by
    have h1 : Real.log (4 * r) ≤ Real.log (4 * (M + 1) * L ^ q) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by positivity : 4 * (M + 1) ≠ 0) (by positivity : L ^ q ≠ 0),
      Real.log_rpow hL0] at h1
    have h2 : q * Real.log L ≤ Real.log L :=
      mul_le_of_le_one_left (Real.log_nonneg (by linarith)) hq1.le
    have h3 := Real.log_le_rpow_div hL0.le hδ0
    linarith
  have hlog4r0 : 0 ≤ Real.log (4 * r) := Real.log_nonneg (by linarith)
  have hLqδ : L ^ q ≤ L ^ (q + δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hLqδ1 : 1 ≤ L ^ (q + δ) := le_trans hLq1 hLqδ
  have hsplit : L ^ q * L ^ δ = L ^ (q + δ) := (Real.rpow_add hL0 q δ).symm
  have hsplit2 : L ^ (q + δ) * L ^ δ = L := by
    rw [← Real.rpow_add hL0, hqδ, Real.rpow_one]
  have hrlog : r * Real.log (4 * r) ≤ (A - 4) * L ^ (q + δ) := by
    calc r * Real.log (4 * r) ≤ ((M + 1) * L ^ q) * (Real.log (4 * (M + 1)) + L ^ δ / δ) :=
          mul_le_mul hr3 hlog4r hlog4r0 (by positivity)
      _ = (M + 1) * (Real.log (4 * (M + 1)) * L ^ q + L ^ (q + δ) / δ) := by
          rw [← hsplit]; ring
      _ ≤ (M + 1) * (Real.log (4 * (M + 1)) * L ^ (q + δ) + L ^ (q + δ) / δ) := by gcongr
      _ = (A - 4) * L ^ (q + δ) := by rw [hA]; ring
  have hAδ : A ≤ L ^ δ := by
    calc A = (A ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ L ^ δ := Real.rpow_le_rpow (by positivity) hLA hδ0.le
  have hAL' : A * L ^ (q + δ) ≤ L := by
    calc A * L ^ (q + δ) ≤ L ^ δ * L ^ (q + δ) := by gcongr
      _ = L := by rw [mul_comm, hsplit2]
  have hlog13 : Real.log 13 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h27
    linarith
  have hlogn : L - 1 ≤ Real.log n := by
    have : L = Real.log 2 + Real.log n := by rw [hL, Real.log_mul (by norm_num) hn0.ne']
    have := Real.log_two_lt_d9
    linarith
  have hlogsum : Real.log 13 + r * Real.log (4 * r) ≤ Real.log n := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) hn0, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    exact hlogsum
  · have h4 : 1 ≤ Real.log (4 * r) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith
    have : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num)
    nlinarith

/-- The gradient `2 r ℓ ^ (1/γ)` dominates the penalty and four times the error bound when
`r ≥ M L ^ (1/γ)`, `1/2 < 1/γ < 1` and `L ≤ 2ℓ`. -/
private theorem spike_main_ineq {γ q M L ℓ r : ℝ} (hq : q = 1 / γ) (hq0 : 0 < q) (hq1 : q < 1)
    (hq2 : 1 / 2 < q) (c₁ C₁ c₂ C₂ : ℝ) (hM : M = |c₁| + 8 * |c₂| + 8 * |C₁| + 32 * |C₂| + 1)
    (hL1 : 1 ≤ L) (hℓ0 : 0 < ℓ) (hL2ℓ : L ≤ 2 * ℓ) (hr1 : M * L ^ q ≤ r) :
    (|c₁| + 8 * |c₂|) * (2 * ℓ ^ (1 / γ)) * √L +
        (4 * |C₁| * 2 ^ (1 / γ) + 32 * |C₂|) * L ^ (2 / γ) < 2 * ℓ ^ (1 / γ) * r := by
  rw [← hq]
  have hL0 : 0 < L := by linarith
  have hsqrtL : √L ≤ L ^ q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hq2.le
  have h2q : (2 : ℝ) ^ q ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1.le
  have hP0 : 0 < 2 * ℓ ^ q := by positivity
  have hL2q : L ^ (2 / γ) ≤ L ^ q * (2 * ℓ ^ q) := by
    have e : L ^ (2 / γ) = L ^ q * L ^ q := by
      rw [← Real.rpow_add hL0]; congr 1; rw [hq]; ring
    rw [e]
    have : L ^ q ≤ 2 * ℓ ^ q := by
      calc L ^ q ≤ (2 * ℓ) ^ q := Real.rpow_le_rpow hL0.le hL2ℓ hq0.le
        _ = 2 ^ q * ℓ ^ q := Real.mul_rpow (by norm_num) hℓ0.le
        _ ≤ 2 * ℓ ^ q := by gcongr
    gcongr
  have hC1 := abs_nonneg C₁
  have hC2 := abs_nonneg C₂
  have hc1 := abs_nonneg c₁
  have hc2 := abs_nonneg c₂
  have hLq : 0 < L ^ q * (2 * ℓ ^ q) := by positivity
  calc (|c₁| + 8 * |c₂|) * (2 * ℓ ^ q) * √L + (4 * |C₁| * 2 ^ q + 32 * |C₂|) * L ^ (2 / γ)
      ≤ (|c₁| + 8 * |c₂|) * (2 * ℓ ^ q) * L ^ q +
        (4 * |C₁| * 2 + 32 * |C₂|) * (L ^ q * (2 * ℓ ^ q)) := by gcongr
    _ = (M - 1) * (L ^ q * (2 * ℓ ^ q)) := by rw [hM]; ring
    _ < M * (L ^ q * (2 * ℓ ^ q)) := by nlinarith
    _ = (M * L ^ q) * (2 * ℓ ^ q) := by ring
    _ ≤ r * (2 * ℓ ^ q) := by gcongr
    _ = 2 * ℓ ^ q * r := by ring

/-- Condition (4.30) at `s = 2`, `k = 1`, `p = 2`, `Υ = 5`, `K = 2`, `α = 2` with an arbitrary
constant `C'`: `54 (1 + 32/2) Ξ_{n,2} ≤ 1/2` once `(log (2n))² / n` is small. -/
private theorem spike_rsc_condition {n : ℕ} {L η : ℝ} (C' : ℝ) (hn : (16 : ℝ) ≤ n)
    (hL : L = Real.log (2 * n)) (hη : η = 1 / (10 ^ 12 * (|C'| + 1))) (hLsq : L ^ 2 / n < η) :
    918 * rscLevelMarginalPaper 2 C' n 2 5 2 2 ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have h36 : Real.log (36 * n * 2 / 2) ≤ 2 * L := by
    rw [hL, ← Real.log_rpow (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_num; nlinarith)
  have h360 : 0 ≤ Real.log (36 * n * 2 / 2) := Real.log_nonneg (by nlinarith)
  have hLn' : L / n ≤ η := by
    have : L / n ≤ L ^ 2 / n := by gcongr; nlinarith
    linarith
  have hC := abs_nonneg C'
  unfold rscLevelMarginalPaper
  simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.cast_ofNat]
  rw [← hL]
  have t1 : 14 * √2 * √(5 * 2 * Real.log (36 * n * 2 / 2) / n) ≤ √(7840 * η) := by
    have e : 14 * √2 * √(5 * 2 * Real.log (36 * n * 2 / 2) / n) =
        √(14 ^ 2 * (2 * (5 * 2 * Real.log (36 * n * 2 / 2) / n))) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by norm_num)]
      ring
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : Real.log (36 * n * 2 / 2) / n ≤ 2 * (L / n) := by
      rw [mul_div_assoc']; gcongr
    calc (14 : ℝ) ^ 2 * (2 * (5 * 2 * Real.log (36 * n * 2 / 2) / n))
        = 3920 * (Real.log (36 * n * 2 / 2) / n) := by ring
      _ ≤ 3920 * (2 * (L / n)) := by gcongr
      _ ≤ 7840 * η := by linarith
  have t2 : 918 * √(7840 * η) ≤ 1 / 4 := by
    have : √(7840 * η) ≤ 1 / 3672 := by
      rw [show (1 : ℝ) / 3672 = √((1 / 3672) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      rw [hη, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have t3 : C' * 2 ^ 2 * 2 * L * (2 * Real.log (36 * n * 2 / 2)) / n ≤ 32 * |C'| * η := by
    calc C' * 2 ^ 2 * 2 * L * (2 * Real.log (36 * n * 2 / 2)) / n
        ≤ |C'| * 2 ^ 2 * 2 * L * (2 * (2 * L)) / n := by
          gcongr
          · exact le_abs_self C'
      _ = 32 * |C'| * (L ^ 2 / n) := by ring
      _ ≤ 32 * |C'| * η := by gcongr
  have t4 : 918 * (32 * |C'| * η) ≤ 1 / 4 := by
    rw [hη, mul_one_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- Parameters `n`, `r` of the counterexample for `1 < γ < 2` and given constants. -/
private theorem exists_spikeParams {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (c₁ C₁ c₂ C₂ C' : ℝ) :
    ∃ n r : ℕ, 16 ≤ n ∧ 1 ≤ r ∧ 13 * (4 * r : ℝ) ^ r ≤ n ∧ Real.log n ^ 2 ≤ n ∧
      r * Real.log n ≤ n ∧
      (|c₁| + 8 * |c₂|) * (2 * Real.log n ^ (1 / γ)) * √(Real.log (2 * n)) +
          (4 * |C₁| * 2 ^ (1 / γ) + 32 * |C₂|) * Real.log (2 * n) ^ (2 / γ) <
        2 * Real.log n ^ (1 / γ) * r ∧
      918 * rscLevelMarginalPaper 2 C' n 2 5 2 2 ≤ 1 / 2 := by
  set q := 1 / γ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; exact hγ1
  have hq2 : 1 / 2 < q := by rw [hq, lt_div_iff₀ (by linarith)]; linarith
  set δ := (1 - q) / 2 with hδ
  set M := |c₁| + 8 * |c₂| + 8 * |C₁| + 32 * |C₂| + 1 with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg c₁; have := abs_nonneg c₂; have := abs_nonneg C₁
    have := abs_nonneg C₂; linarith
  set A := (M + 1) * (Real.log (4 * (M + 1)) + 1 / δ) + 4 with hA
  set η := 1 / (10 ^ 12 * (|C'| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have := abs_nonneg C'
    nlinarith
  have hLt : Tendsto (fun n : ℕ => Real.log (2 * n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hsq : Tendsto (fun n : ℕ => Real.log (2 * n) ^ 2 / (2 * n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    refine h.congr fun n => ?_
    simp
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hLt.eventually_ge_atTop (A ^ (1 / δ))).and
    (hsq.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < η / 2)))).and
    (eventually_ge_atTop 16) |>.exists
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log (2 * n) with hL
  have hLsq : L ^ 2 / n < η := by
    have : L ^ 2 / n = 2 * (L ^ 2 / (2 * n)) := by field_simp
    rw [this]; linarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hℓ0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hℓL : Real.log n ≤ L := Real.log_le_log hn0 (by linarith)
  have hL2ℓ : L ≤ 2 * Real.log n := by
    rw [hL, ← Real.log_rpow hn0]
    exact Real.log_le_log (by positivity) (by norm_num; nlinarith)
  have hLn : L ^ 2 ≤ n := by
    have : L ^ 2 < η * n := by rwa [div_lt_iff₀ hn0] at hLsq
    nlinarith
  have hLq1 : 1 ≤ L ^ q := Real.one_le_rpow hL1 hq0.le
  set r := ⌈M * L ^ q⌉₊ with hr
  have hr1 : M * L ^ q ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < M * L ^ q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr3 : (r : ℝ) ≤ (M + 1) * L ^ q := by linarith
  have hr_one : (1 : ℝ) ≤ r := le_trans (one_le_mul_of_one_le_of_one_le hM1 hLq1) hr1
  obtain ⟨h13, hrℓ⟩ := spike_count_le hq0 hq1 hδ hM1 hA hn0 hL hn1 hr_one hr3
  refine ⟨n, r, hn3, by exact_mod_cast hr_one, h13, ?_, ?_,
    spike_main_ineq hq hq0 hq1 hq2 c₁ C₁ c₂ C₂ hM hL1 hℓ0 hL2ℓ hr1,
    spike_rsc_condition C' hnr hL hη hLsq⟩
  · nlinarith
  · nlinarith

section Design

/-- The sign `±1` of a bit. -/
def bitSign (x : Fin 2) : ℝ := if x = 0 then 1 else -1

private theorem bitSign_sq (x : Fin 2) : bitSign x ^ 2 = 1 := by
  unfold bitSign; split_ifs <;> norm_num

private theorem abs_bitSign (x : Fin 2) : |bitSign x| = 1 := by
  unfold bitSign; split_ifs <;> norm_num

variable (n : ℕ) [NeZero n]

/-- One observation: a label `u ∈ {0, …, n - 1}` (a spike when `u = 0`) and two sign bits. -/
abbrev SpikeCell := Fin n × Fin 2 × Fin 2

/-- The uniform law of one observation. -/
noncomputable abbrev spikeCellLaw : Measure (SpikeCell n) := uniformOn univ

/-- The law of `n` independent observations. -/
noncomputable abbrev spikeLaw : Measure (Fin n → SpikeCell n) :=
  Measure.pi fun _ : Fin n => spikeCellLaw n

/-- The covariate vector: `(a ξ, 0)` on a spike and `(ξ, ξ')` otherwise. -/
noncomputable def spikeCov (a : ℝ) (t : SpikeCell n) : Fin 2 → ℝ :=
  ![if t.1 = 0 then a * bitSign t.2.1 else bitSign t.2.1, if t.1 = 0 then 0 else bitSign t.2.2]

/-- The error: `b` on a spike and `0` otherwise. -/
noncomputable def spikeErr (b : ℝ) (t : SpikeCell n) : ℝ := if t.1 = 0 then b else 0

/-- Integrals under the uniform law of one observation, split at the spike label `u = 0`. -/
private theorem integral_spikeCellLaw (f : SpikeCell n → ℝ) {A B : ℝ}
    (hA : ∑ x : Fin 2, ∑ y : Fin 2, f (0, x, y) = A)
    (hB : ∀ u : Fin n, u ≠ 0 → ∑ x : Fin 2, ∑ y : Fin 2, f (u, x, y) = B) :
    ∫ t, f t ∂spikeCellLaw n = (A + (n - 1) * B) / (4 * n) := by
  have hreal : ∀ t : SpikeCell n, (spikeCellLaw n).real {t} = 1 / (4 * n) := by
    intro t
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div]
    simp [Fintype.card_prod]
    ring
  rw [integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)), hA,
    Finset.sum_congr rfl fun u hu => hB u (Finset.ne_of_mem_erase hu), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (NeZero.one_le)]
  push_cast
  ring

/-- `E X(j) ε = 0`. -/
private theorem integral_cov_mul_err (a b : ℝ) (j : Fin 2) :
    ∫ t, spikeCov n a t j * spikeErr n b t ∂spikeCellLaw n = 0 := by
  rw [integral_spikeCellLaw n _ (A := 0) (B := 0)]
  · ring
  · fin_cases j <;> simp [spikeCov, spikeErr, Fin.sum_univ_two, bitSign]
  · intro u hu; fin_cases j <;> simp [spikeCov, spikeErr, hu]

/-- `E (X(j) ε)² = a² b² / n` for `j = 0` and `0` for `j = 1`. -/
private theorem integral_cov_mul_err_sq (a b : ℝ) (j : Fin 2) :
    ∫ t, (spikeCov n a t j * spikeErr n b t) ^ 2 ∂spikeCellLaw n =
      if j = 0 then a ^ 2 * b ^ 2 / n else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  fin_cases j
  · rw [integral_spikeCellLaw n _ (A := 4 * a ^ 2 * b ^ 2) (B := 0)]
    · simp; field_simp
    · simp [spikeCov, spikeErr, bitSign]; ring
    · intro u hu; simp [spikeCov, spikeErr, hu]
  · rw [integral_spikeCellLaw n _ (A := 0) (B := 0)]
    · simp
    · simp [spikeCov, spikeErr]
    · intro u hu; simp [spikeCov, spikeErr, hu]

/-- `E X Xᵀ = diag ((a² + n - 1) / n, (n - 1) / n)`. -/
private theorem integral_cov_mul_cov (a : ℝ) (j l : Fin 2) :
    ∫ t, spikeCov n a t j * spikeCov n a t l ∂spikeCellLaw n =
      if j = l then (if j = 0 then (a ^ 2 + (n - 1)) / n else ((n : ℝ) - 1) / n) else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  fin_cases j <;> fin_cases l
  · rw [integral_spikeCellLaw n _ (A := 4 * a ^ 2) (B := 4)]
    · simp; field_simp
    · simp [spikeCov, Fin.sum_univ_two, bitSign]; ring
    · intro u hu; simp [spikeCov, Fin.sum_univ_two, hu, bitSign]; norm_num
  · rw [integral_spikeCellLaw n _ (A := 0) (B := 0)]
    · simp
    · simp [spikeCov]
    · intro u hu; simp [spikeCov, Fin.sum_univ_two, hu, bitSign]
  · rw [integral_spikeCellLaw n _ (A := 0) (B := 0)]
    · simp
    · simp [spikeCov]
    · intro u hu; simp [spikeCov, Fin.sum_univ_two, hu, bitSign]
  · rw [integral_spikeCellLaw n _ (A := 0) (B := 4)]
    · simp; field_simp
    · simp [spikeCov]
    · intro u hu; simp [spikeCov, Fin.sum_univ_two, hu, bitSign]; norm_num

/-- The pointwise bound `(xᵀθ)² ≤ a²` on a spike row and `≤ 2` otherwise, for `θᵀθ ≤ 1`. -/
private theorem sq_cov_dot_le (a : ℝ) (t : SpikeCell n) {θ : Fin 2 → ℝ} (hθ : θ ⬝ᵥ θ ≤ 1) :
    (spikeCov n a t ⬝ᵥ θ) ^ 2 ≤ if t.1 = 0 then a ^ 2 else 2 := by
  have hθ' : θ 0 ^ 2 + θ 1 ^ 2 ≤ 1 := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hθ
  have hs := bitSign_sq t.2.1
  have hs' := bitSign_sq t.2.2
  simp only [dotProduct, Fin.sum_univ_two, spikeCov, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs with h
  · simp only [zero_mul, add_zero]
    have : (a * bitSign t.2.1 * θ 0) ^ 2 = a ^ 2 * θ 0 ^ 2 := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [this]
    nlinarith [sq_nonneg a, sq_nonneg (θ 1)]
  · nlinarith [sq_nonneg (bitSign t.2.1 * θ 1 - bitSign t.2.2 * θ 0)]

/-- The covariates of observation `i`. -/
noncomputable def spikeX (a : ℝ) (i : Fin n) (ω : Fin n → SpikeCell n) : Fin 2 → ℝ :=
  spikeCov n a (ω i)

/-- The error of observation `i`. -/
noncomputable def spikeE (b : ℝ) (i : Fin n) (ω : Fin n → SpikeCell n) : ℝ := spikeErr n b (ω i)

/-- Integrals of a function of one observation. -/
private theorem integral_spikeLaw_comp (i : Fin n) (f : SpikeCell n → ℝ) :
    ∫ ω, f (ω i) ∂spikeLaw n = ∫ t, f t ∂spikeCellLaw n :=
  integral_comp_eval (μ := fun _ : Fin n => spikeCellLaw n) (i := i)
    (measurable_of_finite f).aestronglyMeasurable

private theorem lintegral_spikeLaw_comp (i : Fin n) (f : SpikeCell n → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∫⁻ ω, ENNReal.ofReal (f (ω i)) ∂spikeLaw n = ENNReal.ofReal (∫ t, f t ∂spikeCellLaw n) := by
  rw [← integral_spikeLaw_comp n i f]
  exact (ofReal_integral_eq_lintegral_ofReal (f := fun ω : Fin n → SpikeCell n => f (ω i))
    Integrable.of_finite (ae_of_all _ fun ω => hf (ω i))).symm

/-- `Var f ≤ E g²` for `0 ≤ f ≤ g`. -/
private theorem integral_sub_integral_sq_le (f g : SpikeCell n → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hfg : ∀ t, f t ≤ g t) :
    ∫ t, (f t - ∫ t', f t' ∂spikeCellLaw n) ^ 2 ∂spikeCellLaw n ≤
      ∫ t, g t ^ 2 ∂spikeCellLaw n := by
  set c := ∫ t', f t' ∂spikeCellLaw n with hc
  have e : ∫ t, (f t - c) ^ 2 ∂spikeCellLaw n = ∫ t, f t ^ 2 ∂spikeCellLaw n - c ^ 2 := by
    have h1 : ∀ t, (f t - c) ^ 2 = f t ^ 2 - 2 * c * f t + c ^ 2 := fun t => by ring
    simp only [h1]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, ← hc]
    simp
    ring
  rw [e]
  have h2 : ∫ t, f t ^ 2 ∂spikeCellLaw n ≤ ∫ t, g t ^ 2 ∂spikeCellLaw n :=
    integral_mono Integrable.of_finite Integrable.of_finite fun t => by
      have := hf t; have := hfg t
      simp only
      nlinarith
  nlinarith [sq_nonneg c]

/-- `n⁻¹ ∑ᵢ Var((Xᵢᵀθ)²) ≤ (a⁴ + 4 (n - 1)) / n` for `θᵀθ ≤ 1`. -/
private theorem variance_sq_spikeX_le (a : ℝ) {θ : Fin 2 → ℝ} (hθ : θ ⬝ᵥ θ ≤ 1) :
    (∑ i, ∫ ω, ((spikeX n a i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (spikeX n a i ω' ⬝ᵥ θ) ^ 2 ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n ≤
      (a ^ 4 + 4 * (n - 1)) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hterm : ∀ i, ∫ ω, ((spikeX n a i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (spikeX n a i ω' ⬝ᵥ θ) ^ 2 ∂spikeLaw n) ^ 2 ∂spikeLaw n ≤
      (a ^ 4 + 4 * (n - 1)) / n := by
    intro i
    unfold spikeX
    rw [integral_spikeLaw_comp n i (fun t => (spikeCov n a t ⬝ᵥ θ) ^ 2)]
    rw [integral_spikeLaw_comp n i (fun t => ((spikeCov n a t ⬝ᵥ θ) ^ 2 -
      ∫ t', (spikeCov n a t' ⬝ᵥ θ) ^ 2 ∂spikeCellLaw n) ^ 2)]
    refine (integral_sub_integral_sq_le n (fun t => (spikeCov n a t ⬝ᵥ θ) ^ 2)
      (fun t => if t.1 = 0 then a ^ 2 else 2) (fun t => sq_nonneg _)
      (fun t => sq_cov_dot_le n a t hθ)).trans (le_of_eq ?_)
    rw [integral_spikeCellLaw n _ (A := 4 * a ^ 4) (B := 16)]
    · field_simp; ring
    · simp; ring
    · intro u hu; simp [hu]; norm_num
  rw [div_le_iff₀ hn]
  calc ∑ i, ∫ ω, ((spikeX n a i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (spikeX n a i ω' ⬝ᵥ θ) ^ 2 ∂spikeLaw n) ^ 2 ∂spikeLaw n
      ≤ ∑ _i : Fin n, (a ^ 4 + 4 * (n - 1)) / n := Finset.sum_le_sum fun i _ => hterm i
    _ = (a ^ 4 + 4 * (n - 1)) / n * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem exp_quarter_lt : Real.exp (1 / 4) < 13 / 10 := by
  have h := Real.exp_one_lt_d9
  have hz : 0 < Real.exp (1 / 4) := Real.exp_pos _
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [sq_nonneg (Real.exp (1 / 4) - 13 / 10), sq_nonneg (Real.exp (1 / 4)),
    sq_nonneg (Real.exp (1 / 4) + 13 / 10)]

/-- `‖X(0)‖_{ψ₂} ≤ 2` for `a = √(log n)`, `n ≥ 16`. -/
private theorem orliczNorm_spikeX_zero_le (hn : 16 ≤ n) (i : Fin n) :
    orliczNorm (psiExp 2) (fun ω => spikeX n √(Real.log n) i ω 0) (spikeLaw n) ≤
      ENNReal.ofReal 2 := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by simp]
  refine orliczNorm_le_of_lintegral (by norm_num) ?_
  have hf : ∀ t : SpikeCell n, 0 ≤ psiExp 2 (|spikeCov n √(Real.log n) t 0| / (2 : ℝ≥0)) :=
    fun t => psiExp_nonneg (by positivity)
  unfold spikeX
  rw [lintegral_spikeLaw_comp n i _ hf]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  set y := Real.exp (Real.log n / 4) with hy
  have hy4 : y ^ 4 = n := by
    rw [hy, ← Real.exp_natCast_mul]; norm_num; rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      Real.exp_log hn0]
  have hy0 : 0 < y := Real.exp_pos _
  have hyn : y ≤ n / 2 := by
    have hy2 : 2 ≤ y := by
      by_contra h
      have := pow_lt_pow_left₀ (not_le.1 h) hy0.le (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have h3 : 8 ≤ y ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hy2 3
      norm_num at this
      linarith
    rw [← hy4]
    nlinarith
  rw [integral_spikeCellLaw n _ (A := 4 * (y - 1)) (B := 4 * (Real.exp (1 / 4) - 1))]
  · rw [ENNReal.ofReal_le_one, div_le_one (by positivity)]
    have := exp_quarter_lt
    nlinarith
  · simp only [Fin.sum_univ_two, spikeCov, Matrix.cons_val_zero, ↓reduceIte, abs_mul,
      abs_bitSign, mul_one, NNReal.coe_ofNat, psiExp, Real.rpow_two]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hlog]
    norm_num
    ring
  · intro u hu
    simp only [Fin.sum_univ_two, spikeCov, Matrix.cons_val_zero, hu, ↓reduceIte, abs_bitSign,
      NNReal.coe_ofNat, psiExp, Real.rpow_two]
    norm_num
    ring

/-- `‖X(1)‖_{ψ_α} ≤ 2` for `α ≥ 1`. -/
private theorem orliczNorm_spikeX_one_le {α : ℝ} (hα : 1 ≤ α) (a : ℝ) (i : Fin n) :
    orliczNorm (psiExp α) (fun ω => spikeX n a i ω 1) (spikeLaw n) ≤ ENNReal.ofReal 2 :=
  LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one hα fun ω => by
    unfold spikeX spikeCov
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs
    · simp
    · rw [abs_bitSign]

/-- `‖ε‖_{ψ_ϑ} ≤ 2` for `b = 2 (log n) ^ (1/ϑ)`. -/
private theorem orliczNorm_spikeE_le {ϑ : ℝ} (hϑ : 0 < ϑ) (hn : 2 ≤ n) (i : Fin n) :
    orliczNorm (psiExp ϑ) (spikeE n (2 * Real.log n ^ (1 / ϑ)) i) (spikeLaw n) ≤
      ENNReal.ofReal 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by simp]
  refine orliczNorm_le_of_lintegral (by norm_num) ?_
  have hf : ∀ t : SpikeCell n,
      0 ≤ psiExp ϑ (|spikeErr n (2 * Real.log n ^ (1 / ϑ)) t| / (2 : ℝ≥0)) :=
    fun t => psiExp_nonneg (by positivity)
  unfold spikeE
  rw [lintegral_spikeLaw_comp n i _ hf]
  rw [integral_spikeCellLaw n _ (A := 4 * (n - 1)) (B := 0)]
  · rw [ENNReal.ofReal_le_one, div_le_one (by positivity)]
    nlinarith
  · have hb : |2 * Real.log n ^ (1 / ϑ)| / 2 = Real.log n ^ (1 / ϑ) := by
      rw [abs_of_nonneg (by positivity)]; ring
    have hpow : (Real.log n ^ (1 / ϑ)) ^ ϑ = Real.log n := by
      rw [← Real.rpow_mul hlog, one_div_mul_cancel hϑ.ne', Real.rpow_one]
    simp only [Fin.sum_univ_two, spikeErr, ↓reduceIte, NNReal.coe_ofNat, psiExp, hb, hpow,
      Real.exp_log hn0]
    ring
  · intro u hu
    simp [spikeErr, hu, psiExp, Real.zero_rpow hϑ.ne']

/-- The law of one row: the rows of `A` are spikes with sign `+`, the others are not spikes. -/
def spikeRowSet (A : Finset (Fin n)) (i : Fin n) : Set (SpikeCell n) :=
  if i ∈ A then {t | t.1 = 0 ∧ t.2.1 = 0} else {t | t.1 ≠ 0}

/-- Exactly `r` spike rows, all with sign `+`. -/
def spikeEvent (r : ℕ) : Set (Fin n → SpikeCell n) :=
  ⋃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r, Set.univ.pi (spikeRowSet n A)

/-- Probabilities of one observation, split at the spike label. -/
private theorem spikeCellLaw_apply (s : Set (SpikeCell n)) {A B : ℝ}
    (hA : ∑ x : Fin 2, ∑ y : Fin 2, s.indicator (1 : SpikeCell n → ℝ) (0, x, y) = A)
    (hB : ∀ u : Fin n, u ≠ 0 → ∑ x : Fin 2, ∑ y : Fin 2, s.indicator 1 (u, x, y) = B) :
    spikeCellLaw n s = ENNReal.ofReal ((A + (n - 1) * B) / (4 * n)) := by
  rw [← integral_spikeCellLaw n _ hA hB, integral_indicator_one (Set.toFinite s).measurableSet,
    ofReal_measureReal (measure_ne_top _ _)]

private theorem spikeCellLaw_spikeRowSet (A : Finset (Fin n)) (i : Fin n) :
    spikeCellLaw n (spikeRowSet n A i) =
      ENNReal.ofReal (if i ∈ A then 1 / (2 * n) else ((n : ℝ) - 1) / n) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold spikeRowSet
  split_ifs with hi
  · rw [spikeCellLaw_apply n _ (A := 2) (B := 0)]
    · congr 1; field_simp; ring
    · simp [Set.indicator_apply]
    · intro u hu; simp [hu]
  · rw [spikeCellLaw_apply n _ (A := 0) (B := 4)]
    · congr 1; field_simp; ring
    · simp
    · intro u hu; simp [hu]; norm_num

/-- `P(exactly r spikes, all with ξ = 1) = C(n, r) (2n)⁻ʳ (1 - 1/n) ^ (n - r)`. -/
private theorem spikeLaw_spikeEvent (r : ℕ) :
    spikeLaw n (spikeEvent n r) = ENNReal.ofReal ((n.choose r : ℝ) * (1 / (2 * n)) ^ r *
      (((n : ℝ) - 1) / n) ^ (n - r)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hdisj : ((Finset.univ : Finset (Fin n)).powersetCard r :
      Set (Finset (Fin n))).PairwiseDisjoint fun A => Set.univ.pi (spikeRowSet n A) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
    obtain ⟨i, hiA, hiB⟩ : ∃ i ∈ A, i ∉ B := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hAB (Finset.eq_of_subset_of_card_le h (by rw [hA.2, hB.2]))
    refine Set.disjoint_left.2 fun ω hωA hωB => ?_
    have h1 := hωA i (Set.mem_univ _)
    have h2 := hωB i (Set.mem_univ _)
    simp only [spikeRowSet, hiA, hiB, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    exact h2 h1.1
  unfold spikeEvent
  rw [measure_biUnion_finset hdisj fun A _ => (Set.toFinite _).measurableSet]
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      spikeLaw n (Set.univ.pi (spikeRowSet n A)) =
        ENNReal.ofReal ((1 / (2 * n)) ^ r * (((n : ℝ) - 1) / n) ^ (n - r)) := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [Measure.pi_pi]
    simp only [spikeCellLaw_spikeRowSet]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> positivity)]
    congr 1
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hA.2]
    · rw [Finset.filter_not, Finset.card_sdiff, Finset.filter_mem_eq_inter]
      simp [hA.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- `∑ᵢ Xᵢ(0) εᵢ = |A| a b` when the spikes are the rows of `A`, all with `ξ = 1`. -/
private theorem sum_spikeX_zero_mul_spikeE {A : Finset (Fin n)} {ω : Fin n → SpikeCell n}
    (hω : ω ∈ Set.univ.pi (spikeRowSet n A)) (a b : ℝ) :
    ∑ i, spikeX n a i ω 0 * spikeE n b i ω = A.card * (a * b) := by
  have h : ∀ i, spikeX n a i ω 0 * spikeE n b i ω = if i ∈ A then a * b else 0 := by
    intro i
    have hi := hω i (Set.mem_univ _)
    by_cases hiA : i ∈ A
    · simp only [spikeRowSet, hiA, ↓reduceIte, Set.mem_ofPred_eq] at hi
      simp [spikeX, spikeE, spikeCov, spikeErr, hi.1, hi.2, hiA, bitSign]
    · simp only [spikeRowSet, hiA, ↓reduceIte, Set.mem_ofPred_eq] at hi
      simp [spikeX, spikeE, spikeCov, spikeErr, hi, hiA]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

/-- `∑ᵢ Xᵢ(0)² = |A| a² + n - |A|` when the spikes are the rows of `A`. -/
private theorem sum_spikeX_zero_sq {A : Finset (Fin n)} {ω : Fin n → SpikeCell n}
    (hω : ω ∈ Set.univ.pi (spikeRowSet n A)) (a : ℝ) :
    ∑ i, spikeX n a i ω 0 ^ 2 = A.card * a ^ 2 + (n - A.card) := by
  have h : ∀ i, spikeX n a i ω 0 ^ 2 = 1 + if i ∈ A then a ^ 2 - 1 else 0 := by
    intro i
    have hi := hω i (Set.mem_univ _)
    by_cases hiA : i ∈ A
    · simp only [spikeRowSet, hiA, ↓reduceIte, Set.mem_ofPred_eq] at hi
      simp [spikeX, spikeCov, hi.1, hi.2, hiA, bitSign]
    · simp only [spikeRowSet, hiA, ↓reduceIte, Set.mem_ofPred_eq] at hi
      simp [spikeX, spikeCov, hi, hiA, bitSign_sq]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- `∑ᵢ Xᵢ(1) εᵢ = 0` always. -/
private theorem sum_spikeX_one_mul_spikeE (a b : ℝ) (ω : Fin n → SpikeCell n) :
    ∑ i, spikeX n a i ω 1 * spikeE n b i ω = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases h : (ω i).1 = 0 <;> simp [spikeX, spikeE, spikeCov, spikeErr, h]

/-- The pairs `(Xᵢ, εᵢ)` are independent. -/
private theorem iIndepFun_spike (a b : ℝ) :
    iIndepFun (fun i ω => (spikeX n a i ω, spikeE n b i ω)) (spikeLaw n) :=
  iIndepFun_pi (μ := fun _ : Fin n => spikeCellLaw n)
    (X := fun _ (t : SpikeCell n) => (spikeCov n a t, spikeErr n b t))
    fun _ => (measurable_of_finite _).aemeasurable

private theorem integral_spikeX_mul_spikeE (a b : ℝ) (i : Fin n) (j : Fin 2) :
    ∫ ω, spikeX n a i ω j * spikeE n b i ω ∂spikeLaw n = 0 :=
  (integral_spikeLaw_comp n i fun t => spikeCov n a t j * spikeErr n b t).trans
    (integral_cov_mul_err n a b j)

/-- `n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)` is `a² b² / n` for `j = 0` and `0` for `j = 1`. -/
private theorem variance_spikeX_mul_spikeE (a b : ℝ) (j : Fin 2) :
    (∑ i, ∫ ω, (spikeX n a i ω j * spikeE n b i ω -
        ∫ ω', spikeX n a i ω' j * spikeE n b i ω' ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n =
      if j = 0 then a ^ 2 * b ^ 2 / n else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : ∀ i, ∫ ω, (spikeX n a i ω j * spikeE n b i ω) ^ 2 ∂spikeLaw n =
      if j = 0 then a ^ 2 * b ^ 2 / n else 0 := fun i =>
    (integral_spikeLaw_comp n i fun t => (spikeCov n a t j * spikeErr n b t) ^ 2).trans
      (integral_cov_mul_err_sq n a b j)
  simp only [integral_spikeX_mul_spikeE, sub_zero, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · field_simp
  · simp

/-- `Σₙ = diag ((a² + n - 1) / n, (n - 1) / n)`. -/
private theorem averageGramMatrix_spikeX (a : ℝ) :
    averageGramMatrix (spikeLaw n) (spikeX n a) = fun j l =>
      if j = l then (if j = 0 then (a ^ 2 + (n - 1)) / n else ((n : ℝ) - 1) / n) else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  funext j l
  have h : ∀ i, ∫ ω, spikeX n a i ω j * spikeX n a i ω l ∂spikeLaw n =
      if j = l then (if j = 0 then (a ^ 2 + (n - 1)) / n else ((n : ℝ) - 1) / n) else 0 :=
    fun i => (integral_spikeLaw_comp n i fun t => spikeCov n a t j * spikeCov n a t l).trans
      (integral_cov_mul_cov n a j l)
  simp only [averageGramMatrix, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- `λ_min(Σₙ) ≥ (n - 1) / n`. -/
private theorem le_dotProduct_averageGramMatrix_spikeX (a : ℝ) (θ : Fin 2 → ℝ) :
    ((n : ℝ) - 1) / n * (θ ⬝ᵥ θ) ≤
      θ ⬝ᵥ averageGramMatrix (spikeLaw n) (spikeX n a) *ᵥ θ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [averageGramMatrix_spikeX]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one]
  have : 0 ≤ a ^ 2 / n * (θ 0 * θ 0) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have e : (a ^ 2 + (n - 1)) / n = a ^ 2 / n + ((n : ℝ) - 1) / n := by ring
  rw [e]
  nlinarith

end Design

/-- The penalty `λ`, the error bound and the gradient of the counterexample, with
`σ² = a² b² / n`, `a = √(log n)`, `b = 2 (log n) ^ (1/ϑ)`, `1/γ = 1/2 + 1/ϑ`. -/
private theorem spike_level_bounds {γ ϑ : ℝ} (hγ : γ⁻¹ = (2 : ℝ)⁻¹ + ϑ⁻¹) {n r : ℕ}
    (hn : (16 : ℝ) ≤ n) {c₁ C₁ c₂ C₂ σ2 lam B : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁)
    (hmain : (|c₁| + 8 * |c₂|) * (2 * Real.log n ^ (1 / γ)) * √(Real.log (2 * n)) +
        (4 * |C₁| * 2 ^ (1 / γ) + 32 * |C₂|) * Real.log (2 * n) ^ (2 / γ) <
      2 * Real.log n ^ (1 / γ) * r)
    (hσ : σ2 = √(Real.log n) ^ 2 * (2 * Real.log n ^ (1 / ϑ)) ^ 2 / n)
    (hlam : lam = c₁ * √σ2 * √(Real.log (n * 2) / n) +
      C₁ * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) / n)
    (hB : B = 2 * (|c₂| * (2 * Real.log n ^ (1 / γ)) * √(Real.log (2 * n)) +
      4 * |C₂| * Real.log (2 * n) ^ (2 / γ)) / n) :
    0 < lam ∧ 0 ≤ B ∧
      (c₂ * √σ2 * √(Real.log (n * 2) / n) + C₂ * 2 ^ 2 * Real.log (n * 2) ^ (2 / γ) / n) /
        (((n : ℝ) - 1) / n) ≤ B ∧
      2 * 2 * B < r * (√(Real.log n) * (2 * Real.log n ^ (1 / ϑ))) / n - lam := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hℓ : 0 < Real.log n := Real.log_pos (by linarith)
  have hL : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hn2 : Real.log (n * 2) = Real.log (2 * n) := by rw [mul_comm]
  rw [hn2] at hlam ⊢
  set ℓ := Real.log n with hℓdef
  set L := Real.log (2 * n) with hLdef
  set g := ℓ ^ (1 / γ) with hg
  have hg0 : 0 < g := by positivity
  have hsg : √ℓ * ℓ ^ (1 / ϑ) = g := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hℓ, hg]
    congr 1
    rw [one_div ϑ, one_div γ, hγ]
    norm_num
  have hσ' : σ2 = (2 * g) ^ 2 / n := by rw [hσ, ← hsg]; ring
  have hsn0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsσ : √σ2 * √(L / n) = 2 * g * √L / n := by
    rw [hσ', Real.sqrt_div (sq_nonneg _), Real.sqrt_div hL.le, Real.sqrt_sq (by positivity)]
    field_simp
    rw [Real.sq_sqrt hn0.le]
  set X := 2 * g * √L with hX
  have hX0 : 0 ≤ X := by positivity
  set Y := L ^ (2 / γ) with hY
  have hY0 : 0 ≤ Y := by positivity
  set Z := (2 : ℝ) ^ (1 / γ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hLL : L ^ (1 / γ) * (2 * L) ^ (1 / γ) = Z * Y := by
    rw [Real.mul_rpow (by norm_num) hL.le, hY, hZ, mul_left_comm, ← Real.rpow_add hL]
    congr 2; ring
  have hlam' : lam = (c₁ * X + 4 * C₁ * Z * Y) / n := by
    rw [hlam, mul_assoc c₁, hsσ, mul_assoc (C₁ * 2 ^ 2), hLL]
    field_simp
    ring
  have hN : c₂ * √σ2 * √(L / n) + C₂ * 2 ^ 2 * Y / n = (c₂ * X + 4 * C₂ * Y) / n := by
    rw [mul_assoc c₂, hsσ]
    field_simp
    ring
  have hB' : B = 2 * (|c₂| * X + 4 * |C₂| * Y) / n := by rw [hB, hX]; ring
  have hc2 := abs_nonneg c₂
  have hC2 := abs_nonneg C₂
  have hB0 : 0 ≤ B := by rw [hB']; positivity
  refine ⟨?_, hB0, ?_, ?_⟩
  · rw [hlam']
    have : 0 < c₁ * X := mul_pos hc₁ (by positivity)
    positivity
  · rw [hN]
    have hκ : 1 / 2 ≤ ((n : ℝ) - 1) / n := by
      rw [le_div_iff₀ hn0]; linarith
    have hκ0 : 0 < ((n : ℝ) - 1) / n := by linarith
    rw [div_le_iff₀ hκ0]
    have h1 : c₂ * X ≤ |c₂| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    have h2 : C₂ * Y ≤ |C₂| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0
    have h3 : (c₂ * X + 4 * C₂ * Y) / n ≤ B / 2 := by
      calc (c₂ * X + 4 * C₂ * Y) / n ≤ (|c₂| * X + 4 * |C₂| * Y) / n :=
            div_le_div_of_nonneg_right (by linarith) hn0.le
        _ = B / 2 := by rw [hB']; ring
    calc (c₂ * X + 4 * C₂ * Y) / n ≤ B / 2 := h3
      _ = B * (1 / 2) := by ring
      _ ≤ B * (((n : ℝ) - 1) / n) := mul_le_mul_of_nonneg_left hκ hB0
  · have hc1 : c₁ * X ≤ |c₁| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    have hC1 : C₁ = |C₁| := (abs_of_nonneg hC₁).symm
    have hmain' : (|c₁| + 8 * |c₂|) * X + (4 * |C₁| * Z + 32 * |C₂|) * Y < r * (2 * g) := by
      rw [hX]; linarith
    have hpos : 0 < (r * (2 * g) - 8 * (|c₂| * X + 4 * |C₂| * Y) - (c₁ * X + 4 * C₁ * Z * Y))
        / n := by
      apply div_pos _ hn0
      rw [hC1]
      linarith
    have e : (r : ℝ) * (√ℓ * (2 * ℓ ^ (1 / ϑ))) / n - lam - 2 * 2 * B =
        (r * (2 * g) - 8 * (|c₂| * X + 4 * |C₂| * Y) - (c₁ * X + 4 * C₁ * Z * Y)) / n := by
      rw [hlam', hB', ← hsg]
      field_simp
      ring
    linarith

/-- **The final display of Theorem 4.5**, with arbitrary constants `c₁`, `C₁` (the paper's
`14√2`, `C_γ`) in the penalty `λ = c₁ σ √(log (np) / n) + C₁ K² (log (2n)) ^ (1/γ)
(2 log (np)) ^ (1/γ) / n`, `c₂`, `C₂` (the paper's `84√2`, `84√2 C_γ`) in the bound
`(c₂ σ √(k log (np) / n) + C₂ K² √k (log (np)) ^ (2/γ) / n) / κ`, and `C'` (the paper's `C_α`) in
`Ξ_s = rscLevelMarginalPaper α C' n p Υ K s`: for all `0 < α ≤ 2`, `ϑ > 0` with
`1/γ = 1/α + 1/ϑ`, `n ≥ 2`, `p ≥ 1`, independent pairs `(Xᵢ, εᵢ)` in `ℝ^p × ℝ` with
`max {‖Xᵢ(j)‖_{ψ_α}, ‖εᵢ‖_{ψ_ϑ}} ≤ K`, `∑ᵢ E Xᵢ(j) εᵢ = 0`,
`σ² = max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0`, `k ≥ 1`, `1 ≤ s ≤ p`, `Υ ≥ Υ_{n,s}`, `κ > 0` with
`θᵀ Σₙ θ ≥ κ ‖θ‖₂²`, `54 (Ξ_s + 32 k Ξ_s / s) ≤ κ` (condition (4.30) at `s`), and `β₀` with at
most `k` nonzero coordinates, the probability that the Lasso objective with responses
`Yᵢ = Xᵢᵀβ₀ + εᵢ` has a minimizer and that every minimizer `β` has `‖β - β₀‖₂` above the bound
is at most `3 (np)⁻¹ + 3 n⁻¹`. -/
def LassoFinalDisplay (γ c₁ C₁ c₂ C₂ C' : ℝ) : Prop :=
  ∀ α ϑ : ℝ, 0 < α → α ≤ 2 → 0 < ϑ → γ⁻¹ = α⁻¹ + ϑ⁻¹ →
  ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K : ℝ, 0 < K →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ, 0 < σ2 →
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) →
    (∃ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n = σ2) →
    ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → s ≤ p → ∀ Υ κ : ℝ, 0 < κ →
    (∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ) →
    (∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) →
    54 * (rscLevelMarginalPaper α C' n p Υ K s +
      32 * k * rscLevelMarginalPaper α C' n p Υ K s / s) ≤ κ →
    ∀ β₀ : Fin p → ℝ, (Finset.univ.filter fun j => β₀ j ≠ 0).card ≤ k →
    μ {ω | (∃ β : Fin p → ℝ, ∀ β', lassoObjective (fun i => X i ω)
          (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (c₁ * √σ2 * √(Real.log (n * p) / n) +
            C₁ * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n) β ≤
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (c₁ * √σ2 * √(Real.log (n * p) / n) +
            C₁ * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n)
          β') ∧
      ∀ β : Fin p → ℝ, (∀ β', lassoObjective (fun i => X i ω)
          (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (c₁ * √σ2 * √(Real.log (n * p) / n) +
            C₁ * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n) β ≤
        lassoObjective (fun i => X i ω) (fun i => X i ω ⬝ᵥ β₀ + ε i ω)
          (c₁ * √σ2 * √(Real.log (n * p) / n) +
            C₁ * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n)
          β') →
        (c₂ * √σ2 * √(k * Real.log (n * p) / n) +
          C₂ * K ^ 2 * √k * Real.log (n * p) ^ (2 / γ) / n) / κ < √((β - β₀) ⬝ᵥ (β - β₀))} ≤
      ENNReal.ofReal (3 / (n * p)) + ENNReal.ofReal (3 / n)

/-- **The final display of Theorem 4.5 is false for every `1 < γ < 2`**, whatever the
constants, provided the penalty is positive (`c₁ > 0`, `C₁ ≥ 0`). The counterexample (`p = 2`,
`α = 2`, `ϑ = 2γ / (2 - γ)`, `K = 2`, `k = 1`, `s = 2`, `β₀ = 0`, `Υ = 5`,
`κ = (n - 1) / n`) is described in the module documentation. -/
theorem not_lassoFinalDisplay {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hC₁ : 0 ≤ C₁) (c₂ C₂ C' : ℝ) : ¬ LassoFinalDisplay γ c₁ C₁ c₂ C₂ C' := by
  intro h
  obtain ⟨n, r, hn16, hr1, h13, hℓn, hrℓ, hmain, hrsc⟩ :=
    exists_spikeParams hγ1 hγ2 c₁ C₁ c₂ C₂ C'
  have : NeZero n := ⟨by omega⟩
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  set ϑ := 2 * γ / (2 - γ) with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) (by linarith)
  have hϑ1 : 1 ≤ ϑ := by rw [hϑ, le_div_iff₀ (by linarith)]; linarith
  have hγ : γ⁻¹ = (2 : ℝ)⁻¹ + ϑ⁻¹ := by
    rw [hϑ]
    have : 2 - γ ≠ 0 := by linarith
    field_simp
    ring
  have hℓ : 0 < Real.log n := Real.log_pos (by linarith)
  set a := √(Real.log n) with ha
  set b := 2 * Real.log n ^ (1 / ϑ) with hb
  set σ2 := a ^ 2 * b ^ 2 / n with hσ2
  have hσ0 : 0 < σ2 := by
    have : 0 < a := Real.sqrt_pos.2 hℓ
    positivity
  have hσ : ∀ j : Fin 2, (∑ i, ∫ ω, (spikeX n a i ω j * spikeE n b i ω -
      ∫ ω', spikeX n a i ω' j * spikeE n b i ω' ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n ≤ σ2 := by
    intro j
    rw [variance_spikeX_mul_spikeE]
    split_ifs
    · exact le_rfl
    · exact hσ0.le
  have hΥ : ∀ θ : Fin 2 → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 2 → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((spikeX n a i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (spikeX n a i ω' ⬝ᵥ θ) ^ 2 ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n ≤ 5 := by
    intro θ _ hθ
    refine (variance_sq_spikeX_le n a hθ).trans ?_
    have ha4 : a ^ 4 = Real.log n ^ 2 := by
      rw [ha, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hℓ.le]
    rw [ha4, div_le_iff₀ hn0]
    linarith
  have hκ0 : (0 : ℝ) < ((n : ℝ) - 1) / n := div_pos (by linarith) hn0
  have h430 : 54 * (rscLevelMarginalPaper 2 C' n 2 5 2 2 +
      32 * ((1 : ℕ) : ℝ) * rscLevelMarginalPaper 2 C' n 2 5 2 2 / ((2 : ℕ) : ℝ)) ≤
        ((n : ℝ) - 1) / n := by
    have : (1 : ℝ) / 2 ≤ ((n : ℝ) - 1) / n := by rw [le_div_iff₀ hn0]; linarith
    push_cast
    linarith
  have hP := h 2 ϑ two_pos le_rfl hϑ0 hγ n 2 (by omega) two_pos (Fin n → SpikeCell n)
    (spikeLaw n) (spikeX n a) (spikeE n b) (fun _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) (iIndepFun_spike n a b) 2 two_pos
    (fun i j => by
      fin_cases j
      · exact orliczNorm_spikeX_zero_le n hn16 i
      · exact orliczNorm_spikeX_one_le n one_le_two a i)
    (fun i => orliczNorm_spikeE_le n hϑ0 (by omega) i)
    (fun j => Finset.sum_eq_zero fun i _ => integral_spikeX_mul_spikeE n a b i j)
    σ2 hσ0 hσ ⟨0, by rw [variance_spikeX_mul_spikeE]; rfl⟩ 1 2 le_rfl one_le_two le_rfl 5
    (((n : ℝ) - 1) / n) hκ0 hΥ (le_dotProduct_averageGramMatrix_spikeX n a) h430 0
    (by simp)
  refine absurd ((measure_mono (μ := spikeLaw n) (s := spikeEvent n r) ?_).trans hP) ?_
  · intro ω hω
    simp only [spikeEvent, Set.mem_iUnion, Finset.mem_powersetCard] at hω
    obtain ⟨A, ⟨-, hA⟩, hωA⟩ := hω
    have hrn : (r : ℝ) ≤ n := by
      have := Finset.card_le_univ A
      rw [Fintype.card_fin, hA] at this
      exact_mod_cast this
    have hcard : (A.card : ℝ) = r := by exact_mod_cast hA
    have hS : ∑ i, spikeX n a i ω 0 ^ 2 = r * Real.log n + (n - r) := by
      rw [sum_spikeX_zero_sq n hωA, hcard, ha, Real.sq_sqrt hℓ.le]
    have hG : ∑ i, spikeX n a i ω 0 * spikeE n b i ω = r * (a * b) := by
      rw [sum_spikeX_zero_mul_spikeE n hωA, hcard]
    obtain ⟨hlam0, hB0, hbd, hfar⟩ :=
      spike_level_bounds hγ (r := r) hnr hc₁ hC₁ hmain rfl rfl rfl
    simp only [Set.mem_ofPred_eq, dotProduct_zero, zero_add, sub_zero, Nat.cast_ofNat,
      Nat.cast_one, one_mul, Real.sqrt_one, mul_one]
    refine ⟨exists_isMin_lassoObjective _ _ hlam0, fun β hβ => hbd.trans_lt ?_⟩
    refine lasso_two_far (by omega : 0 < n) _ _ hlam0.le hB0
      (sum_spikeX_one_mul_spikeE n a b ω) ?_ ?_ hβ
    · show 0 < ∑ i, spikeX n a i ω 0 ^ 2
      rw [hS]
      have : 0 < (r : ℝ) * Real.log n := mul_pos (by exact_mod_cast hr1) hℓ
      linarith
    · show 2 * ((∑ i, spikeX n a i ω 0 ^ 2) / n) * _ <
        (∑ i, spikeX n a i ω 0 * spikeE n b i ω) / n - _
      rw [hS, hG]
      have h2 : (r * Real.log n + (n - r)) / n ≤ 2 := by
        rw [div_le_iff₀ hn0]
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      calc 2 * ((r * Real.log n + (n - r)) / n) * _ ≤ 2 * 2 * _ := by gcongr
        _ < _ := hfar
  · rw [spikeLaw_spikeEvent, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity), not_le]
    have := spike_prob_lower hr1 h13
    push_cast
    linarith

/-- **Display (E.3) under the hypotheses of Theorem 4.5, with `σ²` a maximum**: the statement
`LassoGradientDisplayOfRSC` (in `EmpiricalProcess.Literature.SubWeibullRSCPaper`) with the
hypothesis `σ² = n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ)` for every `j` replaced by the paper's definition
`σ² = max_j n⁻¹ ∑ᵢ Var(Xᵢ(j) εᵢ) > 0`. With probability at least `1 - 3 (np)⁻¹`,
`‖n⁻¹ ∑ᵢ Xᵢ εᵢ‖_∞ ≤ c₁ σ √(log (np) / n) + C K² (log (2n)) ^ (1/γ) (2 log (np)) ^ (1/γ) / n`;
the printed (E.3) under the hypotheses of Theorem 4.5 implies this with `c₁ = 7√2`, `C = C_γ`
and `C' = C_α`. -/
def LassoGradientDisplayMax (γ c₁ C C' : ℝ) : Prop :=
  ∀ α ϑ : ℝ, 0 < α → α ≤ 2 → 0 < ϑ → γ⁻¹ = α⁻¹ + ϑ⁻¹ →
  ∀ n p : ℕ, 2 ≤ n → 0 < p →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → Fin p → ℝ) (ε : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (ε i)) →
    iIndepFun (fun i ω => (X i ω, ε i ω)) μ →
    ∀ K : ℝ, 0 < K →
    (∀ i j, orliczNorm (psiExp α) (fun ω => X i ω j) μ ≤ ENNReal.ofReal K) →
    (∀ i, orliczNorm (psiExp ϑ) (ε i) μ ≤ ENNReal.ofReal K) →
    (∀ j, ∑ i, ∫ ω, X i ω j * ε i ω ∂μ = 0) →
    ∀ σ2 : ℝ, 0 < σ2 →
    (∀ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n ≤ σ2) →
    (∃ j, (∑ i, ∫ ω, (X i ω j * ε i ω - ∫ ω', X i ω' j * ε i ω' ∂μ) ^ 2 ∂μ) / n = σ2) →
    ∀ k s : ℕ, 1 ≤ k → 1 ≤ s → s ≤ p → ∀ Υ κ : ℝ,
    (∀ θ : Fin p → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ s → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((X i ω ⬝ᵥ θ) ^ 2 - ∫ ω', (X i ω' ⬝ᵥ θ) ^ 2 ∂μ) ^ 2 ∂μ) / n ≤ Υ) →
    (∀ θ : Fin p → ℝ, κ * (θ ⬝ᵥ θ) ≤ θ ⬝ᵥ averageGramMatrix μ X *ᵥ θ) →
    54 * (rscLevelMarginalPaper α C' n p Υ K s +
      32 * k * rscLevelMarginalPaper α C' n p Υ K s / s) ≤ κ →
    μ {ω | ∃ j, c₁ * √σ2 * √(Real.log (n * p) / n) +
        C * K ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * p)) ^ (1 / γ) / n <
      |(∑ i, X i ω j * ε i ω) / n|} ≤ ENNReal.ofReal (3 / (n * p))

/-- **Display (E.3) is false under the hypotheses of Theorem 4.5 with (4.30) at `s = 2`**, for
every `1 < γ < 2` and all constants: no `c₁`, `C`, `C'` make `LassoGradientDisplayMax γ c₁ C C'`
true. The counterexample is the design of `not_lassoFinalDisplay` (`p = 2`, `s = 2`, `k = 1`,
`Υ = 5`, `κ = (n - 1) / n`): with probability greater than `3 / (np)`,
`n⁻¹ ∑ᵢ Xᵢ(0) εᵢ = r a b / n` exceeds the bound. -/
theorem not_lassoGradientDisplayMax {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (c₁ C C' : ℝ) :
    ¬ LassoGradientDisplayMax γ c₁ C C' := by
  intro h
  obtain ⟨n, r, hn16, hr1, h13, hℓn, hrℓ, hmain, hrsc⟩ :=
    exists_spikeParams hγ1 hγ2 (|c₁| + 1) |C| 0 0 C'
  have : NeZero n := ⟨by omega⟩
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  set ϑ := 2 * γ / (2 - γ) with hϑ
  have hϑ0 : 0 < ϑ := div_pos (by linarith) (by linarith)
  have hϑ1 : 1 ≤ ϑ := by rw [hϑ, le_div_iff₀ (by linarith)]; linarith
  have hγ : γ⁻¹ = (2 : ℝ)⁻¹ + ϑ⁻¹ := by
    rw [hϑ]
    have : 2 - γ ≠ 0 := by linarith
    field_simp
    ring
  have hℓ : 0 < Real.log n := Real.log_pos (by linarith)
  set a := √(Real.log n) with ha
  set b := 2 * Real.log n ^ (1 / ϑ) with hb
  set σ2 := a ^ 2 * b ^ 2 / n with hσ2
  have hσ0 : 0 < σ2 := by
    have : 0 < a := Real.sqrt_pos.2 hℓ
    positivity
  have hσ : ∀ j : Fin 2, (∑ i, ∫ ω, (spikeX n a i ω j * spikeE n b i ω -
      ∫ ω', spikeX n a i ω' j * spikeE n b i ω' ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n ≤ σ2 := by
    intro j
    rw [variance_spikeX_mul_spikeE]
    split_ifs
    · exact le_rfl
    · exact hσ0.le
  have hΥ : ∀ θ : Fin 2 → ℝ, (Finset.univ.filter fun j => θ j ≠ 0).card ≤ 2 → θ ⬝ᵥ θ ≤ 1 →
      (∑ i, ∫ ω, ((spikeX n a i ω ⬝ᵥ θ) ^ 2 -
        ∫ ω', (spikeX n a i ω' ⬝ᵥ θ) ^ 2 ∂spikeLaw n) ^ 2 ∂spikeLaw n) / n ≤ 5 := by
    intro θ _ hθ
    refine (variance_sq_spikeX_le n a hθ).trans ?_
    have ha4 : a ^ 4 = Real.log n ^ 2 := by
      rw [ha, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hℓ.le]
    rw [ha4, div_le_iff₀ hn0]
    linarith
  have h430 : 54 * (rscLevelMarginalPaper 2 C' n 2 5 2 2 +
      32 * ((1 : ℕ) : ℝ) * rscLevelMarginalPaper 2 C' n 2 5 2 2 / ((2 : ℕ) : ℝ)) ≤
        ((n : ℝ) - 1) / n := by
    have : (1 : ℝ) / 2 ≤ ((n : ℝ) - 1) / n := by rw [le_div_iff₀ hn0]; linarith
    push_cast
    linarith
  have hP := h 2 ϑ two_pos le_rfl hϑ0 hγ n 2 (by omega) two_pos (Fin n → SpikeCell n)
    (spikeLaw n) (spikeX n a) (spikeE n b) (fun _ => measurable_of_finite _)
    (fun _ => measurable_of_finite _) (iIndepFun_spike n a b) 2 two_pos
    (fun i j => by
      fin_cases j
      · exact orliczNorm_spikeX_zero_le n hn16 i
      · exact orliczNorm_spikeX_one_le n one_le_two a i)
    (fun i => orliczNorm_spikeE_le n hϑ0 (by omega) i)
    (fun j => Finset.sum_eq_zero fun i _ => integral_spikeX_mul_spikeE n a b i j)
    σ2 hσ0 hσ ⟨0, by rw [variance_spikeX_mul_spikeE]; rfl⟩ 1 2 le_rfl one_le_two le_rfl 5
    (((n : ℝ) - 1) / n) hΥ (le_dotProduct_averageGramMatrix_spikeX n a) h430
  refine absurd ((measure_mono (μ := spikeLaw n) (s := spikeEvent n r) ?_).trans hP) ?_
  · intro ω hω
    simp only [spikeEvent, Set.mem_iUnion, Finset.mem_powersetCard] at hω
    obtain ⟨A, ⟨-, hA⟩, hωA⟩ := hω
    have hcard : (A.card : ℝ) = r := by exact_mod_cast hA
    have hG : ∑ i, spikeX n a i ω 0 * spikeE n b i ω = r * (a * b) := by
      rw [sum_spikeX_zero_mul_spikeE n hωA, hcard]
    obtain ⟨-, hB0, -, hfar⟩ := spike_level_bounds hγ (r := r) hnr
      (by positivity : 0 < |c₁| + 1) (abs_nonneg C) hmain rfl rfl rfl
    simp only [Set.mem_ofPred_eq, Nat.cast_ofNat]
    refine ⟨0, ?_⟩
    rw [hG, abs_of_nonneg (by positivity)]
    have h1 : 0 ≤ Real.log (2 * n) ^ (1 / γ) :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    have h2 : 0 ≤ (2 * Real.log (n * 2)) ^ (1 / γ) :=
      Real.rpow_nonneg (mul_nonneg two_pos.le (Real.log_nonneg (by linarith))) _
    have hz : 0 ≤ 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) /
        (n : ℝ) := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) hn0.le
    calc c₁ * √σ2 * √(Real.log (n * 2) / n) +
          C * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) / n
        = c₁ * (√σ2 * √(Real.log (n * 2) / n)) +
          C * (2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) / n) := by
          ring
      _ ≤ (|c₁| + 1) * (√σ2 * √(Real.log (n * 2) / n)) +
          |C| * (2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) / n) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c₁])
            (by positivity)) (mul_le_mul_of_nonneg_right (le_abs_self C) hz)
      _ = (|c₁| + 1) * √σ2 * √(Real.log (n * 2) / n) +
          |C| * 2 ^ 2 * Real.log (2 * n) ^ (1 / γ) * (2 * Real.log (n * 2)) ^ (1 / γ) / n := by
          ring
      _ < r * (a * b) / n := by linarith
  · rw [spikeLaw_spikeEvent, ENNReal.ofReal_le_ofReal_iff (by positivity), not_le]
    have := spike_prob_lower hr1 h13
    have : (0 : ℝ) ≤ 3 / n := by positivity
    push_cast
    linarith

section Example

/-- `|Xᵢ(j)| ≤ 1` for `a = 1`. -/
private theorem abs_spikeX_one_le (n : ℕ) [NeZero n] (i : Fin n) (ω : Fin n → SpikeCell n)
    (j : Fin 2) : |spikeX n 1 i ω j| ≤ 1 := by
  fin_cases j <;> by_cases h : (ω i).1 = 0 <;> simp [spikeX, spikeCov, h, abs_bitSign]

/-- `|εᵢ| ≤ 1` for `b = 1`. -/
private theorem abs_spikeE_one_le (n : ℕ) [NeZero n] (i : Fin n) (ω : Fin n → SpikeCell n) :
    |spikeE n 1 i ω| ≤ 1 := by
  by_cases h : (ω i).1 = 0 <;> simp [spikeE, spikeErr, h]

/-- **Theorem 4.5 for `γ = 1` with the paper's constants, instantiated**
(`meas_exists_lasso_error_gt_le_paper_rsc`). The design of this file with `a = b = 1`: `n`
i.i.d. observations, a spike (probability `1/n`) has `X = (ξ, 0)` and `ε = 1`, otherwise
`X = (ξ, ξ')` and `ε = 0`; `p = 2`, `α = ϑ = 2`, `γ = 1`, `K = 2`, `σ² = 1/n`, `Υ = 5`,
`κ = (n - 1) / n`, `s = 2`, `k = 1`, `β₀ = (1, 0)`. Condition (4.30) at `s = 2` holds for all
`n ≥ N`, with an `N` that depends on the explicit but unevaluated constant
`2 ripMarginalConst 2` of `Ξ_{n,2}` and is not computed. For such `n`, with probability at
least `1 - 3(2n)⁻¹ - 6(2n)⁻¹ > 0`, every `β` whose Lasso objective with penalty `2V`,
`V = lassoGradientBoundPaper 1 (1/n) 2 n 2` (the paper's (4.31)), is at most that of `β₀`
satisfies `‖β - β₀‖₂ ≤ 12 V / κ`. -/
theorem exists_lasso_error_spike_paper :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      spikeLaw n {ω | ∃ β : Fin 2 → ℝ,
        lassoObjective (fun i => spikeX n 1 i ω)
            (fun i => spikeX n 1 i ω ⬝ᵥ ![1, 0] + spikeE n 1 i ω)
            (2 * lassoGradientBoundPaper 1 (1 / n) 2 n 2) β ≤
          lassoObjective (fun i => spikeX n 1 i ω)
            (fun i => spikeX n 1 i ω ⬝ᵥ ![1, 0] + spikeE n 1 i ω)
            (2 * lassoGradientBoundPaper 1 (1 / n) 2 n 2) ![1, 0] ∧
        12 * √((1 : ℕ) : ℝ) * lassoGradientBoundPaper 1 (1 / n) 2 n 2 / (((n : ℝ) - 1) / n) <
          √((β - ![1, 0]) ⬝ᵥ (β - ![1, 0]))} ≤
        ENNReal.ofReal (3 * ((n : ℝ) * ((2 : ℕ) : ℝ))⁻¹) +
          ENNReal.ofReal (3 * ((2 : ℕ) : ℝ) / (n * ((2 : ℕ) : ℝ))) ∧
      3 * ((n : ℝ) * 2)⁻¹ + 3 * 2 / (n * 2) < 1 := by
  set C' : ℝ := 2 ^ ((2 : ℝ) / 2) * ripMarginalConst 2 with hC'
  set η := 1 / (10 ^ 12 * (|C'| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hsq : Tendsto (fun n : ℕ => Real.log (2 * n) ^ 2 / (2 * n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
    refine h.congr fun n => ?_
    simp
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hsq.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < η / 2))).and (eventually_ge_atTop 16))
  refine ⟨N, fun n _ hNn => ?_⟩
  obtain ⟨hn1, hn16⟩ := hN n hNn
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hLsq : Real.log (2 * n) ^ 2 / n < η := by
    have : Real.log (2 * n) ^ 2 / n = 2 * (Real.log (2 * n) ^ 2 / (2 * n)) := by field_simp
    rw [this]; linarith
  have hrsc := spike_rsc_condition C' hnr rfl hη hLsq
  have hκ0 : (0 : ℝ) < ((n : ℝ) - 1) / n := div_pos (by linarith) hn0
  refine ⟨meas_exists_lasso_error_gt_le_paper_rsc (α := 2) (ϑ := 2) (γ := 1) two_pos le_rfl
    two_pos (by norm_num) le_rfl (p := 2) (s := 2) (k := 1) (by omega) le_rfl le_rfl
    (fun _ => measurable_of_finite _) (fun _ => measurable_of_finite _) (iIndepFun_spike n 1 1)
    two_pos
    (fun i j => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one one_le_two
      fun ω => abs_spikeX_one_le n i ω j)
    (fun i => LassoCounterexample.orliczNorm_psiExp_le_two_of_abs_le_one one_le_two
      fun ω => abs_spikeE_one_le n i ω)
    (fun j => Finset.sum_eq_zero fun i _ => integral_spikeX_mul_spikeE n 1 1 i j)
    (σ2 := 1 / n) (fun j => by
      rw [variance_spikeX_mul_spikeE]
      split_ifs
      · norm_num
      · positivity)
    (Υ := 5) (fun θ _ hθ => by
      refine (variance_sq_spikeX_le n 1 hθ).trans ?_
      rw [div_le_iff₀ hn0]
      linarith)
    hκ0 (le_dotProduct_averageGramMatrix_spikeX n 1) {0}
    (fun j hj => by fin_cases j <;> simp_all) le_rfl ?_, ?_⟩
  · have : (1 : ℝ) / 2 ≤ ((n : ℝ) - 1) / n := by rw [le_div_iff₀ hn0]; linarith
    rw [hC'] at hrsc
    push_cast
    linarith
  · have e : 3 * ((n : ℝ) * 2)⁻¹ + 3 * 2 / (n * 2) = 9 / (2 * n) := by
      field_simp
      ring
    rw [e, div_lt_one (by positivity)]
    linarith

end Example

end LassoSpikeExample

end EmpiricalProcess
