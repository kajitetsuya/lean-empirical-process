/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesVariance
import EmpiricalProcess.Literature.DelBarrioLoubesEfronStein
import Mathlib.Probability.StrongLaw

/-!
# del Barrio and Loubes (2019): Theorems 3.2 and 4.1 under moment conditions

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 3.2 (p. 940) states that, if `P` and `Q` satisfy (3) and have finite moments of order
`4 + δ`, the remainder `Rₙ = W₂²(Pₙ, Q) − ∫ (‖x‖² − 2φ₀(x)) dPₙ(x)` satisfies `n Var Rₙ → 0`;
Theorem 4.1 (p. 944) deduces `n Var W₂²(Pₙ, Q) → σ²(P, Q)` and
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`. The supports are not assumed bounded. The
proof of Theorem 3.2 (pp. 940–942) has three steps:

1. the Efron–Stein inequality (7) (p. 938) reduces `n Var Rₙ → 0` to (10),
   `n² E(Rₙ − Rₙ')²₊ → 0`, with `Rₙ'` the remainder after replacing `X₁` by a copy `X₁'`;
2. the dual sandwich (pp. 940–941) bounds `n (Rₙ − Rₙ')` by a difference of centred potentials
   at `X₁` and `X₁'`, which tends to `0` by the almost sure convergence (9) of the potentials
   (Theorem 2.8);
3. uniform integrability of `n² (Rₙ − Rₙ')²₊` (pp. 941–942): `n (Rₙ − Rₙ')` differs from
   `n (W₂²(Pₙ, Q) − W₂²(Pₙ', Q))` by terms in `a₀(X₁)`, `a₀(X₁')`, and the latter has a bounded
   moment of order `2 + δ/2` by the primal bound of the proof of Theorem 3.1 and the moments of
   order `4 + δ`.

The bounded-support machinery of the library (`EmpiricalProcess.Literature.DelBarrioLoubes`,
`…Stability`, `…StabilityCLT`, `…EmpiricalCLT`) assumes bounded `T` and `a₀` and replaces step 3
by bounded convergence. This file formalizes the three steps for an abstract
dual-representation functional (`IsDualRep`) **without boundedness**, with step 2 and the moment
bound of step 3 as explicit hypotheses in the paper's form.

## Main declarations

* `tendsto_mul_variance_remainder_of_moment` — **Theorem 3.2 under moment conditions**, abstract
  form: for i.i.d. `X₀, X₁, …`, a dual-representation functional `Tₙ` with `E Tₙ² < ∞`,
  `E|a₀(X₀)|^p < ∞` for some `p > 2`, the bound `hmom` on the averaged `p`-th moments of
  `n (Tₙ(Xⁱ) − Tₙ(X))₊` (step 3; `Xⁱ` is `X` with `Xᵢ` replaced by its copy `X_{n+i}`), and
  `hstab`, the abstract form of (9): for every `η > 0` a measurable `K` with `P(X₀ ∉ K) ≤ η` on
  which, almost surely, the potential differences `a θ̂ₙ − a₀` converge uniformly up to
  constants. Conclusion: `n Var Rₙ → 0`.
* `tendsto_mul_variance_of_moment`, `tendstoInDistribution_sqrt_mul_sub_of_moment` —
  **Theorem 4.1 under moment conditions**, abstract form: `n Var Tₙ → Var a₀(X₀)` and
  `√n (Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`.
* `tendsto_mul_variance_of_remainder`, `tendstoInDistribution_sqrt_mul_sub_of_remainder` — the
  passage from `n Var Rₙ → 0` to Theorem 4.1 for square-integrable statistics (Mathlib's CLT and
  a Slutsky argument), with no boundedness.
* Ingredients: `tendsto_avg_measureReal_sandwich_lt` (step 2: the abstract (9) gives convergence
  in probability of the sandwich bound at the random points `Xᵢ`, `X_{n+i}`, by dominated
  convergence), `sq_le_add_ite_add_rpow_div` and `integral_sq_le_add_measureReal_add` (step 3:
  the truncation `y² ≤ ε² + M² 1{y > ε} + y^p / M^{p-2}`), `mul_integral_sq_remainder_le`
  (step 1, from the one-sided Efron–Stein inequality `variance_le_sum_posPart` for
  square-integrable statistics), `integral_comp_sub_update_comm` (the exchange of `Xᵢ` and its
  copy, which turns the paper's `(Rₙ − Rₙ')₊` into `(Rₙ' − Rₙ)₊` and back).
* Non-vacuity with unbounded observations: `isDualRep_absMean`,
  `tendsto_mul_variance_remainder_absMean`, `tendsto_mul_variance_absMean`,
  `tendstoInDistribution_absMean` — the absolute empirical mean `Tₙ = |m̂ₙ| = max(m̂ₙ, −m̂ₙ)`,
  a dual-representation functional over `Θ = Bool`, for real i.i.d. observations with
  `E|X₀|^p < ∞` (`p > 2`) and `E X₀ ≠ 0`: every hypothesis is verified (`hstab` by the strong law
  of large numbers, `hmom` from `n (|m̂ₙ'| − |m̂ₙ|) ≤ |X_{n+i}| + |Xᵢ|`), `a₀(x) = ±x` and `Tₙ`
  are unbounded, the remainder `|m̂ₙ| − sign(E X₀) m̂ₙ` is nonzero whenever `m̂ₙ ≠ 0` has the
  wrong sign, and the limit variance is `Var X₀`. `tendsto_mul_variance_absMean_gaussian` and
  `tendstoInDistribution_absMean_gaussian` instantiate this with i.i.d. `N(1, 1)` observations
  (limit `N(0, 1)`). The example exercises `hmom` and the unbounded setting, but `hstab` is
  discharged degenerately: `K` is the whole line and the constants are `0`, since almost surely
  `θ̂ₙ = θ₀` for all large `n`, so that the potential differences vanish; the remainder is
  nonzero only on the event that `m̂ₙ` has the wrong sign, whose probability decays
  exponentially when `X₀` has exponential moments (as for normal observations).

## Deviations from the paper

* **Abstract statistic.** As in the bounded framework, `Tₙ` is any statistic with a dual
  representation (`IsDualRep`, the Kantorovich duality (2) with attained optimal potentials for
  the transport cost); the moment conditions enter through `E Tₙ² < ∞`, `E|a₀(X₀)|^p < ∞` and
  `hmom`, and the stability of potentials through `hstab`.
* **Moments of `a₀`.** The paper only uses `a₀(X₀) ∈ L²` in step 3; here `E|a₀(X₀)|^p < ∞` with
  the same `p > 2` as in `hmom` is assumed, which simplifies the truncation. For the transport
  cost, `a₀(x) = ‖x‖² − 2φ₀(x)` is dominated by `C(1 + ‖x‖² + ‖∇φ₀(x)‖²)` (the analogue of the
  bound in the proof of Theorem 2.10, p. 937, with `P` and `Q` exchanged, which needs `P` to
  satisfy (3)), so `p = 2 + δ/2` is covered by the moments of order `4 + δ` of `P`
  and `Q`; this domination is proved in
  `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`.
* **Form of (9).** The paper uses (9) at the two points `X₁ = ∇ψ₀(U₁)`, `X₁' = ∇ψ₀(U₁')`
  (p. 941), which do not change with `n`, so pointwise convergence on a fixed set of full
  measure suffices there. Here the copy `X_{n+i}` changes with `n` and the bound is averaged
  over `i < n`, so `hstab` asks for uniform convergence on sets of almost full probability. For
  convex potentials this follows from pointwise convergence on the interior of the support
  (pointwise convergence of finite convex functions on an open convex set is locally uniform);
  this is not formalized here.
* **Measurability.** `ω ↦ a (θ̂ₙ(X ω)) (X_k ω)` is assumed measurable (`hθm`); the paper does not
  address measurable selections of potentials.
* **Index of the copy.** The copy of `Xᵢ` is the coordinate `X_{n+i}` of the same i.i.d.
  sequence, and the replaced statistic is averaged over `i < n` rather than taken at `i = 1`;
  for symmetric statistics the summands coincide.

## Not formalized

* Theorems 3.2 and 4.1 for `Tₙ = W₂²(Pₙ, Q)` itself with unbounded supports are not stated
  here, where the theorems are for an abstract functional. They are proved elsewhere: the
  concrete dual representation and `hmom` in
  `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedCLT` (with `hstab` as a hypothesis),
  `hstab` from Theorem 2.8 in `EmpiricalProcess.Literature.DelBarrioLoubesUnboundedStability`,
  the strong law for empirical measures in `W₂` in
  `EmpiricalProcess.Literature.DelBarrioLoubesQuadStrongLaw`, and `E|a₀(X₀)|^p < ∞` from the
  moments in `EmpiricalProcess.Literature.DelBarrioLoubesPotentialMoment`, which states the
  theorems with population Brenier hypotheses and moments only. The bounded-support case is
  `EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT`.
* The two-sample statement under moment conditions (Theorem 3.3, second claim, and the second
  part of Theorem 4.1) is in `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleMoment`
  (abstract form) and `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleUnbounded`
  (for `W₂²(Pₙ, Qₘ)`).
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-! ### Elementary inequalities -/

/-- The truncation inequality behind uniform integrability: for `y ≥ 0`, `M > 0` and `p ≥ 2`,
`y² ≤ ε² + M² 1{y > ε} + y^p / M^{p-2}`. -/
theorem sq_le_add_ite_add_rpow_div {y ε M p : ℝ} (hy : 0 ≤ y) (hM : 0 < M) (hp : 2 ≤ p) :
    y ^ 2 ≤ ε ^ 2 + M ^ 2 * (if ε < y then 1 else 0) + y ^ p / M ^ (p - 2) := by
  have hyp : 0 ≤ y ^ p / M ^ (p - 2) :=
    div_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hM.le _)
  by_cases h1 : ε < y
  · simp only [h1, ↓reduceIte, mul_one]
    by_cases h2 : y ≤ M
    · nlinarith [pow_le_pow_left₀ hy h2 2, sq_nonneg ε]
    · replace h2 := not_le.1 h2
      have hy0 : 0 < y := hM.trans h2
      have h3 : M ^ (p - 2) ≤ y ^ (p - 2) := Real.rpow_le_rpow hM.le h2.le (by linarith)
      have h4 : y ^ p = y ^ 2 * y ^ (p - 2) := by
        rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy0]
        norm_num
      have h5 : y ^ p / y ^ (p - 2) ≤ y ^ p / M ^ (p - 2) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hy _) (Real.rpow_pos_of_pos hM _) h3
      have h6 : y ^ p / y ^ (p - 2) = y ^ 2 := by
        rw [h4, mul_div_assoc, div_self (Real.rpow_pos_of_pos hy0 _).ne', mul_one]
      nlinarith [sq_nonneg ε, sq_nonneg M]
  · simp only [h1, ↓reduceIte]
    replace h1 := not_lt.1 h1
    nlinarith [pow_le_pow_left₀ hy h1 2]

/-- `y ≤ A + B + C` with nonnegative terms gives `y^p ≤ 3^p (A^p + B^p + C^p)`. -/
theorem rpow_le_three_rpow_mul_add {y A B C p : ℝ} (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h : y ≤ A + B + C) (hp : 0 ≤ p) :
    y ^ p ≤ 3 ^ p * (A ^ p + B ^ p + C ^ p) := by
  set m := max A (max B C) with hm
  have hm0 : 0 ≤ m := le_max_of_le_left hA
  have hym : y ≤ 3 * m := by
    have := le_max_left A (max B C)
    have := le_max_right A (max B C)
    have := le_max_left B C
    have := le_max_right B C
    linarith
  have h1 : y ^ p ≤ 3 ^ p * m ^ p := by
    rw [← Real.mul_rpow (by norm_num) hm0]
    exact Real.rpow_le_rpow hy hym hp
  have hAp := Real.rpow_nonneg hA p
  have hBp := Real.rpow_nonneg hB p
  have hCp := Real.rpow_nonneg hC p
  have h2 : m ^ p ≤ A ^ p + B ^ p + C ^ p := by
    rcases max_choice A (max B C) with h' | h' <;> rw [hm, h']
    · linarith
    · rcases max_choice B C with h'' | h'' <;> rw [h''] <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- On a probability space, `E|f|^p < ∞` for some `p ≥ 2` gives `E f² < ∞`. -/
theorem integrable_sq_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 2 ≤ p)
    (hfp : Integrable (fun ω => |f ω| ^ p) μ) : Integrable (fun ω => f ω ^ 2) μ := by
  refine ((integrable_const 1).add hfp).mono' (hf.pow 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_abs, ← sq_abs]
  show |f ω| ^ 2 ≤ 1 + |f ω| ^ p
  rcases le_total (|f ω|) 1 with h | h
  · have : |f ω| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
    linarith [Real.rpow_nonneg (abs_nonneg (f ω)) p]
  · have : |f ω| ^ 2 ≤ |f ω| ^ p := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; linarith)
    linarith

/-! ### The exchange of an observation and its copy -/

section Swap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- For `f` of the coordinates `< n`, `g(f(X) − f(Xⁱ))` and `g(f(Xⁱ) − f(X))` have equal
expectations, `Xⁱ` being `X` with `Xᵢ` replaced by its copy `X_{n+i}`. -/
theorem integral_comp_sub_update_comm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n i : ℕ} (hi : i < n) (hc : μ.map (X (n + i)) = μ.map (X i))
    {f : (ℕ → 𝒳) → ℝ} (hf : Measurable f) (hfd : DependsOn f (range n : Set ℕ))
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω))) ∂μ =
    ∫ ω, g (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω)) ∂μ := by
  have hfim : Measurable fun x : ℕ → 𝒳 => f (Function.update x i (x (n + i))) :=
    hf.comp (measurable_update_copy n i)
  have hm : Measurable fun x : ℕ → 𝒳 => g (f (Function.update x i (x (n + i))) - f x) :=
    hg.comp (hfim.sub hf)
  rw [← integral_comp_perm hXm hX (Equiv.swap i (n + i)) (map_swap_copy hc) hm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [update_swap_eq hi hfd (fun k => X k ω), apply_swap_eq_update hi hfd (fun k => X k ω)]

theorem integrable_comp_sub_update_comm (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    {n i : ℕ} (hi : i < n) (hc : μ.map (X (n + i)) = μ.map (X i))
    {f : (ℕ → 𝒳) → ℝ} (hf : Measurable f) (hfd : DependsOn f (range n : Set ℕ))
    {g : ℝ → ℝ} (hg : Measurable g)
    (h : Integrable (fun ω =>
      g (f (Function.update (fun k => X k ω) i (X (n + i) ω)) - f (fun k => X k ω))) μ) :
    Integrable (fun ω =>
      g (f (fun k => X k ω) - f (Function.update (fun k => X k ω) i (X (n + i) ω)))) μ := by
  have hfim : Measurable fun x : ℕ → 𝒳 => f (Function.update x i (x (n + i))) :=
    hf.comp (measurable_update_copy n i)
  have hm : Measurable fun x : ℕ → 𝒳 => g (f (Function.update x i (x (n + i))) - f x) :=
    hg.comp (hfim.sub hf)
  have := (integrable_comp_perm_iff hXm hX (Equiv.swap i (n + i)) (map_swap_copy hc) hm).2 h
  refine this.congr (Eventually.of_forall fun ω => ?_)
  simp only
  rw [update_swap_eq hi hfd (fun k => X k ω), apply_swap_eq_update hi hfd (fun k => X k ω)]

end Swap

/-! ### The remainder increments -/

section Abstract

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ}
  {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ} {a₀ : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
/-- `n (Rₙ(x) − Rₙ(xⁱ)) = n (Tₙ(x) − Tₙ(xⁱ)) − (a₀(xᵢ) − a₀(z))`, `xⁱ` being `x` with `xᵢ`
replaced by `z`. -/
theorem natCast_mul_remainder_sub_update (a₀ : 𝒳 → ℝ) {n i : ℕ} (hi : i < n) (x : ℕ → 𝒳)
    (z : 𝒳) :
    (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) =
      (n : ℝ) * (T n x - T n (Function.update x i z)) - (a₀ (x i) - a₀ z) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [remainder]
  rw [sum_update_eq a₀ hi]
  field_simp
  ring

omit [MeasurableSpace 𝒳] in
/-- The dual sandwich (proof of Theorem 3.2, pp. 940–941) multiplied by `n`:
`n (Rₙ(x) − Rₙ(xⁱ)) ≤ Δ(xᵢ) − Δ(z)` with `Δ = pdiff a a₀ (θhat n x)`. -/
theorem natCast_mul_remainder_sub_update_le (hrep : IsDualRep T a b θhat) (a₀ : 𝒳 → ℝ)
    {n i : ℕ} (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    (n : ℝ) * (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ≤
      pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := remainder_sub_update_le hrep a₀ hi x z
  calc _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ *
        (pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z)) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = _ := by field_simp

/-- **The abstract form of (9) gives convergence in probability of the sandwich bound.** If,
for every `η > 0`, there is a measurable `K` with `P(X₀ ∉ K) ≤ η` on which, almost surely, the
potential differences `Δₙ = pdiff a a₀ (θ̂ₙ)` converge uniformly up to constants `cₙ`, then the
averaged probabilities `n⁻¹ ∑_{i<n} P(Δₙ(Xᵢ) − Δₙ(X_{n+i}) > ε)` tend to `0`. -/
theorem tendsto_avg_measureReal_sandwich_lt (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (ha₀m : Measurable a₀)
    (hθm : ∀ n k, Measurable fun ω => a (θhat n (fun j => X j ω)) (X k ω))
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω |
      ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
        pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)}) atTop (𝓝 0) := by
  set D : ℕ → ℕ → Ω → ℝ := fun n i ω => pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
    pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω) with hD
  have hpm : ∀ n k, Measurable fun ω => pdiff a a₀ (θhat n (fun j => X j ω)) (X k ω) :=
    fun n k => (hθm n k).sub (ha₀m.comp (hXm k))
  have hDm : ∀ n i, Measurable (D n i) := fun n i => (hpm n i).sub (hpm n (n + i))
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < D n i ω} :=
    fun n => mul_nonneg (by positivity) (sum_nonneg fun i _ => measureReal_nonneg)
  refine tendsto_order.2 ⟨fun l hl => Eventually.of_forall fun n => hl.trans_le (hnn n),
    fun δ hδ => ?_⟩
  obtain ⟨K, hK, hKη, hae⟩ := hstab (δ / 4) (by positivity)
  set B : ℕ → ℕ → Set Ω := fun n i =>
    {ω | X i ω ∈ K} ∩ {ω | X (n + i) ω ∈ K} ∩ {ω | ε < D n i ω} with hB
  have hBm : ∀ n i, MeasurableSet (B n i) := fun n i =>
    ((hXm i hK).inter (hXm (n + i) hK)).inter (measurableSet_lt measurable_const (hDm n i))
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
      intro i _
      refine Set.indicator_of_notMem (fun hω => ?_) _
      obtain ⟨⟨h1, h2⟩, h3⟩ := hω
      have e1 := abs_le.1 (hn _ h1)
      have e2 := abs_le.1 (hn _ h2)
      simp only [Set.mem_ofPred_eq, hD] at h3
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
  have hle : ∀ n i, μ.real {ω | ε < D n i ω} ≤ δ / 4 + δ / 4 + μ.real (B n i) := by
    intro n i
    have hsub : {ω | ε < D n i ω} ⊆
        ({ω | X i ω ∉ K} ∪ {ω | X (n + i) ω ∉ K}) ∪ B n i := by
      intro ω hω
      by_cases h1 : X i ω ∈ K
      · by_cases h2 : X (n + i) ω ∈ K
        · exact Or.inr ⟨⟨h1, h2⟩, hω⟩
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    calc μ.real {ω | ε < D n i ω}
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
  calc (n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω | ε < D n i ω}
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (δ / 4 + δ / 4 + μ.real (B n i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle n i) (by positivity)
    _ = (n : ℝ)⁻¹ * ∑ _i ∈ range n, (δ / 4 + δ / 4) + ∫ ω, g n ω ∂μ := by
        rw [hgint, sum_add_distrib, mul_add]
    _ < δ := by linarith

/-- Integrating the truncation inequality. -/
theorem integral_sq_le_add_measureReal_add {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω) (ε : ℝ) {M p : ℝ} (hM : 0 < M) (hp : 2 ≤ p)
    (hYp : Integrable (fun ω => Y ω ^ p) μ) :
    ∫ ω, Y ω ^ 2 ∂μ ≤
      ε ^ 2 + M ^ 2 * μ.real {ω | ε < Y ω} + (∫ ω, Y ω ^ p ∂μ) / M ^ (p - 2) := by
  have hs : MeasurableSet {ω | ε < Y ω} := measurableSet_lt measurable_const hYm
  have hi1 : Integrable (fun ω => M ^ 2 * {ω | ε < Y ω}.indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hs).const_mul _
  have hi2 : Integrable (fun ω => Y ω ^ p / M ^ (p - 2)) μ := hYp.div_const _
  have hle : ∀ ω, Y ω ^ 2 ≤ ε ^ 2 + M ^ 2 * {ω | ε < Y ω}.indicator (1 : Ω → ℝ) ω +
      Y ω ^ p / M ^ (p - 2) := by
    intro ω
    have := sq_le_add_ite_add_rpow_div (ε := ε) (hY0 ω) hM hp
    by_cases h : ε < Y ω
    · simpa [Set.indicator, h] using this
    · simpa [Set.indicator, h] using this
  calc ∫ ω, Y ω ^ 2 ∂μ ≤ ∫ ω, (ε ^ 2 + M ^ 2 * {ω | ε < Y ω}.indicator (1 : Ω → ℝ) ω +
        Y ω ^ p / M ^ (p - 2)) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
          (((integrable_const _).add hi1).add hi2) (Eventually.of_forall hle)
    _ = _ := by
        have hi0 : Integrable (fun ω => ε ^ 2 + M ^ 2 * {ω | ε < Y ω}.indicator
            (1 : Ω → ℝ) ω) μ := (integrable_const _).add hi1
        rw [integral_add hi0 hi2, integral_add (integrable_const _) hi1, integral_const,
          integral_const_mul,
          integral_indicator_one hs, integral_div]
        simp

end Abstract

/-! ### Theorem 3.2 under moment conditions -/

section MomentRemainder

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ}
  {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ} {a₀ : 𝒳 → ℝ}

omit [IsProbabilityMeasure μ] in
theorem memLp_two_remainder (hXm : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ} (hTm : Measurable (T n))
    (hT2 : Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ) (ha₀m : Measurable a₀)
    (ha₀2 : Integrable (fun ω => a₀ (X 0 ω) ^ 2) μ) :
    MemLp (fun ω => remainder T a₀ n (fun j => X j ω)) 2 μ := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hTL : MemLp (fun ω => T n (fun j => X j ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (hTm.comp hsample).aestronglyMeasurable).2 hT2
  have ha0L : MemLp (fun ω => a₀ (X 0 ω)) 2 μ :=
    (memLp_two_iff_integrable_sq (ha₀m.comp (hXm 0)).aestronglyMeasurable).2 ha₀2
  have haL : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ := fun j =>
    ((hident j).comp ha₀m).symm.memLp_snd ha0L
  exact hTL.sub ((memLp_finsetSum _ fun j _ => haL j).const_mul _)

theorem max_mul_sq_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    max (c * u) 0 ^ 2 = c ^ 2 * max u 0 ^ 2 := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h)]
    ring
  · rw [max_eq_left h, max_eq_left (mul_nonneg hc h)]
    ring

/-- The Efron–Stein inequality for the remainder in the form used in the proof of Theorem 3.2:
`n Var Rₙ ≤ n⁻¹ ∑_{i<n} E (n (Rₙ(X) − Rₙ(Xⁱ)))²₊`. -/
theorem mul_integral_sq_remainder_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hTm : ∀ n, Measurable (T n))
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ) (ha₀m : Measurable a₀)
    (ha₀2 : Integrable (fun ω => a₀ (X 0 ω) ^ 2) μ) (n : ℕ) :
    (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
        ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ ≤
      (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) * (remainder T a₀ n (fun j => X j ω) -
        remainder T a₀ n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0 ^ 2 ∂μ := by
  have hcopy : ∀ i < n, μ.map (X (n + i)) = μ.map (X i) := fun i _ =>
    (hident (n + i)).map_eq.trans (hident i).map_eq.symm
  have hRm := measurable_remainder hTm ha₀m n
  have hRd := remainder_dependsOn hTd a₀ n
  have hR2 := (memLp_two_remainder hXm hident (hTm n) (hT2 n) ha₀m ha₀2).integrable_sq
  have hES := variance_le_sum_posPart hXm hX hcopy hRm hRd hR2
  rw [sum_congr rfl fun i hi => (integral_sq_max_sub_comm hXm hX (mem_range.1 hi)
    (hcopy i (mem_range.1 hi)) hRm hRd).symm] at hES
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ (n : ℝ) * ∑ i ∈ range n, ∫ ω, max (remainder T a₀ n (fun j => X j ω) -
        remainder T a₀ n (Function.update (fun j => X j ω) i (X (n + i) ω))) 0 ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left hES hn'.le
    _ = _ := by
        simp_rw [max_mul_sq_of_nonneg hn'.le, integral_const_mul]
        rw [← mul_sum, ← mul_assoc]
        congr 1
        field_simp

/-- **Theorem 3.2** (p. 940) **under moment conditions**, abstract form: `n Var Rₙ → 0` for a
dual-representation functional without boundedness, following the paper's proof (pp. 940–942).
The hypotheses are
* square integrability of `Tₙ` and `E|a₀(X₀)|^p < ∞` for some `p > 2`;
* `hmom`, the paper's uniform-integrability input: the averaged `p`-th moments of the scaled
  one-sided increments `n (Tₙ(Xⁱ) − Tₙ(X))₊` are bounded (for the transport cost this comes
  from the primal bound of the proof of Theorem 3.1 and moments of order `2p`, pp. 941–942);
* `hstab`, the abstract form of (9) (p. 940): for every `η > 0` a measurable `K` with
  `P(X₀ ∉ K) ≤ η` on which, almost surely, the potential differences `pdiff a a₀ (θ̂ₙ)` converge
  uniformly up to constants.
Measurability of `ω ↦ a (θ̂ₙ(X ω)) (X_k ω)` (`hθm`) is assumed. -/
theorem tendsto_mul_variance_remainder_of_moment (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) (hTm : ∀ n, Measurable (T n))
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hθm : ∀ n k, Measurable fun ω => a (θhat n (fun j => X j ω)) (X k ω))
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε) :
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
  -- the scaled one-sided increments of the remainder and of the statistic
  set Y : ℕ → ℕ → Ω → ℝ := fun n i ω => max ((n : ℝ) * (remainder T a₀ n (fun j => X j ω) -
    remainder T a₀ n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0 with hY
  set A : ℕ → ℕ → Ω → ℝ := fun n i ω => max ((n : ℝ) * (T n (fun j => X j ω) -
    T n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0 with hA
  have hY0 : ∀ n i ω, 0 ≤ Y n i ω := fun n i ω => le_max_right _ _
  have hA0 : ∀ n i ω, 0 ≤ A n i ω := fun n i ω => le_max_right _ _
  have hYm : ∀ n i, Measurable (Y n i) := fun n i =>
    (measurable_const.mul (((measurable_remainder hTm ha₀m n).comp hsample).sub
      ((measurable_remainder hTm ha₀m n).comp ((measurable_update_copy n i).comp hsample)))).max
      measurable_const
  have hYA : ∀ n, ∀ i < n, ∀ ω, Y n i ω ≤ A n i ω + |a₀ (X i ω)| + |a₀ (X (n + i) ω)| := by
    intro n i hi ω
    have he := natCast_mul_remainder_sub_update (T := T) a₀ hi (fun j => X j ω) (X (n + i) ω)
    refine max_le ?_ (by positivity)
    rw [he]
    have h1 := le_max_left ((n : ℝ) * (T n (fun j => X j ω) -
      T n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0
    have h2 := neg_abs_le (a₀ (X i ω))
    have h3 := le_abs_self (a₀ (X (n + i) ω))
    simp only [hA]
    linarith
  have hYD : ∀ n, ∀ i < n, ∀ ε > 0, ∀ ω, ε < Y n i ω →
      ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
        pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω) := by
    intro n i hi ε hε ω h
    have hs := natCast_mul_remainder_sub_update_le hrep a₀ hi (fun j => X j ω) (X (n + i) ω)
    have hpos : ε < (n : ℝ) * (remainder T a₀ n (fun j => X j ω) -
        remainder T a₀ n (Function.update (fun j => X j ω) i (X (n + i) ω))) := by
      rcases le_or_gt ((n : ℝ) * (remainder T a₀ n (fun j => X j ω) -
        remainder T a₀ n (Function.update (fun j => X j ω) i (X (n + i) ω)))) 0 with h' | h'
      · simp only [hY, max_eq_right h'] at h
        linarith
      · simpa [hY, max_eq_left h'.le] using h
    exact hpos.trans_le hs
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
      ε ^ 2 + M ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω |
        ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
          pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)}) + Cp / M ^ (p - 2) := by
    intro n hn ε hε M hM
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hM' : 0 < M ^ (p - 2) := Real.rpow_pos_of_pos hM _
    have h1 := mul_integral_sq_remainder_le hXm hX hident hTm hTd hT2 ha₀m ha₀2 n
    have h2 : ∀ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ ≤ ε ^ 2 + M ^ 2 * μ.real {ω |
        ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
          pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)} +
        3 ^ p * (∫ ω, A n i ω ^ p ∂μ + 2 * ca) / M ^ (p - 2) := by
      intro i hi
      have hi' := mem_range.1 hi
      refine (integral_sq_le_add_measureReal_add (hYm n i) (hY0 n i) ε hM hp2
        (hYp n i hi').1).trans ?_
      have m0 : μ.real {ω | ε < Y n i ω} ≤ μ.real {ω |
          ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
            pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)} :=
        measureReal_mono (fun ω hω => hYD n i hi' ε hε ω hω) (measure_ne_top _ _)
      have m1 := mul_le_mul_of_nonneg_left m0 (sq_nonneg M)
      have m2 := div_le_div_of_nonneg_right (hYp n i hi').2 hM'.le
      linarith
    have h3 : (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, A n i ω ^ p ∂μ ≤ Cm := by
      refine le_of_eq_of_le ?_ (hmom n)
      congr 1
      exact sum_congr rfl fun i hi => (hAp n i (mem_range.1 hi)).2
    calc _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, Y n i ω ^ 2 ∂μ := h1
      _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ range n, (ε ^ 2 + M ^ 2 * μ.real {ω |
          ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
            pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)} +
          3 ^ p * (∫ ω, A n i ω ^ p ∂μ + 2 * ca) / M ^ (p - 2)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum h2) (by positivity)
      _ = ε ^ 2 + M ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n, μ.real {ω |
          ε < pdiff a a₀ (θhat n (fun j => X j ω)) (X i ω) -
            pdiff a a₀ (θhat n (fun j => X j ω)) (X (n + i) ω)}) +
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
  have hP := (tendsto_avg_measureReal_sandwich_lt hXm hident ha₀m hθm hstab hε0).const_mul
    (M ^ 2)
  rw [mul_zero] at hP
  filter_upwards [(tendsto_order.1 hP).2 (δ / 4) (by positivity), eventually_gt_atTop 0]
    with n hn hn0
  have := hkey n hn0 ε hε0 M hM0
  linarith

end MomentRemainder

/-! ### From `n Var Rₙ → 0` to Theorem 4.1 for square-integrable statistics -/

section Linearization

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a₀ : 𝒳 → ℝ}

omit [IsProbabilityMeasure μ] in
theorem memLp_two_comp_of_identDistrib (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (ha₀m : Measurable a₀) (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ) (j : ℕ) :
    MemLp (fun ω => a₀ (X j ω)) 2 μ :=
  ((hident j).comp ha₀m).symm.memLp_snd ha₀2

theorem linErr_eq_of_memLp (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ}
    (hTL : MemLp (fun ω => T n (fun j => X j ω)) 2 μ) (ha₀m : Measurable a₀)
    (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ) (ω : Ω) :
    linErr μ X T a₀ n ω = Real.sqrt n * (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) := by
  have hTi : Integrable (fun ω => T n fun j => X j ω) μ := hTL.integrable one_le_two
  have hai : ∀ i, Integrable (fun ω => a₀ (X i ω)) μ := fun i =>
    (memLp_two_comp_of_identDistrib hident ha₀m ha₀2 i).integrable one_le_two
  have hER : ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ =
      ∫ ω', T n (fun j => X j ω') ∂μ - (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω', a₀ (X i ω') ∂μ := by
    simp only [remainder]
    rw [integral_sub hTi ((integrable_finsetSum _ fun i _ => hai i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => hai i]
  rw [hER, linErr, sum_sub_distrib, ← sqrt_mul_inv]
  simp only [remainder]
  ring

theorem memLp_two_linErr (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {n : ℕ}
    (hTL : MemLp (fun ω => T n (fun j => X j ω)) 2 μ) (ha₀m : Measurable a₀)
    (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ) :
    MemLp (linErr μ X T a₀ n) 2 μ := by
  have haL := memLp_two_comp_of_identDistrib hident ha₀m ha₀2
  exact ((hTL.sub (memLp_const _)).const_mul _).sub
    ((memLp_finsetSum _ fun i _ => (haL i).sub (memLp_const _)).const_mul _)

/-- **Theorem 4.1** (p. 944), **variance limit**, from the conclusion of Theorem 3.2, for
square-integrable statistics: if `Tₙ(X)` and `a₀(X₀)` are square integrable and
`n Var Rₙ → 0`, then `n Var Tₙ → Var a₀(X₀)`. -/
theorem tendsto_mul_variance_of_remainder (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTL : ∀ n, MemLp (fun ω => T n (fun j => X j ω)) 2 μ) (ha₀m : Measurable a₀)
    (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ)
    (hR : Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  let ξ : ℕ → Ω → ℝ := fun i ω => a₀ (X i ω)
  have hξ2 : ∀ i, MemLp (ξ i) 2 μ := memLp_two_comp_of_identDistrib hident ha₀m ha₀2
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => a₀) fun _ => ha₀m
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i => IdentDistrib.comp (hident i) ha₀m
  have hEi : ∀ i, ∫ ω', a₀ (X i ω') ∂μ = ∫ ω', ξ 0 ω' ∂μ := fun i => (hξid i).integral_eq
  let U : ℕ → Ω → ℝ := fun n ω =>
    (Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)
  let W : ℕ → Ω → ℝ := fun n ω =>
    Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ)
  have hWL : ∀ n, MemLp (W n) 2 μ := fun n => ((hTL n).sub (memLp_const _)).const_mul _
  have hUL : ∀ n, MemLp (U n) 2 μ := fun n =>
    ((memLp_finsetSum _ fun i _ => hξ2 i).sub (memLp_const _)).const_mul _
  have hDL : ∀ n, MemLp (fun ω => W n ω - U n ω) 2 μ := fun n => (hWL n).sub (hUL n)
  have hDlin : ∀ n ω, W n ω - U n ω = linErr μ X T a₀ n ω := by
    intro n ω
    simp only [W, U, linErr, sum_sub_distrib, hEi, sum_const, card_range, nsmul_eq_mul, ξ]
  have hvar : ∀ n : ℕ, (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ] =
      ∫ ω, (U n ω + (W n ω - U n ω)) ^ 2 ∂μ := by
    intro n
    rw [variance_eq_integral (hTL n).aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [W, add_sub_cancel]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hvar]
  refine tendsto_integral_sq_add (fun n => (hUL n).integrable_sq)
    (fun n => (hDL n).integrable_sq) (fun n => ((hUL n).add (hDL n)).integrable_sq) ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hn).symm
  · simp_rw [hDlin, linErr_eq_of_memLp hident (hTL _) ha₀m ha₀2, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [integral_const_mul] using hR

/-- **Theorem 4.1** (p. 944), **CLT**, from the conclusion of Theorem 3.2, for
square-integrable statistics: `√n (Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_remainder (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hTm : ∀ n, Measurable (T n)) (hTL : ∀ n, MemLp (fun ω => T n (fun j => X j ω)) 2 μ)
    (ha₀m : Measurable a₀) (ha₀2 : MemLp (fun ω => a₀ (X 0 ω)) 2 μ)
    (hR : Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  let ξ : ℕ → Ω → ℝ := fun i ω => a₀ (X i ω)
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => a₀) fun _ => ha₀m
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i => IdentDistrib.comp (hident i) ha₀m
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := ξ) hY ha₀2 hξind hξid
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y hclt ?_ fun n =>
    (measurable_const.mul (((hTm n).comp hsample).sub measurable_const)).aemeasurable
  have hEi : ∀ i, ∫ ω', a₀ (X i ω') ∂μ = ∫ ω', ξ 0 ω' ∂μ := fun i => (hξid i).integral_eq
  have hfun : ((fun (n : ℕ) ω => Real.sqrt n *
      (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ)) -
      fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ)) =
      linErr μ X T a₀ := by
    funext n ω
    simp only [Pi.sub_apply, linErr, sum_sub_distrib, hEi, sum_const, card_range, nsmul_eq_mul]
    rfl
  rw [hfun]
  refine tendstoInMeasure_zero_of_integral_sq
    (fun n => (memLp_two_linErr hident (hTL n) ha₀m ha₀2).integrable_sq) ?_
  simp_rw [linErr_eq_of_memLp hident (hTL _) ha₀m ha₀2, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [integral_const_mul] using hR

end Linearization

/-! ### Theorem 4.1 under moment conditions -/

section MomentCLT

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ}
  {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ} {a₀ : 𝒳 → ℝ}

omit [IsProbabilityMeasure μ] in
theorem memLp_two_of_integrable_sq {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun ω => f ω ^ 2) μ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf).2 h

/-- **Theorem 4.1** (p. 944), **variance limit, under moment conditions**, abstract form: under
the hypotheses of `tendsto_mul_variance_remainder_of_moment`, `n Var Tₙ → Var a₀(X₀)`. -/
theorem tendsto_mul_variance_of_moment (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) (hTm : ∀ n, Measurable (T n))
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hθm : ∀ n k, Measurable fun ω => a (θhat n (fun j => X j ω)) (X k ω))
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => T n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[fun ω => a₀ (X 0 ω); μ])) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have ha₀2 := integrable_sq_of_integrable_abs_rpow (ha₀m.comp (hXm 0)).aestronglyMeasurable
    hp.le ha₀p
  exact tendsto_mul_variance_of_remainder hX hident
    (fun n => memLp_two_of_integrable_sq ((hTm n).comp hsample).aestronglyMeasurable (hT2 n))
    ha₀m (memLp_two_of_integrable_sq (ha₀m.comp (hXm 0)).aestronglyMeasurable ha₀2)
    (tendsto_mul_variance_remainder_of_moment hXm hX hident hrep hTm hTd hT2 ha₀m hp ha₀p hθm
      hmomi hmom hstab)

/-- **Theorem 4.1** (p. 944), **CLT under moment conditions**, abstract form: under the
hypotheses of `tendsto_mul_variance_remainder_of_moment`,
`√n (Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. -/
theorem tendstoInDistribution_sqrt_mul_sub_of_moment (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) (hTm : ∀ n, Measurable (T n))
    (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (hT2 : ∀ n, Integrable (fun ω => T n (fun j => X j ω) ^ 2) μ)
    (ha₀m : Measurable a₀) {p : ℝ} (hp : 2 < p)
    (ha₀p : Integrable (fun ω => |a₀ (X 0 ω)| ^ p) μ)
    (hθm : ∀ n k, Measurable fun ω => a (θhat n (fun j => X j ω)) (X k ω))
    (hmomi : ∀ n : ℕ, ∀ i < n, Integrable (fun ω => max ((n : ℝ) * (T n (Function.update
      (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p) μ)
    {Cm : ℝ} (hmom : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, max ((n : ℝ) *
      (T n (Function.update (fun j => X j ω) i (X (n + i) ω)) - T n (fun j => X j ω))) 0 ^ p
        ∂μ ≤ Cm)
    (hstab : ∀ η > 0, ∃ K : Set 𝒳, MeasurableSet K ∧ μ.real {ω | X 0 ω ∉ K} ≤ η ∧
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
        |pdiff a a₀ (θhat n (fun j => X j ω)) y - c n| ≤ ε)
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
    (tendsto_mul_variance_remainder_of_moment hXm hX hident hrep hTm hTd hT2 ha₀m hp ha₀p hθm
      hmomi hmom hstab) hY

end MomentCLT

/-! ### Non-vacuity: the absolute empirical mean of unbounded observations -/

section Example

/-- `signPot θ y = y` for `θ = true` and `−y` for `θ = false`. -/
def signPot (θ : Bool) (y : ℝ) : ℝ := if θ then y else -y

theorem abs_signPot (θ : Bool) (y : ℝ) : |signPot θ y| = |y| := by
  cases θ <;> simp [signPot]

theorem measurable_signPot (θ : Bool) : Measurable (signPot θ) :=
  Measurable.ite (MeasurableSet.const (θ = true)) measurable_id measurable_id.neg

/-- `|m̂ₙ|`, `m̂ₙ` the empirical mean of `x 0, …, x (n-1)`. -/
noncomputable def absMean (n : ℕ) (x : ℕ → ℝ) : ℝ := |empiricalMean id n x|

/-- The sign of `m̂ₙ` (`true` for `m̂ₙ ≥ 0`): the optimal index of the dual representation. -/
noncomputable def absMeanSign (n : ℕ) (x : ℕ → ℝ) : Bool := decide (0 ≤ empiricalMean id n x)

theorem inv_mul_sum_signPot (θ : Bool) (n : ℕ) (x : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ j ∈ range n, signPot θ (x j) = signPot θ (empiricalMean id n x) := by
  cases θ <;> simp [signPot, empiricalMean, sum_neg_distrib]

/-- `|m̂ₙ| = max(m̂ₙ, −m̂ₙ)` is a dual-representation functional over `Θ = Bool`. -/
theorem isDualRep_absMean : IsDualRep absMean signPot (fun _ => 0) absMeanSign where
  le n _ θ x := by
    simp only [dualObj, add_zero, inv_mul_sum_signPot, absMean]
    cases θ
    · simpa [signPot] using neg_le_abs (empiricalMean id n x)
    · simpa [signPot] using le_abs_self (empiricalMean id n x)
  eq n _ x := by
    simp only [dualObj, add_zero, inv_mul_sum_signPot, absMean, absMeanSign]
    by_cases h : 0 ≤ empiricalMean id n x
    · simp [signPot, h, abs_of_nonneg h]
    · simp [signPot, h, abs_of_neg (not_le.1 h)]

/-- The remainder of `|m̂ₙ|` relative to `a₀ = signPot θ₀` is `|m̂ₙ| − signPot θ₀ m̂ₙ`: it is `0`
when `m̂ₙ` has the sign `θ₀` and `2|m̂ₙ|` otherwise. -/
theorem remainder_absMean (θ₀ : Bool) (n : ℕ) (x : ℕ → ℝ) :
    remainder absMean (signPot θ₀) n x =
      |empiricalMean id n x| - signPot θ₀ (empiricalMean id n x) := by
  simp only [remainder, absMean, inv_mul_sum_signPot]

theorem measurable_empiricalMean_id (n : ℕ) :
    Measurable (empiricalMean id n : (ℕ → ℝ) → ℝ) :=
  measurable_const.mul (Finset.measurable_sum (range n) fun j _ => measurable_pi_apply j)

theorem measurable_absMean (n : ℕ) : Measurable (absMean n) :=
  continuous_abs.measurable.comp (measurable_empiricalMean_id n)

theorem absMean_dependsOn (n : ℕ) : DependsOn (absMean n) (range n : Set ℕ) := by
  intro x y hxy
  simp only [absMean, empiricalMean, id]
  rw [sum_congr rfl fun j hj => hxy j (by simpa using hj)]

theorem max_natCast_mul_absMean_update_sub_le {n i : ℕ} (hi : i < n) (x : ℕ → ℝ) (z : ℝ) :
    max ((n : ℝ) * (absMean n (Function.update x i z) - absMean n x)) 0 ≤ |z| + |x i| := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : empiricalMean id n (Function.update x i z) =
      empiricalMean id n x + (n : ℝ)⁻¹ * (z - x i) := by
    simp only [empiricalMean]
    rw [sum_update_eq id hi]
    simp only [id]
    ring
  refine max_le ?_ (by positivity)
  simp only [absMean, hm]
  have h1 := abs_add_le (empiricalMean id n x) ((n : ℝ)⁻¹ * (z - x i))
  have h2 : (n : ℝ) * |(n : ℝ)⁻¹ * (z - x i)| = |z - x i| := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    field_simp
  have h3 := abs_sub z (x i)
  have h4 : (n : ℝ) * (|empiricalMean id n x + (n : ℝ)⁻¹ * (z - x i)| -
      |empiricalMean id n x|) ≤ (n : ℝ) * |(n : ℝ)⁻¹ * (z - x i)| :=
    mul_le_mul_of_nonneg_left (by linarith) hn.le
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- **Theorem 3.2 under moment conditions, non-vacuity**: for i.i.d. real `X₀, X₁, …` with
`E|X₀|^p < ∞` for some `p > 2` and `E X₀ ≠ 0`, the functional `Tₙ = |m̂ₙ|` satisfies every
hypothesis of `tendsto_mul_variance_remainder_of_moment` with `a₀ = signPot θ₀`,
`θ₀ = (E X₀ ≥ 0)`; in particular `n Var Rₙ → 0`. The observations, the statistic and `a₀` are
unbounded, and `Rₙ` is nonzero whenever `m̂ₙ ≠ 0` has the sign opposite to `E X₀`. `hstab`
is discharged degenerately (`K` the whole line, constants `0`): almost surely `θ̂ₙ = θ₀` for all
large `n`, so the potential differences vanish eventually. -/
theorem tendsto_mul_variance_remainder_absMean (hXm : ∀ i, Measurable (X i))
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
  have hθm : ∀ n k, Measurable fun ω => signPot (absMeanSign n (fun j => X j ω)) (X k ω) := by
    intro n k
    have hs : MeasurableSet {ω | absMeanSign n (fun j => X j ω) = true} := by
      simp only [absMeanSign, decide_eq_true_eq]
      exact measurableSet_le measurable_const ((measurable_empiricalMean_id n).comp hsample)
    have : (fun ω => signPot (absMeanSign n (fun j => X j ω)) (X k ω)) =
        fun ω => if absMeanSign n (fun j => X j ω) = true then X k ω else -X k ω := by
      funext ω
      simp [signPot]
    rw [this]
    exact Measurable.ite hs (hXm k) (hXm k).neg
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
      ∀ᵐ ω ∂μ, ∃ c : ℕ → ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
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
  exact tendsto_mul_variance_remainder_of_moment hXm hX hident isDualRep_absMean
    measurable_absMean absMean_dependsOn hT2 (measurable_signPot θ₀) hp
    (by simpa [abs_signPot] using hXp) hθm hFi hmom hstab

omit [IsProbabilityMeasure μ] in
theorem memLp_two_signPot (hX2 : MemLp (X 0) 2 μ) (θ : Bool) :
    MemLp (fun ω => signPot θ (X 0 ω)) 2 μ := by
  cases θ
  · simp only [signPot, Bool.false_eq_true, ↓reduceIte]
    exact hX2.neg
  · simpa [signPot] using hX2

omit [IsProbabilityMeasure μ] in
theorem variance_signPot (θ : Bool) :
    Var[fun ω => signPot θ (X 0 ω); μ] = Var[X 0; μ] := by
  cases θ
  · simpa [signPot] using variance_fun_neg (X := X 0) (μ := μ)
  · simp [signPot]

/-- **Theorem 4.1 under moment conditions, non-vacuity (variance limit)**: in the setting of
`tendsto_mul_variance_remainder_absMean`, `n Var |m̂ₙ| → Var X₀`. -/
theorem tendsto_mul_variance_absMean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {p : ℝ} (hp : 2 < p)
    (hXp : Integrable (fun ω => |X 0 ω| ^ p) μ) (hm : ∫ ω, X 0 ω ∂μ ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => absMean n (fun j => X j ω); μ]) atTop
      (𝓝 (Var[X 0; μ])) := by
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hX2 : MemLp (X 0) 2 μ := memLp_two_of_integrable_sq (hXm 0).aestronglyMeasurable
    (integrable_sq_of_integrable_abs_rpow (hXm 0).aestronglyMeasurable hp.le hXp)
  have hXL : ∀ j, MemLp (X j) 2 μ := fun j => (hident j).symm.memLp_snd hX2
  have hTL : ∀ n, MemLp (fun ω => absMean n (fun j => X j ω)) 2 μ := fun n =>
    ((memLp_finsetSum _ fun j _ => hXL j).const_mul _).abs
  set θ₀ := decide (0 ≤ ∫ ω, X 0 ω ∂μ)
  have ha2 : MemLp (fun ω => signPot θ₀ (X 0 ω)) 2 μ := memLp_two_signPot hX2 θ₀
  rw [← variance_signPot θ₀]
  exact tendsto_mul_variance_of_remainder hX hident hTL (measurable_signPot θ₀) ha2
    (tendsto_mul_variance_remainder_absMean hXm hX hident hp hXp hm)

/-- **Theorem 4.1 under moment conditions, non-vacuity (CLT)**: in the setting of
`tendsto_mul_variance_remainder_absMean`, `√n (|m̂ₙ| − E|m̂ₙ|) ⇝ N(0, Var X₀)`. -/
theorem tendstoInDistribution_absMean (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {p : ℝ} (hp : 2 < p)
    (hXp : Integrable (fun ω => |X 0 ω| ^ p) μ) (hm : ∫ ω, X 0 ω ∂μ ≠ 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[X 0; μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
      (absMean n (fun j => X j ω) - ∫ ω', absMean n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  have hX2 : MemLp (X 0) 2 μ := memLp_two_of_integrable_sq (hXm 0).aestronglyMeasurable
    (integrable_sq_of_integrable_abs_rpow (hXm 0).aestronglyMeasurable hp.le hXp)
  have hXL : ∀ j, MemLp (X j) 2 μ := fun j => (hident j).symm.memLp_snd hX2
  have hTL : ∀ n, MemLp (fun ω => absMean n (fun j => X j ω)) 2 μ := fun n =>
    ((memLp_finsetSum _ fun j _ => hXL j).const_mul _).abs
  set θ₀ := decide (0 ≤ ∫ ω, X 0 ω ∂μ)
  have ha2 : MemLp (fun ω => signPot θ₀ (X 0 ω)) 2 μ := memLp_two_signPot hX2 θ₀
  rw [← variance_signPot θ₀] at hY
  exact tendstoInDistribution_sqrt_mul_sub_of_remainder hXm hX hident measurable_absMean hTL
    (measurable_signPot θ₀) ha2 (tendsto_mul_variance_remainder_absMean hXm hX hident hp hXp hm)
    hY

end Example

/-! ### A concrete instance: i.i.d. `N(1, 1)` observations -/

section Gaussian

/-- The law of an i.i.d. `N(1, 1)` sequence (coordinates of the infinite product). -/
noncomputable def iidGaussianLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 1 1

instance : IsProbabilityMeasure iidGaussianLaw := by
  unfold iidGaussianLaw; infer_instance

theorem iidGaussianLaw_hyps :
    (∀ i, Measurable fun ω : ℕ → ℝ => ω i) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) => ω i) iidGaussianLaw ∧
      (∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) iidGaussianLaw
        iidGaussianLaw) ∧
      iidGaussianLaw.map (fun ω => ω 0) = gaussianReal 1 1 := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ⟨(measurable_pi_apply i).aemeasurable,
    (measurable_pi_apply 0).aemeasurable, ?_⟩, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ => gaussianReal 1 1) (X := fun _ x => x)
      fun _ => measurable_id
  · rw [iidGaussianLaw, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · rw [iidGaussianLaw, Measure.infinitePi_map_eval]

theorem iidGaussianLaw_moments :
    Integrable (fun ω : ℕ → ℝ => |ω 0| ^ (3 : ℝ)) iidGaussianLaw ∧
      ∫ ω, ω 0 ∂iidGaussianLaw = 1 ∧ Var[fun ω : ℕ → ℝ => ω 0; iidGaussianLaw] = 1 := by
  obtain ⟨-, -, -, hmap⟩ := iidGaussianLaw_hyps
  have h0 : AEMeasurable (fun ω : ℕ → ℝ => ω 0) iidGaussianLaw :=
    (measurable_pi_apply 0).aemeasurable
  refine ⟨?_, ?_, ?_⟩
  · have h := (memLp_id_gaussianReal (μ := 1) (v := 1) 3).integrable_norm_rpow
      (by norm_num) (by simp)
    have h' : Integrable (fun x : ℝ => |x| ^ (3 : ℝ)) (gaussianReal 1 1) := by
      simpa [Real.norm_eq_abs] using h
    rw [← hmap] at h'
    exact (integrable_map_measure
      (continuous_abs.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable h0).1 h'
  · have := integral_map (f := fun x : ℝ => x) h0 aestronglyMeasurable_id
    rw [hmap, integral_id_gaussianReal] at this
    exact this.symm
  · have := variance_map (X := id) (μ := iidGaussianLaw) measurable_id.aemeasurable h0
    rw [hmap, variance_id_gaussianReal] at this
    exact this.symm

/-- **Non-vacuity of the moment-condition CLT with unbounded support**: for i.i.d. `N(1, 1)`
observations, `n Var |m̂ₙ| → 1`. -/
theorem tendsto_mul_variance_absMean_gaussian :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => absMean n (fun j => ω j); iidGaussianLaw])
      atTop (𝓝 1) := by
  obtain ⟨hXm, hX, hident, -⟩ := iidGaussianLaw_hyps
  obtain ⟨hXp, hm, hvar⟩ := iidGaussianLaw_moments
  have := tendsto_mul_variance_absMean (X := fun i (ω : ℕ → ℝ) => ω i) hXm hX hident
    (p := 3) (by norm_num) hXp (by rw [hm]; norm_num)
  rwa [hvar] at this

/-- **Non-vacuity of the moment-condition CLT with unbounded support**: for i.i.d. `N(1, 1)`
observations, `√n (|m̂ₙ| − E|m̂ₙ|) ⇝ N(0, 1)`. -/
theorem tendstoInDistribution_absMean_gaussian {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) => Real.sqrt n *
      (absMean n (fun j => ω j) - ∫ ω', absMean n (fun j => ω' j) ∂iidGaussianLaw))
      atTop Y (fun _ => iidGaussianLaw) P' := by
  obtain ⟨hXm, hX, hident, -⟩ := iidGaussianLaw_hyps
  obtain ⟨hXp, hm, hvar⟩ := iidGaussianLaw_moments
  refine tendstoInDistribution_absMean (X := fun i (ω : ℕ → ℝ) => ω i) hXm hX hident
    (p := 3) (by norm_num) hXp (by rw [hm]; norm_num) ?_
  rw [hvar]
  simpa using hY

end Gaussian

end EmpiricalProcess.DelBarrioLoubes
