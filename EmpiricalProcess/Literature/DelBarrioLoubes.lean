/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.RademacherLimsup
import Mathlib.Probability.CentralLimitTheorem

/-!
# del Barrio and Loubes (2019): the Efron–Stein route to the CLT for transport costs

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

The paper proves (Theorem 4.1, p. 944) that for i.i.d. `X₁, …, Xₙ ~ P` on `ℝᵈ` and a fixed `Q`,
both satisfying condition (3) (p. 932) and having moments of order `4 + δ`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))` with
`σ²(P, Q) = Var(‖X‖² − 2φ₀(X))`, `φ₀` an optimal transportation potential from `P` to `Q`.
The proof has three layers:

1. *Uniqueness and stability of optimal potentials* (§2: Lemma 2.1, Corollary 2.2,
   Theorems 2.6, 2.8 and 2.10, pp. 931–937), via graphical convergence of subdifferentials.
2. *Variance bounds* (§3: Theorems 3.1 and 3.2, pp. 938–942) via the Efron–Stein inequality.
   In the proof of Theorem 3.2 (pp. 940–941) the empirical cost is written in the Kantorovich
   dual form `W₂²(Pₙ, Q) = ∫ (‖x‖² − 2φₙ) dPₙ + ∫ (‖y‖² − 2ψₙ) dQ`, and every dual-feasible
   pair gives a lower bound. Replacing `X₁` by an independent copy `X₁'` therefore changes the
   remainder `Rₙ = W₂²(Pₙ, Q) − ∫ (‖x‖² − 2φ₀) dPₙ` by at most
   `(2/n)[(φ₀ − φₙ)(X₁) − (φ₀ − φₙ)(X₁')]` (the first display on p. 941), and
   `n Var(Rₙ) → 0` follows from (10) by the Efron–Stein inequality (7) (p. 938).
3. *The CLT* (§4, Theorem 4.1, p. 944): `√n(W₂² − E W₂²) = n^{-1/2} ∑ (aᵢ − E aᵢ) + √n(Rₙ −
   E Rₙ)` with `aᵢ = ‖Xᵢ‖² − 2φ₀(Xᵢ)`, and the classical CLT.

This file formalizes layers 2 and 3 for an abstract *dual-representation functional* and leaves
layer 1, and the Kantorovich duality itself, as explicit hypotheses.

## Setting (the library's own abstraction)

A sample is a point `x : ℕ → 𝒳`, of which the statistic of size `n` uses `x 0, …, x (n-1)`.
`Θ` is an arbitrary index set of "dual-feasible potentials"; to `θ : Θ` correspond a function
`a θ : 𝒳 → ℝ` (in the paper `a θ x = ‖x‖² − 2φ_θ(x)`) and a constant `b θ : ℝ` (in the paper
`b θ = ∫ (‖y‖² − 2ψ_θ) dQ`). The empirical dual objective is
`dualObj a b n θ x = n⁻¹ ∑_{j<n} a θ (x j) + b θ`. A statistic `T n x` has a *dual
representation with optimizer `θhat`* (`IsDualRep`) if
* `dualObj a b n θ x ≤ T n x` for all `θ` (weak duality: every feasible pair is a lower bound),
* `T n x = dualObj a b n (θhat n x) x` (the dual optimum is attained at `θhat n x`).
For `T n x = W₂²(Pₙ, Q)` with `Pₙ` the empirical measure of `x 0, …, x (n-1)` this is the
Kantorovich duality (2) (p. 930) together with existence of optimal potentials (both quoted in
the paper from Villani (2003), Theorems 1.3 and 2.9); neither is proved here, nor is the
transport cost defined: `IsDualRep` is the interface. `a₀ : 𝒳 → ℝ` is a fixed function (the
paper's `‖x‖² − 2φ₀(x)`), and `remainder T a₀ n x = T n x − n⁻¹ ∑_{j<n} a₀ (x j)` is the
paper's `Rₙ` (Theorem 3.2, p. 940).

## Main declarations

* `remainder_sub_update_le` — the dual sandwich of the proof of Theorem 3.2 (p. 940, last
  display, to p. 941, first display): replacing `x i` by `z` lowers the remainder by at most
  `n⁻¹ [(a θ̂ − a₀)(x i) − (a θ̂ − a₀)(z)]`, `θ̂ = θhat n x`.
  `sq_remainder_sub_update_le` is the two-sided squared form (`incr`).
* `variance_remainder_le` — the Efron–Stein variance bound for a dual-representation
  functional: `Var Rₙ ≤ n⁻² ∑_{i<n} E incr`, where the independent copy of `Xᵢ` is `X_{n+i}`.
  With `a₀ = 0` it is a dual-form variance bound for `T` itself (compare Theorem 3.1, p. 938).
* `tendsto_mul_variance_remainder` — Theorem 3.2 (p. 940) in abstract form: `n Var Rₙ → 0`,
  given `hstab`: the averaged increment bound tends to `0`. `hstab` (`L²` convergence of the
  averaged sandwich bound) implies the paper's (10) via
  `sq_remainder_sub_update_le`; it is stronger than (10), and the paper does not prove it.
  Under bounded supports with suitably normalised potentials it follows from the a.s.
  convergence (9) (Theorem 2.8) by bounded convergence, the potentials then being uniformly
  Lipschitz and bounded.
* `tendsto_integral_sq_linearization` — the `L²` linearization
  `E[√n(Tₙ − E Tₙ) − n^{-1/2} ∑_{i<n} (a₀(Xᵢ) − E a₀(Xᵢ))]² → 0`.
* `tendstoInDistribution_sqrt_mul_sub` — the first assertion of Theorem 4.1 (p. 944) in
  abstract form: `√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`, by Mathlib's CLT
  (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`) and the Slutsky-type
  `MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`.

## Deviations and what is not formalized

* **Efron–Stein form.** The paper uses `Var Z ≤ ½ ∑ E(Z − Zᵢ)² = ∑ E(Z − Zᵢ)²₊` and, for
  symmetric `f`, (7): `Var Z ≤ n E(Z − Z')²₊` (p. 938). The library's `efronStein`
  (`EmpiricalProcess.Bootstrap.RademacherLimsup`) gives `Var f ≤ ∑ E(f − gᵢ)²` with `gᵢ`
  free of coordinate `i`; it is applied with `2n` coordinates and `gᵢ = f` with `xᵢ` replaced by
  `x_{n+i}`. This loses the factor `½` (constants are irrelevant for `n Var Rₙ → 0`), and the
  one-sided bound `(Z − Zᵢ)₊` of the paper is replaced by a two-sided one: `incr` contains the
  sandwich increment both for the original sample and for the sample with `xᵢ` replaced. The
  paper never needs the second term, since `½ E(Z − Zᵢ)² = E(Z − Zᵢ)²₊` already uses the swap
  symmetry of `(Xᵢ, Xᵢ')`. Under i.i.d. sampling the two summands of `incr` have equal
  expectation (swap `Xᵢ` and `X_{n+i}`), so `hstab` is equivalent to the same condition for
  the first summand alone; this remark is not formalized.
  The variance bound is stated with the sum over `i < n`; symmetry of `T` is not assumed.
* **Boundedness.** `efronStein` is proved for bounded functions, so `T` and `a₀` are assumed
  bounded (`|T n x| ≤ C`, `|a₀| ≤ K`). This covers `P` and `Q` with bounded supports, taking
  `𝒳` to be a bounded set containing `supp P` and `Θ` normalised potential pairs (then `a₀`
  and the potentials are bounded, being Lipschitz with constant `sup_{supp Q} ‖y‖` on `𝒳`), but
  not the paper's moment conditions (finite moments of order `4 + δ`). `T n` is assumed
  measurable and to depend only on the first `n` coordinates.
* **Stability of potentials is a hypothesis.** The convergence (10), `n² E(Rₙ − Rₙ')²₊ → 0`
  (p. 940), is derived in the paper from the a.s. convergence `n(Rₙ − Rₙ')₊ → 0`, obtained from
  the potential bound and the a.s. convergence (9) of centred optimal potentials (Theorem 2.8,
  p. 935, which rests on Lemma 2.1, Theorems 2.5–2.6 and Proposition 2.7 and on Rockafellar
  (1970) and Rockafellar–Wets (1998)), plus uniform integrability from the separate primal
  bound of the proof of Theorem 3.1 with the `4 + δ` moments (pp. 941–942). Lemma 2.1
  (`EmpiricalProcess.Literature.DelBarrioLoubesConvexPotential`), Proposition 2.4, Theorem 2.5
  and Theorem 2.6 (`EmpiricalProcess.Literature.DelBarrioLoubesGraphical`,
  `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential`), Proposition 2.7 and
  Theorem 2.8 (`EmpiricalProcess.Literature.DelBarrioLoubesPotentialStability`, with the weak
  convergence of optimal plans as a hypothesis) and Theorem 2.10
  (`EmpiricalProcess.Literature.DelBarrioLoubesL2Stability`, abstract form) are formalized
  separately, but they are not used to derive `hstab` here (Theorem 2.8 is used to derive
  `hstab` in `EmpiricalProcess.Literature.DelBarrioLoubesStabilityCLT`). Instead, `hstab`
  (`L²` convergence of the averaged sandwich bound) implies the paper's (10) via
  `sq_remainder_sub_update_le`; it is stronger than (10), and the paper does not prove it.
  Under bounded supports with suitably normalised potentials it follows from the a.s.
  convergence (9) (Theorem 2.8) by bounded convergence, the potentials then being uniformly
  Lipschitz and bounded. `hstab` is derived from a compact space of potentials, continuity in
  the uniform norm and uniqueness of the population optimizer up to constants in
  `EmpiricalProcess.Literature.DelBarrioLoubesStability` (`tendsto_avg_integral_incr_of_compact`).
  The integrability hypothesis `hint` implicitly requires measurability of
  `ω ↦ θhat n (X ω)`; a measurable optimal selection for the transport cost is constructed in
  `EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT`, where all hypotheses are derived
  for `Tₙ = W₂²(Pₙ, Q)` with bounded supports.
  This file does not contain Theorem 3.1 (the primal bound with explicit `C(P, Q)`, p. 938;
  see `EmpiricalProcess.Literature.DelBarrioLoubesPrimal`), the first claim of Theorem 3.3 (see
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSamplePrimal`), the second claim of
  Theorem 3.3 and the two-sample part of Theorem 4.1 (see
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSample`, in abstract form, and
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleCLT` for `W₂²(Pₙ, Qₘ)` with bounded
  supports), or the variance limit
  `n Var W₂²(Pₙ, Q) → σ²(P, Q)` in Theorem 4.1 (see
  `EmpiricalProcess.Literature.DelBarrioLoubesVariance`, in abstract form). The semi-discrete
  duality behind Proposition 4.2 (p. 945) is in
  `EmpiricalProcess.Literature.DelBarrioLoubesDiscrete`, and the finitely supported case
  (Theorem 4.3, p. 948) in `EmpiricalProcess.Literature.DelBarrioLoubesFinite`.
* **Centring.** The linearization is stated with `∑ E a₀(Xᵢ)`; under identical distribution
  (assumed in the CLT) this is `n E a₀(X₀)`, the paper's `n ∫ a₀ dP`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {𝒳 Θ : Type*}

/-! ### The dual representation and the sandwich -/

/-- The empirical dual objective `n⁻¹ ∑_{j<n} a θ (x j) + b θ` (in the paper,
`∫ (‖x‖² − 2φ_θ) dPₙ + ∫ (‖y‖² − 2ψ_θ) dQ`, proof of Theorem 3.2, p. 940). -/
noncomputable def dualObj (a : Θ → 𝒳 → ℝ) (b : Θ → ℝ) (n : ℕ) (θ : Θ) (x : ℕ → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, a θ (x j) + b θ

/-- `T` has a dual representation over `Θ` with optimizer `θhat`: every `θ` gives a lower bound
and `θhat n x` attains it, for sample sizes `n ≥ 1` (for `n = 0`, `dualObj = b θ` and no
condition is imposed). For the quadratic transport cost this is the Kantorovich duality (2)
(p. 930) for `n ≥ 1` with existence of optimal potentials; it is the library's interface, not
proved here. -/
structure IsDualRep (T : ℕ → (ℕ → 𝒳) → ℝ) (a : Θ → 𝒳 → ℝ) (b : Θ → ℝ)
    (θhat : ℕ → (ℕ → 𝒳) → Θ) : Prop where
  le : ∀ n, 0 < n → ∀ θ x, dualObj a b n θ x ≤ T n x
  eq : ∀ n, 0 < n → ∀ x, T n x = dualObj a b n (θhat n x) x

/-- The remainder `Rₙ = T n x − n⁻¹ ∑_{j<n} a₀ (x j)` (Theorem 3.2, p. 940). -/
noncomputable def remainder (T : ℕ → (ℕ → 𝒳) → ℝ) (a₀ : 𝒳 → ℝ) (n : ℕ) (x : ℕ → 𝒳) : ℝ :=
  T n x - (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (x j)

/-- The potential difference `a θ − a₀` (in the paper `2(φ₀ − φ_θ)`). -/
def pdiff (a : Θ → 𝒳 → ℝ) (a₀ : 𝒳 → ℝ) (θ : Θ) (y : 𝒳) : ℝ := a θ y - a₀ y

/-- The squared two-sided increment bound for replacing `x i` by `z` (library's own). -/
noncomputable def incr (a : Θ → 𝒳 → ℝ) (a₀ : 𝒳 → ℝ) (θhat : ℕ → (ℕ → 𝒳) → Θ) (n i : ℕ)
    (x : ℕ → 𝒳) (z : 𝒳) : ℝ :=
  (pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z) ^ 2 +
    (pdiff a a₀ (θhat n (Function.update x i z)) z -
      pdiff a a₀ (θhat n (Function.update x i z)) (x i)) ^ 2

theorem sum_update_eq (g : 𝒳 → ℝ) {n i : ℕ} (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    ∑ j ∈ range n, g (Function.update x i z j) = ∑ j ∈ range n, g (x j) - g (x i) + g z := by
  have hmem : i ∈ range n := mem_range.2 hi
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have : ∑ j ∈ (range n).erase i, g (Function.update x i z j) =
      ∑ j ∈ (range n).erase i, g (x j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this, Function.update_self]
  ring

theorem dualObj_sub_update (a : Θ → 𝒳 → ℝ) (b : Θ → ℝ) (θ : Θ) {n i : ℕ} (hi : i < n)
    (x : ℕ → 𝒳) (z : 𝒳) :
    dualObj a b n θ x - dualObj a b n θ (Function.update x i z) =
      (n : ℝ)⁻¹ * (a θ (x i) - a θ z) := by
  simp only [dualObj]
  rw [sum_update_eq (a θ) hi]
  ring

variable {T : ℕ → (ℕ → 𝒳) → ℝ} {a : Θ → 𝒳 → ℝ} {b : Θ → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ}
  {a₀ : 𝒳 → ℝ}

/-- **The dual sandwich** (proof of Theorem 3.2, pp. 940–941): replacing `x i` by `z` lowers
`Rₙ` by at most `n⁻¹ [(a θ̂ − a₀)(x i) − (a θ̂ − a₀)(z)]`, with `θ̂ = θhat n x` optimal for `x`. -/
theorem remainder_sub_update_le (hrep : IsDualRep T a b θhat) (a₀ : 𝒳 → ℝ) {n i : ℕ}
    (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    remainder T a₀ n x - remainder T a₀ n (Function.update x i z) ≤
      (n : ℝ)⁻¹ * (pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z) := by
  have hn : 0 < n := by omega
  have h1 := hrep.eq n hn x
  have h2 := hrep.le n hn (θhat n x) (Function.update x i z)
  have h3 := dualObj_sub_update a b (θhat n x) hi x z
  have h4 : remainder T a₀ n x - remainder T a₀ n (Function.update x i z) =
      T n x - T n (Function.update x i z) - (n : ℝ)⁻¹ * (a₀ (x i) - a₀ z) := by
    simp only [remainder]
    rw [sum_update_eq a₀ hi]
    ring
  have h5 : (n : ℝ)⁻¹ * (pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z) =
      (n : ℝ)⁻¹ * (a (θhat n x) (x i) - a (θhat n x) z) - (n : ℝ)⁻¹ * (a₀ (x i) - a₀ z) := by
    simp only [pdiff]
    ring
  rw [h4, h5]
  linarith

/-- The two-sided squared form of the sandwich:
`(Rₙ(x) − Rₙ(x with xᵢ ↦ z))² ≤ n⁻² incr`. -/
theorem sq_remainder_sub_update_le (hrep : IsDualRep T a b θhat) (a₀ : 𝒳 → ℝ) {n i : ℕ}
    (hi : i < n) (x : ℕ → 𝒳) (z : 𝒳) :
    (remainder T a₀ n x - remainder T a₀ n (Function.update x i z)) ^ 2 ≤
      ((n : ℝ)⁻¹) ^ 2 * incr a a₀ θhat n i x z := by
  set x' := Function.update x i z
  have h1 := remainder_sub_update_le hrep a₀ hi x z
  have h2 := remainder_sub_update_le hrep a₀ hi x' (x i)
  have hx' : Function.update x' i (x i) = x := by simp [x']
  have hz : x' i = z := by simp [x']
  rw [hx', hz] at h2
  set d := remainder T a₀ n x - remainder T a₀ n x'
  set u := pdiff a a₀ (θhat n x) (x i) - pdiff a a₀ (θhat n x) z
  set v := pdiff a a₀ (θhat n x') z - pdiff a a₀ (θhat n x') (x i)
  have he : ((n : ℝ)⁻¹) ^ 2 * incr a a₀ θhat n i x z =
      ((n : ℝ)⁻¹ * u) ^ 2 + ((n : ℝ)⁻¹ * v) ^ 2 := by
    simp only [incr]
    ring
  rw [he]
  rcases le_total 0 d with hd | hd
  · have : d ^ 2 ≤ ((n : ℝ)⁻¹ * u) ^ 2 := pow_le_pow_left₀ hd h1 2
    nlinarith [sq_nonneg ((n : ℝ)⁻¹ * v)]
  · have h2' : -d ≤ (n : ℝ)⁻¹ * v := by linarith
    have : (-d) ^ 2 ≤ ((n : ℝ)⁻¹ * v) ^ 2 := pow_le_pow_left₀ (by linarith) h2' 2
    nlinarith [sq_nonneg ((n : ℝ)⁻¹ * u)]

/-! ### Measurability, boundedness and dependence of the remainder -/

theorem abs_inv_mul_sum_le {g : 𝒳 → ℝ} {K : ℝ} (hg : ∀ y, |g y| ≤ K) (n : ℕ) (x : ℕ → 𝒳) :
    |(n : ℝ)⁻¹ * ∑ j ∈ range n, g (x j)| ≤ K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg (x 0))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hK
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hn']
  calc |∑ j ∈ range n, g (x j)| ≤ ∑ j ∈ range n, |g (x j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range n, K := sum_le_sum fun j _ => hg _
    _ = n * K := by simp

theorem abs_remainder_le {C K : ℝ} (hTC : ∀ n x, |T n x| ≤ C) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (n : ℕ) (x : ℕ → 𝒳) : |remainder T a₀ n x| ≤ C + K :=
  (abs_sub _ _).trans (add_le_add (hTC n x) (abs_inv_mul_sum_le ha₀K n x))

theorem remainder_dependsOn (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ)) (a₀ : 𝒳 → ℝ)
    (n : ℕ) : DependsOn (remainder T a₀ n) (range n : Set ℕ) := by
  intro x y hxy
  simp only [remainder]
  rw [hTd n hxy, sum_congr rfl fun j hj => by rw [hxy j (by simpa using hj)]]

section Probability

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

theorem measurable_remainder (hTm : ∀ n, Measurable (T n)) (ha₀m : Measurable a₀) (n : ℕ) :
    Measurable (remainder T a₀ n) :=
  (hTm n).sub ((Finset.measurable_fun_sum (Finset.range n) fun j _ =>
    ha₀m.comp (measurable_pi_apply j : Measurable fun x : ℕ → 𝒳 => x j)).const_mul (n : ℝ)⁻¹)

/-! ### The Efron–Stein variance bound -/

/-- **Efron–Stein bound for a dual-representation functional** (the Efron–Stein argument of
Theorem 3.2, pp. 940–941; compare the primal bound of Theorem 3.1, p. 938).
For independent `X₀, X₁, …`,
`Var Rₙ ≤ n⁻² ∑_{i<n} E incr(X, X_{n+i})`, the coordinate `X_{n+i}` serving as the independent
copy of `Xᵢ`. With `a₀ = 0`, `Rₙ = Tₙ`. Hypotheses beyond the paper's: boundedness,
measurability and finite dependence of `T`, boundedness of `a₀`, integrability of the
increments `hint`, which implicitly requires measurability of `ω ↦ θhat n (X ω)` (see the
module docstring). -/
theorem variance_remainder_le (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K) (n : ℕ)
    (hint : ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ) :
    ∫ ω, (remainder T a₀ n (fun j => X j ω) -
        ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ ≤
      ((n : ℝ)⁻¹) ^ 2 *
        ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ := by
  classical
  set R := remainder T a₀ n with hR
  have hRm : Measurable R := measurable_remainder hTm ha₀m n
  have hRC : ∀ x, |R x| ≤ C + K := abs_remainder_le hTC ha₀K n
  have hRd : DependsOn R (range n : Set ℕ) := remainder_dependsOn hTd a₀ n
  let g : ℕ → (ℕ → 𝒳) → ℝ := fun i =>
    if i < n then fun x => R (Function.update x i (x (n + i))) else R
  have hupd : ∀ i, Measurable fun x : ℕ → 𝒳 => Function.update x i (x (n + i)) := fun i =>
    (measurable_update' (a := i)).comp (measurable_id.prodMk (measurable_pi_apply (n + i)))
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    simp only [g]
    split_ifs
    · exact hRm.comp (hupd i)
    · exact hRm
  have hgC : ∀ i x, |g i x| ≤ C + K := by
    intro i x
    simp only [g]
    split_ifs
    · exact hRC _
    · exact hRC _
  have hgd : ∀ i ∈ range (n + n), DependsOn (g i) ((range (n + n)).erase i : Set ℕ) := by
    intro i hi
    have hi' : i < n + n := mem_range.1 hi
    simp only [g]
    split_ifs with hin
    · intro x y hxy
      refine hRd fun j hj => ?_
      have hj' : j < n := by simpa using hj
      rcases eq_or_ne j i with rfl | hji
      · simp only [Function.update_self]
        exact hxy (n + j) (by simp; omega)
      · simp only [Function.update_of_ne hji]
        exact hxy j (by simp; omega)
    · refine hRd.mono fun j hj => ?_
      have hj' : j < n := by simpa using hj
      simp
      omega
  have hES := efronStein hXm hX (n + n) R g (C + K) hRm hRC
    (hRd.mono fun j hj => by simp at hj ⊢; omega) hgm hgC hgd
  refine hES.trans ?_
  rw [sum_range_add]
  have hzero : ∀ k ∈ range n,
      ∫ ω, (R (fun i => X i ω) - g (n + k) (fun i => X i ω)) ^ 2 ∂μ = 0 := by
    intro k _
    have : ¬ n + k < n := by omega
    simp [g, this]
  rw [sum_eq_zero hzero, add_zero, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hin : i < n := mem_range.1 hi
  rw [← integral_const_mul]
  have hsample : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  refine integral_mono ?_ ((hint i hin).const_mul _) fun ω => ?_
  · refine integrable_of_abs_le (((hRm.sub (hgm i)).pow_const 2).comp hsample)
      (C := (C + K + (C + K)) ^ 2) fun ω => ?_
    exact abs_sq_le_of_le (abs_sub_le_add_of_le (hRC _) (hgC i _))
  · simp only [g, hin, ite_true]
    exact sq_remainder_sub_update_le hrep a₀ hin _ _

theorem natCast_mul_inv_sq (n : ℕ) : (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **Theorem 3.2** (p. 940), abstract form: if the averaged increment bound tends to `0`
(`hstab`), then `n Var Rₙ → 0`. `hstab` (`L²` convergence of the averaged sandwich bound)
implies the paper's (10) via `sq_remainder_sub_update_le`; it is stronger than (10), and the
paper does not prove it. Under bounded supports with suitably normalised potentials it follows
from the a.s. convergence (9) (Theorem 2.8) by bounded convergence, the potentials then being
uniformly Lipschitz and bounded. `hint` implicitly requires measurability of
`ω ↦ θhat n (X ω)`. -/
theorem tendsto_mul_variance_remainder (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ)
    (hstab : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω, (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hstab
    (fun n => mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun ω => sq_nonneg _))
    fun n => ?_
  have h := variance_remainder_le hXm hX hrep hTm hTC hTd ha₀m ha₀K n (hint n)
  calc _ ≤ (n : ℝ) * (((n : ℝ)⁻¹) ^ 2 *
        ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
    _ = _ := by rw [← mul_assoc, natCast_mul_inv_sq]

/-! ### The `L²` linearization and the CLT -/

/-- The linearization error
`√n(Tₙ − E Tₙ) − n^{-1/2} ∑_{i<n} (a₀(Xᵢ) − E a₀(Xᵢ))`. -/
noncomputable def linErr (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (T : ℕ → (ℕ → 𝒳) → ℝ)
    (a₀ : 𝒳 → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ) -
    (Real.sqrt n)⁻¹ * ∑ i ∈ range n, (a₀ (X i ω) - ∫ ω', a₀ (X i ω') ∂μ)

theorem sqrt_mul_inv (n : ℕ) : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  field_simp
  nlinarith [hs]

theorem linErr_eq (hXm : ∀ i, Measurable (X i)) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K) (n : ℕ)
    (ω : Ω) :
    linErr μ X T a₀ n ω = Real.sqrt n * (remainder T a₀ n (fun j => X j ω) -
      ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ) := by
  have hTi : Integrable (fun ω => T n fun j => X j ω) μ :=
    integrable_comp_sample hXm (hTm n) (hTC n)
  have hai : ∀ i, Integrable (fun ω => a₀ (X i ω)) μ := fun i =>
    integrable_of_abs_le (ha₀m.comp (hXm i)) fun ω => ha₀K _
  have hER : ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ =
      ∫ ω', T n (fun j => X j ω') ∂μ - (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω', a₀ (X i ω') ∂μ := by
    simp only [remainder]
    rw [integral_sub hTi ((integrable_finsetSum _ fun i _ => hai i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ => hai i]
  rw [hER, linErr, sum_sub_distrib, ← sqrt_mul_inv]
  simp only [remainder]
  ring

/-- **`L²` linearization**: under the hypotheses of `tendsto_mul_variance_remainder`
(including `hint`, which implicitly requires measurability of `ω ↦ θhat n (X ω)`),
`E[√n(Tₙ − E Tₙ) − n^{-1/2} ∑_{i<n} (a₀(Xᵢ) − E a₀(Xᵢ))]² → 0`. -/
theorem tendsto_integral_sq_linearization (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ)
    (hstab : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, linErr μ X T a₀ n ω ^ 2 ∂μ) atTop (𝓝 0) := by
  refine (tendsto_mul_variance_remainder hXm hX hrep hTm hTC hTd ha₀m ha₀K hint
    hstab).congr fun n => ?_
  simp_rw [linErr_eq hXm hTm hTC ha₀m ha₀K n, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [integral_const_mul]

/-- Chebyshev: `E Dₙ² → 0` implies `Dₙ → 0` in probability. -/
theorem tendstoInMeasure_zero_of_integral_sq {D : ℕ → Ω → ℝ}
    (hint : ∀ n, Integrable (fun ω => D n ω ^ 2) μ)
    (h : Tendsto (fun n => ∫ ω, D n ω ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ D atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  have hbound : ∀ n, μ {ω | ε ≤ dist (D n ω) ((0 : Ω → ℝ) ω)} ≤
      ENNReal.ofReal ((∫ ω, D n ω ^ 2 ∂μ) / ε ^ 2) := by
    intro n
    have hsub : {ω | ε ≤ dist (D n ω) ((0 : Ω → ℝ) ω)} ⊆ {ω | ε ^ 2 ≤ D n ω ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω ⊢
      have := pow_le_pow_left₀ hε.le hω 2
      rwa [sq_abs] at this
    have hcheb := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => sq_nonneg (D n ω)) (hint n) (ε ^ 2)
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hε2]
    linarith
  have hlim : Tendsto (fun n => ENNReal.ofReal ((∫ ω, D n ω ^ 2 ∂μ) / ε ^ 2)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h.div_const (ε ^ 2))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hbound

/-- **Theorem 4.1** (p. 944), first assertion, abstract form: for i.i.d. `X₀, X₁, …`, under the
hypotheses of `tendsto_mul_variance_remainder` (including `hint`, which implicitly requires
measurability of `ω ↦ θhat n (X ω)`), `√n(Tₙ − E Tₙ) ⇝ N(0, Var a₀(X₀))`. In the
paper `σ²(P, Q) = ∫ (‖x‖² − 2φ₀)² dP − (∫ (‖x‖² − 2φ₀) dP)²`. -/
theorem tendstoInDistribution_sqrt_mul_sub (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hrep : IsDualRep T a b θhat) {C K : ℝ} (hTm : ∀ n, Measurable (T n))
    (hTC : ∀ n x, |T n x| ≤ C) (hTd : ∀ n, DependsOn (T n) (range n : Set ℕ))
    (ha₀m : Measurable a₀) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (hint : ∀ n, ∀ i < n,
      Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ)
    (hstab : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, ∫ ω, incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) ∂μ)
      atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => a₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (T n (fun j => X j ω) - ∫ ω', T n (fun j => X j ω') ∂μ))
      atTop Y (fun _ => μ) P' := by
  let ξ : ℕ → Ω → ℝ := fun i ω => a₀ (X i ω)
  have hξm : ∀ i, Measurable (ξ i) := fun i => ha₀m.comp (hXm i)
  have hξ2 : MemLp (ξ 0) 2 μ :=
    MemLp.of_bound (hξm 0).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using ha₀K (X 0 ω))
  have hξind : iIndepFun ξ μ := by
    have h := iIndepFun.comp hX (fun _ => a₀) fun _ => ha₀m
    exact h
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ := fun i => by
    have h := IdentDistrib.comp (hident i) ha₀m
    exact h
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := ξ) hY hξ2 hξind hξid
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
  refine tendstoInMeasure_zero_of_integral_sq (fun n => ?_)
    (tendsto_integral_sq_linearization hXm hX hrep hTm hTC hTd ha₀m ha₀K hint hstab)
  have hRm : Measurable (remainder T a₀ n) := measurable_remainder hTm ha₀m n
  simp_rw [linErr_eq hXm hTm hTC ha₀m ha₀K n]
  set m := ∫ ω', remainder T a₀ n (fun j => X j ω') ∂μ
  refine integrable_of_abs_le (((measurable_const.mul ((hRm.comp hsample).sub
    measurable_const)).pow_const 2)) (C := (Real.sqrt n * (C + K + |m|)) ^ 2) fun ω => ?_
  refine abs_sq_le_of_le ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (abs_remainder_le hTC ha₀K n _) le_rfl))
    (Real.sqrt_nonneg _)

end Probability

end EmpiricalProcess.DelBarrioLoubes
