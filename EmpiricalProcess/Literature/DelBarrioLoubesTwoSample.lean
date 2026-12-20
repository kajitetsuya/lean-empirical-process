/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesVariance
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Logic.Equiv.Nat

/-!
# del Barrio and Loubes (2019): the two-sample transport cost

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

For i.i.d. `X₁, …, Xₙ ~ P` and i.i.d. `Y₁, …, Yₘ ~ Q`, independent of each other, with
empirical measures `Pₙ` and `Qₘ`, the paper proves (Theorem 3.3, second claim, p. 942)
`nm/(n+m) Var Rₙ,ₘ → 0` for
`Rₙ,ₘ = W₂²(Pₙ, Qₘ) − ∫ (‖x‖² − 2φ₀) dPₙ − ∫ (‖y‖² − 2ψ₀) dQₘ`, and (Theorem 4.1, second part,
p. 944), when `n, m → ∞` with `n/(n+m) → λ ∈ (0, 1)`,
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − λ)σ²(P, Q) + λσ²(Q, P)` and
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − λ)σ²(P, Q) + λσ²(Q, P))`.
The proof (pp. 942–944) is the one-sample Efron–Stein argument applied to each sample: the
cost has the Kantorovich dual form `∫ (‖x‖² − 2φ) dPₙ + ∫ (‖y‖² − 2ψ) dQₘ` over dual-feasible
pairs, with equality at the optimal pair.

This file formalizes these results for an abstract *two-sample dual-representation functional*,
the two-sample analogue of `IsDualRep` (`EmpiricalProcess.Literature.DelBarrioLoubes`).

## Setting (the library's own abstraction)

Samples are `x, y : ℕ → 𝒳`; the statistic of sizes `(n, m)` uses `x 0, …, x (n-1)` and
`y 0, …, y (m-1)`. To `θ : Θ` correspond `a θ, c θ : 𝒳 → ℝ` and `b θ : ℝ` (in the paper
`a θ = ‖·‖² − 2φ_θ`, `c θ = ‖·‖² − 2ψ_θ`, `b = 0`), and
`dualObj₂ a c b n m θ x y = n⁻¹ ∑_{j<n} a θ (x j) + m⁻¹ ∑_{k<m} c θ (y k) + b θ`.
`IsDualRep₂ T a c b θhat`: for `n, m ≥ 1`, every `θ` gives a lower bound for `T n m x y` and
`θhat n m x y` attains it. For `T n m x y = W₂²(Pₙ, Qₘ)` this is the Kantorovich duality (2)
(p. 930) with attained optimal potentials, quoted in the paper from Villani (2003), Theorems
1.3 and 2.9; it is not proved in this file (for samples in a compact set it is
`isDualRep₂_twoSampleQuadCost` in `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleCLT`;
the population duality for finite second moments is `quadKantorovichDuality_of_memLp` in
`EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`).
`a₀, c₀` are the paper's `‖·‖² − 2φ₀` and `‖·‖² − 2ψ₀`.

Independence of the two samples is the hypothesis `iIndepFun (Sum.elim X Y) μ` (all of
`X₀, X₁, …, Y₀, Y₁, …` jointly independent). Internally the samples are interleaved into the
pooled sequence `poolSamples X Y` (`X_j` at `2j`, `Y_k` at `2k+1`), to which the library's
`efronStein` applies. Both samples take values in the same space `𝒳` (in the paper `ℝᵈ`).

## Main declarations

* `variance_remainder₂_le` — the Efron–Stein bound for `Rₙ,ₘ` (proof of Theorem 3.3, second
  claim, pp. 943–944): `Var Rₙ,ₘ ≤ n⁻² ∑_{i<n} E incrX₂ + m⁻² ∑_{k<m} E incrY₂`, the independent
  copies being `X_{n+i}` and `Y_{m+k}`.
* `tendsto_mul_variance_remainder₂` — **Theorem 3.3** (p. 942), second claim, abstract form:
  `nm/(n+m) Var Rₙ,ₘ → 0` along sequences `(n_k, m_k)`, given the stability hypotheses
  `hstabX`, `hstabY` (the averaged increment bounds of each sample tend to `0`).
* `tendsto_integral_sq_linearization₂` — the `L²` linearization
  `E[√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) − (√(1−ρ) Uₙ + √ρ Vₘ)]² → 0`, with `Uₙ`, `Vₘ` the normalized
  sums of `a₀(Xⱼ)` and `c₀(Yₖ)` (`normalizedSumCentered`).
* `tendsto_mul_variance₂` — **Theorem 4.1** (p. 944), third display, abstract form:
  `nm/(n+m) Var Tₙ,ₘ → (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀)`.
* `tendstoInDistribution_two_sample` — **Theorem 4.1** (p. 944), fourth display, abstract form:
  `√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) ⇝ N(0, (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀))`, via Mathlib's CLT,
  the characteristic functions of independent sums (Lévy's continuity theorem) and Slutsky.
* `isDualRep₂_twoSampleMean`, `tendsto_mul_variance₂_twoSampleMean`,
  `tendstoInDistribution_two_sample_twoSampleMean` — non-vacuity: the sum of the two empirical
  means `n⁻¹ ∑ a₀(xⱼ) + m⁻¹ ∑ c₀(yₖ)` satisfies every hypothesis. Its remainder vanishes; the
  example shows that the hypotheses hold together with a nondegenerate limit whenever
  `ρ ∈ (0, 1)` and `a₀(X₀)` or `c₀(Y₀)` is not almost surely constant (for `ρ = 0` or `1`,
  whenever the corresponding one is not), and is not an example of a nonlinear cost.

## Deviations and what is not formalized

* **ρ.** The sizes satisfy `n_k, m_k → ∞` and `n_k/(n_k + m_k) → ρ` (the paper's `λ`). The
  paper assumes `λ ∈ (0, 1)`; here the limit `ρ` lies in `[0, 1]` and the endpoints are
  allowed. The remainder bound `tendsto_mul_variance_remainder₂` needs neither
  `n_k, m_k → ∞` nor the limit `ρ`.
* **Efron–Stein form.** The paper uses `Var Z ≤ ½ ∑ E(Z − Zᵢ)² = ∑ E(Z − Zᵢ)²₊` (p. 938),
  applied to each sample. The library's `efronStein` gives `Var f ≤ ∑ E(f − gᵢ)²` with `gᵢ`
  free of coordinate `i`; it is applied to the pooled sequence with `gᵢ = f` with the `i`-th
  observation replaced by its independent copy. This loses the factor `½` (constants are
  irrelevant for the limits), and the one-sided bound `(Z − Zᵢ)₊` of the paper is replaced by
  a two-sided one: `incrX₂` and `incrY₂` contain the sandwich increment both for the original
  samples and for the samples with the observation replaced. The paper never needs the second
  term, since `½ E(Z − Zᵢ)² = E(Z − Zᵢ)²₊` already uses the swap symmetry of the observation
  and its copy.
* **Boundedness and stability.** `T`, `a₀`, `c₀` are bounded, not merely with moments of order
  `4 + δ`. `hstabX`, `hstabY` (`L²` convergence of the averaged sandwich bounds of each sample)
  are hypotheses; for `T` symmetric in each sample (as `W₂²` is), they imply the paper's
  `n² E(Rₙ,ₘ − Rₙ,ₘ')²₊ → 0` and `m² E(Rₙ,ₘ − Rₙ,ₘ'')²₊ → 0` (p. 943), i.e. they are a
  sufficient condition for them. The paper derives these from the a.s. convergence of centred
  optimal potentials (Theorem 2.8, p. 935) and uniform integrability; that route is not used.
  For `W₂²(Pₙ, Qₘ)` with both samples in a compact set, `P` satisfying (3) relative to a convex
  `S`, the first sample in the interior of `S` and the second in the support of `Q`, `hstabX`
  and `hstabY` are derived by argmax consistency (`twoSampleQuadCost_hyps` in
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleCLT`).
  The integrability hypotheses `hintX`, `hintY` implicitly require measurability of
  `ω ↦ θhat n m (X ω) (Y ω)`.
* **Measurability and dependence.** `T n m` is assumed jointly measurable and to depend only
  on `x 0, …, x (n-1)` and `y 0, …, y (m-1)`. Symmetry of `T` is not assumed.
* **Elsewhere in the library.** The first claim of Theorem 3.3 (the primal bound
  `Var W₂²(Pₙ, Qₘ) ≤ C(P, Q)/n + C(Q, P)/m`, which uses optimal transport plans) and Theorem 3.1
  are in separate files, as are Proposition 4.2 and Theorem 4.3 (one-sample, finitely
  supported `P`). Of §2, Lemma 2.1 and Corollary 2.2 are formalized (in
  `EmpiricalProcess.Literature.DelBarrioLoubesConvexPotential` and
  `EmpiricalProcess.Literature.DelBarrioLoubesPotential`), and Remark 2.3 in semi-discrete form
  (`not_exists_const_twoBlock` in `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`); the
  stability results are in separate files. The Kantorovich duality (2) is proved in the
  semi-discrete case (`EmpiricalProcess.Literature.DelBarrioLoubesDiscrete` and
  `EmpiricalProcess.Literature.DelBarrioLoubesDuality`) and for finitely supported `P` and `Q`
  concentrated on a compact set; the
  concrete two-sample statistic with samples in a compact set is treated in
  `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleCLT`.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {𝒳 Θ : Type*}

/-! ### The two-sample dual representation and the sandwich -/

/-- The two-sample empirical dual objective
`n⁻¹ ∑_{j<n} a θ (x j) + m⁻¹ ∑_{k<m} c θ (y k) + b θ` (in the paper
`∫ (‖x‖² − 2φ) dPₙ + ∫ (‖y‖² − 2ψ) dQₘ`, proof of Theorem 3.3, p. 943). -/
noncomputable def dualObj₂ (a c : Θ → 𝒳 → ℝ) (b : Θ → ℝ) (n m : ℕ) (θ : Θ)
    (x y : ℕ → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, a θ (x j) + (m : ℝ)⁻¹ * ∑ k ∈ range m, c θ (y k) + b θ

/-- `T` has a two-sample dual representation over `Θ` with optimizer `θhat`, for sample sizes
`n, m ≥ 1`. For `W₂²(Pₙ, Qₘ)` this is the Kantorovich duality (2) (p. 930) with attained
optimal potentials; it is the library's interface (for samples in a compact set it is proved as
`isDualRep₂_twoSampleQuadCost`). -/
structure IsDualRep₂ (T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ) (a c : Θ → 𝒳 → ℝ) (b : Θ → ℝ)
    (θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ) : Prop where
  le : ∀ n m, 0 < n → 0 < m → ∀ θ x y, dualObj₂ a c b n m θ x y ≤ T n m x y
  eq : ∀ n m, 0 < n → 0 < m → ∀ x y, T n m x y = dualObj₂ a c b n m (θhat n m x y) x y

/-- The two-sample remainder
`Rₙ,ₘ = T n m x y − n⁻¹ ∑_{j<n} a₀ (x j) − m⁻¹ ∑_{k<m} c₀ (y k)` (Theorem 3.3, p. 942). -/
noncomputable def remainder₂ (T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ) (a₀ c₀ : 𝒳 → ℝ) (n m : ℕ)
    (x y : ℕ → 𝒳) : ℝ :=
  T n m x y - (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (x j) - (m : ℝ)⁻¹ * ∑ k ∈ range m, c₀ (y k)

/-- The squared two-sided increment bound for replacing `x i` by `z` (library's own). -/
noncomputable def incrX₂ (a : Θ → 𝒳 → ℝ) (a₀ : 𝒳 → ℝ)
    (θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ) (n m i : ℕ) (x y : ℕ → 𝒳) (z : 𝒳) : ℝ :=
  incr a a₀ (fun n' x' => θhat n' m x' y) n i x z

/-- The squared two-sided increment bound for replacing `y k` by `z` (library's own). -/
noncomputable def incrY₂ (c : Θ → 𝒳 → ℝ) (c₀ : 𝒳 → ℝ)
    (θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ) (n m k : ℕ) (x y : ℕ → 𝒳) (z : 𝒳) : ℝ :=
  incr c c₀ (fun m' y' => θhat n m' x y') m k y z

variable {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ} {a c : Θ → 𝒳 → ℝ} {b : Θ → ℝ}
  {θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ} {a₀ c₀ : 𝒳 → ℝ}

/-- With `m ≥ 1` and `y` fixed, a two-sample dual representation is a one-sample one in `x`. -/
theorem IsDualRep₂.sliceX (hrep : IsDualRep₂ T a c b θhat) {m : ℕ} (hm : 0 < m)
    (y : ℕ → 𝒳) :
    IsDualRep (fun n x => T n m x y) a (fun θ => (m : ℝ)⁻¹ * ∑ k ∈ range m, c θ (y k) + b θ)
      (fun n x => θhat n m x y) where
  le n hn θ x := by
    have h := hrep.le n m hn hm θ x y
    simp only [dualObj₂] at h
    simp only [dualObj]
    linarith
  eq n hn x := by
    rw [hrep.eq n m hn hm x y]
    simp only [dualObj₂, dualObj]
    ring

/-- With `n ≥ 1` and `x` fixed, a two-sample dual representation is a one-sample one in `y`. -/
theorem IsDualRep₂.sliceY (hrep : IsDualRep₂ T a c b θhat) {n : ℕ} (hn : 0 < n)
    (x : ℕ → 𝒳) :
    IsDualRep (fun m y => T n m x y) c (fun θ => (n : ℝ)⁻¹ * ∑ j ∈ range n, a θ (x j) + b θ)
      (fun m y => θhat n m x y) where
  le m hm θ y := by
    have h := hrep.le n m hn hm θ x y
    simp only [dualObj₂] at h
    simp only [dualObj]
    linarith
  eq m hm y := by
    rw [hrep.eq n m hn hm x y]
    simp only [dualObj₂, dualObj]
    ring

theorem remainder₂_eq_remainder_left (n m : ℕ) (x y : ℕ → 𝒳) :
    remainder₂ T a₀ c₀ n m x y =
      remainder (fun n x => T n m x y) a₀ n x - (m : ℝ)⁻¹ * ∑ k ∈ range m, c₀ (y k) := by
  simp only [remainder₂, remainder]

theorem remainder₂_eq_remainder_right (n m : ℕ) (x y : ℕ → 𝒳) :
    remainder₂ T a₀ c₀ n m x y =
      remainder (fun m y => T n m x y) c₀ m y - (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (x j) := by
  simp only [remainder₂, remainder]
  ring

/-- **The dual sandwich for the first sample** (proof of Theorem 3.3, pp. 943–944), squared
and two-sided. -/
theorem sq_remainder₂_sub_update_left_le (hrep : IsDualRep₂ T a c b θhat) (a₀ c₀ : 𝒳 → ℝ)
    {n m i : ℕ} (hi : i < n) (hm : 0 < m) (x y : ℕ → 𝒳) (z : 𝒳) :
    (remainder₂ T a₀ c₀ n m x y - remainder₂ T a₀ c₀ n m (Function.update x i z) y) ^ 2 ≤
      ((n : ℝ)⁻¹) ^ 2 * incrX₂ a a₀ θhat n m i x y z := by
  rw [remainder₂_eq_remainder_left, remainder₂_eq_remainder_left, sub_sub_sub_cancel_right]
  exact sq_remainder_sub_update_le (hrep.sliceX hm y) a₀ hi x z

/-- **The dual sandwich for the second sample** (proof of Theorem 3.3, p. 944: "the other
following by symmetry"), squared and two-sided. -/
theorem sq_remainder₂_sub_update_right_le (hrep : IsDualRep₂ T a c b θhat) (a₀ c₀ : 𝒳 → ℝ)
    {n m k : ℕ} (hk : k < m) (hn : 0 < n) (x y : ℕ → 𝒳) (z : 𝒳) :
    (remainder₂ T a₀ c₀ n m x y - remainder₂ T a₀ c₀ n m x (Function.update y k z)) ^ 2 ≤
      ((m : ℝ)⁻¹) ^ 2 * incrY₂ c c₀ θhat n m k x y z := by
  rw [remainder₂_eq_remainder_right, remainder₂_eq_remainder_right, sub_sub_sub_cancel_right]
  exact sq_remainder_sub_update_le (hrep.sliceY hn x) c₀ hk y z

/-! ### The pooled sequence -/

/-- The pooled sequence: `X_j` at `2j` and `Y_k` at `2k+1`. -/
def poolSamples {Ω : Type*} (X Y : ℕ → Ω → 𝒳) (i : ℕ) : Ω → 𝒳 :=
  Sum.elim X Y (Equiv.natSumNatEquivNat.symm i)

theorem poolSamples_two_mul {Ω : Type*} (X Y : ℕ → Ω → 𝒳) (j : ℕ) :
    poolSamples X Y (2 * j) = X j := by
  have h : Equiv.natSumNatEquivNat.symm (2 * j) = Sum.inl j := by
    rw [Equiv.symm_apply_eq, Equiv.natSumNatEquivNat_apply]
    rfl
  simp [poolSamples, h]

theorem poolSamples_two_mul_add_one {Ω : Type*} (X Y : ℕ → Ω → 𝒳) (k : ℕ) :
    poolSamples X Y (2 * k + 1) = Y k := by
  have h : Equiv.natSumNatEquivNat.symm (2 * k + 1) = Sum.inr k := by
    rw [Equiv.symm_apply_eq, Equiv.natSumNatEquivNat_apply]
    rfl
  simp [poolSamples, h]

/-- The even coordinates `j ↦ z (2j)`. -/
def evenCoords (z : ℕ → 𝒳) (j : ℕ) : 𝒳 := z (2 * j)

/-- The odd coordinates `k ↦ z (2k+1)`. -/
def oddCoords (z : ℕ → 𝒳) (k : ℕ) : 𝒳 := z (2 * k + 1)

theorem evenCoords_poolSamples {Ω : Type*} (X Y : ℕ → Ω → 𝒳) (ω : Ω) :
    evenCoords (fun i => poolSamples X Y i ω) = fun j => X j ω := by
  funext j
  simp [evenCoords, poolSamples_two_mul]

theorem oddCoords_poolSamples {Ω : Type*} (X Y : ℕ → Ω → 𝒳) (ω : Ω) :
    oddCoords (fun i => poolSamples X Y i ω) = fun k => Y k ω := by
  funext k
  simp [oddCoords, poolSamples_two_mul_add_one]

theorem evenCoords_update_two_mul (z : ℕ → 𝒳) (j : ℕ) (w : 𝒳) :
    evenCoords (Function.update z (2 * j) w) = Function.update (evenCoords z) j w := by
  funext j'
  have h : (2 * j' = 2 * j) ↔ (j' = j) := by omega
  simp only [evenCoords, Function.update_apply, h]

theorem oddCoords_update_two_mul (z : ℕ → 𝒳) (j : ℕ) (w : 𝒳) :
    oddCoords (Function.update z (2 * j) w) = oddCoords z := by
  funext k
  exact Function.update_of_ne (by omega) _ _

theorem evenCoords_update_two_mul_add_one (z : ℕ → 𝒳) (k : ℕ) (w : 𝒳) :
    evenCoords (Function.update z (2 * k + 1) w) = evenCoords z := by
  funext j
  exact Function.update_of_ne (by omega) _ _

theorem oddCoords_update_two_mul_add_one (z : ℕ → 𝒳) (k : ℕ) (w : 𝒳) :
    oddCoords (Function.update z (2 * k + 1) w) = Function.update (oddCoords z) k w := by
  funext k'
  have h : (2 * k' + 1 = 2 * k + 1) ↔ (k' = k) := by omega
  simp only [oddCoords, Function.update_apply, h]

/-- A finite sum over `range N` of a function supported on the even points `2j`, `j < n`, and
the odd points `2k+1`, `k < m`, splits into the two sums. -/
theorem sum_range_eq_sum_even_add_sum_odd {B : ℕ → ℝ} {n m N : ℕ} (hn : 2 * n ≤ N)
    (hm : 2 * m ≤ N)
    (hB : ∀ i, ¬((i % 2 = 0 ∧ i / 2 < n) ∨ (i % 2 = 1 ∧ i / 2 < m)) → B i = 0) :
    ∑ i ∈ range N, B i = ∑ j ∈ range n, B (2 * j) + ∑ k ∈ range m, B (2 * k + 1) := by
  classical
  have h1 : ∑ j ∈ range n, B (2 * j) = ∑ i ∈ (range n).image (2 * ·), B i := by
    refine (sum_image ?_).symm
    intro x _ y _ h
    simpa using h
  have h2 : ∑ k ∈ range m, B (2 * k + 1) = ∑ i ∈ (range m).image (2 * · + 1), B i := by
    refine (sum_image ?_).symm
    intro x _ y _ h
    simpa using h
  have hdisj : Disjoint ((range n).image (2 * ·)) ((range m).image (2 * · + 1)) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_image, mem_range] at hi hi'
    obtain ⟨j, -, rfl⟩ := hi
    obtain ⟨k, -, hk⟩ := hi'
    omega
  rw [h1, h2, ← sum_union hdisj]
  symm
  refine sum_subset ?_ ?_
  · intro i hi
    simp only [mem_union, mem_image, mem_range] at hi ⊢
    rcases hi with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
  · intro i _ hni
    apply hB
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hni <;> simp only [mem_union, mem_image, mem_range]
    · exact Or.inl ⟨i / 2, h2, by omega⟩
    · exact Or.inr ⟨i / 2, h2, by omega⟩

section Probability

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳}

theorem measurable_evenCoords : Measurable (evenCoords : (ℕ → 𝒳) → ℕ → 𝒳) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_oddCoords : Measurable (oddCoords : (ℕ → 𝒳) → ℕ → 𝒳) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_poolSamples (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k)) (i : ℕ) :
    Measurable (poolSamples X Y i) := by
  simp only [poolSamples]
  cases Equiv.natSumNatEquivNat.symm i with
  | inl j => exact hXm j
  | inr k => exact hYm k

omit [IsProbabilityMeasure μ] in
theorem iIndepFun_poolSamples (hXY : iIndepFun (Sum.elim X Y) μ) : iIndepFun (poolSamples X Y) μ :=
  hXY.precomp (g := ⇑Equiv.natSumNatEquivNat.symm) Equiv.natSumNatEquivNat.symm.injective

theorem measurable_remainder₂ (hTm : ∀ n m, Measurable (Function.uncurry (T n m)))
    (ha₀m : Measurable a₀) (hc₀m : Measurable c₀) (n m : ℕ) :
    Measurable (fun z : ℕ → 𝒳 => remainder₂ T a₀ c₀ n m (evenCoords z) (oddCoords z)) := by
  simp only [remainder₂]
  refine (((hTm n m).comp (measurable_evenCoords.prodMk measurable_oddCoords)).sub
    (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ =>
      ha₀m.comp ((measurable_pi_apply j).comp measurable_evenCoords)))).sub
    (measurable_const.mul (Finset.measurable_sum (Finset.range m) fun k _ =>
      hc₀m.comp ((measurable_pi_apply k).comp measurable_oddCoords)))

omit [MeasurableSpace 𝒳] in
theorem abs_remainder₂_le {C K L : ℝ} (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀L : ∀ u, |c₀ u| ≤ L) (n m : ℕ) (x y : ℕ → 𝒳) :
    |remainder₂ T a₀ c₀ n m x y| ≤ C + K + L := by
  simp only [remainder₂]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (hTC n m x y) (abs_inv_mul_sum_le ha₀K n x))) (abs_inv_mul_sum_le hc₀L m y))

/-! ### The Efron–Stein bound -/

/-- **Efron–Stein bound for a two-sample dual-representation functional** (proof of Theorem 3.3,
second claim, pp. 943–944): for `n, m ≥ 1`,
`Var Rₙ,ₘ ≤ n⁻² ∑_{i<n} E incrX₂(X, Y, X_{n+i}) + m⁻² ∑_{k<m} E incrY₂(X, Y, Y_{m+k})`.
Hypotheses beyond the paper's: boundedness, joint measurability and finite dependence of `T`,
boundedness of `a₀`, `c₀`, and integrability of the increments (`hintX`, `hintY`), which
implicitly requires measurability of `ω ↦ θhat n m (X ω) (Y ω)`. -/
theorem variance_remainder₂_le (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hrep : IsDualRep₂ T a c b θhat) {C K L : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hintX : ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω)
      (fun k => Y k ω) (X (n + i) ω)) μ)
    (hintY : ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω)
      (fun k => Y k ω) (Y (m + k) ω)) μ) :
    Var[fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω); μ] ≤
      ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ range n, ∫ ω, incrX₂ a a₀ θhat n m i (fun j => X j ω)
        (fun k => Y k ω) (X (n + i) ω) ∂μ +
      ((m : ℝ)⁻¹) ^ 2 * ∑ k ∈ range m, ∫ ω, incrY₂ c c₀ θhat n m k (fun j => X j ω)
        (fun k => Y k ω) (Y (m + k) ω) ∂μ := by
  classical
  have hZm := measurable_poolSamples hXm hYm
  have hZ := iIndepFun_poolSamples hXY
  have hsample : Measurable fun ω => fun i => poolSamples X Y i ω := measurable_pi_iff.2 hZm
  let f : (ℕ → 𝒳) → ℝ := fun z => remainder₂ T a₀ c₀ n m (evenCoords z) (oddCoords z)
  have hfm : Measurable f := measurable_remainder₂ hTm ha₀m hc₀m n m
  have hfC : ∀ z, |f z| ≤ C + K + L := fun z => abs_remainder₂_le hTC ha₀K hc₀L n m _ _
  have hfd : DependsOn f {i | (i % 2 = 0 ∧ i / 2 < n) ∨ (i % 2 = 1 ∧ i / 2 < m)} := by
    intro z z' h
    have he : ∀ j < n, evenCoords z j = evenCoords z' j := fun j hj =>
      h (2 * j) (by simp only [Set.mem_ofPred_eq]; omega)
    have ho : ∀ k < m, oddCoords z k = oddCoords z' k := fun k hk =>
      h (2 * k + 1) (by simp only [Set.mem_ofPred_eq]; omega)
    have hs1 : ∑ j ∈ range n, a₀ (evenCoords z j) = ∑ j ∈ range n, a₀ (evenCoords z' j) :=
      sum_congr rfl fun j hj => by rw [he j (mem_range.1 hj)]
    have hs2 : ∑ k ∈ range m, c₀ (oddCoords z k) = ∑ k ∈ range m, c₀ (oddCoords z' k) :=
      sum_congr rfl fun k hk => by rw [ho k (mem_range.1 hk)]
    simp only [f, remainder₂]
    rw [hTd n m _ _ _ _ he ho, hs1, hs2]
  have hSN : ∀ i, ((i % 2 = 0 ∧ i / 2 < n) ∨ (i % 2 = 1 ∧ i / 2 < m)) → i < 4 * (n + m) := by
    intro i hi
    omega
  let g : ℕ → (ℕ → 𝒳) → ℝ := fun i z =>
    if i % 2 = 0 ∧ i / 2 < n then f (Function.update z i (z (2 * (n + i / 2))))
    else if i % 2 = 1 ∧ i / 2 < m then f (Function.update z i (z (2 * (m + i / 2) + 1)))
    else f z
  have hupd : ∀ i l, Measurable fun z : ℕ → 𝒳 => Function.update z i (z l) := fun i l =>
    (measurable_update' (a := i)).comp (measurable_id.prodMk (measurable_pi_apply l))
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    simp only [g]
    split_ifs
    · exact hfm.comp (hupd _ _)
    · exact hfm.comp (hupd _ _)
    · exact hfm
  have hgC : ∀ i z, |g i z| ≤ C + K + L := by
    intro i z
    simp only [g]
    split_ifs <;> exact hfC _
  -- dependence of the replaced statistic: the replacing coordinate `l ≠ i` lies in `range N`
  have hupd_dep : ∀ i l, l ≠ i → l < 4 * (n + m) →
      DependsOn (fun z => f (Function.update z i (z l)))
        ((range (4 * (n + m))).erase i : Set ℕ) := by
    intro i l hli hlN z z' h
    refine hfd fun j hj => ?_
    have hjN := hSN j hj
    rcases eq_or_ne j i with rfl | hji
    · simp only [Function.update_self]
      exact h l (by simp [hli, hlN])
    · simp only [Function.update_of_ne hji]
      exact h j (by simp [hji, hjN])
  have hgd : ∀ i ∈ range (4 * (n + m)),
      DependsOn (g i) ((range (4 * (n + m))).erase i : Set ℕ) := by
    intro i hi
    have hi' := mem_range.1 hi
    simp only [g]
    split_ifs with h1 h2
    · exact hupd_dep i _ (by omega) (by omega)
    · exact hupd_dep i _ (by omega) (by omega)
    · refine hfd.mono fun j hj => ?_
      have hjN := hSN j hj
      have hji : j ≠ i := by
        rintro rfl
        rcases hj with hj | hj
        · exact h1 hj
        · exact h2 hj
      simp [hji, hjN]
  have hES := efronStein hZm hZ (4 * (n + m)) f g (C + K + L) hfm hfC
    (hfd.mono fun j hj => by simpa using hSN j hj) hgm hgC hgd
  have hfZ : ∀ ω, f (fun i => poolSamples X Y i ω) =
      remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω) := fun ω => by
    simp only [f, evenCoords_poolSamples, oddCoords_poolSamples]
  have hvar : Var[fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun k => Y k ω); μ] =
      ∫ ω, (f (fun i => poolSamples X Y i ω) -
        ∫ ω', f (fun i => poolSamples X Y i ω') ∂μ) ^ 2 ∂μ := by
    simp_rw [hfZ]
    exact variance_eq_integral ((hfm.comp hsample).aemeasurable.congr
      (Eventually.of_forall fun ω => hfZ ω))
  rw [hvar]
  refine hES.trans ?_
  let B : ℕ → ℝ := fun i =>
    if i % 2 = 0 ∧ i / 2 < n then ((n : ℝ)⁻¹) ^ 2 * ∫ ω, incrX₂ a a₀ θhat n m (i / 2)
      (fun j => X j ω) (fun k => Y k ω) (X (n + i / 2) ω) ∂μ
    else if i % 2 = 1 ∧ i / 2 < m then ((m : ℝ)⁻¹) ^ 2 * ∫ ω, incrY₂ c c₀ θhat n m (i / 2)
      (fun j => X j ω) (fun k => Y k ω) (Y (m + i / 2) ω) ∂μ
    else 0
  have hle : ∀ i ∈ range (4 * (n + m)),
      ∫ ω, (f (fun i => poolSamples X Y i ω) - g i (fun i => poolSamples X Y i ω)) ^ 2 ∂μ ≤
        B i := by
    intro i _
    have hint2 : Integrable (fun ω =>
        (f (fun i => poolSamples X Y i ω) - g i (fun i => poolSamples X Y i ω)) ^ 2) μ :=
      integrable_of_abs_le (((hfm.sub (hgm i)).pow_const 2).comp hsample)
        (C := (C + K + L + (C + K + L)) ^ 2) fun ω =>
          abs_sq_le_of_le (abs_sub_le_add_of_le (hfC _) (hgC i _))
    simp only [B]
    split_ifs with h1 h2
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
      have hj : 2 * j / 2 = j := by omega
      have hjn : j < n := by omega
      rw [hj, ← integral_const_mul]
      refine integral_mono hint2 ((hintX j hjn).const_mul _) fun ω => ?_
      simp only [g, f]
      rw [ite_eq_left h1]
      simp only [hj]
      rw [evenCoords_update_two_mul, oddCoords_update_two_mul, evenCoords_poolSamples,
        oddCoords_poolSamples, poolSamples_two_mul]
      exact sq_remainder₂_sub_update_left_le hrep a₀ c₀ hjn hm _ _ _
    · obtain ⟨k, rfl⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
      have hk : (2 * k + 1) / 2 = k := by omega
      have hkm : k < m := by omega
      rw [hk, ← integral_const_mul]
      refine integral_mono hint2 ((hintY k hkm).const_mul _) fun ω => ?_
      simp only [g, f]
      rw [ite_eq_right h1, ite_eq_left h2]
      simp only [hk]
      rw [evenCoords_update_two_mul_add_one, oddCoords_update_two_mul_add_one,
        evenCoords_poolSamples, oddCoords_poolSamples,
        poolSamples_two_mul_add_one]
      exact sq_remainder₂_sub_update_right_le hrep a₀ c₀ hkm hn _ _ _
    · have hgi : ∀ z, g i z = f z := fun z => by
        simp only [g]
        rw [ite_eq_right h1, ite_eq_right h2]
      simp [hgi]
  refine (sum_le_sum hle).trans (le_of_eq ?_)
  have hN1 : 2 * n ≤ 4 * (n + m) := by omega
  have hN2 : 2 * m ≤ 4 * (n + m) := by omega
  rw [sum_range_eq_sum_even_add_sum_odd hN1 hN2, mul_sum, mul_sum]
  · congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hjn := mem_range.1 hj
      have h1 : 2 * j % 2 = 0 ∧ 2 * j / 2 < n := by omega
      have hj2 : 2 * j / 2 = j := by omega
      simp only [B]
      rw [ite_eq_left h1, hj2]
    · refine sum_congr rfl fun k hk => ?_
      have hkm := mem_range.1 hk
      have h1 : ¬(((2 * k + 1) % 2 = 0) ∧ (2 * k + 1) / 2 < n) := by omega
      have h2 : (2 * k + 1) % 2 = 1 ∧ (2 * k + 1) / 2 < m := by omega
      have hk2 : (2 * k + 1) / 2 = k := by omega
      simp only [B]
      rw [ite_eq_right h1, ite_eq_left h2, hk2]
  · intro i hi
    simp only [B]
    split_ifs with h1 h2
    · exact absurd (Or.inl h1) hi
    · exact absurd (Or.inr h2) hi
    · rfl

/-! ### Negligibility of the remainder -/

theorem mul_div_add_mul_inv_sq_le {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    n * m / (n + m) * (n⁻¹) ^ 2 ≤ n⁻¹ := by
  have he : n * m / (n + m) * (n⁻¹) ^ 2 = n⁻¹ * (m / (n + m)) := by
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (inv_nonneg.2 hn.le)
    (div_le_one_of_le₀ (by linarith) (by positivity))

omit [MeasurableSpace 𝒳] in
theorem incrX₂_nonneg (n m i : ℕ) (x y : ℕ → 𝒳) (z : 𝒳) :
    0 ≤ incrX₂ a a₀ θhat n m i x y z := by
  simp only [incrX₂, incr]
  positivity

omit [MeasurableSpace 𝒳] in
theorem incrY₂_nonneg (n m k : ℕ) (x y : ℕ → 𝒳) (z : 𝒳) :
    0 ≤ incrY₂ c c₀ θhat n m k x y z := by
  simp only [incrY₂, incr]
  positivity

/-- **Theorem 3.3** (p. 942), second claim, abstract form: along sizes `(n_k, m_k)` that are
eventually positive, if the averaged increment bounds of both samples tend to `0` (`hstabX`,
`hstabY`), then `nm/(n+m) Var Rₙ,ₘ → 0`. The paper assumes `n, m → ∞` with
`n/(n+m) → λ ∈ (0, 1)`; neither is needed here. For `T` symmetric in each sample (as `W₂²`
is), `hstabX`, `hstabY` imply the paper's `n² E(Rₙ,ₘ − Rₙ,ₘ')²₊ → 0` and
`m² E(Rₙ,ₘ − Rₙ,ₘ'')²₊ → 0` (p. 943): they are a sufficient condition for them, which the
paper does not prove in this form. -/
theorem tendsto_mul_variance_remainder₂ (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hrep : IsDualRep₂ T a c b θhat) {C K L : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L)
    (hintX : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω)
      (fun l => Y l ω) (X (n + i) ω)) μ)
    (hintY : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω)
      (fun l => Y l ω) (Y (m + k) ω)) μ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ} (hpos : ∀ᶠ k in l, 0 < n k ∧ 0 < m k)
    (hstabX : Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (X (n k + i) ω) ∂μ) l (𝓝 0))
    (hstabY : Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (Y (m k + i) ω) ∂μ) l (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ]) l
      (𝓝 0) := by
  have hup := hstabX.add hstabY
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => mul_nonneg (by positivity) (variance_nonneg _ _)) ?_
  filter_upwards [hpos] with k ⟨hn, hm⟩
  have hv := variance_remainder₂_le hXm hYm hXY hrep hTm hTC hTd ha₀m ha₀K hc₀m hc₀L hn hm
    (hintX _ _ hm) (hintY _ _ hn)
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m k := by exact_mod_cast hm
  have hSX : 0 ≤ ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat (n k) (m k) i (fun j => X j ω)
      (fun l => Y l ω) (X (n k + i) ω) ∂μ :=
    sum_nonneg fun i _ => integral_nonneg fun ω => incrX₂_nonneg _ _ _ _ _ _
  have hSY : 0 ≤ ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat (n k) (m k) i (fun j => X j ω)
      (fun l => Y l ω) (Y (m k + i) ω) ∂μ :=
    sum_nonneg fun i _ => integral_nonneg fun ω => incrY₂_nonneg _ _ _ _ _ _
  have h1 := mul_div_add_mul_inv_sq_le hn' hm'
  have h2 := mul_div_add_mul_inv_sq_le hm' hn'
  rw [mul_comm (m k : ℝ), add_comm (m k : ℝ)] at h2
  calc _ ≤ (n k : ℝ) * m k / (n k + m k) * (((n k : ℝ)⁻¹) ^ 2 * _ + ((m k : ℝ)⁻¹) ^ 2 * _) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = ((n k : ℝ) * m k / (n k + m k) * ((n k : ℝ)⁻¹) ^ 2) * _ +
        ((n k : ℝ) * m k / (n k + m k) * ((m k : ℝ)⁻¹) ^ 2) * _ := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 hSX) (mul_le_mul_of_nonneg_right h2 hSY)

/-! ### Normalized sums -/

/-- The normalized sum `n^{-1/2} (∑_{i<n} ξᵢ − n E ξ₀)`. -/
noncomputable def normalizedSumCentered (μ : Measure Ω) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * (∑ i ∈ range n, ξ i ω - n * ∫ ω', ξ 0 ω' ∂μ)

theorem memLp_normalizedSum {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, MemLp (ξ i) 2 μ) (n : ℕ) :
    MemLp (normalizedSumCentered μ ξ n) 2 μ :=
  ((memLp_finsetSum _ fun i _ => hξ i).sub (memLp_const _)).const_mul _

theorem integral_normalizedSum {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Integrable (ξ i) μ)
    (hid : ∀ i, ∫ ω, ξ i ω ∂μ = ∫ ω, ξ 0 ω ∂μ) (n : ℕ) :
    ∫ ω, normalizedSumCentered μ ξ n ω ∂μ = 0 := by
  simp only [normalizedSumCentered]
  rw [integral_const_mul, integral_sub (integrable_finsetSum _ fun i _ => hξ i)
    (integrable_const _), integral_finsetSum _ fun i _ => hξ i]
  simp [hid]

/-- The characteristic functions of the normalized sums of i.i.d. square-integrable `ξᵢ`
converge to that of `N(0, Var ξ₀)` (Mathlib's CLT). -/
theorem tendsto_charFun_normalizedSum {ξ : ℕ → Ω → ℝ} (h2 : MemLp (ξ 0) 2 μ)
    (hind : iIndepFun ξ μ) (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (normalizedSumCentered μ ξ n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (Var[ξ 0; μ]).toNNReal) t)) := by
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[ξ 0; μ]).toNNReal)
      (gaussianReal 0 (Var[ξ 0; μ]).toNNReal) := ⟨aemeasurable_id, Measure.map_id⟩
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hind hid).tendsto_charFun t
  rw [Measure.map_id] at h
  exact h

theorem charFun_gaussianReal_zero (w : ℝ) (hw : 0 ≤ w) (u : ℝ) :
    charFun (gaussianReal 0 w.toNNReal) u = Complex.exp ((-(w * u ^ 2 / 2) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal]
  congr 1
  rw [Real.coe_toNNReal _ hw]
  push_cast
  ring

/-! ### The two-sample linearization -/

/-- The algebraic identity behind the two-sample linearization. -/
theorem sqrt_mul_sub_linear_eq {s t Et SA SC eA eC α β n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt s * (t - Et) - (α * ((Real.sqrt n)⁻¹ * (SA - n * eA)) +
      β * ((Real.sqrt m)⁻¹ * (SC - m * eC))) =
    Real.sqrt s * ((t - n⁻¹ * SA - m⁻¹ * SC) - (Et - n⁻¹ * (n * eA) - m⁻¹ * (m * eC))) +
      (Real.sqrt s * n⁻¹ * Real.sqrt n - α) * ((Real.sqrt n)⁻¹ * (SA - n * eA)) +
      (Real.sqrt s * m⁻¹ * Real.sqrt m - β) * ((Real.sqrt m)⁻¹ * (SC - m * eC)) := by
  have h1 : Real.sqrt n * (Real.sqrt n)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hn).ne'
  have h2 : Real.sqrt m * (Real.sqrt m)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hm).ne'
  linear_combination (-(Real.sqrt s * n⁻¹ * (SA - n * eA))) * h1 +
    (-(Real.sqrt s * m⁻¹ * (SC - m * eC))) * h2

theorem sqrt_mul_div_add_mul_inv_mul_sqrt {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt (n * m / (n + m)) * n⁻¹ * Real.sqrt n = Real.sqrt (m / (n + m)) := by
  have he : n * m / (n + m) * n = n ^ 2 * (m / (n + m)) := by ring
  rw [mul_right_comm, ← Real.sqrt_mul (by positivity), he,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  field_simp

theorem memLp_T_sample (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k)) {C : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (n m : ℕ) : MemLp (fun ω => T n m (fun j => X j ω) (fun l => Y l ω)) 2 μ :=
  MemLp.of_bound ((hTm n m).comp ((measurable_pi_iff.2 hXm).prodMk
    (measurable_pi_iff.2 hYm))).aestronglyMeasurable C
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hTC n m _ _)

theorem memLp_remainder₂_sample (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    {C K L : ℝ} (hTm : ∀ n m, Measurable (Function.uncurry (T n m)))
    (hTC : ∀ n m x y, |T n m x y| ≤ C) (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K)
    (hc₀m : Measurable c₀) (hc₀L : ∀ u, |c₀ u| ≤ L) (n m : ℕ) :
    MemLp (fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun l => Y l ω)) 2 μ := by
  have hm : Measurable fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun l => Y l ω) := by
    have h := (measurable_remainder₂ hTm ha₀m hc₀m n m).comp
      (measurable_pi_iff.2 (measurable_poolSamples hXm hYm))
    have he : (fun ω => remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun l => Y l ω)) =
        (fun z : ℕ → 𝒳 => remainder₂ T a₀ c₀ n m (evenCoords z) (oddCoords z)) ∘
          (fun ω i => poolSamples X Y i ω) := by
      funext ω
      simp only [Function.comp_apply, evenCoords_poolSamples, oddCoords_poolSamples]
    rw [he]
    exact h
  exact MemLp.of_bound hm.aestronglyMeasurable (C + K + L)
    (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using abs_remainder₂_le hTC ha₀K hc₀L n m _ _)

theorem integral_remainder₂ (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    {C K L : ℝ} (hTm : ∀ n m, Measurable (Function.uncurry (T n m)))
    (hTC : ∀ n m x y, |T n m x y| ≤ C) (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K)
    (hc₀m : Measurable c₀) (hc₀L : ∀ u, |c₀ u| ≤ L) (n m : ℕ) :
    ∫ ω, remainder₂ T a₀ c₀ n m (fun j => X j ω) (fun l => Y l ω) ∂μ =
      ∫ ω, T n m (fun j => X j ω) (fun l => Y l ω) ∂μ -
        (n : ℝ)⁻¹ * (n * ∫ ω, a₀ (X 0 ω) ∂μ) - (m : ℝ)⁻¹ * (m * ∫ ω, c₀ (Y 0 ω) ∂μ) := by
  have hai : ∀ j, Integrable (fun ω => a₀ (X j ω)) μ := fun j =>
    integrable_of_abs_le (ha₀m.comp (hXm j)) fun ω => ha₀K _
  have hci : ∀ k, Integrable (fun ω => c₀ (Y k ω)) μ := fun k =>
    integrable_of_abs_le (hc₀m.comp (hYm k)) fun ω => hc₀L _
  have hTi := (memLp_T_sample (μ := μ) hXm hYm hTm hTC n m).integrable one_le_two
  have hA : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (X j ω)) μ :=
    (integrable_finsetSum _ fun j _ => hai j).const_mul _
  have hB : Integrable (fun ω => (m : ℝ)⁻¹ * ∑ k ∈ range m, c₀ (Y k ω)) μ :=
    (integrable_finsetSum _ fun k _ => hci k).const_mul _
  simp only [remainder₂]
  rw [integral_sub (f := fun ω => T n m (fun j => X j ω) (fun l => Y l ω) -
      (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (X j ω)) (hTi.sub hA) hB,
    integral_sub hTi hA, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hai j, integral_finsetSum _ fun k _ => hci k]
  have ha : ∀ j, ∫ ω, a₀ (X j ω) ∂μ = ∫ ω, a₀ (X 0 ω) ∂μ := fun j =>
    ((hXid j).comp ha₀m).integral_eq
  have hc : ∀ k, ∫ ω, c₀ (Y k ω) ∂μ = ∫ ω, c₀ (Y 0 ω) ∂μ := fun k =>
    ((hYid k).comp hc₀m).integral_eq
  simp only [ha, hc, sum_const, card_range, nsmul_eq_mul]

/-- **The two-sample `L²` linearization**: along `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`,
under the hypotheses of `tendsto_mul_variance_remainder₂` and identical distribution within
each sample,
`E[√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) − (√(1−ρ) Uₙ + √ρ Vₘ)]² → 0`, where `Uₙ` and `Vₘ` are the
normalized sums of `a₀(Xⱼ)` and `c₀(Yₗ)`. -/
theorem tendsto_integral_sq_linearization₂ (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hrep : IsDualRep₂ T a c b θhat) {C K L : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L)
    (hintX : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω)
      (fun l => Y l ω) (X (n + i) ω)) μ)
    (hintY : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω)
      (fun l => Y l ω) (Y (m + k) ω)) μ)
    {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hstabX : Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (X (n k + i) ω) ∂μ) atTop (𝓝 0))
    (hstabY : Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (Y (m k + i) ω) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ) -
      (Real.sqrt (1 - ρ) * normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k) ω +
        Real.sqrt ρ * normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k) ω)) ^ 2 ∂μ) atTop
      (𝓝 0) := by
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  have hR := tendsto_mul_variance_remainder₂ hXm hYm hXY hrep hTm hTC hTd ha₀m ha₀K hc₀m hc₀L
    hintX hintY hpos hstabX hstabY
  -- the samples' summands
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ := fun j =>
    MemLp.of_bound (ha₀m.comp (hXm j)).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using ha₀K (X j ω))
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ := fun k =>
    MemLp.of_bound (hc₀m.comp (hYm k)).aestronglyMeasurable L
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hc₀L (Y k ω))
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  -- the coefficients
  have hρ' : Tendsto (fun k => (m k : ℝ) / (n k + m k)) atTop (𝓝 (1 - ρ)) := by
    refine (tendsto_const_nhds.sub hρ).congr' ?_
    filter_upwards [hpos] with k ⟨hnk, _⟩
    have : (0 : ℝ) < n k + m k := by positivity
    field_simp
    ring
  have hγ : Tendsto (fun k => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((n k : ℝ))⁻¹ *
      Real.sqrt (n k)) atTop (𝓝 (Real.sqrt (1 - ρ))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρ').congr' ?_
    filter_upwards [hpos] with k ⟨hnk, hmk⟩
    exact (sqrt_mul_div_add_mul_inv_mul_sqrt (by exact_mod_cast hnk)
      (by exact_mod_cast hmk)).symm
  have hδ : Tendsto (fun k => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((m k : ℝ))⁻¹ *
      Real.sqrt (m k)) atTop (𝓝 (Real.sqrt ρ)) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρ).congr' ?_
    filter_upwards [hpos] with k ⟨hnk, hmk⟩
    have h := sqrt_mul_div_add_mul_inv_mul_sqrt (n := (m k : ℝ)) (m := (n k : ℝ))
      (by exact_mod_cast hmk) (by exact_mod_cast hnk)
    rw [mul_comm (m k : ℝ), add_comm (m k : ℝ)] at h
    exact h.symm
  -- the upper bound
  have hup : Tendsto (fun k => 3 * ((n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ] +
      (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((n k : ℝ))⁻¹ * Real.sqrt (n k) -
        Real.sqrt (1 - ρ)) ^ 2 * Var[fun ω => a₀ (X 0 ω); μ] +
      (Real.sqrt ((n k : ℝ) * m k / (n k + m k)) * ((m k : ℝ))⁻¹ * Real.sqrt (m k) -
        Real.sqrt ρ) ^ 2 * Var[fun ω => c₀ (Y 0 ω); μ])) atTop (𝓝 0) := by
    have h1 := ((hγ.sub_const (Real.sqrt (1 - ρ))).pow 2).mul_const
      (Var[fun ω => a₀ (X 0 ω); μ])
    have h2 := ((hδ.sub_const (Real.sqrt ρ)).pow 2).mul_const (Var[fun ω => c₀ (Y 0 ω); μ])
    simpa using ((hR.add h1).add h2).const_mul 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun k => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [hpos] with k ⟨hnk, hmk⟩
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hnk
  have hm' : (0 : ℝ) < m k := by exact_mod_cast hmk
  have hRL : MemLp (fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω)
      (fun l => Y l ω)) 2 μ :=
    memLp_remainder₂_sample hXm hYm hTm hTC ha₀m ha₀K hc₀m hc₀L (n k) (m k)
  set s := (n k : ℝ) * m k / (n k + m k) with hs
  set R := fun ω => remainder₂ T a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω) with hRdef
  set U := normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k) with hUdef
  set V := normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k) with hVdef
  set γ := Real.sqrt s * ((n k : ℝ))⁻¹ * Real.sqrt (n k) - Real.sqrt (1 - ρ) with hγdef
  set δ := Real.sqrt s * ((m k : ℝ))⁻¹ * Real.sqrt (m k) - Real.sqrt ρ with hδdef
  have hA1 : MemLp (fun ω => Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) 2 μ :=
    (hRL.sub (memLp_const _)).const_mul _
  have hUL : MemLp U 2 μ := memLp_normalizedSum hξ2 _
  have hVL : MemLp V 2 μ := memLp_normalizedSum hη2 _
  have hpt : ∀ ω, (Real.sqrt s * (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ) -
      (Real.sqrt (1 - ρ) * U ω + Real.sqrt ρ * V ω)) =
      Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) + γ * U ω + δ * V ω := by
    intro ω
    simp only [hRdef, hUdef, hVdef, hγdef, hδdef, normalizedSumCentered]
    rw [integral_remainder₂ hXm hYm hXid hYid hTm hTC ha₀m ha₀K hc₀m hc₀L]
    exact sqrt_mul_sub_linear_eq hn' hm'
  simp_rw [hpt]
  have hsq : ∀ ω, (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) + γ * U ω + δ * V ω) ^ 2 ≤
      3 * ((Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) ^ 2 + γ ^ 2 * U ω ^ 2 +
        δ ^ 2 * V ω ^ 2) := fun ω => by
    nlinarith [sq_nonneg (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) - γ * U ω),
      sq_nonneg (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ) - δ * V ω), sq_nonneg (γ * U ω - δ * V ω)]
  have hi1 := hA1.integrable_sq
  have hi2 := (hUL.integrable_sq).const_mul (γ ^ 2)
  have hi3 := (hVL.integrable_sq).const_mul (δ ^ 2)
  refine (integral_mono ((((hA1.add (hUL.const_mul γ)).add (hVL.const_mul δ))).integrable_sq)
    (((hi1.add hi2).add hi3).const_mul 3) hsq).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add' (hi1.add hi2) hi3, integral_add' hi1 hi2]
  simp only [integral_const_mul]
  have hU2 : ∫ ω, U ω ^ 2 ∂μ = Var[fun ω => a₀ (X 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hnk
  have hV2 : ∫ ω, V ω ^ 2 ∂μ = Var[fun ω => c₀ (Y 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hη2 0) hηind hηid hmk
  have hA2 : ∫ ω, (Real.sqrt s * (R ω - ∫ ω', R ω' ∂μ)) ^ 2 ∂μ = s * Var[R; μ] := by
    rw [variance_eq_integral hRL.aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    congr 1
    funext ω
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hU2, hV2, hA2]

/-! ### The variance limit and the CLT -/

/-- The normalized sums of the two samples are independent. -/
theorem indepFun_normalizedSum (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (ha₀m : Measurable a₀) (hc₀m : Measurable c₀)
    (n m : ℕ) :
    IndepFun (normalizedSumCentered μ (fun j ω => a₀ (X j ω)) n)
      (normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) m) μ := by
  classical
  let eA := ∫ ω, a₀ (X 0 ω) ∂μ
  let eC := ∫ ω, c₀ (Y 0 ω) ∂μ
  let Φ : (ℕ → 𝒳) → ℝ := fun z =>
    (Real.sqrt n)⁻¹ * (∑ j ∈ range n, a₀ (z (2 * j)) - n * eA)
  let Ψ : (ℕ → 𝒳) → ℝ := fun z =>
    (Real.sqrt m)⁻¹ * (∑ l ∈ range m, c₀ (z (2 * l + 1)) - m * eC)
  have hΦ : Measurable Φ := measurable_const.mul ((Finset.measurable_sum (Finset.range n) fun j _ =>
    ha₀m.comp (measurable_pi_apply (2 * j))).sub measurable_const)
  have hΨ : Measurable Ψ := measurable_const.mul ((Finset.measurable_sum (Finset.range m) fun l _ =>
    hc₀m.comp (measurable_pi_apply (2 * l + 1))).sub measurable_const)
  have hΦd : DependsOn Φ (((range n).image (2 * ·) : Finset ℕ) : Set ℕ) := by
    intro z z' h
    have hs : ∑ j ∈ range n, a₀ (z (2 * j)) = ∑ j ∈ range n, a₀ (z' (2 * j)) :=
      sum_congr rfl fun j hj => by
        rw [h (2 * j) (Finset.mem_coe.2 (mem_image.2 ⟨j, hj, rfl⟩))]
    simp only [Φ, hs]
  have hΨd : DependsOn Ψ (((range m).image (2 * · + 1) : Finset ℕ) : Set ℕ) := by
    intro z z' h
    have hs : ∑ l ∈ range m, c₀ (z (2 * l + 1)) = ∑ l ∈ range m, c₀ (z' (2 * l + 1)) :=
      sum_congr rfl fun l hl => by
        rw [h (2 * l + 1) (Finset.mem_coe.2 (mem_image.2 ⟨l, hl, rfl⟩))]
    simp only [Ψ, hs]
  have hdisj : Disjoint ((range n).image (2 * ·)) ((range m).image (2 * · + 1)) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_image, mem_range] at hi hi'
    obtain ⟨j, -, rfl⟩ := hi
    obtain ⟨k, -, hk⟩ := hi'
    omega
  have hI := indepFun_of_dependsOn (measurable_poolSamples hXm hYm) (iIndepFun_poolSamples hXY)
    hΦ hΨ hdisj
    hΦd hΨd
  have e1 : normalizedSumCentered μ (fun j ω => a₀ (X j ω)) n =
      fun ω => Φ fun i => poolSamples X Y i ω := by
    funext ω
    simp only [normalizedSumCentered, Φ, eA, poolSamples_two_mul]
  have e2 : normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) m =
      fun ω => Ψ fun i => poolSamples X Y i ω := by
    funext ω
    simp only [normalizedSumCentered, Ψ, eC, poolSamples_two_mul_add_one]
  rw [e1, e2]
  exact hI

/-- **Theorem 4.1** (p. 944), third display, abstract form: along `n_k, m_k → ∞` with
`n_k/(n_k + m_k) → ρ`, under the hypotheses of `tendsto_integral_sq_linearization₂`,
`nm/(n+m) Var Tₙ,ₘ → (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀)`. In the paper this is
`(1 − λ)σ²(P, Q) + λσ²(Q, P)`, with the paper's `λ ∈ (0, 1)` in place of `ρ`, and with
moments of order `4 + δ` where this statement allows `ρ ∈ [0, 1]` and assumes `T`, `a₀`, `c₀`
bounded. -/
theorem tendsto_mul_variance₂ (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hrep : IsDualRep₂ T a c b θhat) {C K L : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L)
    (hintX : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω)
      (fun l => Y l ω) (X (n + i) ω)) μ)
    (hintY : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω)
      (fun l => Y l ω) (Y (m + k) ω)) μ)
    {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hstabX : Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (X (n k + i) ω) ∂μ) atTop (𝓝 0))
    (hstabY : Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (Y (m k + i) ω) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ]) atTop
      (𝓝 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] + ρ * Var[fun ω => c₀ (Y 0 ω); μ])) := by
  have hlin := tendsto_integral_sq_linearization₂ hXm hYm hXY hXid hYid hrep hTm hTC hTd ha₀m
    ha₀K hc₀m hc₀L hintX hintY hn hm hρ hstabX hstabY
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun k => by positivity
  have hρ1 : ρ ≤ 1 := le_of_tendsto' hρ fun k =>
    div_le_one_of_le₀ (by linarith [(m k).cast_nonneg (α := ℝ)]) (by positivity)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ := fun j =>
    MemLp.of_bound (ha₀m.comp (hXm j)).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using ha₀K (X j ω))
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ := fun k =>
    MemLp.of_bound (hc₀m.comp (hYm k)).aestronglyMeasurable L
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hc₀L (Y k ω))
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  let U : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k)
  let V : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k)
  let S : ℕ → Ω → ℝ := fun k ω => Real.sqrt (1 - ρ) * U k ω + Real.sqrt ρ * V k ω
  let W : ℕ → Ω → ℝ := fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
    (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
      ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)
  have hTL : ∀ k, MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω)) 2 μ :=
    fun k => memLp_T_sample hXm hYm hTm hTC _ _
  have hUL : ∀ k, MemLp (U k) 2 μ := fun k => memLp_normalizedSum hξ2 _
  have hVL : ∀ k, MemLp (V k) 2 μ := fun k => memLp_normalizedSum hη2 _
  have hSL : ∀ k, MemLp (S k) 2 μ := fun k =>
    ((hUL k).const_mul _).add ((hVL k).const_mul _)
  have hWL : ∀ k, MemLp (W k) 2 μ := fun k => ((hTL k).sub (memLp_const _)).const_mul _
  have hvar : ∀ k, (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ] =
      ∫ ω, (S k ω + (W k ω - S k ω)) ^ 2 ∂μ := by
    intro k
    rw [variance_eq_integral (hTL k).aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [W, add_sub_cancel]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hvar]
  refine tendsto_integral_sq_add (fun k => (hSL k).integrable_sq)
    (fun k => ((hWL k).sub (hSL k)).integrable_sq)
    (fun k => ((hSL k).add ((hWL k).sub (hSL k))).integrable_sq) ?_ hlin
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hpos] with k ⟨hnk, hmk⟩
  have hUV : Integrable (fun ω => U k ω * V k ω) μ := by
    refine (((((hUL k).add (hVL k)).integrable_sq.sub (hUL k).integrable_sq).sub
      (hVL k).integrable_sq).div_const 2).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hE0 : ∫ ω, U k ω * V k ω ∂μ = 0 := by
    rw [(indepFun_normalizedSum hXm hYm hXY ha₀m hc₀m (n k) (m k)).integral_fun_mul_eq_mul_integral
      (hUL k).aestronglyMeasurable (hVL k).aestronglyMeasurable]
    rw [integral_normalizedSum (fun j => (hξ2 j).integrable one_le_two)
      (fun j => (hξid j).integral_eq)]
    simp
  have he : (fun ω => S k ω ^ 2) = fun ω => (1 - ρ) * U k ω ^ 2 + ρ * V k ω ^ 2 +
      2 * (Real.sqrt (1 - ρ) * Real.sqrt ρ) * (U k ω * V k ω) := by
    funext ω
    simp only [S]
    have h1 := Real.sq_sqrt (sub_nonneg.2 hρ1)
    have h2 := Real.sq_sqrt hρ0
    linear_combination U k ω ^ 2 * h1 + V k ω ^ 2 * h2
  have hU2 : ∫ ω, U k ω ^ 2 ∂μ = Var[fun ω => a₀ (X 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hξ2 0) hξind hξid hnk
  have hV2 : ∫ ω, V k ω ^ 2 ∂μ = Var[fun ω => c₀ (Y 0 ω); μ] :=
    integral_sq_inv_sqrt_mul_sum_sub (hη2 0) hηind hηid hmk
  rw [he, integral_add (f := fun ω => (1 - ρ) * U k ω ^ 2 + ρ * V k ω ^ 2)
      (g := fun ω => 2 * (Real.sqrt (1 - ρ) * Real.sqrt ρ) * (U k ω * V k ω))
      (((hUL k).integrable_sq.const_mul _).add ((hVL k).integrable_sq.const_mul _))
      (hUV.const_mul _),
    integral_add (f := fun ω => (1 - ρ) * U k ω ^ 2) (g := fun ω => ρ * V k ω ^ 2)
      ((hUL k).integrable_sq.const_mul _) ((hVL k).integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hE0, hU2, hV2]
  ring

/-- **Theorem 4.1** (p. 944), fourth display, abstract form: along `n_k, m_k → ∞` with
`n_k/(n_k + m_k) → ρ`, under the hypotheses of `tendsto_integral_sq_linearization₂`,
`√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) ⇝ N(0, (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀))`. The proof is the
paper's: the linearization, the CLT for each sample (Mathlib's
`tendstoInDistribution_inv_sqrt_mul_sum_sub`), independence of the samples through
characteristic functions (Lévy's continuity theorem), and Slutsky. Deviations as in
`tendsto_mul_variance₂`. -/
theorem tendstoInDistribution_two_sample (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hrep : IsDualRep₂ T a c b θhat) {C K L : ℝ}
    (hTm : ∀ n m, Measurable (Function.uncurry (T n m))) (hTC : ∀ n m x y, |T n m x y| ≤ C)
    (hTd : ∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
      T n m x y = T n m x' y')
    (ha₀m : Measurable a₀) (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L)
    (hintX : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω)
      (fun l => Y l ω) (X (n + i) ω)) μ)
    (hintY : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω)
      (fun l => Y l ω) (Y (m + k) ω)) μ)
    {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    (hstabX : Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (X (n k + i) ω) ∂μ) atTop (𝓝 0))
    (hstabY : Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun l => Y l ω) (Y (m k + i) ω) ∂μ) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] +
      ρ * Var[fun ω => c₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)) atTop Z (fun _ => μ) P' := by
  have hlin := tendsto_integral_sq_linearization₂ hXm hYm hXY hXid hYid hrep hTm hTC hTd ha₀m
    ha₀K hc₀m hc₀L hintX hintY hn hm hρ hstabX hstabY
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hρ fun k => by positivity
  have hρ1 : ρ ≤ 1 := le_of_tendsto' hρ fun k =>
    div_le_one_of_le₀ (by linarith [(m k).cast_nonneg (α := ℝ)]) (by positivity)
  have hXind : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hYind : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  have hξ2 : ∀ j, MemLp (fun ω => a₀ (X j ω)) 2 μ := fun j =>
    MemLp.of_bound (ha₀m.comp (hXm j)).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using ha₀K (X j ω))
  have hη2 : ∀ k, MemLp (fun ω => c₀ (Y k ω)) 2 μ := fun k =>
    MemLp.of_bound (hc₀m.comp (hYm k)).aestronglyMeasurable L
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hc₀L (Y k ω))
  have hξind : iIndepFun (fun j ω => a₀ (X j ω)) μ :=
    iIndepFun.comp hXind (fun _ => a₀) fun _ => ha₀m
  have hηind : iIndepFun (fun k ω => c₀ (Y k ω)) μ :=
    iIndepFun.comp hYind (fun _ => c₀) fun _ => hc₀m
  have hξid : ∀ j, IdentDistrib (fun ω => a₀ (X j ω)) (fun ω => a₀ (X 0 ω)) μ μ := fun j =>
    (hXid j).comp ha₀m
  have hηid : ∀ k, IdentDistrib (fun ω => c₀ (Y k ω)) (fun ω => c₀ (Y 0 ω)) μ μ := fun k =>
    (hYid k).comp hc₀m
  set α := Real.sqrt (1 - ρ) with hαdef
  set β := Real.sqrt ρ with hβdef
  set σ2 := Var[fun ω => a₀ (X 0 ω); μ] with hσ2
  set τ2 := Var[fun ω => c₀ (Y 0 ω); μ] with hτ2
  let U : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun j ω => a₀ (X j ω)) (n k)
  let V : ℕ → Ω → ℝ := fun k => normalizedSumCentered μ (fun l ω => c₀ (Y l ω)) (m k)
  let S : ℕ → Ω → ℝ := fun k ω => α * U k ω + β * V k ω
  let W : ℕ → Ω → ℝ := fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
    (T (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
      ∫ ω', T (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ)
  have hTL : ∀ k, MemLp (fun ω => T (n k) (m k) (fun j => X j ω) (fun l => Y l ω)) 2 μ :=
    fun k => memLp_T_sample hXm hYm hTm hTC _ _
  have hUL : ∀ k, MemLp (U k) 2 μ := fun k => memLp_normalizedSum hξ2 _
  have hVL : ∀ k, MemLp (V k) 2 μ := fun k => memLp_normalizedSum hη2 _
  have hSL : ∀ k, MemLp (S k) 2 μ := fun k =>
    ((hUL k).const_mul _).add ((hVL k).const_mul _)
  have hWL : ∀ k, MemLp (W k) 2 μ := fun k => ((hTL k).sub (memLp_const _)).const_mul _
  -- the characteristic functions of `S k`
  have hcf : ∀ k t, charFun (μ.map (S k)) t =
      charFun (μ.map (U k)) (α * t) * charFun (μ.map (V k)) (β * t) := by
    intro k t
    have hind := (indepFun_normalizedSum hXm hYm hXY ha₀m hc₀m (n k) (m k)).comp
      (measurable_const_mul α) (measurable_const_mul β)
    have h := IndepFun.charFun_map_fun_add_eq_mul
      ((hUL k).aestronglyMeasurable.aemeasurable.const_mul α)
      ((hVL k).aestronglyMeasurable.aemeasurable.const_mul β) hind
    simp only [S]
    rw [h, Pi.mul_apply, charFun_map_mul_comp (hUL k).aestronglyMeasurable.aemeasurable,
      charFun_map_mul_comp (hVL k).aestronglyMeasurable.aemeasurable]
  have hσ0 : 0 ≤ σ2 := variance_nonneg _ _
  have hτ0 : 0 ≤ τ2 := variance_nonneg _ _
  have hv0 : 0 ≤ (1 - ρ) * σ2 + ρ * τ2 := by
    have : 0 ≤ 1 - ρ := sub_nonneg.2 hρ1
    positivity
  have hconv : TendstoInDistribution S atTop Z (fun _ => μ) P' := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun k => (hSL k).aestronglyMeasurable.aemeasurable) hZ.aemeasurable fun t => ?_
    have h1 := (tendsto_charFun_normalizedSum (hξ2 0) hξind hξid (α * t)).comp hn
    have h2 := (tendsto_charFun_normalizedSum (hη2 0) hηind hηid (β * t)).comp hm
    have hlim : charFun (gaussianReal 0 σ2.toNNReal) (α * t) *
        charFun (gaussianReal 0 τ2.toNNReal) (β * t) = charFun (P'.map Z) t := by
      rw [hZ.map_eq, charFun_gaussianReal_zero _ hσ0, charFun_gaussianReal_zero _ hτ0,
        charFun_gaussianReal_zero _ hv0, ← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      rw [mul_pow, mul_pow, hαdef, hβdef, Real.sq_sqrt (sub_nonneg.2 hρ1), Real.sq_sqrt hρ0]
      ring
    rw [← hlim]
    exact (h1.mul h2).congr fun k => (hcf k t).symm
  refine tendstoInDistribution_of_tendstoInMeasure_sub W Z hconv ?_
    fun k => (hWL k).aestronglyMeasurable.aemeasurable
  refine tendstoInMeasure_zero_of_integral_sq (fun k => ((hWL k).sub (hSL k)).integrable_sq) ?_
  exact hlin

/-! ### Non-vacuity: the sum of the two empirical means -/

/-- The sum of the two empirical means `n⁻¹ ∑_{j<n} a₀(xⱼ) + m⁻¹ ∑_{k<m} c₀(yₖ)`. -/
noncomputable def twoSampleMean (a₀ c₀ : 𝒳 → ℝ) (n m : ℕ) (x y : ℕ → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ range n, a₀ (x j) + (m : ℝ)⁻¹ * ∑ k ∈ range m, c₀ (y k)

omit [MeasurableSpace 𝒳] in
/-- The sum of the two empirical means is a two-sample dual-representation functional over
the one-point index set, with `a () = a₀`, `c () = c₀` and `b () = 0`. -/
theorem isDualRep₂_twoSampleMean (a₀ c₀ : 𝒳 → ℝ) :
    IsDualRep₂ (twoSampleMean a₀ c₀) (fun (_ : Unit) => a₀) (fun _ => c₀) (fun _ => 0)
      (fun _ _ _ _ => ()) where
  le n m _ _ θ x y := by simp [dualObj₂, twoSampleMean]
  eq n m _ _ x y := by simp [dualObj₂, twoSampleMean]

omit [IsProbabilityMeasure μ] in
theorem twoSampleMean_hyps (ha₀m : Measurable a₀) {K L : ℝ} (ha₀K : ∀ u, |a₀ u| ≤ K)
    (hc₀m : Measurable c₀) (hc₀L : ∀ u, |c₀ u| ≤ L) :
    (∀ n m, Measurable (Function.uncurry (twoSampleMean a₀ c₀ n m))) ∧
      (∀ n m x y, |twoSampleMean a₀ c₀ n m x y| ≤ K + L) ∧
      (∀ n m x x' y y', (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
        twoSampleMean a₀ c₀ n m x y = twoSampleMean a₀ c₀ n m x' y') ∧
      (∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ (fun (_ : Unit) => a₀) a₀
        (fun _ _ _ _ => ()) n m i (fun j => X j ω) (fun l => Y l ω) (X (n + i) ω)) μ) ∧
      (∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ (fun (_ : Unit) => c₀) c₀
        (fun _ _ _ _ => ()) n m k (fun j => X j ω) (fun l => Y l ω) (Y (m + k) ω)) μ) ∧
      (∀ {ι : Type*} (l : Filter ι) (n m : ι → ℕ),
        Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂
          (fun (_ : Unit) => a₀) a₀ (fun _ _ _ _ => ()) (n k) (m k) i (fun j => X j ω)
          (fun l => Y l ω) (X (n k + i) ω) ∂μ) l (𝓝 0)) ∧
      (∀ {ι : Type*} (l : Filter ι) (n m : ι → ℕ),
        Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂
          (fun (_ : Unit) => c₀) c₀ (fun _ _ _ _ => ()) (n k) (m k) i (fun j => X j ω)
          (fun l => Y l ω) (Y (m k + i) ω) ∂μ) l (𝓝 0)) := by
  have hX0 : ∀ n m i (x y : ℕ → 𝒳) z,
      incrX₂ (fun (_ : Unit) => a₀) a₀ (fun _ _ _ _ => ()) n m i x y z = 0 := by
    intro n m i x y z
    simp [incrX₂, incr, pdiff]
  have hY0 : ∀ n m k (x y : ℕ → 𝒳) z,
      incrY₂ (fun (_ : Unit) => c₀) c₀ (fun _ _ _ _ => ()) n m k x y z = 0 := by
    intro n m k x y z
    simp [incrY₂, incr, pdiff]
  refine ⟨fun n m => ?_, fun n m x y => ?_, fun n m x x' y y' hx hy => ?_,
    fun n m _ i _ => by simp only [hX0]; exact integrable_zero _ _ _,
    fun n m _ k _ => by simp only [hY0]; exact integrable_zero _ _ _,
    fun l n m => by simpa [hX0] using tendsto_const_nhds,
    fun l n m => by simpa [hY0] using tendsto_const_nhds⟩
  · change Measurable fun p : (ℕ → 𝒳) × (ℕ → 𝒳) => twoSampleMean a₀ c₀ n m p.1 p.2
    simp only [twoSampleMean]
    exact (measurable_const.mul (Finset.measurable_sum (range n) fun j _ =>
      ha₀m.comp ((measurable_pi_apply j).comp measurable_fst))).add
      (measurable_const.mul (Finset.measurable_sum (range m) fun k _ =>
        hc₀m.comp ((measurable_pi_apply k).comp measurable_snd)))
  · exact (abs_add_le _ _).trans
      (add_le_add (abs_inv_mul_sum_le ha₀K n x) (abs_inv_mul_sum_le hc₀L m y))
  · have hs1 : ∑ j ∈ range n, a₀ (x j) = ∑ j ∈ range n, a₀ (x' j) :=
      sum_congr rfl fun j hj => by rw [hx j (mem_range.1 hj)]
    have hs2 : ∑ k ∈ range m, c₀ (y k) = ∑ k ∈ range m, c₀ (y' k) :=
      sum_congr rfl fun k hk => by rw [hy k (mem_range.1 hk)]
    simp only [twoSampleMean, hs1, hs2]

/-- **Non-vacuity of `tendsto_mul_variance₂`**: for independent i.i.d. samples, bounded
measurable `a₀`, `c₀` and sizes `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`, the sum of the two
empirical means satisfies every hypothesis, and
`nm/(n+m) Var Tₙ,ₘ → (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀)`. -/
theorem tendsto_mul_variance₂_twoSampleMean (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (ha₀m : Measurable a₀) {K L : ℝ} (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L) {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => twoSampleMean a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω); μ])
      atTop
      (𝓝 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] + ρ * Var[fun ω => c₀ (Y 0 ω); μ])) := by
  obtain ⟨hTm, hTC, hTd, hintX, hintY, hstabX, hstabY⟩ :=
    twoSampleMean_hyps (μ := μ) (X := X) (Y := Y) ha₀m ha₀K hc₀m hc₀L
  exact tendsto_mul_variance₂ hXm hYm hXY hXid hYid (isDualRep₂_twoSampleMean a₀ c₀) hTm hTC
    hTd ha₀m ha₀K hc₀m hc₀L hintX hintY hn hm hρ (hstabX atTop n m) (hstabY atTop n m)

/-- **Non-vacuity of `tendstoInDistribution_two_sample`**: for independent i.i.d. samples,
bounded measurable `a₀`, `c₀` and sizes `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`, the sum of
the two empirical means satisfies every hypothesis, and
`√(nm/(n+m)) (Tₙ,ₘ − E Tₙ,ₘ) ⇝ N(0, (1 − ρ) Var a₀(X₀) + ρ Var c₀(Y₀))`. -/
theorem tendstoInDistribution_two_sample_twoSampleMean (hXm : ∀ j, Measurable (X j))
    (hYm : ∀ k, Measurable (Y k)) (hXY : iIndepFun (Sum.elim X Y) μ)
    (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (ha₀m : Measurable a₀) {K L : ℝ} (ha₀K : ∀ u, |a₀ u| ≤ K) (hc₀m : Measurable c₀)
    (hc₀L : ∀ u, |c₀ u| ≤ L) {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop)
    (hm : Tendsto m atTop atTop) (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ((1 - ρ) * Var[fun ω => a₀ (X 0 ω); μ] +
      ρ * Var[fun ω => c₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (twoSampleMean a₀ c₀ (n k) (m k) (fun j => X j ω) (fun l => Y l ω) -
        ∫ ω', twoSampleMean a₀ c₀ (n k) (m k) (fun j => X j ω') (fun l => Y l ω') ∂μ))
      atTop Z (fun _ => μ) P' := by
  obtain ⟨hTm, hTC, hTd, hintX, hintY, hstabX, hstabY⟩ :=
    twoSampleMean_hyps (μ := μ) (X := X) (Y := Y) ha₀m ha₀K hc₀m hc₀L
  exact tendstoInDistribution_two_sample hXm hYm hXY hXid hYid (isDualRep₂_twoSampleMean a₀ c₀)
    hTm hTC hTd ha₀m ha₀K hc₀m hc₀L hintX hintY hn hm hρ (hstabX atTop n m)
    (hstabY atTop n m) hZ

end Probability

end EmpiricalProcess.DelBarrioLoubes
