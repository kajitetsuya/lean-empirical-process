/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesEmpiricalCLT
import EmpiricalProcess.Literature.DelBarrioLoubesTwoSample
import Mathlib.MeasureTheory.Measure.Support

/-!
# del Barrio and Loubes (2019): the two-sample CLT for `W₂²(Pₙ, Qₘ)` with bounded supports

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Let `X₁, …, Xₙ` be i.i.d. with law `P`, `Y₁, …, Yₘ` i.i.d. with law `Q`, independent of the
`Xᵢ`, with empirical measures `Pₙ`, `Qₘ`. Theorem 3.3, second claim (p. 942): if `P`, `Q`
satisfy (3) and have moments of order `4 + δ`, and `n, m → ∞` with `n/(n+m) → λ ∈ (0, 1)`, then
`nm/(n+m) Var Rₙ,ₘ → 0` for
`Rₙ,ₘ = W₂²(Pₙ, Qₘ) − ∫ (‖x‖² − 2φ₀) dPₙ − ∫ (‖y‖² − 2ψ₀) dQₘ`. Theorem 4.1, second part
(p. 944): under the same conditions
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − λ)σ²(P, Q) + λσ²(Q, P)` and
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − λ)σ²(P, Q) + λσ²(Q, P))`, with
`σ²(P, Q) = Var(‖X₁‖² − 2φ₀(X₁))`, `σ²(Q, P) = Var(‖Y₁‖² − 2ψ₀(Y₁))`.

This file proves the three statements for the transport cost itself,
`twoSampleQuadCost n m x y = W₂²(Pₙ, Qₘ)` (the infimum over couplings of `∫ ‖x − y‖² dπ`), when
both samples take values in a compact set `L` (bounded supports), with every hypothesis of the
abstract two-sample theorems (`tendsto_mul_variance_remainder₂`, `tendsto_mul_variance₂`,
`tendstoInDistribution_two_sample`) derived and no literature hypothesis:

* the two-sample dual representation `IsDualRep₂` of `W₂²(Pₙ, Qₘ)` over the compact space
  `potSet L R y₀` of Lipschitz potentials (`isDualRep₂_twoSampleQuadCost`), from Kantorovich
  duality for finitely supported laws and double conjugation; the sample-side functions are
  `samplePot θ x = ‖x‖² − 2 conjPot θ x` and `targetPot θ y = ‖y‖² − 2 θ y`;
* a jointly measurable optimal selection (`exists_measurable_dualObj₂_argmax`);
* the two stability conditions `hstabX`, `hstabY` by argmax consistency on the compact space of
  potentials (`tendsto_avg_integral_incrX₂_of_compact`, `tendsto_avg_integral_incrY₂_of_compact`,
  the two-sample form of `tendsto_avg_integral_incr_of_compact`);
* uniqueness of the population potentials up to constants: on the `P` side by Corollary 2.2
  (`exists_const_of_isMinOn_potSet`), on the `Q` side (`exists_const_ae_extPot_of_isMinOn_potSet`
  and `eq_of_ae_eq_of_mem_support`) by conjugation from the `P` side, at every point of the
  support of `Q`, without any density of `Q`;
* the identification of the limit variances with the paper's `σ²(P, Q)` and `σ²(Q, P)` for every
  optimal pair `(φ₀, ψ₀)` with `φ₀` convex on the interior of `S`
  (`exists_const_of_isQuadDualMinimizer_of_potSet`,
  `exists_const_ae_of_isQuadDualMinimizer_of_potSet`).

## Main declarations

* `twoSampleQuadCost n m x y` — `W₂²(Pₙ, Qₘ)` for the empirical measures of `x 0, …, x (n-1)`
  and `y 0, …, y (m-1)`.
* `tendstoInDistribution_sqrt_mul_twoSampleQuadCost_sub` — **Theorem 4.1, two-sample CLT**.
* `tendsto_mul_variance_twoSampleQuadCost` — **Theorem 4.1, two-sample variance limit**.
* `tendsto_mul_variance_remainder_twoSampleQuadCost` — **Theorem 3.3, second claim**.
* `tendstoInDistribution_twoSampleQuadCost_twoPoint`, `variance_twoSample_twoPoint_pos` —
  non-vacuity: `P` uniform on `[0, 1]`, `Q = (δ₀ + δ₁)/2`, `n_k = m_k = k`, with a positive limit
  variance.

## Deviations from the paper

* **Bounded supports** in place of moments of order `4 + δ`: both samples take values in a common
  compact set `L` (the variables are `L`-valued).
* **Only `P` needs (3)** (`PosDensityOnConvex` relative to a convex `S`); `Q` is an arbitrary
  probability. The paper assumes (3) for both. The `Q`-side potential is determined, up to a
  constant, at every point of the support of `Q` by conjugation of the `P`-side potential.
* **Observations in the interior of `S` and in the support of `Q`.** The first sample takes
  values in `interior S` and the second in `Q.support`. Under (3), `P(interior S) = 1` (the
  boundary of a convex set is Lebesgue-null), and `Q(Q.support) = 1` in a second-countable space,
  so both are modifications on null sets.
* **Sizes.** `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ ∈ [0, 1]` (the paper's `λ ∈ (0, 1)`); the
  remainder bound (Theorem 3.3) needs no ratio condition.
* **Route.** The paper derives the stability conditions (p. 943) from the a.s. convergence of
  centred optimal potentials (Theorem 2.8) and uniform integrability. Here they come from argmax
  consistency on the compact space of potentials; neither Theorem 2.8 nor a strong law in `W₂`
  is used. The stability argument needs only that each sample is i.i.d.; joint independence of
  the two samples (`iIndepFun (Sum.elim X Y)`) enters through the abstract theorems.
* `E` is any finite-dimensional real inner product space, `μH` any additive Haar measure.
* **Not covered**: unbounded supports (moments of order `4 + δ`), for which the paper's `L²`
  route through Theorem 2.10 would be needed.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

section AbstractStability

variable {𝒳 Θ : Type*} {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ} {a c : Θ → 𝒳 → ℝ}
  {b : Θ → ℝ} {θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ} {a₀ c₀ : 𝒳 → ℝ}

/-- If the empirical means of a finite `η`-net are within `η` of their population values, for
both samples, the two-sample empirical dual optimizer is `12η`-optimal for the population
objective `Ma + Mc + b`. -/
theorem le_add_of_net₂ (hrep : IsDualRep₂ T a c b θhat) {Ma Mc : Θ → ℝ} {η : ℝ}
    {N : Finset Θ}
    (hnet : ∀ θ, ∃ k ∈ N, (∀ u, |a θ u - a k u| ≤ η) ∧ ∀ u, |c θ u - c k u| ≤ η)
    (hMa : ∀ θ θ', (∀ u, |a θ u - a θ' u| ≤ η) → |Ma θ - Ma θ'| ≤ η)
    (hMc : ∀ θ θ', (∀ u, |c θ u - c θ' u| ≤ η) → |Mc θ - Mc θ'| ≤ η)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x y : ℕ → 𝒳}
    (hx : ∀ k ∈ N, |empiricalMean (a k) n x - Ma k| ≤ η)
    (hy : ∀ k ∈ N, |empiricalMean (c k) m y - Mc k| ≤ η) (θ₀ : Θ) :
    Ma θ₀ + Mc θ₀ + b θ₀ - 12 * η ≤
      Ma (θhat n m x y) + Mc (θhat n m x y) + b (θhat n m x y) := by
  have hdevX : ∀ θ, |empiricalMean (a θ) n x - Ma θ| ≤ 3 * η := by
    intro θ
    obtain ⟨k, hk, hθk, -⟩ := hnet θ
    have h1 : |empiricalMean (a θ) n x - empiricalMean (a k) n x| ≤ η := by
      rw [empiricalMean_sub_empiricalMean]
      exact abs_inv_mul_sum_le hθk n x
    have h1' := abs_le.1 h1
    have h2 := abs_le.1 (hx k hk)
    have h3 := abs_le.1 (hMa θ k hθk)
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2]
  have hdevY : ∀ θ, |empiricalMean (c θ) m y - Mc θ| ≤ 3 * η := by
    intro θ
    obtain ⟨k, hk, -, hθk⟩ := hnet θ
    have h1 : |empiricalMean (c θ) m y - empiricalMean (c k) m y| ≤ η := by
      rw [empiricalMean_sub_empiricalMean]
      exact abs_inv_mul_sum_le hθk m y
    have h1' := abs_le.1 h1
    have h2 := abs_le.1 (hy k hk)
    have h3 := abs_le.1 (hMc θ k hθk)
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2.1, h2.2, h3.1, h3.2]
  have hle := hrep.le n m hn hm θ₀ x y
  rw [hrep.eq n m hn hm x y] at hle
  have e : ∀ θ, dualObj₂ a c b n m θ x y =
      empiricalMean (a θ) n x + empiricalMean (c θ) m y + b θ := fun θ => rfl
  rw [e, e] at hle
  have d0 := abs_le.1 (hdevX θ₀)
  have d1 := abs_le.1 (hdevX (θhat n m x y))
  have d2 := abs_le.1 (hdevY θ₀)
  have d3 := abs_le.1 (hdevY (θhat n m x y))
  linarith [d0.1, d0.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]

variable [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳}

/-- Uniformly close bounded functions have close expectations along any variable. -/
theorem abs_integral_comp_sub_le {Z : Ω → 𝒳} (hZ : Measurable Z) {f g : 𝒳 → ℝ}
    (hf : Measurable f) (hg : Measurable g) {K : ℝ} (hfK : ∀ u, |f u| ≤ K)
    (hgK : ∀ u, |g u| ≤ K) {ε : ℝ} (h : ∀ u, |f u - g u| ≤ ε) :
    |∫ ω, f (Z ω) ∂μ - ∫ ω, g (Z ω) ∂μ| ≤ ε := by
  have i1 : Integrable (fun ω => f (Z ω)) μ := integrable_of_abs_le (hf.comp hZ) fun ω => hfK _
  have i2 : Integrable (fun ω => g (Z ω)) μ := integrable_of_abs_le (hg.comp hZ) fun ω => hgK _
  rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (Eventually.of_forall fun ω => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  exact h _

/-- **`hstabX` from compactness and uniqueness of the population potential** (two-sample form of
`tendsto_avg_integral_incr_of_compact`; library's own, replacing the route of the proof of
Theorem 3.3, second claim, pp. 943–944, through Theorem 2.8). Let `X₀, X₁, …` and
`Y₀, Y₁, …` each be i.i.d. (no independence between the two samples is needed here), `T` have a
two-sample dual representation over a compact `Θ` with `θ ↦ a θ`, `θ ↦ c θ` continuous in the
uniform norm, `a`, `c`, `a₀` bounded by `K`, `b` upper semicontinuous, and let
`D(θ) = E a θ(X₀) + E c θ(Y₀) + b θ` be maximized at `θ₀`, every maximizer `θ` having
`a θ − a₀` constant on a set `AX` containing all observations `Xⱼ`. Then along any sizes
`n_k, m_k → ∞` the averaged increment bound of the first sample tends to `0`: this is the
hypothesis `hstabX` of `tendsto_mul_variance_remainder₂`. -/
theorem tendsto_avg_integral_incrX₂_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ k, Measurable (Y k)) (hX : iIndepFun X μ)
    (hY : iIndepFun Y μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (hrep : IsDualRep₂ T a c b θhat) {K : ℝ}
    (ham : ∀ θ, Measurable (a θ)) (hcm : ∀ θ, Measurable (c θ))
    (haK : ∀ θ u, |a θ u| ≤ K) (hcK : ∀ θ u, |c θ u| ≤ K) (ha₀K : ∀ u, |a₀ u| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u, |a θ' u - a θ u| ≤ ε)
    (hccont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u, |c θ' u - c θ u| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + ∫ ω, c θ (Y 0 ω) ∂μ + b θ ≤
      ∫ ω, a θ₀ (X 0 ω) ∂μ + ∫ ω, c θ₀ (Y 0 ω) ∂μ + b θ₀)
    {AX : Set 𝒳} (hXA : ∀ j ω, X j ω ∈ AX)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + ∫ ω, c θ (Y 0 ω) ∂μ + b θ =
        ∫ ω, a θ₀ (X 0 ω) ∂μ + ∫ ω, c θ₀ (Y 0 ω) ∂μ + b θ₀ →
      ∀ u ∈ AX, ∀ v ∈ AX, pdiff a a₀ θ u = pdiff a a₀ θ v)
    (hint : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ a a₀ θhat n m i
      (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω)) μ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ} (hn : Tendsto n l atTop)
    (hm : Tendsto m l atTop) :
    Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun q => Y q ω) (X (n k + i) ω) ∂μ) l (𝓝 0) := by
  classical
  set Ma : Θ → ℝ := fun θ => ∫ ω, a θ (X 0 ω) ∂μ with hMadef
  set Mc : Θ → ℝ := fun θ => ∫ ω, c θ (Y 0 ω) ∂μ with hMcdef
  have hMa : ∀ θ θ' (ε : ℝ), (∀ u, |a θ u - a θ' u| ≤ ε) → |Ma θ - Ma θ'| ≤ ε :=
    fun θ θ' ε h => abs_integral_comp_sub_le (hXm 0) (ham θ) (ham θ') (haK θ) (haK θ') h
  have hMc : ∀ θ θ' (ε : ℝ), (∀ u, |c θ u - c θ' u| ≤ ε) → |Mc θ - Mc θ'| ≤ ε :=
    fun θ θ' ε h => abs_integral_comp_sub_le (hYm 0) (hcm θ) (hcm θ') (hcK θ) (hcK θ') h
  have hcontM : ∀ {F : Θ → 𝒳 → ℝ} {M : Θ → ℝ},
      (∀ θ θ' (ε : ℝ), (∀ u, |F θ u - F θ' u| ≤ ε) → |M θ - M θ'| ≤ ε) →
      (∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u, |F θ' u - F θ u| ≤ ε) → Continuous M := by
    intro F M hM hF
    rw [Metric.continuous_iff']
    intro θ ε hε
    filter_upwards [hF θ (ε / 2) (by positivity)] with θ' h
    rw [Real.dist_eq]
    exact (hM θ' θ (ε / 2) h).trans_lt (by linarith)
  have hD : UpperSemicontinuous fun θ => Ma θ + Mc θ + b θ :=
    ((hcontM hMa hacont).add (hcontM hMc hccont)).upperSemicontinuous.add hb
  have hF : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u : AX,
      |pdiff a a₀ θ' u - pdiff a a₀ θ u| ≤ ε := by
    intro θ ε hε
    filter_upwards [hacont θ ε hε] with θ' h u
    simp only [pdiff]
    rw [show a θ' u - a₀ u - (a θ u - a₀ u) = a θ' u - a θ u by ring]
    exact h u
  have hsq : ∀ θ u v, (pdiff a a₀ θ u - pdiff a a₀ θ v) ^ 2 ≤ 16 * K ^ 2 := by
    intro θ u v
    have hpd : ∀ w, |pdiff a a₀ θ w| ≤ 2 * K := fun w => by
      simp only [pdiff]
      linarith [abs_sub (a θ w) (a₀ w), haK θ w, ha₀K w]
    have h4 : |pdiff a a₀ θ u - pdiff a a₀ θ v| ≤ 4 * K := by
      linarith [abs_sub (pdiff a a₀ θ u) (pdiff a a₀ θ v), hpd u, hpd v]
    calc (pdiff a a₀ θ u - pdiff a a₀ θ v) ^ 2 = |pdiff a a₀ θ u - pdiff a a₀ θ v| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (4 * K) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = 16 * K ^ 2 := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ρ := Real.sqrt (ε / 8) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = ε / 8 := Real.sq_sqrt (by positivity)
  obtain ⟨κ, hκ, hsep⟩ := exists_pos_forall_abs_sub_lt_of_lt (𝒳 := AX)
    (F := fun θ (u : AX) => pdiff a a₀ θ u) (D := fun θ => Ma θ + Mc θ + b θ) hF hD hmax
    (fun θ hθ u v => huniq θ hθ u u.2 v v.2) hρ
  set η := κ / 13 with hηdef
  have hη : 0 < η := by positivity
  have hscont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ s : 𝒳 ⊕ 𝒳,
      |Sum.elim (a θ') (c θ') s - Sum.elim (a θ) (c θ) s| ≤ ε := by
    intro θ ε hε
    filter_upwards [hacont θ ε hε, hccont θ ε hε] with θ' h1 h2 s
    rcases s with u | u
    · exact h1 u
    · exact h2 u
  obtain ⟨N, hnet'⟩ := exists_finset_forall_abs_sub_le hscont hη
  have hnet : ∀ θ, ∃ k ∈ N, (∀ u, |a θ u - a k u| ≤ η) ∧ ∀ u, |c θ u - c k u| ≤ η := by
    intro θ
    obtain ⟨k, hk, h⟩ := hnet' θ
    exact ⟨k, hk, fun u => h (Sum.inl u), fun u => h (Sum.inr u)⟩
  set cX : ℝ := ∑ k ∈ N, Var[fun ω => a k (X 0 ω); μ] / η ^ 2 with hcX
  set cY : ℝ := ∑ k ∈ N, Var[fun ω => c k (Y 0 ω); μ] / η ^ 2 with hcY
  have hcX0 : 0 ≤ cX := sum_nonneg fun k _ => div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hcY0 : 0 ≤ cY := sum_nonneg fun k _ => div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hgood : ∀ n m, 0 < n → 0 < m → ∀ x y : ℕ → 𝒳,
      (fun j : Fin n => x j) ∉ netDevSet a Ma N η n →
      (fun j : Fin m => y j) ∉ netDevSet c Mc N η m →
      ∀ u ∈ AX, ∀ v ∈ AX,
        |pdiff a a₀ (θhat n m x y) u - pdiff a a₀ (θhat n m x y) v| < ρ := by
    intro n m hn hm x y hx hy u hu v hv
    have hx' : ∀ k ∈ N, |empiricalMean (a k) n x - Ma k| ≤ η := fun k hk =>
      not_lt.1 fun h => hx ((mem_netDevSet_iff x).2 ⟨k, hk, h⟩)
    have hy' : ∀ k ∈ N, |empiricalMean (c k) m y - Mc k| ≤ η := fun k hk =>
      not_lt.1 fun h => hy ((mem_netDevSet_iff y).2 ⟨k, hk, h⟩)
    have := le_add_of_net₂ hrep hnet (fun θ θ' h => hMa θ θ' η h)
      (fun θ θ' h => hMc θ θ' η h) hn hm hx' hy' θ₀
    exact hsep (θhat n m x y) (by linarith) ⟨u, hu⟩ ⟨v, hv⟩
  have hsmall : ∀ w : ℝ, |w| < ρ → w ^ 2 ≤ ρ ^ 2 := fun w hw => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw.le 2
  have hterm : ∀ n m, 0 < n → 0 < m → ∀ i < n,
      ∫ ω, incrX₂ a a₀ θhat n m i (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω) ∂μ ≤
        2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * cX + (m : ℝ)⁻¹ * cY)) := by
    intro n m hn hm i hi
    set A := netDevSet a Ma N η n with hAdef
    set AY := netDevSet c Mc N η m with hAYdef
    have hA : MeasurableSet A := measurableSet_netDevSet ham Ma N η n
    have hAY : MeasurableSet AY := measurableSet_netDevSet hcm Mc N η m
    let g : Fin n → ℕ := fun j => if (j : ℕ) = i then n + i else j
    have hg : Function.Injective g := by
      intro j j' h
      simp only [g] at h
      apply Fin.ext
      split_ifs at h with h1 h2 h2 <;> omega
    have hupd : ∀ ω, (fun j : Fin n => Function.update (fun k => X k ω) i (X (n + i) ω) j) =
        fun j => X (g j) ω := by
      intro ω
      funext j
      simp only [g]
      split_ifs with h
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
    have hsm : ∀ {Z : ℕ → Ω → 𝒳}, (∀ i, Measurable (Z i)) → ∀ {p : ℕ} (g : Fin p → ℕ),
        Measurable fun ω (j : Fin p) => Z (g j) ω := fun hZ _ g =>
      measurable_pi_iff.2 fun j => hZ (g j)
    set B1 : Set Ω := {ω | (fun j : Fin n => X j ω) ∈ A} with hB1def
    set B2 : Set Ω := {ω | (fun j => X (g j) ω) ∈ A} with hB2def
    set BY : Set Ω := {ω | (fun j : Fin m => Y j ω) ∈ AY} with hBYdef
    have hB1 : MeasurableSet B1 := (hsm hXm fun j : Fin n => (j : ℕ)) hA
    have hB2 : MeasurableSet B2 := (hsm hXm g) hA
    have hBY : MeasurableSet BY := (hsm hYm fun j : Fin m => (j : ℕ)) hAY
    have hP1 : μ.real B1 ≤ (n : ℝ)⁻¹ * cX :=
      measureReal_netDevSet_le hXm hX hXid ham haK N hη hn
    have hP2 : μ.real B2 ≤ (n : ℝ)⁻¹ * cX := by
      rw [hB2def, measureReal_sample_comp_injective hXm hX hXid hA hg]
      exact hP1
    have hPY : μ.real BY ≤ (m : ℝ)⁻¹ * cY :=
      measureReal_netDevSet_le hYm hY hYid hcm hcK N hη hm
    have hpt : ∀ ω, incrX₂ a a₀ θhat n m i (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω) ≤
        2 * ρ ^ 2 + 16 * K ^ 2 * ((B1 ∪ BY).indicator 1 ω + (B2 ∪ BY).indicator 1 ω) := by
      intro ω
      simp only [incrX₂, incr]
      have t1 : (pdiff a a₀ (θhat n m (fun j => X j ω) (fun q => Y q ω)) (X i ω) -
          pdiff a a₀ (θhat n m (fun j => X j ω) (fun q => Y q ω)) (X (n + i) ω)) ^ 2 ≤
          ρ ^ 2 + 16 * K ^ 2 * (B1 ∪ BY).indicator 1 ω := by
        by_cases h : ω ∈ B1 ∪ BY
        · rw [Set.indicator_of_mem h]
          have := hsq (θhat n m (fun j => X j ω) (fun q => Y q ω)) (X i ω) (X (n + i) ω)
          simp only [Pi.one_apply, mul_one]
          nlinarith [sq_nonneg ρ]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          rw [Set.mem_union, not_or] at h
          exact hsmall _ (hgood n m hn hm (fun j => X j ω) (fun q => Y q ω)
            (fun hmem => h.1 hmem) (fun hmem => h.2 hmem)
            _ (hXA _ _) _ (hXA _ _))
      have t2 : (pdiff a a₀ (θhat n m (Function.update (fun j => X j ω) i (X (n + i) ω))
          (fun q => Y q ω)) (X (n + i) ω) - pdiff a a₀ (θhat n m (Function.update
          (fun j => X j ω) i (X (n + i) ω)) (fun q => Y q ω)) (X i ω)) ^ 2 ≤
          ρ ^ 2 + 16 * K ^ 2 * (B2 ∪ BY).indicator 1 ω := by
        by_cases h : ω ∈ B2 ∪ BY
        · rw [Set.indicator_of_mem h]
          have := hsq (θhat n m (Function.update (fun j => X j ω) i (X (n + i) ω))
            (fun q => Y q ω)) (X (n + i) ω) (X i ω)
          simp only [Pi.one_apply, mul_one]
          nlinarith [sq_nonneg ρ]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          rw [Set.mem_union, not_or] at h
          refine hsmall _ (hgood n m hn hm (Function.update (fun j => X j ω) i (X (n + i) ω))
            (fun q => Y q ω) ?_ (fun hmem => h.2 hmem) _ (hXA _ _) _ (hXA _ _))
          rw [hupd ω]
          exact fun hmem => h.1 hmem
      linarith
    have hU1 : MeasurableSet (B1 ∪ BY) := hB1.union hBY
    have hU2 : MeasurableSet (B2 ∪ BY) := hB2.union hBY
    have i1 : Integrable ((B1 ∪ BY).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hU1
    have i2 : Integrable ((B2 ∪ BY).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hU2
    have hbi : Integrable (fun ω => 2 * ρ ^ 2 + 16 * K ^ 2 *
        ((B1 ∪ BY).indicator 1 ω + (B2 ∪ BY).indicator 1 ω)) μ :=
      (integrable_const _).add ((i1.add i2).const_mul _)
    have hQ1 : μ.real (B1 ∪ BY) ≤ (n : ℝ)⁻¹ * cX + (m : ℝ)⁻¹ * cY :=
      (measureReal_union_le _ _).trans (add_le_add hP1 hPY)
    have hQ2 : μ.real (B2 ∪ BY) ≤ (n : ℝ)⁻¹ * cX + (m : ℝ)⁻¹ * cY :=
      (measureReal_union_le _ _).trans (add_le_add hP2 hPY)
    calc ∫ ω, incrX₂ a a₀ θhat n m i (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω) ∂μ
        ≤ ∫ ω, (2 * ρ ^ 2 + 16 * K ^ 2 *
            ((B1 ∪ BY).indicator 1 ω + (B2 ∪ BY).indicator 1 ω)) ∂μ :=
          integral_mono (hint n m hm i hi) hbi hpt
      _ = 2 * ρ ^ 2 + 16 * K ^ 2 * (μ.real (B1 ∪ BY) + μ.real (B2 ∪ BY)) := by
          have i12 : Integrable (fun ω => (B1 ∪ BY).indicator (1 : Ω → ℝ) ω +
              (B2 ∪ BY).indicator 1 ω) μ := i1.add i2
          have e : ∫ ω, (2 * ρ ^ 2 + 16 * K ^ 2 *
              ((B1 ∪ BY).indicator 1 ω + (B2 ∪ BY).indicator 1 ω)) ∂μ =
              ∫ _ω, 2 * ρ ^ 2 ∂μ + ∫ ω, 16 * K ^ 2 *
                ((B1 ∪ BY).indicator 1 ω + (B2 ∪ BY).indicator 1 ω) ∂μ :=
            integral_add (integrable_const _) (i12.const_mul _)
          rw [e, integral_const, integral_const_mul (16 * K ^ 2), integral_add i1 i2,
            integral_indicator_one hU1, integral_indicator_one hU2]
          simp
      _ ≤ 2 * ρ ^ 2 + 16 * K ^ 2 * (2 * ((n : ℝ)⁻¹ * cX + (m : ℝ)⁻¹ * cY)) := by
          have hK2 : 0 ≤ 16 * K ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (add_le_add hQ1 hQ2) hK2]
  have hlim : Tendsto (fun k => 16 * K ^ 2 *
      (2 * (((n k : ℕ) : ℝ)⁻¹ * cX + ((m k : ℕ) : ℝ)⁻¹ * cY))) l (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
    have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm
    have := ((h1.mul_const cX).add (h2.mul_const cY)).const_mul 2 |>.const_mul (16 * K ^ 2)
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hk hn0 hm0
  have hincr0 : ∀ i, 0 ≤ ∫ ω, incrX₂ a a₀ θhat (n k) (m k) i (fun j => X j ω)
      (fun q => Y q ω) (X (n k + i) ω) ∂μ :=
    fun i => integral_nonneg fun ω => by simp only [incrX₂, incr]; positivity
  have hnonneg : 0 ≤ ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat (n k) (m k) i
      (fun j => X j ω) (fun q => Y q ω) (X (n k + i) ω) ∂μ :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun i _ => hincr0 i)
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn0
  have hsum : ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ a a₀ θhat (n k) (m k) i
      (fun j => X j ω) (fun q => Y q ω) (X (n k + i) ω) ∂μ ≤
      2 * ρ ^ 2 + 16 * K ^ 2 * (2 * (((n k : ℕ) : ℝ)⁻¹ * cX + ((m k : ℕ) : ℝ)⁻¹ * cY)) := by
    calc _ ≤ ((n k : ℝ))⁻¹ * ∑ _i ∈ range (n k),
          (2 * ρ ^ 2 + 16 * K ^ 2 *
            (2 * (((n k : ℕ) : ℝ)⁻¹ * cX + ((m k : ℕ) : ℝ)⁻¹ * cY))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
            hterm (n k) (m k) hn0 hm0 i (mem_range.1 hi)) (inv_nonneg.2 hn'.le)
      _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end AbstractStability

section AbstractStabilityY

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X Y : ℕ → Ω → 𝒳}
  {T : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → ℝ} {a c : Θ → 𝒳 → ℝ} {b : Θ → ℝ}
  {θhat : ℕ → ℕ → (ℕ → 𝒳) → (ℕ → 𝒳) → Θ} {a₀ c₀ : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Exchanging the roles of the two samples preserves a two-sample dual representation. -/
theorem IsDualRep₂.swap (hrep : IsDualRep₂ T a c b θhat) :
    IsDualRep₂ (fun m n y x => T n m x y) c a b (fun m n y x => θhat n m x y) := by
  have e : ∀ n m θ (x y : ℕ → 𝒳), dualObj₂ c a b m n θ y x = dualObj₂ a c b n m θ x y :=
    fun n m θ x y => by simp only [dualObj₂]; ring
  refine ⟨fun m n hm hn θ y x => ?_, fun m n hm hn y x => ?_⟩
  · rw [e]
    exact hrep.le n m hn hm θ x y
  · rw [e]
    exact hrep.eq n m hn hm x y

/-- **`hstabY` from compactness and uniqueness of the population potential**: the statement of
`tendsto_avg_integral_incrX₂_of_compact` for the second sample, with `c θ − c₀` constant on a
set `AY` containing all observations `Yₖ`. -/
theorem tendsto_avg_integral_incrY₂_of_compact [TopologicalSpace Θ] [CompactSpace Θ]
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ k, Measurable (Y k)) (hX : iIndepFun X μ)
    (hY : iIndepFun Y μ) (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ) (hrep : IsDualRep₂ T a c b θhat) {K : ℝ}
    (ham : ∀ θ, Measurable (a θ)) (hcm : ∀ θ, Measurable (c θ))
    (haK : ∀ θ u, |a θ u| ≤ K) (hcK : ∀ θ u, |c θ u| ≤ K) (hc₀K : ∀ u, |c₀ u| ≤ K)
    (hacont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u, |a θ' u - a θ u| ≤ ε)
    (hccont : ∀ θ, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u, |c θ' u - c θ u| ≤ ε)
    (hb : UpperSemicontinuous b) {θ₀ : Θ}
    (hmax : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + ∫ ω, c θ (Y 0 ω) ∂μ + b θ ≤
      ∫ ω, a θ₀ (X 0 ω) ∂μ + ∫ ω, c θ₀ (Y 0 ω) ∂μ + b θ₀)
    {AY : Set 𝒳} (hYA : ∀ k ω, Y k ω ∈ AY)
    (huniq : ∀ θ, ∫ ω, a θ (X 0 ω) ∂μ + ∫ ω, c θ (Y 0 ω) ∂μ + b θ =
        ∫ ω, a θ₀ (X 0 ω) ∂μ + ∫ ω, c θ₀ (Y 0 ω) ∂μ + b θ₀ →
      ∀ u ∈ AY, ∀ v ∈ AY, pdiff c c₀ θ u = pdiff c c₀ θ v)
    (hint : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ c c₀ θhat n m k
      (fun j => X j ω) (fun q => Y q ω) (Y (m + k) ω)) μ)
    {ι : Type*} {l : Filter ι} {n m : ι → ℕ} (hn : Tendsto n l atTop)
    (hm : Tendsto m l atTop) :
    Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ c c₀ θhat
      (n k) (m k) i (fun j => X j ω) (fun q => Y q ω) (Y (m k + i) ω) ∂μ) l (𝓝 0) := by
  have e : ∀ θ, ∫ ω, c θ (Y 0 ω) ∂μ + ∫ ω, a θ (X 0 ω) ∂μ + b θ =
      ∫ ω, a θ (X 0 ω) ∂μ + ∫ ω, c θ (Y 0 ω) ∂μ + b θ := fun θ => by ring
  exact tendsto_avg_integral_incrX₂_of_compact (X := Y) (Y := X) (a := c) (c := a)
    (a₀ := c₀) (θhat := fun m n y x => θhat n m x y) hYm hXm hY hX hYid hXid hrep.swap hcm ham
    hcK haK hc₀K hccont hacont hb (θ₀ := θ₀) (fun θ => by rw [e, e]; exact hmax θ) hYA
    (fun θ hθ => huniq θ (by rw [e, e] at hθ; exact hθ)) (fun m n hn k hk => hint n m hn k hk)
    hm hn

omit [IsProbabilityMeasure μ] in
/-- The integrability hypothesis `hintX` of the two-sample theorems, from joint measurability of
the selection and of the potentials and boundedness. -/
theorem integrable_incrX₂_of_bound [MeasurableSpace Θ] [IsFiniteMeasure μ]
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hθm : ∀ n m, Measurable (Function.uncurry (θhat n m)))
    (ham : Measurable (Function.uncurry a)) (ha₀m : Measurable a₀) {K : ℝ}
    (haK : ∀ θ u, |a θ u| ≤ K) (ha₀K : ∀ u, |a₀ u| ≤ K) (n m i : ℕ) :
    Integrable (fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω) (fun q => Y q ω)
      (X (n + i) ω)) μ := by
  have hx : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hy : Measurable fun ω => fun q => Y q ω := measurable_pi_iff.2 hYm
  have hz : Measurable fun ω => X (n + i) ω := hXm (n + i)
  have hu : Measurable fun ω => Function.update (fun j => X j ω) i (X (n + i) ω) :=
    (measurable_update' (a := i)).comp (hx.prodMk hz)
  have hp : ∀ {g : Ω → ℕ → 𝒳} {w : Ω → 𝒳}, Measurable g → Measurable w →
      Measurable fun ω => pdiff a a₀ (θhat n m (g ω) (fun q => Y q ω)) (w ω) := fun hg hw =>
    (ham.comp (((hθm n m).comp (hg.prodMk hy)).prodMk hw)).sub (ha₀m.comp hw)
  have hmeas : Measurable fun ω => incrX₂ a a₀ θhat n m i (fun j => X j ω) (fun q => Y q ω)
      (X (n + i) ω) :=
    (((hp hx (hXm i)).sub (hp hx hz)).pow_const 2).add
      (((hp hu hz).sub (hp hu (hXm i))).pow_const 2)
  have hpd : ∀ θ u, |pdiff a a₀ θ u| ≤ 2 * K := fun θ u => by
    simp only [pdiff]
    linarith [abs_sub (a θ u) (a₀ u), haK θ u, ha₀K u]
  have h1 : ∀ θ u v, (pdiff a a₀ θ u - pdiff a a₀ θ v) ^ 2 ≤ (4 * K) ^ 2 := fun θ u v => by
    have : |pdiff a a₀ θ u - pdiff a a₀ θ v| ≤ 4 * K := by
      linarith [abs_sub (pdiff a a₀ θ u) (pdiff a a₀ θ v), hpd θ u, hpd θ v]
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  refine integrable_of_abs_le hmeas (C := 2 * (4 * K) ^ 2) fun ω => ?_
  simp only [incrX₂, incr]
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  linarith [h1 (θhat n m (fun j => X j ω) (fun q => Y q ω)) (X i ω) (X (n + i) ω),
    h1 (θhat n m (Function.update (fun j => X j ω) i (X (n + i) ω)) (fun q => Y q ω))
      (X (n + i) ω) (X i ω)]

omit [IsProbabilityMeasure μ] in
/-- The integrability hypothesis `hintY` of the two-sample theorems (see
`integrable_incrX₂_of_bound`). -/
theorem integrable_incrY₂_of_bound [MeasurableSpace Θ] [IsFiniteMeasure μ]
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hθm : ∀ n m, Measurable (Function.uncurry (θhat n m)))
    (hcm : Measurable (Function.uncurry c)) (hc₀m : Measurable c₀) {K : ℝ}
    (hcK : ∀ θ u, |c θ u| ≤ K) (hc₀K : ∀ u, |c₀ u| ≤ K) (n m k : ℕ) :
    Integrable (fun ω => incrY₂ c c₀ θhat n m k (fun j => X j ω) (fun q => Y q ω)
      (Y (m + k) ω)) μ :=
  integrable_incrX₂_of_bound (X := Y) (Y := X) (θhat := fun m n y x => θhat n m x y) hYm hXm
    (fun m n => (hθm n m).comp measurable_swap) hcm hc₀m hcK hc₀K m n k

end AbstractStabilityY

/-! ### The two-sample statistic and its dual representation -/

section Concrete

open scoped RealInnerProductSpace BoundedContinuousFunction NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Defs

variable [MeasurableSpace E]

/-- The two-sample empirical quadratic transportation cost `W₂²(Pₙ, Qₘ)` (as a real number),
with `Pₙ` the empirical measure of `x 0, …, x (n-1)` and `Qₘ` that of `y 0, …, y (m-1)`. -/
noncomputable def twoSampleQuadCost (n m : ℕ) (x y : ℕ → E) : ℝ :=
  (quadTransportCost (empiricalMeasure fun i : Fin n => x i)
    (empiricalMeasure fun j : Fin m => y j)).toReal

variable {L : Set E} {R : ℝ≥0} {y₀ : L}

/-- The target-side potential `‖y‖² − 2 θ y` on `L` (in the paper `‖y‖² − 2ψ(y)`). -/
noncomputable def targetPot (θ : potSet L R y₀) (y : L) : ℝ := ‖(y : E)‖ ^ 2 - 2 * θ.1 y

end Defs

section Zero

variable [MeasurableSpace E]

omit [InnerProductSpace ℝ E] in
/-- The transport cost from the zero measure is `0` as a real number. -/
theorem quadTransportCost_zero_left_toReal (ν : Measure E) :
    (quadTransportCost 0 ν).toReal = 0 := by
  by_cases h : ∃ π, IsCoupling π 0 ν
  · obtain ⟨π, hπ⟩ := h
    have hπ0 : π = 0 := by
      have h1 := congrArg (fun κ : Measure E => κ Set.univ) hπ.map_fst
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        Measure.coe_zero, Pi.zero_apply] at h1
      exact Measure.measure_univ_eq_zero.1 h1
    have : quadTransportCost 0 ν = 0 := by
      refine le_antisymm ((iInf₂_le π hπ).trans ?_) bot_le
      simp [quadPlanCost, hπ0]
    rw [this, ENNReal.toReal_zero]
  · have : quadTransportCost 0 ν = ⊤ :=
      le_antisymm le_top (le_iInf₂ fun π hπ => (h ⟨π, hπ⟩).elim)
    rw [this, ENNReal.toReal_top]

omit [InnerProductSpace ℝ E] in
/-- The transport cost to the zero measure is `0` as a real number. -/
theorem quadTransportCost_zero_right_toReal (ν : Measure E) :
    (quadTransportCost ν 0).toReal = 0 := by
  by_cases h : ∃ π, IsCoupling π ν 0
  · obtain ⟨π, hπ⟩ := h
    have hπ0 : π = 0 := by
      have h1 := congrArg (fun κ : Measure E => κ Set.univ) hπ.map_snd
      simp only [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
        Measure.coe_zero, Pi.zero_apply] at h1
      exact Measure.measure_univ_eq_zero.1 h1
    have : quadTransportCost ν 0 = 0 := by
      refine le_antisymm ((iInf₂_le π hπ).trans ?_) bot_le
      simp [quadPlanCost, hπ0]
    rw [this, ENNReal.toReal_zero]
  · have : quadTransportCost ν 0 = ⊤ :=
      le_antisymm le_top (le_iInf₂ fun π hπ => (h ⟨π, hπ⟩).elim)
    rw [this, ENNReal.toReal_top]

omit [InnerProductSpace ℝ E] in
/-- With an empty sample the statistic is `0` (no coupling of a probability with the zero
measure exists, and `⊤.toReal = 0`). -/
theorem twoSampleQuadCost_of_eq_zero {n m : ℕ} (h : n = 0 ∨ m = 0) (x y : ℕ → E) :
    twoSampleQuadCost n m x y = 0 := by
  rcases h with rfl | rfl
  · simp only [twoSampleQuadCost, empiricalMeasure_zero]
    exact quadTransportCost_zero_left_toReal _
  · simp only [twoSampleQuadCost, empiricalMeasure_zero]
    exact quadTransportCost_zero_right_toReal _

end Zero

section Rep

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {L : Set E}
  [CompactSpace L] [Nonempty L] {R : ℝ≥0} {y₀ : L}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Integral against the empirical measure of set-valued observations. -/
theorem integral_empiricalMeasure_subtype {A : Set E} {f : E → ℝ} (hf : Measurable f) (n : ℕ)
    (x : ℕ → A) : ∫ z, f z ∂(empiricalMeasure fun i : Fin n => (x i : E)) =
      (n : ℝ)⁻¹ * ∑ j ∈ range n, f (x j) := by
  rw [integral_empiricalMeasure (fun i : Fin n => (x i : E)) hf,
    Fin.sum_univ_eq_sum_range (fun j => f (x j)) n]

omit [SecondCountableTopology E] in
/-- The two-sample empirical dual objective is the dual value at the pair of empirical
measures. -/
theorem dualObj₂_samplePot_eq (hL : IsClosed L) (n m : ℕ) (x y : ℕ → L)
    (θ : potSet L R y₀) :
    dualObj₂ samplePot targetPot (fun _ => 0) n m θ x y =
      secondMoments (empiricalMeasure fun i : Fin n => (x i : E))
          (empiricalMeasure fun j : Fin m => (y j : E)) -
        2 * potDualValue (empiricalMeasure fun i : Fin n => (x i : E))
          (empiricalMeasure fun j : Fin m => (y j : E)) θ.1 := by
  have hsq : Measurable fun z : E => ‖z‖ ^ 2 := (continuous_norm.pow 2).measurable
  have hext : ∑ j ∈ range m, extPot θ.1 (y j) = ∑ j ∈ range m, θ.1 (y j) :=
    Finset.sum_congr rfl fun j _ => extPot_of_mem θ.1 (y j)
  simp only [dualObj₂, samplePot, targetPot, secondMoments, potDualValue, quadDualValue]
  rw [integral_empiricalMeasure_subtype hsq, integral_empiricalMeasure_subtype hsq,
    integral_empiricalMeasure_subtype (continuous_conjPot θ.1).measurable,
    integral_empiricalMeasure_subtype (measurable_extPot hL θ.1), hext,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **The dual representation of `W₂²(Pₙ, Qₘ)`** (Kantorovich duality (2), p. 930, at the pair
of empirical measures, in the form used in the proof of Theorem 3.3, p. 943): for observations
in a compact set `L` within the closed ball of radius `R`, the two-sample cost has a two-sample
dual representation over `potSet L R y₀`, with `a = samplePot`, `c = targetPot`, `b = 0`, and
any maximizer `θhat` of the empirical dual objective. -/
theorem isDualRep₂_twoSampleQuadCost (hL : IsClosed L) (hLR : ∀ y : L, ‖(y : E)‖ ≤ R)
    {θhat : ℕ → ℕ → (ℕ → L) → (ℕ → L) → potSet L R y₀}
    (hθ : ∀ n m x y (θ : potSet L R y₀), dualObj₂ samplePot targetPot (fun _ => 0) n m θ x y ≤
      dualObj₂ samplePot targetPot (fun _ => 0) n m (θhat n m x y) x y) :
    IsDualRep₂ (fun n m (x y : ℕ → L) =>
      twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E)))
      samplePot targetPot (fun _ => 0) θhat := by
  have key : ∀ n m, 0 < n → 0 < m → ∀ x y : ℕ → L,
      (∀ θ : potSet L R y₀, dualObj₂ samplePot targetPot (fun _ => 0) n m θ x y ≤
        twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E))) ∧
      ∃ θ : potSet L R y₀, twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E)) =
        dualObj₂ samplePot targetPot (fun _ => 0) n m θ x y := by
    intro n m hn hm x y
    have := isProbabilityMeasure_empirical hn x
    have := isProbabilityMeasure_empirical hm y
    set F := (Set.finite_range fun i : Fin n => (x i : E)).toFinset with hF
    have hFc := empiricalMeasure_compl_range n x
    have hFR : ∀ z ∈ F, ‖z‖ ≤ R := by
      intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hLR (x i)
    have hQL : ∀ᵐ z ∂(empiricalMeasure fun j : Fin m => (y j : E)), z ∈ L := by
      refine ae_iff.2 (measure_mono_null (fun z hz => ?_) (empiricalMeasure_compl_range m y))
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_range,
        not_exists]
      intro j hj
      exact hz (hj ▸ (y j).2)
    obtain ⟨θ, hθm, π, hπ, hval⟩ := exists_potDuality_of_finite_support F hFc hFR hQL hL y₀
    have hPR : ∀ᵐ z ∂(empiricalMeasure fun i : Fin n => (x i : E)), ‖z‖ ≤ (R : ℝ) :=
      (ae_iff.2 hFc : ∀ᵐ z ∂_, z ∈ (F : Set E)).mono fun z hz => hFR z hz
    obtain ⟨hT, hle⟩ := quadTransportCost_toReal_eq_potDualValue hPR hQL hL hπ hval
    refine ⟨fun θ' => ?_, ⟨θ, hθm⟩, ?_⟩
    · rw [dualObj₂_samplePot_eq hL n m x y θ']
      exact hle θ'.1
    · rw [dualObj₂_samplePot_eq hL n m x y]
      exact hT
  refine ⟨fun n m hn hm θ x y => (key n m hn hm x y).1 θ, fun n m hn hm x y => ?_⟩
  obtain ⟨hle, θ, hθe⟩ := key n m hn hm x y
  exact le_antisymm (hθe.le.trans (hθ n m x y θ)) (hle _)

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace L] [Nonempty L] in
/-- `targetPot` is jointly continuous in the potential and the point. -/
theorem continuous_targetPot_uncurry :
    Continuous fun p : potSet L R y₀ × L => targetPot p.1 p.2 := by
  have h : Continuous fun p : potSet L R y₀ × L => (p.1 : L →ᵇ ℝ) p.2 :=
    continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  exact ((continuous_subtypeVal.comp continuous_snd).norm.pow 2).sub (continuous_const.mul h)

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace L] [Nonempty L] in
/-- `targetPot` is `2`-Lipschitz in the potential, uniformly in the point. -/
theorem abs_targetPot_sub_le (θ θ' : potSet L R y₀) (y : L) :
    |targetPot θ y - targetPot θ' y| ≤ 2 * dist θ θ' := by
  have h : |θ.1 y - θ'.1 y| ≤ dist θ.1 θ'.1 := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  simp only [targetPot]
  rw [show ‖(y : E)‖ ^ 2 - 2 * θ.1 y - (‖(y : E)‖ ^ 2 - 2 * θ'.1 y) =
    -2 * (θ.1 y - θ'.1 y) by ring, abs_mul, Subtype.dist_eq]
  norm_num
  linarith

omit [SecondCountableTopology E] in
/-- A jointly measurable maximizer of the two-sample empirical dual objective (the paper's
empirical optimal potential `φₙ`, proof of Theorem 3.3, p. 943, chosen measurably). -/
theorem exists_measurable_dualObj₂_argmax :
    ∃ θhat : ℕ → ℕ → (ℕ → L) → (ℕ → L) → potSet L R y₀,
      (∀ n m, Measurable (Function.uncurry (θhat n m))) ∧
      ∀ n m x y (θ : potSet L R y₀), dualObj₂ samplePot targetPot (fun _ => 0) n m θ x y ≤
        dualObj₂ samplePot targetPot (fun _ => 0) n m (θhat n m x y) x y := by
  have hc : ∀ (n m : ℕ) (p : (ℕ → L) × (ℕ → L)), Continuous fun θ : potSet L R y₀ =>
      dualObj₂ samplePot targetPot (fun _ => 0) n m θ p.1 p.2 := by
    intro n m p
    have h1 : ∀ j, Continuous fun θ : potSet L R y₀ => samplePot θ (p.1 j) := fun j =>
      (continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := L)).comp (continuous_id.prodMk (continuous_const (y := p.1 j)))
    have h2 : ∀ j, Continuous fun θ : potSet L R y₀ => targetPot θ (p.2 j) := fun j =>
      (continuous_targetPot_uncurry (L := L) (R := R) (y₀ := y₀)).comp (continuous_id.prodMk (continuous_const (y := p.2 j)))
    exact ((continuous_const.mul (continuous_finsetSum (Finset.range n) fun j _ => h1 j)).add
      (continuous_const.mul (continuous_finsetSum (Finset.range m) fun j _ => h2 j))).add continuous_const
  have hm : ∀ (n m : ℕ) (θ : potSet L R y₀), Measurable fun p : (ℕ → L) × (ℕ → L) =>
      dualObj₂ samplePot targetPot (fun _ => 0) n m θ p.1 p.2 := by
    intro n m θ
    have h1 : Measurable (samplePot θ : L → ℝ) :=
      ((continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := L)).comp ((continuous_const (y := θ)).prodMk continuous_id)).measurable
    have h2 : Measurable (targetPot θ) :=
      ((continuous_targetPot_uncurry (L := L) (R := R) (y₀ := y₀)).comp ((continuous_const (y := θ)).prodMk continuous_id)).measurable
    exact ((measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ =>
      h1.comp ((measurable_pi_apply j).comp measurable_fst))).add
      (measurable_const.mul (Finset.measurable_sum (Finset.range m) fun j _ =>
        h2.comp ((measurable_pi_apply j).comp measurable_snd)))).add measurable_const
  choose s hsm hs using fun n m => exists_measurable_forall_le_of_compactSpace (hc n m) (hm n m)
  exact ⟨fun n m x y => s n m (x, y), fun n m => hsm n m, fun n m x y θ => hs n m (x, y) θ⟩

end Rep

end Concrete

/-! ### Uniqueness of the target-side potential -/

section TargetUniqueness

open scoped RealInnerProductSpace BoundedContinuousFunction NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {L : Set E} [CompactSpace L] [Nonempty L] {P Q : Measure E} {R : ℝ≥0}
  {y₀ : L}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Subtracting a constant from a potential adds it to the conjugate. -/
theorem conjPot_sub_const (ψ : L →ᵇ ℝ) (t : ℝ) (x : E) :
    conjPot (ψ - BoundedContinuousFunction.const L t) x = conjPot ψ x + t := by
  refine le_antisymm (conjPot_le_of_forall_le fun y => ?_) ?_
  · have := conjTerm_le_conjPot ψ x y
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.const_apply',
      Pi.sub_apply]
    linarith
  · obtain ⟨y, hy⟩ := exists_conjPot_eq ψ x
    have := conjTerm_le_conjPot (ψ - BoundedContinuousFunction.const L t) x y
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.const_apply',
      Pi.sub_apply] at this
    linarith

/-- The dual value is invariant under subtracting a constant from the potential. -/
theorem potDualValue_sub_const [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R' : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R') (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) (ψ : L →ᵇ ℝ)
    (t : ℝ) : potDualValue P Q (ψ - BoundedContinuousFunction.const L t) = potDualValue P Q ψ := by
  have i1 := integrable_conjPot hPR ψ
  have e1 := integrable_extPot (Q := Q) hL ψ
  have h1 : ∫ x, conjPot (ψ - BoundedContinuousFunction.const L t) x ∂P =
      ∫ x, conjPot ψ x ∂P + t := by
    simp_rw [conjPot_sub_const]
    rw [integral_add i1 (integrable_const t)]
    simp
  have h2 : ∫ y, extPot (ψ - BoundedContinuousFunction.const L t) y ∂Q =
      ∫ y, extPot ψ y ∂Q - t := by
    rw [integral_congr_ae (g := fun y => extPot ψ y - t) (hQL.mono fun y hy => by
      simp only
      rw [show extPot (ψ - BoundedContinuousFunction.const L t) y =
          (ψ - BoundedContinuousFunction.const L t) ⟨y, hy⟩ from extPot_of_mem _ ⟨y, hy⟩,
        show extPot ψ y = ψ ⟨y, hy⟩ from extPot_of_mem _ ⟨y, hy⟩]
      simp), integral_sub e1 (integrable_const t)]
    simp
  simp only [potDualValue, quadDualValue]
  rw [h1, h2]
  ring

/-- If a minimizing potential `θ` dominates an `R`-Lipschitz `f` on `L` whose conjugate is
`P`-a.s. no larger than that of `θ`, then `f = θ` `Q`-almost everywhere (as extensions). -/
theorem ae_extPot_eq_of_le_of_isMinOn [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) {θ : L →ᵇ ℝ}
    (hmin : ∀ θ' ∈ potSet L R y₀, potDualValue P Q θ ≤ potDualValue P Q θ')
    {f : L →ᵇ ℝ} (hf : LipschitzWith R f) (hfθ : ∀ y, f y ≤ θ y)
    (hconj : ∀ᵐ x ∂P, conjPot f x ≤ conjPot θ x) :
    ∀ᵐ y ∂Q, extPot f y = extPot θ y := by
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  set f' := f - BoundedContinuousFunction.const L (f y₀) with hf'
  have hf'mem : f' ∈ potSet L R y₀ := by
    refine ⟨LipschitzWith.of_dist_le_mul fun y y' => ?_, by simp [hf']⟩
    simp only [hf', BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.const_apply',
      Pi.sub_apply, Real.dist_eq]
    rw [show f y - f y₀ - (f y' - f y₀) = f y - f y' by ring, ← Real.dist_eq]
    exact hf.dist_le_mul y y'
  have h1 := hmin f' hf'mem
  rw [hf', potDualValue_sub_const hPR' hQL hL] at h1
  have i1 := integrable_conjPot hPR' f
  have i2 := integrable_conjPot hPR' θ
  have e1 := integrable_extPot (Q := Q) hL f
  have e2 := integrable_extPot (Q := Q) hL θ
  have h2 : ∫ x, conjPot f x ∂P ≤ ∫ x, conjPot θ x ∂P := integral_mono_ae i1 i2 hconj
  have hle : ∀ y, extPot f y ≤ extPot θ y := fun y => by
    by_cases h : y ∈ L
    · rw [show extPot f y = f ⟨y, h⟩ from extPot_of_mem f ⟨y, h⟩,
        show extPot θ y = θ ⟨y, h⟩ from extPot_of_mem θ ⟨y, h⟩]
      exact hfθ _
    · simp [extPot, h]
  simp only [potDualValue, quadDualValue] at h1
  have h3 : ∫ y, (extPot θ y - extPot f y) ∂Q = 0 := by
    rw [integral_sub e2 e1]
    have := integral_mono e1 e2 hle
    linarith
  have h4 := (integral_eq_zero_iff_of_nonneg (fun y => sub_nonneg.2 (hle y)) (e2.sub e1)).1 h3
  filter_upwards [h4] with y hy
  simp only [Pi.zero_apply] at hy
  linarith

/-- Half of the uniqueness of the target potential: if `θ₁` is a minimizer and
`conjPot θ₁ = conjPot θ₂ + C` `P`-a.s., then `θ₁ ≤ θ₂ − C` `Q`-a.e. on `L`. -/
theorem ae_le_sub_of_isMinOn_of_conjPot_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) {θ₁ θ₂ : L →ᵇ ℝ}
    (h₁ : θ₁ ∈ potSet L R y₀) (h₂ : θ₂ ∈ potSet L R y₀)
    (hmin₁ : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₁ ≤ potDualValue P Q θ) {C : ℝ}
    (hC : ∀ᵐ x ∂P, conjPot θ₁ x = conjPot θ₂ x + C) :
    ∀ᵐ y ∂Q, ∀ hy : y ∈ L, θ₁ ⟨y, hy⟩ ≤ θ₂ ⟨y, hy⟩ - C := by
  set f : L →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => min (θ₁ y) (θ₂ y - C), θ₁.continuous.min (θ₂.continuous.sub continuous_const)⟩
    with hfdef
  have hf : ∀ y, f y = min (θ₁ y) (θ₂ y - C) := fun y => rfl
  have hflip : LipschitzWith R f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [hf, hf, Real.dist_eq]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [← Real.dist_eq]
      exact h₁.1.dist_le_mul y y'
    · rw [show θ₂ y - C - (θ₂ y' - C) = θ₂ y - θ₂ y' by ring, ← Real.dist_eq]
      exact h₂.1.dist_le_mul y y'
  have hconj : ∀ᵐ x ∂P, conjPot f x ≤ conjPot θ₁ x := by
    filter_upwards [hC] with x hx
    refine conjPot_le_of_forall_le fun y => ?_
    rw [hf]
    rcases min_choice (θ₁ y) (θ₂ y - C) with h | h
    · rw [h]
      exact conjTerm_le_conjPot θ₁ x y
    · rw [h]
      have := conjTerm_le_conjPot θ₂ x y
      linarith
  have hae := ae_extPot_eq_of_le_of_isMinOn hPR hQL hL hmin₁ hflip
    (fun y => by rw [hf]; exact min_le_left _ _) hconj
  filter_upwards [hae] with y hy hyL
  rw [show extPot f y = f ⟨y, hyL⟩ from extPot_of_mem f ⟨y, hyL⟩,
    show extPot θ₁ y = θ₁ ⟨y, hyL⟩ from extPot_of_mem θ₁ ⟨y, hyL⟩, hf] at hy
  exact min_eq_left_iff.1 hy

variable {μH : Measure E} [μH.IsAddHaarMeasure] {S : Set E}

/-- **Uniqueness of the target-side potential up to a constant** (the `Q`-side counterpart of
Corollary 2.2, p. 932, for the problem restricted to `potSet L R y₀`; library's own): if `P`
satisfies (3) relative to `S` and is concentrated on the interior of `S` and on the ball of
radius `R`, and `Q` is concentrated on `L`, then two minimizing potentials differ by a constant
`Q`-almost everywhere. No density of `Q` is needed: the potential of `Q` is determined by that of
`P` through conjugation. -/
theorem exists_const_ae_extPot_of_isMinOn_potSet [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : PosDensityOnConvex μH P S)
    (hPint : ∀ᵐ x ∂P, x ∈ interior S) (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L)
    (hL : IsClosed L) {θ₁ θ₂ : L →ᵇ ℝ} (h₁ : θ₁ ∈ potSet L R y₀) (h₂ : θ₂ ∈ potSet L R y₀)
    (hmin₁ : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₁ ≤ potDualValue P Q θ)
    (hmin₂ : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₂ ≤ potDualValue P Q θ) :
    ∃ C, ∀ᵐ y ∂Q, extPot θ₁ y = extPot θ₂ y - C := by
  obtain ⟨C, hC⟩ := exists_const_of_isMinOn_potSet hP hPR hL h₁ h₂ hmin₁ hmin₂
  have hC₁ : ∀ᵐ x ∂P, conjPot θ₁ x = conjPot θ₂ x + C := hPint.mono fun x hx => hC x hx
  have hC₂ : ∀ᵐ x ∂P, conjPot θ₂ x = conjPot θ₁ x + -C :=
    hPint.mono fun x hx => by rw [hC x hx]; ring
  have a1 := ae_le_sub_of_isMinOn_of_conjPot_eq hPR hQL hL h₁ h₂ hmin₁ hC₁
  have a2 := ae_le_sub_of_isMinOn_of_conjPot_eq hPR hQL hL h₂ h₁ hmin₂ hC₂
  refine ⟨C, ?_⟩
  filter_upwards [a1, a2, hQL] with y b1 b2 hy
  rw [show extPot θ₁ y = θ₁ ⟨y, hy⟩ from extPot_of_mem θ₁ ⟨y, hy⟩,
    show extPot θ₂ y = θ₂ ⟨y, hy⟩ from extPot_of_mem θ₂ ⟨y, hy⟩]
  linarith [b1 hy, b2 hy]

omit [InnerProductSpace ℝ E] [BorelSpace E] [CompactSpace L] [Nonempty L] in
/-- Two continuous functions on `L` that agree `Q`-almost everywhere on `L` agree at every point
of `L` in the support of `Q`. -/
theorem eq_of_ae_eq_of_mem_support (hQL : ∀ᵐ y ∂Q, y ∈ L) {g h : L → ℝ} (hg : Continuous g)
    (hh : Continuous h) (hae : ∀ᵐ y ∂Q, ∀ hy : y ∈ L, g ⟨y, hy⟩ = h ⟨y, hy⟩) {y : L}
    (hy : (y : E) ∈ Q.support) : g y = h y := by
  by_contra hne
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 (isOpen_ne_fun hg hh)
  have hyU : (y : E) ∈ U := by
    have : y ∈ Subtype.val ⁻¹' U := by rw [hUV]; exact hne
    exact this
  have hpos := (Measure.mem_support_iff_forall _).1 hy U (hU.mem_nhds hyU)
  refine hpos.ne' (measure_mono_null (fun z hz => ?_)
    (measure_union_null (ae_iff.1 hae) (ae_iff.1 hQL)))
  by_cases hzL : z ∈ L
  · left
    simp only [Set.mem_ofPred_eq, not_forall]
    refine ⟨hzL, ?_⟩
    have : (⟨z, hzL⟩ : L) ∈ Subtype.val ⁻¹' U := hz
    rw [hUV] at this
    exact this
  · right
    exact hzL

/-- **Identification of the target potential** (bounded supports): every minimizer `(φ₀, ψ₀)`
of the dual objective has `ψ₀ = extPot θ₀ + C` `Q`-almost everywhere, for `θ₀` minimizing over
`potSet L R y₀`; `P` satisfies (3) and is concentrated on the interior of `S`. -/
theorem exists_const_ae_of_isQuadDualMinimizer_of_potSet [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : PosDensityOnConvex μH P S)
    (hPint : ∀ᵐ x ∂P, x ∈ interior S) (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L)
    (hL : IsClosed L) {θ₀ : L →ᵇ ℝ} (h₀ : θ₀ ∈ potSet L R y₀)
    (hmin : ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₀ ≤ potDualValue P Q θ)
    {φ₀ ψ₀ : E → ℝ} (hm : IsQuadDualMinimizer P Q φ₀ ψ₀) :
    ∃ C, ∀ᵐ y ∂Q, ψ₀ y = extPot θ₀ y + C := by
  obtain ⟨θ, hθ, c, hφ, hψ, hle⟩ := exists_mem_potSet_quadDualValue_le hPR hQL hL y₀ hm.1
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  have hfeas := isQuadDualFeasible_pot hPR' hQL hL
  have hge : quadDualValue P Q φ₀ ψ₀ ≤ potDualValue P Q θ := hm.2 _ _ (hfeas θ)
  have hminθ : ∀ θ₂ ∈ potSet L R y₀, potDualValue P Q θ ≤ potDualValue P Q θ₂ :=
    fun θ₂ _ => hle.trans (hm.2 _ _ (hfeas θ₂))
  obtain ⟨C₁, hC₁⟩ :=
    exists_const_ae_extPot_of_isMinOn_potSet hP hPint hPR hQL hL hθ h₀ hminθ hmin
  set u : E → ℝ := fun x => φ₀ x + c - conjPot θ x with hudef
  have hu0 : ∀ᵐ x ∂P, 0 ≤ u x := hφ.mono fun x hx => by simp only [hudef]; linarith
  have hv0 : ∀ᵐ y ∂Q, 0 ≤ ψ₀ y - c - extPot θ y := hψ.mono fun y hy => by linarith
  have iφ := hm.1.integrable_left
  have iψ := hm.1.integrable_right
  have i1 := integrable_conjPot hPR' θ
  have i2 := integrable_extPot (Q := Q) hL θ
  have hvi : Integrable (fun y => ψ₀ y - c - extPot θ y) Q :=
    (iψ.sub (integrable_const c)).sub i2
  have hsum : ∫ x, u x ∂P + ∫ y, (ψ₀ y - c - extPot θ y) ∂Q =
      quadDualValue P Q φ₀ ψ₀ - potDualValue P Q θ := by
    have k1 : ∫ x, (φ₀ x + c - conjPot θ x) ∂P = ∫ x, (φ₀ x + c) ∂P - ∫ x, conjPot θ x ∂P :=
      integral_sub (iφ.add (integrable_const c)) i1
    have k2 : ∫ x, (φ₀ x + c) ∂P = ∫ x, φ₀ x ∂P + c := by
      rw [integral_add iφ (integrable_const c)]
      simp
    have k3 : ∫ y, (ψ₀ y - c - extPot θ y) ∂Q = ∫ y, (ψ₀ y - c) ∂Q - ∫ y, extPot θ y ∂Q :=
      integral_sub (iψ.sub (integrable_const c)) i2
    have k4 : ∫ y, (ψ₀ y - c) ∂Q = ∫ y, ψ₀ y ∂Q - c := by
      rw [integral_sub iψ (integrable_const c)]
      simp
    simp only [hudef, potDualValue, quadDualValue]
    rw [k1, k2, k3, k4]
    ring
  have hu1 : 0 ≤ ∫ x, u x ∂P := integral_nonneg_of_ae hu0
  have hv1 : 0 ≤ ∫ y, (ψ₀ y - c - extPot θ y) ∂Q := integral_nonneg_of_ae hv0
  have hv2 : ∫ y, (ψ₀ y - c - extPot θ y) ∂Q = 0 := by linarith
  have hve : ∀ᵐ y ∂Q, ψ₀ y - c - extPot θ y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hv0 hvi).1 hv2
  refine ⟨c - C₁, ?_⟩
  filter_upwards [hve, hC₁] with y h1 h2
  linarith

end TargetUniqueness

/-! ### The hypotheses of the abstract two-sample theorems for `W₂²(Pₙ, Qₘ)` -/

section Hyps

open scoped RealInnerProductSpace BoundedContinuousFunction NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {L : Set E} [CompactSpace L] [Nonempty L] {R : ℝ≥0}
  {y₀ : L} {μH : Measure E} [μH.IsAddHaarMeasure] {S : Set E} {P Q : Measure E} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → L}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [CompactSpace L] [Nonempty L] in
/-- Transfer of a `Q`-a.e. statement on `L` to an `L`-valued variable with law `Q`. -/
theorem ae_of_ae_mem_of_map_eq {Z : Ω → L} (hZ : Measurable Z)
    (hlaw : μ.map (fun ω => (Z ω : E)) = Q) {p : L → Prop}
    (h : ∀ᵐ y ∂Q, ∀ hy : y ∈ L, p ⟨y, hy⟩) : ∀ᵐ ω ∂μ, p (Z ω) := by
  rw [← hlaw] at h
  filter_upwards [ae_of_ae_map (measurable_subtypeVal.comp hZ).aemeasurable h] with ω hω
  exact hω (Z ω).2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [CompactSpace L] [Nonempty L] in
/-- A property holding for every value of a variable holds a.e. under its law. -/
theorem ae_mem_of_map_eq {Z : Ω → L} (hZ : Measurable Z)
    (hlaw : μ.map (fun ω => (Z ω : E)) = Q) {s : Set E} (hs : MeasurableSet s)
    (h : ∀ ω, (Z ω : E) ∈ s) : ∀ᵐ y ∂Q, y ∈ s := by
  rw [← hlaw]
  exact (ae_map_iff (measurable_subtypeVal.comp hZ).aemeasurable hs).2
    (Eventually.of_forall h)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  [CompactSpace L] [Nonempty L] in
/-- Every member of an identically distributed sequence has the law of the first. -/
theorem map_eq_of_identDistrib {Z : ℕ → Ω → L} (hZm : ∀ k, Measurable (Z k))
    (hZid : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hlaw : μ.map (fun ω => (Z 0 ω : E)) = Q)
    (k : ℕ) : μ.map (fun ω => (Z k ω : E)) = Q := by
  have e : ∀ j, (fun ω => (Z j ω : E)) = Subtype.val ∘ Z j := fun j => rfl
  rw [e, ← Measure.map_map measurable_subtypeVal (hZm k), (hZid k).map_eq,
    Measure.map_map measurable_subtypeVal (hZm 0), ← e, hlaw]

/-- **All hypotheses of the abstract two-sample Theorems 3.3 and 4.1 for `W₂²(Pₙ, Qₘ)`**: for
`P` satisfying (3) relative to `S`, both samples i.i.d. with values in a compact `L` within the
closed ball of radius `R`, the first in the interior of `S` with law `P`, the second in the
support of `Q` with law `Q`, there are a jointly measurable optimal selection `θhat`, a
population minimizer `θ₀` and constants such that every hypothesis of
`tendstoInDistribution_two_sample` holds with `a₀ = samplePot θ₀` and `c₀ = targetPot θ₀`, the
stability conditions included, and `a₀`, `c₀` differ by constants from `‖x‖² − 2φ₀(x)` on the
interior of `S` and from `‖y‖² − 2ψ₀(y)` `Q`-almost everywhere, for every optimal pair
`(φ₀, ψ₀)` with `φ₀` convex on the interior of `S`. -/
theorem twoSampleQuadCost_hyps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S) (hLR : ∀ y : L, ‖(y : E)‖ ≤ R)
    (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k)) (hX : iIndepFun X μ)
    (hY : iIndepFun Y μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hlawX : μ.map (fun ω => (X 0 ω : E)) = P) (hlawY : μ.map (fun ω => (Y 0 ω : E)) = Q)
    (hXS : ∀ j ω, (X j ω : E) ∈ interior S) (hYQ : ∀ k ω, (Y k ω : E) ∈ Q.support) :
    ∃ (θhat : ℕ → ℕ → (ℕ → L) → (ℕ → L) → potSet L R y₀) (θ₀ : potSet L R y₀) (C K : ℝ),
      IsDualRep₂ (fun n m (x y : ℕ → L) =>
        twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E)))
        samplePot targetPot (fun _ => 0) θhat ∧
      (∀ n m, Measurable (Function.uncurry fun (x y : ℕ → L) =>
        twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E)))) ∧
      (∀ n m (x y : ℕ → L),
        |twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E))| ≤ C) ∧
      (∀ n m (x x' y y' : ℕ → L), (∀ j < n, x j = x' j) → (∀ k < m, y k = y' k) →
        twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E)) =
          twoSampleQuadCost n m (fun j => (x' j : E)) (fun k => (y' k : E))) ∧
      Measurable (samplePot θ₀ : L → ℝ) ∧ (∀ u : L, |samplePot θ₀ u| ≤ K) ∧
      Measurable (targetPot θ₀) ∧ (∀ u : L, |targetPot θ₀ u| ≤ K) ∧
      (∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ samplePot (samplePot θ₀) θhat n m i
        (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω)) μ) ∧
      (∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ targetPot (targetPot θ₀) θhat n m k
        (fun j => X j ω) (fun q => Y q ω) (Y (m + k) ω)) μ) ∧
      (∀ n m : ℕ → ℕ, Tendsto n atTop atTop → Tendsto m atTop atTop →
        Tendsto (fun k => ((n k : ℝ))⁻¹ * ∑ i ∈ range (n k), ∫ ω, incrX₂ samplePot
          (samplePot θ₀) θhat (n k) (m k) i (fun j => X j ω) (fun q => Y q ω)
          (X (n k + i) ω) ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun k => ((m k : ℝ))⁻¹ * ∑ i ∈ range (m k), ∫ ω, incrY₂ targetPot
          (targetPot θ₀) θhat (n k) (m k) i (fun j => X j ω) (fun q => Y q ω)
          (Y (m k + i) ω) ∂μ) atTop (𝓝 0)) ∧
      (∀ φ₀ ψ₀ : E → ℝ, IsQuadDualMinimizer P Q φ₀ ψ₀ → ConvexOn ℝ (interior S) φ₀ →
        (∃ c, ∀ u : L, (u : E) ∈ interior S →
          samplePot θ₀ u = ‖(u : E)‖ ^ 2 - 2 * φ₀ u + c) ∧
        ∃ c', ∀ᵐ y ∂Q, ∀ hy : y ∈ L, targetPot θ₀ ⟨y, hy⟩ = ‖y‖ ^ 2 - 2 * ψ₀ y + c') := by
  have hL : IsClosed L := (isCompact_iff_compactSpace.2 ‹_›).isClosed
  have hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R := ae_mem_of_map_eq (s := {x : E | ‖x‖ ≤ R}) (hXm 0) hlawX
    (measurableSet_le continuous_norm.measurable measurable_const) fun ω => hLR _
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  have hPint : ∀ᵐ x ∂P, x ∈ interior S :=
    ae_mem_of_map_eq (hXm 0) hlawX isOpen_interior.measurableSet fun ω => hXS 0 ω
  have hQL : ∀ᵐ y ∂Q, y ∈ L := ae_mem_of_map_eq (hYm 0) hlawY hL.measurableSet fun ω => (Y 0 ω).2
  set D := Metric.diam L with hD
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hθnorm : ∀ θ : potSet L R y₀, ‖θ.1‖ ≤ R * D := fun θ => norm_le_of_mem_potSet θ.2
  set K : ℝ := (R : ℝ) ^ 2 + 2 * (R * R + R * D) with hK
  have hK0 : 0 ≤ K := by positivity
  have haK : ∀ (θ : potSet L R y₀) (y : L), |samplePot θ y| ≤ K := by
    intro θ y
    have h1 := abs_conjPot_le hLR θ.1 y
    have hy := hLR y
    have h2 : ‖(y : E)‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h3 : (R : ℝ) * ‖(y : E)‖ ≤ R * R := mul_le_mul_of_nonneg_left hy R.2
    have h4 := hθnorm θ
    simp only [samplePot]
    calc |‖(y : E)‖ ^ 2 - 2 * conjPot θ.1 y| ≤ |‖(y : E)‖ ^ 2| + |2 * conjPot θ.1 y| :=
          abs_sub _ _
      _ = ‖(y : E)‖ ^ 2 + 2 * |conjPot θ.1 y| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ K := by rw [hK]; linarith
  have hcK : ∀ (θ : potSet L R y₀) (y : L), |targetPot θ y| ≤ K := by
    intro θ y
    have hy := hLR y
    have h2 : ‖(y : E)‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h4 : |θ.1 y| ≤ R * D := by
      rw [← Real.norm_eq_abs]
      exact (θ.1.norm_coe_le_norm y).trans (hθnorm θ)
    have hRR : 0 ≤ (R : ℝ) * R := mul_nonneg R.2 R.2
    simp only [targetPot]
    calc |‖(y : E)‖ ^ 2 - 2 * θ.1 y| ≤ |‖(y : E)‖ ^ 2| + |2 * θ.1 y| := abs_sub _ _
      _ = ‖(y : E)‖ ^ 2 + 2 * |θ.1 y| := by rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ K := by rw [hK]; linarith
  obtain ⟨θhat, hθm, hθ⟩ := exists_measurable_dualObj₂_argmax (L := L) (R := R) (y₀ := y₀)
  have hrep := isDualRep₂_twoSampleQuadCost hL hLR hθ
  obtain ⟨θ₀', h₀', hmin₀⟩ := exists_isMinOn_potDualValue (Q := Q) hPR hL y₀
  set θ₀ : potSet L R y₀ := ⟨θ₀', h₀'⟩ with hθ₀
  have hX0m : Measurable fun ω => (X 0 ω : E) := measurable_subtypeVal.comp (hXm 0)
  have hY0m : Measurable fun ω => (Y 0 ω : E) := measurable_subtypeVal.comp (hYm 0)
  have hDeq : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ =
      secondMoments P Q - 2 * potDualValue P Q θ.1 := by
    intro θ
    have hg : Continuous fun x : E => ‖x‖ ^ 2 - 2 * conjPot θ.1 x :=
      (continuous_norm.pow 2).sub (continuous_const.mul (continuous_conjPot θ.1))
    have hgm : Measurable fun y : E => ‖y‖ ^ 2 - 2 * extPot θ.1 y :=
      (continuous_norm.pow 2).measurable.sub (measurable_const.mul (measurable_extPot hL θ.1))
    have e1 : ∫ ω, samplePot θ (X 0 ω) ∂μ = ∫ x, (‖x‖ ^ 2 - 2 * conjPot θ.1 x) ∂P := by
      rw [← hlawX, integral_map hX0m.aemeasurable hg.aestronglyMeasurable]
      rfl
    have e2 : ∫ ω, targetPot θ (Y 0 ω) ∂μ = ∫ y, (‖y‖ ^ 2 - 2 * extPot θ.1 y) ∂Q := by
      rw [← hlawY, integral_map hY0m.aemeasurable hgm.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [targetPot]
      rw [extPot_of_mem]
    have i1 := integrable_norm_sq_of_ae_le hPR'
    have i2 := integrable_conjPot hPR' θ.1
    have hQρ : ∀ᵐ y ∂Q, ‖y‖ ≤ (R : ℝ) := hQL.mono fun y hy => hLR ⟨y, hy⟩
    have j1 := integrable_norm_sq_of_ae_le hQρ
    have j2 := integrable_extPot (Q := Q) hL θ.1
    rw [e1, e2, integral_sub i1 (i2.const_mul 2), integral_sub j1 (j2.const_mul 2),
      integral_const_mul, integral_const_mul]
    simp only [secondMoments, potDualValue, quadDualValue]
    ring
  have hajc := continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := L)
  have hajm : Measurable (Function.uncurry (samplePot : potSet L R y₀ → L → ℝ)) :=
    hajc.measurable
  have hcjc := continuous_targetPot_uncurry (L := L) (R := R) (y₀ := y₀)
  have hcjm : Measurable (Function.uncurry (targetPot : potSet L R y₀ → L → ℝ)) :=
    hcjc.measurable
  have ham : ∀ θ : potSet L R y₀, Measurable (samplePot θ : L → ℝ) := fun θ =>
    (hajc.comp (continuous_const.prodMk continuous_id)).measurable
  have hcm : ∀ θ : potSet L R y₀, Measurable (targetPot θ) := fun θ =>
    (hcjc.comp (continuous_const.prodMk continuous_id)).measurable
  have hacont : ∀ θ : potSet L R y₀, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u : L,
      |samplePot θ' u - samplePot θ u| ≤ ε := fun θ ε hε =>
    Metric.eventually_nhds_iff.2 ⟨ε / 2, by positivity, fun θ' hθ' u => by
      have := abs_samplePot_sub_le θ' θ u
      linarith [hθ'.le]⟩
  have hccont : ∀ θ : potSet L R y₀, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ u : L,
      |targetPot θ' u - targetPot θ u| ≤ ε := fun θ ε hε =>
    Metric.eventually_nhds_iff.2 ⟨ε / 2, by positivity, fun θ' hθ' u => by
      have := abs_targetPot_sub_le θ' θ u
      linarith [hθ'.le]⟩
  have hmax : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ + ∫ ω, targetPot θ (Y 0 ω) ∂μ +
      (fun _ => (0 : ℝ)) θ ≤ ∫ ω, samplePot θ₀ (X 0 ω) ∂μ + ∫ ω, targetPot θ₀ (Y 0 ω) ∂μ +
      (fun _ => (0 : ℝ)) θ₀ := fun θ => by
    rw [hDeq, hDeq]
    linarith [hmin₀ θ.1 θ.2]
  have hminof : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ = ∫ ω, samplePot θ₀ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ₀ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ₀ →
      ∀ θ' ∈ potSet L R y₀, potDualValue P Q θ.1 ≤ potDualValue P Q θ' := by
    intro θ hθeq θ' h
    rw [hDeq, hDeq] at hθeq
    have hJ : potDualValue P Q θ.1 = potDualValue P Q θ₀' := by linarith
    exact hJ ▸ hmin₀ θ' h
  have huniqX : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ = ∫ ω, samplePot θ₀ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ₀ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ₀ →
      ∀ u ∈ {u : L | (u : E) ∈ interior S}, ∀ v ∈ {u : L | (u : E) ∈ interior S},
        pdiff samplePot (samplePot θ₀) θ u = pdiff samplePot (samplePot θ₀) θ v := by
    intro θ hθeq u hu v hv
    obtain ⟨C, hC⟩ := exists_const_of_isMinOn_potSet hP hPR hL θ.2 h₀' (hminof θ hθeq) hmin₀
    simp only [pdiff, samplePot, hθ₀]
    rw [hC u hu, hC v hv]
    ring
  have huniqY : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ = ∫ ω, samplePot θ₀ (X 0 ω) ∂μ +
      ∫ ω, targetPot θ₀ (Y 0 ω) ∂μ + (fun _ => (0 : ℝ)) θ₀ →
      ∀ u ∈ {u : L | (u : E) ∈ Q.support}, ∀ v ∈ {u : L | (u : E) ∈ Q.support},
        pdiff targetPot (targetPot θ₀) θ u = pdiff targetPot (targetPot θ₀) θ v := by
    intro θ hθeq u hu v hv
    obtain ⟨C, hC⟩ := exists_const_ae_extPot_of_isMinOn_potSet hP hPint hPR hQL hL θ.2 h₀'
      (hminof θ hθeq) hmin₀
    have hae : ∀ᵐ y ∂Q, ∀ hy : y ∈ L, θ.1 ⟨y, hy⟩ = θ₀' ⟨y, hy⟩ - C := by
      filter_upwards [hC] with y hy hyL
      rwa [show extPot θ.1 y = θ.1 ⟨y, hyL⟩ from extPot_of_mem _ ⟨y, hyL⟩,
        show extPot θ₀' y = θ₀' ⟨y, hyL⟩ from extPot_of_mem _ ⟨y, hyL⟩] at hy
    have key : ∀ w : L, (w : E) ∈ Q.support → θ.1 w = θ₀' w - C := fun w hw =>
      eq_of_ae_eq_of_mem_support (g := fun w => θ.1 w) (h := fun w => θ₀' w - C) hQL
        θ.1.continuous (θ₀'.continuous.sub continuous_const) hae hw
    simp only [pdiff, targetPot, hθ₀]
    rw [key u hu, key v hv]
    ring
  have hTzero : ∀ n m, (n = 0 ∨ m = 0) → (fun (x y : ℕ → L) =>
      twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E))) = fun _ _ => 0 :=
    fun n m h => funext fun x => funext fun y => twoSampleQuadCost_of_eq_zero h _ _
  have hintX : ∀ n m, 0 < m → ∀ i < n, Integrable (fun ω => incrX₂ samplePot (samplePot θ₀)
      θhat n m i (fun j => X j ω) (fun q => Y q ω) (X (n + i) ω)) μ := fun n m _ i _ =>
    integrable_incrX₂_of_bound hXm hYm hθm hajm (ham θ₀) haK (haK θ₀) n m i
  have hintY : ∀ n m, 0 < n → ∀ k < m, Integrable (fun ω => incrY₂ targetPot (targetPot θ₀)
      θhat n m k (fun j => X j ω) (fun q => Y q ω) (Y (m + k) ω)) μ := fun n m _ k _ =>
    integrable_incrY₂_of_bound hXm hYm hθm hcjm (hcm θ₀) hcK (hcK θ₀) n m k
  refine ⟨θhat, θ₀, 2 * K, K, hrep, fun n m => ?_, fun n m x y => ?_,
    fun n m x x' y y' hx hy => ?_, ham θ₀, haK θ₀, hcm θ₀, hcK θ₀, hintX, hintY,
    fun n m hn hm => ⟨?_, ?_⟩, fun φ₀ ψ₀ hm hc => ⟨?_, ?_⟩⟩
  · by_cases h : n = 0 ∨ m = 0
    · rw [hTzero n m h]
      exact measurable_const
    · obtain ⟨h1, h2⟩ := not_or.1 h
      have hn := Nat.pos_of_ne_zero h1
      have hm := Nat.pos_of_ne_zero h2
      have e : (Function.uncurry fun (x y : ℕ → L) =>
          twoSampleQuadCost n m (fun j => (x j : E)) (fun k => (y k : E))) =
          fun p => dualObj₂ samplePot targetPot (fun _ => 0) n m (θhat n m p.1 p.2) p.1 p.2 :=
        funext fun p => hrep.eq n m hn hm p.1 p.2
      rw [e]
      exact ((measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        hajm.comp ((hθm n m).prodMk ((measurable_pi_apply j).comp measurable_fst)))).add
        (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          hcjm.comp ((hθm n m).prodMk ((measurable_pi_apply j).comp measurable_snd))))).add
        measurable_const
  · by_cases h : n = 0 ∨ m = 0
    · rw [twoSampleQuadCost_of_eq_zero h]
      simp only [abs_zero]
      positivity
    · obtain ⟨h1, h2⟩ := not_or.1 h
      have hn := Nat.pos_of_ne_zero h1
      have hm := Nat.pos_of_ne_zero h2
      have e := hrep.eq n m hn hm x y
      rw [e]
      simp only [dualObj₂, add_zero]
      have h1 := abs_inv_mul_sum_le (fun u => haK (θhat n m x y) u) n x
      have h2 := abs_inv_mul_sum_le (fun u => hcK (θhat n m x y) u) m y
      exact (abs_add_le _ _).trans (by linarith)
  · simp only [twoSampleQuadCost]
    have e1 : (fun i : Fin n => ((x i : L) : E)) = fun i : Fin n => ((x' i : L) : E) :=
      funext fun i => by rw [hx i i.2]
    have e2 : (fun i : Fin m => ((y i : L) : E)) = fun i : Fin m => ((y' i : L) : E) :=
      funext fun i => by rw [hy i i.2]
    rw [e1, e2]
  · exact tendsto_avg_integral_incrX₂_of_compact hXm hYm hX hY hXid hYid hrep ham hcm haK hcK
      (haK θ₀) hacont hccont upperSemicontinuous_const hmax (AX := {u : L | (u : E) ∈ interior S})
      (fun j ω => hXS j ω) huniqX hintX hn hm
  · exact tendsto_avg_integral_incrY₂_of_compact hXm hYm hX hY hXid hYid hrep ham hcm haK hcK
      (hcK θ₀) hacont hccont upperSemicontinuous_const hmax (AY := {u : L | (u : E) ∈ Q.support})
      (fun k ω => hYQ k ω) huniqY hintY hn hm
  · obtain ⟨C, hC⟩ := exists_const_of_isQuadDualMinimizer_of_potSet hP hPR hQL hL h₀' hmin₀
      hm hc
    refine ⟨2 * C, fun u hu => ?_⟩
    simp only [samplePot, hθ₀]
    rw [hC u hu]
    ring
  · obtain ⟨C, hC⟩ := exists_const_ae_of_isQuadDualMinimizer_of_potSet hP hPint hPR hQL hL h₀'
      hmin₀ hm
    refine ⟨2 * C, ?_⟩
    filter_upwards [hC] with y hy hyL
    simp only [targetPot, hθ₀]
    rw [hy, show extPot θ₀' y = θ₀' ⟨y, hyL⟩ from extPot_of_mem _ ⟨y, hyL⟩]
    ring

end Hyps

/-! ### Theorems 3.3 and 4.1 for `W₂²(Pₙ, Qₘ)` -/

section Main

open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μH : Measure E} [μH.IsAddHaarMeasure] {S : Set E}
  {P Q : Measure E} {L : Set E} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : ℕ → Ω → L}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
/-- Variance is unchanged by an a.e. additive constant. -/
theorem variance_eq_of_ae_eq_add_const [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Measurable f) {c : ℝ} (h : ∀ᵐ ω ∂μ, f ω = g ω + c) : Var[f; μ] = Var[g; μ] := by
  have hg : g =ᵐ[μ] fun ω => f ω + -c := h.mono fun ω hω => by
    show g ω = f ω + -c
    rw [hω]; ring
  rw [variance_congr hg, variance_add_const hf.aestronglyMeasurable]

/-- **Theorem 4.1** (p. 944), **two-sample CLT for the empirical quadratic transportation cost**,
for bounded supports. Let `P` satisfy (3) relative to a convex set `S` (`PosDensityOnConvex`
with respect to an additive Haar measure `μH`), let `Q` be any probability, and let
`X₀, X₁, …` (law `P`) and `Y₀, Y₁, …` (law `Q`) be i.i.d. sequences, jointly independent, with
values in a common compact set `L`, the `Xⱼ` in the interior of `S` and the `Yₖ` in the support
of `Q`. Let `n_k, m_k → ∞` with `n_k/(n_k + m_k) → ρ`. For every optimal pair `(φ₀, ψ₀)` of the
dual problem (1) (p. 930) with `φ₀` convex on the interior of `S`,
`√(nm/(n+m)) (W₂²(Pₙ, Qₘ) − E W₂²(Pₙ, Qₘ)) ⇝ N(0, (1 − ρ)σ²(P, Q) + ρσ²(Q, P))`, with
`σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))` and `σ²(Q, P) = Var(‖Y₀‖² − 2ψ₀(Y₀))`. Such a pair exists
(`exists_isQuadDualMinimizer_convexOn`). Compared with the paper: bounded supports in place of
moments of order `4 + δ`; `Q` need not satisfy (3) (its potential is determined by that of `P`
on the support of `Q`); `ρ ∈ [0, 1]` instead of `λ ∈ (0, 1)`. -/
theorem tendstoInDistribution_sqrt_mul_twoSampleQuadCost_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hLc : IsCompact L) (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hlawX : μ.map (fun ω => (X 0 ω : E)) = P) (hlawY : μ.map (fun ω => (Y 0 ω : E)) = Q)
    (hXS : ∀ j ω, (X j ω : E) ∈ interior S) (hYQ : ∀ k ω, (Y k ω : E) ∈ Q.support)
    {φ₀ ψ₀ : E → ℝ} (hmin : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀)
    {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ((1 - ρ) *
      Var[fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
      ρ * Var[fun ω => ‖(Y 0 ω : E)‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun k ω => Real.sqrt ((n k : ℝ) * m k / (n k + m k)) *
      (twoSampleQuadCost (n k) (m k) (fun j => (X j ω : E)) (fun l => (Y l ω : E)) -
        ∫ ω', twoSampleQuadCost (n k) (m k) (fun j => (X j ω' : E)) (fun l => (Y l ω' : E))
          ∂μ)) atTop Z (fun _ => μ) P' := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty L := ⟨X 0 ω₁⟩
  obtain ⟨R, hR⟩ := exists_nnreal_norm_le hLc.isBounded
  have hLR : ∀ y : L, ‖(y : E)‖ ≤ R := fun y => hR y y.2
  have hX : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hY : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ha₀K, hc₀m, hc₀K, hintX, hintY, hstab,
    hid⟩ := twoSampleQuadCost_hyps (y₀ := X 0 ω₁) (R := R) hP hLR hXm hYm hX hY hXid hYid
      hlawX hlawY hXS hYQ
  obtain ⟨⟨c, hcφ⟩, c', hcψ⟩ := hid φ₀ ψ₀ hmin hc
  obtain ⟨hsX, hsY⟩ := hstab n m hn hm
  have hvX := variance_eq_of_eq_add_const (μ := μ) (ha₀m.comp (hXm 0))
    (g := fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω)) fun ω => hcφ (X 0 ω) (hXS 0 ω)
  have hvY := variance_eq_of_ae_eq_add_const (μ := μ) (hc₀m.comp (hYm 0))
    (g := fun ω => ‖(Y 0 ω : E)‖ ^ 2 - 2 * ψ₀ (Y 0 ω))
    (c := c') (ae_of_ae_mem_of_map_eq (hYm 0) hlawY
      (p := fun u : L => targetPot θ₀ u = ‖(u : E)‖ ^ 2 - 2 * ψ₀ u + c') hcψ)
  rw [← hvX, ← hvY] at hZ
  exact tendstoInDistribution_two_sample hXm hYm hXY hXid hYid hrep hTm hTC hTd ha₀m ha₀K hc₀m
    hc₀K hintX hintY hn hm hρ hsX hsY hZ

/-- **Theorem 4.1** (p. 944), **two-sample variance limit**, for bounded supports (setting of
`tendstoInDistribution_sqrt_mul_twoSampleQuadCost_sub`):
`nm/(n+m) Var W₂²(Pₙ, Qₘ) → (1 − ρ)σ²(P, Q) + ρσ²(Q, P)`. -/
theorem tendsto_mul_variance_twoSampleQuadCost [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hLc : IsCompact L) (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hlawX : μ.map (fun ω => (X 0 ω : E)) = P) (hlawY : μ.map (fun ω => (Y 0 ω : E)) = Q)
    (hXS : ∀ j ω, (X j ω : E) ∈ interior S) (hYQ : ∀ k ω, (Y k ω : E) ∈ Q.support)
    {φ₀ ψ₀ : E → ℝ} (hmin : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀)
    {n m : ℕ → ℕ} {ρ : ℝ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hρ : Tendsto (fun k => (n k : ℝ) / (n k + m k)) atTop (𝓝 ρ)) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => twoSampleQuadCost (n k) (m k) (fun j => (X j ω : E))
        (fun l => (Y l ω : E)); μ]) atTop
      (𝓝 ((1 - ρ) * Var[fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω); μ] +
        ρ * Var[fun ω => ‖(Y 0 ω : E)‖ ^ 2 - 2 * ψ₀ (Y 0 ω); μ])) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty L := ⟨X 0 ω₁⟩
  obtain ⟨R, hR⟩ := exists_nnreal_norm_le hLc.isBounded
  have hLR : ∀ y : L, ‖(y : E)‖ ≤ R := fun y => hR y y.2
  have hX : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hY : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ha₀K, hc₀m, hc₀K, hintX, hintY, hstab,
    hid⟩ := twoSampleQuadCost_hyps (y₀ := X 0 ω₁) (R := R) hP hLR hXm hYm hX hY hXid hYid
      hlawX hlawY hXS hYQ
  obtain ⟨⟨c, hcφ⟩, c', hcψ⟩ := hid φ₀ ψ₀ hmin hc
  obtain ⟨hsX, hsY⟩ := hstab n m hn hm
  have hvX := variance_eq_of_eq_add_const (μ := μ) (ha₀m.comp (hXm 0))
    (g := fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω)) fun ω => hcφ (X 0 ω) (hXS 0 ω)
  have hvY := variance_eq_of_ae_eq_add_const (μ := μ) (hc₀m.comp (hYm 0))
    (g := fun ω => ‖(Y 0 ω : E)‖ ^ 2 - 2 * ψ₀ (Y 0 ω))
    (c := c') (ae_of_ae_mem_of_map_eq (hYm 0) hlawY
      (p := fun u : L => targetPot θ₀ u = ‖(u : E)‖ ^ 2 - 2 * ψ₀ u + c') hcψ)
  rw [← hvX, ← hvY]
  exact tendsto_mul_variance₂ hXm hYm hXY hXid hYid hrep hTm hTC hTd ha₀m ha₀K hc₀m hc₀K hintX
    hintY hn hm hρ hsX hsY

/-- **Theorem 3.3** (p. 942), **second claim**, for bounded supports (setting of
`tendstoInDistribution_sqrt_mul_twoSampleQuadCost_sub`, without the ratio condition): the
remainder `Rₙ,ₘ = W₂²(Pₙ, Qₘ) − n⁻¹ ∑_{j<n} (‖Xⱼ‖² − 2φ₀(Xⱼ)) − m⁻¹ ∑_{l<m} (‖Yₗ‖² − 2ψ₀(Yₗ))`
satisfies `nm/(n+m) Var Rₙ,ₘ → 0` along any `n_k, m_k → ∞`. The paper assumes in addition
`n/(n+m) → λ ∈ (0, 1)`, which is not needed. -/
theorem tendsto_mul_variance_remainder_twoSampleQuadCost [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hLc : IsCompact L) (hXm : ∀ j, Measurable (X j)) (hYm : ∀ k, Measurable (Y k))
    (hXY : iIndepFun (Sum.elim X Y) μ) (hXid : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hYid : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hlawX : μ.map (fun ω => (X 0 ω : E)) = P) (hlawY : μ.map (fun ω => (Y 0 ω : E)) = Q)
    (hXS : ∀ j ω, (X j ω : E) ∈ interior S) (hYQ : ∀ k ω, (Y k ω : E) ∈ Q.support)
    {φ₀ ψ₀ : E → ℝ} (hmin : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀)
    {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (n k : ℝ) * m k / (n k + m k) *
      Var[fun ω => twoSampleQuadCost (n k) (m k) (fun j => (X j ω : E)) (fun l => (Y l ω : E)) -
        (n k : ℝ)⁻¹ * ∑ j ∈ range (n k), (‖(X j ω : E)‖ ^ 2 - 2 * φ₀ (X j ω)) -
        (m k : ℝ)⁻¹ * ∑ l ∈ range (m k), (‖(Y l ω : E)‖ ^ 2 - 2 * ψ₀ (Y l ω)); μ])
      atTop (𝓝 0) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  obtain ⟨ω₁⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty L := ⟨X 0 ω₁⟩
  obtain ⟨R, hR⟩ := exists_nnreal_norm_le hLc.isBounded
  have hLR : ∀ y : L, ‖(y : E)‖ ≤ R := fun y => hR y y.2
  have hX : iIndepFun X μ := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hY : iIndepFun Y μ := hXY.precomp (g := Sum.inr) Sum.inr_injective
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ha₀K, hc₀m, hc₀K, hintX, hintY, hstab,
    hid⟩ := twoSampleQuadCost_hyps (y₀ := X 0 ω₁) (R := R) hP hLR hXm hYm hX hY hXid hYid
      hlawX hlawY hXS hYQ
  obtain ⟨⟨c, hcφ⟩, c', hcψ⟩ := hid φ₀ ψ₀ hmin hc
  obtain ⟨hsX, hsY⟩ := hstab n m hn hm
  have hpos : ∀ᶠ k in atTop, 0 < n k ∧ 0 < m k :=
    (hn.eventually_gt_atTop 0).and (hm.eventually_gt_atTop 0)
  have h := tendsto_mul_variance_remainder₂ hXm hYm hXY hrep hTm hTC hTd ha₀m ha₀K hc₀m hc₀K
    hintX hintY hpos hsX hsY
  have hYall : ∀ᵐ ω ∂μ, ∀ l, targetPot θ₀ (Y l ω) =
      ‖(Y l ω : E)‖ ^ 2 - 2 * ψ₀ (Y l ω) + c' :=
    ae_all_iff.2 fun l => ae_of_ae_mem_of_map_eq (hYm l)
      (map_eq_of_identDistrib hYm hYid hlawY l)
      (p := fun u : L => targetPot θ₀ u = ‖(u : E)‖ ^ 2 - 2 * ψ₀ u + c') hcψ
  have hx : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hy : Measurable fun ω => fun l => Y l ω := measurable_pi_iff.2 hYm
  refine h.congr fun k => ?_
  congr 1
  refine variance_eq_of_ae_eq_add_const ?_ (c := -((n k : ℝ)⁻¹ * (n k * c) +
    (m k : ℝ)⁻¹ * (m k * c'))) ?_
  · simp only [remainder₂]
    exact (((hTm (n k) (m k)).comp (hx.prodMk hy)).sub (measurable_const.mul
      (Finset.measurable_sum (range (n k)) fun j _ => ha₀m.comp (hXm j)))).sub (measurable_const.mul
      (Finset.measurable_sum (range (m k)) fun l _ => hc₀m.comp (hYm l)))
  · filter_upwards [hYall] with ω hω
    simp only [remainder₂]
    have e1 : ∑ j ∈ range (n k), samplePot θ₀ (X j ω) =
        ∑ j ∈ range (n k), (‖(X j ω : E)‖ ^ 2 - 2 * φ₀ (X j ω)) + n k * c := by
      rw [Finset.sum_congr rfl fun j _ => hcφ (X j ω) (hXS j ω), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e2 : ∑ l ∈ range (m k), targetPot θ₀ (Y l ω) =
        ∑ l ∈ range (m k), (‖(Y l ω : E)‖ ^ 2 - 2 * ψ₀ (Y l ω)) + m k * c' := by
      rw [Finset.sum_congr rfl fun l _ => hω l, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [e1, e2]
    ring

end Main

/-! ### Non-vacuity: uniform `P` on `[0, 1]` and a two-point `Q` -/

section Example

open Set

/-- The inclusion of `interior [0, 1]` into `[0, 1]`. -/
def inclInteriorIcc (u : interior (Icc (0 : ℝ) 1)) : Icc (0 : ℝ) 1 :=
  ⟨u, interior_subset u.2⟩

/-- `splitAtHalf` as a map from `interior [0, 1]` to `[0, 1]`. -/
noncomputable def splitInteriorIcc (u : interior (Icc (0 : ℝ) 1)) : Icc (0 : ℝ) 1 :=
  ⟨splitAtHalf u, by
    rcases splitAtHalf_mem (u : ℝ) with h | h <;> rw [h] <;> norm_num⟩

/-- Measurability of `inclInteriorIcc`. -/
theorem measurable_inclInteriorIcc : Measurable inclInteriorIcc :=
  measurable_subtypeVal.subtype_mk

/-- Measurability of `splitInteriorIcc`. -/
theorem measurable_splitInteriorIcc : Measurable splitInteriorIcc :=
  (measurable_splitAtHalf.comp measurable_subtypeVal).subtype_mk

/-- The first sample of the example: uniform observations on `(0, 1)`, the even coordinates of
the i.i.d. uniform sequence. -/
def evenUniformObs (j : ℕ) (ω : ℕ → interior (Icc (0 : ℝ) 1)) : Icc (0 : ℝ) 1 :=
  inclInteriorIcc (ω (2 * j))

/-- The second sample of the example: `splitAtHalf` of the odd coordinates, with law
`twoPointSplitLaw = (δ₀ + δ₁)/2`. -/
noncomputable def oddSplitObs (k : ℕ) (ω : ℕ → interior (Icc (0 : ℝ) 1)) : Icc (0 : ℝ) 1 :=
  splitInteriorIcc (ω (2 * k + 1))

/-- `0` is in the support of `twoPointSplitLaw`. -/
theorem zero_mem_support_twoPointSplitLaw : (0 : ℝ) ∈ twoPointSplitLaw.support := by
  refine (Measure.mem_support_iff_forall _).2 fun U hU => ?_
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ splitAtHalf ⁻¹' U := fun x hx => by
    have : splitAtHalf x = 0 := by
      unfold splitAtHalf
      split_ifs with h
      · linarith [hx.2]
      · rfl
    show splitAtHalf x ∈ U
    rw [this]
    exact mem_of_mem_nhds hU
  have hpos := posDensityOnConvex_uniformIcc01.pos_of_isOpen (U := Ioo (0 : ℝ) (1 / 2)) isOpen_Ioo
    (by rw [interior_Icc]; exact Ioo_subset_Ioo le_rfl (by norm_num)) (nonempty_Ioo.2 (by norm_num))
  exact hpos.trans_le ((measure_mono hsub).trans
    (Measure.le_map_apply measurable_splitAtHalf.aemeasurable U))

/-- `1` is in the support of `twoPointSplitLaw`. -/
theorem one_mem_support_twoPointSplitLaw : (1 : ℝ) ∈ twoPointSplitLaw.support := by
  refine (Measure.mem_support_iff_forall _).2 fun U hU => ?_
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ splitAtHalf ⁻¹' U := fun x hx => by
    have : splitAtHalf x = 1 := by
      unfold splitAtHalf
      split_ifs with h
      · rfl
      · exact absurd hx.1 h
    show splitAtHalf x ∈ U
    rw [this]
    exact mem_of_mem_nhds hU
  have hpos := posDensityOnConvex_uniformIcc01.pos_of_isOpen (U := Ioo (1 / 2 : ℝ) 1) isOpen_Ioo
    (by rw [interior_Icc]; exact Ioo_subset_Ioo (by norm_num) le_rfl) (nonempty_Ioo.2 (by norm_num))
  exact hpos.trans_le ((measure_mono hsub).trans
    (Measure.le_map_apply measurable_splitAtHalf.aemeasurable U))

/-- The hypotheses of the two-sample theorems hold in the example. -/
theorem evenUniformObs_oddSplitObs_hyps :
    (∀ j, Measurable (evenUniformObs j)) ∧ (∀ k, Measurable (oddSplitObs k)) ∧
      iIndepFun (Sum.elim evenUniformObs oddSplitObs) iidUniformIooLaw ∧
      (∀ j, IdentDistrib (evenUniformObs j) (evenUniformObs 0) iidUniformIooLaw
        iidUniformIooLaw) ∧
      (∀ k, IdentDistrib (oddSplitObs k) (oddSplitObs 0) iidUniformIooLaw iidUniformIooLaw) ∧
      iidUniformIooLaw.map (fun ω => (evenUniformObs 0 ω : ℝ)) = uniformIcc01 ∧
      iidUniformIooLaw.map (fun ω => (oddSplitObs 0 ω : ℝ)) = twoPointSplitLaw ∧
      (∀ j ω, (evenUniformObs j ω : ℝ) ∈ interior (Icc (0 : ℝ) 1)) ∧
      (∀ k ω, (oddSplitObs k ω : ℝ) ∈ twoPointSplitLaw.support) := by
  obtain ⟨hUm, hU, hUid, hUlaw⟩ := iidUniformIooLaw_hyps
  have hev : ∀ j, evenUniformObs j = inclInteriorIcc ∘ fun ω => ω (2 * j) := fun j => rfl
  have hod : ∀ k, oddSplitObs k = splitInteriorIcc ∘ fun ω => ω (2 * k + 1) := fun k => rfl
  have hlaw1 : iidUniformIooLaw.map (fun ω : ℕ → interior (Icc (0 : ℝ) 1) => (ω 1 : ℝ)) =
      uniformIcc01 := by
    rw [show (fun ω : ℕ → interior (Icc (0 : ℝ) 1) => (ω 1 : ℝ)) =
        Subtype.val ∘ fun ω => ω 1 from rfl,
      ← Measure.map_map measurable_subtypeVal (hUm 1), (hUid 1).map_eq,
      Measure.map_map measurable_subtypeVal (hUm 0)]
    exact hUlaw
  refine ⟨fun j => measurable_inclInteriorIcc.comp (hUm _),
    fun k => measurable_splitInteriorIcc.comp (hUm _), ?_, fun j => ?_, fun k => ?_, ?_, ?_,
    fun j ω => (ω (2 * j)).2, fun k ω => ?_⟩
  · let e : ℕ ⊕ ℕ → ℕ := Sum.elim (fun j => 2 * j) (fun k => 2 * k + 1)
    have he : Function.Injective e := by
      rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at h
      · rw [show a = b by omega]
      · omega
      · omega
      · rw [show a = b by omega]
    have h1 := (hU.precomp he).comp
      (fun s => Sum.elim (fun _ => inclInteriorIcc) (fun _ => splitInteriorIcc) s)
      (fun s => by rcases s with s | s
                   · exact measurable_inclInteriorIcc
                   · exact measurable_splitInteriorIcc)
    convert h1 using 1
    funext s
    rcases s with s | s <;> rfl
  · rw [hev, hev]
    exact ((hUid (2 * j)).trans (hUid (2 * 0)).symm).comp measurable_inclInteriorIcc
  · rw [hod, hod]
    exact ((hUid (2 * k + 1)).trans (hUid (2 * 0 + 1)).symm).comp measurable_splitInteriorIcc
  · exact hUlaw
  · rw [twoPointSplitLaw, ← hlaw1, Measure.map_map (g := splitAtHalf)
      (f := fun ω : ℕ → interior (Icc (0 : ℝ) 1) => ((ω 1 : interior (Icc (0 : ℝ) 1)) : ℝ))
      measurable_splitAtHalf (measurable_subtypeVal.comp (hUm 1))]
    rfl
  · rcases splitAtHalf_mem ((ω (2 * k + 1) : interior (Icc (0 : ℝ) 1)) : ℝ) with h | h
    · show splitAtHalf _ ∈ _
      rw [h]
      exact zero_mem_support_twoPointSplitLaw
    · show splitAtHalf _ ∈ _
      rw [h]
      exact one_mem_support_twoPointSplitLaw

/-- `k/(k + k) → 1/2`, the ratio condition of the example with `n_k = m_k = k`. -/
theorem tendsto_natCast_div_add_self_half :
    Tendsto (fun k : ℕ => (k : ℝ) / (k + k)) atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
  ring

/-- **Non-degeneracy of the example**: the limit variance
`σ²(P, Q)/2 + σ²(Q, P)/2` is positive (here `σ²(Q, P) = Var(Y₀² − Y₀) = 0` since
`Y₀ ∈ {0, 1}`, and `σ²(P, Q) > 0` by `variance_splitAtHalf_pos`). -/
theorem variance_twoSample_twoPoint_pos :
    0 < (1 - 1 / 2) * Var[fun ω => ‖(evenUniformObs 0 ω : ℝ)‖ ^ 2 -
        2 * splitAtHalfPot (evenUniformObs 0 ω); iidUniformIooLaw] +
      1 / 2 * Var[fun ω => ‖(oddSplitObs 0 ω : ℝ)‖ ^ 2 - 2 * ((oddSplitObs 0 ω : ℝ) / 2);
        iidUniformIooLaw] := by
  have h1 := variance_splitAtHalf_pos
  have h2 := variance_nonneg (fun ω : ℕ → interior (Icc (0 : ℝ) 1) =>
    ‖(oddSplitObs 0 ω : ℝ)‖ ^ 2 - 2 * ((oddSplitObs 0 ω : ℝ) / 2)) iidUniformIooLaw
  have e : (fun ω : ℕ → interior (Icc (0 : ℝ) 1) => ‖(evenUniformObs 0 ω : ℝ)‖ ^ 2 -
      2 * splitAtHalfPot (evenUniformObs 0 ω)) = fun ω =>
      ‖((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)‖ ^ 2 - 2 * splitAtHalfPot (ω 0) := rfl
  rw [e]
  nlinarith

/-- **Non-vacuity of the two-sample Theorem 4.1 (CLT)** with a non-degenerate limit: for
uniform observations on `(0, 1)` (`P`), independent observations with law
`Q = (δ₀ + δ₁)/2`, and `n_k = m_k = k`,
`√(k/2) (W₂²(P_k, Q_k) − E W₂²(P_k, Q_k)) ⇝ N(0, σ²(P, Q)/2 + σ²(Q, P)/2)`, a positive variance
(`variance_twoSample_twoPoint_pos`). -/
theorem tendstoInDistribution_twoSampleQuadCost_twoPoint {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((1 - 1 / 2) *
      Var[fun ω => ‖(evenUniformObs 0 ω : ℝ)‖ ^ 2 - 2 * splitAtHalfPot (evenUniformObs 0 ω);
        iidUniformIooLaw] +
      1 / 2 * Var[fun ω => ‖(oddSplitObs 0 ω : ℝ)‖ ^ 2 - 2 * ((oddSplitObs 0 ω : ℝ) / 2);
        iidUniformIooLaw]).toNNReal) P') :
    TendstoInDistribution (fun (k : ℕ) ω => Real.sqrt ((k : ℝ) * k / (k + k)) *
      (twoSampleQuadCost k k (fun j => (evenUniformObs j ω : ℝ)) (fun l => (oddSplitObs l ω : ℝ)) -
        ∫ ω', twoSampleQuadCost k k (fun j => (evenUniformObs j ω' : ℝ))
          (fun l => (oddSplitObs l ω' : ℝ)) ∂iidUniformIooLaw))
      atTop Z (fun _ => iidUniformIooLaw) P' := by
  obtain ⟨hXm, hYm, hXY, hXid, hYid, hlawX, hlawY, hXS, hYQ⟩ := evenUniformObs_oddSplitObs_hyps
  exact tendstoInDistribution_sqrt_mul_twoSampleQuadCost_sub (μH := volume)
    posDensityOnConvex_uniformIcc01 isCompact_Icc hXm hYm hXY hXid hYid hlawX hlawY hXS hYQ
    isQuadDualMinimizer_splitAtHalfPot
    (convexOn_splitAtHalfPot.subset (subset_univ _) (convex_Icc 0 1).interior)
    tendsto_id tendsto_id tendsto_natCast_div_add_self_half hZ

end Example

end EmpiricalProcess.DelBarrioLoubes
