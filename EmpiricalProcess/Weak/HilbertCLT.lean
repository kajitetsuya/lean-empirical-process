/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.BallHilbertBasis
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi

/-!
# The central limit theorem in a separable Hilbert space: Example 1.8.5

van der Vaart and Wellner (2023), Example 1.8.5 (pp. 50–51), and the continuous-mapping step of
Example 1.8.6 (p. 51).

## Main declarations

* `countable_of_orthonormal`: an orthonormal family in a separable inner product space is
  countable.
* `integral_sq_inv_sqrt_mul_sum_of_iIndepFun`: `E(n^{-1/2} ∑_{k<n} Y_k)² = E Y_0²` for i.i.d.
  centered square-integrable real `Y_k`, `n ≥ 1`.
* `asymptoticallyFiniteDimBasis_inv_sqrt_smul_sum`: the normalized sums are asymptotically
  finite-dimensional (coordinate form) for every countable Hilbert basis (p. 51).
* `weakConv_inner_inv_sqrt_smul_sum`: the marginals converge to `N(0, E⟨X₁, h⟩²)` (the real
  central limit theorem, Mathlib's `tendstoInDistribution_inv_sqrt_mul_sum_sub`).
* `exists_weakConv_inv_sqrt_smul_sum`: **Example 1.8.5**.
* `exists_weakConv_norm_sq_inv_sqrt_smul_sum`: `‖n^{-1/2} ∑ Xᵢ‖² ⇝ ‖G‖²`, the step used in
  Example 1.8.6.

## Conventions and deviations

* The observations are `X₀, X₁, …` and the sums run over `i < n`; `E‖X₁‖² < ∞` is written
  `MemLp (‖X₀‖) 2`, "mean zero" is `E⟨X₀, h⟩ = 0` for every `h` (the book's definition).
* The book's Example 1.8.5 applies Theorem 1.8.4, whose statement presupposes the Gaussian limit
  `G`; the existence of `G` is not argued in the book. Here `G` is produced by the existence form
  of Theorem 1.8.4 (`exists_weakConv_of_asymptoticallyFiniteDimBasis_inner`). That `G` is
  Gaussian is expressed through its marginals: `G ∘ ⟨·, h⟩⁻¹ = N(0, E⟨X₀, h⟩²)` for every `h`.
* The book's tail estimate uses dominated convergence along `J → ∞` for a basis `e₁, e₂, …`;
  here, for an arbitrary countable index set, the tail `∑_{j ∉ I} E⟨X₀, e_j⟩²` of a convergent
  series of nonnegative terms is made small by the choice of a finite `I`.

## Example 1.8.6

* Example 1.8.6 is completed in `Weak.AndersonDarlingHilbert`
  (`exists_weakConv_andersonDarlingStat`): the random functions
  `Zᵢ(t) = (1{Xᵢ ≤ t} − F(t))/√(F(t)(1 − F(t)))` as measurable random elements of `L₂(ℝ, μ)`,
  their moments, and the identification of `‖n^{-1/2} ∑ Zᵢ‖²` with
  `∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ`. (Note: `Zᵢ(t)` is `0/0` where `F(t) ∈ {0, 1}`; with the
  value `0` there, `E‖Z₁‖² = μ{t : 0 < F(t) < 1} ≤ μ(ℝ)`, which suffices for the argument, while
  the book's `E‖Z₁‖² = μ(ℝ)` needs `μ{t : F(t) ∈ {0, 1}} = 0`. Also `Zᵢ ∈ L₂(μ)` holds only
  almost surely in general.)
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace

section Countable

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal family in a separable inner product space is countable (the balls of radius
`1/2` around its members are disjoint). -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {v : J → H}
    (hv : Orthonormal ℝ v) : Countable J := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun j => ball (v j) (1 / 2)) ?_
    (fun _ => isOpen_ball) (fun j => nonempty_ball.2 (by norm_num))
  intro i j hij
  refine disjoint_left.2 fun x hxi hxj => ?_
  rw [mem_ball] at hxi hxj
  have h1 : dist (v i) (v j) < 1 := by
    have := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at this
    linarith
  have h2 : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

end Countable

section CLT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → H}

omit [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω] in
theorem inner_inv_sqrt_smul_sum (n : ℕ) (ω : Ω) (h : H) :
    ⟪(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω, h⟫ =
      (√n)⁻¹ * ∑ k ∈ Finset.range n, ⟪X k ω, h⟫ := by
  rw [real_inner_smul_left, sum_inner]

theorem measurable_inner_const {Y : Ω → H} (hY : Measurable Y) (h : H) :
    Measurable fun ω => ⟪Y ω, h⟫ :=
  (continuous_id.inner continuous_const).measurable.comp hY

omit [IsProbabilityMeasure P] in
theorem memLp_inner_of_memLp_norm {Y : Ω → H} (hY : Measurable Y)
    (h2 : MemLp (fun ω => ‖Y ω‖) 2 P) (h : H) : MemLp (fun ω => ⟪Y ω, h⟫) 2 P := by
  refine (h2.const_mul ‖h‖).of_le (measurable_inner_const hY h).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_norm, abs_norm, mul_comm]
  exact abs_real_inner_le_norm _ _

/-- The second moment of a normalized sum of i.i.d. centered square-integrable real variables
does not depend on `n ≥ 1`: `E(n^{-1/2} ∑_{k<n} Y_k)² = E Y_0²`. -/
theorem integral_sq_inv_sqrt_mul_sum_of_iIndepFun {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k))
    (hindep : iIndepFun Y P) (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (h0 : P[Y 0] = 0) (h2 : MemLp (Y 0) 2 P) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, ((√n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P := by
  have hL : ∀ k, MemLp (Y k) 2 P := fun k => (hident k).memLp_iff.2 h2
  have hmean : ∀ k, P[Y k] = 0 := fun k => (hident k).integral_eq.trans h0
  have hS : (fun ω => ∑ k ∈ Finset.range n, Y k ω) = ∑ k ∈ Finset.range n, Y k := by
    ext ω; simp
  have hSm : Measurable fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω :=
    (Finset.measurable_sum _ fun k _ => hY k).const_mul _
  have hSmean : P[fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, Y k ω] = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hL k).integrable one_le_two]
    simp [hmean]
  rw [← variance_of_integral_eq_zero hSm.aemeasurable hSmean,
    ← variance_of_integral_eq_zero (hY 0).aemeasurable h0, variance_const_mul, hS,
    IndepFun.variance_sum (fun k _ => hL k) fun i _ j _ hij => hindep.indepFun hij]
  simp only [fun k => (hident k).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  field_simp

/-- **Asymptotic finite-dimensionality in Example 1.8.5** (p. 51): for i.i.d. Borel measurable
random elements of a real inner product space with a countable Hilbert basis `(e_j)`, mean zero
in the sense `E⟨X₁, h⟩ = 0` and `E‖X₁‖² < ∞`, the normalized sums `n^{-1/2} ∑_{i<n} Xᵢ` are
asymptotically finite-dimensional in the coordinate sense. As in the book,
`E ∑_{j ∉ I} ⟨n^{-1/2} ∑ Xᵢ, e_j⟩² = E ∑_{j ∉ I} ⟨X₁, e_j⟩²`, which is small for large `I`
(here by summability of `E⟨X₁, e_j⟩²`, whose sum is `E‖X₁‖²`); Markov's inequality concludes. -/
theorem asymptoticallyFiniteDimBasis_inv_sqrt_smul_sum {J : Type*} [Countable J]
    (b : HilbertBasis J ℝ H) (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∀ h : H, P[fun ω => ⟪X 0 ω, h⟫] = 0)
    (h2 : MemLp (fun ω => ‖X 0 ω‖) 2 P) :
    AsymptoticallyFiniteDimBasis (fun _ : ℕ => P)
      (fun n ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop b := by
  have hci : ∀ h : H, Measurable fun x : H => ⟪x, h⟫ := fun h =>
    (continuous_id.inner continuous_const).measurable
  -- the coordinates `⟨Xₖ, h⟩` form an i.i.d. centered square-integrable sequence
  have hYind : ∀ h : H, iIndepFun (fun k ω => ⟪X k ω, h⟫) P := fun h =>
    hindep.comp (fun _ x => ⟪x, h⟫) fun _ => hci h
  have hYid : ∀ h : H, ∀ k, IdentDistrib (fun ω => ⟪X k ω, h⟫) (fun ω => ⟪X 0 ω, h⟫) P P :=
    fun h k => (hident k).comp (hci h)
  have hYL : ∀ h : H, MemLp (fun ω => ⟪X 0 ω, h⟫) 2 P := fun h =>
    memLp_inner_of_memLp_norm (hX 0) h2 h
  -- second moments of the coordinates of the normalized sums
  have hmom : ∀ (h : H) (n : ℕ),
      ∫⁻ ω, ENNReal.ofReal (⟪(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω, h⟫ ^ 2) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal (⟪X 0 ω, h⟫ ^ 2) ∂P := by
    intro h n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp_rw [inner_inv_sqrt_smul_sum]
    have hSL : MemLp (fun ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, ⟪X k ω, h⟫) 2 P :=
      (memLp_finsetSum _ fun k _ => (hYid h k).memLp_iff.2 (hYL h)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hSL.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hYL h).integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _),
      integral_sq_inv_sqrt_mul_sum_of_iIndepFun (fun k => measurable_inner_const (hX k) h) (hYind h)
        (hYid h) (h0 h) (hYL h) hn]
  -- the coordinate second moments are summable
  set c : J → ℝ≥0∞ := fun j => ∫⁻ ω, ENNReal.ofReal (⟪X 0 ω, b j⟫ ^ 2) ∂P with hc
  have hcsum : ∑' j, c j ≠ ∞ := by
    rw [hc, ← lintegral_tsum fun j => ((measurable_inner_const (hX 0) (b j)).pow_const 2
      |>.ennreal_ofReal).aemeasurable]
    have : ∀ ω, ∑' j, ENNReal.ofReal (⟪X 0 ω, b j⟫ ^ 2) = ENNReal.ofReal (‖X 0 ω‖ ^ 2) :=
      fun ω => by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (summable_inner_sq b _),
          tsum_inner_sq]
    simp_rw [this]
    rw [← ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  intro ε δ hε hδ
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2 * δ) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨I, hI⟩ := ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero hcsum)).2 _
    hpos).exists
  refine ⟨I, lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
    (Eventually.of_forall fun n => ?_)) ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))⟩
  set Z := fun ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω
  set F : Ω → ℝ≥0∞ := fun ω => ∑' j : {j // j ∉ I}, ENNReal.ofReal (⟪Z ω, b j⟫ ^ 2) with hF
  have hFeq : ∀ ω, F ω = ENNReal.ofReal (hilbertTail b I (Z ω)) := fun ω => by
    rw [hF, hilbertTail, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
      ((summable_inner_sq b _).subtype _)]
  have hZm : ∀ h : H, Measurable fun ω => ⟪Z ω, h⟫ := fun h => by
    simp only [Z, inner_inv_sqrt_smul_sum]
    exact (Finset.measurable_sum _ fun k _ => measurable_inner_const (hX k) h).const_mul _
  have hFm : AEMeasurable F P :=
    AEMeasurable.tsum fun j => ((hZm _).pow_const 2).ennreal_ofReal.aemeasurable
  calc P {ω | δ < hilbertTail b I (Z ω)}
      ≤ P {ω | ENNReal.ofReal δ ≤ F ω} := measure_mono fun ω hω => by
        simp only [mem_ofPred_eq] at hω ⊢
        rw [hFeq]
        exact ENNReal.ofReal_le_ofReal hω.le
    _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal δ :=
        meas_ge_le_lintegral_div hFm (ENNReal.ofReal_pos.2 hδ).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (ε / 2) := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine le_trans ?_ hI.le
        rw [hF, lintegral_tsum fun j => ((hZm _).pow_const 2).ennreal_ofReal.aemeasurable]
        exact ENNReal.tsum_le_tsum fun j => hmom _ n

/-- **The marginal central limit theorem in Example 1.8.5** (p. 51): for each `h`, the real
variables `⟨n^{-1/2} ∑_{i<n} Xᵢ, h⟩` converge weakly to `N(0, E⟨X₁, h⟩²)` (the real central
limit theorem). -/
theorem weakConv_inner_inv_sqrt_smul_sum (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∀ h : H, P[fun ω => ⟪X 0 ω, h⟫] = 0)
    (h2 : MemLp (fun ω => ‖X 0 ω‖) 2 P) (h : H) :
    WeakConv (fun _ : ℕ => P)
      (fun n ω => ⟪(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω, h⟫) atTop
      (gaussianReal 0 (∫ ω, ⟪X 0 ω, h⟫ ^ 2 ∂P).toNNReal) := by
  have hci : Measurable fun x : H => ⟪x, h⟫ := (continuous_id.inner continuous_const).measurable
  have hYm : ∀ k, Measurable fun ω => ⟪X k ω, h⟫ := fun k => measurable_inner_const (hX k) h
  have hYL : MemLp (fun ω => ⟪X 0 ω, h⟫) 2 P := memLp_inner_of_memLp_norm (hX 0) h2 h
  have hvar : Var[fun ω => ⟪X 0 ω, h⟫; P] = ∫ ω, ⟪X 0 ω, h⟫ ^ 2 ∂P :=
    variance_of_integral_eq_zero (hYm 0).aemeasurable (h0 h)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun k ω => ⟪X k ω, h⟫) (Y := id)
    (P' := gaussianReal 0 (Var[fun ω => ⟪X 0 ω, h⟫; P]).toNNReal) HasLaw.id hYL
    (hindep.comp (fun _ x => ⟪x, h⟫) fun _ => hci) fun k => (hident k).comp hci
  have hfun : (fun (n : ℕ) ω => (√n)⁻¹ * (∑ k ∈ Finset.range n, ⟪X k ω, h⟫ -
      n * P[fun ω => ⟪X 0 ω, h⟫])) =
      fun (n : ℕ) ω => ⟪(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω, h⟫ := by
    ext n ω
    rw [inner_inv_sqrt_smul_sum, h0 h, mul_zero, sub_zero]
  rw [hfun, hvar] at hclt
  have hZm : ∀ n : ℕ, Measurable fun ω => ⟪(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω, h⟫ := by
    intro n
    simp only [inner_inv_sqrt_smul_sum]
    exact (Finset.measurable_sum _ fun k _ => hYm k).const_mul _
  have := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => P) hZm measurable_id).2 hclt
  rwa [Measure.map_id] at this

/-- **Example 1.8.5 with a countable Hilbert basis** (pp. 50–51): the conclusion of
`exists_weakConv_inv_sqrt_smul_sum` for a real inner product space that has a Hilbert basis
indexed by a countable set (no separability or completeness assumption beyond the existence of
the basis). -/
theorem exists_weakConv_inv_sqrt_smul_sum_of_hilbertBasis {J : Type*} [Countable J]
    (b : HilbertBasis J ℝ H) (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∀ h : H, P[fun ω => ⟪X 0 ω, h⟫] = 0)
    (h2 : MemLp (fun ω => ‖X 0 ω‖) 2 P) :
    ∃ G : Measure H, IsProbabilityMeasure G ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ G K) ∧
      WeakConv (fun _ : ℕ => P) (fun n ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop G ∧
      ∀ h : H, G.map (fun x => ⟪x, h⟫) = gaussianReal 0 (∫ ω, ⟪X 0 ω, h⟫ ^ 2 ∂P).toNNReal :=
  exists_weakConv_of_asymptoticallyFiniteDimBasis_inner b
    (asymptoticallyFiniteDimBasis_inv_sqrt_smul_sum b hX hindep hident h0 h2)
    (weakConv_inner_inv_sqrt_smul_sum hX hindep hident h0 h2)

/-- **Example 1.8.5 (central limit theorem in a separable Hilbert space)** (pp. 50–51): let
`X₁, X₂, …` be i.i.d. Borel measurable random elements of a separable Hilbert space `H` with mean
zero, `E⟨X₁, h⟩ = 0` for every `h`, and `E‖X₁‖² < ∞`. Then `n^{-1/2} ∑_{i<n} Xᵢ` converges
weakly to a tight Borel probability measure `G` on `H` (the law of a Gaussian variable) whose
marginals `⟨G, h⟩` are `N(0, E⟨X₁, h⟩²)`. The book takes the existence of the Gaussian limit
for granted and applies Theorem 1.8.4; here the limit is produced by the existence form of
Theorem 1.8.4 (`exists_weakConv_of_asymptoticallyFiniteDimBasis_inner`), from the real central
limit theorem for the marginals and asymptotic finite-dimensionality
(`asymptoticallyFiniteDimBasis_inv_sqrt_smul_sum`). The sum is over `i < n` (`X₀, …, X_{n-1}`)
and `E‖X₁‖² < ∞` is written as `‖X₀‖ ∈ L²`. Separability is used only to make an orthonormal
basis countable. -/
theorem exists_weakConv_inv_sqrt_smul_sum [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∀ h : H, P[fun ω => ⟪X 0 ω, h⟫] = 0)
    (h2 : MemLp (fun ω => ‖X 0 ω‖) 2 P) :
    ∃ G : Measure H, IsProbabilityMeasure G ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ G K) ∧
      WeakConv (fun _ : ℕ => P) (fun n ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop G ∧
      ∀ h : H, G.map (fun x => ⟪x, h⟫) = gaussianReal 0 (∫ ω, ⟪X 0 ω, h⟫ ^ 2 ∂P).toNNReal := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have := countable_of_orthonormal b.orthonormal
  exact exists_weakConv_inv_sqrt_smul_sum_of_hilbertBasis b hX hindep hident h0 h2

/-- **The squared norm in Example 1.8.5** (the step behind the consequence drawn in Example 1.8.6,
p. 51): under the hypotheses of `exists_weakConv_inv_sqrt_smul_sum`,
`‖n^{-1/2} ∑_{i<n} Xᵢ‖² ⇝ ‖G‖²` by the continuous mapping theorem. For `H = L₂(ℝ, μ)` and
`Xᵢ = Zᵢ` the Anderson–Darling-type process of Example 1.8.6 this is the convergence of
`∫ n(𝔽ₙ − F)²/(F(1 − F)) dμ` (`exists_weakConv_andersonDarlingStat`). -/
theorem exists_weakConv_norm_sq_inv_sqrt_smul_sum [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (h0 : ∀ h : H, P[fun ω => ⟪X 0 ω, h⟫] = 0)
    (h2 : MemLp (fun ω => ‖X 0 ω‖) 2 P) :
    ∃ G : Measure H, IsProbabilityMeasure G ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set H, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ G K) ∧
      (∀ h : H, G.map (fun x => ⟪x, h⟫) = gaussianReal 0 (∫ ω, ⟪X 0 ω, h⟫ ^ 2 ∂P).toNNReal) ∧
      WeakConv (fun _ : ℕ => P) (fun n ω => ‖(√n)⁻¹ • ∑ k ∈ Finset.range n, X k ω‖ ^ 2) atTop
        (G.map fun x => ‖x‖ ^ 2) := by
  obtain ⟨G, hG, hGt, hw, hm⟩ := exists_weakConv_inv_sqrt_smul_sum hX hindep hident h0 h2
  exact ⟨G, hG, hGt, hm, hw.map (g := fun x : H => ‖x‖ ^ 2) (continuous_norm.pow 2)⟩

end CLT

/-- **Non-vacuity of Example 1.8.5, one-dimensional case**: the coordinates of `ℝ^ℕ` under the
product of standard normal laws are i.i.d., centered and square integrable, so the hypotheses of
`exists_weakConv_inv_sqrt_smul_sum` hold in `H = ℝ`. An infinite-dimensional instance in `ℓ²`
follows (`exists_weakConv_clampSeriesL2`). -/
example : ∃ G : Measure ℝ, IsProbabilityMeasure G ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ G K) ∧
    WeakConv (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun n (ω : ℕ → ℝ) => (√n)⁻¹ • ∑ k ∈ Finset.range n, ω k) atTop G ∧
    ∀ h : ℝ, G.map (fun x => ⟪x, h⟫) = gaussianReal 0
      (∫ ω, ⟪ω 0, h⟫ ^ 2 ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)).toNNReal := by
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ => ω k) P (gaussianReal 0 1) :=
    fun k => measurePreserving_eval_infinitePi _ k
  have hind : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) P :=
    iIndepFun_infinitePi (X := fun _ => (id : ℝ → ℝ)) fun _ => measurable_id
  have hid : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → ℝ => ω k) (fun ω => ω 0) P P := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [(hmp k).map_eq, (hmp 0).map_eq]⟩
  have h0 : ∀ h : ℝ, ∫ ω : ℕ → ℝ, ⟪ω 0, h⟫ ∂P = 0 := fun h => by
    have : (fun ω : ℕ → ℝ => ⟪ω 0, h⟫) = fun ω => h * ω 0 := by
      ext ω; rw [Real.inner_apply, mul_comm]
    have hi : ∫ ω : ℕ → ℝ, ω 0 ∂P = 0 := by
      have := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable (f := fun x : ℝ => x)
        aestronglyMeasurable_id
      rw [(hmp 0).map_eq, integral_id_gaussianReal] at this
      exact this.symm
    rw [this, integral_const_mul, hi, mul_zero]
  have h2 : MemLp (fun ω : ℕ → ℝ => ‖ω 0‖) 2 P :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving (hmp 0)).norm
  exact exists_weakConv_inv_sqrt_smul_sum (H := ℝ) (P := P) (X := fun k ω => ω k)
    (fun k => measurable_pi_apply k) hind hid h0 h2

/-! ### An infinite-dimensional instance of Example 1.8.5 in `ℓ²` -/

section L2Example

noncomputable local instance : MeasurableSpace (lp (fun _ : ℕ => ℝ) 2) := borel _

local instance : BorelSpace (lp (fun _ : ℕ => ℝ) 2) := ⟨rfl⟩

/-- The clamp `t ↦ max (−1) (min t 1)`, an odd bounded continuous function. -/
noncomputable def clampOne (t : ℝ) : ℝ := max (-1) (min t 1)

theorem clampOne_neg (t : ℝ) : clampOne (-t) = -clampOne t := by
  simp only [clampOne, max_def, min_def]
  split_ifs <;> linarith

theorem abs_clampOne_le (t : ℝ) : |clampOne t| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The term `2^{-j} clamp(ξ_j) e_j` of `clampSeriesL2`. -/
noncomputable def clampSeriesL2Term (j : ℕ) (ξ : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) 2 :=
  ((1 / 2 : ℝ) ^ j * clampOne (ξ j)) • lp.single 2 j (1 : ℝ)

/-- The random element `∑_j 2^{-j} clamp(ξ_j) e_j` of `ℓ²`, for a real sequence `ξ`. -/
noncomputable def clampSeriesL2 (ξ : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) 2 :=
  ∑' j, clampSeriesL2Term j ξ

theorem norm_clampSeriesL2Term_le (j : ℕ) (ξ : ℕ → ℝ) :
    ‖clampSeriesL2Term j ξ‖ ≤ (1 / 2 : ℝ) ^ j := by
  rw [clampSeriesL2Term, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_clampOne_le _)

theorem continuous_clampSeriesL2 : Continuous clampSeriesL2 :=
  continuous_tsum (fun j => (continuous_const.mul ((continuous_const.max
    ((continuous_apply j).min continuous_const)))).smul continuous_const)
    hasSum_geometric_two.summable norm_clampSeriesL2Term_le

theorem norm_clampSeriesL2_le (ξ : ℕ → ℝ) : ‖clampSeriesL2 ξ‖ ≤ 2 :=
  tsum_of_norm_bounded hasSum_geometric_two fun j => norm_clampSeriesL2Term_le j ξ

theorem clampSeriesL2_neg (ξ : ℕ → ℝ) : clampSeriesL2 (fun i => -ξ i) = -clampSeriesL2 ξ := by
  rw [clampSeriesL2, clampSeriesL2, ← tsum_neg]
  congr 1
  ext1 j
  rw [clampSeriesL2Term, clampSeriesL2Term, clampOne_neg, mul_neg, neg_smul]

/-- **An infinite-dimensional instance of Example 1.8.5** (pp. 50–51): in `H = ℓ²`, let
`Xₖ = ∑_j 2^{-j} clamp(ξ_{kj}) e_j` with i.i.d. standard normal `ξ_{kj}` (`k, j ∈ ℕ`) and
`clamp(t) = max(−1, min(t, 1))`. The `Xₖ` are i.i.d., bounded, and centered by symmetry, so
`n^{-1/2} ∑_{k<n} Xₖ` converges weakly to a tight Borel law with centered normal marginals.
The Hilbert basis used is the standard basis of `ℓ²`, indexed by `ℕ`. That the limit is not
concentrated on a finite-dimensional subspace is not proved here. -/
theorem exists_weakConv_clampSeriesL2 :
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let P : Measure (ℕ → ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => Q
    ∃ G : Measure (lp (fun _ : ℕ => ℝ) 2), IsProbabilityMeasure G ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (lp (fun _ : ℕ => ℝ) 2), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ G K) ∧
      WeakConv (fun _ : ℕ => P)
        (fun n ω => (√n)⁻¹ • ∑ k ∈ Finset.range n, clampSeriesL2 (ω k)) atTop G ∧
      ∀ h : lp (fun _ : ℕ => ℝ) 2, G.map (fun x => ⟪x, h⟫) =
        gaussianReal 0 (∫ ω, ⟪clampSeriesL2 (ω 0), h⟫ ^ 2 ∂P).toNNReal := by
  intro Q P
  have hΦm : Measurable clampSeriesL2 := continuous_clampSeriesL2.measurable
  have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℕ → ℝ => ω k) P Q :=
    fun k => measurePreserving_eval_infinitePi _ k
  have hind : iIndepFun (fun k (ω : ℕ → ℕ → ℝ) => clampSeriesL2 (ω k)) P :=
    iIndepFun_infinitePi (X := fun _ => clampSeriesL2) fun _ => hΦm
  have hid : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → ℕ → ℝ => clampSeriesL2 (ω k))
      (fun ω => clampSeriesL2 (ω 0)) P P := fun k =>
    (IdentDistrib.mk (measurable_pi_apply k).aemeasurable (measurable_pi_apply 0).aemeasurable
      ((hmp k).map_eq.trans (hmp 0).map_eq.symm)).comp hΦm
  -- symmetry of `Q` under `ξ ↦ −ξ`
  have hQneg : Q.map (fun ξ i => -ξ i) = Q := by
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_neg), gaussianReal_map_neg, neg_zero]
  have h0 : ∀ h : lp (fun _ : ℕ => ℝ) 2, ∫ ω, ⟪clampSeriesL2 (ω 0), h⟫ ∂P = 0 := by
    intro h
    have hg : Continuous fun ξ => ⟪clampSeriesL2 ξ, h⟫ :=
      continuous_clampSeriesL2.inner continuous_const
    have h1 : ∫ ω, ⟪clampSeriesL2 (ω 0), h⟫ ∂P = ∫ ξ, ⟪clampSeriesL2 ξ, h⟫ ∂Q := by
      rw [← (hmp 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
        hg.aestronglyMeasurable]
    have h2 : ∫ ξ, ⟪clampSeriesL2 ξ, h⟫ ∂Q = -∫ ξ, ⟪clampSeriesL2 ξ, h⟫ ∂Q := by
      have hnm : Measurable fun ξ : ℕ → ℝ => fun i => -ξ i := measurable_neg (G := ℕ → ℝ)
      conv_lhs => rw [← hQneg]
      rw [integral_map hnm.aemeasurable hg.aestronglyMeasurable,
        ← integral_neg]
      simp only [clampSeriesL2_neg, inner_neg_left]
    rw [h1]
    linarith
  have h2 : MemLp (fun ω : ℕ → ℕ → ℝ => ‖clampSeriesL2 (ω 0)‖) 2 P :=
    memLp_of_bounded (a := 0) (b := 2) (Eventually.of_forall fun ω =>
      ⟨norm_nonneg _, norm_clampSeriesL2_le _⟩)
      (continuous_norm.measurable.comp (hΦm.comp (measurable_pi_apply 0))).aestronglyMeasurable 2
  have key := exists_weakConv_inv_sqrt_smul_sum_of_hilbertBasis (H := lp (fun _ : ℕ => ℝ) 2)
    (P := P) (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ => ℝ) 2)))
    (X := fun k ω => clampSeriesL2 (ω k)) (fun k => hΦm.comp (measurable_pi_apply k)) hind hid h0
    h2
  exact key

end L2Example

end EmpiricalProcess
