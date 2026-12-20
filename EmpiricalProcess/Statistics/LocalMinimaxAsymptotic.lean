/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimaxNonsep

/-!
# The local asymptotic minimax theorem for asymptotically `B'`-measurable estimators

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.5 (p. 563) and its proof (pp. 563–565),
in the book's measurability generality: the estimator sequence need only be asymptotically
`B'`-measurable (p. 563). The set-up, `minimaxRisk` and `cylinderLoss` are those of
`EmpiricalProcess.Statistics.LocalMinimax`.

## Main results

* `minimaxTheoremStatement`: **Theorem 3.12.5** exactly as stated in the book
  (`MinimaxTheoremStatement`): asymptotically normal experiments, regular parameters, a tight
  Borel measurable Gaussian `G` as in the convolution theorem, an asymptotically
  `B'`-measurable estimator sequence and a `τ(B')`-subconvex loss, for any real inner product
  space `H` and any normed space `B` with its Borel σ-field.
* `minimax_of_asymptoticallyMeasurableFor`: the same with the two unused hypotheses of the
  book's statement dropped (`B'` separates points; `μ` is a probability measure).
* `lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor`: step (a) of the
  proof for asymptotically `B'`-measurable estimators.
* Auxiliary: `AsymptoticallyNormal.contiguous` (`Pₙ,ₕ ◁ Pₙ,₀`, via Example 3.11.6),
  `exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp` (measurable minorants and
  majorants whose expected gap tends to zero), `exists_tendsto_atTop_tendsto_diag` (a diagonal
  sequence), `clipBCF` (the truncation `y ↦ (−M) ∨ (y ∧ M)` as a bounded continuous function).
* Non-vacuity beyond measurable estimators: on `FirstCoordSample` (`ℝ × Bool` with the σ-field
  of the first coordinate) the Gaussian shift is asymptotically normal
  (`asymptoticallyNormal_coarseGaussianShift`), the estimators `Tₙ(x, b) = x + 1{b}/(n + 1)`
  are not measurable (`not_measurable_coarseEstimator`) but are asymptotically measurable
  (`asymptoticallyMeasurableFor_coarseEstimator`), and the theorem gives the bound
  `E|N(0, 1)| > 0` for their local minimax risk.

## Route

The book's step (a) extracts weakly converging subnets of the non-measurable finite-dimensional
statistics `(b'ⱼ rₙ(Tₙ − κₙ(0)))ⱼ` in a compactification, jointly with the log-likelihood
processes. Here the non-measurable statistics are replaced by measurable ones instead. For a
fixed truncation level `M`, asymptotic `B'`-measurability applied to
`f(y) = (−M) ∨ (b'y ∧ M)` gives measurable `Lₙ ≤ f(rₙ(Tₙ − κₙ(0))) ≤ Uₙ` with
`E(Uₙ − Lₙ) → 0`; a diagonal choice of levels `Mₙ → ∞` gives measurable `Vₙ` with
`|b'ⱼ rₙ(Tₙ − κₙ(0)) − Vₙ,ⱼ| ≤ 1/(Mₙ + 1)` wherever `|b'ⱼ rₙ(Tₙ − κₙ(0))| ≤ Mₙ`, outside sets
whose `Pₙ,₀`-probability, hence (by contiguity) `Pₙ,ₕ`-probability, tends to zero. The
measurable step (a) (`lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp`) applied to
`Vₙ` with the enlarged sets `Kᵢ^δ` (closed `δ`-thickenings, still compact, convex and
symmetric) bounds `E ℓ_δ(G)` by the minimax risk of `Tₙ` for `ℓ`, and `δ ↓ 0` with Fatou's
lemma gives step (a) for `ℓ`. Step (b) is `lintegral_le_minimaxRisk_of_cylinder_of_isSeparable`
unchanged.

## Deviations from the book

None in the statement: `minimaxTheoremStatement` discharges the book's `Prop` as written. Inner
risks `E_{h*}` are lower integrals `∫⁻`, as in `MinimaxTheoremStatement`. Asymptotic
`B'`-measurability is used only through the functions `g(b'y)` with `k = 1` and `g` a
truncation, and only under `Pₙ,₀`, as in the book's definition.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

open Minimax

section Auxiliary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Contiguity of asymptotically normal experiments** (p. 559, with Example 3.11.6, p. 552):
if the experiments `(Pₙ,ₕ : h ∈ H)` are asymptotically normal, then `Pₙ,ₕ ◁ Pₙ,₀` for every
`h`. The likelihood ratio `dPₙ,ₕ/dPₙ,₀` converges under `Pₙ,₀` to `exp N(−½‖h‖², ‖h‖²)`, whose
mean is one. -/
theorem AsymptoticallyNormal.contiguous {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P) (h : H) :
    Contiguous (fun n => P n h) (fun n => P n 0) atTop := by
  obtain ⟨Δ, hLR, hLR0, hΔ⟩ := hAN
  obtain ⟨ν, hν, hconv, hlaw⟩ := hΔ 1 ![h]
  have hl := hlaw ![1]
  simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, one_mul, one_smul] at hl
  have h1 : WeakConv (fun n => P n 0) (fun n x => Real.exp (Δ n h x - ‖h‖ ^ 2 / 2)) atTop
      ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) := by
    have := hconv.map (g := fun y : Fin 1 → ℝ => Real.exp (y 0 - ‖h‖ ^ 2 / 2)) (by fun_prop)
    convert this using 1
    · funext n x
      rfl
    have hcomp : (fun y : Fin 1 → ℝ => Real.exp (y 0 - ‖h‖ ^ 2 / 2)) =
        Real.exp ∘ (fun t => t - ‖h‖ ^ 2 / 2) ∘ (fun y : Fin 1 → ℝ => y 0) := rfl
    rw [hcomp, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), hl, gaussianReal_map_sub_const]
    congr 2
    simp only [NNReal.coe_pow, coe_nnNorm, zero_sub]
    ring
  have h2 : WeakConv (fun n => P n 0) (fun n => likelihoodRatio (P n h) (P n 0)) atTop
      ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) := by
    have : IsProbabilityMeasure
        ((gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp) :=
      inferInstance
    refine h1.of_distTendstoOuterProb fun ε hε => ?_
    have hbound : ∀ n, P n 0 {x | ε < dist (Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
        (likelihoodRatio (P n h) (P n 0) x)} ≤
        P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} := by
      intro n
      have hae := hLR n h
      rw [ae_iff] at hae
      calc _ ≤ P n 0 ({x | likelihoodRatio (P n h) (P n 0) x = 0} ∪
            {x | ¬(0 < likelihoodRatio (P n h) (P n 0) x →
              likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))}) := by
            refine measure_mono fun x hx => ?_
            by_contra hc
            simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
            obtain ⟨hne, himp⟩ := hc
            have hpos : 0 < likelihoodRatio (P n h) (P n 0) x :=
              lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _) (Ne.symm hne)
            simp only [mem_ofPred_eq, himp hpos, dist_self] at hx
            exact lt_irrefl _ (hε.trans hx)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hae, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLR0 h)
      (fun _ => bot_le) hbound
  exact ((contiguous_of_logNormal h2).2.2 rfl).2

/-- **Measurable sandwiches** (§1.2, p. 6): if bounded maps `Tₙ` satisfy
`E* Tₙ − E_* Tₙ → 0`, there are measurable integrable `Lₙ ≤ Tₙ ≤ Uₙ` with
`E(Uₙ − Lₙ) → 0`. They are near-optimal measurable majorants of `Tₙ` and `−Tₙ` in the
definition of the outer expectation. -/
theorem exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {T : ∀ n, Ω n → ℝ} (hT : ∀ n, IsBoundedMap (T n))
    (hlim : Tendsto (fun n => outerExp (μ n) (T n) - innerExp (μ n) (T n)) atTop (𝓝 0)) :
    ∃ L U : ∀ n, Ω n → ℝ, (∀ n, Measurable (L n)) ∧ (∀ n, Measurable (U n)) ∧
      (∀ n, Integrable (L n) (μ n)) ∧ (∀ n, Integrable (U n) (μ n)) ∧
      (∀ n x, L n x ≤ T n x) ∧ (∀ n x, T n x ≤ U n x) ∧
      Tendsto (fun n => ∫ x, (U n x - L n x) ∂μ n) atTop (𝓝 0) := by
  have hmaj : ∀ (n : ℕ) (S : Ω n → ℝ), IsBoundedMap S → ∃ U : Ω n → ℝ, Measurable U ∧
      Integrable U (μ n) ∧ S ≤ U ∧ ∫ x, U x ∂μ n < outerExp (μ n) S + 1 / ((n : ℝ) + 1) := by
    intro n S hS
    obtain ⟨M, hM⟩ := hS.le
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨U, ⟨hU, hUi, hSU⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (majorants_nonempty (μ := μ n) hM)
        (lt_add_of_pos_right (outerExp (μ n) S) hpos)
    exact ⟨U, hU, hUi, hSU, hlt⟩
  choose U hU hUi hTU hUlt using fun n => hmaj n (T n) (hT n)
  choose V hV hVi hTV hVlt using fun n => hmaj n (fun x => -T n x) (hT n).neg
  refine ⟨fun n x => -V n x, U, fun n => (hV n).neg, hU, fun n => (hVi n).neg, hUi,
    fun n x => neg_le.1 (hTV n x), fun n x => hTU n x, ?_⟩
  have hint : ∀ n, ∫ x, (U n x - -V n x) ∂μ n = ∫ x, U n x ∂μ n + ∫ x, V n x ∂μ n := by
    intro n
    simp only [sub_neg_eq_add]
    exact integral_add (hUi n) (hVi n)
  have hup : ∀ n, ∫ x, (U n x - -V n x) ∂μ n ≤
      (outerExp (μ n) (T n) - innerExp (μ n) (T n)) + 2 / ((n : ℝ) + 1) := by
    intro n
    rw [hint n, innerExp]
    have h1 := hUlt n
    have h2 := hVlt n
    have : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    linarith
  have hlow : ∀ n, 0 ≤ ∫ x, (U n x - -V n x) ∂μ n := fun n =>
    integral_nonneg fun x => by
      have h1 := hTU n x
      have h2 := hTV n x
      simp only [Pi.zero_apply] at h1 h2 ⊢
      linarith
  have h2 : Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    simp only [mul_zero] at this
    exact this.congr fun n => by rw [mul_one_div]
  have := hlim.add h2
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hlow hup

/-- **A diagonal sequence**: if `e M n → 0` as `n → ∞` for every `M`, then there are levels
`φ n → ∞` with `e (φ n) n → 0` (library helper). -/
theorem exists_tendsto_atTop_tendsto_diag (e : ℕ → ℕ → ℝ≥0∞)
    (he : ∀ M, Tendsto (e M) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (fun n => e (φ n) n) atTop (𝓝 0) := by
  classical
  have hN : ∀ M : ℕ, ∃ N, ∀ n ≥ N, e M n ≤ ((M : ℝ≥0∞) + 1)⁻¹ := fun M => by
    have hpos : (0 : ℝ≥0∞) < ((M : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by simp)
    exact eventually_atTop.1 ((he M).eventually (ge_mem_nhds hpos))
  choose N hN using hN
  set φ : ℕ → ℕ := fun n => Nat.findGreatest (fun M => N M ≤ n) n with hφ
  have hge : ∀ M, ∀ n ≥ max (N M) M, M ≤ φ n := fun M n hn =>
    Nat.le_findGreatest (le_of_max_le_right hn) (le_of_max_le_left hn)
  have hφN : ∀ n ≥ N 0, N (φ n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun M => N M ≤ n) (Nat.zero_le n) hn
  have hφt : Tendsto φ atTop atTop :=
    tendsto_atTop.2 fun M => eventually_atTop.2 ⟨max (N M) M, hge M⟩
  refine ⟨φ, hφt, ?_⟩
  have hinv : Tendsto (fun n => ((φ n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun n => Nat.le_succ (φ n)) hφt)
    exact h1.congr fun n => by
      simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ => bot_le) ?_
  exact eventually_atTop.2 ⟨N 0, fun n hn => hN (φ n) n (hφN n hn)⟩

/-- The truncation `y ↦ (−M) ∨ (y ∧ M)` of the first coordinate, as a bounded continuous
function on `ℝ¹` (library notation). -/
noncomputable def clipBCF (M : ℝ) : (Fin 1 → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => max (-|M|) (min |M| (y 0)), by fun_prop⟩ (2 * |M|) fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hM := abs_nonneg M
      have ha1 : -|M| ≤ max (-|M|) (min |M| (x 0)) := le_max_left _ _
      have ha2 : max (-|M|) (min |M| (x 0)) ≤ |M| := max_le (by linarith) (min_le_left _ _)
      have hb1 : -|M| ≤ max (-|M|) (min |M| (y 0)) := le_max_left _ _
      have hb2 : max (-|M|) (min |M| (y 0)) ≤ |M| := max_le (by linarith) (min_le_left _ _)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem clipBCF_apply (M : ℝ) (y : Fin 1 → ℝ) : clipBCF M y = max (-|M|) (min |M| (y 0)) := rfl

/-- The truncation at level `M` does not change `t` with `|t| ≤ M`. -/
theorem clipBCF_apply_of_abs_le {M t : ℝ} (h : |t| ≤ M) : clipBCF M (fun _ => t) = t := by
  rw [clipBCF_apply, abs_of_nonneg ((abs_nonneg t).trans h)]
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

/-- **Markov's inequality along a sequence**: if measurable integrable `Dₙ ≥ 0` satisfy
`E Dₙ → 0`, then `μₙ(Dₙ > δ) → 0` for every `δ > 0`. -/
theorem tendsto_measure_lt_of_tendsto_integral {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {D : ∀ n, Ω n → ℝ} (hDm : ∀ n, Measurable (D n))
    (hDi : ∀ n, Integrable (D n) (μ n)) (hD0 : ∀ n x, 0 ≤ D n x)
    (hlim : Tendsto (fun n => ∫ x, D n x ∂μ n) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {x | δ < D n x}) atTop (𝓝 0) := by
  have hbd : ∀ n, μ n {x | δ < D n x} ≤
      ENNReal.ofReal (∫ x, D n x ∂μ n) / ENNReal.ofReal δ := by
    intro n
    calc μ n {x | δ < D n x} ≤ μ n {x | ENNReal.ofReal δ ≤ ENNReal.ofReal (D n x)} :=
          measure_mono fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
      _ ≤ (∫⁻ x, ENNReal.ofReal (D n x) ∂μ n) / ENNReal.ofReal δ :=
          meas_ge_le_lintegral_div (hDm n).ennreal_ofReal.aemeasurable
            (by simpa using hδ) ENNReal.ofReal_ne_top
      _ = _ := by
          rw [ofReal_integral_eq_lintegral_ofReal (hDi n) (Eventually.of_forall (hD0 n))]
  have h1 : Tendsto (fun n => ENNReal.ofReal (∫ x, D n x ∂μ n) / ENNReal.ofReal δ) atTop
      (𝓝 (0 / ENNReal.ofReal δ)) := by
    refine ENNReal.Tendsto.div_const ?_ (Or.inr (by simpa using hδ))
    simpa using ENNReal.tendsto_ofReal hlim
  rw [ENNReal.zero_div] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hbd

end Auxiliary

section StepA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5, step (a), for asymptotically `B'`-measurable estimators** (pp. 563–564).
For a loss `ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`) with `βᵢ : B → ℝᵐ` continuous linear
with coordinates in `B'` and `Kᵢ` compact, convex and symmetric,
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))` whenever `rₙ(Tₙ − κₙ(0))` is
asymptotically `B'`-measurable under `Pₙ,₀`, for every `G` with `b(G) ~ N(0, ‖b ∘ κ̇‖²)`,
`b ∈ B*`, and `βᵢ(G)` measurable. `H` is any real inner product space and `B` any normed
space; neither `rₙ(Tₙ − κₙ(0))` nor `G` need be Borel measurable.

The book extracts weakly converging subnets of the non-measurable statistics. Here they are
replaced by measurable ones (see the module docstring): truncations at levels `Mₙ → ∞` chosen
diagonally, measurable minorants `Vₙ` from asymptotic measurability, bad sets of vanishing
`Pₙ,₀`- and (by contiguity) `Pₙ,ₕ`-probability, then the measurable case
(`lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp`) for the `δ`-thickened sets
`Kᵢ^δ`, and `δ ↓ 0` by Fatou's lemma. -/
theorem lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B} {B' : Submodule ℝ (B →L[ℝ] ℝ)}
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) {m : ℕ} (β : ι → B →L[ℝ] (Fin m → ℝ))
    (hβ : ∀ i (l : Fin m), (ContinuousLinearMap.proj l).comp (β i) ∈ B')
    {K : ι → Set (Fin m → ℝ)} (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : ∀ i, Measurable fun ω => β i (G ω))
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  classical
  -- coordinates `b'ⱼ = proj_l ∘ βᵢ`, `j = (i, l)`
  set c : ι × Fin m → B →L[ℝ] ℝ := fun j => (ContinuousLinearMap.proj j.2).comp (β j.1)
    with hc
  set Φ : B →L[ℝ] (ι × Fin m → ℝ) := ContinuousLinearMap.pi c with hΦ
  set πi : ι → (ι × Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun i =>
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (i, l) with hπ
  have hπΦ : ∀ i y, πi i (Φ y) = β i y := fun i y => by
    ext l
    simp [hπ, hΦ, hc]
  set Z : ∀ n, 𝒳 n → B := fun n x => r n (T n x - κ n 0) with hZ
  -- measurable sandwiches of the truncated coordinates, for every level `M`
  have hsand : ∀ (M : ℕ) (j : ι × Fin m), ∃ L U : ∀ n, 𝒳 n → ℝ, (∀ n, Measurable (L n)) ∧
      (∀ n, Measurable (U n)) ∧ (∀ n, Integrable (L n) (P n 0)) ∧
      (∀ n, Integrable (U n) (P n 0)) ∧
      (∀ n x, L n x ≤ clipBCF M (fun _ => c j (Z n x))) ∧
      (∀ n x, clipBCF M (fun _ => c j (Z n x)) ≤ U n x) ∧
      Tendsto (fun n => ∫ x, (U n x - L n x) ∂P n 0) atTop (𝓝 0) := fun M j =>
    exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp
      (fun n => isBoundedMap_comp (clipBCF M) _)
      (hAM 1 (fun _ => c j) (fun _ => hβ j.1 j.2) (clipBCF M))
  choose L U hLm hUm hLi hUi hLle hUge hgap using hsand
  -- the bad sets
  set A : ℕ → ∀ n, Set (𝒳 n) := fun M n =>
    ⋃ j : ι × Fin m, {x | ((M : ℝ) + 1)⁻¹ < U M j n x - L M j n x} with hA
  have hAm : ∀ M n, MeasurableSet (A M n) := fun M n =>
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ((hUm M j n).sub (hLm M j n))
  have hA0 : ∀ M, Tendsto (fun n => P n 0 (A M n)) atTop (𝓝 0) := by
    intro M
    have hj : ∀ j, Tendsto (fun n => P n 0 {x | ((M : ℝ) + 1)⁻¹ < U M j n x - L M j n x})
        atTop (𝓝 0) := fun j =>
      tendsto_measure_lt_of_tendsto_integral (fun n => (hUm M j n).sub (hLm M j n))
        (fun n => (hUi M j n).sub (hLi M j n))
        (fun n x => sub_nonneg.2 ((hLle M j n x).trans (hUge M j n x))) (hgap M j)
        (by positivity)
    have hsum := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => measure_iUnion_fintype_le _ _
  obtain ⟨φ, hφ, hφA⟩ := exists_tendsto_atTop_tendsto_diag (fun M n => P n 0 (A M n)) hA0
  set V : ∀ n, 𝒳 n → (ι × Fin m → ℝ) := fun n x j => L (φ n) j n x with hV
  have hVm : ∀ n, Measurable (V n) := fun n => measurable_pi_iff.2 fun j => hLm (φ n) j n
  have hAh : ∀ h, Tendsto (fun n => P n h (A (φ n) n)) atTop (𝓝 0) := fun h =>
    hAN.contiguous h atTop le_rfl (fun n => A (φ n) n) (fun n => hAm _ n) hφA
  -- closeness off the bad sets
  have hclose : ∀ n x, x ∉ A (φ n) n → ∀ j, |c j (Z n x)| ≤ φ n →
      |c j (Z n x) - V n x j| ≤ ((φ n : ℝ) + 1)⁻¹ := by
    intro n x hx j hj
    have hxj : ¬ (((φ n : ℝ) + 1)⁻¹ < U (φ n) j n x - L (φ n) j n x) := fun h =>
      hx (mem_iUnion.2 ⟨j, h⟩)
    have h1 := hLle (φ n) j n x
    have h2 := hUge (φ n) j n x
    rw [clipBCF_apply_of_abs_le hj] at h1 h2
    rw [abs_of_nonneg (by simp only [hV]; linarith)]
    simp only [hV]
    linarith [not_lt.1 hxj]
  -- the thickened losses
  have hK0 : ∀ i, ∃ R : ℝ, ∀ y ∈ K i, ‖y‖ ≤ R := fun i => (hKc i).isBounded.exists_norm_le
  choose R hR using hK0
  set d : ℕ → H → (ι × Fin m → ℝ) := fun n h => Φ (r n (κ n h - κ n 0)) with hd
  have hdlim : ∀ h, Tendsto (fun n => d n h) atTop (𝓝 (Φ (κdot h))) := fun h =>
    (Φ.continuous.tendsto _).comp (hRP h)
  have hinv : Tendsto (fun n => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hφ))
  set W : ℝ≥0∞ := ∑ i, (w i : ℝ≥0∞) with hW
  have hWtop : W ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top
  have hthick : ∀ δ : ℝ, 0 < δ →
      ∫⁻ ω, cylinderLoss w β (fun i => Metric.cthickening δ (K i)) (G ω) ∂μ ≤
        minimaxRisk P κ r T (cylinderLoss w β K) := by
    intro δ hδ
    set K' : ι → Set (Fin m → ℝ) := fun i => Metric.cthickening δ (K i) with hK'
    have key := lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp
      (B := ι × Fin m → ℝ) (E := Fin m → ℝ) hAN
      (κ := fun n h => Φ (r n (κ n h))) (κdot := Φ.comp κdot) (r := fun _ => LinearMap.id)
      (fun h => ((Φ.continuous.tendsto _).comp (hRP h)).congr fun n => by simp [map_sub])
      (T := fun n x => V n x + Φ (r n (κ n 0))) w πi (K := K')
      (fun n i => by
        have : (fun x => πi i ((LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
            (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n 0))))) = fun x => πi i (V n x) := by
          funext x
          simp
        rw [this]
        exact (πi i).continuous.measurable.comp (hVm n))
      (G := fun ω => Φ (G ω)) (fun i => by simpa only [hπΦ] using hGm i)
      (fun b => by simpa [ContinuousLinearMap.comp_assoc] using hGlaw (b.comp Φ))
      (fun i => (hKc i).cthickening) (fun i => (hKv i).cthickening δ)
      (fun i y hy => neg_mem_cthickening (hKs i) hy)
    have hlhs : ∀ ω, cylinderLoss w πi K' (Φ (G ω)) = cylinderLoss w β K' (G ω) := fun ω => by
      simp only [cylinderLoss, hπΦ]
    simp only [hlhs] at key
    refine key.trans ?_
    unfold minimaxRisk
    refine iSup_mono fun I => ?_
    set a : ℕ → ℝ≥0∞ := fun n =>
      ⨆ h ∈ I, ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h with ha
    set b : ℕ → ℝ≥0∞ := fun n => ∑ h ∈ I, W * P n h (A (φ n) n) with hb
    have hb0 : Tendsto b atTop (𝓝 0) := by
      have := tendsto_finsetSum I fun h (_ : h ∈ I) =>
        ENNReal.Tendsto.const_mul (hAh h) (Or.inr hWtop)
      simpa using this
    -- the eventual pointwise comparison
    have hev : ∀ᶠ n in atTop, ∀ h ∈ I, ∀ x,
        cylinderLoss w πi K' ((LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
          (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n h)))) ≤
          cylinderLoss w β K (r n (T n x - κ n h)) + (A (φ n) n).indicator (fun _ => W) x := by
      have h1 : ∀ᶠ n in atTop, ((φ n : ℝ) + 1)⁻¹ ≤ δ := hinv.eventually (ge_mem_nhds hδ)
      have h2 : ∀ h ∈ I, ∀ᶠ n in atTop, ∀ i, R i + ‖d n h‖ ≤ φ n := by
        intro h _
        have hd1 : ∀ᶠ n in atTop, ‖d n h‖ ≤ ‖Φ (κdot h)‖ + 1 :=
          (hdlim h).norm.eventually (ge_mem_nhds (lt_add_one _))
        have hφ1 : ∀ᶠ n in atTop, (∑ i, |R i|) + (‖Φ (κdot h)‖ + 1) ≤ (φ n : ℝ) :=
          (tendsto_natCast_atTop_atTop.comp hφ).eventually_ge_atTop _
        filter_upwards [hd1, hφ1] with n hn1 hn2 i
        have : R i ≤ ∑ i, |R i| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i))
        linarith
      filter_upwards [h1, (eventually_all_finset I).2 h2] with n hn1 hn2 h hh x
      by_cases hx : x ∈ A (φ n) n
      · rw [indicator_of_mem hx]
        refine le_trans ?_ le_add_self
        refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right zero_le ?_
        exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
      · rw [indicator_of_notMem hx, add_zero]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
        set y : ι × Fin m → ℝ := Φ (Z n x) with hy
        have hE1 : (LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
            (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n h))) = V n x - d n h := by
          simp only [LinearMap.id_apply, hd, map_sub]
          abel
        have hE2 : β i (r n (T n x - κ n h)) = πi i (y - d n h) := by
          rw [← hπΦ, hy, hd, hZ, ← map_sub, ← map_sub]
          congr 2
          abel_nf
        rw [hE1, hE2]
        by_cases hyK : πi i (y - d n h) ∈ K i
        · have hmem : πi i (V n x - d n h) ∈ K' i := by
            refine Metric.mem_cthickening_of_dist_le _ _ δ _ hyK ?_
            refine (dist_pi_le_iff hδ.le).2 fun l => ?_
            have hcoord : ∀ z : ι × Fin m → ℝ, πi i z l = z (i, l) := fun z => by simp [hπ]
            rw [hcoord, hcoord, Real.dist_eq]
            have hyj : y (i, l) = c (i, l) (Z n x) := by simp [hy, hΦ]
            have hVj : |c (i, l) (Z n x)| ≤ φ n := by
              have hb1 : |y (i, l) - d n h (i, l)| ≤ R i := by
                have := norm_le_pi_norm (πi i (y - d n h)) l
                rw [hcoord, Pi.sub_apply, Real.norm_eq_abs] at this
                exact this.trans (hR i _ hyK)
              have hb2 : |d n h (i, l)| ≤ ‖d n h‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (d n h) (i, l)
              rw [← hyj]
              calc |y (i, l)| = |(y (i, l) - d n h (i, l)) + d n h (i, l)| := by ring_nf
                _ ≤ |y (i, l) - d n h (i, l)| + |d n h (i, l)| := abs_add_le _ _
                _ ≤ R i + ‖d n h‖ := add_le_add hb1 hb2
                _ ≤ φ n := hn2 h hh i
            calc |(V n x - d n h) (i, l) - (y - d n h) (i, l)| =
                  |c (i, l) (Z n x) - V n x (i, l)| := by
                  rw [Pi.sub_apply, Pi.sub_apply, ← hyj, abs_sub_comm]
                  ring_nf
              _ ≤ ((φ n : ℝ) + 1)⁻¹ := hclose n x hx (i, l) hVj
              _ ≤ δ := hn1
          rw [indicator_of_notMem (notMem_compl_iff.2 hmem)]
          exact zero_le
        · rw [indicator_of_mem (show πi i (y - d n h) ∈ (K i)ᶜ from hyK)]
          exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    calc liminf (fun n => ⨆ h ∈ I, ∫⁻ x, cylinderLoss w πi K'
          ((fun _ => (LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)) n
            ((fun n x => V n x + Φ (r n (κ n 0))) n x - (fun n h => Φ (r n (κ n h))) n h))
          ∂P n h) atTop ≤ liminf (a + b) atTop := by
          refine liminf_le_liminf (hev.mono fun n hn => ?_)
          refine iSup₂_le fun h hh => ?_
          calc _ ≤ ∫⁻ x, (cylinderLoss w β K (r n (T n x - κ n h)) +
                (A (φ n) n).indicator (fun _ => W) x) ∂P n h := lintegral_mono (hn h hh)
            _ = ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h +
                W * P n h (A (φ n) n) := by
                rw [lintegral_add_right _ (measurable_const.indicator (hAm _ n)),
                  lintegral_indicator_const (hAm _ n)]
            _ ≤ a n + b n := add_le_add
                (le_iSup₂ (f := fun h (_ : h ∈ I) =>
                  ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h) h hh)
                (Finset.single_le_sum (f := fun h => W * P n h (A (φ n) n))
                  (fun _ _ => zero_le) hh)
      _ = liminf a atTop := ENNReal.liminf_add_of_right_tendsto_zero hb0 a
  -- `δ ↓ 0` by Fatou's lemma
  set f : ℕ → Ω' → ℝ≥0∞ := fun k ω =>
    cylinderLoss w β (fun i => Metric.cthickening (1 / ((k : ℝ) + 1)) (K i)) (G ω) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_one.indicator Metric.isClosed_cthickening.measurableSet.compl).comp (hGm i))
  have hpt : ∀ ω, Tendsto (fun k => f k ω) atTop (𝓝 (cylinderLoss w β K (G ω))) := by
    intro ω
    have hi : ∀ i, ∀ᶠ k : ℕ in atTop,
        (K i)ᶜ.indicator (1 : (Fin m → ℝ) → ℝ≥0∞) (β i (G ω)) =
          (Metric.cthickening (1 / ((k : ℝ) + 1)) (K i))ᶜ.indicator 1 (β i (G ω)) := by
      intro i
      by_cases hyK : β i (G ω) ∈ K i
      · refine Eventually.of_forall fun k => ?_
        rw [indicator_of_notMem (notMem_compl_iff.2 hyK),
          indicator_of_notMem (notMem_compl_iff.2 (Metric.self_subset_cthickening _ hyK))]
      · have hcl : β i (G ω) ∉ closure (K i) := by rwa [(hKc i).isClosed.closure_eq]
        rw [Metric.closure_eq_iInter_cthickening] at hcl
        simp only [mem_iInter, not_forall] at hcl
        obtain ⟨δ, hδ, hδK⟩ := hcl
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (ge_mem_nhds hδ)] with k hk
        rw [indicator_of_mem (show β i (G ω) ∈ (K i)ᶜ from hyK),
          indicator_of_mem (show β i (G ω) ∈ (Metric.cthickening (1 / ((k : ℝ) + 1)) (K i))ᶜ
            from fun h => hδK (Metric.cthickening_mono hk _ h))]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.2 hi] with k hk
    simp only [hf, cylinderLoss]
    exact Finset.sum_congr rfl fun i _ => by rw [hk i]
  calc ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ = ∫⁻ ω, liminf (fun k => f k ω) atTop ∂μ :=
        lintegral_congr fun ω => ((hpt ω).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ ω, f k ω ∂μ) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
        hthick _ (by positivity))

end StepA

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5** (p. 563) for asymptotically `B'`-measurable estimators, in the form of
`minimaxRisk`: for asymptotically normal experiments, regular parameters, a Borel measurable
`G` with a tight law and `b(G) ~ N(0, ‖b ∘ κ̇‖²)` for `b ∈ B*`, an estimator sequence with
`rₙ(Tₙ − κₙ(0))` asymptotically `B'`-measurable under `Pₙ,₀`, and a `τ(B')`-subconvex `ℓ`,
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`. `H` is any real inner product
space and `B` any normed space; `B'` need not separate points. Step (a) is
`lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor`, step (b)
`lintegral_le_minimaxRisk_of_cylinder_of_isSeparable` on a separable set carrying the law of
`G`. -/
theorem lintegral_le_minimaxRisk_of_asymptoticallyMeasurableFor
    (B' : Submodule ℝ (B →L[ℝ] ℝ))
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGt : IsTightMeasureSet {μ.map G})
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ℓ : B → ℝ} (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) := by
  obtain ⟨S, hS, hGS⟩ := exists_isSeparable_ae_mem_of_isTight hGm hGt
  refine lintegral_le_minimaxRisk_of_cylinder_of_isSeparable B' hGm hS hGS
    (fun ι _ w m β K hβ hKc hKv hKs => ?_) hℓ
  exact lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor hAN hRP hAM w β hβ
    hKc hKv hKs (fun i => (β i).continuous.measurable.comp hGm) hGlaw

/-- **Theorem 3.12.5 (minimax theorem)** (p. 563) with `G` as in `IsKappaGaussian`: for every
asymptotically `B'`-measurable estimator sequence and every `τ(B')`-subconvex loss,
`sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h))) ≥ E ℓ(G)`. Compared with
`MinimaxTheoremStatement`, the hypotheses that `B'` separates the points of `B` and that `μ` is
a probability measure are dropped (the first is not used, the second follows from the Gaussian
marginals). Compared with `minimax_of_isTight`, measurability of each `b(rₙ(Tₙ − κₙ(0)))`,
`b ∈ B'`, is weakened to the book's asymptotic `B'`-measurability. -/
theorem minimax_of_asymptoticallyMeasurableFor {P : ∀ n, H → Measure (𝒳 n)}
    (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (hG : IsKappaGaussian κdot G μ)
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  have := hP
  exact lintegral_le_minimaxRisk_of_asymptoticallyMeasurableFor B' hAN hRP hAM hG.1 hG.2.1
    hG.2.2 hℓ

variable (H B 𝒳) in
/-- **Theorem 3.12.5 (minimax theorem)** (p. 563), the book's statement
`MinimaxTheoremStatement`, proved: for asymptotically normal experiments, regular parameters, a
tight Borel measurable Gaussian `G` as in the convolution theorem, every asymptotically
`B'`-measurable estimator sequence (`B'` a subspace of `B*` separating points) and every
`τ(B')`-subconvex loss, `sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h))) ≥ E ℓ(G)`, for any
real inner product space `H` and any normed space `B` with its Borel σ-field. -/
theorem minimaxTheoremStatement : MinimaxTheoremStatement H B 𝒳 := by
  intro P hP κ κdot r T B' _ Ω' _ μ G ℓ hAN hRP _ hG hAM hℓ
  exact minimax_of_asymptoticallyMeasurableFor hP hAN hRP hG hAM hℓ

end Theorem

section Example

/-- The sample space `ℝ × Bool` with the σ-field generated by the first coordinate only: the
second coordinate is not observable (library notation, for the non-vacuity example below). -/
def Minimax.FirstCoordSample : Type := ℝ × Bool

open Minimax

/-- The observable first coordinate. -/
def Minimax.FirstCoordSample.fst (p : FirstCoordSample) : ℝ := Prod.fst (α := ℝ) (β := Bool) p

/-- The unobservable second coordinate. -/
def Minimax.FirstCoordSample.snd (p : FirstCoordSample) : Bool :=
  Prod.snd (α := ℝ) (β := Bool) p

/-- The point `(x, b)`. -/
def Minimax.FirstCoordSample.mk (x : ℝ) (b : Bool) : FirstCoordSample := (x, b)

instance Minimax.FirstCoordSample.instMeasurableSpace :
    MeasurableSpace Minimax.FirstCoordSample :=
  MeasurableSpace.comap FirstCoordSample.fst inferInstance

/-- The embedding `x ↦ (x, true)`. -/
def Minimax.FirstCoordSample.embed (x : ℝ) : FirstCoordSample := FirstCoordSample.mk x true

theorem Minimax.FirstCoordSample.measurable_fst : Measurable FirstCoordSample.fst :=
  measurable_iff_comap_le.2 le_rfl

theorem Minimax.FirstCoordSample.measurable_embed : Measurable FirstCoordSample.embed := by
  intro s hs
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  exact hA

theorem Minimax.FirstCoordSample.fst_embed (x : ℝ) :
    FirstCoordSample.fst (FirstCoordSample.embed x) = x := rfl

/-- The Gaussian shift `N(h, 1)` carried to `FirstCoordSample` by `x ↦ (x, true)`. -/
noncomputable def Minimax.coarseGaussianShift (h : ℝ) : Measure FirstCoordSample :=
  (gaussianReal h 1).map FirstCoordSample.embed

instance Minimax.coarseGaussianShift.instIsProbabilityMeasure (h : ℝ) :
    IsProbabilityMeasure (coarseGaussianShift h) := by
  unfold coarseGaussianShift
  infer_instance

theorem Minimax.coarseGaussianShift_eq_withDensity (h : ℝ) :
    coarseGaussianShift h = (coarseGaussianShift 0).withDensity
      fun p => ENNReal.ofReal (Real.exp (h * FirstCoordSample.fst p - h ^ 2 / 2)) := by
  have hac : gaussianReal h 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous h one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hwd : gaussianReal h 1 = (gaussianReal 0 1).withDensity
      fun x => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2)) := by
    rw [← withDensity_congr_ae (rnDeriv_gaussianReal_shift h),
      Measure.withDensity_rnDeriv_eq _ _ hac]
  have hDm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2)) := by
    fun_prop
  ext s hs
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have hpre : FirstCoordSample.embed ⁻¹' (FirstCoordSample.fst ⁻¹' A) = A := rfl
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, coarseGaussianShift, coarseGaussianShift,
    Measure.map_apply FirstCoordSample.measurable_embed hs, hpre,
    lintegral_map (f := fun a : FirstCoordSample => (FirstCoordSample.fst ⁻¹' A).indicator
      (fun a => ENNReal.ofReal (Real.exp (h * a.fst - h ^ 2 / 2))) a)
      ((hDm.comp FirstCoordSample.measurable_fst).indicator hs)
      FirstCoordSample.measurable_embed, hwd, withDensity_apply _ hA, ← lintegral_indicator hA]
  rfl

/-- The coarse Gaussian shift experiments are asymptotically normal (p. 559), with
`Δₙ,ₕ(x, b) = hx`. -/
theorem Minimax.asymptoticallyNormal_coarseGaussianShift :
    AsymptoticallyNormal (fun (_ : ℕ) (h : ℝ) => coarseGaussianShift h) := by
  refine asymptoticallyNormal_of_ae_eq_exp (fun _ h p => h * FirstCoordSample.fst p)
    (fun n h => ?_) fun k hs => ?_
  · have hDm : Measurable fun p : FirstCoordSample =>
        ENNReal.ofReal (Real.exp (h * FirstCoordSample.fst p - h ^ 2 / 2)) :=
      (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (h * x - h ^ 2 / 2))).comp
        FirstCoordSample.measurable_fst
    have hrn := Measure.rnDeriv_withDensity (coarseGaussianShift 0) hDm
    rw [← coarseGaussianShift_eq_withDensity] at hrn
    filter_upwards [hrn] with p hp
    rw [likelihoodRatio, hp, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs,
      sq_abs]
  · have hm : Measurable fun (x : ℝ) (j : Fin k) => hs j * x :=
      measurable_pi_iff.2 fun j => measurable_const.mul measurable_id
    have hm' : Measurable fun (p : FirstCoordSample) (j : Fin k) =>
        hs j * FirstCoordSample.fst p := hm.comp FirstCoordSample.measurable_fst
    refine ⟨(gaussianReal 0 1).map fun x j => hs j * x, inferInstance,
      fun f => ?_, fun a => ?_⟩
    · have hc : outerExp (coarseGaussianShift 0)
          (fun p => f fun j => hs j * FirstCoordSample.fst p) =
          ∫ y, f y ∂((gaussianReal 0 1).map fun x j => hs j * x) := by
        rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp hm'),
          integral_map hm.aemeasurable f.continuous.aestronglyMeasurable, coarseGaussianShift]
        exact integral_map FirstCoordSample.measurable_embed.aemeasurable
          (f.continuous.measurable.comp hm').aestronglyMeasurable
      exact tendsto_const_nhds.congr fun _ => hc.symm
    · have hsum : Measurable fun y : Fin k → ℝ => ∑ j, a j * y j := by fun_prop
      rw [Measure.map_map hsum hm]
      have heq : ((fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ fun x j => hs j * x) =
          fun x => (∑ j, a j * hs j) * x := by
        funext x
        simp only [Function.comp_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      ext
      simp [Real.norm_eq_abs, sq_abs, smul_eq_mul]

/-- The estimator `Tₙ(x, b) = x + 1{b}/(n + 1)`: it depends on the unobservable coordinate `b`
(library notation). -/
noncomputable def Minimax.coarseEstimator (n : ℕ) (p : FirstCoordSample) : ℝ :=
  FirstCoordSample.fst p + if FirstCoordSample.snd p then ((n : ℝ) + 1)⁻¹ else 0

/-- `Tₙ` is not measurable: its measurability would make `{b = true}` measurable, but every
measurable set of `FirstCoordSample` is a union of fibres `{x} × Bool`. -/
theorem Minimax.not_measurable_coarseEstimator (n : ℕ) : ¬ Measurable (coarseEstimator n) := by
  intro hT
  have hD : Measurable fun p => coarseEstimator n p - FirstCoordSample.fst p :=
    hT.sub FirstCoordSample.measurable_fst
  have hS := hD (measurableSet_singleton ((n : ℝ) + 1)⁻¹)
  obtain ⟨A, -, hA⟩ := MeasurableSpace.measurableSet_comap.1 hS
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h1 : FirstCoordSample.mk 0 true ∈ FirstCoordSample.fst ⁻¹' A := by
    rw [hA]
    show coarseEstimator n (FirstCoordSample.mk 0 true) -
      (FirstCoordSample.mk 0 true).fst ∈ ({((n : ℝ) + 1)⁻¹} : Set ℝ)
    rw [mem_singleton_iff]
    simp [coarseEstimator, FirstCoordSample.fst, FirstCoordSample.snd, FirstCoordSample.mk]
  have h2 : FirstCoordSample.mk 0 false ∈ FirstCoordSample.fst ⁻¹' A := h1
  rw [hA] at h2
  have h3 : coarseEstimator n (FirstCoordSample.mk 0 false) -
      (FirstCoordSample.mk 0 false).fst = ((n : ℝ) + 1)⁻¹ := h2
  simp [coarseEstimator, FirstCoordSample.fst, FirstCoordSample.snd, FirstCoordSample.mk] at h3
  exact hpos h3.symm

/-- `Tₙ − 0` is asymptotically `B*`-measurable (p. 563) under the coarse Gaussian shift: for
`f(y) = g(b₁y, …, bₖy)`, `E* f(Tₙ) − E_* f(Tₙ) ≤ E |f(x + 1/(n + 1)) − f(x)| → 0`; the bound
uses that each fibre `{x} × Bool` is an atom. -/
theorem Minimax.asymptoticallyMeasurableFor_coarseEstimator :
    AsymptoticallyMeasurableFor (⊤ : Submodule ℝ (ℝ →L[ℝ] ℝ)) (fun _ => coarseGaussianShift 0)
      (fun n p => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0)) := by
  intro k b _ g
  set F : ℝ → ℝ := fun y => g fun j => b j y with hF
  have hFc : Continuous F := g.continuous.comp (continuous_pi fun j => (b j).continuous)
  have hFb : ∀ y, |F y| ≤ ‖g‖ := fun y => by
    rw [← Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hc
  have hval : ∀ n p, F ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0)) =
      F (FirstCoordSample.fst p) ∨
      F ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0)) =
      F (FirstCoordSample.fst p + c n) := by
    intro n p
    simp only [LinearMap.id_apply, sub_zero, coarseEstimator]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl (by rw [add_zero])
  have hTb : ∀ n, IsBoundedMap fun p =>
      g fun j => b j ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0)) := fun n =>
    isBoundedMap_comp g _
  set u : ℕ → FirstCoordSample → ℝ := fun n p =>
    max (F (FirstCoordSample.fst p)) (F (FirstCoordSample.fst p + c n)) with hu
  set v : ℕ → FirstCoordSample → ℝ := fun n p =>
    min (F (FirstCoordSample.fst p)) (F (FirstCoordSample.fst p + c n)) with hv
  have hum : ∀ n, Measurable (u n) := fun n =>
    ((hFc.measurable.comp FirstCoordSample.measurable_fst).max
      (hFc.measurable.comp (FirstCoordSample.measurable_fst.add_const _)))
  have hvm : ∀ n, Measurable (v n) := fun n =>
    ((hFc.measurable.comp FirstCoordSample.measurable_fst).min
      (hFc.measurable.comp (FirstCoordSample.measurable_fst.add_const _)))
  have hbd : ∀ n p, |u n p| ≤ ‖g‖ ∧ |v n p| ≤ ‖g‖ := fun n p =>
    ⟨abs_le.2 ⟨le_max_of_le_left (abs_le.1 (hFb _)).1, max_le (abs_le.1 (hFb _)).2
        (abs_le.1 (hFb _)).2⟩,
      abs_le.2 ⟨le_min (abs_le.1 (hFb _)).1 (abs_le.1 (hFb _)).1,
        min_le_of_left_le (abs_le.1 (hFb _)).2⟩⟩
  have hui : ∀ n, Integrable (u n) (coarseGaussianShift 0) := fun n =>
    Integrable.of_bound (hum n).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hbd n p).1)
  have hvi : ∀ n, Integrable (v n) (coarseGaussianShift 0) := fun n =>
    Integrable.of_bound (hvm n).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hbd n p).2)
  have hup : ∀ n, outerExp (coarseGaussianShift 0) (fun p =>
      g fun j => b j ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0))) ≤
      ∫ p, u n p ∂coarseGaussianShift 0 := fun n =>
    outerExp_le_integral (hTb n) (hum n) (hui n) fun p => by
      rcases hval n p with h | h
      · exact h.le.trans (le_max_left _ _)
      · exact h.le.trans (le_max_right _ _)
  have hlow : ∀ n, ∫ p, v n p ∂coarseGaussianShift 0 ≤ innerExp (coarseGaussianShift 0)
      (fun p => g fun j => b j ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - 0))) := by
    intro n
    have := outerExp_le_integral (μ := coarseGaussianShift 0) (hTb n).neg (hvm n).neg
      (hvi n).neg fun p => by
        simp only [Pi.neg_apply, neg_le_neg_iff]
        rcases hval n p with h | h
        · exact (min_le_left _ _).trans h.symm.le
        · exact (min_le_right _ _).trans h.symm.le
    simp only [Pi.neg_apply, integral_neg] at this
    rw [innerExp]
    linarith
  have hgap : Tendsto (fun n => ∫ x, |F (x + c n) - F x| ∂gaussianReal 0 1) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := gaussianReal 0 1)
      (F := fun n x => |F (x + c n) - F x|) (f := fun _ => 0) (fun _ => 2 * ‖g‖)
      (fun n => (continuous_abs.comp ((hFc.comp (continuous_id.add continuous_const)).sub
        hFc)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        calc |F (x + c n) - F x| ≤ |F (x + c n)| + |F x| := abs_sub _ _
          _ ≤ 2 * ‖g‖ := by linarith [hFb (x + c n), hFb x])
      (Eventually.of_forall fun x => by
        have hc0 : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
          fun n => one_div _
        have : Tendsto (fun n => F (x + c n)) atTop (𝓝 (F x)) := by
          have := (hFc.tendsto (x + 0)).comp (tendsto_const_nhds.add hc0)
          simp only [add_zero] at this
          exact this
        simpa using (this.sub_const (F x)).abs)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap (fun n => ?_)
    (fun n => ?_)
  · exact sub_nonneg.2 (innerExp_le_outerExp (hTb n))
  · have heq : ∫ p, u n p ∂coarseGaussianShift 0 - ∫ p, v n p ∂coarseGaussianShift 0 =
        ∫ x, |F (x + c n) - F x| ∂gaussianReal 0 1 := by
      rw [← integral_sub (hui n) (hvi n), coarseGaussianShift,
        integral_map (f := fun p => u n p - v n p) FirstCoordSample.measurable_embed.aemeasurable
          ((hum n).sub (hvm n)).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hu, hv, FirstCoordSample.fst_embed, max_sub_min_eq_abs']
      exact abs_sub_comm _ _
    linarith [hup n, hlow n]

/-- Non-vacuity of `minimaxTheoremStatement` and `minimax_of_asymptoticallyMeasurableFor` beyond
measurable estimators: in the coarse Gaussian shift on `FirstCoordSample` (asymptotically
normal) with `κₙ(h) = h`, `rₙ = id`, `B' = B*`, `ℓ = |·|` and the estimators
`Tₙ(x, b) = x + 1{b}/(n + 1)`, which are not measurable but are asymptotically measurable, the
local minimax risk is at least `E|N(0, 1)| > 0`. -/
example : (∀ n, ¬ Measurable (coarseEstimator n)) ∧
    0 < ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ∧
    ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ≤ ⨆ I : Finset ℝ, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ p, ENNReal.ofReal |(LinearMap.id : ℝ →ₗ[ℝ] ℝ) (coarseEstimator n p - h)|
        ∂coarseGaussianShift h) atTop := by
  refine ⟨not_measurable_coarseEstimator, ?_, ?_⟩
  · have hm : Measurable fun ω : ℝ => ENNReal.ofReal |ω| :=
      ENNReal.measurable_ofReal.comp continuous_abs.measurable
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun ω : ℝ => ENNReal.ofReal |ω|) = {0}ᶜ := by
      ext ω
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos,
        mem_compl_iff, mem_singleton_iff]
    rw [hsupp]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [measure_compl (measurableSet_singleton 0) (by simp), Real.volume_singleton,
      Real.volume_univ] at this
    simp at this
  · exact minimaxTheoremStatement ℝ ℝ (fun _ => FirstCoordSample)
      (fun _ h => coarseGaussianShift h) (fun _ _ => inferInstance) (fun _ h => h)
      (ContinuousLinearMap.id ℝ ℝ) (fun _ => LinearMap.id) coarseEstimator ⊤
      (fun y hy => ⟨ContinuousLinearMap.id ℝ ℝ, Submodule.mem_top, hy⟩) ℝ (gaussianReal 0 1)
      id (fun y => |y|) asymptoticallyNormal_coarseGaussianShift (fun h => by simp)
      inferInstance isKappaGaussian_id_gaussianReal
      asymptoticallyMeasurableFor_coarseEstimator
      (weakSubconvex_top_iff_subconvex.2 subconvex_abs)

end Example

end EmpiricalProcess
