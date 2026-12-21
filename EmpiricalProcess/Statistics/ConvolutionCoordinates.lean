/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimaxAsymptotic

/-!
# Weighted coordinates in `ℓ²` and measurable approximation of weakly convergent maps

Auxiliary results for the convolution theorem (van der Vaart and Wellner (2023), Theorem 3.12.2,
p. 561) for nonseparable `B` and non-measurable estimators
(`EmpiricalProcess.Statistics.ConvolutionGeneral`). A sequence `a` of continuous linear
functionals on a normed space `B` defines a continuous linear map `Ψ : B → ℓ²`,
`(Ψ y)ₖ = 2⁻ᵏ aₖ(y) / (‖aₖ‖ + 1)`. If `Zₙ ⇝ L` in `B` (in the sense of Hoffmann-Jørgensen, with
`Zₙ` arbitrary maps), then there are Borel measurable `Yₙ` in `ℓ²` with
`‖Yₙ − Ψ(Zₙ)‖ → 0` in outer probability.

## Main declarations

* `secondCountableTopology_lpTwo`: `ℓ² = lp (fun _ : ℕ => ℝ) 2` is second countable (its
  finitely supported sequences are dense).
* `weightedCoordMap a : B →L[ℝ] ℓ²` and `weightedCoord a k`, its coordinates.
* `truncL2 K v`: the finitely supported sequence `(v₀, …, v_{K−1}, 0, …)`;
  `norm_sub_truncL2_le` bounds the distance to it.
* `exists_tendsto_atTop_tendsto_diag_of_eventually_le`: a diagonal sequence.
* `exists_measurable_approx_weightedCoordMap`: the measurable approximation.

## Route

For a level `K`, asymptotic measurability of `Zₙ` (Lemma 1.3.8 (i), p. 20) gives measurable
sandwiches of the truncated coordinates `(−K) ∨ (2⁻ᵏ aₖ Zₙ ∧ K)`, `k < K`, and of a continuous
ramp of `‖Zₙ‖` that equals one where `‖Zₙ‖ ≥ K`. Outside the measurable set where some sandwich
has a large gap or the upper sandwich of the ramp is at least one, `‖Zₙ‖ < K` and the lower
sandwiches of the coordinates are within `2⁻ᵏ/(K + 1)` of the coordinates, so the truncated
sequence of lower sandwiches is within `√(2((K + 1)⁻² + 2⁻ᴷ K²))` of `Ψ(Zₙ)`. The probability
of the bad set is eventually at most `∫ ramp_K dL + (K + 1)⁻¹`, which tends to zero; a diagonal
choice of levels `Kₙ → ∞` finishes the proof.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

section LpTwo

/-- The finitely supported sequences span a dense subspace of `ℓ²`. -/
theorem univ_subset_closure_span_lpSingle :
    (univ : Set (lp (fun _ : ℕ => ℝ) 2)) ⊆
      closure (Submodule.span ℝ (range fun k : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 k 1) :
        Set (lp (fun _ : ℕ => ℝ) 2)) := by
  intro f _
  have hs := (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) ENNReal.ofNat_ne_top f)
  refine mem_closure_of_tendsto hs.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine Submodule.sum_mem _ fun k _ => ?_
  have : lp.single 2 k (f k) = f k • lp.single (E := fun _ : ℕ => ℝ) 2 k 1 := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- `ℓ²` is second countable. -/
instance secondCountableTopology_lpTwo : SecondCountableTopology (lp (fun _ : ℕ => ℝ) 2) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 2) := by
    rw [← TopologicalSpace.isSeparable_univ_iff]
    exact ((countable_range _).isSeparable.span).closure.mono univ_subset_closure_span_lpSingle
  exact UniformSpace.secondCountable_of_separable _

noncomputable local instance measurableSpace_lpTwo_convCoord1 :
    MeasurableSpace (lp (fun _ : ℕ => ℝ) 2) := borel _

local instance borelSpace_lpTwo_convCoord1 : BorelSpace (lp (fun _ : ℕ => ℝ) 2) := ⟨rfl⟩

/-- The finitely supported sequence `(v₀, …, v_{K−1}, 0, 0, …)` in `ℓ²`. -/
noncomputable def truncL2 (K : ℕ) (v : ℕ → ℝ) : lp (fun _ : ℕ => ℝ) 2 :=
  ∑ k ∈ Finset.range K, lp.single 2 k (v k)

theorem truncL2_apply (K : ℕ) (v : ℕ → ℝ) (j : ℕ) :
    truncL2 K v j = if j < K then v j else 0 := by
  simp only [truncL2, FunLike.coe_sum, Finset.sum_apply, lp.single_apply]
  by_cases hj : j < K
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : j ≠ k := fun h => hj (h ▸ Finset.mem_range.1 hk)
    simp [this]

/-- `truncL2 K v` depends measurably on `v`. -/
theorem measurable_truncL2 {α : Type*} [MeasurableSpace α] (K : ℕ) {v : ℕ → α → ℝ}
    (hv : ∀ k, Measurable (v k)) : Measurable fun x => truncL2 K fun k => v k x := by
  simp only [truncL2]
  refine Finset.measurable_sum _ fun k _ => ?_
  have : (fun x => lp.single 2 k (v k x)) =
      fun x => v k x • lp.single (E := fun _ : ℕ => ℝ) 2 k 1 := by
    funext x
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [this]
  exact (hv k).smul_const _

/-- A finite sum of the weights `2⁻ᵏ` is at most two. -/
theorem sum_half_pow_le_two (s : Finset ℕ) : ∑ k ∈ s, (1 / 2 : ℝ) ^ k ≤ 2 := by
  calc ∑ k ∈ s, (1 / 2 : ℝ) ^ k ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
        Summable.sum_le_tsum s (fun _ _ => by positivity) summable_geometric_two
    _ = 2 := tsum_geometric_two

/-- **Distance to a truncation**: if `(fₖ − vₖ)² ≤ 2⁻ᵏ η` for `k < K` and `fₖ² ≤ 2⁻ᵏ η` for
`k ≥ K`, then `‖f − truncL2 K v‖ ≤ √(2η)`. -/
theorem norm_sub_truncL2_le (f : lp (fun _ : ℕ => ℝ) 2) (v : ℕ → ℝ) (K : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (h1 : ∀ k < K, (f k - v k) ^ 2 ≤ (1 / 2 : ℝ) ^ k * η)
    (h2 : ∀ k, K ≤ k → f k ^ 2 ≤ (1 / 2 : ℝ) ^ k * η) :
    ‖f - truncL2 K v‖ ≤ √(2 * η) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (Real.sqrt_nonneg _) fun s => ?_
  have h22 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h22, Real.rpow_natCast]
  rw [Real.sq_sqrt (by positivity)]
  have hterm : ∀ k, ‖(f - truncL2 K v) k‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k * η := by
    intro k
    rw [FunLike.coe_sub, Pi.sub_apply, truncL2_apply, Real.norm_eq_abs, sq_abs]
    split_ifs with hk
    · exact h1 k hk
    · simpa using h2 k (not_lt.1 hk)
  calc ∑ k ∈ s, ‖(f - truncL2 K v) k‖ ^ 2 ≤ ∑ k ∈ s, (1 / 2 : ℝ) ^ k * η :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k ∈ s, (1 / 2 : ℝ) ^ k) * η := by rw [Finset.sum_mul]
    _ ≤ 2 * η := mul_le_mul_of_nonneg_right (sum_half_pow_le_two s) hη

end LpTwo

section WeightedCoord

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The `k`-th weighted coordinate `2⁻ᵏ aₖ / (‖aₖ‖ + 1)` of a sequence of functionals. -/
noncomputable def weightedCoord (a : ℕ → StrongDual ℝ B) (k : ℕ) : StrongDual ℝ B :=
  ((1 / 2 : ℝ) ^ k / (‖a k‖ + 1)) • a k

theorem norm_weightedCoord_le (a : ℕ → StrongDual ℝ B) (k : ℕ) :
    ‖weightedCoord a k‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [weightedCoord, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem abs_weightedCoord_apply_le (a : ℕ → StrongDual ℝ B) (k : ℕ) (y : B) :
    |weightedCoord a k y| ≤ (1 / 2 : ℝ) ^ k * ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact ((weightedCoord a k).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_weightedCoord_le a k) (norm_nonneg y))

theorem sq_weightedCoord_apply_le (a : ℕ → StrongDual ℝ B) (k : ℕ) (y : B) :
    weightedCoord a k y ^ 2 ≤ (1 / 4 : ℝ) ^ k * ‖y‖ ^ 2 := by
  rw [← sq_abs]
  calc |weightedCoord a k y| ^ 2 ≤ ((1 / 2 : ℝ) ^ k * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_weightedCoord_apply_le a k y) 2
    _ = (1 / 4 : ℝ) ^ k * ‖y‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num

theorem weightedCoord_apply_eq_zero_iff (a : ℕ → StrongDual ℝ B) (k : ℕ) (y : B) :
    weightedCoord a k y = 0 ↔ a k y = 0 := by
  have : (1 / 2 : ℝ) ^ k / (‖a k‖ + 1) ≠ 0 := by positivity
  show (1 / 2 : ℝ) ^ k / (‖a k‖ + 1) * a k y = 0 ↔ a k y = 0
  rw [mul_eq_zero, or_iff_right this]

theorem memℓp_weightedCoord (a : ℕ → StrongDual ℝ B) (y : B) :
    Memℓp (fun k => weightedCoord a k y) 2 := by
  refine memℓp_gen ?_
  have h22 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h22, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => sq_weightedCoord_apply_le a k y)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_right
      (‖y‖ ^ 2))

/-- The continuous linear map `Ψ : B → ℓ²`, `(Ψ y)ₖ = 2⁻ᵏ aₖ(y) / (‖aₖ‖ + 1)`. -/
noncomputable def weightedCoordMap (a : ℕ → StrongDual ℝ B) : B →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun k => weightedCoord a k y, memℓp_weightedCoord a y⟩
      map_add' := fun y z => lp.ext (funext fun k => map_add (weightedCoord a k) y z)
      map_smul' := fun c y => lp.ext (funext fun k => (weightedCoord a k).map_smul c y) }
    2 fun y => by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s => ?_
      have h22 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simp only [h22, Real.rpow_natCast, Real.norm_eq_abs, sq_abs, LinearMap.coe_mk,
        AddHom.coe_mk]
      calc ∑ k ∈ s, weightedCoord a k y ^ 2 ≤ ∑ k ∈ s, (1 / 2 : ℝ) ^ k * ‖y‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => (sq_weightedCoord_apply_le a k y).trans ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (sq_nonneg _)
        _ = (∑ k ∈ s, (1 / 2 : ℝ) ^ k) * ‖y‖ ^ 2 := by rw [Finset.sum_mul]
        _ ≤ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (sum_half_pow_le_two s) (sq_nonneg _)
        _ ≤ (2 * ‖y‖) ^ 2 := by nlinarith [sq_nonneg ‖y‖]

@[simp]
theorem weightedCoordMap_apply (a : ℕ → StrongDual ℝ B) (y : B) (k : ℕ) :
    weightedCoordMap a y k = weightedCoord a k y := rfl

/-- `Ψ y = Ψ y'` iff `aₖ y = aₖ y'` for every `k`. -/
theorem weightedCoordMap_eq_iff (a : ℕ → StrongDual ℝ B) (y y' : B) :
    weightedCoordMap a y = weightedCoordMap a y' ↔ ∀ k, a k (y - y') = 0 := by
  constructor
  · intro h k
    have := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f k) h
    simp only [weightedCoordMap_apply] at this
    rw [← weightedCoord_apply_eq_zero_iff, map_sub, this, sub_self]
  · intro h
    refine lp.ext (funext fun k => ?_)
    have := (weightedCoord_apply_eq_zero_iff a k (y - y')).2 (h k)
    rw [map_sub, sub_eq_zero] at this
    simpa using this

end WeightedCoord

section Diagonal

/-- **A diagonal sequence**: if `e K n ≤ d K` eventually in `n` for every `K`, and `d K → 0`,
then there are levels `φ n → ∞` with `e (φ n) n → 0` (library helper). -/
theorem exists_tendsto_atTop_tendsto_diag_of_eventually_le (e : ℕ → ℕ → ℝ≥0∞)
    (d : ℕ → ℝ≥0∞) (hd : Tendsto d atTop (𝓝 0)) (he : ∀ K, ∀ᶠ n in atTop, e K n ≤ d K) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ Tendsto (fun n => e (φ n) n) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h⟩ := exists_tendsto_atTop_tendsto_diag (fun K n => e K n - d K)
    fun K => tendsto_const_nhds.congr' ((he K).mono fun n hn => (tsub_eq_zero_of_le hn).symm)
  refine ⟨φ, hφ, ?_⟩
  have := h.add (hd.comp hφ)
  simp only [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    fun n => le_tsub_add

end Diagonal

section Approx

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The truncation `y ↦ (−K) ∨ (b y ∧ K)` of a functional, as a bounded continuous function. -/
noncomputable def clipFunctionalBCF (K : ℝ) (b : StrongDual ℝ B) : B →ᵇ ℝ :=
  (clipBCF K).compContinuous ⟨fun y _ => b y, by fun_prop⟩

theorem clipFunctionalBCF_apply_of_abs_le {K : ℝ} {b : StrongDual ℝ B} {y : B}
    (h : |b y| ≤ K) : clipFunctionalBCF K b y = b y :=
  clipBCF_apply_of_abs_le h

/-- The ramp `y ↦ 0 ∨ ((‖y‖ − K + 1) ∧ 1)` of the norm, as a bounded continuous function. -/
noncomputable def normRampBCF (K : ℝ) : B →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => min 1 (max 0 (‖y‖ - K + 1)), by fun_prop⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min 1 (max 0 (‖x‖ - K + 1)) := le_min zero_le_one (le_max_left _ _)
      have h2 : min 1 (max 0 (‖x‖ - K + 1)) ≤ 1 := min_le_left _ _
      have h3 : 0 ≤ min 1 (max 0 (‖y‖ - K + 1)) := le_min zero_le_one (le_max_left _ _)
      have h4 : min 1 (max 0 (‖y‖ - K + 1)) ≤ 1 := min_le_left _ _
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

omit [NormedSpace ℝ B] in
theorem normRampBCF_apply (K : ℝ) (y : B) :
    normRampBCF K y = min 1 (max 0 (‖y‖ - K + 1)) := rfl

omit [NormedSpace ℝ B] in
theorem normRampBCF_nonneg (K : ℝ) (y : B) : 0 ≤ normRampBCF K y :=
  le_min zero_le_one (le_max_left _ _)

omit [NormedSpace ℝ B] in
theorem normRampBCF_le_one (K : ℝ) (y : B) : normRampBCF K y ≤ 1 := min_le_left _ _

omit [NormedSpace ℝ B] in
theorem normRampBCF_eq_one {K : ℝ} {y : B} (h : K ≤ ‖y‖) : normRampBCF K y = 1 := by
  rw [normRampBCF_apply]
  exact min_eq_left (le_max_of_le_right (by linarith))

omit [NormedSpace ℝ B] in
theorem normRampBCF_eq_zero {K : ℝ} {y : B} (h : ‖y‖ ≤ K - 1) : normRampBCF K y = 0 := by
  rw [normRampBCF_apply, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The inner expectation dominates the integral of a measurable integrable minorant. -/
theorem integral_le_innerExp_of_forall_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T L : Ω → ℝ} (hT : IsBoundedMap T) (hL : Measurable L)
    (hLi : Integrable L μ) (hLT : ∀ x, L x ≤ T x) : ∫ x, L x ∂μ ≤ innerExp μ T := by
  rw [innerExp, le_neg, ← integral_neg]
  exact outerExp_le_integral hT.neg hL.neg hLi.neg fun x => neg_le_neg (hLT x)

omit [NormedSpace ℝ B] in
/-- The integrals `∫ ramp_K dL` tend to zero as `K → ∞`. -/
theorem tendsto_integral_normRampBCF [MeasurableSpace B] [OpensMeasurableSpace B]
    (L : Measure B) [IsProbabilityMeasure L] :
    Tendsto (fun K : ℕ => ∫ y, normRampBCF (K : ℝ) y ∂L) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂L := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun K => (normRampBCF (K : ℝ)).continuous.aestronglyMeasurable) (integrable_const _)
    (fun K => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (normRampBCF_nonneg _ y)]
      exact normRampBCF_le_one _ y) (Eventually.of_forall fun y => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (‖y‖ + 1)]
    with K hK
  exact (normRampBCF_eq_zero (by linarith)).symm

noncomputable local instance measurableSpace_lpTwo_convCoord2 :
    MeasurableSpace (lp (fun _ : ℕ => ℝ) 2) := borel _

local instance borelSpace_lpTwo_convCoord2 : BorelSpace (lp (fun _ : ℕ => ℝ) 2) := ⟨rfl⟩

/-- **Measurable approximation in weighted coordinates**: if `Zₙ ⇝ L` in a normed space `B`
(arbitrary maps `Zₙ`, outer expectations), then for every sequence `a` of functionals there are
Borel measurable `Yₙ : Ωₙ → ℓ²` with `‖Yₙ − Ψ(Zₙ)‖ → 0` in outer probability, where
`Ψ = weightedCoordMap a`. See the module docstring for the route. -/
theorem exists_measurable_approx_weightedCoordMap [MeasurableSpace B] [OpensMeasurableSpace B]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → B} {L : Measure B}
    [IsProbabilityMeasure L] (hZ : WeakConv μ Z atTop L) (a : ℕ → StrongDual ℝ B) :
    ∃ Y : ∀ n, Ω n → lp (fun _ : ℕ => ℝ) 2, (∀ n, Measurable (Y n)) ∧
      DistTendstoOuterProb μ Y (fun n x => weightedCoordMap a (Z n x)) atTop := by
  classical
  have hAM := hZ.asymptoticallyMeasurable
  -- sandwiches of the truncated coordinates
  have hsand : ∀ K k : ℕ, ∃ Lo Up : ∀ n, Ω n → ℝ, (∀ n, Measurable (Lo n)) ∧
      (∀ n, Measurable (Up n)) ∧ (∀ n, Integrable (Lo n) (μ n)) ∧
      (∀ n, Integrable (Up n) (μ n)) ∧
      (∀ n x, Lo n x ≤ clipFunctionalBCF (K : ℝ) (weightedCoord a k) (Z n x)) ∧
      (∀ n x, clipFunctionalBCF (K : ℝ) (weightedCoord a k) (Z n x) ≤ Up n x) ∧
      Tendsto (fun n => ∫ x, (Up n x - Lo n x) ∂μ n) atTop (𝓝 0) := fun K k =>
    exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp
      (fun n => isBoundedMap_comp _ _) (hAM _)
  choose Lo Up hLm hUm hLi hUi hLle hUge hgap using hsand
  -- sandwiches of the ramp of the norm
  have hsandN : ∀ K : ℕ, ∃ Lo Up : ∀ n, Ω n → ℝ, (∀ n, Measurable (Lo n)) ∧
      (∀ n, Measurable (Up n)) ∧ (∀ n, Integrable (Lo n) (μ n)) ∧
      (∀ n, Integrable (Up n) (μ n)) ∧
      (∀ n x, Lo n x ≤ normRampBCF (K : ℝ) (Z n x)) ∧
      (∀ n x, normRampBCF (K : ℝ) (Z n x) ≤ Up n x) ∧
      Tendsto (fun n => ∫ x, (Up n x - Lo n x) ∂μ n) atTop (𝓝 0) := fun K =>
    exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp
      (fun n => isBoundedMap_comp _ _) (hAM _)
  choose LoN UpN hLNm hUNm hLNi hUNi hLNle hUNge hgapN using hsandN
  -- the bad sets
  set t : ℕ → ℕ → ℝ := fun K k => (1 / 2 : ℝ) ^ k / ((K : ℝ) + 1) with ht
  have htpos : ∀ K k, 0 < t K k := fun K k => by positivity
  set A : ℕ → ∀ n, Set (Ω n) := fun K n => {x | 1 ≤ UpN K n x} ∪
    ⋃ k ∈ Finset.range K, {x | t K k < Up K k n x - Lo K k n x} with hA
  set d : ℕ → ℝ≥0∞ := fun K =>
    ENNReal.ofReal (∫ y, normRampBCF (K : ℝ) y ∂L) + ((K : ℝ≥0∞) + 1)⁻¹ with hd
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_ofReal (tendsto_integral_normRampBCF (B := B) L)
    rw [ENNReal.ofReal_zero] at h1
    have h2 : Tendsto (fun K : ℕ => ((K : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun K => ?_
      simp
    simpa using h1.add h2
  have hev : ∀ K, ∀ᶠ n in atTop, μ n (A K n) ≤ d K := by
    intro K
    -- an upper bound for `μ(A)` that converges
    set b : ℕ → ℝ≥0∞ := fun n =>
      ENNReal.ofReal (innerExp (μ n) (fun x => normRampBCF (K : ℝ) (Z n x)) +
        ∫ x, (UpN K n x - LoN K n x) ∂μ n) +
      ∑ k ∈ Finset.range K, μ n {x | t K k < Up K k n x - Lo K k n x} with hb
    have hAb : ∀ n, μ n (A K n) ≤ b n := by
      intro n
      refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le _ _))
      have hUN0 : ∀ x, 0 ≤ UpN K n x := fun x =>
        (normRampBCF_nonneg _ _).trans (hUNge K n x)
      calc μ n {x | 1 ≤ UpN K n x}
          ≤ ENNReal.ofReal (∫ x, UpN K n x ∂μ n) := by
            have := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hUN0)
              (hUNi K n) 1
            rw [one_mul] at this
            exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
              (integral_nonneg hUN0)).2 (by simpa [measureReal_def] using this)
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have e1 : ∫ x, UpN K n x ∂μ n =
                ∫ x, LoN K n x ∂μ n + ∫ x, (UpN K n x - LoN K n x) ∂μ n := by
              rw [integral_sub (hUNi K n) (hLNi K n)]
              ring
            have e2 := integral_le_innerExp_of_forall_le (μ := μ n) (isBoundedMap_comp _ (Z n))
              (hLNm K n) (hLNi K n) (hLNle K n)
            linarith
    have hblim : Tendsto b atTop (𝓝 (ENNReal.ofReal (∫ y, normRampBCF (K : ℝ) y ∂L) + 0)) := by
      refine Tendsto.add ?_ ?_
      · refine ENNReal.tendsto_ofReal ?_
        simpa using (hZ.tendsto_innerExp (normRampBCF (K : ℝ))).add (hgapN K)
      · have := tendsto_finsetSum (Finset.range K) fun k (_ : k ∈ Finset.range K) =>
          tendsto_measure_lt_of_tendsto_integral (fun n => (hUm K k n).sub (hLm K k n))
            (fun n => (hUi K k n).sub (hLi K k n))
            (fun n x => sub_nonneg.2 ((hLle K k n x).trans (hUge K k n x))) (hgap K k)
            (htpos K k)
        simpa using this
    have hlt : ENNReal.ofReal (∫ y, normRampBCF (K : ℝ) y ∂L) + 0 < d K := by
      rw [add_zero, hd]
      exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simp)
    filter_upwards [hblim.eventually (gt_mem_nhds hlt)] with n hn
    exact (hAb n).trans hn.le
  obtain ⟨φ, hφ, hφA⟩ := exists_tendsto_atTop_tendsto_diag_of_eventually_le
    (fun K n => μ n (A K n)) d hd0 hev
  refine ⟨fun n x => truncL2 (φ n) fun k => Lo (φ n) k n x,
    fun n => measurable_truncL2 _ fun k => hLm _ k n, ?_⟩
  -- the distance bound off the bad sets
  set η : ℕ → ℝ := fun K => 1 / ((K : ℝ) + 1) ^ 2 + (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 with hη
  have hη0 : ∀ K, 0 ≤ η K := fun K => by positivity
  have hclose : ∀ n x, x ∉ A (φ n) n →
      dist (truncL2 (φ n) fun k => Lo (φ n) k n x) (weightedCoordMap a (Z n x)) ≤
        √(2 * η (φ n)) := by
    intro n x hx
    set K := φ n
    have hx1 : ¬ 1 ≤ UpN K n x := fun h => hx (Or.inl h)
    have hx2 : ∀ k < K, ¬ t K k < Up K k n x - Lo K k n x := fun k hk h =>
      hx (Or.inr (mem_biUnion (Finset.mem_range.2 hk) h))
    have hZK : ‖Z n x‖ < K := by
      by_contra hc
      exact hx1 ((normRampBCF_eq_one (not_lt.1 hc)).symm.le.trans (hUNge K n x))
    rw [dist_comm, dist_eq_norm]
    refine norm_sub_truncL2_le _ _ K (hη0 K) (fun k hk => ?_) (fun k hk => ?_)
    · rw [weightedCoordMap_apply]
      have habs : |weightedCoord a k (Z n x)| ≤ (K : ℝ) :=
        (abs_weightedCoord_apply_le a k _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
            hZK.le)
      have h1 := hLle K k n x
      have h2 := hUge K k n x
      rw [clipFunctionalBCF_apply_of_abs_le habs] at h1 h2
      have h3 := not_lt.1 (hx2 k hk)
      have h4 : 0 ≤ weightedCoord a k (Z n x) - Lo K k n x := by linarith
      have h5 : weightedCoord a k (Z n x) - Lo K k n x ≤ t K k := by linarith
      calc (weightedCoord a k (Z n x) - Lo K k n x) ^ 2 ≤ t K k ^ 2 :=
            pow_le_pow_left₀ h4 h5 2
        _ = (1 / 4 : ℝ) ^ k * (1 / ((K : ℝ) + 1) ^ 2) := by
            rw [ht, div_pow, ← pow_mul, mul_comm k 2, pow_mul]
            norm_num
            ring
        _ ≤ (1 / 2 : ℝ) ^ k * η K := by
            refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k) ?_ (by positivity)
              (by positivity)
            rw [hη]
            exact le_add_of_nonneg_right (by positivity)
    · rw [weightedCoordMap_apply]
      calc weightedCoord a k (Z n x) ^ 2 ≤ (1 / 4 : ℝ) ^ k * ‖Z n x‖ ^ 2 :=
            sq_weightedCoord_apply_le a k _
        _ ≤ (1 / 4 : ℝ) ^ k * (K : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZK.le 2)
              (by positivity)
        _ = (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (K : ℝ) ^ 2) := by
            rw [← mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (1 / 2 : ℝ) ^ k * η K := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hη]
            refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_
              (by positivity))
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  -- `√(2 η_K) → 0`
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => 1 / ((K : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      simpa [div_pow] using this
    have h2 : Tendsto (fun K : ℕ => (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2) atTop (𝓝 0) := by
      have := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
        (show |(1 / 2 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
      exact this.congr fun K => mul_comm _ _
    convert h1.add h2 using 1
    simp
  have hsq : Tendsto (fun n => √(2 * η (φ n))) atTop (𝓝 0) := by
    have := ((hηlim.comp hφ).const_mul 2).sqrt
    simpa using this
  intro ε hε
  have hev2 : ∀ᶠ n in atTop, √(2 * η (φ n)) < ε := hsq.eventually (gt_mem_nhds hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφA
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev2] with n hn
  refine measure_mono ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_contra hxA
  exact absurd ((hclose n x hxA).trans hn.le) (not_le.2 hx)

end Approx

end EmpiricalProcess
