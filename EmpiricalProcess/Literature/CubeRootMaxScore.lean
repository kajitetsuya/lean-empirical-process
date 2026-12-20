/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootThreshold

/-!
# Cattaneo, Jansson and Nagasawa (2020), Section 4.1: the maximum score estimator

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (pp. 2211–2212), and its
Supplemental Material, Section A.2 (Condition MS and Corollary MS, pp. 14–17).

The maximum score estimator of Manski (1975, 1985) in the binary response model
`y = 1(x′β₀ + u ≥ 0)`, `Median(u | x) = 0`, with the normalization `β₀ = (1, θ₀′)′` and one
free coefficient (`d = 1`): `x = (x₁, x₂) ∈ ℝ²`, the criterion

`m_MS(z, θ) = (2y − 1) 1(x₁ + x₂θ ≥ 0)`,  `z = (y, x₁, x₂)`

(`msCrit`), `qₙ = 1` and `rₙ = n^{1/3}`. This file obtains Theorem 1, display (9) (p. 2210),
`n^{1/3}(θ̂ₙ − θ₀) ⇝ argmax_s {G₀(s) − ½H₀s²}`, for every approximate maximizer of
`M̂ₙ(θ) = n⁻¹∑ᵢ m_MS(zᵢ, θ)`, from conditions on the law of `z`, with `G₀` a two-sided Brownian
motion: for `d = 1` the covariance kernel of Corollary MS is
`C_MS(s, t) = E[f_{x₁|x₂}(−x₂θ₀ | x₂) |x₂|] min(|s|, |t|) 1(sgn s = sgn t)`.

## Method

With `σ = 2y − 1` and `t = −x₁/x₂`, for `x₂ ≠ 0` the event `{x₁ + x₂θ ≥ 0}` is `{t ≤ θ}` if
`x₂ > 0` and `{t ≥ θ}` if `x₂ < 0`, so

`m_MS(z, θ) = c(z) + τ(z) 1(t ≤ θ) + σ 1(x₂ < 0, x₁ + x₂θ = 0)`

with `τ = σ sgn x₂` and `c = σ 1(x₂ < 0) + σ 1(x₂ = 0, x₁ ≥ 0)` (`msCrit_eq`). The first two terms
form the threshold criterion `thrCrit msC msTau msT` of
`EmpiricalProcess.Literature.CubeRootThreshold`, for which Condition CRA, Pollard's maximal
inequality and display (9) are proved there. The last term (`msTie`) vanishes outside
`{x₂ < 0, t = θ}`, which is null for each `θ` when the distribution function
`F(θ) = P(x₂ ≠ 0, t ≤ θ)` (`msF`) is continuous (`measure_msT_eq_zero`), and in a sample it is
nonzero for at most one observation at each `θ` outside the null event that two observations
with `x₂ < 0` have the same `t` (`measure_msNoTies_compl`). It therefore changes `M̂ₙ` by at most
`1/n = o(rₙ⁻²)`, so near maximizers of the paper's `M̂ₙ` are near maximizers of the threshold
criterion (`tendsto_near_thrCrit_of_msCrit`).

The modification is needed for the pointwise-separability hypothesis of the library's maximal
inequality and equicontinuity arguments: on the whole sample space the class
`{m_MS(·, θ) : θ ∈ ℝ}` is not pointwise separable when `x₂` takes both signs (at the points
`(y, −θ, 1)` and `(y, θ, −1)` pointwise convergence of `m_MS(·, θₖ)` forces `θₖ ≥ θ` and
`θₖ ≤ θ` eventually), although it is jointly measurable in `(z, θ)`; `θ ↦ c + τ 1(t ≤ θ)` is
right continuous for every `z`. Pointwise separability is a requirement of the library's route
through Theorem 2.14.1, not a condition of the paper.

## Main declarations

* `msCrit`, `msC`, `msTau`, `msT`, `msTie`, `msCrit_eq`: the criterion and its representation.
* `msF`, `thrCdf_abs_msTau`, `thrCdf_sq_msTau`: the distribution function of `t` on
  `{x₂ ≠ 0}`, which equals both weighted distribution functions `F_{|τ|}` and `F_{τ²}`.
* `integral_msCrit_eq`: `E m_MS(z, θ) = E thrCrit(z, θ)` when `F` is continuous.
* `weakConv_msEstimator_argmax`: **Theorem 1, display (9), for the maximum score estimator**
  with `d = 1`, with no literature hypotheses.
* `exists_isMaxOn_sampleMean_msCrit`, `msEstimator`: exact maximizers exist.
* `msExample`, `msExample_conditions`, `weakConv_msExample_argmax`: a concrete law
  (`x₂ = ±1` with probability `1/2` each, `x₁ ~ Uniform[−1, 1]` independent,
  `P(y = 1 | x) = (1 + x₁)/2`, so `θ₀ = 0`) satisfying every condition, with
  `f(θ₀) = 1/2` and `H₀ = 1/2`.

## Deviations

* Condition MS (p. 14) is used in the following form, stated on `F` and on
  `M_MS(θ) = E m_MS(z, θ)`: `F` is continuous, `F` has a derivative `f` on a ball around `θ₀`,
  continuous there, `M_MS` has a derivative `d` there with derivative `d'`, continuous at `θ₀`,
  `d'(θ₀) ≠ 0`, `Θ` is compact with `θ₀` interior, and `θ₀` is the unique maximizer of `M_MS` on
  `Θ`. At minimum `S_F = 1`, Condition MS (ii) supplies a C1 conditional index CDF,
  a bounded continuous index density, and `E x₂² < ∞`, not a density derivative.
  The primitive implication that the threshold CDF `F` is continuously differentiable with
  `f(θ) = E[f_{x₁|x₂}(−x₂θ | x₂) |x₂|]` is not derived by this one-coordinate API.
  The primitive-to-population-condition passage is also not derived here; nearby population
  C2 remains the separate MS(iv) clause. Identification under the paper's conditions is
  asserted on p. 16. The finite-dimensional source-M2 population bridge in
  `EmpiricalProcess.Literature.CubeRootMaxScorePopulation` derives the actual population
  gradient, center Hessian and identification under its selected index-law contract and
  explicit source-H positivity; it does not derive the threshold-CDF implication above.
* `H₀ = −d'(θ₀) > 0` is derived from `d'(θ₀) ≠ 0` and the maximality of `θ₀`; the formula
  `H_MS = 2E[f_{u|x₁x₂}(0 | −x₂θ₀, x₂) f_{x₁|x₂}(−x₂θ₀ | x₂) x₂²]` is not derived here;
  the source-M2 population bridge cited above proves the center Hessian formula. Its actual
  Cauchy client is `EmpiricalProcess.Literature.CubeRootMaxScorePopulationExample`.
* Condition MS (i) (`0 < P(y = 1 | x) < 1` and the smoothness of `F_{u|x}`) and the everywhere
  positive density of `x₁` given `x₂` in Condition MS (ii) are not needed.
* The label `y ∈ {0, 1}` is a `Bool`, and the conclusion is existential in the limit process,
  as in `weakConv_ermEstimator_argmax_of_conditions`.

## Not formalized

The panel and conditional maximum score examples (Sections 4.2–4.3), and Lemma MS (ii). Lemma
MS (i) for the example-specific estimator `H̃ₙ^MS`, under a bandwidth condition stronger than
the paper's, is `tendstoOuterProb_msKernelHess`
(`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessian`).

## See also

Display (9) for `d ≥ 1` (`x₂` in any finite-dimensional real inner product space):
`weakConv_msVecEstimator_argmax` (`EmpiricalProcess.Literature.CubeRootMaxScoreMulti`), with a
concrete law with `d = 2` in `EmpiricalProcess.Literature.CubeRootMaxScoreMultiExample`.

Display (10) (the reshaped bootstrap) for this example: `condWeakConvOuterProb_msBootstrap_argmax`
(`EmpiricalProcess.Literature.CubeRootMaxScoreBootstrap`).
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### The criterion -/

section Criterion

/-- The maximum score criterion `m_MS(z, θ) = (2y − 1) 1(x₁ + x₂θ ≥ 0)` of Section 4.1
(p. 2212) with `d = 1`, for `z = (y, x₁, x₂)` and `y` coded as a `Bool` (`true` for `y = 1`). -/
noncomputable def msCrit (θ : ℝ) (z : Bool × ℝ × ℝ) : ℝ :=
  boolSign z.1 * if 0 ≤ z.2.1 + z.2.2 * θ then 1 else 0

/-- The θ-free part `c(z) = σ 1(x₂ < 0) + σ 1(x₂ = 0, x₁ ≥ 0)` of the threshold representation,
`σ = 2y − 1`. -/
noncomputable def msC (z : Bool × ℝ × ℝ) : ℝ :=
  boolSign z.1 * if z.2.2 < 0 then 1 else if z.2.2 = 0 then (if 0 ≤ z.2.1 then 1 else 0) else 0

/-- The weight `τ(z) = σ sgn x₂` of the threshold representation. -/
noncomputable def msTau (z : Bool × ℝ × ℝ) : ℝ :=
  boolSign z.1 * if 0 < z.2.2 then 1 else if z.2.2 < 0 then -1 else 0

/-- The threshold `t(z) = −x₁/x₂` (equal to `0` for `x₂ = 0`, where `τ = 0`). -/
noncomputable def msT (z : Bool × ℝ × ℝ) : ℝ := -z.2.1 / z.2.2

/-- The tie term `σ 1(x₂ < 0, x₁ + x₂θ = 0)`. -/
noncomputable def msTie (θ : ℝ) (z : Bool × ℝ × ℝ) : ℝ :=
  boolSign z.1 * if z.2.2 < 0 ∧ z.2.1 + z.2.2 * θ = 0 then 1 else 0

private theorem leInd_eq_ite (a x : ℝ) : leInd a x = if x ≤ a then 1 else 0 := by
  rcases le_or_gt x a with h | h
  · rw [leInd_of_le h, ite_eq_left h]
  · rw [leInd_of_lt h, ite_eq_right (not_le.2 h)]

private theorem neg_div_le_iff_of_pos {x1 x2 θ : ℝ} (h : 0 < x2) :
    -x1 / x2 ≤ θ ↔ 0 ≤ x1 + x2 * θ := by
  rw [div_le_iff₀ h, mul_comm θ]; constructor <;> intro h' <;> linarith

private theorem neg_div_le_iff_of_neg {x1 x2 θ : ℝ} (h : x2 < 0) :
    -x1 / x2 ≤ θ ↔ x1 + x2 * θ ≤ 0 := by
  rw [div_le_iff_of_neg h, mul_comm θ]; constructor <;> intro h' <;> linarith

/-- **The threshold representation**:
`m_MS(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ) + σ 1(x₂ < 0, x₁ + x₂θ = 0)`. -/
theorem msCrit_eq (θ : ℝ) (z : Bool × ℝ × ℝ) :
    msCrit θ z = thrCrit msC msTau msT θ z + msTie θ z := by
  obtain ⟨y, x1, x2⟩ := z
  simp only [msCrit, thrCrit, msC, msTau, msT, msTie, leInd_eq_ite]
  rcases lt_trichotomy x2 0 with h2 | rfl | h2
  · have key := neg_div_le_iff_of_neg (x1 := x1) (θ := θ) h2
    have n2 : ¬ (0 < x2) := not_lt.2 h2.le
    rcases lt_trichotomy (x1 + x2 * θ) 0 with h | h | h
    · rw [ite_eq_right (not_le.2 h), ite_eq_left h2, ite_eq_right n2, ite_eq_left h2,
        ite_eq_left (key.2 h.le), ite_eq_right (fun hc => h.ne hc.2)]
      ring
    · rw [ite_eq_left h.ge, ite_eq_left h2, ite_eq_right n2, ite_eq_left h2,
        ite_eq_left (key.2 h.le), ite_eq_left ⟨h2, h⟩]
      ring
    · rw [ite_eq_left h.le, ite_eq_left h2, ite_eq_right n2, ite_eq_left h2,
        ite_eq_right (fun hc => (not_le.2 h) (key.1 hc)), ite_eq_right (fun hc => h.ne' hc.2)]
      ring
  · simp
  · have key := neg_div_le_iff_of_pos (x1 := x1) (θ := θ) h2
    have n2 : ¬ (x2 < 0) := not_lt.2 h2.le
    by_cases h : 0 ≤ x1 + x2 * θ
    · rw [ite_eq_left h, ite_eq_right n2, ite_eq_right h2.ne', ite_eq_left h2,
        ite_eq_left (key.2 h), ite_eq_right (fun hc => n2 hc.1)]
      ring
    · rw [ite_eq_right h, ite_eq_right n2, ite_eq_right h2.ne', ite_eq_left h2,
        ite_eq_right (fun hc => h (key.1 hc)), ite_eq_right (fun hc => n2 hc.1)]
      ring

theorem abs_msC_le_one (z : Bool × ℝ × ℝ) : |msC z| ≤ 1 := by
  rw [msC, abs_mul, abs_boolSign, one_mul]
  split_ifs <;> norm_num

theorem abs_msTau_le_one (z : Bool × ℝ × ℝ) : |msTau z| ≤ 1 := by
  rw [msTau, abs_mul, abs_boolSign, one_mul]
  split_ifs <;> norm_num

theorem abs_msTau_eq (z : Bool × ℝ × ℝ) : |msTau z| = if z.2.2 ≠ 0 then 1 else 0 := by
  rw [msTau, abs_mul, abs_boolSign, one_mul]
  rcases lt_trichotomy z.2.2 0 with h | h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_left h.ne]; norm_num
  · rw [h]; simp
  · rw [ite_eq_left h, ite_eq_left h.ne']; norm_num

theorem msTau_sq_eq (z : Bool × ℝ × ℝ) : msTau z ^ 2 = if z.2.2 ≠ 0 then 1 else 0 := by
  rw [← sq_abs, abs_msTau_eq]; split_ifs <;> norm_num

theorem abs_msTie_le_one (θ : ℝ) (z : Bool × ℝ × ℝ) : |msTie θ z| ≤ 1 := by
  rw [msTie, abs_mul, abs_boolSign, one_mul]
  split_ifs <;> norm_num

theorem msTie_ne_zero {θ : ℝ} {z : Bool × ℝ × ℝ} (h : msTie θ z ≠ 0) :
    z.2.2 < 0 ∧ msT z = θ := by
  unfold msTie at h
  split_ifs at h with hc
  · refine ⟨hc.1, ?_⟩
    rw [msT, div_eq_iff hc.1.ne]
    linarith [hc.2]
  · simp at h

theorem measurable_boolSign_fst : Measurable fun z : Bool × ℝ × ℝ => boolSign z.1 :=
  (measurable_of_countable boolSign).comp measurable_fst

theorem measurable_msCrit (θ : ℝ) : Measurable (msCrit θ) :=
  measurable_boolSign_fst.mul (Measurable.ite
    (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const)

theorem measurable_msC : Measurable msC :=
  measurable_boolSign_fst.mul (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const (Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
      (Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
        measurable_const) measurable_const))

theorem measurable_msTau : Measurable msTau :=
  measurable_boolSign_fst.mul (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
      measurable_const measurable_const))

theorem measurable_msT : Measurable msT := by
  unfold msT; fun_prop

theorem measurable_msTie (θ : ℝ) : Measurable (msTie θ) := by
  have hs : MeasurableSet {z : Bool × ℝ × ℝ | z.2.2 < 0 ∧ z.2.1 + z.2.2 * θ = 0} :=
    (measurableSet_lt (f := fun z : Bool × ℝ × ℝ => z.2.2) (by fun_prop) measurable_const).inter
      (measurableSet_eq_fun (f := fun z : Bool × ℝ × ℝ => z.2.1 + z.2.2 * θ) (by fun_prop)
        measurable_const)
  exact measurable_boolSign_fst.mul (Measurable.ite hs measurable_const measurable_const)

end Criterion

/-! ### The population criterion -/

section Population

variable (P : Measure (Bool × ℝ × ℝ))

/-- The distribution function `F(θ) = P(x₂ ≠ 0, −x₁/x₂ ≤ θ)` of the threshold `t = −x₁/x₂` on
`{x₂ ≠ 0}`. -/
noncomputable def msF (θ : ℝ) : ℝ := P.real {z | z.2.2 ≠ 0 ∧ msT z ≤ θ}

theorem measurableSet_msF (θ : ℝ) : MeasurableSet {z : Bool × ℝ × ℝ | z.2.2 ≠ 0 ∧ msT z ≤ θ} :=
  (measurableSet_eq_fun (by fun_prop) measurable_const).compl.inter
    (measurableSet_le measurable_msT measurable_const)

theorem thrCdf_eq_msF_of_eq {w : Bool × ℝ × ℝ → ℝ} (hw : ∀ z, w z = if z.2.2 ≠ 0 then 1 else 0) :
    thrCdf P w msT = msF P := by
  funext θ
  unfold thrCdf msF
  rw [← integral_indicator_one (measurableSet_msF θ)]
  congr 1; funext z
  rw [hw, leInd_eq_ite]
  by_cases h1 : z.2.2 ≠ 0 <;> by_cases h2 : msT z ≤ θ <;> simp [h1, h2, indicator]

theorem thrCdf_abs_msTau : thrCdf P (fun z => |msTau z|) msT = msF P :=
  thrCdf_eq_msF_of_eq P abs_msTau_eq

theorem thrCdf_sq_msTau : thrCdf P (fun z => msTau z ^ 2) msT = msF P :=
  thrCdf_eq_msF_of_eq P msTau_sq_eq

/-- **No atoms on `{x₂ < 0}`**: if `F` is continuous, `P(x₂ < 0, t = a) = 0` for every `a`. -/
theorem measure_msT_eq_zero [IsFiniteMeasure P] (hF : Continuous (msF P)) (a : ℝ) :
    P {z | z.2.2 < 0 ∧ msT z = a} = 0 := by
  set S := {z : Bool × ℝ × ℝ | z.2.2 < 0 ∧ msT z = a}
  have hbound : ∀ k : ℕ, P.real S ≤ msF P a - msF P (a - 1 / ((k : ℝ) + 1)) := by
    intro k
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hsub : {z : Bool × ℝ × ℝ | z.2.2 ≠ 0 ∧ msT z ≤ a - 1 / ((k : ℝ) + 1)} ⊆
        {z | z.2.2 ≠ 0 ∧ msT z ≤ a} := fun z hz => ⟨hz.1, hz.2.trans (by linarith)⟩
    have hS : S ⊆ {z | z.2.2 ≠ 0 ∧ msT z ≤ a} \
        {z | z.2.2 ≠ 0 ∧ msT z ≤ a - 1 / ((k : ℝ) + 1)} := by
      rintro z ⟨h1, h2⟩
      refine ⟨⟨h1.ne, h2.le⟩, fun h => ?_⟩
      have := h.2; rw [h2] at this; linarith
    calc P.real S ≤ P.real ({z | z.2.2 ≠ 0 ∧ msT z ≤ a} \
          {z | z.2.2 ≠ 0 ∧ msT z ≤ a - 1 / ((k : ℝ) + 1)}) := measureReal_mono hS
      _ = _ := by rw [measureReal_sdiff hsub (measurableSet_msF _), msF, msF]
  have hlim : Tendsto (fun k : ℕ => msF P a - msF P (a - 1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => a - 1 / ((k : ℝ) + 1)) atTop (𝓝 a) := by
      have := (tendsto_const_nhds (x := a)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [sub_zero] at this
    have := (tendsto_const_nhds (x := msF P a)).sub ((hF.tendsto a).comp h1)
    rwa [sub_self] at this
  have h0 : P.real S ≤ 0 := ge_of_tendsto' hlim hbound
  have : P.real S = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top P S)).1 this

/-- The tie term vanishes almost everywhere when `F` is continuous. -/
theorem msTie_ae_eq_zero [IsFiniteMeasure P] (hF : Continuous (msF P)) (θ : ℝ) :
    msTie θ =ᵐ[P] 0 := by
  refine measure_mono_null (fun z hz => ?_) (measure_msT_eq_zero P hF θ)
  exact msTie_ne_zero hz

/-- **The population criterion**: `E m_MS(z, θ) = E[c(z) + τ(z) 1(t(z) ≤ θ)]` when `F` is
continuous. -/
theorem integral_msCrit_eq [IsFiniteMeasure P] (hF : Continuous (msF P)) (θ : ℝ) :
    ∫ z, msCrit θ z ∂P = ∫ z, thrCrit msC msTau msT θ z ∂P := by
  refine integral_congr_ae ((msTie_ae_eq_zero P hF θ).mono fun z hz => ?_)
  rw [msCrit_eq, hz, Pi.zero_apply, add_zero]

end Population

/-! ### Ties in the sample -/

section Ties

variable (P : Measure (Bool × ℝ × ℝ))

/-- The samples in which no two observations with `x₂ < 0` share the threshold `t`. -/
def msNoTies (n : ℕ) : Set (Fin n → Bool × ℝ × ℝ) :=
  {x | ∀ i j, i ≠ j → ¬ ((x i).2.2 < 0 ∧ (x j).2.2 < 0 ∧ msT (x i) = msT (x j))}

/-- **Ties have probability zero**: if `F` is continuous, two observations of an i.i.d. sample
with `x₂ < 0` have distinct thresholds almost surely. -/
theorem measure_msNoTies_compl [IsProbabilityMeasure P] (hF : Continuous (msF P)) (n : ℕ) :
    Measure.pi (fun _ : Fin n => P) (msNoTies n)ᶜ = 0 := by
  have hsub : (msNoTies n)ᶜ ⊆ ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      {x : Fin n → Bool × ℝ × ℝ | (x i).2.2 < 0 ∧ (x j).2.2 < 0 ∧ msT (x i) = msT (x j)} := by
    intro x hx
    simp only [msNoTies, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨i, j, hij, h⟩ := hx
    exact mem_iUnion₂.2 ⟨i, j, mem_iUnion.2 ⟨hij, h⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun hij => ?_)
  set S : Set ((Bool × ℝ × ℝ) × (Bool × ℝ × ℝ)) :=
    {p | p.1.2.2 < 0 ∧ p.2.2.2 < 0 ∧ msT p.1 = msT p.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt (f := fun p : (Bool × ℝ × ℝ) × (Bool × ℝ × ℝ) => p.1.2.2) (by fun_prop)
      measurable_const).inter
      ((measurableSet_lt (f := fun p : (Bool × ℝ × ℝ) × (Bool × ℝ × ℝ) => p.2.2.2)
        (by fun_prop) measurable_const).inter
        (measurableSet_eq_fun (measurable_msT.comp measurable_fst)
          (measurable_msT.comp measurable_snd)))
  have hind : IndepFun (fun x : Fin n → Bool × ℝ × ℝ => x i) (fun x => x j)
      (Measure.pi fun _ : Fin n => P) :=
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind
  have hi : (Measure.pi fun _ : Fin n => P).map (fun x => x i) = P :=
    (measurePreserving_eval _ i).map_eq
  have hj : (Measure.pi fun _ : Fin n => P).map (fun x => x j) = P :=
    (measurePreserving_eval _ j).map_eq
  rw [hi, hj] at hmap
  have hpre : {x : Fin n → Bool × ℝ × ℝ | (x i).2.2 < 0 ∧ (x j).2.2 < 0 ∧
      msT (x i) = msT (x j)} = (fun x => (x i, x j)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS,
    hmap, Measure.prod_apply hS]
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  exact measure_mono_null (fun w (hw : w ∈ Prod.mk a ⁻¹' S) =>
    (⟨hw.2.1, hw.2.2.symm⟩ : w ∈ {w : Bool × ℝ × ℝ | w.2.2 < 0 ∧ msT w = msT a}))
    (measure_msT_eq_zero P hF (msT a))

/-- Outside ties, at most one observation contributes to the tie term:
`|∑ᵢ σᵢ 1(x₂ᵢ < 0, x₁ᵢ + x₂ᵢθ = 0)| ≤ 1`. -/
theorem abs_sum_msTie_le_one {n : ℕ} {x : Fin n → Bool × ℝ × ℝ} (hx : x ∈ msNoTies n)
    (θ : ℝ) : |∑ i, msTie θ (x i)| ≤ 1 := by
  by_cases h : ∃ i, msTie θ (x i) ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact abs_msTie_le_one θ (x i)
    · intro j _ hji
      by_contra hj
      have h1 := msTie_ne_zero hi
      have h2 := msTie_ne_zero hj
      exact hx j i hji ⟨h2.1, h1.1, h2.2.trans h1.2.symm⟩
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => h i, abs_zero]; exact zero_le_one

/-- `n⁻¹ ∑ᵢ m_MS(zᵢ, θ)` differs from the threshold criterion by at most `1/n` outside ties. -/
theorem abs_sampleMean_msCrit_sub_le {n : ℕ} {x : Fin n → Bool × ℝ × ℝ} (hx : x ∈ msNoTies n)
    (θ : ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, msCrit θ (x i) - (n : ℝ)⁻¹ * ∑ i, thrCrit msC msTau msT θ (x i)| ≤
      (n : ℝ)⁻¹ := by
  have e : (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i) - (n : ℝ)⁻¹ * ∑ i, thrCrit msC msTau msT θ (x i) =
      (n : ℝ)⁻¹ * ∑ i, msTie θ (x i) := by
    simp_rw [msCrit_eq]; rw [Finset.sum_add_distrib]; ring
  rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  calc (n : ℝ)⁻¹ * |∑ i, msTie θ (x i)| ≤ (n : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (abs_sum_msTie_le_one hx θ) (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = (n : ℝ)⁻¹ := mul_one _

/-- `2/n ≤ (ε/2)/(n^{1/3})²` for all large `n`. -/
private theorem eventually_two_div_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) ≤ ε / 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop (4 / ε), eventually_gt_atTop 0] with n hn hn0
  set r := (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0' _
  have hr3 : r ^ 3 = n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hεr : 4 ≤ ε * r := by
    rw [div_le_iff₀ hε] at hn; linarith
  rw [← hr3, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hεr)]

/-- **Near maximizers of the paper's criterion are near maximizers of the threshold
criterion**: if `F` is continuous and `θ̂ₙ` maximizes `M̂ₙ` up to `o_P(rₙ⁻²)`
(`rₙ = n^{1/3}`), so it does for `n⁻¹∑ᵢ (c + τ 1(t ≤ θ))(zᵢ)`, since the two criteria differ by
at most `1/n` outside the null event of ties (`measure_msNoTies_compl`). -/
theorem tendsto_near_thrCrit_of_msCrit [IsProbabilityMeasure P] (hF : Continuous (msF P))
    {Θ : Set ℝ} {θhat : ∀ n, (Fin n → Bool × ℝ × ℝ) → ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, thrCrit msC msTau msT (θhat n x) (x i) +
        ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < (n : ℝ)⁻¹ * ∑ i, thrCrit msC msTau msT θ (x i)})
      atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hnear (ε / 2) (by linarith)) (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_two_div_le ε hε] with n hn
  set r := (n : ℝ) ^ (1 / 3 : ℝ)
  refine (measure_mono (t := {x | ∃ θ ∈ Θ, (n : ℝ)⁻¹ * ∑ i, msCrit (θhat n x) (x i) +
      ε / 2 / r ^ 2 < (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i)} ∪ (msNoTies n)ᶜ) ?_).trans
    ((measure_union_le _ _).trans ?_)
  · rintro x ⟨θ, hθ, hlt⟩
    by_cases hx : x ∈ msNoTies n
    · left
      refine ⟨θ, hθ, ?_⟩
      have h1 := abs_le.1 (abs_sampleMean_msCrit_sub_le hx (θhat n x))
      have h2 := abs_le.1 (abs_sampleMean_msCrit_sub_le hx θ)
      have h3 : 2 * (n : ℝ)⁻¹ ≤ ε / 2 / r ^ 2 := by
        rw [← div_eq_mul_inv]; exact hn
      have h4 : ε / r ^ 2 = ε / 2 / r ^ 2 + ε / 2 / r ^ 2 := by ring
      linarith
    · right; exact hx
  · rw [measure_msNoTies_compl P hF n, add_zero]

end Ties

/-! ### Display (9) for the maximum score estimator -/

section Display9

/-- **Theorem 1, display (9), for the maximum score estimator of Section 4.1 with one free
coefficient** (Cattaneo, Jansson and Nagasawa (2020), pp. 2210–2212; Corollary MS, Supplemental
Material p. 15), with no literature hypotheses: `z = (y, x₁, x₂)`,
`m_MS(z, θ) = (2y − 1) 1(x₁ + x₂θ ≥ 0)` (`msCrit`), `qₙ = 1`, `rₙ = n^{1/3}`. For any
`θ̂ₙ ∈ Θ` maximizing `M̂ₙ(θ) = n⁻¹∑ᵢ m_MS(zᵢ, θ)` up to `o_P(rₙ⁻²)`, there are a probability
space `(Ω', P')`, a two-sided Brownian motion `G₀` with variance parameter `f(θ₀)` (centred
Gaussian, covariance `f(θ₀) min(|s|, |t|) 1(sgn s = sgn t)`, every path continuous) and a
measurable `sl`, almost surely the unique maximizer of `s ↦ G₀(s) + ½ d'(θ₀) s²`, such that
`n^{1/3}(θ̂ₙ − θ₀) ⇝ sl`. Under Condition MS, `H₀ = −d'(θ₀)` is `H_MS` and
`f(θ₀) = E[f_{x₁|x₂}(−x₂θ₀ | x₂) |x₂|]`, so the covariance is `C_MS` of Corollary MS for `d = 1`
(these identifications are not formalized).

**Conditions** (a form of Condition MS, p. 14; see the module docstring), with
`F(θ) = P(x₂ ≠ 0, −x₁/x₂ ≤ θ)` (`msF`) and `M_MS(θ) = E m_MS(z, θ)`:
* `F` is continuous; `F` has a derivative `f` on `ball θ₀ η`, continuous there;
* `M_MS` has a derivative `d` on `ball θ₀ η`, `d` has a derivative `d'` there, continuous at
  `θ₀`, and `d'(θ₀) ≠ 0`;
* `Θ` is compact, `ball θ₀ η ⊆ Θ`, and `θ₀` is the unique maximizer of `M_MS` on `Θ`.

**Proof.** The threshold representation `msCrit_eq` and `weakConv_thrEstimator_argmax`, with
`F_{|τ|} = F_{τ²} = F` (`thrCdf_abs_msTau`, `thrCdf_sq_msTau`), `M_MS = E thrCrit`
(`integral_msCrit_eq`) and the transfer of near maximization (`tendsto_near_thrCrit_of_msCrit`).
Condition CRA (i)–(v), Pollard's maximal inequality for the half-line classes (from their VC
property and the library's Theorems 2.6.7 and 2.14.1) and the limit process are all proved in
`weakConv_thrEstimator_argmax`.

**Non-vacuity.** `weakConv_msExample_argmax` is the instance for `msExample`. -/
theorem weakConv_msEstimator_argmax (P : Measure (Bool × ℝ × ℝ)) [IsProbabilityMeasure P]
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (msF P)) {f : ℝ → ℝ} (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (msF P) (f θ) θ)
    (hfc : ContinuousOn f (ball θ0 η)) {d d' : ℝ → ℝ}
    (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, msCrit θ z ∂P) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCrit θ z ∂P < ∫ z, msCrit θ0 z ∂P)
    {θhat : ∀ n, (Fin n → Bool × ℝ × ℝ) → ℝ} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCrit (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i)}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov (f θ0)) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  have hM : (fun θ => ∫ z, msCrit θ z ∂P) = fun θ => ∫ z, thrCrit msC msTau msT θ z ∂P :=
    funext fun θ => integral_msCrit_eq P hF θ
  have hF1 := thrCdf_abs_msTau P
  have hF2 := thrCdf_sq_msTau P
  have hF' : Continuous (thrCdf P (fun z => |msTau z|) msT) := by rw [hF1]; exact hF
  have hFd' : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => |msTau z|) msT) (f θ) θ := by
    rw [hF1]; exact hFd
  have hv : HasDerivAt (thrCdf P (fun z => msTau z ^ 2) msT) (f θ0) θ0 := by
    rw [hF2]; exact hFd θ0 (mem_ball_self hη)
  have hDd' : ∀ θ ∈ ball θ0 η,
      HasDerivAt (fun θ => ∫ z, thrCrit msC msTau msT θ z ∂P) (d θ) θ := by
    rw [← hM]; exact hDd
  refine weakConv_thrEstimator_argmax P measurable_msC measurable_msTau measurable_msT
    abs_msC_le_one abs_msTau_le_one hΘ hη hint hF' hFd' hfc hv hDd' hdd hd'c hd'0 ?_ hθhatΘ
    (tendsto_near_thrCrit_of_msCrit P hF hnear)
  intro θ hθ hne
  rw [← integral_msCrit_eq P hF, ← integral_msCrit_eq P hF]
  exact huniq θ hθ hne

end Display9

/-! ### Exact maximizers -/

section Estimator

/-- `M̂ₙ(θ) = n⁻¹ ∑ᵢ m_MS(zᵢ, θ)` takes finitely many values, so it attains its maximum on every
nonempty `Θ`: exact maximizers exist. -/
theorem exists_isMaxOn_sampleMean_msCrit {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Bool × ℝ × ℝ) : ∃ θ ∈ Θ, ∀ θ' ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCrit θ' (x i) ≤ (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i) := by
  set g : ℝ → ℝ := fun θ => (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i)
  set G : (Fin n → Bool) → ℝ := fun v => (n : ℝ)⁻¹ * ∑ i,
    boolSign (x i).1 * (if v i then 1 else 0)
  have hgG : ∀ θ, g θ = G fun i => decide (0 ≤ (x i).2.1 + (x i).2.2 * θ) := by
    intro θ
    simp only [g, G]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ (x i).2.1 + (x i).2.2 * θ <;> simp [msCrit, h]
  have hfin : (g '' Θ).Finite :=
    (Set.finite_range G).subset (by rintro _ ⟨θ, -, rfl⟩; exact ⟨_, (hgG θ).symm⟩)
  have hne : (g '' Θ).Nonempty := hΘ.image g
  obtain ⟨θ, hθ, hθeq⟩ := hne.csSup_mem hfin
  refine ⟨θ, hθ, fun θ' hθ' => ?_⟩
  change g θ' ≤ g θ
  rw [hθeq]
  exact le_csSup hfin.bddAbove (mem_image_of_mem g hθ')

/-- An exact maximizer of the maximum score criterion `M̂ₙ` over `Θ` (for `Θ` nonempty). -/
noncomputable def msEstimator {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ)
    (x : Fin n → Bool × ℝ × ℝ) : ℝ :=
  Classical.choose (exists_isMaxOn_sampleMean_msCrit hΘ n x)

theorem msEstimator_mem {Θ : Set ℝ} (hΘ : Θ.Nonempty) (n : ℕ) (x : Fin n → Bool × ℝ × ℝ) :
    msEstimator hΘ n x ∈ Θ :=
  (Classical.choose_spec (exists_isMaxOn_sampleMean_msCrit hΘ n x)).1

/-- **Exact maximizers satisfy the near-maximization hypothesis** of
`weakConv_msEstimator_argmax`, for every law `P` (the events are empty). -/
theorem tendsto_near_msEstimator (P : Measure (Bool × ℝ × ℝ)) {Θ : Set ℝ} (hΘ : Θ.Nonempty)
    {r : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, msCrit (msEstimator hΘ n x) (x i) + ε / r n ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, msCrit θ (x i)}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Eq.trans (congrArg (fun s => (Measure.pi fun _ : Fin n => P) s) ?_)
    (measure_empty (μ := Measure.pi fun _ : Fin n => P))
  ext x
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
  intro θ hθ
  have h := (Classical.choose_spec (exists_isMaxOn_sampleMean_msCrit hΘ n x)).2 θ hθ
  have : 0 ≤ ε / r n ^ 2 := div_nonneg hε.le (sq_nonneg _)
  exact h.trans (le_add_of_nonneg_right this)

end Estimator

/-! ### A concrete model -/

section Example

/-- `w = (y, x) ↦ (y, 2x − 1, 1)`. -/
def msPlus (w : Bool × ℝ) : Bool × ℝ × ℝ := (w.1, 2 * w.2 - 1, 1)

/-- `w = (y, x) ↦ (y, 2x − 1, −1)`. -/
def msMinus (w : Bool × ℝ) : Bool × ℝ × ℝ := (w.1, 2 * w.2 - 1, -1)

theorem measurable_msPlus : Measurable msPlus := by unfold msPlus; fun_prop

theorem measurable_msMinus : Measurable msMinus := by unfold msMinus; fun_prop

/-- **A concrete model for the maximum score estimator**: `x₂ = ±1` with probability `1/2`
each, independent of `x₁ ~ Uniform[−1, 1]`, and `P(y = 1 | x) = (1 + x₁)/2`; that is,
`y = 1(x₁ + x₂θ₀ + u ≥ 0)` with `θ₀ = 0` and `u | x ~ Uniform[−1, 1]` (so `Median(u | x) = 0`).
It is the mixture with weights `1/2` of the images of `ermExample` (`x ~ Uniform[0, 1]`,
`P(y = 1 | x) = x`) under `msPlus` and `msMinus`. -/
noncomputable def msExample : Measure (Bool × ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0) • ermExample.map msPlus + (2⁻¹ : ℝ≥0) • ermExample.map msMinus

instance : IsProbabilityMeasure msExample := by
  constructor
  rw [msExample, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply measurable_msPlus MeasurableSet.univ,
    Measure.map_apply measurable_msMinus MeasurableSet.univ, preimage_univ, preimage_univ,
    measure_univ, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by norm_num, one_smul]

/-- Integrals against `msExample`. -/
theorem integral_msExample {g : Bool × ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂msExample = 2⁻¹ * ∫ w, g (msPlus w) ∂ermExample +
      2⁻¹ * ∫ w, g (msMinus w) ∂ermExample := by
  have hint : ∀ μ : Measure (Bool × ℝ × ℝ), IsFiniteMeasure μ → Integrable g μ := fun μ _ =>
    Integrable.of_bound hg.aestronglyMeasurable C
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)
  rw [msExample, integral_add_measure (hint _ inferInstance) (hint _ inferInstance),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_map measurable_msPlus.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_msMinus.aemeasurable hg.aestronglyMeasurable]
  simp only [NNReal.smul_def, NNReal.coe_inv, NNReal.coe_ofNat, smul_eq_mul]

theorem ermF_ermExample {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ermF ermExample θ = θ := by
  rw [ermF_eq_add, ermA_ermExample h0 h1, ermB_ermExample h0 h1]; ring

theorem ermExample_feature_eq (b : ℝ) : ermExample {w : Bool × ℝ | w.2 = b} = 0 := by
  have hS : MeasurableSet {z : Bool × ℝ | z.2 = b} := measurable_snd (measurableSet_singleton b)
  have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.2 = b} = {b} := by ext; simp
  have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.2 = b} = {b} := by ext; simp
  rw [ermExample_apply hS, e1, e2, unitWithDensity_singleton, unitWithDensity_singleton,
    add_zero]

theorem integral_label_ermExample :
    ∫ w, (if w.1 then (1 : ℝ) else 0) ∂ermExample = 2⁻¹ := by
  have hS := measurableSet_label_eq true
  have e : (fun w : Bool × ℝ => if w.1 then (1 : ℝ) else 0) =
      {z : Bool × ℝ | z.1 = true}.indicator 1 := by
    funext w; obtain ⟨b, x⟩ := w; cases b <;> simp [indicator]
  have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.1 = true} = univ := by ext; simp
  have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.1 = true} = ∅ := by ext; simp
  rw [e, integral_indicator_one hS, measureReal_def, ermExample_apply hS, e1, e2,
    measure_empty, add_zero, unitWithDensity_univ (g := fun x => x) continuous_id'
      (fun x h _ => h), integral_id_zero_to, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem measureReal_label_false_ermExample : ermExample.real {z | z.1 = false} = 1 / 2 := by
  have hS := measurableSet_label_eq false
  have e1 : Prod.mk true ⁻¹' {z : Bool × ℝ | z.1 = false} = ∅ := by ext; simp
  have e2 : Prod.mk false ⁻¹' {z : Bool × ℝ | z.1 = false} = univ := by ext; simp
  rw [measureReal_def, ermExample_apply hS, e1, e2, measure_empty, zero_add,
    unitWithDensity_univ (g := fun x => 1 - x) (continuous_const.sub continuous_id')
    (fun x _ h => by linarith),
    integral_one_sub_id_zero_to, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The distribution function of `t = −x₁/x₂` in the model:
`F(θ) = ½ (1 − F_x((1 − θ)/2)) + ½ F_x((1 + θ)/2)` with `F_x = ermF ermExample`. -/
theorem msF_msExample (θ : ℝ) :
    msF msExample θ = 2⁻¹ * (1 - ermF ermExample ((1 - θ) / 2)) +
      2⁻¹ * ermF ermExample ((1 + θ) / 2) := by
  rw [← thrCdf_abs_msTau]
  show ∫ z, |msTau z| * leInd θ (msT z) ∂msExample = _
  rw [integral_msExample (g := fun z => |msTau z| * leInd θ (msT z))
    ((continuous_abs.measurable.comp measurable_msTau).mul
    (measurable_leInd_comp measurable_msT θ)) (C := 1) (fun z => by
      rw [abs_mul, abs_abs, abs_of_nonneg (leInd_nonneg _ _)]
      nlinarith [abs_msTau_le_one z, leInd_le_one θ (msT z), leInd_nonneg θ (msT z),
        abs_nonneg (msTau z)])]
  have hp : ∀ w : Bool × ℝ, |msTau (msPlus w)| * leInd θ (msT (msPlus w)) =
      1 - ltInd ((1 - θ) / 2) w.2 := by
    intro w
    have ha : |msTau (msPlus w)| = 1 := by rw [abs_msTau_eq]; simp [msPlus]
    rw [ha, one_mul, leInd_eq_ite]
    simp only [msT, msPlus, div_one]
    rcases lt_or_ge w.2 ((1 - θ) / 2) with h | h
    · rw [ltInd_of_lt h, ite_eq_right (by intro h'; linarith)]; ring
    · rw [ltInd_of_le h, ite_eq_left (by linarith)]; ring
  have hm : ∀ᵐ w ∂ermExample, |msTau (msMinus w)| * leInd θ (msT (msMinus w)) =
      ltInd ((1 + θ) / 2) w.2 := by
    have hnull : ∀ᵐ w ∂ermExample, w.2 ≠ (1 + θ) / 2 := by
      rw [ae_iff]; simpa using ermExample_feature_eq ((1 + θ) / 2)
    filter_upwards [hnull] with w hw
    have ha : |msTau (msMinus w)| = 1 := by rw [abs_msTau_eq]; simp [msMinus]
    rw [ha, one_mul, leInd_eq_ite]
    simp only [msT, msMinus, neg_div_neg_eq, div_one]
    rcases lt_or_gt_of_ne hw with h | h
    · rw [ltInd_of_lt h, ite_eq_left (by linarith)]
    · rw [ltInd_of_le h.le, ite_eq_right (by intro h'; linarith)]
  rw [integral_congr_ae hm, integral_congr_ae (Eventually.of_forall hp),
    integral_sub (integrable_const _) (integrable_ltInd_comp_snd _ _), integral_const,
    integral_ltInd_comp_snd, integral_ltInd_comp_snd]
  simp

/-- `m_MS(msPlus w, θ) = m_ERM(w, (1 − θ)/2) + 1(y = 1)`. -/
theorem msCrit_msPlus (θ : ℝ) (w : Bool × ℝ) :
    msCrit θ (msPlus w) = ermCrit ((1 - θ) / 2) w + if w.1 then 1 else 0 := by
  rw [ermCrit_eq]
  simp only [msCrit, msPlus, one_mul]
  rcases lt_or_ge w.2 ((1 - θ) / 2) with h | h
  · rw [ltInd_of_lt h, ite_eq_right (by intro h'; linarith)]
    cases w.1 <;> simp
  · rw [ltInd_of_le h, ite_eq_left (by linarith)]
    cases w.1 <;> simp

/-- `m_MS(msMinus w, θ) = m_ERM(w, (1 + θ)/2) + 1(y = 1)`. -/
theorem msCrit_msMinus (θ : ℝ) (w : Bool × ℝ) :
    msCrit θ (msMinus w) = ermCrit ((1 + θ) / 2) w + if w.1 then 1 else 0 := by
  rw [ermCrit_eq]
  simp only [msCrit, msMinus, neg_mul, one_mul]
  rcases lt_or_ge w.2 ((1 + θ) / 2) with h | h
  · rw [ltInd_of_lt h, ite_eq_right (by intro h'; linarith)]
    cases w.1 <;> simp
  · rw [ltInd_of_le h, ite_eq_left (by linarith)]
    cases w.1 <;> simp

theorem integral_ermCrit_add_label_ermExample {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∫ w, (ermCrit a w + if w.1 then (1 : ℝ) else 0) ∂ermExample = a - a ^ 2 := by
  have hl : Integrable (fun w : Bool × ℝ => if w.1 then (1 : ℝ) else 0) ermExample :=
    Integrable.of_bound ((measurable_of_countable fun b : Bool => if b then (1 : ℝ) else 0).comp
      measurable_fst).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by cases w.1 <;> simp)
  rw [integral_add (integrable_ermCrit _ a) hl, integral_label_ermExample, integral_ermCrit,
    ermA_ermExample h0 h1, ermB_ermExample h0 h1, measureReal_label_false_ermExample]
  ring

/-- **The population criterion of the model**: `M_MS(θ) = (1 − θ²)/4` on `[−1, 1]`. -/
theorem integral_msCrit_msExample {θ : ℝ} (h0 : -1 ≤ θ) (h1 : θ ≤ 1) :
    ∫ z, msCrit θ z ∂msExample = (1 - θ ^ 2) / 4 := by
  rw [integral_msExample (measurable_msCrit θ) (C := 1) (fun z => by
      rw [msCrit, abs_mul, abs_boolSign, one_mul]; split_ifs <;> norm_num)]
  simp_rw [msCrit_msPlus, msCrit_msMinus]
  rw [integral_ermCrit_add_label_ermExample (by linarith) (by linarith),
    integral_ermCrit_add_label_ermExample (by linarith) (by linarith)]
  ring

/-- **Non-vacuity of the conditions of `weakConv_msEstimator_argmax`**: for `msExample`,
`Θ = [−1, 1]`, `θ₀ = 0`, `η = 1`, `F(θ) = (1 + θ)/2` near `0` (so `f = 1/2`), `d(θ) = −θ/2` and
`d' = −1/2` (so `H₀ = 1/2`, which is `H_MS = 2E[f_u(0) f_{x₁|x₂}(0) x₂²] = 2 · ½ · ½`), every
condition holds: continuity of `F`, the derivative conditions, continuity of `d'` at `θ₀`,
`d'(θ₀) ≠ 0`, `ball θ₀ η ⊆ Θ`, compactness, and unique maximization of `M_MS`. -/
theorem msExample_conditions :
    Continuous (msF msExample) ∧
    (∀ θ ∈ ball (0 : ℝ) 1, HasDerivAt (msF msExample) ((fun _ => (2⁻¹ : ℝ)) θ) θ) ∧
    ContinuousOn (fun _ : ℝ => (2⁻¹ : ℝ)) (ball 0 1) ∧
    (∀ θ ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun θ => ∫ z, msCrit θ z ∂msExample) (-θ / 2) θ) ∧
    (∀ θ ∈ ball (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => -θ / 2) (-2⁻¹) θ) ∧
    ContinuousAt (fun _ : ℝ => (-2⁻¹ : ℝ)) 0 ∧ (0 : ℝ) < 1 ∧ ((-2⁻¹ : ℝ) ≠ 0) ∧
    ball (0 : ℝ) 1 ⊆ Icc (-1) 1 ∧ IsCompact (Icc (-1 : ℝ) 1) ∧
    ∀ θ ∈ Icc (-1 : ℝ) 1, θ ≠ 0 →
      ∫ z, msCrit θ z ∂msExample < ∫ z, msCrit 0 z ∂msExample := by
  have hball : ∀ θ ∈ ball (0 : ℝ) 1, -1 < θ ∧ θ < 1 := by
    intro θ hθ
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hθ
    exact hθ
  have hnhds : ∀ θ ∈ ball (0 : ℝ) 1, ∀ᶠ u in 𝓝 θ, -1 ≤ u ∧ u ≤ 1 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hball θ hθ
    filter_upwards [lt_mem_nhds h0, gt_mem_nhds h1] with u hu0 hu1
    exact ⟨hu0.le, hu1.le⟩
  have hFeq : ∀ θ, -1 ≤ θ → θ ≤ 1 → msF msExample θ = (1 + θ) / 2 := by
    intro θ h0 h1
    rw [msF_msExample, ermF_ermExample (by linarith) (by linarith),
      ermF_ermExample (by linarith) (by linarith)]
    ring
  have hFc : Continuous (ermF ermExample) := ermExample_conditions.1
  refine ⟨?_, fun θ hθ => ?_, continuousOn_const, fun θ hθ => ?_, fun θ _ => ?_,
    continuousAt_const, by norm_num, by norm_num, fun θ hθ => ?_, isCompact_Icc,
    fun θ hθ hne => ?_⟩
  · have : msF msExample = fun θ => 2⁻¹ * (1 - ermF ermExample ((1 - θ) / 2)) +
        2⁻¹ * ermF ermExample ((1 + θ) / 2) := funext msF_msExample
    rw [this]
    fun_prop
  · have h : HasDerivAt (fun θ : ℝ => (1 + θ) / 2) 2⁻¹ θ := by
      simpa using ((hasDerivAt_id θ).const_add 1).div_const 2
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnhds θ hθ] with u hu
    exact hFeq u hu.1 hu.2
  · have h : HasDerivAt (fun θ : ℝ => (1 - θ ^ 2) / 4) (-θ / 2) θ := by
      have := ((hasDerivAt_pow 2 θ).const_sub 1).div_const 4
      convert this using 1; ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hnhds θ hθ] with u hu
    exact integral_msCrit_msExample hu.1 hu.2
  · refine (((hasDerivAt_id θ).const_mul (-2⁻¹ : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)
    show -u / 2 = -2⁻¹ * u
    ring
  · obtain ⟨h0, h1⟩ := hball θ hθ; exact ⟨h0.le, h1.le⟩
  · rw [integral_msCrit_msExample hθ.1 hθ.2, integral_msCrit_msExample (by norm_num)
      (by norm_num)]
    have : 0 < θ ^ 2 := by positivity
    linarith

/-- **Display (9) for the concrete model `msExample`, with no hypotheses** (`x₂ = ±1`,
`x₁ ~ Uniform[−1, 1]`, `P(y = 1 | x) = (1 + x₁)/2`, `Θ = [−1, 1]`, `θ₀ = 0`, the exact
maximizer `θ̂ₙ = msEstimator` of the paper's criterion): there are a probability space
`(Ω', P')`, a two-sided Brownian motion `G₀` with variance parameter `1/2` (covariance
`½ min(|s|, |t|) 1(sgn s = sgn t)`, every path continuous) and a measurable `sl`, almost surely
the unique maximizer of `s ↦ G₀(s) − s²/4`, with `n^{1/3} θ̂ₙ ⇝ sl`. -/
theorem weakConv_msExample_argmax :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov 2⁻¹) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω → G0 ω s - s ^ 2 / 4 < G0 ω (sl ω) - sl ω ^ 2 / 4) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => msExample)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) •
          (msEstimator (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) n x - 0)) atTop
        (P'.map sl) := by
  obtain ⟨hF, hFd, hfc, hDd, hdd, hd'c, hη, hd'0, hint, hΘ, huniq⟩ := msExample_conditions
  obtain ⟨Ω', _, P', G0, sl, hP', hG0c, hG0, hslm, hmax, hw⟩ :=
    weakConv_msEstimator_argmax msExample hΘ hη hint hF hFd hfc hDd hdd hd'c hd'0 huniq
      (fun n x => msEstimator_mem _ n x) (fun ε hε => tendsto_near_msEstimator msExample _ hε)
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, ?_, hw⟩
  filter_upwards [hmax] with ω h s hs
  have e : ∀ u : ℝ, G0 ω u + -2⁻¹ * u ^ 2 / 2 = G0 ω u - u ^ 2 / 4 := fun u => by ring
  simpa only [e] using h s hs

end Example

end CubeRoot

end EmpiricalProcess
