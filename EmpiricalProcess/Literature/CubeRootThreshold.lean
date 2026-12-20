/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootPollard

/-!
# Cattaneo, Jansson and Nagasawa (2020): one-dimensional threshold criteria

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Theorem 1, display (9) (p. 2210), for criteria
of the form

`m(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ)`,  `θ ∈ ℝ`,

with measurable `c`, `τ`, `t` and `|c|, |τ| ≤ 1` (`thrCrit`). This covers the maximum score
criterion of Section 4.1 with one free coefficient (`d = 1`; see
`EmpiricalProcess.Literature.CubeRootMaxScore`), up to a null set, and, up to the convention at
ties, the empirical risk criterion of Section 4.4. Condition CRA (i)–(v) (p. 2209, with `qₙ = 1`
and `rₙ = n^{1/3}`; the benchmark form is Condition CRA0 of the Supplemental Material, p. 14)
is verified from conditions on the weighted distribution functions
`F_w(θ) = E[w(z) 1(t(z) ≤ θ)]` (`thrCdf`) with `w = |τ|` and `w = τ²`, and on
`M₀(θ) = E m(z, θ)`. Pollard's maximal inequality is proved from the library's Theorems 2.6.7
and 2.14.1, and the limit process is the constructed two-sided Brownian motion, so display (9)
holds with no literature hypothesis.

## Main declarations

* `thrCrit`, `thrCdf`, `thrEnv`: the criterion, the weighted distribution functions and the
  envelope `d̄^δ(z) = |τ(z)| 1(t(z) ∈ (θ₀ − δ, θ₀ + δ])` of the classes `𝒟^δ`.
* `integral_thrCrit`, `integral_thrCrit_sub_mul_sub`, `integral_abs_thrCrit_sub_eq`,
  `integral_thrEnv_sq`: the population quantities of Condition CRA in terms of `F_w`.
* `card_le_two_of_shatters_subgraph_of_monotone`: a family of functions that is monotone in a
  real parameter on a set and antitone on its complement has subgraphs shattering no three
  points.
* `exists_countable_rightApprox`, `exists_countable_approx_thrCrit`,
  `exists_countable_approx_cubeRootClass_thrCrit`: pointwise separability (right continuity of
  `θ ↦ 1(t ≤ θ)`).
* `exists_pollard_thrCrit`: Pollard's maximal inequality (Pollard (1989), Theorem 4.2) for the
  classes `{m(·, θ)}` and `𝒟^δ`.
* `weakConv_thrEstimator_argmax`: **Theorem 1, display (9), for threshold criteria**.

## Deviations

* Condition CRA (ii)'s twice continuous differentiability is used in the form: `M₀` has a
  derivative `d` on a ball around `θ₀`, `d` has a derivative `d'` there, continuous at `θ₀`, and
  `d'(θ₀) ≠ 0`; `H₀ = −d'(θ₀) > 0` is then derived from the maximality of `θ₀`.
* The conclusion is existential in the limit process, as in
  `weakConv_ermEstimator_argmax_of_conditions`.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### The indicator `1(x ≤ a)` -/

section Indicator

/-- The closed half-line indicator `x ↦ 1(x ≤ a)`. -/
noncomputable def leInd (a x : ℝ) : ℝ := (Iic a).indicator 1 x

theorem leInd_of_le {a x : ℝ} (h : x ≤ a) : leInd a x = 1 := by
  simp [leInd, indicator_of_mem (show x ∈ Iic a from h)]

theorem leInd_of_lt {a x : ℝ} (h : a < x) : leInd a x = 0 := by
  simp [leInd, indicator_of_notMem (show x ∉ Iic a from not_le.2 h)]

theorem leInd_mul (a b x : ℝ) : leInd a x * leInd b x = leInd (min a b) x := by
  rcases le_or_gt x a with ha | ha <;> rcases le_or_gt x b with hb | hb
  · rw [leInd_of_le ha, leInd_of_le hb, leInd_of_le (le_min ha hb)]; ring
  · rw [leInd_of_lt hb, leInd_of_lt ((min_le_right a b).trans_lt hb)]; ring
  · rw [leInd_of_lt ha, leInd_of_lt ((min_le_left a b).trans_lt ha)]; ring
  · rw [leInd_of_lt ha, leInd_of_lt ((min_le_left a b).trans_lt ha)]; ring

theorem leInd_nonneg (a x : ℝ) : 0 ≤ leInd a x := by
  unfold leInd; exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem leInd_le_one (a x : ℝ) : leInd a x ≤ 1 := by
  rcases le_or_gt x a with h | h
  · rw [leInd_of_le h]
  · rw [leInd_of_lt h]; exact zero_le_one

theorem leInd_mono {a b : ℝ} (h : a ≤ b) (x : ℝ) : leInd a x ≤ leInd b x := by
  rcases le_or_gt x a with ha | ha
  · rw [leInd_of_le ha, leInd_of_le (ha.trans h)]
  · rw [leInd_of_lt ha]; exact leInd_nonneg _ _

theorem abs_leInd_sub_le_one (a b x : ℝ) : |leInd a x - leInd b x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [leInd_nonneg a x, leInd_le_one a x, leInd_nonneg b x,
    leInd_le_one b x]

theorem measurable_leInd_comp {𝒳 : Type*} [MeasurableSpace 𝒳] {t : 𝒳 → ℝ} (ht : Measurable t)
    (a : ℝ) : Measurable fun z => leInd a (t z) :=
  (measurable_const.indicator measurableSet_Iic).comp ht

/-- `1(x ≤ uₖ) → 1(x ≤ s)` when `uₖ ≥ s` and `uₖ → s` (right continuity in the threshold). -/
theorem tendsto_leInd_of_ge {u : ℕ → ℝ} {s : ℝ} (hge : ∀ k, s ≤ u k)
    (hu : Tendsto u atTop (𝓝 s)) (x : ℝ) :
    Tendsto (fun k => leInd (u k) x) atTop (𝓝 (leInd s x)) := by
  refine (tendsto_const_nhds (x := leInd s x)).congr' ?_
  rcases le_or_gt x s with h | h
  · exact Eventually.of_forall fun k => by
      change leInd s x = leInd (u k) x
      rw [leInd_of_le h, leInd_of_le (h.trans (hge k))]
  · filter_upwards [hu.eventually (gt_mem_nhds h)] with k hk
    rw [leInd_of_lt h, leInd_of_lt hk]

/-- `1(a < x ≤ b) = 1(x ≤ b) − 1(x ≤ a)` for `a ≤ b`. -/
theorem indicator_Ioc_eq_leInd_sub {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (Ioc a b).indicator 1 x = leInd b x - leInd a x := by
  rcases le_or_gt x a with h1 | h1
  · rw [leInd_of_le h1, leInd_of_le (h1.trans hab), indicator_of_notMem (show x ∉ Ioc a b from fun h => (not_lt.2 h1) h.1)]; ring
  rcases le_or_gt x b with h2 | h2
  · rw [leInd_of_lt h1, leInd_of_le h2, indicator_of_mem (show x ∈ Ioc a b from ⟨h1, h2⟩)]
    simp
  · rw [leInd_of_lt h1, leInd_of_lt h2, indicator_of_notMem (show x ∉ Ioc a b from fun h => (not_le.2 h2) h.2)]; ring

end Indicator

/-! ### The criterion -/

section Criterion

private theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

variable {𝒳 : Type*}

/-- A **threshold criterion** `m(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ)`, `θ ∈ ℝ`. -/
noncomputable def thrCrit (c τ t : 𝒳 → ℝ) (θ : ℝ) (z : 𝒳) : ℝ := c z + τ z * leInd θ (t z)

theorem thrCrit_sub (c τ t : 𝒳 → ℝ) (θ θ' : ℝ) (z : 𝒳) :
    thrCrit c τ t θ z - thrCrit c τ t θ' z = τ z * (leInd θ (t z) - leInd θ' (t z)) := by
  unfold thrCrit; ring

theorem abs_thrCrit_sub_le_one {c τ t : 𝒳 → ℝ} (hτ1 : ∀ z, |τ z| ≤ 1) (θ θ' : ℝ) (z : 𝒳) :
    |thrCrit c τ t θ z - thrCrit c τ t θ' z| ≤ 1 := by
  rw [thrCrit_sub, abs_mul]
  exact mul_le_one_aux (hτ1 z) (abs_nonneg _) (abs_leInd_sub_le_one _ _ _)

theorem abs_thrCrit_le_two {c τ t : 𝒳 → ℝ} (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1)
    (θ : ℝ) (z : 𝒳) : |thrCrit c τ t θ z| ≤ 2 := by
  unfold thrCrit
  have h2 : |τ z * leInd θ (t z)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (leInd_nonneg _ _)]
    exact mul_le_one_aux (hτ1 z) (leInd_nonneg _ _) (leInd_le_one _ _)
  linarith [abs_add_le (c z) (τ z * leInd θ (t z)), hc1 z]

/-- The product of two increments:
`(m(θ) − m(θ₀))(m(θ') − m(θ₀)) = τ² (1(t ≤ θ₀) − 1(t ≤ θ₀ ∧ θ') − 1(t ≤ θ ∧ θ₀) + 1(t ≤ θ ∧ θ'))`.
-/
theorem thrCrit_sub_mul_sub (c τ t : 𝒳 → ℝ) (θ θ' θ0 : ℝ) (z : 𝒳) :
    (thrCrit c τ t θ z - thrCrit c τ t θ0 z) * (thrCrit c τ t θ' z - thrCrit c τ t θ0 z) =
      τ z ^ 2 * (leInd θ0 (t z) - leInd (min θ0 θ') (t z) - leInd (min θ θ0) (t z) +
        leInd (min θ θ') (t z)) := by
  rw [thrCrit_sub, thrCrit_sub]
  have e1 := leInd_mul θ0 θ0 (t z)
  have e2 := leInd_mul θ0 θ' (t z)
  have e3 := leInd_mul θ θ0 (t z)
  have e4 := leInd_mul θ θ' (t z)
  rw [min_self] at e1
  calc τ z * (leInd θ (t z) - leInd θ0 (t z)) * (τ z * (leInd θ' (t z) - leInd θ0 (t z)))
      = τ z ^ 2 * (leInd θ (t z) * leInd θ' (t z) - leInd θ (t z) * leInd θ0 (t z) -
          leInd θ0 (t z) * leInd θ' (t z) + leInd θ0 (t z) * leInd θ0 (t z)) := by ring
    _ = _ := by rw [e1, e2, e3, e4]; ring

variable [MeasurableSpace 𝒳]

theorem measurable_thrCrit {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (θ : ℝ) : Measurable (thrCrit c τ t θ) :=
  hc.add (hτ.mul (measurable_leInd_comp ht θ))

/-- The envelope `d̄^δ(z) = |τ(z)| 1(t(z) ∈ (θ₀ − δ, θ₀ + δ])` of the class `𝒟^δ` of
Condition CRA (iii). -/
noncomputable def thrEnv (τ t : 𝒳 → ℝ) (θ0 δ : ℝ) (z : 𝒳) : ℝ :=
  |τ z| * (Ioc (θ0 - δ) (θ0 + δ)).indicator 1 (t z)

omit [MeasurableSpace 𝒳] in
private theorem indicator_one_nonneg' (S : Set ℝ) (x : ℝ) : 0 ≤ S.indicator (1 : ℝ → ℝ) x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

omit [MeasurableSpace 𝒳] in
private theorem indicator_one_le_one' (S : Set ℝ) (x : ℝ) : S.indicator (1 : ℝ → ℝ) x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [h]

omit [MeasurableSpace 𝒳] in
theorem thrEnv_nonneg (τ t : 𝒳 → ℝ) (θ0 δ : ℝ) (z : 𝒳) : 0 ≤ thrEnv τ t θ0 δ z :=
  mul_nonneg (abs_nonneg _) (indicator_one_nonneg' _ _)

omit [MeasurableSpace 𝒳] in
theorem thrEnv_le_one {τ : 𝒳 → ℝ} (hτ1 : ∀ z, |τ z| ≤ 1) (t : 𝒳 → ℝ) (θ0 δ : ℝ) (z : 𝒳) :
    thrEnv τ t θ0 δ z ≤ 1 :=
  mul_le_one_aux (hτ1 z) (indicator_one_nonneg' _ _) (indicator_one_le_one' _ _)

theorem measurable_thrEnv {τ t : 𝒳 → ℝ} (hτ : Measurable τ) (ht : Measurable t) (θ0 δ : ℝ) :
    Measurable (thrEnv τ t θ0 δ) :=
  (continuous_abs.measurable.comp hτ).mul ((measurable_const.indicator measurableSet_Ioc).comp ht)

omit [MeasurableSpace 𝒳] in
/-- The envelope bounds the class `𝒟^δ`: `|m(z, θ) − m(z, θ₀)| ≤ d̄^δ(z)` for `|θ − θ₀| ≤ δ`. -/
theorem abs_thrCrit_sub_le_thrEnv (c τ t : 𝒳 → ℝ) {θ θ0 δ : ℝ} (h : |θ - θ0| ≤ δ) (z : 𝒳) :
    |thrCrit c τ t θ z - thrCrit c τ t θ0 z| ≤ thrEnv τ t θ0 δ z := by
  rw [thrCrit_sub, abs_mul, thrEnv]
  rw [abs_le] at h
  rcases le_or_gt (t z) (min θ θ0) with h1 | h1
  · rw [leInd_of_le (h1.trans (min_le_left _ _)), leInd_of_le (h1.trans (min_le_right _ _)),
      sub_self, abs_zero, mul_zero]
    exact mul_nonneg (abs_nonneg _) (indicator_one_nonneg' _ _)
  rcases le_or_gt (t z) (max θ θ0) with h2 | h2
  · have hmem : t z ∈ Ioc (θ0 - δ) (θ0 + δ) :=
      ⟨lt_of_le_of_lt (le_min (by linarith) (by linarith)) h1,
        h2.trans (max_le (by linarith) (by linarith))⟩
    rw [indicator_of_mem hmem]
    simpa using mul_le_mul_of_nonneg_left (abs_leInd_sub_le_one θ θ0 (t z)) (abs_nonneg (τ z))
  · rw [leInd_of_lt ((le_max_left _ _).trans_lt h2), leInd_of_lt ((le_max_right _ _).trans_lt h2),
      sub_self, abs_zero, mul_zero]
    exact mul_nonneg (abs_nonneg _) (indicator_one_nonneg' _ _)

omit [MeasurableSpace 𝒳] in
theorem thrEnv_sq {τ t : 𝒳 → ℝ} {θ0 δ : ℝ} (hδ : 0 ≤ δ) (z : 𝒳) :
    thrEnv τ t θ0 δ z ^ 2 = τ z ^ 2 * (leInd (θ0 + δ) (t z) - leInd (θ0 - δ) (t z)) := by
  rw [thrEnv, ← indicator_Ioc_eq_leInd_sub (by linarith), mul_pow, sq_abs]
  congr 1
  by_cases h : t z ∈ Ioc (θ0 - δ) (θ0 + δ) <;> simp [h]

end Criterion

/-! ### The population criterion -/

section Population

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)

/-- The weighted distribution function `F_w(θ) = E[w(z) 1(t(z) ≤ θ)]`. -/
noncomputable def thrCdf (w t : 𝒳 → ℝ) (θ : ℝ) : ℝ := ∫ z, w z * leInd θ (t z) ∂P

variable [IsFiniteMeasure P]

theorem integrable_mul_leInd {w t : 𝒳 → ℝ} (hw : Measurable w) (hw1 : ∀ z, |w z| ≤ 1)
    (ht : Measurable t) (θ : ℝ) : Integrable (fun z => w z * leInd θ (t z)) P :=
  Integrable.of_bound (hw.mul (measurable_leInd_comp ht θ)).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (leInd_nonneg _ _)]
      exact mul_le_one_aux (hw1 z) (leInd_nonneg _ _) (leInd_le_one _ _))

theorem integrable_thrCrit {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) (θ : ℝ) :
    Integrable (thrCrit c τ t θ) P :=
  Integrable.of_bound (measurable_thrCrit hc hτ ht θ).aestronglyMeasurable 2
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_thrCrit_le_two hc1 hτ1 θ z)

/-- **The population criterion**: `M₀(θ) = E c(z) + F_τ(θ)`. -/
theorem integral_thrCrit {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) (θ : ℝ) :
    ∫ z, thrCrit c τ t θ z ∂P = ∫ z, c z ∂P + thrCdf P τ t θ := by
  unfold thrCrit thrCdf
  exact integral_add (Integrable.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hc1 z))
    (integrable_mul_leInd P hτ hτ1 ht θ)

theorem thrCdf_sub {w t : 𝒳 → ℝ} (hw : Measurable w) (hw1 : ∀ z, |w z| ≤ 1)
    (ht : Measurable t) (θ θ' : ℝ) :
    thrCdf P w t θ - thrCdf P w t θ' = ∫ z, w z * (leInd θ (t z) - leInd θ' (t z)) ∂P := by
  unfold thrCdf
  rw [← integral_sub (integrable_mul_leInd P hw hw1 ht θ) (integrable_mul_leInd P hw hw1 ht θ')]
  congr 1; funext z; ring

theorem thrCdf_mono {w t : 𝒳 → ℝ} (hw : Measurable w) (hw1 : ∀ z, |w z| ≤ 1)
    (hw0 : ∀ z, 0 ≤ w z) (ht : Measurable t) : Monotone (thrCdf P w t) := by
  intro θ θ' h
  unfold thrCdf
  exact integral_mono (integrable_mul_leInd P hw hw1 ht θ) (integrable_mul_leInd P hw hw1 ht θ')
    fun z => mul_le_mul_of_nonneg_left (leInd_mono h _) (hw0 z)

/-- **Domination of increments**: if `|w| ≤ w'`, then
`|F_w(θ) − F_w(θ')| ≤ |F_{w'}(θ) − F_{w'}(θ')|`. -/
theorem abs_thrCdf_sub_le {w w' t : 𝒳 → ℝ} (hw : Measurable w) (hw' : Measurable w')
    (hww' : ∀ z, |w z| ≤ w' z) (hw'1 : ∀ z, w' z ≤ 1) (ht : Measurable t) (θ θ' : ℝ) :
    |thrCdf P w t θ - thrCdf P w t θ'| ≤ |thrCdf P w' t θ - thrCdf P w' t θ'| := by
  have hw1 : ∀ z, |w z| ≤ 1 := fun z => (hww' z).trans (hw'1 z)
  have hw'1' : ∀ z, |w' z| ≤ 1 := fun z => by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hww' z))]; exact hw'1 z
  wlog h : θ ≤ θ' generalizing θ θ'
  · rw [abs_sub_comm, abs_sub_comm (thrCdf P w' t θ)]; exact this θ' θ (le_of_not_ge h)
  rw [abs_sub_comm, abs_sub_comm (thrCdf P w' t θ), thrCdf_sub P hw hw1 ht,
    thrCdf_sub P hw' hw'1' ht]
  have hi : Integrable (fun z => w' z * (leInd θ' (t z) - leInd θ (t z))) P := by
    have := (integrable_mul_leInd P hw' hw'1' ht θ').sub (integrable_mul_leInd P hw' hw'1' ht θ)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]; ring
  have hnn : 0 ≤ ∫ z, w' z * (leInd θ' (t z) - leInd θ (t z)) ∂P :=
    integral_nonneg fun z => mul_nonneg ((abs_nonneg _).trans (hww' z))
      (sub_nonneg.2 (leInd_mono h _))
  rw [abs_of_nonneg hnn]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun z => abs_nonneg _) hi (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (leInd_mono h _))]
  exact mul_le_mul_of_nonneg_right (hww' z) (sub_nonneg.2 (leInd_mono h _))

/-- **The covariance integrand**: `E[(m(θ) − m(θ₀))(m(θ') − m(θ₀))]
= F₂(θ₀) − F₂(θ₀ ∧ θ') − F₂(θ ∧ θ₀) + F₂(θ ∧ θ')` with `F₂ = F_{τ²}`. -/
theorem integral_thrCrit_sub_mul_sub {c τ t : 𝒳 → ℝ} (hτ : Measurable τ) (ht : Measurable t)
    (hτ1 : ∀ z, |τ z| ≤ 1) (θ θ' θ0 : ℝ) :
    ∫ z, (thrCrit c τ t θ z - thrCrit c τ t θ0 z) * (thrCrit c τ t θ' z - thrCrit c τ t θ0 z)
      ∂P = thrCdf P (fun z => τ z ^ 2) t θ0 - thrCdf P (fun z => τ z ^ 2) t (min θ0 θ') -
        thrCdf P (fun z => τ z ^ 2) t (min θ θ0) + thrCdf P (fun z => τ z ^ 2) t (min θ θ') := by
  have hw : Measurable fun z => τ z ^ 2 := hτ.pow_const 2
  have hw1 : ∀ z, |τ z ^ 2| ≤ 1 := fun z => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hτ1 z)
  have i := integrable_mul_leInd P hw hw1 ht
  simp_rw [thrCrit_sub_mul_sub]
  unfold thrCdf
  have e : ∀ z, τ z ^ 2 * (leInd θ0 (t z) - leInd (min θ0 θ') (t z) - leInd (min θ θ0) (t z) +
      leInd (min θ θ') (t z)) = τ z ^ 2 * leInd θ0 (t z) - τ z ^ 2 * leInd (min θ0 θ') (t z) -
        τ z ^ 2 * leInd (min θ θ0) (t z) + τ z ^ 2 * leInd (min θ θ') (t z) := fun z => by ring
  simp_rw [e]
  rw [integral_add ?_ (i _), integral_sub ?_ (i _), integral_sub (i _) (i _)]
  · exact (i _).sub (i _)
  · exact ((i _).sub (i _)).sub (i _)

/-- `E|m(θ) − m(θ')| = |F₁(θ) − F₁(θ')|` with `F₁ = F_{|τ|}`. -/
theorem integral_abs_thrCrit_sub_eq {c τ t : 𝒳 → ℝ} (hτ : Measurable τ) (ht : Measurable t)
    (hτ1 : ∀ z, |τ z| ≤ 1) (θ θ' : ℝ) :
    ∫ z, |thrCrit c τ t θ z - thrCrit c τ t θ' z| ∂P =
      |thrCdf P (fun z => |τ z|) t θ - thrCdf P (fun z => |τ z|) t θ'| := by
  have hw : Measurable fun z => |τ z| := (continuous_abs.measurable.comp hτ)
  have hw1 : ∀ z, |(|τ z|)| ≤ 1 := fun z => by rw [abs_abs]; exact hτ1 z
  wlog h : θ ≤ θ' generalizing θ θ'
  · simp_rw [abs_sub_comm (thrCrit c τ t θ _)]
    rw [abs_sub_comm]; exact this θ' θ (le_of_not_ge h)
  rw [abs_sub_comm, thrCdf_sub P hw hw1 ht, abs_of_nonneg (integral_nonneg fun z =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.2 (leInd_mono h _)))]
  congr 1; funext z
  rw [thrCrit_sub, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (leInd_mono h _))]

theorem integral_thrEnv_sq {τ t : 𝒳 → ℝ} (hτ : Measurable τ) (ht : Measurable t)
    (hτ1 : ∀ z, |τ z| ≤ 1) {θ0 δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P =
      thrCdf P (fun z => τ z ^ 2) t (θ0 + δ) - thrCdf P (fun z => τ z ^ 2) t (θ0 - δ) := by
  have hw : Measurable fun z => τ z ^ 2 := hτ.pow_const 2
  have hw1 : ∀ z, |τ z ^ 2| ≤ 1 := fun z => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hτ1 z)
  rw [thrCdf_sub P hw hw1 ht]
  congr 1; funext z; exact thrEnv_sq hδ z

/-- `|M₀(θ) − M₀(θ')| ≤ |F₁(θ) − F₁(θ')|`. -/
theorem abs_integral_thrCrit_sub_le {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) (θ θ' : ℝ) :
    |∫ z, thrCrit c τ t θ z ∂P - ∫ z, thrCrit c τ t θ' z ∂P| ≤
      |thrCdf P (fun z => |τ z|) t θ - thrCdf P (fun z => |τ z|) t θ'| := by
  rw [integral_thrCrit P hc hτ ht hc1 hτ1, integral_thrCrit P hc hτ ht hc1 hτ1,
    add_sub_add_left_eq_sub]
  exact abs_thrCdf_sub_le P hτ (continuous_abs.measurable.comp hτ) (fun z => le_rfl) hτ1 ht θ θ'

theorem continuous_integral_thrCrit {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1)
    (hF : Continuous (thrCdf P (fun z => |τ z|) t)) :
    Continuous fun θ => ∫ z, thrCrit c τ t θ z ∂P := by
  refine Metric.continuous_iff.2 fun θ ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hF θ ε hε
  refine ⟨δ, hδ, fun θ' h' => ?_⟩
  rw [Real.dist_eq]
  exact (abs_integral_thrCrit_sub_le P hc hτ ht hc1 hτ1 θ' θ).trans_lt (h θ' h')

end Population

/-! ### Calculus -/

section Calculus

/-- **Local Lipschitz bound**: if `F` has a derivative `f` on `ball θ₀ η`, continuous there,
then `F` is Lipschitz on `closedBall θ₀ (η/2)`. -/
theorem exists_abs_sub_le_mul_of_hasDerivAt {F f : ℝ → ℝ} {θ0 η : ℝ} (hη : 0 < η)
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt F (f θ) θ) (hfc : ContinuousOn f (ball θ0 η)) :
    ∃ L, 0 ≤ L ∧ ∀ u ∈ closedBall θ0 (η / 2), ∀ v ∈ closedBall θ0 (η / 2),
      |F u - F v| ≤ L * |u - v| := by
  have hsub : closedBall θ0 (η / 2) ⊆ ball θ0 η := closedBall_subset_ball (by linarith)
  obtain ⟨L, hL⟩ := (isCompact_closedBall θ0 (η / 2)).exists_bound_of_continuousOn
    (hfc.mono hsub)
  refine ⟨max L 0, le_max_right _ _, fun u hu v hv => ?_⟩
  have h := (convex_closedBall θ0 (η / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := f) (C := max L 0)
    (fun x hx => (hFd x (hsub hx)).hasDerivWithinAt) (fun x hx => (hL x hx).trans
      (le_max_left _ _)) hv hu
  simpa [Real.norm_eq_abs] using h

end Calculus

/-! ### The VC property -/

section VC

variable {𝒳 : Type*}

/-- **Subgraphs of a family monotone on a set and antitone on its complement shatter no three
points**: if `θ ↦ g(θ, z)` is nondecreasing for `z ∈ q` and nonincreasing for `z ∉ q`, then every
finite set shattered by the subgraphs of `{g(θ, ·) : θ ∈ ℝ}` has at most two points (at most one
in each of `q × ℝ`, `qᶜ × ℝ`, on which the traces of the subgraphs form chains). -/
theorem card_le_two_of_shatters_subgraph_of_monotone {g : ℝ → 𝒳 → ℝ} (q : 𝒳 → Prop)
    [DecidablePred q]
    (hmono : ∀ θ1 θ2, θ1 ≤ θ2 → ∀ z, (q z → g θ1 z ≤ g θ2 z) ∧ (¬ q z → g θ2 z ≤ g θ1 z))
    {s : Finset (𝒳 × ℝ)} (hs : Shatters (subgraph '' range g) s) : s.card ≤ 2 := by
  have hchain1 :
      IsChain (· ⊆ ·) ((· ∩ {p : 𝒳 × ℝ | q p.1}) '' (subgraph '' range g)) := by
    rintro _ ⟨_, ⟨_, ⟨θ1, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨θ2, rfl⟩, rfl⟩, rfl⟩ -
    rcases le_total θ1 θ2 with h | h
    · left; rintro p ⟨hp1, hp2⟩
      exact ⟨lt_of_lt_of_le hp1 ((hmono θ1 θ2 h p.1).1 hp2), hp2⟩
    · right; rintro p ⟨hp1, hp2⟩
      exact ⟨lt_of_lt_of_le hp1 ((hmono θ2 θ1 h p.1).1 hp2), hp2⟩
  have hchain2 :
      IsChain (· ⊆ ·) ((· ∩ {p : 𝒳 × ℝ | ¬ q p.1}) '' (subgraph '' range g)) := by
    rintro _ ⟨_, ⟨_, ⟨θ1, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨θ2, rfl⟩, rfl⟩, rfl⟩ -
    rcases le_total θ1 θ2 with h | h
    · right; rintro p ⟨hp1, hp2⟩
      exact ⟨lt_of_lt_of_le hp1 ((hmono θ1 θ2 h p.1).2 hp2), hp2⟩
    · left; rintro p ⟨hp1, hp2⟩
      exact ⟨lt_of_lt_of_le hp1 ((hmono θ2 θ1 h p.1).2 hp2), hp2⟩
  have h1 := card_filter_le_one_of_isChain (q := fun p : 𝒳 × ℝ => q p.1) hchain1 hs
  have h2 := card_filter_le_one_of_isChain (q := fun p : 𝒳 × ℝ => ¬ q p.1) hchain2 hs
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun p : 𝒳 × ℝ => q p.1)
  omega

/-- The threshold criterion is monotone in `θ` where `τ ≥ 0` and antitone where `τ < 0`, and so
are its increments. -/
theorem thrCrit_monotone (c τ t : 𝒳 → ℝ) (θ0 : ℝ) {θ1 θ2 : ℝ} (h : θ1 ≤ θ2) (z : 𝒳) :
    (0 ≤ τ z → thrCrit c τ t θ1 z - thrCrit c τ t θ0 z ≤ thrCrit c τ t θ2 z -
      thrCrit c τ t θ0 z) ∧
    (¬ 0 ≤ τ z → thrCrit c τ t θ2 z - thrCrit c τ t θ0 z ≤ thrCrit c τ t θ1 z -
      thrCrit c τ t θ0 z) := by
  have hm := leInd_mono h (t z)
  simp only [thrCrit]
  refine ⟨fun hτ => ?_, fun hτ => ?_⟩
  · nlinarith
  · push Not at hτ; nlinarith

variable [MeasurableSpace 𝒳]

/-- **Uniform entropy of the classes `𝒟^δ`** (Condition CRA (iii), manageability): there are
`a, b ≥ 0` with `J(x, 𝒟^δ | d̄^δ) ≤ a x⁺ + b √x⁺` for every `δ` and every `Θ`, by the VC bound
`uniformEntropyIntegral_le_of_vcSubgraph` (van der Vaart and Wellner (2023), Theorem 2.6.7,
p. 206). -/
theorem exists_uniformEntropyIntegral_incrClass_thrCrit_le {c τ t : 𝒳 → ℝ} (hc : Measurable c)
    (hτ : Measurable τ) (ht : Measurable t) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ (Θ : Set ℝ) (θ0 δ x : ℝ),
      uniformEntropyIntegral (incrClass Θ θ0 (thrCrit c τ t) δ) (thrEnv τ t θ0 δ) x ≤
        ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)) := by
  obtain ⟨a, b, ha, hb, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := 𝒳) 2
  refine ⟨a, b, ha, hb, fun Θ θ0 δ x => ?_⟩
  have hsub : incrClass Θ θ0 (thrCrit c τ t) δ ⊆
      range fun θ z => thrCrit c τ t θ z - thrCrit c τ t θ0 z := by
    rintro _ ⟨θ, -, rfl⟩; exact ⟨θ, rfl⟩
  have hbound := h (𝓕 := incrClass Θ θ0 (thrCrit c τ t) δ) (F := thrEnv τ t θ0 δ)
    (measurable_thrEnv hτ ht θ0 δ) (thrEnv_nonneg τ t θ0 δ)
    (by
      rintro _ ⟨θ, -, rfl⟩
      exact (measurable_thrCrit hc hτ ht θ).sub (measurable_thrCrit hc hτ ht θ0))
    (by
      rintro _ ⟨θ, hθ, rfl⟩ z
      exact abs_thrCrit_sub_le_thrEnv c τ t (by simpa [Real.norm_eq_abs] using hθ.2) z)
    (fun s hs => card_le_two_of_shatters_subgraph_of_monotone (fun z => 0 ≤ τ z)
      (fun θ1 θ2 h z => thrCrit_monotone c τ t θ0 h z) (hs.mono_left (image_mono hsub)))
    x.toNNReal
  rw [Real.coe_toNNReal'] at hbound
  exact (uniformEntropyIntegral_mono _ _ (le_max_left x 0)).trans hbound

/-- **A common uniform entropy bound** for `{m(·, θ) : θ ∈ ℝ}` (envelope `2`) and the classes
`𝒟^δ = incrClass univ θ₀ m δ` (envelope `d̄^δ`), from Theorem 2.6.7 (p. 206). -/
theorem exists_uniformEntropyIntegral_thrCrit_le {c τ t : 𝒳 → ℝ} (hc : Measurable c)
    (hτ : Measurable τ) (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) :
    ∃ j : ℝ, 0 ≤ j ∧
      uniformEntropyIntegral (range (thrCrit c τ t)) (fun _ => 2) 2 ≤ ENNReal.ofReal j ∧
      ∀ θ0 δ : ℝ, uniformEntropyIntegral (incrClass univ θ0 (thrCrit c τ t) δ)
        (thrEnv τ t θ0 δ) 2 ≤ ENNReal.ofReal j := by
  obtain ⟨a, b, ha, hb, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := 𝒳) 2
  obtain ⟨a', b', ha', hb', h'⟩ := exists_uniformEntropyIntegral_incrClass_thrCrit_le hc hτ ht
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hm2 : max (2 : ℝ) 0 = 2 := max_eq_left (by norm_num)
  refine ⟨max (a * 2 + b * Real.sqrt 2) (a' * 2 + b' * Real.sqrt 2),
    le_max_of_le_left (by positivity), ?_, fun θ0 δ => ?_⟩
  · have hb1 := h (𝓕 := range (thrCrit c τ t)) (F := fun _ => (2 : ℝ)) measurable_const
      (fun _ => zero_le_two) (by rintro _ ⟨θ, rfl⟩; exact measurable_thrCrit hc hτ ht θ)
      (by rintro _ ⟨θ, rfl⟩ z; exact abs_thrCrit_le_two hc1 hτ1 θ z)
      (fun s hs => card_le_two_of_shatters_subgraph_of_monotone (fun z => 0 ≤ τ z)
        (fun θ1 θ2 h z => by
          have := thrCrit_monotone c τ t 0 h z
          exact ⟨fun h1 => by linarith [this.1 h1], fun h1 => by linarith [this.2 h1]⟩) hs) 2
    rw [h2] at hb1
    exact hb1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have hb1 := h' univ θ0 δ 2
    rw [hm2] at hb1
    exact hb1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end VC

/-! ### Separability and measurability -/

section Separability

/-- **Approximation from the right by a countable set**: every `U ⊆ ℝ` contains a countable `S`
such that each `s ∈ U` is the limit of a sequence in `S` lying in `[s, ∞)`
(`exists_countable_leftApprox` for `−U`). -/
theorem exists_countable_rightApprox (U : Set ℝ) :
    ∃ S ⊆ U, S.Countable ∧ ∀ s ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧ (∀ k, s ≤ u k) ∧
      Tendsto u atTop (𝓝 s) := by
  obtain ⟨S', hS'U, hS'c, hS'⟩ := exists_countable_leftApprox (Neg.neg ⁻¹' U)
  refine ⟨Neg.neg ⁻¹' S', fun x hx => by simpa using hS'U hx, hS'c.preimage neg_injective,
    fun s hs => ?_⟩
  obtain ⟨u, huS, hule, hu⟩ := hS' (-s) (by simpa using hs)
  refine ⟨fun k => -u k, fun k => by simpa using huS k, fun k => by linarith [hule k], ?_⟩
  simpa using hu.neg

/-- **Pointwise separability of the threshold criterion**: every `U ⊆ ℝ` contains a countable
`S` such that each `m(·, θ)`, `θ ∈ U`, is the pointwise limit of `m(·, u_k)` with `u_k ∈ S`. -/
theorem exists_countable_approx_thrCrit {𝒳 : Type*} (c τ t : 𝒳 → ℝ) (U : Set ℝ) :
    ∃ S ⊆ U, S.Countable ∧ ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
      ∀ z, Tendsto (fun k => thrCrit c τ t (u k) z) atTop (𝓝 (thrCrit c τ t θ z)) := by
  obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_rightApprox U
  refine ⟨S, hSU, hSc, fun θ hθ => ?_⟩
  obtain ⟨u, huS, hge, hu⟩ := hS θ hθ
  exact ⟨u, huS, fun z => tendsto_const_nhds.add ((tendsto_leInd_of_ge hge hu (t z)).const_mul _)⟩

/-- **Countable approximation of the localized classes** (pointwise separability for
`cubeRootClass`, with approximating sequences that also converge in the index): for every set
`K ⊆ ℝ` and `rₙ ≥ 0` there is a countable `S ⊆ K` such that every `s ∈ K` is the limit of
some `tⱼ ∈ S` with `f_{n,tⱼ} → f_{n,s}` pointwise. -/
theorem exists_countable_approx_cubeRootClass_thrCrit {𝒳 : Type*} (c τ t : 𝒳 → ℝ)
    (Θ : Set ℝ) (r : ℕ → ℝ) (θ0 : ℝ) (K : Set ℝ) (n : ℕ) (hr : 0 ≤ r n) :
    ∃ S : Set K, S.Countable ∧ ∀ s : K, ∃ w : ℕ → K, (∀ j, w j ∈ S) ∧
      Tendsto w atTop (𝓝 s) ∧ ∀ z, Tendsto (fun j => cubeRootClass Θ r θ0
        (fun _ => thrCrit c τ t) K n (w j) z) atTop
        (𝓝 (cubeRootClass Θ r θ0 (fun _ => thrCrit c τ t) K n s z)) := by
  set U1 : Set ℝ := {s | s ∈ K ∧ θ0 + (r n)⁻¹ * s ∈ Θ}
  set U2 : Set ℝ := {s | s ∈ K ∧ θ0 + (r n)⁻¹ * s ∉ Θ}
  obtain ⟨S1, hS1U, hS1c, hS1⟩ := exists_countable_rightApprox U1
  obtain ⟨S2, hS2U, hS2c, hS2⟩ := exists_countable_rightApprox U2
  refine ⟨Subtype.val ⁻¹' (S1 ∪ S2), (hS1c.union hS2c).preimage Subtype.val_injective,
    fun s => ?_⟩
  have key : ∀ (V : Set ℝ) (SV : Set ℝ), SV ⊆ V → V ⊆ K →
      (∀ a ∈ V, ∀ b ∈ V, (θ0 + (r n)⁻¹ * a ∈ Θ ↔ θ0 + (r n)⁻¹ * b ∈ Θ)) →
      (s : ℝ) ∈ V → (∀ s ∈ V, ∃ u : ℕ → ℝ, (∀ k, u k ∈ SV) ∧ (∀ k, s ≤ u k) ∧
        Tendsto u atTop (𝓝 s)) → SV ⊆ S1 ∪ S2 →
      ∃ w : ℕ → K, (∀ j, w j ∈ Subtype.val ⁻¹' (S1 ∪ S2)) ∧ Tendsto w atTop (𝓝 s) ∧
        ∀ z, Tendsto (fun j => cubeRootClass Θ r θ0 (fun _ => thrCrit c τ t) K n (w j) z)
          atTop (𝓝 (cubeRootClass Θ r θ0 (fun _ => thrCrit c τ t) K n s z)) := by
    intro V SV hSV hVK hiff hsV happ hSS
    obtain ⟨u, huS, hge, hu⟩ := happ s hsV
    refine ⟨fun j => ⟨u j, hVK (hSV (huS j))⟩, fun j => hSS (huS j), ?_, fun z => ?_⟩
    · exact tendsto_subtype_rng.2 hu
    have hmem : ∀ j, (θ0 + (r n)⁻¹ * u j ∈ Θ ↔ θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ) := fun j =>
      hiff _ (hSV (huS j)) _ hsV
    have hθge : ∀ j, θ0 + (r n)⁻¹ * (s : ℝ) ≤ θ0 + (r n)⁻¹ * u j := fun j => by
      have := mul_le_mul_of_nonneg_left (hge j) (inv_nonneg.2 hr); linarith
    have hθ : Tendsto (fun j => θ0 + (r n)⁻¹ * u j) atTop (𝓝 (θ0 + (r n)⁻¹ * (s : ℝ))) :=
      tendsto_const_nhds.add (hu.const_mul _)
    have hcrit : Tendsto (fun j => thrCrit c τ t (θ0 + (r n)⁻¹ * u j) z) atTop
        (𝓝 (thrCrit c τ t (θ0 + (r n)⁻¹ * (s : ℝ)) z)) :=
      tendsto_const_nhds.add ((tendsto_leInd_of_ge hθge hθ (t z)).const_mul _)
    simp only [cubeRootClass, localCritClass, smul_eq_mul]
    by_cases hs : θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ
    · rw [indicator_of_mem hs]
      refine (((hcrit.sub tendsto_const_nhds).const_mul _).const_mul _).congr' ?_
      exact Eventually.of_forall fun j => by
        simp only; rw [indicator_of_mem ((hmem j).2 hs)]
    · rw [indicator_of_notMem hs]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
      simp only; rw [indicator_of_notMem (fun h => hs ((hmem j).1 h))]
  by_cases hs : θ0 + (r n)⁻¹ * (s : ℝ) ∈ Θ
  · exact key U1 S1 hS1U (fun a ha => ha.1) (fun a ha b hb => ⟨fun _ => hb.2, fun _ => ha.2⟩)
      ⟨s.2, hs⟩ hS1 subset_union_left
  · exact key U2 S2 hS2U (fun a ha => ha.1)
      (fun a ha b hb => ⟨fun h => absurd h ha.2, fun h => absurd h hb.2⟩) ⟨s.2, hs⟩ hS2
      subset_union_right

end Separability

/-! ### Pollard's maximal inequality -/

section Pollard

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `‖F‖_{P,2} = (∫ F² dP)^{1/2}` for a measurable bounded `F`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound (P : Measure 𝒳) [IsFiniteMeasure P]
    {F : 𝒳 → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ z, |F z| ≤ B) :
    eLpNorm F 2 P = ENNReal.ofReal (Real.sqrt (∫ z, F z ^ 2 ∂P)) := by
  have hmem : MemLp F 2 P := MemLp.of_bound hF.aestronglyMeasurable B
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB z)
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div]

/-- Conversion of the bound of Theorem 2.14.1 to the form `C √(I / n)`. -/
private theorem inv_ofReal_sqrt_mul_le_of_le {n : ℕ} (hn : 0 < n) {A : ℝ≥0∞} {C : ℝ}
    (hA : A ≤ ENNReal.ofReal C) (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) :
    (ENNReal.ofReal (Real.sqrt n))⁻¹ * (A * ENNReal.ofReal (Real.sqrt I)) ≤
      ENNReal.ofReal (C * Real.sqrt (I / n)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← ENNReal.ofReal_inv_of_pos hs]
  calc ENNReal.ofReal (Real.sqrt n)⁻¹ * (A * ENNReal.ofReal (Real.sqrt I))
      ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt I)) := by
        gcongr
    _ = ENNReal.ofReal ((Real.sqrt n)⁻¹ * (C * Real.sqrt I)) := by
        rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le)]
    _ = ENNReal.ofReal (C * Real.sqrt (I / n)) := by
        rw [Real.sqrt_div hI]; ring_nf

/-- **Pollard's maximal inequality for the threshold classes** (Pollard (1989), *Asymptotics via
empirical processes*, Statist. Sci. 4, Theorem 4.2, in the two forms used in the Supplemental
Material, pp. 1, 4–5): there is a constant `C ≥ 0` such that for every law `P` of `z` and every
`n ≥ 1`,
* `E* sup_{θ ∈ Θ} |ℙₙ m(θ) − P m(θ)| ≤ C √(4/n)` for every `Θ ⊆ ℝ` (envelope `2`);
* `E* sup_{|θ − θ₀| < δ} |(ℙₙ − P)(m(θ) − m(θ₀))| ≤ C √(P(d̄^δ)² / n)` for all `θ₀`, `δ`.
Proof: the library's Theorem 2.14.1 (van der Vaart and Wellner 2023, p. 330) for pointwise
separable families (`outerLIntegral_iSup_le_uniformEntropy_of_approx`) with the VC bound of
Theorem 2.6.7 (p. 206). -/
theorem exists_pollard_thrCrit {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ)
    (ht : Measurable t) (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] {n : ℕ}, 0 < n →
      (∀ Θ : Set ℝ, outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, thrCrit c τ t θ (x i) -
          ∫ z, thrCrit c τ t θ z ∂P|) ≤ ENNReal.ofReal (C * Real.sqrt (4 / n))) ∧
      (∀ θ0 δ : ℝ, outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, thrCrit c τ t θ (x i) - ∫ z, thrCrit c τ t θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
          ENNReal.ofReal (C * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n))) := by
  obtain ⟨κ, hκ, hJ1, hJ2⟩ := exists_uniformEntropyIntegral_thrCrit_le hc hτ ht hc1 hτ1
  have hm := measurable_thrCrit hc hτ ht
  refine ⟨2 * (1 + (rademacherConst : ℝ) * κ), by positivity, fun P _ n hn =>
    ⟨fun Θ => ?_, fun θ0 δ => ?_⟩⟩
  · obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_thrCrit c τ t Θ
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P (fun θ _ => hm θ) hSU hSc hS
      (measurable_const (a := (2 : ℝ))) (fun θ _ z => abs_thrCrit_le_two hc1 hτ1 θ z)
      hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P measurable_const
      (B := 2) (fun _ => by norm_num)]
    have hI : ∫ _ : 𝒳, (2 : ℝ) ^ 2 ∂P = 4 := by simp; norm_num
    rw [hI]
    exact inv_ofReal_sqrt_mul_le_of_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set (image_subset_range _ _) _ _).trans hJ1))
      (by positivity) (by norm_num)
  · set U : Set ℝ := {θ | ‖θ - θ0‖ < δ}
    set g : ℝ → 𝒳 → ℝ := fun θ z => thrCrit c τ t θ z - thrCrit c τ t θ0 z
    obtain ⟨S, hSU, hSc, hS⟩ := exists_countable_approx_thrCrit c τ t U
    have hS' : ∀ θ ∈ U, ∃ u : ℕ → ℝ, (∀ k, u k ∈ S) ∧
        ∀ z, Tendsto (fun k => g (u k) z) atTop (𝓝 (g θ z)) := by
      intro θ hθ
      obtain ⟨u, huS, hu⟩ := hS θ hθ
      exact ⟨u, huS, fun z => (hu z).sub tendsto_const_nhds⟩
    have hgF : ∀ θ ∈ U, ∀ z, |g θ z| ≤ thrEnv τ t θ0 δ z := fun θ hθ z =>
      abs_thrCrit_sub_le_thrEnv c τ t (by simpa [U, Real.norm_eq_abs] using hθ.le) z
    have hle : ∀ x : Fin n → 𝒳, MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, thrCrit c τ t θ (x i) - ∫ z, thrCrit c τ t θ z ∂P)
        (fun θ => ‖θ - θ0‖) θ0 δ ≤
        ⨆ θ ∈ U, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, g θ (x i) - ∫ z, g θ z ∂P| := by
      intro x
      refine iSup₂_le fun θ hθ => le_iSup₂_of_le θ (show θ ∈ U from hθ) (le_of_eq ?_)
      simp only [g]
      rw [integral_sub (integrable_thrCrit P hc hτ ht hc1 hτ1 θ)
        (integrable_thrCrit P hc hτ ht hc1 hτ1 θ0), Finset.sum_sub_distrib]
      ring_nf
    refine (outerLIntegral_mono hle).trans ?_
    refine (outerLIntegral_iSup_le_uniformEntropy_of_approx P
      (fun θ _ => (hm θ).sub (hm θ0)) hSU hSc hS' (measurable_thrEnv hτ ht θ0 δ) hgF hn).trans ?_
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq_of_bound P (measurable_thrEnv hτ ht θ0 δ)
      (B := 1) (fun z => by
        rw [abs_of_nonneg (thrEnv_nonneg τ t θ0 δ z)]; exact thrEnv_le_one hτ1 t θ0 δ z)]
    have hsub : g '' S ⊆ incrClass univ θ0 (thrCrit c τ t) δ := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨θ, ⟨mem_univ θ, (show θ ∈ U from hSU hθ).le⟩, rfl⟩
    exact inv_ofReal_sqrt_mul_le_of_le hn (two_mul_one_add_rademacherConst_mul_le_ofReal hκ
      ((uniformEntropyIntegral_mono_set hsub _ _).trans (hJ2 θ0 δ))) (by positivity)
      (integral_nonneg fun z => sq_nonneg _)

end Pollard

/-! ### Display (9) for threshold criteria -/

section Display9

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Theorem 1, display (9), for threshold criteria** (Cattaneo, Jansson and Nagasawa (2020),
p. 2210, with `qₙ = 1`, `rₙ = n^{1/3}`): for `m(z, θ) = c(z) + τ(z) 1(t(z) ≤ θ)` with measurable
`c`, `τ`, `t`, `|c|, |τ| ≤ 1`, and any approximate maximizer `θ̂ₙ` of `M̂ₙ(θ) = n⁻¹∑ᵢ m(zᵢ, θ)`
over `Θ`, there are a probability space `(Ω', P')`, a two-sided Brownian motion `G₀` with
variance parameter `v = F₂'(θ₀)` (centred Gaussian, covariance `v (s ∧ t − s ∧ 0 − 0 ∧ t)`, every
path continuous) and a measurable `sl`, almost surely the unique maximizer of
`s ↦ G₀(s) + ½ d'(θ₀) s²`, such that `n^{1/3}(θ̂ₙ − θ₀) ⇝ sl`.

**Conditions** (with `F₁ = F_{|τ|}`, `F₂ = F_{τ²}` the weighted distribution functions of `t`,
`thrCdf`, and `M₀(θ) = E m(z, θ)`):
* `F₁` is continuous; `F₁` has a derivative `f` on `ball θ₀ η`, continuous there;
* `F₂` has the derivative `v` at `θ₀`;
* `M₀` has a derivative `d` on `ball θ₀ η`, `d` has a derivative `d'` there, continuous at `θ₀`,
  and `d'(θ₀) ≠ 0`;
* `Θ` is compact, `ball θ₀ η ⊆ Θ`, and `θ₀` is the unique maximizer of `M₀` on `Θ`.

**Condition CRA, verified** (p. 2209, `qₙ = 1`). (i): `|m| ≤ 2`, `M₀` continuous
(`continuous_integral_thrCrit`) with a well-separated maximum (`exists_gap_of_isCompact`);
(ii): `H₀ = −d'(θ₀) > 0` from the second-order necessary condition
(`neg_of_isLocalMax_of_hasDerivAt`); (iii): the envelope `d̄^δ = thrEnv`, with
`E (d̄^δ)² = F₂(θ₀ + δ) − F₂(θ₀ − δ) ≤ 2Lδ` (`integral_thrEnv_sq`, `abs_thrCdf_sub_le`,
`exists_abs_sub_le_mul_of_hasDerivAt`), and the uniform entropy bound from the VC property
(`exists_uniformEntropyIntegral_incrClass_thrCrit_le`); (iv): the covariance limit
`C₀(s, t) = v (s ∧ t − s ∧ 0 − 0 ∧ t)` (`integral_thrCrit_sub_mul_sub`,
`tendsto_mul_sub_of_hasDerivAt`); (v): the Lindeberg condition (trivial, `d̄ ≤ 1`) and
`E|m(θ) − m(θ')| = |F₁(θ) − F₁(θ')| ≤ L|θ − θ'|`. The pointwise separability and measurability
hypotheses of the asymptotic equicontinuity argument are proved
(`exists_countable_approx_cubeRootClass_thrCrit`, `measurable_indepSignedSup_of_approx`).

**Literature input.** None: Pollard's maximal inequality (Pollard (1989), Theorem 4.2) is
`exists_pollard_thrCrit`, and the limit process with its a.s. unique maximizer (Kim and Pollard
(1990), Lemma 2.6) is `exists_twoSidedBrownianMotion_limit`.

**Non-vacuity.** The maximum score instance `weakConv_msEstimator_argmax` and its concrete
example `weakConv_msExample_argmax` (`EmpiricalProcess.Literature.CubeRootMaxScore`) use this
theorem with `v > 0`. -/
theorem weakConv_thrEstimator_argmax (P : Measure 𝒳) [IsProbabilityMeasure P]
    {c τ t : 𝒳 → ℝ} (hc : Measurable c) (hτ : Measurable τ) (ht : Measurable t)
    (hc1 : ∀ z, |c z| ≤ 1) (hτ1 : ∀ z, |τ z| ≤ 1)
    {Θ : Set ℝ} (hΘ : IsCompact Θ) {θ0 η : ℝ} (hη : 0 < η) (hint : ball θ0 η ⊆ Θ)
    (hF : Continuous (thrCdf P (fun z => |τ z|) t)) {f : ℝ → ℝ}
    (hFd : ∀ θ ∈ ball θ0 η, HasDerivAt (thrCdf P (fun z => |τ z|) t) (f θ) θ)
    (hfc : ContinuousOn f (ball θ0 η)) {v : ℝ}
    (hv : HasDerivAt (thrCdf P (fun z => τ z ^ 2) t) v θ0)
    {d d' : ℝ → ℝ}
    (hDd : ∀ θ ∈ ball θ0 η, HasDerivAt (fun θ => ∫ z, thrCrit c τ t θ z ∂P) (d θ) θ)
    (hdd : ∀ θ ∈ ball θ0 η, HasDerivAt d (d' θ) θ) (hd'c : ContinuousAt d' θ0)
    (hd'0 : d' θ0 ≠ 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, thrCrit c τ t θ z ∂P < ∫ z, thrCrit c τ t θ0 z ∂P)
    {θhat : ∀ n, (Fin n → 𝒳) → ℝ} (hθhatΘ : ∀ n x, θhat n x ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i, thrCrit c τ t (θhat n x) (x i) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, thrCrit c τ t θ (x i)}) atTop (𝓝 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (G0 : Ω' → ℝ → ℝ) (sl : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ (∀ ω, Continuous (G0 ω)) ∧
      IsCenteredGaussianProcess (fun s ω => G0 ω s) (twoSidedBrownianCov v) P' ∧
      Measurable sl ∧
      (∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
        G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P)
        (fun n x => (n : ℝ) ^ (1 / 3 : ℝ) • (θhat n x - θ0)) atTop (P'.map sl) := by
  set m : ℝ → 𝒳 → ℝ := thrCrit c τ t with hmdef
  have hm : ∀ θ, Measurable (m θ) := measurable_thrCrit hc hτ ht
  have hmi : ∀ θ, Integrable (m θ) P := integrable_thrCrit P hc hτ ht hc1 hτ1
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : ℝ → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hη2 : 0 < η / 2 := by linarith
  have hball2 : ball θ0 (η / 2) ⊆ ball θ0 η := ball_subset_ball (by linarith)
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  -- the population criterion and its derivatives
  have hM0cont : Continuous M0 := continuous_integral_thrCrit P hc hτ ht hc1 hτ1 hF
  have hlocmax : IsLocalMax M0 θ0 := by
    filter_upwards [ball_mem_nhds θ0 hη] with θ hθ
    rcases eq_or_ne θ θ0 with h | hne
    · rw [h]
    · exact (huniq θ (hint hθ) hne).le
  have hd0 : d θ0 = 0 := hlocmax.hasDerivAt_eq_zero (hDd θ0 (mem_ball_self hη))
  have hd'neg : d' θ0 < 0 :=
    neg_of_isLocalMax_of_hasDerivAt (Filter.mem_of_superset (ball_mem_nhds θ0 hη) hDd)
      (hdd θ0 (mem_ball_self hη)) hd'0 hlocmax
  set DM : ℕ → ℝ → ℝ →L[ℝ] ℝ := fun _ θ => d θ • (1 : ℝ →L[ℝ] ℝ) with hDMdef
  set D2 : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun θ =>
    ContinuousLinearMap.toSpanSingleton ℝ (d' θ • (1 : ℝ →L[ℝ] ℝ)) with hD2def
  have hD2apply : ∀ θ h k : ℝ, D2 θ h k = d' θ * h * k := fun θ h k => by
    simp [hD2def]; ring
  have hDM : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (fun θ => ∫ z, m θ z ∂P) (DM n θ) θ := by
    intro n θ hθ
    have h := (hDd θ (hball2 hθ)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (d θ) = d θ • (1 : ℝ →L[ℝ] ℝ) := by
      ext; simp
    rw [heq] at h
    exact h
  have hD2M : ∀ n, ∀ θ ∈ ball θ0 (η / 2), HasFDerivAt (DM n) (D2 θ) θ := by
    intro n θ hθ
    exact ((hdd θ (hball2 hθ)).smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt
  have hD2cont : ContinuousAt D2 θ0 := by
    have heq : D2 = fun θ => d' θ • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (1 : ℝ →L[ℝ] ℝ) := by
      funext θ
      refine ContinuousLinearMap.ext fun h => ContinuousLinearMap.ext fun k => ?_
      rw [hD2apply]; simp; ring
    rw [heq]
    exact hd'c.smul continuousAt_const
  have hκ : 0 < -d' θ0 / 2 := by linarith
  have hcoer : ∀ h : ℝ, 2 * (-d' θ0 / 2) * ‖h‖ ^ 2 ≤ (-D2 θ0) h h := by
    intro h
    rw [neg_apply, neg_apply, hD2apply,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  -- Condition CRA (iii)
  have hw2 : Measurable fun z => τ z ^ 2 := hτ.pow_const 2
  have hw1 : Measurable fun z => |τ z| := continuous_abs.measurable.comp hτ
  have hτsq : ∀ z, |τ z ^ 2| ≤ |τ z| := fun z => by
    rw [abs_pow, sq_abs]; nlinarith [abs_nonneg (τ z), hτ1 z, sq_abs (τ z)]
  obtain ⟨L, hL0, hL⟩ := exists_abs_sub_le_mul_of_hasDerivAt hη hFd hfc
  obtain ⟨a, b, ha, hb, hJ⟩ := exists_uniformEntropyIntegral_incrClass_thrCrit_le hc hτ ht
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      (1 : ℝ) * ∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P ≤ (2 * L) * δ :=
    Eventually.of_forall fun n δ hδ hδη => by
    rw [one_mul, integral_thrEnv_sq P hτ ht hτ1 hδ.le]
    have h1 : θ0 + δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδη.le
    have h2 : θ0 - δ ∈ closedBall θ0 (η / 2) := by
      rw [mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact hδη.le
    have h3 := hL _ h1 _ h2
    have h4 := abs_thrCdf_sub_le P hw2 hw1 hτsq (fun z => hτ1 z) ht (θ0 + δ) (θ0 - δ)
    rw [show θ0 + δ - (θ0 - δ) = 2 * δ by ring, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at h3
    have h5 := le_abs_self (thrCdf P (fun z => τ z ^ 2) t (θ0 + δ) -
      thrCdf P (fun z => τ z ^ 2) t (θ0 - δ))
    linarith
  have hJ0 : Tendsto (fun x : ℝ => ENNReal.ofReal (a * max x 0 + b * Real.sqrt (max x 0)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcn : Continuous fun x : ℝ => a * max x 0 + b * Real.sqrt (max x 0) := by fun_prop
    have := ENNReal.tendsto_ofReal (hcn.tendsto 0)
    simp only [max_self, Real.sqrt_zero, mul_zero, add_zero, ENNReal.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- Condition CRA (iv)
  have hcov : ∀ s u : ℝ, Tendsto (fun n => r n * 1 * ∫ z, (m (θ0 + (r n)⁻¹ • s) z -
      m θ0 z) * (m (θ0 + (r n)⁻¹ • u) z - m θ0 z) ∂P) atTop
      (𝓝 (twoSidedBrownianCov v s u)) := by
    intro s u
    have h := ((tendsto_mul_sub_of_hasDerivAt hv hr (min s u)).sub
      (tendsto_mul_sub_of_hasDerivAt hv hr (min s 0))).sub
      (tendsto_mul_sub_of_hasDerivAt hv hr (min 0 u))
    rw [show v * min s u - v * min s 0 - v * min 0 u = twoSidedBrownianCov v s u by
      simp only [twoSidedBrownianCov]; ring] at h
    refine h.congr' ?_
    filter_upwards [hrpos] with n hn
    rw [smul_eq_mul, smul_eq_mul, hmdef, integral_thrCrit_sub_mul_sub P hτ ht hτ1, mul_one]
    have hmn : ∀ p q : ℝ, min (θ0 + (r n)⁻¹ * p) (θ0 + (r n)⁻¹ * q) =
        θ0 + (r n)⁻¹ * min p q := fun p q => by
      rw [min_add_add_left, mul_min_of_nonneg _ _ (inv_nonneg.2 hn.le)]
    have h1 := hmn 0 u
    have h2 := hmn s 0
    simp only [mul_zero, add_zero] at h1 h2
    rw [h1, h2, hmn s u]
    ring
  -- separability and measurability
  have happrox := fun K n =>
    exists_countable_approx_cubeRootClass_thrCrit c τ t Θ r θ0 K n (hr0 n)
  have hpsep : ∀ K : Set ℝ, IsCompact K → ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ),
      𝓖 ⊆ range (cubeRootClass Θ r θ0 (fun _ => m) K n) ∧ 𝓖.Countable ∧
      ∀ s, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧
        ∀ z, Tendsto (fun k => g k z) atTop
          (𝓝 (cubeRootClass Θ r θ0 (fun _ => m) K n s z)) := by
    intro K _ n
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine ⟨cubeRootClass Θ r θ0 (fun _ => m) K n '' S, image_subset_range _ _,
      hSc.image _, fun s => ?_⟩
    obtain ⟨w, hwS, -, hwz⟩ := hS s
    exact ⟨fun k => cubeRootClass Θ r θ0 (fun _ => m) K n (w k),
      fun k => mem_image_of_mem _ (hwS k), hwz⟩
  have hclassm : ∀ (K : Set ℝ) (n : ℕ) (s : K),
      Measurable (cubeRootClass Θ r θ0 (fun _ => m) K n s) := fun K n s =>
    measurable_cubeRootClass (fun _ θ => hm θ) n s
  have hsmeas : ∀ K : Set ℝ, IsCompact K → ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray
        (cubeRootClass Θ r θ0 (fun _ => m) K) n) δ) (x, e) := by
    intro K _ n δ _ e
    obtain ⟨S, hSc, hS⟩ := happrox K n
    refine measurable_indepSignedSup_of_approx (fun i u => (hclassm K n u).const_mul _) hSc
      (fun u => ?_) δ e
    obtain ⟨w, hwS, hw, hwz⟩ := hS u
    exact ⟨w, hwS, hw, fun i y => (hwz y).const_mul _⟩
  -- the localized process as an element of `ℓ^∞(K)`
  have hloc_bdd : ∀ (K : Set ℝ) (n : ℕ) (x : Fin n → 𝒳),
      BddAbove (range fun s : K => ‖localize Θ (r n) θ0
        ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) s‖) := by
    intro K n x
    refine ⟨r n ^ 2 * 2, ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [localize, Real.norm_eq_abs]
    by_cases hs : θ0 + (r n)⁻¹ • (s : ℝ) ∈ Θ
    · rw [indicator_of_mem hs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      gcongr
      set θ := θ0 + (r n)⁻¹ • (s : ℝ)
      have h1 : |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - (n : ℝ)⁻¹ * ∑ i, m θ0 (x i)| ≤ 1 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact abs_inv_mul_sum_le_one (fun z => abs_thrCrit_sub_le_one hτ1 θ θ0 z) x
      have h2 : |∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P| ≤ 1 := by
        rw [← integral_sub (hmi θ) (hmi θ0)]
        refine (abs_integral_le_integral_abs).trans ?_
        calc ∫ z, |m θ z - m θ0 z| ∂P ≤ ∫ _z, (1 : ℝ) ∂P :=
              integral_mono ((hmi θ).sub (hmi θ0)).abs
                (integrable_const _) fun z => abs_thrCrit_sub_le_one hτ1 θ θ0 z
          _ = 1 := by simp
      simp only [Pi.sub_apply]
      calc |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P -
            ((n : ℝ)⁻¹ * ∑ i, m θ0 (x i) - ∫ z, m θ0 z ∂P)|
          ≤ |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - (n : ℝ)⁻¹ * ∑ i, m θ0 (x i)| +
            |∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P| := by
            rw [show (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P -
              ((n : ℝ)⁻¹ * ∑ i, m θ0 (x i) - ∫ z, m θ0 z ∂P) =
              ((n : ℝ)⁻¹ * ∑ i, m θ (x i) - (n : ℝ)⁻¹ * ∑ i, m θ0 (x i)) -
              (∫ z, m θ z ∂P - ∫ z, m θ0 z ∂P) by ring]
            exact abs_sub _ _
        _ ≤ 2 := by linarith
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  -- Pollard's maximal inequality
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_thrCrit hc hτ ht hc1 hτ1
  have hmax0 : ∀ᶠ n in atTop, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ θ ∈ Θ, ENNReal.ofReal |(n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P|) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((fun _ : ℕ => (4 : ℝ)) n / n)) :=
    eventually_atTop.2 ⟨1, fun n hn => (hCp P (by omega)).1 Θ⟩
  have hmax : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η / 2 →
      outerLIntegral (Measure.pi fun _ : Fin n => P) (fun x => MEstimators.locSup
        (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) - ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, thrEnv τ t θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ _ _ => (hCp P (by omega)).2 θ0 δ⟩
  -- the limit process
  have hv0 : 0 ≤ v := by
    rw [← hv.deriv]
    exact (thrCdf_mono P hw2 (fun z => (hτsq z).trans (hτ1 z)) (fun z => sq_nonneg _)
      ht).deriv_nonneg
  obtain ⟨Ω', _, P', G0, G0K, sl, hP', hG0c, hG0, hG0K, hG0Km, hG0Kt, hG0Kmarg, hslm, hpath⟩ :=
    exists_twoSidedBrownianMotion_limit v (-d' θ0 / 2) hv0 hκ
  have hquad : ∀ s : ℝ, -(1 / 2) * (-D2 θ0) s s = d' θ0 * s ^ 2 / 2 := fun s => by
    rw [neg_apply, neg_apply, hD2apply]; ring
  have e : ∀ ω s, G0 ω s - -d' θ0 / 2 * s ^ 2 = G0 ω s + d' θ0 * s ^ 2 / 2 :=
    fun ω s => by ring
  have hpath1 : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + d' θ0 * s ^ 2 / 2) ∧
      ∀ s, s ≠ sl ω → G0 ω s + d' θ0 * s ^ 2 / 2 < G0 ω (sl ω) + d' θ0 * sl ω ^ 2 / 2 := by
    filter_upwards [hpath] with ω h
    simpa only [e] using h
  have hpath' : ∀ᵐ ω ∂P', UpperSemicontinuous (fun s => G0 ω s + -(1 / 2) * (-D2 θ0) s s) ∧
      ∀ s, s ≠ sl ω → G0 ω s + -(1 / 2) * (-D2 θ0) s s <
        G0 ω (sl ω) + -(1 / 2) * (-D2 θ0) (sl ω) (sl ω) := by
    simp_rw [hquad]; exact hpath1
  have hltight : ∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ P' {ω | sl ω ∉ K} ≤ ENNReal.ofReal ε := by
    intro ε hε
    have : IsFiniteMeasure (P'.map sl) := Measure.isFiniteMeasure_map _ _
    obtain ⟨K, hK, hKc⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := P'.map sl)) (ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨K, hK, ?_⟩
    have h := hKc _ rfl
    rwa [Measure.map_apply hslm hK.isClosed.measurableSet.compl] at h
  refine ⟨Ω', inferInstance, P', G0, sl, hP', hG0c, hG0, hslm, hpath1.mono fun ω h => h.2, ?_⟩
  exact weakConv_estimator_argmax_of_CRA_iid P hη2 (hball2.trans hint) hr hrq
    (Eventually.of_forall fun _ => one_pos) (m := fun _ => m)
    (fun _ θ => hm θ) (fun _ θ _ => hmi θ) (M0 := M0)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hM0, hε.le])
    (fun δ hδ => exists_gap_of_isCompact hΘ hM0cont.continuousOn huniq hδ)
    hDM hD2M (fun ε hε => Eventually.of_forall fun θ _ => by simp [hε.le]) hD2cont
    (tendsto_const_nhds.congr fun n => by simp [hDMdef, hd0]) hκ hcoer
    (K0 := Cp) (A0 := 4) (e0 := fun _ => 4) hmax0 (Eventually.of_forall fun _ => by norm_num)
    (dbar := fun _ δ => thrEnv τ t θ0 δ) (fun _ δ => measurable_thrEnv hτ ht θ0 δ)
    (fun _ δ θ _ hθ z => abs_thrCrit_sub_le_thrEnv c τ t
      (by simpa [Real.norm_eq_abs] using hθ) z)
    (fun _ δ => MemLp.of_bound (measurable_thrEnv hτ ht θ0 δ).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (thrEnv_nonneg _ _ _ _ _)]
        exact thrEnv_le_one hτ1 _ _ _ _))
    hmax hmom hJ0 (Eventually.of_forall fun n δ _ _ x => hJ Θ θ0 δ x)
    (fun R _ ε hε => ⟨1, Eventually.of_forall fun n => by
      have : {z : 𝒳 | (1 : ℝ) < 1 * thrEnv τ t θ0 (R / r n) z} = ∅ := by
        ext z; simp only [mem_ofPred_eq, one_mul, mem_empty_iff_false, iff_false, not_lt]
        exact thrEnv_le_one hτ1 _ _ _ _
      rw [this, indicator_empty, integral_zero, mul_zero, zero_div]; exact hε.le⟩)
    (fun R hR => ⟨L, by
      have hRr : Tendsto (fun n => R / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
      filter_upwards [hRr.eventually (ge_mem_nhds (half_pos hη))] with n hn θ θ' hθ hθ'
      rw [hmdef, integral_abs_thrCrit_sub_eq P hτ ht hτ1, Real.norm_eq_abs]
      refine hL θ ?_ θ' ?_
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ; linarith
      · rw [mem_closedBall, Real.dist_eq]; rw [Real.norm_eq_abs] at hθ'; linarith⟩)
    hcov hpsep hsmeas
    (GK := fun K n x => toLInf fun s : K => localize Θ (r n) θ0
      ((fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i)) - fun θ => ∫ z, m θ z ∂P) s)
    (fun K _ n x s => toLInf_apply (hloc_bdd K n x) s)
    hG0K (fun K hK => (hG0Km K hK).aemeasurable) hG0Kt
    (fun K hK k u => by simpa only using hG0Kmarg K hK k u) hθhatΘ hnear hslm hpath' hltight

end Display9

end CubeRoot

end EmpiricalProcess
