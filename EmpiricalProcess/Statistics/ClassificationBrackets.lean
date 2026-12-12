/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RateApplications
import EmpiricalProcess.Bracketing.L2Bounded

/-!
# `L₂` brackets of classifiers and Bernstein brackets of the loss differences

van der Vaart and Wellner (2023), Theorem 3.4.23 (p. 459) and its proof. The theorem is stated
under the bracketing entropy integral `J_[](δ, Θ, L₂(P))` of the classifiers; its proof bounds
the modulus through the bracketing maximal inequality (Theorem 2.14.17) for the loss differences
`m_θ − m_θ₀`. The library's rate theorem `RateApplications.classification_rate` takes the
Bernstein bracketing integral `J̃_[]` of the loss differences as a hypothesis (`hbr`). This file
proves the conversion: an `L₂(Q)` bracket `[l, u]` of the indicators `x ↦ 1{θ(x) = 1}`
(`Q` the law of `X`) yields a Bernstein bracket of the same `L₂` width, times `√2`, of the
loss differences, so `J̃_[](√2 δ, 𝓜, ‖·‖_{P,B}) ≤ √2 J_[](δ, Θ, L₂(Q))`.

## Main results

* `bracketingNumber_bernstein_lossDiff_le`: `N_[](√2 ε, {m_θ₀ − m_θ : θ ∈ S}, ‖·‖_{P,B}) ≤
  N_[](ε, {1{θ = 1} : θ ∈ S}, L₂(Q))`, for every set `S` of classifiers.
* `bBracketingIntegral_lossDiff_le`: the same for the bracketing integrals.
* `classification_rate_l2Bracketing`: **Theorem 3.4.23, bracketing version with the book's
  `L₂` bracketing hypothesis on the classifiers**: `classification_rate` with the bracketing
  hypothesis in `L₂(Q)` brackets of the classifiers (the other hypotheses are those of
  `classification_rate`).
* Non-vacuity: `bracketingNumber_bernstein_lossDiff_singleton_le` (a single classifier has
  Bernstein bracketing number at most one at every positive radius).

## Encodings

Class labels `{−1, 1}` are `Bool` and classifiers are `X → Bool`, as in `RateApplications`. The
book's classifiers are `±1`-valued (p. 457), `θ = 2·1{θ = 1} − 1`, so their `L₂` brackets are
twice those of the indicators `1{θ = 1}` used here (under the law `Q` of `X`):
`N_[](2ε, Θ, L₂) = N_[](ε, {1{θ = 1}}, L₂)` and `J_[](2r, Θ, L₂) = 2 J_[](r, {1{θ = 1}}, L₂)`.
Only constants change. The constant `√2` is the library's (`‖·‖_{P,B} ≤ √2 ‖·‖_{P,2}` for functions
bounded by `1`, `bernsteinFun_le_sqrt_two_mul_eLpNorm`).

## Not formalized

Nothing further for this conversion. The uniform-entropy version of Theorem 3.4.23 (through
Theorem 2.14.2) is `classification_rate_uniformEntropy`, and a non-vacuity example with all
hypotheses discharged (i.i.d. labelled observations, the Bayes classifier, the margin function
and the bracketing bound of a finite class) is `classification_rate_erm_nonvacuous`.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)

variable {X : Type*} [MeasurableSpace X]

/-! ### Indicators and clamping -/

/-- The indicator `x ↦ 1{θ(x) = 1}` of a classifier. -/
def classifierIndicator (θ : X → Bool) : X → ℝ := fun x => if θ x then 1 else 0

theorem measurable_classifierIndicator {θ : X → Bool} (hθ : Measurable θ) :
    Measurable (classifierIndicator θ) := by
  unfold classifierIndicator
  exact Measurable.ite (hθ (measurableSet_singleton true)) measurable_const measurable_const

omit [MeasurableSpace X] in
/-- The clamp `t ↦ max 0 (min t 1)` onto `[0, 1]`. -/
noncomputable def clampZeroOne (t : ℝ) : ℝ := max 0 (min t 1)

omit [MeasurableSpace X] in
theorem clampZeroOne_mono : Monotone clampZeroOne :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

omit [MeasurableSpace X] in
theorem clampZeroOne_mem (t : ℝ) : 0 ≤ clampZeroOne t ∧ clampZeroOne t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

omit [MeasurableSpace X] in
theorem clampZeroOne_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clampZeroOne t = t := by
  rw [clampZeroOne, min_eq_left h1, max_eq_right h0]

omit [MeasurableSpace X] in
theorem clampZeroOne_sub_le {a b : ℝ} (h : a ≤ b) : clampZeroOne b - clampZeroOne a ≤ b - a := by
  simp only [clampZeroOne, max_def, min_def]
  split_ifs <;> linarith

theorem measurable_clampZeroOne_comp {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => clampZeroOne (f x) :=
  measurable_const.max (hf.min measurable_const)

omit [MeasurableSpace X] in
theorem zeroOneLoss_mem (θ : X → Bool) (z : X × Bool) :
    0 ≤ zeroOneLoss θ z ∧ zeroOneLoss θ z ≤ 1 := by
  unfold zeroOneLoss; split_ifs <;> norm_num

omit [MeasurableSpace X] in
/-- `−m_θ(x, y) = 1{θ(x) = 1} − 1` if `y = 1` and `−1{θ(x) = 1}` if `y = −1`. -/
theorem neg_zeroOneLoss_eq (θ : X → Bool) (z : X × Bool) :
    -zeroOneLoss θ z =
      if z.2 then classifierIndicator θ z.1 - 1 else -classifierIndicator θ z.1 := by
  rcases z with ⟨x, y⟩
  unfold zeroOneLoss classifierIndicator
  cases y <;> cases θ x <;> norm_num

/-! ### The brackets of the loss differences -/

/-- Lower endpoint of the loss-difference bracket built from an indicator bracket `[l, u]`. -/
noncomputable def lossLower (θ0 : X → Bool) (l u : X → ℝ) (z : X × Bool) : ℝ :=
  (if z.2 then clampZeroOne (l z.1) - 1 else -clampZeroOne (u z.1)) + zeroOneLoss θ0 z

/-- Upper endpoint of the loss-difference bracket built from an indicator bracket `[l, u]`. -/
noncomputable def lossUpper (θ0 : X → Bool) (l u : X → ℝ) (z : X × Bool) : ℝ :=
  (if z.2 then clampZeroOne (u z.1) - 1 else -clampZeroOne (l z.1)) + zeroOneLoss θ0 z

omit [MeasurableSpace X] in
theorem lossUpper_sub_lossLower (θ0 : X → Bool) (l u : X → ℝ) :
    lossUpper θ0 l u - lossLower θ0 l u = fun z => clampZeroOne (u z.1) - clampZeroOne (l z.1) := by
  funext z
  simp only [Pi.sub_apply, lossUpper, lossLower]
  split_ifs <;> ring

omit [MeasurableSpace X] in
theorem abs_lossLower_le (θ0 : X → Bool) (l u : X → ℝ) (z : X × Bool) :
    |lossLower θ0 l u z| ≤ 1 := by
  have h1 := clampZeroOne_mem (l z.1)
  have h2 := clampZeroOne_mem (u z.1)
  have h3 := zeroOneLoss_mem θ0 z
  unfold lossLower
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

omit [MeasurableSpace X] in
theorem abs_lossUpper_le (θ0 : X → Bool) (l u : X → ℝ) (z : X × Bool) :
    |lossUpper θ0 l u z| ≤ 1 := by
  have h1 := clampZeroOne_mem (l z.1)
  have h2 := clampZeroOne_mem (u z.1)
  have h3 := zeroOneLoss_mem θ0 z
  unfold lossUpper
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem measurable_lossLower {θ0 : X → Bool} (hθ0 : Measurable θ0) {l u : X → ℝ}
    (hl : Measurable l) (hu : Measurable u) : Measurable (lossLower θ0 l u) := by
  unfold lossLower
  refine Measurable.add (Measurable.ite (measurable_snd (measurableSet_singleton true))
    (((measurable_clampZeroOne_comp hl).comp measurable_fst).sub measurable_const)
    ((measurable_clampZeroOne_comp hu).comp measurable_fst).neg) (measurable_zeroOneLoss hθ0)

theorem measurable_lossUpper {θ0 : X → Bool} (hθ0 : Measurable θ0) {l u : X → ℝ}
    (hl : Measurable l) (hu : Measurable u) : Measurable (lossUpper θ0 l u) := by
  unfold lossUpper
  refine Measurable.add (Measurable.ite (measurable_snd (measurableSet_singleton true))
    (((measurable_clampZeroOne_comp hu).comp measurable_fst).sub measurable_const)
    ((measurable_clampZeroOne_comp hl).comp measurable_fst).neg) (measurable_zeroOneLoss hθ0)

/-- **`L₂` brackets of classifiers give Bernstein brackets of the loss differences** (proof of
Theorem 3.4.23, p. 459): for every set `S` of classifiers and every measurable `θ₀`,
`N_[](√2 ε, {m_θ₀ − m_θ : θ ∈ S}, ‖·‖_{P,B}) ≤ N_[](ε, {1{θ = 1} : θ ∈ S}, L₂(Q))`, `Q` the law
of `X` under `P`. A bracket `[l, u]` of the indicators, clamped to `[0, 1]`, gives the bracket
`[lossLower, lossUpper]` of the loss differences, whose width is the clamped width of `[l, u]`
as a function of `x`. No measurability of the classifiers in `S` is needed. -/
theorem bracketingNumber_bernstein_lossDiff_le (P : Measure (X × Bool)) [IsFiniteMeasure P]
    {θ0 : X → Bool} (hθ0 : Measurable θ0) (S : Set (X → Bool)) (ε : ℝ) :
    bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
        (ENNReal.ofReal (Real.sqrt 2 * ε))
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) ≤
      l2BracketingNumber (P.map Prod.fst) (ENNReal.ofReal ε) (classifierIndicator '' S) := by
  refine le_iInf₂ fun n ⟨b, hb⟩ => iInf₂_le_of_le n
    ⟨fun i => (lossLower θ0 (b i).1 (b i).2, lossUpper θ0 (b i).1 (b i).2),
      fun i => ?_, fun f hf => ?_⟩ le_rfl
  · obtain ⟨⟨hlm, hum, -, -⟩, hlu, hsize⟩ := hb.1 i
    have hw : ∀ x, 0 ≤ clampZeroOne ((b i).2 x) - clampZeroOne ((b i).1 x) := fun x =>
      sub_nonneg.2 (clampZeroOne_mono (hlu x))
    have hw1 : ∀ z : X × Bool,
        |(lossUpper θ0 (b i).1 (b i).2 - lossLower θ0 (b i).1 (b i).2) z| ≤ 1 := fun z => by
      rw [lossUpper_sub_lossLower, abs_of_nonneg (hw z.1)]
      linarith [(clampZeroOne_mem ((b i).2 z.1)).2, (clampZeroOne_mem ((b i).1 z.1)).1]
    have hs2 : ENNReal.ofReal (Real.sqrt 2) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 two_pos)).ne'
    have hwm : Measurable fun x => clampZeroOne ((b i).2 x) - clampZeroOne ((b i).1 x) :=
      (measurable_clampZeroOne_comp hum).sub (measurable_clampZeroOne_comp hlm)
    refine ⟨⟨measurable_lossLower hθ0 hlm hum, measurable_lossUpper hθ0 hlm hum,
      bernsteinFun_lt_top_of_abs_le_one P (abs_lossLower_le θ0 _ _),
      bernsteinFun_lt_top_of_abs_le_one P (abs_lossUpper_le θ0 _ _)⟩, fun z => ?_, ?_⟩
    · have h1 := clampZeroOne_mono (hlu z.1)
      show lossLower θ0 (b i).1 (b i).2 z ≤ lossUpper θ0 (b i).1 (b i).2 z
      unfold lossLower lossUpper
      split_ifs <;> linarith
    · unfold bernsteinBracketSize
      calc bernsteinFun P (lossUpper θ0 (b i).1 (b i).2 - lossLower θ0 (b i).1 (b i).2)
          ≤ ENNReal.ofReal (Real.sqrt 2) *
              eLpNorm (lossUpper θ0 (b i).1 (b i).2 - lossLower θ0 (b i).1 (b i).2) 2 P :=
            bernsteinFun_le_sqrt_two_mul_eLpNorm P hw1
        _ = ENNReal.ofReal (Real.sqrt 2) *
              eLpNorm (fun x => clampZeroOne ((b i).2 x) - clampZeroOne ((b i).1 x)) 2
                (P.map Prod.fst) := by
            rw [lossUpper_sub_lossLower, eLpNorm_map_measure hwm.aestronglyMeasurable
              measurable_fst.aemeasurable]
            rfl
        _ ≤ ENNReal.ofReal (Real.sqrt 2) * eLpNorm ((b i).2 - (b i).1) 2 (P.map Prod.fst) := by
            gcongr
            refine eLpNorm_mono hwm.aestronglyMeasurable fun x => ?_
            rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (hw x),
              abs_of_nonneg (sub_nonneg.2 (hlu x))]
            exact clampZeroOne_sub_le (hlu x)
        _ < ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal ε := by
            rw [mul_comm _ (eLpNorm _ _ _), mul_comm _ (ENNReal.ofReal ε)]
            exact ENNReal.mul_lt_mul_left hs2 ENNReal.ofReal_ne_top hsize
        _ = ENNReal.ofReal (Real.sqrt 2 * ε) := (ENNReal.ofReal_mul (Real.sqrt_nonneg 2)).symm
  · obtain ⟨θ, hθ, rfl⟩ := hf
    obtain ⟨i, hl, hu⟩ := hb.2 (classifierIndicator θ) ⟨θ, hθ, rfl⟩
    have hmem : ∀ x, 0 ≤ classifierIndicator θ x ∧ classifierIndicator θ x ≤ 1 := fun x => by
      unfold classifierIndicator; split_ifs <;> norm_num
    have hlo : ∀ x, clampZeroOne ((b i).1 x) ≤ classifierIndicator θ x := fun x =>
      (clampZeroOne_mono (hl x)).trans_eq (clampZeroOne_of_mem (hmem x).1 (hmem x).2)
    have hhi : ∀ x, classifierIndicator θ x ≤ clampZeroOne ((b i).2 x) := fun x =>
      (clampZeroOne_of_mem (hmem x).1 (hmem x).2).symm.trans_le (clampZeroOne_mono (hu x))
    refine ⟨i, fun z => ?_, fun z => ?_⟩
    · show lossLower θ0 (b i).1 (b i).2 z ≤ -zeroOneLoss θ z - -zeroOneLoss θ0 z
      rw [neg_zeroOneLoss_eq θ z]
      have h1 := hlo z.1
      have h2 := hhi z.1
      unfold lossLower
      split_ifs <;> linarith
    · show -zeroOneLoss θ z - -zeroOneLoss θ0 z ≤ lossUpper θ0 (b i).1 (b i).2 z
      rw [neg_zeroOneLoss_eq θ z]
      have h1 := hlo z.1
      have h2 := hhi z.1
      unfold lossUpper
      split_ifs <;> linarith

/-- **Bracketing integrals** (proof of Theorem 3.4.23, p. 459):
`J̃_[](√2 δ, {m_θ₀ − m_θ : θ ∈ S}, ‖·‖_{P,B}) ≤ √2 J_[](δ, {1{θ = 1} : θ ∈ S}, L₂(Q))`. -/
theorem bBracketingIntegral_lossDiff_le (P : Measure (X × Bool)) [IsFiniteMeasure P]
    {θ0 : X → Bool} (hθ0 : Measurable θ0) (S : Set (X → Bool)) (δ : ℝ) :
    bBracketingIntegral P (Real.sqrt 2 * δ)
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' S) ≤
      ENNReal.ofReal (Real.sqrt 2) *
        l2BracketingIntegral (P.map Prod.fst) δ (classifierIndicator '' S) := by
  unfold bBracketingIntegral l2BracketingIntegral bracketingIntegral
  rw [setLIntegral_Ioc_mul _ (Real.sqrt_pos.2 two_pos) δ]
  gcongr with s
  exact entropyIntegrand_mono (bracketingNumber_bernstein_lossDiff_le P hθ0 S s)

/-! ### Theorem 3.4.23 with `L₂` brackets of the classifiers -/

/-- **Theorem 3.4.23** (rate of convergence, classification; p. 459), bracketing version with the
book's `L₂` bracketing hypothesis on the classifiers: `classification_rate` with its Bernstein
bracketing hypothesis replaced by the
`L₂(Q)` bracketing integral of the classifiers (their indicators `1{θ = 1}`), `Q` the law of
`X`, through `bBracketingIntegral_lossDiff_le`. With `γ = κ/(κ + 1)`, `c_K = 2 (2K)^{1/κ}` and
`ρ(δ) = (2 (c_K δ²)^γ)^{1/2}` (the radius `≍ δ^{κ/(κ+1)}` of the book), suppose that for
`δ > δₙ`, `√2 J_[](ρ(δ)/√2, {1{θ = 1} : θ ∈ S, P(m_θ − m_θ₀) < δ²}, L₂(Q)) ≤ ψₙ(δ)`, with the
scaling and rate conditions of `classification_rate`. Then `P(m_θ̂ₙ − m_θ₀) = O*_P(δₙ²)`. The
remaining hypotheses and the deviations from the book are those of `classification_rate`: the
Bayes classifier and the condition on `η` are replaced by the excess-risk identity `hexcess`
and the margin function `g`, the rate condition is in the scaling form for `ψₙ`, `δₙ → 0` is
weakened to `δₙ ≤ 1`, and the integral is over the localized class (`P(m_θ − m_θ₀) < δ²`),
smaller than the book's `Θ`. The consequence `‖θ̂ₙ − θ₀‖_{P,1} = O*_P(δₙ^{2κ/(κ+1)})` follows by
composing with `classification_disagreement_rate`. -/
theorem classification_rate_l2Bracketing {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {P : Measure (X × Bool)} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → X × Bool} (hZ : ∀ i, Measurable (Z i)) (hind : ProbabilityTheory.iIndepFun Z Pr)
    (hlaw : ∀ i, Pr.map (Z i) = P) (S : Set (X → Bool)) (hSm : ∀ θ ∈ S, Measurable θ)
    (θ0 : X → Bool) (hθ0 : θ0 ∈ S) (θh : ℕ → Ω → X → Bool) (hθh : ∀ n ω, θh n ω ∈ S)
    (g : X → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g (P.map Prod.fst))
    {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hT : ∀ t, 0 < t → (P.map Prod.fst).real {x | g x < t} ≤ K * t ^ κ)
    (hexcess : ∀ θ ∈ S, ∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P =
      ∫ x in {x | θ x ≠ θ0 x}, g x ∂(P.map Prod.fst))
    (δ : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ) (hψ0 : ∀ n δ', 0 ≤ ψ n δ') {β C₀ : ℝ} (hβ : β < 2)
    (hβγ : β < 1 + κ / (κ + 1)) (hC₀ : 0 ≤ C₀)
    (hbr : ∀ᶠ n in atTop, ∀ δ', δ n < δ' →
      ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral (P.map Prod.fst)
        (Real.sqrt (2 * (2 * (2 * K) ^ (1 / κ) * δ' ^ 2) ^ (κ / (κ + 1))) / Real.sqrt 2)
        (classifierIndicator ''
          {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) < δ'}) ≤
        ENNReal.ofReal (ψ n δ'))
    (hψ : ∀ᶠ n in atTop, ∀ t, 1 < t → ψ n (t * δ n) ≤ t ^ β * ψ n (δ n))
    (hrate : ∀ᶠ n in atTop, ψ n (δ n) ≤ C₀ * Real.sqrt n * δ n ^ 2)
    (hδ : ∀ᶠ n in atTop, 0 < δ n) (hδ1 : ∀ᶠ n in atTop, δ n ≤ 1)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss θ0 (Z i ω)) / δ n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂P - ∫ z, zeroOneLoss θ0 z ∂P) / δ n := by
  refine classification_rate hZ hind hlaw S hSm θ0 hθ0 θh hθh g hg hg0 hgi hK hκ hT hexcess δ ψ
    hψ0 hβ hβγ hC₀ ?_ hψ hrate hδ hδ1 hnear
  filter_upwards [hbr] with n hn δ' hδ'
  refine le_trans (le_of_eq ?_) ((bBracketingIntegral_lossDiff_le P (hSm θ0 hθ0) _ _).trans
    (hn δ' hδ'))
  rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 two_pos).ne']

/-! ### Non-vacuity -/

/-- **Non-vacuity of `bracketingNumber_bernstein_lossDiff_le`**: for a single measurable
classifier `θ₀`, the indicator class has one `L₂(Q)` bracket `[1{θ₀ = 1}, 1{θ₀ = 1}]` of size
`0`, so the Bernstein bracketing number of the loss differences is at most `1` at every radius
`√2 ε`, `ε > 0`. -/
theorem bracketingNumber_bernstein_lossDiff_singleton_le (P : Measure (X × Bool))
    [IsFiniteMeasure P] {θ0 : X → Bool} (hθ0 : Measurable θ0) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
        (ENNReal.ofReal (Real.sqrt 2 * ε))
        ((fun θ z => -zeroOneLoss θ z - -zeroOneLoss θ0 z) '' {θ0}) ≤ 1 := by
  refine (bracketingNumber_bernstein_lossDiff_le P hθ0 {θ0} ε).trans ?_
  have hm := measurable_classifierIndicator hθ0
  have hb : ∀ x, ‖classifierIndicator θ0 x‖ ≤ 1 := fun x => by
    unfold classifierIndicator; split_ifs <;> norm_num
  have hL : MemLp (classifierIndicator θ0) 2 (P.map Prod.fst) :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb)
  refine iInf₂_le_of_le 1 ⟨fun _ => (classifierIndicator θ0, classifierIndicator θ0),
    fun _ => ⟨⟨hm, hm, hL, hL⟩, le_rfl, ?_⟩, fun f hf => ?_⟩ (by norm_num)
  · simp [l2BracketSize, hε]
  · obtain ⟨θ, rfl, rfl⟩ := hf
    exact ⟨0, le_rfl, le_rfl⟩

end EmpiricalProcess.RateApplications
