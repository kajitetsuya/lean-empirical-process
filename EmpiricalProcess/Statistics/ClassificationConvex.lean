/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ClassificationVC
import EmpiricalProcess.Bracketing.BronsteinDistance
import EmpiricalProcess.Bracketing.EntropySums
import EmpiricalProcess.Donsker.EntropyBound

/-!
# Classification with convex classifiers in the plane (Example 3.4.26)

van der Vaart and Wellner (2023), §3.4.11, Example 3.4.26 (p. 460).

## Main results

* `l2BracketingIntegral_le_of_log_le`: if `log N_[](ε, 𝓕, L₂(Q)) ≤ a + b/ε` for `0 < ε ≤ t`,
  then `J_[](t, 𝓕, L₂(Q)) ≤ √(1 + a) t + 2√b √t`.
* `log_l2BracketingNumber_convex_le`: for a finite measure `Q` on `ℝ²` with `Q ≤ c λ`, the
  indicators of the compact convex subsets of the disc of radius `R` satisfy
  `log N_[](η, L₂(Q)) ≤ a + b/η` for every `η > 0` (Corollary 2.7.13 with Bronštein's theorem,
  both proved in the library), so `J_[](δ) ≲ δ + √δ`, the book's `J(δ) ≲ √δ`.
* `classification_rate_convex`: **Example 3.4.26**: for a class of classifiers whose sets
  `{θ = 1}` are compact convex subsets of a disc in `ℝ²`, containing the Bayes classifier, inputs
  with a bounded Lebesgue density and the margin condition `μ(|η − 1/2| < t) ≤ C t^ϰ`, a
  near-minimizer of the empirical risk satisfies
  `P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(n^{−(ϰ+1)/(3ϰ+4)})`, i.e. the excess risk is
  `O*_P(n^{−2(ϰ+1)/(3ϰ+4)})`.
* `classification_disagreement_rate_convex`: `μ(θ̂ₙ ≠ θ₀) = O*_P(n^{−2ϰ/(3ϰ+4)})`.
* `classification_rate_convex_nonvacuous`: uniform inputs on the unit disc, `η = 3/4` on the
  disc of radius `1/2` and `1/4` outside, the uncountable class of all compact convex subsets of
  the unit disc and the exact empirical risk minimizer: every hypothesis is discharged.

## Relation to the book

* **The printed rate (misstatement).** The book states an excess risk "of the order
  `(1/n)^{(ϰ+1)/(3ϰ+4)}`". Theorem 3.4.23 with `J(δ) ≲ √δ` gives the solution
  `δₙ = n^{−(ϰ+1)/(3ϰ+4)}` of `J(δₙ^{ϰ/(ϰ+1)}) ≲ √n δₙ²` and the excess risk `O_P(δₙ²)
  = O_P(n^{−2(ϰ+1)/(3ϰ+4)})`; the printed exponent is that of `δₙ`, not of `δₙ²`. As an upper
  bound the printed rate is true but not the one the theorem yields. As `ϰ → ∞` the correct
  exponent tends to `2/3`, in agreement with the remark after Theorem 3.4.23 (`J(δ) ≍ δ^r`,
  `r = 1/2`, excess risk `(1/n)^{1/(2−r)}` for `ϰ = ∞`), and the printed one tends to `1/3`.
* The book cites "Theorem 2.7.13" for the bracketing entropy of convex sets; the result is
  Corollary 2.7.13 (p. 243).
* The book's "bounded set in `ℝ^d`" is a disc of radius `R`; `d = 2` as in the book. The input
  law need only satisfy `μ ≤ cλ` (a bounded Lebesgue density). The model need not be countable
  (the bracketing version of Theorem 3.4.23 is used).
* Dimensions `d ≥ 3`, where the book appeals to Addendum 3.4.3, are not formalized.
-/

namespace EmpiricalProcess.RateApplications

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open SupportVectorMachines (condProb)

/-! ### Entropy integrals from logarithmic bracketing bounds -/

/-- **Entropy integral of a class with `log N_[](ε) ≤ a + b/ε`**: if for `0 < ε ≤ t` the
bracketing number `N_[](ε, 𝓕, L₂(Q))` is finite with `log N_[](ε) ≤ a + b/ε` (`a, b ≥ 0`), then
`J_[](t, 𝓕, L₂(Q)) ≤ √(1 + a) t + 2√b √t`. -/
theorem l2BracketingIntegral_le_of_log_le {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (𝓕 : Set (𝒳 → ℝ)) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ t → l2BracketingNumber Q (ENNReal.ofReal ε) 𝓕 ≠ ⊤ ∧
      Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓕).toNat ≤ a + b / ε) :
    l2BracketingIntegral Q t 𝓕 ≤
      ENNReal.ofReal (Real.sqrt (1 + a) * t + 2 * Real.sqrt b * Real.sqrt t) := by
  unfold l2BracketingIntegral bracketingIntegral
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) t,
      entropyIntegrand (bracketingNumber (L2Admissible Q) (l2BracketSize Q)
        (ENNReal.ofReal ε) 𝓕) ≤
      ENNReal.ofReal (Real.sqrt (1 + a)) +
        ENNReal.ofReal (Real.sqrt b) * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ))) := by
    intro ε hε
    obtain ⟨hne, hlog⟩ := h ε hε.1 hε.2
    change entropyIntegrand (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓕) ≤ _
    rw [entropyIntegrand_eq_of_ne_top hne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold entropyLog
    have h1 : Real.sqrt (1 + Real.log (l2BracketingNumber Q (ENNReal.ofReal ε) 𝓕).toNat) ≤
        Real.sqrt ((1 + a) + b / ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 := sqrt_add_le_add_sqrt (by linarith : 0 ≤ 1 + a) (div_nonneg hb hε.1.le)
    have h3 : Real.sqrt (b / ε) = Real.sqrt b * ε ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div' _ hε.1.le, Real.rpow_neg hε.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    linarith
  calc ∫⁻ ε in Ioc 0 t, entropyIntegrand (bracketingNumber (L2Admissible Q) (l2BracketSize Q)
        (ENNReal.ofReal ε) 𝓕)
      ≤ ∫⁻ ε in Ioc 0 t, (ENNReal.ofReal (Real.sqrt (1 + a)) +
          ENNReal.ofReal (Real.sqrt b) * ENNReal.ofReal (ε ^ (-(1 / 2 : ℝ)))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (Real.sqrt (1 + a)) * ENNReal.ofReal t +
          ENNReal.ofReal (Real.sqrt b) * ENNReal.ofReal (2 * Real.sqrt t) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg_half ht]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### Bracketing numbers of convex sets in the plane -/

/-- `log m ≤ log m'` for natural numbers `m ≤ m'` (with `log 0 = 0`). -/
private theorem log_natCast_le_log_natCast {m m' : ℕ} (h : m ≤ m') :
    Real.log m ≤ Real.log m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

/-- The constant `k = c λ(B(0, 1)) · 2d 5^d (6√d R)^{d−1}` (`d = 2`) of Corollary 2.7.13. -/
private noncomputable def convexConst (c : ℝ≥0∞) (R : ℝ) : ℝ :=
  c.toReal * (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal *
    (2 * ((2 : ℕ) : ℝ) * 5 ^ 2 * (6 * Real.sqrt ((2 : ℕ) : ℝ) * R) ^ (2 - 1))

private theorem convexConst_nonneg (c : ℝ≥0∞) {R : ℝ} (hR : 0 < R) : 0 ≤ convexConst c R := by
  unfold convexConst; positivity

/-- **Corollary 2.7.13 in the plane, for all radii** (p. 243, with Bronštein's theorem): for a
finite measure `Q` on `ℝ²` with `Q ≤ c λ` (`c < ∞`) and `R > 0`, the indicators of the compact
convex subsets of the disc of radius `R` have, for every `η > 0`, a finite `L₂(Q)` bracketing
number with `log N_[](η) ≤ B √2 + B √(4R(k + 1))/η`, `B = bronsteinConst 1` and `k` the constant
of Corollary 2.7.13. -/
theorem log_l2BracketingNumber_convex_le {Q : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure Q] {c : ℝ≥0∞} (hc : c ≠ ⊤) (hQ : ∀ s, MeasurableSet s → Q s ≤ c * volume s)
    {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    l2BracketingNumber Q (ENNReal.ofReal η)
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R}) ≠ ⊤ ∧
      Real.log (l2BracketingNumber Q (ENNReal.ofReal η)
        ((fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R})).toNat ≤
        bronsteinConst 1 * Real.sqrt 2 +
          bronsteinConst 1 * Real.sqrt (4 * R * (convexConst c R + 1)) / η := by
  set 𝒞 := (fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
    {K : Set (EuclideanSpace ℝ (Fin 2)) | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R}
    with h𝒞
  set k := convexConst c R with hk
  have hk0 : 0 ≤ k := convexConst_nonneg c hR
  have hB : 0 ≤ bronsteinConst 1 :=
    ((sharpHausdorffEntropyConvex_bronsteinConst_pred le_rfl).pos (by norm_num)).le
  have hV : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  -- the bound for `η ≤ η* = √(2(k + 1)R)`
  have hsmall : ∀ η : ℝ, 0 < η → η ≤ Real.sqrt (2 * (k + 1) * R) →
      l2BracketingNumber Q (ENNReal.ofReal η) 𝒞 ≠ ⊤ ∧
        Real.log (l2BracketingNumber Q (ENNReal.ofReal η) 𝒞).toNat ≤
          bronsteinConst 1 * Real.sqrt (4 * R * (k + 1)) / η := by
    intro η hη hηs
    set ε := η ^ 2 / (2 * (k + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hεR : ε ≤ R := by
      have h2 : η ^ 2 ≤ 2 * (k + 1) * R := by
        have := pow_le_pow_left₀ hη.le hηs 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [hε, div_le_iff₀ (by positivity)]; linarith
    have hcond : (c * (ENNReal.ofReal (2 * ((2 : ℕ) : ℝ) * 5 ^ 2 *
        (6 * Real.sqrt ((2 : ℕ) : ℝ) * R) ^ (2 - 1) * ε) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))) ^
            (1 / (2 : ℝ≥0∞).toReal) < ENNReal.ofReal η := by
      have heq : c * (ENNReal.ofReal (2 * ((2 : ℕ) : ℝ) * 5 ^ 2 *
          (6 * Real.sqrt ((2 : ℕ) : ℝ) * R) ^ (2 - 1) * ε) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) = ENNReal.ofReal (k * ε) := by
        rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_toReal hV,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hk]
        congr 1
        unfold convexConst
        ring
      have hkε : k * ε < η ^ 2 := by
        rw [hε, mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sq_nonneg η, pow_pos hη 2]
      rw [heq, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity)
        (by norm_num), ENNReal.ofReal_lt_ofReal_iff hη]
      calc (k * ε) ^ (1 / (2 : ℝ)) < (η ^ 2) ^ (1 / (2 : ℝ)) :=
            Real.rpow_lt_rpow (by positivity) hkε (by norm_num)
        _ = η := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hη.le]
    obtain ⟨hne, hlog⟩ := lpBracketingNumber_convexBodies_le_sharp (d := 2) le_rfl hε0 hεR hQ
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top hcond
    rw [l2BracketingNumber_eq_lpBracketingNumber]
    refine ⟨hne, hlog.trans (le_of_eq ?_)⟩
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_div_assoc (bronsteinConst 1)]
    congr 1
    rw [hε, show 2 * R / (η ^ 2 / (2 * (k + 1))) = 4 * R * (k + 1) / η ^ 2 by
      field_simp; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hη.le]
  set ηs := Real.sqrt (2 * (k + 1) * R) with hηs
  have hηs0 : 0 < ηs := Real.sqrt_pos.2 (by positivity)
  rcases le_or_gt η ηs with h | h
  · obtain ⟨hne, hlog⟩ := hsmall η hη h
    exact ⟨hne, hlog.trans (le_add_of_nonneg_left (by positivity))⟩
  · obtain ⟨hne, hlog⟩ := hsmall ηs hηs0 le_rfl
    have hmono : l2BracketingNumber Q (ENNReal.ofReal η) 𝒞 ≤
        l2BracketingNumber Q (ENNReal.ofReal ηs) 𝒞 :=
      bracketingNumber_antitone_radius (ENNReal.ofReal_le_ofReal h.le)
    refine ⟨ne_top_of_le_ne_top hne hmono, ?_⟩
    have hlog' := log_natCast_le_log_natCast (ENat.toNat_le_toNat hmono hne)
    have hηsv : bronsteinConst 1 * Real.sqrt (4 * R * (k + 1)) / ηs =
        bronsteinConst 1 * Real.sqrt 2 := by
      rw [hηs, mul_div_assoc]
      congr 1
      rw [show 4 * R * (k + 1) = 2 * (2 * (k + 1) * R) by ring,
        Real.sqrt_mul (by norm_num), mul_div_assoc, div_self hηs0.ne', mul_one]
    have : 0 ≤ bronsteinConst 1 * Real.sqrt (4 * R * (k + 1)) / η := by positivity
    linarith

/-! ### The rate of Example 3.4.26 -/

/-- The rate `δₙ = n^{−(ϰ+1)/(3ϰ+4)}` of Example 3.4.26: the excess risk is of the order
`δₙ² = n^{−2(ϰ+1)/(3ϰ+4)}`. -/
noncomputable def convexClassificationRate (kap : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(kap + 1) / (3 * kap + 4))

/-- The rate identity of Example 3.4.26: `√n δₙ² = δₙ^{ϰ/(2(ϰ+1))}` for `n ≥ 1`. -/
private theorem sqrt_mul_convexClassificationRate_sq {kap : ℝ} (hkap : 0 < kap) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.sqrt n * convexClassificationRate kap n ^ 2 =
      convexClassificationRate kap n ^ (kap / (kap + 1) / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold convexClassificationRate
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le,
    ← Real.rpow_add hn0]
  congr 1
  field_simp
  ring

private theorem measurable_of_isClosed_setOf {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {θ : E → Bool}
    (h : IsClosed {x | θ x = true}) : Measurable θ := by
  refine measurable_to_countable' fun b => ?_
  cases b
  · have : θ ⁻¹' {false} = {x | θ x = true}ᶜ := by ext x; simp
    rw [this]; exact h.measurableSet.compl
  · exact h.measurableSet

private theorem indicator_setOf_eq_classifierIndicator {E : Type*} (θ : E → Bool) :
    {x | θ x = true}.indicator (1 : E → ℝ) = classifierIndicator θ := by
  funext x
  simp only [classifierIndicator, Set.indicator, mem_ofPred_eq, Pi.one_apply]

/-- **Example 3.4.26** (convex classifiers, p. 460), as a corollary of the bracketing version of
Theorem 3.4.23 (`classification_rate_l2Bracketing_bayes`). Let `P = μ ⊗ κ` be the law of
`(X, Y)` on `ℝ² × Bool`, `η(x) = κ(x)({1})`, where the input law `μ` has a bounded Lebesgue
density (`μ ≤ cλ`, `c < ∞`) and satisfies the margin condition `μ(|η − 1/2| < t) ≤ C t^ϰ`. Let
`S` be a class of classifiers whose sets `{θ = 1}` are compact convex subsets of the disc of
radius `R`, containing the Bayes classifier (no countability is needed). If `θ̂ₙ ∈ S` satisfies
`ℙₙ m_θ̂ₙ ≤ ℙₙ m_θ₀ + O*_P(δₙ²)` with `δₙ = n^{−(ϰ+1)/(3ϰ+4)}`, then
`P(m_θ̂ₙ − m_θ₀)^{1/2} = O*_P(δₙ)`: the excess risk is `O*_P(n^{−2(ϰ+1)/(3ϰ+4)})`. The book prints
`(1/n)^{(ϰ+1)/(3ϰ+4)}`, the order of `δₙ`. The entropy bound is proved (Corollary 2.7.13 with
Bronštein's theorem, `log_l2BracketingNumber_convex_le`). -/
theorem classification_rate_convex {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hμ : ∀ s, MeasurableSet s → μ s ≤ c * volume s)
    (κ : Kernel (EuclideanSpace ℝ (Fin 2)) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) {R : ℝ} (hR : 0 < R)
    (S : Set (EuclideanSpace ℝ (Fin 2) → Bool))
    (hS : ∀ θ ∈ S, IsCompact {x | θ x = true} ∧ Convex ℝ {x | θ x = true} ∧
      {x | θ x = true} ⊆ closedBall 0 R)
    (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          convexClassificationRate kap n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      Real.sqrt (∫ z, zeroOneLoss (θh n ω) z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) / convexClassificationRate kap n := by
  have hSm : ∀ θ ∈ S, Measurable θ := fun θ hθ =>
    measurable_of_isClosed_setOf (hS θ hθ).1.isClosed
  set γ := kap / (kap + 1) with hγ
  set cK := 2 * (2 * (C / 2 ^ kap)) ^ (1 / kap) with hcK
  have hcK0 : 0 < cK := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one (by linarith)]; linarith
  set ρ : ℝ → ℝ := fun δ' => Real.sqrt (2 * (cK * δ' ^ 2) ^ γ) with hρ
  set r1 := ρ 1 with hr1
  have hr1pos : 0 < r1 := Real.sqrt_pos.2 (by positivity)
  have hρeq : ∀ δ', 0 < δ' → ρ δ' = δ' ^ γ * r1 := fun δ' hδ' => by
    have := sqrt_two_mul_rpow_scale (γ := γ) (δ := 1) hcK0.le hδ'
    rw [mul_one] at this
    exact this
  have hB : 0 ≤ bronsteinConst 1 :=
    ((sharpHausdorffEntropyConvex_bronsteinConst_pred le_rfl).pos (by norm_num)).le
  set a := bronsteinConst 1 * Real.sqrt 2 with ha
  set b := bronsteinConst 1 * Real.sqrt (4 * R * (convexConst c R + 1)) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set c1 := Real.sqrt (1 + a) with hc1
  set c2 := Real.sqrt b with hc2
  have hc10 : 0 ≤ c1 := Real.sqrt_nonneg _
  have hc20 : 0 ≤ c2 := Real.sqrt_nonneg _
  set δ := convexClassificationRate kap with hδdef
  have hδpos : ∀ n : ℕ, 1 ≤ n → 0 < δ n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hδ1 : ∀ n : ℕ, 1 ≤ n → δ n ≤ 1 := fun n hn =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  refine classification_rate_l2Bracketing_bayes μ κ hZ hind hlaw S hSm hθ0 θh hθh hC hkap hT δ
    (fun _ δ' => c1 * ρ δ' + 2 * Real.sqrt 2 * c2 * Real.sqrt (ρ δ'))
    (fun _ δ' => by positivity) (β := γ) (C₀ := c1 * r1 + 2 * Real.sqrt 2 * c2 * Real.sqrt r1)
    (by linarith) (by linarith) (by positivity) ?_ ?_ ?_
    ((eventually_ge_atTop 1).mono hδpos) ((eventually_ge_atTop 1).mono hδ1) hnear
  · -- the bracketing condition
    filter_upwards [eventually_ge_atTop 1] with n hn δ' hδ'
    have hδ'0 : 0 < δ' := (hδpos n hn).trans hδ'
    have hρ0 : 0 ≤ ρ δ' := Real.sqrt_nonneg _
    have hs2 : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs20 : 0 < Real.sqrt 2 := by positivity
    have hu0 : 0 ≤ ρ δ' / Real.sqrt 2 := by positivity
    have hsub : classifierIndicator '' {θ | θ ∈ S ∧ Real.sqrt (∫ z, zeroOneLoss θ z ∂(μ ⊗ₘ κ) -
        ∫ z, zeroOneLoss (bayesClassifier κ) z ∂(μ ⊗ₘ κ)) < δ'} ⊆
        (fun K => K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ''
          {K | IsCompact K ∧ Convex ℝ K ∧ K ⊆ closedBall 0 R} := by
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨{x | θ x = true}, hS θ hθ.1, indicator_setOf_eq_classifierIndicator θ⟩
    have hJ := (bracketingIntegral_mono_set (δ := ρ δ' / Real.sqrt 2)
      (adm := L2Admissible μ) (size := l2BracketSize μ) hsub).trans
      (l2BracketingIntegral_le_of_log_le μ _ ha0 hb0 hu0 fun ε hε _ =>
        log_l2BracketingNumber_convex_le hc hμ hR hε)
    have hsq : Real.sqrt (ρ δ' / Real.sqrt 2) ≤ Real.sqrt (ρ δ') :=
      Real.sqrt_le_sqrt (div_le_self hρ0 hs2)
    calc ENNReal.ofReal (Real.sqrt 2) * l2BracketingIntegral μ (ρ δ' / Real.sqrt 2) _
        ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (c1 * (ρ δ' / Real.sqrt 2) +
            2 * c2 * Real.sqrt (ρ δ' / Real.sqrt 2)) := by
          gcongr
          exact hJ
      _ = ENNReal.ofReal (Real.sqrt 2 * (c1 * (ρ δ' / Real.sqrt 2) +
            2 * c2 * Real.sqrt (ρ δ' / Real.sqrt 2))) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal (c1 * ρ δ' + 2 * Real.sqrt 2 * c2 * Real.sqrt (ρ δ')) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : Real.sqrt 2 * (c1 * (ρ δ' / Real.sqrt 2)) = c1 * ρ δ' := by
            field_simp
          have h2 : Real.sqrt 2 * c2 * Real.sqrt (ρ δ' / Real.sqrt 2) ≤
              Real.sqrt 2 * c2 * Real.sqrt (ρ δ') :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          nlinarith
  · -- scaling
    filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have hδn := hδpos n hn
    have hscale : ρ (t * δ n) = t ^ γ * ρ (δ n) := by
      simp only [hρ]; exact sqrt_two_mul_rpow_scale hcK0.le (by linarith)
    have htγ : 1 ≤ t ^ γ := Real.one_le_rpow ht.le hγ0.le
    have hsqt : Real.sqrt (t ^ γ) ≤ t ^ γ := by
      calc Real.sqrt (t ^ γ) ≤ Real.sqrt ((t ^ γ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = t ^ γ := Real.sqrt_sq (by linarith)
    have hρ0 : 0 ≤ ρ (δ n) := Real.sqrt_nonneg _
    rw [hscale, Real.sqrt_mul (by linarith)]
    have h1 : 2 * Real.sqrt 2 * c2 * (Real.sqrt (t ^ γ) * Real.sqrt (ρ (δ n))) ≤
        2 * Real.sqrt 2 * c2 * (t ^ γ * Real.sqrt (ρ (δ n))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqt (Real.sqrt_nonneg _))
        (by positivity)
    nlinarith
  · -- the rate equation
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hδn := hδpos n hn
    have hδn1 := hδ1 n hn
    rw [mul_assoc (c1 * r1 + _), sqrt_mul_convexClassificationRate_sq hkap hn, hρeq _ hδn,
      Real.sqrt_mul (by positivity)]
    have hhalf : Real.sqrt (δ n ^ γ) = δ n ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδn.le]; ring_nf
    have hle : δ n ^ γ ≤ δ n ^ (γ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδn hδn1 (by linarith)
    rw [hhalf]
    have h1 : c1 * (δ n ^ γ * r1) ≤ c1 * r1 * δ n ^ (γ / 2) := by
      have := mul_le_mul_of_nonneg_left hle (mul_nonneg hc10 hr1pos.le)
      nlinarith
    nlinarith [Real.sqrt_nonneg r1, Real.sqrt_nonneg (2 : ℝ)]

/-- **Example 3.4.26, discrepancy**: under the hypotheses of `classification_rate_convex`,
`μ(θ̂ₙ ≠ θ₀) = ‖θ̂ₙ − θ₀‖_{P,1}/2 = O*_P(n^{−2ϰ/(3ϰ+4)})`, through Lemma 3.4.22
(`classification_disagreement_rate_bayes`). -/
theorem classification_disagreement_rate_convex {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hμ : ∀ s, MeasurableSet s → μ s ≤ c * volume s)
    (κ : Kernel (EuclideanSpace ℝ (Fin 2)) Bool) [IsMarkovKernel κ]
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2) × Bool} (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z Pr) (hlaw : ∀ i, Pr.map (Z i) = μ ⊗ₘ κ) {R : ℝ} (hR : 0 < R)
    (S : Set (EuclideanSpace ℝ (Fin 2) → Bool))
    (hS : ∀ θ ∈ S, IsCompact {x | θ x = true} ∧ Convex ℝ {x | θ x = true} ∧
      {x | θ x = true} ⊆ closedBall 0 R)
    (hθ0 : bayesClassifier κ ∈ S) (θh : ℕ → Ω → EuclideanSpace ℝ (Fin 2) → Bool)
    (hθh : ∀ n ω, θh n ω ∈ S) {C kap : ℝ} (hC : 0 < C) (hkap : 0 < kap)
    (hT : ∀ t, 0 < t → μ.real {x | |condProb κ x - 1 / 2| < t} ≤ C * t ^ kap)
    (hnear : BoundedOuterProb (fun _ => Pr) fun n ω => max 0
      (((n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (θh n ω) (Z i ω) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, zeroOneLoss (bayesClassifier κ) (Z i ω)) /
          convexClassificationRate kap n ^ 2)) :
    BoundedOuterProb (fun _ => Pr) fun n ω =>
      μ.real {x | θh n ω x ≠ bayesClassifier κ x} /
        (n : ℝ) ^ (-(2 * kap) / (3 * kap + 4)) := by
  have hSm : ∀ θ ∈ S, Measurable θ := fun θ hθ =>
    measurable_of_isClosed_setOf (hS θ hθ).1.isClosed
  have h := classification_disagreement_rate_bayes μ κ S hSm hθ0 θh hθh hC hkap hT
    (convexClassificationRate kap) ((eventually_ge_atTop 1).mono fun n hn =>
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    (classification_rate_convex μ hc hμ κ hZ hind hlaw hR S hS hθ0 θh hθh hC hkap hT hnear)
  have heq : ∀ n : ℕ, (convexClassificationRate kap n ^ 2) ^ (kap / (kap + 1)) =
      (n : ℝ) ^ (-(2 * kap) / (3 * kap + 4)) := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold convexClassificationRate
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_mul hn]
    congr 1
    field_simp
    ring
  simpa only [heq] using h

/-! ### Non-vacuity: uniform inputs on the unit disc -/

/-- The law on `Bool` giving `true` probability `p`. -/
private noncomputable def boolLawConvex (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private theorem isProbabilityMeasure_boolLawConvex {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (boolLawConvex p) := by
  refine ⟨?_⟩
  simp only [boolLawConvex, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  norm_num

private theorem boolLawConvex_true (p : ℝ) : boolLawConvex p {true} = ENNReal.ofReal p := by
  simp [boolLawConvex]

private instance : IsProbabilityMeasure (boolLawConvex (3 / 4)) :=
  isProbabilityMeasure_boolLawConvex (by norm_num) (by norm_num)

private instance : IsProbabilityMeasure (boolLawConvex (1 / 4)) :=
  isProbabilityMeasure_boolLawConvex (by norm_num) (by norm_num)

/-- The uniform law on the closed unit disc of `ℝ²`. -/
noncomputable def unitDiscLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ •
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

private theorem volume_unitDisc_ne_zero :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 :=
  (measure_closedBall_pos volume 0 one_pos).ne'

private theorem volume_unitDisc_ne_top :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

instance : IsProbabilityMeasure unitDiscLaw := by
  refine ⟨?_⟩
  simp only [unitDiscLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel volume_unitDisc_ne_zero volume_unitDisc_ne_top

/-- The uniform law on the unit disc has the bounded density `λ(B(0, 1))⁻¹`. -/
theorem unitDiscLaw_le (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : MeasurableSet s) :
    unitDiscLaw s ≤ (volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ * volume s := by
  simp only [unitDiscLaw, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  gcongr
  exact inter_subset_left

open scoped Classical in
/-- The label kernel of the disc example: `η = 3/4` on the disc of radius `1/2`, `1/4` outside. -/
noncomputable def discLabelKernel : Kernel (EuclideanSpace ℝ (Fin 2)) Bool :=
  Kernel.piecewise (measurableSet_closedBall : MeasurableSet
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)))
    (Kernel.const _ (boolLawConvex (3 / 4))) (Kernel.const _ (boolLawConvex (1 / 4)))

instance : IsMarkovKernel discLabelKernel := by
  unfold discLabelKernel; infer_instance

open scoped Classical in
theorem condProb_discLabelKernel (x : EuclideanSpace ℝ (Fin 2)) :
    condProb discLabelKernel x =
      if x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) then 3 / 4 else 1 / 4 := by
  simp only [condProb, discLabelKernel, Kernel.piecewise_apply, Kernel.const_apply]
  split_ifs <;> rw [boolLawConvex_true, ENNReal.toReal_ofReal (by norm_num)]

/-- In the disc example the Bayes classifier is the indicator of the disc of radius `1/2`. -/
theorem setOf_bayesClassifier_discLabelKernel :
    {x | bayesClassifier discLabelKernel x = true} =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  ext x
  simp only [mem_ofPred_eq, bayesClassifier, condProb_discLabelKernel, decide_eq_true_eq]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by norm_num⟩
  · exact ⟨fun h' => by norm_num at h', fun h' => absurd h' h⟩

/-- The margin condition of the disc example holds with `C = 4`, `ϰ = 1`. -/
theorem measureReal_disc_margin_le (t : ℝ) (ht : 0 < t) :
    unitDiscLaw.real {x | |condProb discLabelKernel x - 1 / 2| < t} ≤ 4 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have habs : ∀ x, |condProb discLabelKernel x - 1 / 2| = 1 / 4 := fun x => by
    rw [condProb_discLabelKernel]; split_ifs <;> norm_num [abs_of_pos, abs_of_neg]
  by_cases h : t ≤ 1 / 4
  · have : {x | |condProb discLabelKernel x - 1 / 2| < t} = ∅ := by
      ext x; simp only [habs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact h
    rw [this, measureReal_empty]; positivity
  · exact measureReal_le_one.trans (by linarith)

/-- The model of the disc example: all classifiers whose set `{θ = 1}` is a compact convex
subset of the closed unit disc (an uncountable class, not a VC class). -/
def convexDiscClass : Set (EuclideanSpace ℝ (Fin 2) → Bool) :=
  {θ | IsCompact {x | θ x = true} ∧ Convex ℝ {x | θ x = true} ∧
    {x | θ x = true} ⊆ closedBall 0 1}

theorem bayesClassifier_discLabelKernel_mem :
    bayesClassifier discLabelKernel ∈ convexDiscClass := by
  simp only [convexDiscClass, mem_ofPred_eq, setOf_bayesClassifier_discLabelKernel]
  exact ⟨isCompact_closedBall _ _, convex_closedBall _ _,
    closedBall_subset_closedBall (by norm_num)⟩

/-- **Non-vacuity of `classification_rate_convex`** (Example 3.4.26): inputs uniform on the unit
disc of `ℝ²`, `η = 3/4` on the disc of radius `1/2` and `1/4` outside (so the Bayes classifier
is the indicator of that disc and the margin condition holds with `ϰ = 1`), the class of all
compact convex subsets of the unit disc, i.i.d. observations under the infinite product
measure, and the exact empirical risk minimizer over that class. Every hypothesis is
discharged; the excess risk is `O*_P(n^{−4/7})`. Since `|η − 1/2| = 1/4` everywhere, the margin
condition holds trivially (`μ(|η − 1/2| < t) = 0` for `t ≤ 1/4`); the example does not exercise
a genuine margin with `η` crossing `1/2`. -/
theorem classification_rate_convex_nonvacuous :
    BoundedOuterProb
      (fun _ => Measure.infinitePi fun _ : ℕ => unitDiscLaw ⊗ₘ discLabelKernel)
      fun n (ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool) =>
        Real.sqrt (∫ z, zeroOneLoss (ermClassifierOfSet convexDiscClass
            ⟨_, bayesClassifier_discLabelKernel_mem⟩ fun i : Fin n => ω i) z
              ∂(unitDiscLaw ⊗ₘ discLabelKernel) -
          ∫ z, zeroOneLoss (bayesClassifier discLabelKernel) z
            ∂(unitDiscLaw ⊗ₘ discLabelKernel)) / convexClassificationRate 1 n := by
  have hZ : ∀ i, Measurable fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool => ω i :=
    fun i => measurable_pi_apply i
  have hind : iIndepFun (fun i (ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool) => ω i)
      (Measure.infinitePi fun _ : ℕ => unitDiscLaw ⊗ₘ discLabelKernel) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unitDiscLaw ⊗ₘ discLabelKernel)
      (X := fun _ => id) fun _ => measurable_id
  have hlaw : ∀ i, (Measure.infinitePi fun _ : ℕ => unitDiscLaw ⊗ₘ discLabelKernel).map
      (fun ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool => ω i) = unitDiscLaw ⊗ₘ discLabelKernel :=
    fun i => Measure.infinitePi_map_eval _ i
  have hnear := boundedOuterProb_ermClassifierOfSet_near
    (Pr := Measure.infinitePi fun _ : ℕ => unitDiscLaw ⊗ₘ discLabelKernel)
    (Z := fun i (ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool) => ω i) convexDiscClass
    ⟨_, bayesClassifier_discLabelKernel_mem⟩ bayesClassifier_discLabelKernel_mem
    (fun n : ℕ => convexClassificationRate 1 n ^ 2) fun _ => sq_nonneg _
  exact classification_rate_convex unitDiscLaw
    (ENNReal.inv_ne_top.2 volume_unitDisc_ne_zero) unitDiscLaw_le discLabelKernel hZ hind hlaw
    one_pos convexDiscClass (fun θ hθ => hθ) bayesClassifier_discLabelKernel_mem
    (fun n (ω : ℕ → EuclideanSpace ℝ (Fin 2) × Bool) =>
      ermClassifierOfSet convexDiscClass ⟨_, bayesClassifier_discLabelKernel_mem⟩
        fun i : Fin n => ω i)
    (fun n ω => ermClassifierOfSet_mem _ _ _) (C := 4) (kap := 1) (by norm_num) one_pos
    measureReal_disc_margin_le hnear

end EmpiricalProcess.RateApplications
