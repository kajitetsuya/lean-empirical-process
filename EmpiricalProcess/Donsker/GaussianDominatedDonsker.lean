/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GaussianDominatedCLT
import EmpiricalProcess.Donsker.CharacterizationMore
import EmpiricalProcess.Donsker.WeakEnvelopeChain

/-!
# Corollary 2.11.12: Donsker classes through Gaussian-dominated semimetrics

van der Vaart and Wellner (2023), §2.11.2, **Corollary 2.11.12** (p. 303): a pre-Gaussian class
`𝓕` of measurable functions whose envelope has a weak second moment is `P`-Donsker if there is
a Gaussian-dominated semimetric `ρ` on `𝓕` with `‖sup_{f, g ∈ B} |f − g|‖_{P,2,∞} ≤ ε` for every
`ρ`-ball `B` of radius `ε`.

## Main declarations

* `IsGaussianDominatedBy d`: a function `d : T → T → ℝ` is bounded by the standard deviation
  semimetric of a separable zero-mean Gaussian process with bounded, uniformly continuous paths
  (the book's Gaussian-dominated semimetrics, pp. 302–303; `IsGaussianDominated T` is the case
  `d = dist`).
* `exists_cellTail_of_isGaussianDominatedBy`: nested admissible partitions whose cells have
  `d`-diameters with vanishing chaining sums (from Proposition 2.2.21 and Theorem 2.2.20).
* `exists_cellTail_glue`: the same for two functions `d₁, d₂` at once, by a common refinement.
* `partitionCondition_of_cellTail`: **Theorem 2.11.11** for partitions whose cells are small
  for the `L₂` and the weak-`L₂` conditions, possibly measured by different semimetrics.
* `tendsto_lindeberg_of_hasWeakSecondMoment`: a weak second moment of the envelope gives the
  Lindeberg condition (the first display of Theorem 2.11.11) for `Z_{ni} = f(Xᵢ)/√n`.
* `isDonsker_of_gaussianDominated`: **Corollary 2.11.12**.

## Relation to the book

* The book's proof forms the semimetric `d = (e_P² + ρ̄²)^{1/2}`, `e_P` the `L₂(P)` semimetric
  and `ρ̄` a Gaussian semimetric dominating `ρ`, observes that it is the standard deviation
  semimetric of the sum of independent Gaussian processes, and applies Theorem 2.11.11 with `d`.
  Here no process is formed for `d`: Proposition 2.2.21 is applied to the two Gaussian processes
  separately, and the resulting admissible partitions are refined jointly
  (`exists_cellTail_glue`). The chaining needs only that the cells are small for `e_P` (second
  display of Theorem 2.11.11) and for `ρ` (third display).
* **Pre-Gaussianity is replaced by a consequence.** The book's hypothesis "`𝓕` is
  pre-Gaussian" is not assumed. In its place the corollary assumes the consequence that the
  book's proof draws from it: the `L₂(P)` semimetric `e_P` is Gaussian-dominated (`he`), and
  `𝓕 ⊆ L₂(P)`. The bridge from pre-Gaussianity to `he` (Brownian motion `𝔾 + ξ P f`, and a
  separable version with bounded, uniformly continuous paths through Example 1.5.10) and the
  corollary with the book's hypotheses are `isGaussianDominatedBy_eLpNorm_of_tight` and
  `isDonsker_of_isPreGaussian` in `EmpiricalProcess.Donsker.PreGaussianDonsker`.
* "Weak second moment" is the book's (p. 194): `P(F > x) = o(x⁻²)`, here for a measurable
  envelope `G ≥ |f|` (`HasWeakSecondMoment`). It gives the Lindeberg display of Theorem 2.11.11:
  `√n E G 1{G > η√n} → 0`. (Finiteness of `sup_x x² P(G > x)` alone would not: for
  `P(G > x) = x⁻²`, `x ≥ 1`, the quantity equals `2/η` for all large `n`.)
* The ball condition is required with a measurable majorant: for every centre `t`, radius `r`
  and `ε > r`, a measurable `D ≥ sup{|f − g| : ρ(f, t) < r, ρ(g, t) < r}` with
  `sup_{x>0} x² P(D > x) ≤ ε²`. This is the book's condition read for the measurable cover of
  the supremum (the book states it for balls of radius `ε` with bound `ε`; the form here, with
  open balls of every radius `r < ε`, follows from it). `ρ` need not be a semimetric: any
  function bounded by a Gaussian semimetric will do, with balls `{f : ρ(f, t) < r}`.
* As in the rest of the library, Proposition 2.2.21 (continuity of Gaussian processes through
  majorizing measures, cited by the book from Ledoux and Talagrand (1991)) is the explicit
  hypothesis `GaussianContinuityMajorizingCriterion`.

## Non-vacuity

`isDonsker_of_gaussianDominated_singleton_example` checks all hypotheses for a one-element class
(with the zero Gaussian process). An infinite class is the weighted empirical process of
Example 2.11.15 with `q ≡ 1`, `isDonsker_scaledIocClass_one`
(`EmpiricalProcess.Donsker.WeightedIocDonsker`), through `isDonsker_of_isPreGaussian`; the
separable mean-Lipschitz processes of Example 2.11.14 use this corollary directly
(`isDonsker_indicator_Iic_separable_example`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Real ProbabilityTheory Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### Gaussian-dominated functions -/

section Dominated

/-- `√(2ⁱ) = (√2)ⁱ`. -/
theorem sqrt_two_pow_eq_pow_sqrt (i : ℕ) : √((2 : ℝ) ^ i) = √2 ^ i := by
  rw [show (2 : ℝ) ^ i = (√2 ^ i) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]]
  exact Real.sqrt_sq (by positivity)

/-- **Gaussian-dominated functions** (van der Vaart and Wellner (2023), pp. 302–303): `d` is
bounded by the standard deviation semimetric `σ(s, t) = sd(G_s − G_t)` of a zero-mean Gaussian
process `G` (on a probability space in `Type`) whose sample paths are almost surely bounded and
uniformly `σ`-continuous, and which is separable for `σ` in Doob's sense. This is
`IsGaussianDominated` with the distance of `T` replaced by an arbitrary function `d`; see that
definition for the relation with the book's tight Gaussian random elements. -/
def IsGaussianDominatedBy {T : Type} (d : T → T → ℝ) : Prop :=
  ∃ (σ : PseudoMetricSpace T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (G : T → Ω → ℝ),
    IsGaussianProcess G P ∧ (∀ t, ∫ ω, G t ω ∂P = 0) ∧
    (∀ s t, σ.dist s t = √(variance (fun ω => G s ω - G t ω) P)) ∧
    (∀ s t, d s t ≤ σ.dist s t) ∧
    (∃ D : Set T, D.Countable ∧ ∀ᵐ ω ∂P, ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (@nhds T σ.toUniformSpace.toTopologicalSpace t) ∧
      Tendsto (fun n => G (u n) ω) atTop (𝓝 (G t ω))) ∧
    (∀ᵐ ω ∂P, @UniformContinuous T ℝ σ.toUniformSpace _ (fun t => G t ω) ∧
      BddAbove (range fun t => |G t ω|))

theorem isGaussianDominated_iff_isGaussianDominatedBy {T : Type} [PseudoMetricSpace T] :
    IsGaussianDominated T ↔ IsGaussianDominatedBy (dist : T → T → ℝ) := Iff.rfl

/-- **Admissible partitions with small cells from a Gaussian-dominated function** (the step of
the proof of Theorem 2.11.11, p. 307, that passes through Proposition 2.2.21): if `d` is
Gaussian-dominated, there are nested partitions of `T`, the `j`th with at most `e^{2ʲ} − 1`
sets, and numbers `Δ_j(t) ≥ 0`, constant on the cells, with `d(s, t) ≤ Δ_j(t)` for `s, t` in
the same cell of level `j` and `sup_t ∑_{i ≥ j₀} Δᵢ(t) 2^{i/2} → 0` as `j₀ → ∞` (finite partial
sums). Proposition 2.2.21 enters as the explicit hypothesis `hcrit`. -/
theorem exists_cellTail_of_isGaussianDominatedBy (hcrit : GaussianContinuityMajorizingCriterion)
    {T : Type} [Nonempty T] {d : T → T → ℝ} (hd : IsGaussianDominatedBy d) :
    ∃ c : ℕ → T → ℕ, (∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t) ∧
      (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) ∧
      ∃ Δ : ℕ → T → ℝ, (∀ j t, 0 ≤ Δ j t) ∧ (∀ j s t, c j s = c j t → Δ j s = Δ j t) ∧
        (∀ j s t, c j s = c j t → d s t ≤ Δ j t) ∧
        ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) ≤ η := by
  obtain ⟨σ, Ω, _, P₀, _, G, hGP, hmean, hsd, hdom, hsep, hcont⟩ := hd
  let _ : PseudoMetricSpace T := σ
  let _ : MeasurableSpace T := borel T
  have _ : BorelSpace T := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := (hcrit T Ω P₀ G hGP hmean hsd hsep).1 hcont
  obtain ⟨c, hcn, hcc, htailE⟩ := exists_admissible_tail_of_majorizing (μ : Measure T) hμ
  obtain ⟨R, hR⟩ := exists_dist_le_of_majorizing (μ : Measure T) hμ
  set Δ : ℕ → T → ℝ := fun j t => (Metric.ediam {s | c j s = c j t}).toReal with hΔdef
  have hfin : ∀ j t, Metric.ediam {s | c j s = c j t} ≠ ⊤ := by
    intro j t
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) (Metric.ediam_le fun x _ y _ => ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hR x y)
  have hdist : ∀ j s t, c j s = c j t → dist s t ≤ Δ j t := by
    intro j s t h
    have h1 : edist s t ≤ Metric.ediam {s' | c j s' = c j t} :=
      Metric.edist_le_ediam_of_mem h rfl
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin j t)).1 h1
  refine ⟨c, hcn, hcc, Δ, fun j t => ENNReal.toReal_nonneg, fun j s t h => by simp only [hΔdef, h],
    fun j s t h => (hdom s t).trans (hdist j s t h), fun η hη => ?_⟩
  obtain ⟨j₀, hj₀⟩ := htailE (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  refine ⟨j₀, fun t q => ?_⟩
  have hterm : ∀ i, Δ i t * √(2 ^ i) = (Metric.ediam {s | c i s = c i t} *
      ENNReal.ofReal (2 ^ ((i : ℝ) / 2))).toReal := by
    intro i
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), two_rpow_half,
      sqrt_two_pow_eq_pow_sqrt]
  rcases le_or_gt q j₀ with hq | hq
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact hη.le
  have hre : ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) =
      ∑ k ∈ Finset.range (q - j₀), Δ (j₀ + k) t * √(2 ^ (j₀ + k)) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  rw [hre]
  simp only [hterm]
  rw [← ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (hfin _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_le_of_le_ofReal hη.le (le_trans ?_ (hj₀ t))
  exact ENNReal.sum_le_tsum (f := fun k => Metric.ediam {s | c (j₀ + k) s = c (j₀ + k) t} *
    ENNReal.ofReal (2 ^ (((j₀ + k : ℕ) : ℝ) / 2))) _

end Dominated

/-! ### Common refinement of two admissible sequences -/

section Glue

variable {T : Type*}

/-- A labeling with at most `e − 1 < 2` values at level `0` is constant at level `0`. -/
theorem label_zero_eq_of_encard_le {c : ℕ → T → ℕ}
    (hcard : ((range (c 0)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ 0) - 1)) (s t : T) :
    c 0 s = c 0 t := by
  by_contra h
  have hsub : ({c 0 s, c 0 t} : Set ℕ) ⊆ range (c 0) := by
    rintro _ (rfl | rfl) <;> exact mem_range_self _
  have h3 := Set.encard_le_encard hsub
  rw [Set.encard_pair h] at h3
  have h4 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ 0) - 1) :=
    le_trans (by exact_mod_cast h3) hcard
  have he := Real.exp_one_lt_d9
  have h5 : ENNReal.ofReal (Real.exp (2 ^ 0) - 1) < 2 := by
    rw [pow_zero, ← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 (by linarith)
  exact absurd (h4.trans_lt h5) (lt_irrefl _)

/-- A constant labeling is admissible at every level. -/
theorem encard_range_const_le (j : ℕ) :
    ((range fun _ : T => (0 : ℕ)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
  have h1 : (range fun _ : T => (0 : ℕ)).encard ≤ 1 :=
    (Set.encard_le_encard (Set.range_const_subset)).trans (by rw [Set.encard_singleton])
  have h2 : (1 : ℝ) ≤ Real.exp (2 ^ j) - 1 := by
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have := Real.add_one_le_exp ((2 : ℝ) ^ j)
    linarith
  calc ((range fun _ : T => (0 : ℕ)).encard : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
    _ = ENNReal.ofReal 1 := by simp
    _ ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1) := ENNReal.ofReal_le_ofReal h2

/-- `√(2ⁱ) ≤ 2 √(2^{i−k})` for `k ≤ 2`. -/
theorem sqrt_two_pow_le_two_mul_sqrt_two_pow_sub {i k : ℕ} (hk : k ≤ 2) :
    √((2 : ℝ) ^ i) ≤ 2 * √(2 ^ (i - k)) := by
  rcases le_or_gt k i with hki | hki
  · have h : (2 : ℝ) ^ i ≤ 4 * 2 ^ (i - k) := by
      have : (2 : ℝ) ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_cancel' hki]
      rw [this]
      have : (2 : ℝ) ^ k ≤ 4 := by
        calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
          _ = 4 := by norm_num
      gcongr
    calc √((2 : ℝ) ^ i) ≤ √(4 * 2 ^ (i - k)) := Real.sqrt_le_sqrt h
      _ = 2 * √(2 ^ (i - k)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  · have h : (2 : ℝ) ^ i ≤ 4 := by
      calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    rw [show i - k = 0 by omega, pow_zero, Real.sqrt_one, mul_one]
    calc √((2 : ℝ) ^ i) ≤ √4 := Real.sqrt_le_sqrt h
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Reindexing a nonnegative sum by `i ↦ i − k`. -/
theorem sum_Ico_comp_sub_le {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {k j₀ j₁ : ℕ} (h : j₁ + k ≤ j₀)
    (q : ℕ) : ∑ i ∈ Finset.Ico j₀ q, g (i - k) ≤ ∑ i ∈ Finset.Ico j₁ q, g i := by
  classical
  rw [← Finset.sum_image (g := fun i => i - k) (f := g) fun i hi i' hi' hii' => by
    simp only [Finset.coe_Ico, mem_Ico] at hi hi'
    simp only at hii'
    omega]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hg i
  simp only [Finset.mem_image, Finset.mem_Ico] at hi ⊢
  obtain ⟨i', ⟨h1, h2⟩, rfl⟩ := hi
  omega

/-- **Common refinement of two admissible sequences with small cells** (used for the
semimetric `(e_P² + ρ̄²)^{1/2}` in the proof of Corollary 2.11.12, p. 303). Given admissible
nested partitions `c₁`, `c₂` of `T` with cell bounds `Δ₁`, `Δ₂` for `d₁`, `d₂` and vanishing
chaining sums, the partitions `c_j = c₁_{j−1} ∧ c₂_{j−2}` are admissible and nested, and
`Δ_j = Δ₁_{j−1} + Δ₂_{j−2}` bounds both `d₁` and `d₂` on their cells with vanishing chaining
sums. -/
theorem exists_cellTail_glue {d₁ d₂ : T → T → ℝ} {c₁ c₂ : ℕ → T → ℕ}
    (hn₁ : ∀ j s t, c₁ (j + 1) s = c₁ (j + 1) t → c₁ j s = c₁ j t)
    (hc₁ : ∀ j, ((range (c₁ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {Δ₁ : ℕ → T → ℝ} (h0₁ : ∀ j t, 0 ≤ Δ₁ j t) (hk₁ : ∀ j s t, c₁ j s = c₁ j t → Δ₁ j s = Δ₁ j t)
    (hd₁ : ∀ j s t, c₁ j s = c₁ j t → d₁ s t ≤ Δ₁ j t)
    (ht₁ : ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ₁ i t * √(2 ^ i) ≤ η)
    (hn₂ : ∀ j s t, c₂ (j + 1) s = c₂ (j + 1) t → c₂ j s = c₂ j t)
    (hc₂ : ∀ j, ((range (c₂ j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    {Δ₂ : ℕ → T → ℝ} (h0₂ : ∀ j t, 0 ≤ Δ₂ j t) (hk₂ : ∀ j s t, c₂ j s = c₂ j t → Δ₂ j s = Δ₂ j t)
    (hd₂ : ∀ j s t, c₂ j s = c₂ j t → d₂ s t ≤ Δ₂ j t)
    (ht₂ : ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ₂ i t * √(2 ^ i) ≤ η) :
    ∃ c : ℕ → T → ℕ, (∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t) ∧
      (∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1)) ∧
      ∃ Δ : ℕ → T → ℝ, (∀ j t, 0 ≤ Δ j t) ∧ (∀ j s t, c j s = c j t → Δ j s = Δ j t) ∧
        (∀ j s t, c j s = c j t → d₁ s t ≤ Δ j t) ∧ (∀ j s t, c j s = c j t → d₂ s t ≤ Δ j t) ∧
        ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) ≤ η := by
  let cc : ℕ → ℕ → T → ℕ := fun k => match k with
    | 0 => c₁
    | 1 => c₂
    | _ + 2 => fun _ _ => 0
  have hcc : ∀ k j s t, cc k (j + 1) s = cc k (j + 1) t → cc k j s = cc k j t := by
    intro k
    match k with
    | 0 => exact hn₁
    | 1 => exact hn₂
    | _ + 2 => exact fun _ _ _ _ => rfl
  have hccard : ∀ k j, ((range (cc k j)).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
    intro k
    match k with
    | 0 => exact hc₁
    | 1 => exact hc₂
    | _ + 2 => exact fun j => encard_range_const_le j
  have hcell₁ : ∀ j s t, glueLabel cc j s = glueLabel cc j t → c₁ (j - 1) s = c₁ (j - 1) t := by
    intro j s t h
    rcases j with _ | j
    · exact label_zero_eq_of_encard_le (hc₁ 0) s t
    · have := (glueLabel_eq_iff.1 h) ⟨0, by omega⟩
      simpa [cc] using this
  have hcell₂ : ∀ j s t, glueLabel cc j s = glueLabel cc j t → c₂ (j - 2) s = c₂ (j - 2) t := by
    intro j s t h
    rcases lt_or_ge j 2 with hj | hj
    · rw [show j - 2 = 0 by omega]
      exact label_zero_eq_of_encard_le (hc₂ 0) s t
    · have := (glueLabel_eq_iff.1 h) ⟨1, by omega⟩
      have hidx : j - 1 - 1 = j - 2 := by omega
      simpa [cc, hidx] using this
  refine ⟨glueLabel cc, glueLabel_nested hcc, glueLabel_card_le hccard,
    fun j t => Δ₁ (j - 1) t + Δ₂ (j - 2) t, fun j t => add_nonneg (h0₁ _ t) (h0₂ _ t),
    fun j s t h => by
      simp only
      rw [hk₁ _ s t (hcell₁ j s t h), hk₂ _ s t (hcell₂ j s t h)],
    fun j s t h => (hd₁ _ s t (hcell₁ j s t h)).trans (le_add_of_nonneg_right (h0₂ _ t)),
    fun j s t h => (hd₂ _ s t (hcell₂ j s t h)).trans (le_add_of_nonneg_left (h0₁ _ t)),
    fun η hη => ?_⟩
  obtain ⟨j₁, hj₁⟩ := ht₁ (η / 4) (by positivity)
  obtain ⟨j₂, hj₂⟩ := ht₂ (η / 4) (by positivity)
  refine ⟨j₁ + j₂ + 2, fun t q => ?_⟩
  have hs : ∀ i, 0 ≤ √((2 : ℝ) ^ i) := fun i => Real.sqrt_nonneg _
  have h1 : ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₁ (i - 1) t * √(2 ^ i) ≤ 2 * (η / 4) := by
    calc ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₁ (i - 1) t * √(2 ^ i)
        ≤ ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, 2 * (Δ₁ (i - 1) t * √(2 ^ (i - 1))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := sqrt_two_pow_le_two_mul_sqrt_two_pow_sub (i := i) (k := 1) (by norm_num)
          have := h0₁ (i - 1) t
          nlinarith
      _ = 2 * ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₁ (i - 1) t * √(2 ^ (i - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i ∈ Finset.Ico j₁ q, Δ₁ i t * √(2 ^ i) := by
          gcongr
          exact sum_Ico_comp_sub_le (g := fun i => Δ₁ i t * √(2 ^ i))
            (fun i => mul_nonneg (h0₁ i t) (hs i)) (by omega) q
      _ ≤ 2 * (η / 4) := by gcongr; exact hj₁ t q
  have h2 : ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₂ (i - 2) t * √(2 ^ i) ≤ 2 * (η / 4) := by
    calc ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₂ (i - 2) t * √(2 ^ i)
        ≤ ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, 2 * (Δ₂ (i - 2) t * √(2 ^ (i - 2))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := sqrt_two_pow_le_two_mul_sqrt_two_pow_sub (i := i) (k := 2) le_rfl
          have := h0₂ (i - 2) t
          nlinarith
      _ = 2 * ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₂ (i - 2) t * √(2 ^ (i - 2)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑ i ∈ Finset.Ico j₂ q, Δ₂ i t * √(2 ^ i) := by
          gcongr
          exact sum_Ico_comp_sub_le (g := fun i => Δ₂ i t * √(2 ^ i))
            (fun i => mul_nonneg (h0₂ i t) (hs i)) (by omega) q
      _ ≤ 2 * (η / 4) := by gcongr; exact hj₂ t q
  calc ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, (Δ₁ (i - 1) t + Δ₂ (i - 2) t) * √(2 ^ i)
      = ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₁ (i - 1) t * √(2 ^ i) +
          ∑ i ∈ Finset.Ico (j₁ + j₂ + 2) q, Δ₂ (i - 2) t * √(2 ^ i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
    _ ≤ 2 * (η / 4) + 2 * (η / 4) := add_le_add h1 h2
    _ = η := by ring

end Glue

/-! ### Theorem 2.11.11 for partitions with small cells -/

section CellTail

variable {T : Type*} {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒳 n)} [∀ n i, IsProbabilityMeasure (P n i)]
  {Z : ∀ n, Fin (m n) → 𝒳 n → T → ℝ} {X : ∀ n, (Fin (m n) → 𝒳 n) → LInf T}

/-- **Theorem 2.11.11, partition condition, for partitions with small cells** (van der Vaart
and Wellner (2023), p. 303; proof pp. 307–310). Let `Z_{ni}` be independent processes with
measurable coordinates and `Xₙ = ∑ᵢ (Z_{ni} − E Z_{ni})`, with measurable envelopes satisfying the
Lindeberg condition. Let `c` be nested partitions of `T`, the `j`th with at most `e^{2ʲ} − 1` sets,
and `Δ_j(t) ≥ 0` constant on the cells with `sup_t ∑_{i ≥ j₀} Δᵢ(t) 2^{i/2} → 0`. Assume that
for every `n`, on every cell of level `j` around `t`,
* (`L₂`) `∑ᵢ E (Z_{ni}(s) − Z_{ni}(t))² ≤ Δ_j(t)²`, and
* (weak `L₂`) for every `ε > Δ_j(t)` there is a measurable majorant `D_{ni}` of
  `sup_s |Z_{ni}(s) − Z_{ni}(t)|` over the cell with `sup_{x>0} x² ∑ᵢ P(D_{ni} > x) ≤ ε²`.
Then `Xₙ` satisfies the partition condition (1.5.5) of Theorem 1.5.6. This is the form of the
theorem in which the `L₂` and the weak-`L₂` conditions may come from different semimetrics, as
in the proof of Corollary 2.11.12. -/
theorem partitionCondition_of_cellTail
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (F : ∀ n, Fin (m n) → 𝒳 n → ℝ) (hFm : ∀ n i, Measurable (F n i))
    (hFi : ∀ᶠ n in atTop, ∀ i, Integrable (F n i) (P n i))
    (hZF : ∀ n i y t, |Z n i y t| ≤ F n i y)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n => ∑ i, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (F n i y)) ∂P n i) atTop (𝓝 0))
    (c : ℕ → T → ℕ) (hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t)
    (hcard : ∀ j, ((range (c j)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (2 ^ j) - 1))
    (Δ : ℕ → T → ℝ) (hΔ0 : ∀ j t, 0 ≤ Δ j t) (hΔc : ∀ j s t, c j s = c j t → Δ j s = Δ j t)
    (htail : ∀ η : ℝ, 0 < η → ∃ j₀, ∀ t q, ∑ i ∈ Finset.Ico j₀ q, Δ i t * √(2 ^ i) ≤ η)
    (hL2 : ∀ n j s t, c j s = c j t →
      ∑ i, ∫⁻ y, ‖Z n i y s - Z n i y t‖ₑ ^ 2 ∂P n i ≤ ENNReal.ofReal (Δ j t ^ 2))
    (hweak : ∀ n j t (ε : ℝ), Δ j t < ε → ∃ D : Fin (m n) → 𝒳 n → ℝ,
      (∀ i, Measurable (D i)) ∧ (∀ i y s, c j s = c j t → |Z n i y s - Z n i y t| ≤ D i y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P n i {y | x < D i y} ≤
        ENNReal.ofReal (ε ^ 2)) :
    PartitionCondition (fun n => Measure.pi (P n)) X atTop := by
  set r : ℕ → T → ℝ := fun j t => 2 * (Δ j t + (1 / 2) ^ j) with hrdef
  have hr : ∀ j t, 0 < r j t := fun j t => by
    have := hΔ0 j t
    simp only [hrdef]
    positivity
  have hrc : ∀ j s t, c j s = c j t → r j s = r j t := by
    intro j s t h
    simp only [hrdef, hΔc j s t h]
  refine partitionCondition_of_weakBracket hZm hX F hFm hFi hZF hLind c hnest hcard r hr hrc
    (tail_radii_of_tail hΔ0 htail) (fun n j s t h => ?_) (fun n j t => ?_)
  · refine (hL2 n j s t h).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := hΔ0 j t
    have h3 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    simp only [hrdef]
    nlinarith
  · have h3 : (0 : ℝ) < (1 / 2) ^ j := by positivity
    have h1 := hΔ0 j t
    obtain ⟨D, hDm, hDo, hDw⟩ := hweak n j t (Δ j t + (1 / 2) ^ j) (by linarith)
    refine ⟨D, hDm, hDo, fun x hx => (hDw x hx).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    simp only [hrdef]
    nlinarith

end CellTail

/-! ### The Lindeberg condition from a weak second moment -/

section Lindeberg

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

theorem indicator_div_eq_indicator_indicator_div {η a s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    {x : ℝ | η < x}.indicator id (a / s) =
      {x : ℝ | η < x}.indicator id ({x : ℝ | η * s < x}.indicator id a / s) := by
  by_cases ha : η * s < a
  · have : η < a / s := by rw [lt_div_iff₀ hs]; exact ha
    simp [ha, this]
  · have : ¬ η < a / s := by rw [lt_div_iff₀ hs]; exact ha
    simp [ha, this, hη.not_gt]

/-- **The Lindeberg condition from a weak second moment** (the first display of
Theorem 2.11.11, p. 303, for `Z_{ni} = f(Xᵢ)/√n` with envelope `G/√n`, as used in the proof of
Corollary 2.11.12): if `x² P(G > x) → 0` then `√n E G 1{G > η√n} → 0` for every `η > 0`. -/
theorem tendsto_lindeberg_of_hasWeakSecondMoment {G : 𝒳 → ℝ} (hGm : Measurable G)
    (hGw : HasWeakSecondMoment P G) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => ∑ _i : Fin n, ∫⁻ y,
      ENNReal.ofReal ({x : ℝ | η < x}.indicator id (G y / √n)) ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr' : 0 < r := ENNReal.ofReal_pos.1 hr
  set δ : ℝ := r * η / 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hGw.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  obtain ⟨N, hN⟩ := exists_nat_gt (((Y : ℝ) / η) ^ 2)
  refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hYn : (Y : ℝ) ≤ η * √n := by
    have h1 : (Y : ℝ) / η < √n := (Real.lt_sqrt (by positivity)).2
      (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
    rw [div_lt_iff₀ hη] at h1
    linarith
  set D : Fin n → 𝒳 → ℝ := fun _ y => {x : ℝ | η * √n < x}.indicator id (G y) / √n with hDdef
  have hDm : ∀ i, Measurable (D i) := fun i =>
    ((measurable_id.indicator measurableSet_Ioi).comp hGm).div_const _
  have hweak : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * ∑ i, P {y | x < D i y} ≤
      ENNReal.ofReal (√δ ^ 2) := by
    intro x hx
    set M := max x η with hM
    have hMx : x ≤ M := le_max_left _ _
    have hMη : η ≤ M := le_max_right _ _
    have hsub : ∀ i, {y | x < D i y} ⊆ {y | M * √n < G y} := by
      intro i y hy
      simp only [hDdef, mem_ofPred_eq] at hy ⊢
      by_cases hG : η * √n < G y
      · rw [Set.indicator_of_mem (show G y ∈ {x : ℝ | η * √n < x} from hG), id,
          lt_div_iff₀ hsn] at hy
        rcases le_total x η with h | h
        · rw [hM, max_eq_right h]; exact hG
        · rw [hM, max_eq_left h]; exact hy
      · rw [Set.indicator_of_notMem (show G y ∉ {x : ℝ | η * √n < x} from hG), zero_div] at hy
        exact absurd hy (not_lt.2 hx.le)
    have hMn : 0 ≤ M * √n := by positivity
    set y : ℝ≥0 := (M * √n).toNNReal with hy
    have hyR : (y : ℝ) = M * √n := Real.coe_toNNReal _ hMn
    have hYM : Y ≤ y := by
      rw [← NNReal.coe_le_coe, hyR]
      exact hYn.trans (by gcongr)
    have h1 := hY y hYM
    have hcoe : (y : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((M * √n) ^ 2) := by
      rw [ENNReal.ofReal_pow hMn]
      rfl
    rw [hcoe, hyR] at h1
    calc ENNReal.ofReal (x ^ 2) * ∑ i, P {y | x < D i y}
        ≤ ENNReal.ofReal (x ^ 2) * ∑ _i : Fin n, P {y | M * √n < G y} := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => measure_mono (hsub i)) bot_le
      _ = ENNReal.ofReal (x ^ 2 * n) * P {y | M * √n < G y} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((M * √n) ^ 2) * P {y | M * √n < G y} := by
          gcongr
          rw [mul_pow, Real.sq_sqrt hn0.le]
          gcongr
      _ ≤ ENNReal.ofReal δ := h1
      _ = ENNReal.ofReal (√δ ^ 2) := by rw [Real.sq_sqrt hδ.le]
  have hsum := sum_lintegral_indicator_le_of_weakL2 Finset.univ (fun _ => P) D hDm hη hweak
  calc ∑ _i : Fin n, ∫⁻ y, ENNReal.ofReal ({x : ℝ | η < x}.indicator id (G y / √n)) ∂P
      = ∑ i : Fin n, ∫⁻ y, ENNReal.ofReal ({x : ℝ | η < x}.indicator id (D i y)) ∂P := by
        refine Finset.sum_congr rfl fun i _ => lintegral_congr fun y => ?_
        rw [indicator_div_eq_indicator_indicator_div hη hsn]
    _ ≤ ENNReal.ofReal (2 * √δ ^ 2 / η) := hsum
    _ = ENNReal.ofReal r := by
        rw [Real.sq_sqrt hδ.le, hδdef]
        congr 1
        field_simp
    _ ≤ ε := hrε.le

end Lindeberg

/-! ### Corollary 2.11.12 -/

section Corollary

variable {𝒳 : Type} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- `∑_{i < n} ∫ |(f − g)/√n|² dP = ‖f − g‖²_{P,2}` for `n ≥ 1`, in the form of an upper bound
valid for every `n`. -/
theorem sum_lintegral_enorm_div_sqrt_sq_le {f g : 𝒳 → ℝ} (hfg : AEStronglyMeasurable (f - g) P)
    (n : ℕ) {a : ℝ} (ha : (eLpNorm (f - g) 2 P).toReal ≤ a) (hfin : eLpNorm (f - g) 2 P ≠ ⊤) :
    ∑ _i : Fin n, ∫⁻ y, ‖f y / √n - g y / √n‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (a ^ 2) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ y, ‖f y / √n - g y / √n‖ₑ ^ 2 =
      ENNReal.ofReal (1 / n) * ENNReal.ofReal ((f y - g y) ^ 2) := by
    intro y
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_mul (by positivity), ← sub_div, div_pow, Real.sq_sqrt hn0.le]
    congr 1
    ring
  have hL2 : ∫⁻ y, ENNReal.ofReal ((f y - g y) ^ 2) ∂P = eLpNorm (f - g) 2 P ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfg,
      ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le,
    mul_one_div_cancel hn0.ne', ENNReal.ofReal_one, one_mul, hL2]
  have h1 : eLpNorm (f - g) 2 P ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ha
  have ha0 : 0 ≤ a := le_trans ENNReal.toReal_nonneg ha
  calc eLpNorm (f - g) 2 P ^ (2 : ℝ) ≤ ENNReal.ofReal a ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal (a ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha0 (by norm_num)]
        norm_num

/-- **Corollary 2.11.12** (van der Vaart and Wellner (2023), p. 303). Let `𝓕` be a class of
measurable functions in `L₂(P)` with a measurable envelope `G ≥ |f|` that has a weak second
moment, `x² P(G > x) → 0`. Assume that the `L₂(P)` semimetric `e_P` on `𝓕` is Gaussian-dominated
(`he`; this replaces the book's hypothesis that `𝓕` is pre-Gaussian, from which the book
derives it; the corollary from pre-Gaussianity is `isDonsker_of_isPreGaussian`), and
that there is
a Gaussian-dominated `ρ` on `𝓕` such that for every `ρ`-ball `{f : ρ(f, t) < r}` and every
`ε > r` there is a measurable majorant `D` of `sup_{f, g} |f − g|` over the ball with
`sup_{x>0} x² P(D > x) ≤ ε²` (`hball`). Then `𝓕` is `P`-Donsker. Proposition 2.2.21 enters as the
explicit hypothesis `hcrit`. -/
theorem isDonsker_of_gaussianDominated (hcrit : GaussianContinuityMajorizingCriterion)
    {𝓕 : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ 𝓕, Measurable f) (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    {G : 𝒳 → ℝ} (hGm : Measurable G) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hGw : HasWeakSecondMoment P G)
    (he : IsGaussianDominatedBy fun f g : 𝓕 =>
      (eLpNorm ((f : 𝒳 → ℝ) - (g : 𝒳 → ℝ)) 2 P).toReal)
    (ρ : 𝓕 → 𝓕 → ℝ) (hρ : IsGaussianDominatedBy ρ)
    (hball : ∀ (t : 𝓕) (r ε : ℝ), 0 < r → r < ε → ∃ D : 𝒳 → ℝ, Measurable D ∧
      (∀ y (f g : 𝓕), ρ f t < r → ρ g t < r → |(f : 𝒳 → ℝ) y - (g : 𝒳 → ℝ) y| ≤ D y) ∧
      ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ 2) * P {y | x < D y} ≤ ENNReal.ofReal (ε ^ 2)) :
    IsDonsker P 𝓕 := by
  classical
  rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
  · exact isDonsker_of_isEmpty
  obtain ⟨f₀, hf₀⟩ := h𝓕.some
  have hG0 : ∀ z, 0 ≤ G z := fun z => (abs_nonneg _).trans (hG f₀ hf₀ z)
  have hGi : Integrable G P := integrable_of_hasWeakSecondMoment hGm hG0 hGw
  have hB := isPointwiseCentredBounded_of_envelope hGi hG
  -- admissible partitions for `e_P` and for `ρ`, refined jointly
  obtain ⟨c₁, hn₁, hc₁, Δ₁, h0₁, hk₁, hd₁, ht₁⟩ := exists_cellTail_of_isGaussianDominatedBy hcrit he
  obtain ⟨c₂, hn₂, hc₂, Δ₂, h0₂, hk₂, hd₂, ht₂⟩ := exists_cellTail_of_isGaussianDominatedBy hcrit hρ
  obtain ⟨c, hn, hc, Δ, h0, hk, hde, hdρ, ht⟩ :=
    exists_cellTail_glue hn₁ hc₁ h0₁ hk₁ hd₁ ht₁ hn₂ hc₂ h0₂ hk₂ hd₂ ht₂
  -- the partition condition for `𝔾ₙ` on `(𝒳ⁿ, Pⁿ)`
  have hpart : PartitionCondition (fun n => Measure.pi fun _ : Fin n => P)
      (fun n (x : Fin n → 𝒳) => empProcLInfOf P hB x) atTop := by
    refine partitionCondition_of_cellTail (T := 𝓕) (𝒳 := fun _ => 𝒳) (m := fun n => n)
      (P := fun n _ => P) (Z := fun n _ y f => (f : 𝒳 → ℝ) y / √n)
      (fun n i f => (hFm f f.2).div_const _) (fun n x f => ?_) (fun n _ y => G y / √n)
      (fun n i => hGm.div_const _) (Eventually.of_forall fun n i => hGi.div_const _)
      (fun n i y f => ?_) (fun η hη => tendsto_lindeberg_of_hasWeakSecondMoment hGm hGw hη)
      c hn hc Δ h0 hk ht (fun n j s t h => ?_) (fun n j t ε hε => ?_)
    · rw [empProcLInfOf_apply, empProc]
      simp_rw [integral_div, ← sub_div, ← Finset.sum_div]
      rw [div_eq_inv_mul]
    · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (hG f f.2 y) (Real.sqrt_nonneg _)
    · exact sum_lintegral_enorm_div_sqrt_sq_le
        (((hFm s s.2).sub (hFm t t.2)).aestronglyMeasurable) n (hde j s t h)
        (((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top)
    · have hΔ := h0 j t
      obtain ⟨D, hDm, hDo, hDw⟩ := hball t ((Δ j t + ε) / 2) ε (by linarith) (by linarith)
      refine ⟨fun _ y => D y / √n, fun _ => hDm.div_const _, fun i y s hs => ?_, fun x hx => ?_⟩
      · have h1 : ρ s t < (Δ j t + ε) / 2 := by linarith [hdρ j s t hs]
        have h2 : ρ t t < (Δ j t + ε) / 2 := by linarith [hdρ j t t rfl]
        simp only
        rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_div_of_nonneg_right (hDo y s t h1 h2) (Real.sqrt_nonneg _)
      · rcases Nat.eq_zero_or_pos n with hn0 | hn0
        · subst hn0
          simp
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0'
        have hset : {y | x < D y / √n} = {y | x * √n < D y} := by
          ext y
          simp only [mem_ofPred_eq]
          rw [lt_div_iff₀ hsn]
        simp only [hset]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        have h3 := hDw (x * √n) (by positivity)
        rwa [mul_pow, Real.sq_sqrt hn0'.le] at h3
  -- transfer to the canonical space
  have hpart' : PartitionCondition (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω)) atTop := by
    intro ε η hε hη
    obtain ⟨k, Pt, hcov, hlim⟩ := hpart ε η hε hη
    refine ⟨k, Pt, hcov, lt_of_le_of_lt (limsup_le_limsup (Eventually.of_forall fun n => ?_))
      hlim⟩
    have hmap := map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P)
      (map_canonSample P) n
    calc canonLaw P {ω | OscEvent Pt ε (empProcLInfOf P hB (fun i : Fin n => canonSample i ω))}
        = canonLaw P ((fun ω (i : Fin n) => canonSample i ω) ⁻¹'
            {x | OscEvent Pt ε (empProcLInfOf P hB x)}) := rfl
      _ ≤ (canonLaw P).map (fun ω (i : Fin n) => canonSample i ω)
            {x | OscEvent Pt ε (empProcLInfOf P hB x)} :=
          Measure.le_map_apply (measurable_pi_iff.2 fun (i : Fin n) =>
            measurable_canonSample (i : ℕ)).aemeasurable _
      _ = Measure.pi (fun _ : Fin n => P) {x | OscEvent Pt ε (empProcLInfOf P hB x)} := by
          rw [hmap]
  have hcoord : ∀ t : 𝓕, AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω) t) atTop := by
    intro t
    have := asymptoticallyTight_empProc (μ := canonLaw P) (X := canonSample)
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
      (hFm t t.2) (memLp_comp_canonSample (hFm t t.2) (hf2 t t.2))
    rw [map_canonSample] at this
    exact this
  obtain ⟨ν, hν, htight, hw, -⟩ := exists_weakConv_of_asymptoticallyTight
    (Ω := fun _ : ℕ => ℕ → 𝒳) (μ := fun _ => canonLaw P) (T := 𝓕)
    (X := fun n ω => empProcLInfOf P hB (fun i : Fin n => canonSample i ω))
    (fun k φ => multivariateGaussian 0
      (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : 𝒳 → ℝ)))
    (asymptoticallyTight_of_partition hcoord hpart')
    fun k φ => weakConv_coordVec_empProcLInfOf hB hFm hf2 φ
  exact ⟨hB, ν, hν, htight, hw⟩

end Corollary

/-! ### Non-vacuity -/

section Examples

/-- Any function `d ≤ 0` is Gaussian-dominated, through the zero process (whose standard
deviation semimetric is `0`). -/
theorem isGaussianDominatedBy_of_nonpos {T : Type} {d : T → T → ℝ} (hd : ∀ s t, d s t ≤ 0) :
    IsGaussianDominatedBy d := by
  let σ : PseudoMetricSpace T := PseudoMetricSpace.induced (fun _ : T => (0 : ℝ)) inferInstance
  have hσ : ∀ s t, σ.dist s t = 0 := fun s t => dist_self (0 : ℝ)
  refine ⟨σ, Unit, inferInstance, Measure.dirac (), inferInstance, fun _ _ => 0, ?_,
    fun t => by simp, fun s t => ?_, fun s t => (hd s t).trans (hσ s t).ge, ?_, ?_⟩
  · refine ⟨fun I => ⟨aemeasurable_const, ?_⟩⟩
    rw [show (fun _ : Unit => I.restrict fun _ => (0 : ℝ)) = fun _ => 0 from rfl,
      Measure.map_const, measure_univ, one_smul]
    infer_instance
  · rw [hσ]
    simp
  · rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
    · exact ⟨∅, countable_empty, ae_of_all _ fun ω t => isEmptyElim t⟩
    refine ⟨{t₀}, countable_singleton t₀, ae_of_all _ fun ω t => ⟨fun _ => t₀, fun _ => rfl,
      ?_, tendsto_const_nhds⟩⟩
    exact (@Metric.tendsto_atTop _ _ σ _ _ _ _).2 fun ε hε => ⟨0, fun n _ => by
      rw [hσ]; exact hε⟩
  · exact ae_of_all _ fun ω => ⟨@uniformContinuous_const T ℝ σ.toUniformSpace _ 0,
      ⟨0, by rintro _ ⟨t, rfl⟩; simp⟩⟩

/-- **Non-vacuity of Corollary 2.11.12** (`isDonsker_of_gaussianDominated`): all hypotheses hold
for the one-element class `{1_{true}}` under the uniform law on `Bool`, with `ρ = 0` and the zero
Gaussian process. Proposition 2.2.21 is taken as a hypothesis, as in the corollary. -/
theorem isDonsker_of_gaussianDominated_singleton_example
    (hcrit : GaussianContinuityMajorizingCriterion) :
    IsDonsker boolLaw ({fun b : Bool => if b then (1 : ℝ) else 0} : Set (Bool → ℝ)) := by
  set f : Bool → ℝ := fun b => if b then (1 : ℝ) else 0 with hfdef
  have hf01 : ∀ b, 0 ≤ f b ∧ f b ≤ 1 := fun b => by cases b <;> simp [hfdef]
  have heq : ∀ g ∈ ({f} : Set (Bool → ℝ)), g = f := fun g hg => hg
  refine isDonsker_of_gaussianDominated hcrit (G := f)
    (fun g hg => by rw [heq g hg]; exact measurable_of_finite _)
    (fun g hg => by
      rw [heq g hg]
      exact MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
        (ae_of_all _ fun b => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf01 b).1]; exact (hf01 b).2))
    (measurable_of_finite _) (fun g hg z => by rw [heq g hg, abs_of_nonneg (hf01 z).1])
    ?_ (isGaussianDominatedBy_of_nonpos fun s t => ?_) (fun _ _ => 0)
    (isGaussianDominatedBy_of_nonpos fun _ _ => le_rfl) (fun t r ε hr hrε => ?_)
  · -- the weak second moment of a bounded envelope
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with x hx
    have : {z | (x : ℝ) < f z} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hf01 z).2.trans (by exact_mod_cast hx)
    rw [this, measure_empty, mul_zero]
  · rw [heq s s.2, heq t t.2, sub_self, eLpNorm_zero, ENNReal.toReal_zero]
  · refine ⟨fun _ => 0, measurable_const, fun y g h _ _ => ?_, fun x hx => ?_⟩
    · rw [heq g g.2, heq h h.2, sub_self, abs_zero]
    · have : {y : Bool | x < (fun _ => (0 : ℝ)) y} = ∅ := by
        ext y; simp [hx.le.not_gt]
      rw [this, measure_empty, mul_zero]
      exact zero_le

end Examples

end EmpiricalProcess
