/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.RandomEntropySeparable
import EmpiricalProcess.Maximal.UniformEntropySquares
import EmpiricalProcess.Donsker.UniformEntropyPermanence

/-!
# Measurelike processes and weighted empirical processes (Lemma 2.11.6, Examples 2.11.7–2.11.8)

van der Vaart and Wellner (2023), §2.11.1.1 "Measurelike Processes" (pp. 299–301). Independent
processes `Z_{n1}, …, Z_{nmₙ}` indexed by a class `𝓕 = {f_t : t ∈ T}` of measurable functions are
*measurelike* for random measures `μ_{ni}` if `|Z_{ni}(f) − Z_{ni}(g)|² ≤ ∫ (f − g)² dμ_{ni}`
(p. 299). Then the random semimetric `dₙ` of Theorem 2.11.1 is bounded by the `L₂(μₙ)`
semimetric, `μₙ = ∑ᵢ μ_{ni}`, and a uniform entropy condition on `𝓕` yields the random entropy
condition (2.11.2) (Lemma 2.11.6), hence the central limit theorem (Example 2.11.7), in
particular for weighted empirical processes `∑ᵢ c_{ni} (f(X_{ni}) − P_{ni} f)` (Example 2.11.8).

## Main declarations

* `edist_pathVec_le_eLpNorm`, `packingNumber_range_pathVec_le_lpPackingNumber`,
  `coveringIntegral_range_pathVec_le_measureEntropyIntegral`,
  `coveringIntegral_range_pathVec_le_two`: the per-sample comparisons in the proof of
  Lemma 2.11.6 (`dₙ ≤ L₂(μₙ)`, packing numbers, the change of variables `ε = u ‖F‖_{μₙ}`).
* `tendsto_measure_coveringIntegral_of_measurelike`: **Lemma 2.11.6**.
* `exists_weakConv_of_measurelike`: **Example 2.11.7** (with one added Lindeberg condition, see
  below).
* `exists_weakConv_weightedEmpirical`: **Example 2.11.8** (weighted empirical processes).
* `exists_weakConv_weightedEmpirical_example`: non-vacuity of all three.

## Conventions and deviations (the library's own)

* **Entropy integrals.** `measureEntropyIntegral 𝓕 F Q δ = ∫₀^δ ψ₂⁻¹(D(u ‖F‖_{Q,2}, 𝓕, L₂(Q))) du`
  with packing numbers `D` and `ψ₂⁻¹(m) = √(log(1 + m))`; the random entropy integral of
  Theorem 2.11.1 is `coveringIntegral (psiExp 2)` of the range of the path vectors
  `(Z_{ni}(xᵢ, t))ᵢ`, whose Euclidean distances are `dₙ`.
* **Uniform entropy.** The uniform entropy condition (2.11.5) for a set `𝒬` of measures
  containing the `μₙ` is replaced by: `J_Q(δ) → 0` as `δ ↓ 0` uniformly over the measures
  `Q = μₙ(x)` that occur. The book's condition (2.11.5), with the supremum inside the integral,
  implies this one by dominated convergence and `D(ε) ≤ N(ε/2)`,
  `√log(1 + N) ≤ √log 2 + √log N` (this comparison is not formalized); the supremum outside
  the integral makes the hypothesis weaker.
* **Lemma 2.11.6** needs neither independence nor measurability: the laws `Prₙ` on the sample
  spaces are arbitrary measures, and probabilities of possibly non-measurable events are outer
  measures. `∑ᵢ μ_{ni} F² = O*_P(1)` is written for `‖F‖_{μₙ,2} = (μₙ F²)^{1/2}`.
* **Examples 2.11.7–2.11.8.** The index set is any totally bounded semimetric space `(T, ρ)`
  (the book: `𝓕` with the `L₂(P)` semimetric; `P` enters the book's example only through `ρ`).
  "Measurability conditions" are a countable path separant (Example 2.11.7) or pointwise
  separability (Example 2.11.8), as in the library's Theorem 2.11.1
  (`exists_weakConv_of_randomEntropy_of_separant`). The library's Theorem 2.11.1 needs
  square-integrable envelopes for every `n`, so `E Z_{ni}(t₀)² < ∞`, `μ_{ni} F² < ∞` and
  `E μ_{ni} F² < ∞` are assumed for every `n`. Marginal convergence is replaced, as in
  Theorem 2.11.1, by convergence of the covariance functions; the limit is then Gaussian.

## A correction to Example 2.11.7

**Book error (p. 300).** Example 2.11.7 lists the Lindeberg condition for `μ_{ni} F²`, the `L₂`
condition and `∑ᵢ μ_{ni} F² = O*_P(1)`, and states that the first two conditions ensure the
other conditions of Theorem 2.11.1 (via `‖Z_{ni}‖_𝓕 ≤ |Z_{ni}(f)| + 2 (μ_{ni} F²)^{1/2}`), so
that the sums converge provided the covariance functions converge. Asymptotic equicontinuity
is correct as stated: Theorem 2.11.1 applies to `Z_{ni} − Z_{ni}(f₀)`, whose increments are
measurelike and whose envelope `2 (μ_{ni} F²)^{1/2}` satisfies the Lindeberg condition on
norms. What fails is the Lindeberg condition on the norms of `Z_{ni}` itself, which needs a
Lindeberg condition for one marginal `Z_{ni}(f₀)` (measurelikeness bounds increments only), and
with it the weak convergence under convergence of covariances. Counterexample: `𝓕 = {f}`,
envelope `F ≡ 1`, `m_n = 1`, `μ_{n1} = n⁻¹ δ_{x₀}`, and `Z_{n1}(f) = Wₙ`, with `Wₙ` a Rademacher
variable for even `n` and standard normal for odd `n`. The processes are measurelike
(increments vanish), `N = 1` in (2.11.5), the Lindeberg term is `n⁻¹ 1{n⁻¹ > η} → 0`, the `L₂`
condition is identically `0`, `∑ᵢ μ_{ni} F² = 1/n`, measurability is trivial and the covariance
functions are constant `1`; but `∑ᵢ (Z_{ni} − E Z_{ni}) = Wₙ` alternates between two different
laws and has no limit in distribution. (This counterexample is not formalized.)

Two equally minimal repairs: add the marginal Lindeberg condition
`∑ᵢ E Z_{ni}(t₀)² 1{|Z_{ni}(t₀)| > η} → 0` (done here, `hZL`, which also makes the limit
Gaussian), or conclude convergence "provided it converges marginally", the wording of
Example 2.11.8. For the weighted empirical processes of Example 2.11.8 the marginal Lindeberg
condition follows from the other hypotheses, so that example is unaffected.

## Not formalized

* The comparison of the library's uniform entropy hypothesis with the book's (2.11.5).
* The book's reading of `∑ᵢ c²_{ni} P_{ni} → P` in Example 2.11.8: its consequences used in the
  proof are assumed instead (see `exists_weakConv_weightedEmpirical`).
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Measurelike processes at a fixed sample -/

section Deterministic

variable {T : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳] {𝒴 : Type*} {m : ℕ}

/-- The squared Euclidean distance of two path vectors:
`dₙ(s, t)² = ∑ᵢ (Zᵢ(xᵢ, s) − Zᵢ(xᵢ, t))²`. -/
theorem edist_pathVec_rpow_two (Z : Fin m → 𝒴 → T → ℝ) (x : Fin m → 𝒴) (s t : T) :
    edist (pathVec Z x s) (pathVec Z x t) ^ (2 : ℝ) =
      ∑ i, ENNReal.ofReal ((Z i (x i) s - Z i (x i) t) ^ 2) := by
  rw [EuclideanSpace.edist_eq, ← ENNReal.rpow_mul]
  norm_num
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rfl

/-- `‖g‖²_{ν,2} = ∫ g² dν`. -/
theorem eLpNorm_two_rpow_two_eq {ν : Measure 𝒳} {g : 𝒳 → ℝ} (hg : AEStronglyMeasurable g ν) :
    eLpNorm g 2 ν ^ (2 : ℝ) = ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun z => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

variable {Z : Fin m → 𝒴 → T → ℝ} {μ : Fin m → 𝒴 → Measure 𝒳} {f : T → 𝒳 → ℝ}

/-- For measurelike processes, `|Zᵢ(s) − Zᵢ(t)|² ≤ ∫ (f_s − f_t)² dμᵢ`, the random semimetric
`dₙ` is bounded by the `L₂(μₙ)`-semimetric, `μₙ = ∑ᵢ μᵢ` (p. 300). -/
theorem edist_pathVec_le_eLpNorm (hf : ∀ t, Measurable (f t))
    (hml : ∀ i y s t, ENNReal.ofReal ((Z i y s - Z i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ i y)) (x : Fin m → 𝒴) (s t : T) :
    edist (pathVec Z x s) (pathVec Z x t) ≤ eLpNorm (f s - f t) 2 (∑ i, μ i (x i)) := by
  rw [← ENNReal.rpow_le_rpow_iff (z := 2) two_pos, edist_pathVec_rpow_two,
    eLpNorm_two_rpow_two_eq ((hf s).sub (hf t)).aestronglyMeasurable,
    lintegral_finsetSum_measure]
  exact Finset.sum_le_sum fun i _ => hml i (x i) s t

/-- Packing numbers for `dₙ` are bounded by packing numbers in `L₂(μₙ)`:
`D(ε, T, dₙ) ≤ D(ε, 𝓕, L₂(μₙ))`, `𝓕 = {f_t : t ∈ T}`. -/
theorem packingNumber_range_pathVec_le_lpPackingNumber (hf : ∀ t, Measurable (f t))
    (hml : ∀ i y s t, ENNReal.ofReal ((Z i y s - Z i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ i y)) (x : Fin m → 𝒴) (ε : ℝ≥0) :
    Metric.packingNumber ε (range (pathVec Z x)) ≤
      lpPackingNumber 2 (∑ i, μ i (x i)) ε (range f) := by
  refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
  rcases isEmpty_or_nonempty T with hT | hT
  · have : C = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨t, -⟩ := hC hv
      exact hT.elim t
    simp [this]
  set φ : EuclideanSpace ℝ (Fin m) → 𝒳 → ℝ := fun v => f (Function.invFun (pathVec Z x) v)
  have hφ : ∀ v ∈ C, pathVec Z x (Function.invFun (pathVec Z x) v) = v := fun v hv =>
    Function.invFun_eq (hC hv)
  have hle : ∀ v ∈ C, ∀ w ∈ C, edist v w ≤ eLpNorm (φ v - φ w) 2 (∑ i, μ i (x i)) :=
    fun v hv w hw => by
      have := edist_pathVec_le_eLpNorm hf hml x (Function.invFun (pathVec Z x) v)
        (Function.invFun (pathVec Z x) w)
      rwa [hφ v hv, hφ w hw] at this
  have hinj : InjOn φ C := fun v hv w hw hvw => by
    have h := hle v hv w hw
    rw [hvw, sub_self, eLpNorm_zero] at h
    exact edist_le_zero.1 h
  rw [← hinj.encard_image]
  refine le_iSup_of_le (φ '' C) (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro _ ⟨v, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    have hvw : v ≠ w := fun h => hne (h ▸ rfl)
    exact lt_of_lt_of_le (hsep hv hw hvw) (hle v hv w hw)

/-- The `dₙ`-diameter of the index set is at most `2 ‖F‖_{μₙ,2}`. -/
theorem ediam_range_pathVec_le (hf : ∀ t, Measurable (f t)) {F : 𝒳 → ℝ}
    (hfF : ∀ t z, |f t z| ≤ F z)
    (hml : ∀ i y s t, ENNReal.ofReal ((Z i y s - Z i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ i y)) (x : Fin m → 𝒴) :
    Metric.ediam (range (pathVec Z x)) ≤ 2 * eLpNorm F 2 (∑ i, μ i (x i)) := by
  refine Metric.ediam_le ?_
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  refine (edist_pathVec_le_eLpNorm hf hml x s t).trans ?_
  refine (eLpNorm_sub_le one_le_two).trans ?_
  rw [two_mul]
  exact add_le_add
    (eLpNorm_mono_real (hf s).aestronglyMeasurable fun z => by rw [Real.norm_eq_abs]; exact hfF s z)
    (eLpNorm_mono_real (hf t).aestronglyMeasurable fun z => by rw [Real.norm_eq_abs]; exact hfF t z)

/-- Beyond the diameter the packing numbers are `1`: if `diam A ≤ r`, then
`∫₀^δ ψ₂⁻¹(D(ε, A)) dε ≤ ∫₀^{δ ∧ r} ψ₂⁻¹(D(ε, A)) dε + δ ψ₂⁻¹(1)`. -/
theorem coveringIntegral_le_min_add {E : Type*} [PseudoEMetricSpace E] {A : Set E} {r : ℝ≥0}
    (hA : Metric.ediam A ≤ r) (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) A δ ≤
      coveringIntegral (psiExp 2) A (min δ r) + youngInv (psiExp 2) 1 * δ := by
  unfold coveringIntegral
  have hsub : Ioc (0 : ℝ) δ ⊆ Ioc (0 : ℝ) ((min δ r : ℝ≥0) : ℝ) ∪ Ioc (r : ℝ) δ := by
    rintro ε ⟨h0, h1⟩
    by_cases hε : ε ≤ r
    · left
      exact ⟨h0, by rw [NNReal.coe_min]; exact le_min h1 hε⟩
    · right
      exact ⟨lt_of_not_ge hε, h1⟩
  set g : ℝ → ℝ≥0∞ := fun ε => youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal A)
  have h1 : ∫⁻ ε in Ioc (0 : ℝ) δ, g ε ≤ (∫⁻ ε in Ioc (0 : ℝ) ((min δ r : ℝ≥0) : ℝ), g ε) +
      ∫⁻ ε in Ioc (r : ℝ) δ, g ε :=
    (lintegral_mono_set hsub).trans (lintegral_union_le g _ _)
  have h2 : ∫⁻ ε in Ioc (r : ℝ) δ, g ε ≤ ∫⁻ _ in Ioc (r : ℝ) δ, youngInv (psiExp 2) 1 := by
    refine setLIntegral_mono' measurableSet_Ioc fun ε hε => youngInv_mono _ ?_
    have hr : (r : ℝ) ≤ ε := hε.1.le
    have h1 : Metric.packingNumber ε.toNNReal A ≤ 1 :=
      packingNumber_le_one_of_ediam_le (hA.trans (ENNReal.coe_le_coe.2
        ((Real.le_toNNReal_iff_coe_le (r.coe_nonneg.trans hr)).2 hr)))
    have h2 := ENat.toENNReal_le.2 h1
    rwa [ENat.toENNReal_one] at h2
  have h3 : ∫⁻ _ in Ioc (r : ℝ) δ, youngInv (psiExp 2) 1 ≤ youngInv (psiExp 2) 1 * δ := by
    rw [setLIntegral_const, Real.volume_Ioc]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [r.coe_nonneg])
  exact h1.trans (add_le_add le_rfl (h2.trans h3))

/-- The covering integral up to `0` vanishes, for any Young function `ψ`. -/
theorem coveringIntegral_zero {E : Type*} [PseudoEMetricSpace E] (ψ : ℝ → ℝ) (A : Set E) :
    coveringIntegral ψ A 0 = 0 := by
  simp [coveringIntegral]

variable {F : 𝒳 → ℝ}

/-- **The change of variables in the proof of Lemma 2.11.6** (p. 300): for measurelike
processes and `0 < ‖F‖_{μₙ,2} < ∞`,
`∫₀^δ ψ₂⁻¹(D(ε, T, dₙ)) dε ≤ ‖F‖_{μₙ} ∫₀^{δ/‖F‖_{μₙ}} ψ₂⁻¹(D(u ‖F‖_{μₙ}, 𝓕, L₂(μₙ))) du`. -/
theorem coveringIntegral_range_pathVec_le_measureEntropyIntegral (hf : ∀ t, Measurable (f t))
    (hml : ∀ i y s t, ENNReal.ofReal ((Z i y s - Z i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ i y)) (x : Fin m → 𝒴)
    (hN0 : eLpNorm F 2 (∑ i, μ i (x i)) ≠ 0) (hNt : eLpNorm F 2 (∑ i, μ i (x i)) ≠ ⊤)
    (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (range (pathVec Z x)) δ ≤
      eLpNorm F 2 (∑ i, μ i (x i)) * measureEntropyIntegral (range f) F (∑ i, μ i (x i))
        (δ / (eLpNorm F 2 (∑ i, μ i (x i))).toReal) := by
  set ν := ∑ i, μ i (x i)
  set N := eLpNorm F 2 ν
  set c := N.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hN0 hNt
  set s := ((δ : ℝ≥0) : ℝ) / c with hsdef
  have hδc : ((δ : ℝ≥0) : ℝ) = c * s := by rw [hsdef]; field_simp
  unfold coveringIntegral
  rw [hδc, setLIntegral_Ioc_mul_left hc, hcdef, ENNReal.ofReal_toReal hNt]
  unfold measureEntropyIntegral
  refine mul_le_mul_right (lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)) _
  rw [mul_comm u]
  exact packingNumber_range_pathVec_le_lpPackingNumber hf hml x _

/-- The bound used on the event `‖F‖_{μₙ} ≤ η` in the proof of Lemma 2.11.6 (p. 300), in the
library's convention: `∫₀^δ ψ₂⁻¹(D(ε, T, dₙ)) dε ≤ ‖F‖_{μₙ} J_{μₙ}(2) + δ ψ₂⁻¹(1)` whenever
`‖F‖_{μₙ,2} < ∞` (here `J_{μₙ}` is `measureEntropyIntegral` for `μₙ`). -/
theorem coveringIntegral_range_pathVec_le_two (hf : ∀ t, Measurable (f t))
    (hfF : ∀ t z, |f t z| ≤ F z)
    (hml : ∀ i y s t, ENNReal.ofReal ((Z i y s - Z i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ i y)) (x : Fin m → 𝒴)
    (hNt : eLpNorm F 2 (∑ i, μ i (x i)) ≠ ⊤) (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (range (pathVec Z x)) δ ≤
      eLpNorm F 2 (∑ i, μ i (x i)) * measureEntropyIntegral (range f) F (∑ i, μ i (x i)) 2 +
        youngInv (psiExp 2) 1 * δ := by
  set ν := ∑ i, μ i (x i)
  set N := eLpNorm F 2 ν
  set r : ℝ≥0 := (2 * N).toNNReal
  have hr : ((r : ℝ≥0) : ℝ≥0∞) = 2 * N := ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) hNt)
  have hdiam : Metric.ediam (range (pathVec Z x)) ≤ r := by
    rw [hr]; exact ediam_range_pathVec_le hf hfF hml x
  refine (coveringIntegral_le_min_add hdiam δ).trans (add_le_add ?_ le_rfl)
  rcases eq_or_ne N 0 with hN0 | hN0
  · have : r = 0 := by
      rw [← ENNReal.coe_inj, hr, hN0, mul_zero, ENNReal.coe_zero]
    rw [this, min_zero, coveringIntegral_zero (psiExp 2)]
    exact zero_le
  refine (coveringIntegral_range_pathVec_le_measureEntropyIntegral hf hml x hN0 hNt _).trans ?_
  refine mul_le_mul_right (measureEntropyIntegral_mono _ _ _ ?_) _
  have hc : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  rw [div_le_iff₀ hc]
  have hrr : (r : ℝ) = 2 * N.toReal := by
    rw [← ENNReal.coe_toReal, hr, ENNReal.toReal_mul]; norm_num
  calc ((min δ r : ℝ≥0) : ℝ) ≤ r := by exact_mod_cast min_le_right δ r
    _ = 2 * N.toReal := hrr

end Deterministic

/-! ### Lemma 2.11.6 -/

section Lemma2116

variable {T : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳] {𝒴 : ℕ → Type*}
  [∀ n, MeasurableSpace (𝒴 n)] {m : ℕ → ℕ} {Z : ∀ n, Fin (m n) → 𝒴 n → T → ℝ}
  {μ : ∀ n, Fin (m n) → 𝒴 n → Measure 𝒳}
  {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ}

/-- **Lemma 2.11.6** (van der Vaart and Wellner (2023), p. 300). Let `Z_{ni}` be processes on
`𝒴ₙ`, indexed by a set `T`, that are measurelike for (random) measures `μ_{ni}(y)` with respect
to a class `𝓕 = {f_t : t ∈ T}` of measurable functions with envelope `F`:
`|Z_{ni}(y, s) − Z_{ni}(y, t)|² ≤ ∫ (f_s − f_t)² dμ_{ni}(y)`. Let `μₙ(x) = ∑ᵢ μ_{ni}(xᵢ)` and
assume
* (uniform entropy, library form) `J_{μₙ(x)}(δ) → 0` as `δ ↓ 0` uniformly in `n` and `x`, where
  `J_Q(δ) = ∫₀^δ ψ₂⁻¹(D(u ‖F‖_{Q,2}, 𝓕, L₂(Q))) du` (`measureEntropyIntegral`);
* `‖F‖_{μₙ,2} = O*_P(1)` under the laws `Prₙ` of the samples `x`.
Then the random entropy condition (2.11.2) holds: for every `δₙ → 0` and `η > 0`,
`Prₙ*(∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε > η) → 0`.

**Deviations**: the uniform entropy hypothesis is the library's (see the module docstring; the
book's (2.11.5) implies it); no independence, product structure or measurability is used, and
`Prₙ` is any measure. -/
theorem tendsto_measure_coveringIntegral_of_measurelike
    (Pr : ∀ n, Measure (Fin (m n) → 𝒴 n))
    (hf : ∀ t, Measurable (f t)) (hfF : ∀ t z, |f t z| ≤ F z)
    (hml : ∀ n i y s t, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(μ n i y))
    (hJ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n (x : Fin (m n) → 𝒴 n),
      measureEntropyIntegral (range f) F (∑ i, μ n i (x i)) δ₀ ≤ ε)
    (hOP : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      Pr n {x | (M : ℝ≥0∞) < eLpNorm F 2 (∑ i, μ n i (x i))} ≤ ε)
    {δ : ℕ → ℝ≥0} (hδ : Tendsto δ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => Pr n {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hOP ε hε
  obtain ⟨δ₁, hδ₁, hJ1⟩ := hJ 1 one_pos
  set K : ℝ := max (2 / δ₁) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKpos : 0 < K := by linarith
  have hJ2 : ∀ n (x : Fin (m n) → 𝒴 n),
      measureEntropyIntegral (range f) F (∑ i, μ n i (x i)) 2 ≤ ENNReal.ofReal K := by
    intro n x
    calc _ ≤ measureEntropyIntegral (range f) F (∑ i, μ n i (x i)) (K * δ₁) := by
          refine measureEntropyIntegral_mono _ _ _ ?_
          have : 2 / δ₁ * δ₁ ≤ K * δ₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ₁.le
          rwa [div_mul_cancel₀ _ hδ₁.ne'] at this
      _ ≤ ENNReal.ofReal K * measureEntropyIntegral (range f) F (∑ i, μ n i (x i)) δ₁ :=
          measureEntropyIntegral_mul_le _ _ _ hK1 _
      _ ≤ ENNReal.ofReal K * 1 := by gcongr; exact hJ1 n x
      _ = _ := mul_one _
  set γ : ℝ := η / (3 * K) with hγ
  have hγpos : 0 < γ := by positivity
  have hγK : γ * K = η / 3 := by rw [hγ]; field_simp
  obtain ⟨δ₂, hδ₂, hJδ₂⟩ := hJ (ENNReal.ofReal (η / (3 * ((M : ℝ) + 1))))
    (ENNReal.ofReal_pos.2 (by positivity))
  set L := youngInv (psiExp 2) 1
  have hL : L ≠ ⊤ := youngInv_psiExp_two_one_ne_top
  have hδr : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.tendsto_coe.2 hδ
  have hev1 : ∀ᶠ n in atTop, (δ n : ℝ) < γ * δ₂ :=
    (tendsto_order.1 hδr).2 _ (by positivity)
  have hLδ : Tendsto (fun n => L * (δ n : ℝ≥0∞)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 hδ) (Or.inr hL)
    simpa using this
  have hev2 : ∀ᶠ n in atTop, L * (δ n : ℝ≥0∞) < ENNReal.ofReal (η / 3) :=
    (tendsto_order.1 hLδ).2 _ (ENNReal.ofReal_pos.2 (by positivity))
  have hthird : ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [hM, hev1, hev2] with n hMn h1 h2
  refine le_trans (measure_mono fun x hx => ?_) hMn
  simp only [mem_ofPred_eq] at hx ⊢
  by_contra hle
  push Not at hle
  refine (not_le.2 hx) ?_
  set ν := ∑ i, μ n i (x i)
  set N := eLpNorm F 2 ν with hNdef
  have hNt : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  by_cases hNγ : N ≤ ENNReal.ofReal γ
  · calc coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)
        ≤ N * measureEntropyIntegral (range f) F ν 2 + L * δ n :=
          coveringIntegral_range_pathVec_le_two hf hfF (hml n) x hNt (δ n)
      _ ≤ ENNReal.ofReal γ * ENNReal.ofReal K + ENNReal.ofReal (η / 3) :=
          add_le_add (mul_le_mul' hNγ (hJ2 n x)) h2.le
      _ = ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
          rw [← ENNReal.ofReal_mul hγpos.le, hγK]
      _ ≤ ENNReal.ofReal η := hthird
  · push Not at hNγ
    have hN0 : N ≠ 0 := (lt_of_le_of_lt zero_le hNγ).ne'
    have hc : γ < N.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hγpos.le hNt).1 hNγ
    have hcpos : 0 < N.toReal := hγpos.trans hc
    have hδc : (δ n : ℝ) / N.toReal ≤ δ₂ := by
      rw [div_le_iff₀ hcpos]
      calc (δ n : ℝ) ≤ γ * δ₂ := h1.le
        _ ≤ N.toReal * δ₂ := by nlinarith
        _ = δ₂ * N.toReal := mul_comm _ _
    calc coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)
        ≤ N * measureEntropyIntegral (range f) F ν ((δ n : ℝ) / N.toReal) :=
          coveringIntegral_range_pathVec_le_measureEntropyIntegral hf (hml n) x hN0 hNt (δ n)
      _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (η / (3 * ((M : ℝ) + 1))) :=
          mul_le_mul' hle ((measureEntropyIntegral_mono _ _ _ hδc).trans (hJδ₂ n x))
      _ ≤ ENNReal.ofReal (η / 3) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          have hM0 : (0 : ℝ) ≤ M := M.coe_nonneg
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
      _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := le_self_add
      _ ≤ ENNReal.ofReal η := hthird

end Lemma2116

/-! ### Example 2.11.7 -/

section Helpers

/-- `ofReal (∫ g) ≤ ∫⁻ ofReal g` for `g ≥ 0` (both sides vanish-compatible when `g` is not
integrable). -/
theorem ofReal_integral_le_lintegral_ofReal_of_nonneg {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g : α → ℝ} (hg : 0 ≤ g) :
    ENNReal.ofReal (∫ y, g y ∂ν) ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  by_cases hi : Integrable g ν
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- The Lindeberg integrand of a sum of two nonnegative numbers:
`(a + b)² 1{a + b > η} ≤ 4 a² 1{a > η/2} + 4 b² 1{b > η/2}`. -/
theorem indicator_sq_add_le {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    {x : ℝ | η < x}.indicator (fun x => x ^ 2) (a + b) ≤
      4 * {x : ℝ | η / 2 < x}.indicator (fun x => x ^ 2) a +
        4 * {x : ℝ | η / 2 < x}.indicator (fun x => x ^ 2) b := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h3 h3 <;> nlinarith

/-- `(2√s)² 1{2√s > η/2} ≤ 4 s 1{s > η²/16}` for `s ≥ 0`, `η > 0`. -/
theorem indicator_sq_two_mul_sqrt_le {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) :
    {x : ℝ | η / 2 < x}.indicator (fun x => x ^ 2) (2 * Real.sqrt s) ≤
      4 * {x : ℝ | η ^ 2 / 16 < x}.indicator id s := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, id]
  have hsq : (2 * Real.sqrt s) ^ 2 = 4 * s := by
    rw [mul_pow, Real.sq_sqrt hs]; norm_num
  split_ifs with h1 h2
  · rw [hsq]
  · exfalso
    have h4 : η / 4 < Real.sqrt s := by linarith
    have := (Real.lt_sqrt (by positivity)).1 h4
    exact h2 (by nlinarith)
  · positivity
  · positivity

end Helpers

section Envelope

variable {T : Type*} {𝒳 : Type*} [MeasurableSpace 𝒳] {𝒴 : Type*} {f : T → 𝒳 → ℝ}
  {F : 𝒳 → ℝ}

/-- **The envelope of a measurelike process** (Example 2.11.7, p. 300):
`|Z(t)| ≤ |Z(t₀)| + 2 (μ F²)^{1/2}` for every `t`, since `(f_t − f_{t₀})² ≤ 4F²`. -/
theorem abs_le_add_two_mul_sqrt_of_measurelike {W : 𝒴 → T → ℝ} {ρ : 𝒴 → Measure 𝒳}
    (hfF : ∀ t z, |f t z| ≤ F z)
    (hml : ∀ y s t, ENNReal.ofReal ((W y s - W y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(ρ y)) {y : 𝒴}
    (hfin : ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(ρ y) ≠ ⊤) (t₀ t : T) :
    |W y t| ≤ |W y t₀| + 2 * Real.sqrt (∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(ρ y)).toReal := by
  set S := ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(ρ y)
  have h1 : ENNReal.ofReal ((W y t - W y t₀) ^ 2) ≤ ENNReal.ofReal 4 * S := by
    refine (hml y t t₀).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (sq_sub_le_four_mul_sq (hfF t z) (hfF t₀ z))
  have h2 : (W y t - W y t₀) ^ 2 ≤ 4 * S.toReal := by
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1 h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at this
  have h3 : |W y t - W y t₀| ≤ 2 * Real.sqrt S.toReal := by
    refine (Real.abs_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  calc |W y t| = |W y t₀ + (W y t - W y t₀)| := by ring_nf
    _ ≤ |W y t₀| + |W y t - W y t₀| := abs_add_le _ _
    _ ≤ _ := by linarith

end Envelope

section Example2117

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : Type*} [MeasurableSpace 𝒳] {𝒴 : ℕ → Type*}
  [∀ n, MeasurableSpace (𝒴 n)] {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure (𝒴 n)}
  [∀ n i, IsProbabilityMeasure (P n i)] {Z : ∀ n, Fin (m n) → 𝒴 n → T → ℝ}
  {X : ∀ n, (Fin (m n) → 𝒴 n) → LInf T} {κ : ∀ n, Fin (m n) → 𝒴 n → Measure 𝒳}
  {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ}

/-- **Example 2.11.7** (van der Vaart and Wellner (2023), p. 300), corrected. Let
`Z_{n1}, …, Z_{nmₙ}` be independent processes on `(∏ᵢ 𝒴ₙ, ⊗ P_{ni})` indexed by a totally
bounded semimetric space `(T, ρ)` with a countable path separant, measurelike for random
measures `μ_{ni}(y)` with respect to `𝓕 = {f_t}` with envelope `F`, and assume
* the Lindeberg condition `∑ᵢ E μ_{ni}F² 1{μ_{ni}F² > η} → 0` for every `η > 0`;
* the Lindeberg condition for one marginal: `∑ᵢ E Z_{ni}(t₀)² 1{|Z_{ni}(t₀)| > η} → 0` (**added**:
  without it the example is false, see the module docstring);
* `sup_{ρ(s,t)<δₙ} ∑ᵢ E μ_{ni}(f_s − f_t)² → 0` for every `δₙ ↓ 0`;
* `‖F‖_{μₙ,2} = O*_P(1)` and the uniform entropy condition in the form of Lemma 2.11.6
  (`tendsto_measure_coveringIntegral_of_measurelike`);
* finiteness: `E Z_{ni}(t₀)² < ∞`, `μ_{ni}F² < ∞`, `E μ_{ni}F² < ∞`, and measurability of
  `y ↦ μ_{ni}(y) F²`;
* convergence of the covariance functions to `K`.
Then `∑ᵢ (Z_{ni} − E Z_{ni})` converges weakly in `ℓ^∞(T)` to a tight Borel law with marginals
`N(0, K)` and almost all paths uniformly `ρ`-continuous.

**Proof**: `|Z_{ni}(t)| ≤ |Z_{ni}(t₀)| + 2(μ_{ni}F²)^{1/2}` (p. 300,
`abs_le_add_two_mul_sqrt_of_measurelike`) is a square-integrable envelope whose Lindeberg sums are
bounded by those of the two hypotheses (`indicator_sq_add_le`, `indicator_sq_two_mul_sqrt_le`);
`E(Z_{ni}(s) − Z_{ni}(t))² ≤ E μ_{ni}(f_s − f_t)²`; Lemma 2.11.6 gives (2.11.2); then
Theorem 2.11.1 (`exists_weakConv_of_randomEntropy_of_separant`).

**Deviations**: a general semimetric `ρ` (the book: `L₂(P)` for a probability `P` with
`P* F² < ∞`, which is otherwise unused), with total boundedness of `(T, ρ)` as an added
hypothesis (for the book's `L₂(P)` it is part of the setting of Theorem 2.11.1); the marginal
Lindeberg condition `hZL` (see the module docstring); the measurability conditions as a
countable path separant; the finiteness conditions above. -/
theorem exists_weakConv_of_measurelike [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {T₀ : Set T} (hT₀ : T₀.Countable)
    (hsep : ∀ n, IsPathSeparant (Z n) T₀)
    (hZm : ∀ n i t, Measurable fun y => Z n i y t)
    (hX : ∀ n x t, X n x t = ∑ i, (Z n i (x i) t - ∫ y, Z n i y t ∂P n i))
    (hf : ∀ t, Measurable (f t)) (hfF : ∀ t z, |f t z| ≤ F z)
    (hml : ∀ n i y s t, ENNReal.ofReal ((Z n i y s - Z n i y t) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(κ n i y))
    (hκm : ∀ n i, Measurable fun y => ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y))
    (hκF : ∀ n i y, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) ≠ ⊤)
    (hκF2 : ∀ n i, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) ∂P n i ≠ ⊤)
    (t₀ : T) (hZ2 : ∀ n i, MemLp (fun y => Z n i y t₀) 2 (P n i))
    (hZL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) |Z n i y t₀| ∂P n i) atTop (𝓝 0))
    (hκL : ∀ η > 0, Tendsto (fun n => ∑ i, ∫ y, {x : ℝ | η < x}.indicator id
      (∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y)).toReal ∂P n i) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(κ n i y) ∂P n i) atTop
        (𝓝 0))
    (hJ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n (x : Fin (m n) → 𝒴 n),
      measureEntropyIntegral (range f) F (∑ i, κ n i (x i)) δ₀ ≤ ε)
    (hOP : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      Measure.pi (P n) {x | (M : ℝ≥0∞) < eLpNorm F 2 (∑ i, κ n i (x i))} ≤ ε)
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (Z n i y s - ∫ y', Z n i y' s ∂P n i) *
      (Z n i y t - ∫ y', Z n i y' t ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  set S : ∀ n, Fin (m n) → 𝒴 n → ℝ≥0∞ := fun n i y => ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y)
    with hSdef
  have hSm : ∀ n i, Measurable (S n i) := hκm
  have hSi : ∀ n i, Integrable (fun y => (S n i y).toReal) (P n i) := fun n i =>
    integrable_toReal_of_lintegral_ne_top (hSm n i).aemeasurable (hκF2 n i)
  set G : ∀ n, Fin (m n) → 𝒴 n → ℝ := fun n i y => |Z n i y t₀| + 2 * Real.sqrt (S n i y).toReal
    with hGdef
  have hGm : ∀ n i, Measurable (G n i) := fun n i =>
    (continuous_abs.measurable.comp (hZm n i t₀)).add
      (measurable_const.mul (hSm n i).ennreal_toReal.sqrt)
  have hG : ∀ n i y t, |Z n i y t| ≤ G n i y := fun n i y t =>
    abs_le_add_two_mul_sqrt_of_measurelike hfF (hml n i) (hκF n i y) t₀ t
  have hsq2 : ∀ n i y, (2 * Real.sqrt (S n i y).toReal) ^ 2 = 4 * (S n i y).toReal :=
    fun n i y => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; norm_num
  have hB2 : ∀ n i, MemLp (fun y => 2 * Real.sqrt (S n i y).toReal) 2 (P n i) := fun n i => by
    refine (memLp_two_iff_integrable_sq
      (measurable_const.mul (hSm n i).ennreal_toReal.sqrt).aestronglyMeasurable).2 ?_
    exact ((hSi n i).const_mul 4).congr (ae_of_all _ fun y => (hsq2 n i y).symm)
  have hG2 : ∀ n i, MemLp (G n i) 2 (P n i) := fun n i => (hZ2 n i).abs.add (hB2 n i)
  -- the Lindeberg condition for the envelope
  have hGL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) (G n i y) ∂P n i) atTop (𝓝 0) := by
    intro η hη
    have hlim := ((hZL (η / 2) (by positivity)).const_mul 4).add
      ((hκL (η ^ 2 / 16) (by positivity)).const_mul 16)
    rw [mul_zero, mul_zero, add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => Finset.sum_nonneg fun i _ => integral_nonneg fun y =>
        indicator_nonneg (fun x _ => sq_nonneg x) _) fun n => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hA : Integrable (fun y => {x : ℝ | η / 2 < x}.indicator (fun x => x ^ 2)
        |Z n i y t₀|) (P n i) := by
      refine (hZ2 n i).integrable_sq.mono ?_ (ae_of_all _ fun y => ?_)
      · exact (((measurable_id.pow_const 2).indicator measurableSet_Ioi).comp
          (continuous_abs.measurable.comp (hZm n i t₀))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (indicator_nonneg (fun x _ => sq_nonneg x) _),
          Real.norm_of_nonneg (sq_nonneg _)]
        refine (indicator_le_self' (fun x _ => sq_nonneg x) _).trans (le_of_eq ?_)
        exact sq_abs _
    have hB : Integrable (fun y => {x : ℝ | η ^ 2 / 16 < x}.indicator id
        (S n i y).toReal) (P n i) := by
      refine (hSi n i).mono ?_ (ae_of_all _ fun y => ?_)
      · exact ((measurable_id.indicator measurableSet_Ioi).comp
          (hSm n i).ennreal_toReal).aestronglyMeasurable
      · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        by_cases hx : (S n i y).toReal ∈ {x : ℝ | η ^ 2 / 16 < x}
        · rw [indicator_of_mem hx]
          exact le_of_eq (Real.norm_of_nonneg ENNReal.toReal_nonneg)
        · rw [indicator_of_notMem hx, norm_zero]
          exact ENNReal.toReal_nonneg
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul 4)
      (hB.const_mul 16)]
    refine integral_mono_of_nonneg (ae_of_all _ fun y =>
      indicator_nonneg (fun x _ => sq_nonneg x) _) ((hA.const_mul 4).add (hB.const_mul 16))
      (ae_of_all _ fun y => ?_)
    have h1 := indicator_sq_add_le (η := η) (abs_nonneg (Z n i y t₀))
      (mul_nonneg zero_le_two (Real.sqrt_nonneg (S n i y).toReal))
    have h2 := indicator_sq_two_mul_sqrt_le (ENNReal.toReal_nonneg (a := S n i y)) hη
    change {x : ℝ | η < x}.indicator (fun x => x ^ 2) (|Z n i y t₀| +
      2 * Real.sqrt (S n i y).toReal) ≤ _
    linarith
  -- the `L₂` condition
  have hL2' : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∑ i, ∫ y, (Z n i y s - Z n i y t) ^ 2 ∂P n i)) atTop (𝓝 0) := by
    intro δ h1 h2 h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ h1 h2 h3)
      (fun _ => zero_le) fun n => ?_
    refine iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (ofReal_integral_le_lintegral_ofReal_of_nonneg fun y => sq_nonneg _).trans
      (lintegral_mono fun y => hml n i y s t)
  -- the entropy condition, by Lemma 2.11.6
  have hJ' : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ η : ℝ, 0 < η → Tendsto (fun n => Measure.pi (P n) {x | ENNReal.ofReal η <
        coveringIntegral (psiExp 2) (range (pathVec (Z n) x)) (δ n)}) atTop (𝓝 0) :=
    fun δ _ _ h3 η hη => tendsto_measure_coveringIntegral_of_measurelike
      (μ := κ) (fun n => Measure.pi (P n)) hf hfF hml hJ hOP h3 hη
  exact exists_weakConv_of_randomEntropy_of_separant hT hT₀ hsep hZm hX G hGm hG2 hG hGL hL2'
    hJ' hK

end Example2117

/-! ### Example 2.11.8: weighted empirical processes -/

section Example2118

variable {T : Type*} [PseudoMetricSpace T] {𝒳 : Type*} [MeasurableSpace 𝒳]

omit [MeasurableSpace 𝒳] in
/-- A countable set `T₀` through which every `f_t` is a pointwise limit (with `ρ`-convergent
indices) is a path separant of the weighted processes `cᵢ f_t(y)`, for any weights. -/
theorem isPathSeparant_weighted_of_pointwise {f : T → 𝒳 → ℝ} {T₀ : Set T}
    (hsep : ∀ t, ∃ u : ℕ → T, (∀ k, u k ∈ T₀) ∧ Tendsto (fun k => dist (u k) t) atTop (𝓝 0) ∧
      ∀ y, Tendsto (fun k => f (u k) y) atTop (𝓝 (f t y))) {k : ℕ} (c : Fin k → ℝ) :
    IsPathSeparant (fun i y t => c i * f t y) T₀ := by
  intro x t r hr
  obtain ⟨u, huT, hud, huf⟩ := hsep t
  have hv : Tendsto (fun j => pathVec (fun i y t => c i * f t y) x (u j)) atTop
      (𝓝 (pathVec (fun i y t => c i * f t y) x t)) :=
    ((PiLp.continuous_toLp 2 _).tendsto _).comp
      (tendsto_pi_nhds.2 fun i => (huf (x i)).const_mul (c i))
  have h1 : ∀ᶠ j in atTop, dist (u j) t < r := hud (gt_mem_nhds hr)
  have h2 : ∀ᶠ j in atTop, dist (pathVec (fun i y t => c i * f t y) x (u j))
      (pathVec (fun i y t => c i * f t y) x t) < r :=
    (tendsto_iff_dist_tendsto_zero.1 hv) (gt_mem_nhds hr)
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  exact ⟨u j, huT j, by rwa [dist_comm], by rwa [dist_comm]⟩

/-- `∫ g d(a δ_y) = a g(y)`. -/
theorem lintegral_smul_dirac {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) (a : ℝ≥0∞) (y : 𝒳) :
    ∫⁻ z, g z ∂(a • Measure.dirac y) = a * g y := by
  rw [lintegral_smul_measure, lintegral_dirac' y hg, smul_eq_mul]

/-- A nonnegative sequence that is eventually below every `ε > 0` tends to `0`. -/
theorem tendsto_zero_of_nonneg_of_eventually_le {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ ε) : Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h0 n),
    fun a ha => ?_⟩
  filter_upwards [h (a / 2) (by positivity)] with n hn
  linarith

variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure 𝒳} [∀ n i, IsProbabilityMeasure (P n i)]
  {X : ∀ n, (Fin (m n) → 𝒳) → LInf T} {c : ∀ n, Fin (m n) → ℝ} {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ}

/-- **Example 2.11.8 (weighted empirical processes)** (van der Vaart and Wellner (2023),
p. 301). Let `X_{n1}, …, X_{nmₙ}` be independent with laws `P_{ni}` on `𝒳`, let `c_{ni}` be
constants and `𝓕 = {f_t : t ∈ T}` a class of measurable functions with envelope `F ∈ L₂(P_{ni})`,
indexed by a totally bounded semimetric space `(T, ρ)`, pointwise separable through a countable
`T₀ ⊆ T`. Write `νₙ = ∑ᵢ c²_{ni} P_{ni}` and assume
* `maxᵢ |c_{ni}| → 0`;
* `νₙ F² = O(1)` and the uniform integrability `sup_n νₙ F² 1{F > M} → 0` as `M → ∞` (in the
  eventual form);
* `sup_{ρ(s,t)<δₙ} νₙ(f_s − f_t)² → 0` for every `δₙ ↓ 0`;
* the uniform entropy condition over finitely discrete measures `Q = ∑ⱼ wⱼ δ_{yⱼ}` in the form of
  Lemma 2.11.6;
* convergence of the covariance functions `∑ᵢ c²_{ni} Cov_{P_{ni}}(f_s, f_t) → K(s, t)`.
Then `𝔾ₙ(f_t) = ∑ᵢ c_{ni} (f_t(X_{ni}) − P_{ni} f_t)` converges weakly in `ℓ^∞(T)` to a tight
Gaussian process with covariance `K` and almost all paths uniformly `ρ`-continuous.

**Proof** (as in the book): Example 2.11.7 for `Z_{ni}(t) = c_{ni} f_t(X_{ni})`, which are
measurelike for `μ_{ni} = c²_{ni} δ_{X_{ni}}`. The Lindeberg conditions follow from
`maxᵢ |c_{ni}| → 0` and the uniform integrability; `‖F‖_{μₙ,2} = O_P(1)` from `νₙ F² = O(1)` by
Markov's inequality.

**Deviations**: the book assumes `∑ᵢ c²_{ni} P_{ni} → P` for a probability `P` with `P F² < ∞`
and uses the `L₂(P)` semimetric, without fixing the mode of convergence; here the three
consequences used in the proof (bounded and uniformly integrable `νₙ F²`, and the `L₂`
condition, which for `ρ = L₂(P)` follows from `sup_{s,t} |νₙ(f_s − f_t)² − P(f_s − f_t)²| → 0`)
are the hypotheses, and `ρ` is arbitrary. Total boundedness of `(T, ρ)` is an added hypothesis;
for `ρ = L₂(P)` it is implied by the uniform entropy condition and `P F² < ∞` (not formalized
here). Marginal convergence is replaced by convergence of the covariances; pointwise
separability replaces "measurability conditions". -/
theorem exists_weakConv_weightedEmpirical [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {T₀ : Set T} (hT₀ : T₀.Countable)
    (hsep : ∀ t, ∃ u : ℕ → T, (∀ k, u k ∈ T₀) ∧ Tendsto (fun k => dist (u k) t) atTop (𝓝 0) ∧
      ∀ y, Tendsto (fun k => f (u k) y) atTop (𝓝 (f t y)))
    (hX : ∀ n x t, X n x t = ∑ i, c n i * (f t (x i) - ∫ y, f t y ∂P n i))
    (hf : ∀ t, Measurable (f t)) (hFm : Measurable F) (hfF : ∀ t z, |f t z| ≤ F z)
    (hF2 : ∀ n i, MemLp F 2 (P n i))
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |c n i| ≤ ε)
    (hbdd : ∃ C : ℝ, ∀ n, ∑ i, c n i ^ 2 * ∫ y, F y ^ 2 ∂P n i ≤ C)
    (hUI : ∀ ε > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      ∑ i, c n i ^ 2 * ∫ y, {x : ℝ | M < x}.indicator (fun x => x ^ 2) (F y) ∂P n i ≤ ε)
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ENNReal.ofReal (c n i ^ 2) * ∫⁻ y, ENNReal.ofReal ((f s y - f t y) ^ 2) ∂P n i)
        atTop (𝓝 0))
    (hJ : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (k : ℕ) (y : Fin k → 𝒳) (w : Fin k → ℝ≥0),
      measureEntropyIntegral (range f) F (∑ i, (w i : ℝ≥0∞) • Measure.dirac (y i)) δ₀ ≤ ε)
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∑ i, c n i ^ 2 * ∫ y, (f s y - ∫ y', f s y' ∂P n i) *
      (f t y - ∫ y', f t y' ∂P n i) ∂P n i) atTop (𝓝 (K s t))) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi (P n)) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hF0 : ∀ z, 0 ≤ F z := fun z => (abs_nonneg _).trans (hfF t₀ z)
  set κ : ∀ n, Fin (m n) → 𝒳 → Measure 𝒳 :=
    fun n i y => ENNReal.ofReal (c n i ^ 2) • Measure.dirac y with hκdef
  have hFsq : Measurable fun z => ENNReal.ofReal (F z ^ 2) := (hFm.pow_const 2).ennreal_ofReal
  have hS : ∀ n i y, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) =
      ENNReal.ofReal (c n i ^ 2 * F y ^ 2) := fun n i y => by
    rw [hκdef, lintegral_smul_dirac hFsq, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hFi : ∀ n i, Integrable (fun y => F y ^ 2) (P n i) := fun n i => (hF2 n i).integrable_sq
  -- Lindeberg for `μ_{ni} F² = c_{ni}² F(X_{ni})²`
  have hκL0 : ∀ η > 0, Tendsto (fun n => ∑ i, ∫ y, {x : ℝ | η < x}.indicator id
      (c n i ^ 2 * F y ^ 2) ∂P n i) atTop (𝓝 0) := by
    intro η hη
    refine tendsto_zero_of_nonneg_of_eventually_le (fun n => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun y => indicator_nonneg (fun x hx => hη.le.trans (le_of_lt hx)) _)
      fun ε hε => ?_
    obtain ⟨M, hM⟩ := hUI ε hε
    set M' : ℝ := max M 0
    have hM' : 0 ≤ M' := le_max_right _ _
    set e : ℝ := Real.sqrt η / (M' + 1)
    have he : 0 < e := by positivity
    have he2 : e ^ 2 * M' ^ 2 ≤ η := by
      have hs : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
      have h1 : e ^ 2 * (M' + 1) ^ 2 = η := by
        simp only [e]; rw [div_pow, hs]; field_simp
      nlinarith [sq_nonneg e, sq_nonneg M']
    filter_upwards [hM, hc e he] with n hMn hcn
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hMn
    have hind : Integrable (fun y => {x : ℝ | M < x}.indicator (fun x => x ^ 2) (F y))
        (P n i) := by
      refine (hFi n i).mono (((measurable_id.pow_const 2).indicator
        measurableSet_Ioi).comp hFm).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (indicator_nonneg (fun x _ => sq_nonneg x) _),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact indicator_le_self' (fun x _ => sq_nonneg x) _
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y =>
      indicator_nonneg (fun x hx => hη.le.trans (le_of_lt hx)) _) (hind.const_mul _)
      (ae_of_all _ fun y => ?_)
    have hci : c n i ^ 2 ≤ e ^ 2 := by
      have := hcn i
      nlinarith [abs_nonneg (c n i), sq_abs (c n i)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, id]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hMF : F y ≤ M' := le_trans (not_lt.1 h2) (le_max_left _ _)
      have : c n i ^ 2 * F y ^ 2 ≤ e ^ 2 * M' ^ 2 :=
        mul_le_mul hci (pow_le_pow_left₀ (hF0 y) hMF 2) (sq_nonneg _) (sq_nonneg _)
      linarith
    · positivity
    · simp
  have hκL : ∀ η > 0, Tendsto (fun n => ∑ i, ∫ y, {x : ℝ | η < x}.indicator id
      (∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y)).toReal ∂P n i) atTop (𝓝 0) := by
    intro η hη
    refine (hκL0 η hη).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hS, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  -- Lindeberg for one marginal
  have hZL : ∀ η > 0, Tendsto (fun n => ∑ i,
      ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) |c n i * f t₀ y| ∂P n i) atTop
      (𝓝 0) := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hκL0 (η ^ 2) (by positivity)) (fun n => Finset.sum_nonneg fun i _ =>
        integral_nonneg fun y => indicator_nonneg (fun x _ => sq_nonneg x) _) fun n =>
        Finset.sum_le_sum fun i _ => ?_
    have hint : Integrable (fun y => {x : ℝ | η ^ 2 < x}.indicator id (c n i ^ 2 * F y ^ 2))
        (P n i) := by
      refine ((hFi n i).const_mul (c n i ^ 2)).mono
        ((measurable_id.indicator measurableSet_Ioi).comp
          (measurable_const.mul (hFm.pow_const 2))).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      have hnn : 0 ≤ c n i ^ 2 * F y ^ 2 := by positivity
      have hpos : ∀ x ∈ {x : ℝ | η ^ 2 < x}, 0 ≤ id x := fun x (hx : η ^ 2 < x) =>
        (sq_nonneg η).trans hx.le
      rw [Real.norm_of_nonneg (indicator_nonneg hpos _), Real.norm_of_nonneg hnn]
      by_cases hx : c n i ^ 2 * F y ^ 2 ∈ {x : ℝ | η ^ 2 < x}
      · rw [indicator_of_mem hx]; rfl
      · rw [indicator_of_notMem hx]; exact hnn
    refine integral_mono_of_nonneg (ae_of_all _ fun y =>
      indicator_nonneg (fun x _ => sq_nonneg x) _) hint (ae_of_all _ fun y => ?_)
    have hfy : f t₀ y ^ 2 ≤ F y ^ 2 := by
      have h1 := hfF t₀ y
      have h2 := abs_nonneg (f t₀ y)
      have h3 := sq_abs (f t₀ y)
      nlinarith
    have hle : (c n i * f t₀ y) ^ 2 ≤ c n i ^ 2 * F y ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hfy (sq_nonneg _)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, id]
    split_ifs with h1 h2
    · rw [sq_abs]; exact hle
    · exfalso
      have : η ^ 2 < |c n i * f t₀ y| ^ 2 := pow_lt_pow_left₀ h1 hη.le two_ne_zero
      rw [sq_abs] at this
      exact h2 (this.trans_le hle)
    · positivity
    · exact le_rfl
  -- the remaining hypotheses of Example 2.11.7
  have hX' : ∀ n x t, X n x t = ∑ i, (c n i * f t (x i) - ∫ y, c n i * f t y ∂P n i) :=
    fun n x t => by
      rw [hX]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
  have hml : ∀ n i y s t, ENNReal.ofReal ((c n i * f s y - c n i * f t y) ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(κ n i y) := fun n i y s t => by
    have hm : Measurable fun z => ENNReal.ofReal ((f s z - f t z) ^ 2) :=
      (((hf s).sub (hf t)).pow_const 2).ennreal_ofReal
    rw [hκdef, lintegral_smul_dirac hm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_of_eq (by ring_nf)
  have hκm : ∀ n i, Measurable fun y => ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) :=
    fun n i => by
      simp only [hS]
      exact (measurable_const.mul (hFm.pow_const 2)).ennreal_ofReal
  have hκF : ∀ n i y, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) ≠ ⊤ := fun n i y => by
    rw [hS]; exact ENNReal.ofReal_ne_top
  have hκF2 : ∀ n i, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(κ n i y) ∂P n i ≠ ⊤ :=
    fun n i => by
      simp only [hS]
      exact ((hFi n i).const_mul (c n i ^ 2)).lintegral_lt_top.ne
  have hZ2 : ∀ n i, MemLp (fun y => c n i * f t₀ y) 2 (P n i) := fun n i =>
    ((hF2 n i).of_le (hf t₀).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hF0 y)]
      exact hfF t₀ y)).const_mul _
  have hL2' : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ∑ i, ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((f s z - f t z) ^ 2) ∂(κ n i y) ∂P n i) atTop
        (𝓝 0) := by
    intro δ h1 h2 h3
    refine (hL2 δ h1 h2 h3).congr fun n => ?_
    refine iSup_congr fun s => iSup_congr fun t => iSup_congr fun _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : Measurable fun z => ENNReal.ofReal ((f s z - f t z) ^ 2) :=
      (((hf s).sub (hf t)).pow_const 2).ennreal_ofReal
    simp only [hκdef, lintegral_smul_dirac hm]
    rw [lintegral_const_mul _ hm]
  have hJ' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ n (x : Fin (m n) → 𝒳),
      measureEntropyIntegral (range f) F (∑ i, κ n i (x i)) δ₀ ≤ ε := fun ε hε => by
    obtain ⟨δ₀, hδ₀, h⟩ := hJ ε hε
    exact ⟨δ₀, hδ₀, fun n x => h (m n) x fun i => (c n i ^ 2).toNNReal⟩
  have hOP : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      Measure.pi (P n) {x | (M : ℝ≥0∞) < eLpNorm F 2 (∑ i, κ n i (x i))} ≤ ε := by
    intro ε hε
    obtain ⟨C, hC⟩ := hbdd
    rcases eq_or_ne ε ⊤ with hεt | hεt
    · exact ⟨0, Eventually.of_forall fun n => by rw [hεt]; exact le_top⟩
    set M : ℝ := Real.sqrt (max C 0 / ε.toReal) + 1
    have hM : 0 < M := by positivity
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    have hCM : max C 0 ≤ ε.toReal * M ^ 2 := by
      have hs : Real.sqrt (max C 0 / ε.toReal) ^ 2 = max C 0 / ε.toReal :=
        Real.sq_sqrt (div_nonneg (le_max_right _ _) hεr.le)
      have h1 : max C 0 / ε.toReal ≤ M ^ 2 := by
        rw [← hs]
        have := Real.sqrt_nonneg (max C 0 / ε.toReal)
        nlinarith
      rw [div_le_iff₀ hεr] at h1
      linarith
    refine ⟨M.toNNReal, Eventually.of_forall fun n => ?_⟩
    set g : (Fin (m n) → 𝒳) → ℝ≥0∞ :=
      fun x => ∑ i, ENNReal.ofReal (c n i ^ 2 * F (x i) ^ 2) with hg
    have hgm : Measurable g := Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul ((hFm.comp (measurable_pi_apply i)).pow_const 2)).ennreal_ofReal
    have heq : ∀ x, eLpNorm F 2 (∑ i, κ n i (x i)) ^ (2 : ℝ) = g x := fun x => by
      rw [eLpNorm_two_rpow_two_eq hFm.aestronglyMeasurable, lintegral_finsetSum_measure]
      exact Finset.sum_congr rfl fun i _ => hS n i (x i)
    have hsub : {x | ((M.toNNReal : ℝ≥0) : ℝ≥0∞) < eLpNorm F 2 (∑ i, κ n i (x i))} ⊆
        {x | ENNReal.ofReal (M ^ 2) ≤ g x} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM.le] at hx
      rw [← heq, ENNReal.rpow_two, ENNReal.ofReal_pow hM.le]
      exact pow_le_pow_left₀ zero_le hx.le 2
    have hint : ∫⁻ x, g x ∂(Measure.pi (P n)) ≤ ENNReal.ofReal C := by
      show ∫⁻ x, ∑ i, ENNReal.ofReal (c n i ^ 2 * F (x i) ^ 2) ∂(Measure.pi (P n)) ≤ _
      rw [lintegral_finsetSum (f := fun (i : Fin (m n)) (x : Fin (m n) → 𝒳) =>
          ENNReal.ofReal (c n i ^ 2 * F (x i) ^ 2))
        Finset.univ fun i _ =>
        (measurable_const.mul ((hFm.comp (measurable_pi_apply i)).pow_const 2)).ennreal_ofReal]
      have hterm : ∀ i, ∫⁻ x, ENNReal.ofReal (c n i ^ 2 * F (x i) ^ 2) ∂(Measure.pi (P n)) =
          ENNReal.ofReal (c n i ^ 2 * ∫ y, F y ^ 2 ∂P n i) := fun i => by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          ((hFi n i).const_mul _) (ae_of_all _ fun y => by positivity)]
        exact (measurePreserving_eval (P n) i).lintegral_comp
          (measurable_const.mul (hFm.pow_const 2)).ennreal_ofReal
      simp only [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (sq_nonneg _) (integral_nonneg fun y => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hC n)
    calc Measure.pi (P n) {x | ((M.toNNReal : ℝ≥0) : ℝ≥0∞) <
          eLpNorm F 2 (∑ i, κ n i (x i))}
        ≤ Measure.pi (P n) {x | ENNReal.ofReal (M ^ 2) ≤ g x} := measure_mono hsub
      _ ≤ (∫⁻ x, g x ∂(Measure.pi (P n))) / ENNReal.ofReal (M ^ 2) :=
          meas_ge_le_lintegral_div hgm.aemeasurable
            (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal (M ^ 2) := by gcongr
      _ ≤ ε := by
          refine ENNReal.div_le_of_le_mul ?_
          rw [← ENNReal.ofReal_toReal hεt, ← ENNReal.ofReal_mul hεr.le]
          exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hCM)
  have hK' : ∀ s t, Tendsto (fun n => ∑ i, ∫ y, (c n i * f s y - ∫ y', c n i * f s y' ∂P n i) *
      (c n i * f t y - ∫ y', c n i * f t y' ∂P n i) ∂P n i) atTop (𝓝 (K s t)) := by
    intro s t
    refine (hK s t).congr fun n => Finset.sum_congr rfl fun i _ => ?_
    simp only [integral_const_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  exact exists_weakConv_of_measurelike (Z := fun n i y t => c n i * f t y) (κ := κ) hT hT₀
    (fun n => isPathSeparant_weighted_of_pointwise hsep (c n))
    (fun n i t => (hf t).const_mul _) hX' hf hfF hml hκm hκF hκF2 t₀ hZ2 hZL hκL hL2' hJ' hOP
    hK'

end Example2118

/-! ### Non-vacuity -/

section NonVacuity

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- For a class with at most `N` elements the entropy integral for any measure is at most
`δ ψ₂⁻¹(N)`. -/
theorem measureEntropyIntegral_le_encard (𝓕 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ) (Q : Measure 𝒳)
    (δ : ℝ) : measureEntropyIntegral 𝓕 F Q δ ≤
      ENNReal.ofReal δ * youngInv (psiExp 2) (𝓕.encard : ℝ≥0∞) := by
  calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, youngInv (psiExp 2) (𝓕.encard : ℝ≥0∞) :=
        lintegral_mono fun _ => youngInv_mono _ (ENat.toENNReal_le.2
          (iSup_le fun _ => iSup_le fun hS => iSup_le fun _ => encard_le_encard hS))
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- The bounded function on the one-point index set with value `r`. -/
noncomputable def unitPath (r : ℝ) : LInf Unit :=
  ⟨fun _ => r, memℓp_infty ⟨|r|, by rintro _ ⟨t, rfl⟩; simp⟩⟩

/-- `unitPath r` takes the value `r`. -/
theorem unitPath_apply (r : ℝ) (t : Unit) : unitPath r t = r := rfl

/-- **Non-vacuity of Example 2.11.8, Example 2.11.7 and Lemma 2.11.6.** For any probability
law `Q` on `ℝ` and any measurable `g` with `|g| ≤ 1`, the weights `c_{ni} = n^{-1/2}`
(`i ≤ n`), the one-element class `{g}` with envelope `1` and the index set `Unit` satisfy all
hypotheses of `exists_weakConv_weightedEmpirical`; its conclusion is the central limit theorem
`n^{-1/2} ∑ᵢ (g(Xᵢ) − Q g) ⇝ N(0, Var_Q g)`, nondegenerate unless `g` is `Q`-a.s. constant.
For a one-element class the entropy hypotheses, and hence the conclusion of Lemma 2.11.6, are
trivial (every packing number is `1`); the example shows the remaining hypotheses can hold
together with a nontrivial conclusion, not that the entropy machinery is exercised. -/
theorem exists_weakConv_weightedEmpirical_example (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {g : ℝ → ℝ} (hg : Measurable g) (hg1 : ∀ y, |g y| ≤ 1) :
    ∃ ν : Measure (LInf Unit), IsProbabilityMeasure ν ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Q)
        (fun n x => unitPath (∑ i, (√(n : ℝ))⁻¹ * (g (x i) - ∫ y, g y ∂Q))) atTop ν ∧
      ∀ k (c : Fin k → Unit) (h : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, h (coordVec c z) ∂ν = ∫ v, h v ∂(ProbabilityTheory.multivariateGaussian 0
          (Matrix.of fun _ _ => ∫ y, (g y - ∫ y', g y' ∂Q) * (g y - ∫ y', g y' ∂Q) ∂Q)) := by
  set c : ∀ n, Fin n → ℝ := fun n _ => (√(n : ℝ))⁻¹ with hcdef
  have hc2 : ∀ n (i : Fin n), c n i ^ 2 = (n : ℝ)⁻¹ := fun n i => by
    rw [hcdef, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : ∀ n (a : ℝ), ∑ i : Fin n, c n i ^ 2 * a ≤ |a| := fun n a => by
    simp only [hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
      exact le_abs_self a
  have hsum1 : ∀ n, 1 ≤ n → ∀ a : ℝ, ∑ i : Fin n, c n i ^ 2 * a = a := fun n hn a => by
    simp only [hc2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)),
      one_mul]
  have hT : TotallyBounded (univ : Set Unit) := (Set.toFinite _).totallyBounded
  set V : ℝ := ∫ y, (g y - ∫ y', g y' ∂Q) * (g y - ∫ y', g y' ∂Q) ∂Q
  have key := exists_weakConv_weightedEmpirical (T := Unit) (m := fun n => n)
    (P := fun n _ => Q) (c := c) (f := fun _ => g) (F := fun _ => 1)
    (X := fun n x => unitPath (∑ i, (√(n : ℝ))⁻¹ * (g (x i) - ∫ y, g y ∂Q)))
    (K := fun _ _ => V) hT Set.countable_univ
    (fun t => ⟨fun _ => (), fun _ => mem_univ _, by simp, fun y => by simp⟩)
    (fun n x t => by simp [unitPath_apply, hcdef]) (fun _ => hg) measurable_const
    (fun _ y => hg1 y) (fun _ _ => memLp_const 1) ?hc ⟨1, fun n => ?_⟩ ?hUI ?hL2 ?hJ ?hK
  · exact Exists.imp (fun ν h => ⟨h.1, h.2.2.1, h.2.2.2.1⟩) key
  case hc =>
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      exact this
    filter_upwards [(tendsto_order.1 h0).2 ε hε] with n hn i
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact hn.le
  · refine (hsum n _).trans (le_of_eq ?_)
    simp
  case hUI =>
    intro ε hε
    refine ⟨1, Eventually.of_forall fun n => ?_⟩
    simp [hε.le]
  case hL2 =>
    intro δ _ _ _
    simp
  case hJ =>
    intro ε hε
    set L := youngInv (psiExp 2) ((range fun _ : Unit => g).encard : ℝ≥0∞)
    have hL : L ≠ ⊤ := by
      have h1 : (range fun _ : Unit => g).encard = 1 := by
        rw [range_const, encard_singleton]
      simp only [L, h1, ENat.toENNReal_one]
      exact youngInv_psiExp_two_one_ne_top
    have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal δ * L) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hL)
    obtain ⟨δ₀, hδ₀, hδ₀pos⟩ :=
      ((hlim.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨δ₀, hδ₀pos, fun k y w =>
      (measureEntropyIntegral_le_encard _ _ _ _).trans hδ₀⟩
  case hK =>
    intro s t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hsum1 n hn V).symm

end NonVacuity

end EmpiricalProcess
