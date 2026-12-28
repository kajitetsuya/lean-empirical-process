/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.IndependentProcessesCLT
import EmpiricalProcess.Donsker.UniformEntropyDonsker

/-!
# Classes of functions changing with `n` (Theorem 2.11.24)

van der Vaart and Wellner (2023), §2.11.3 "Changing Classes of Functions" (pp. 311–312):
Theorem 2.11.24 (uniform entropy) and Example 2.11.26, for i.i.d. observations `X₁, X₂, …` with
law `P` and classes `𝓕ₙ = {f_{n,t} : t ∈ T}` indexed by a fixed semimetric space `(T, ρ)`. The
application to the localized criterion processes of M-estimators (§3.2.2, p. 400; proof of
Theorem 3.2.10, p. 401) is in `EmpiricalProcess.Statistics.ArgmaxChangingClasses`. The processes
`𝔾ₙ f_{n,t}` are the sums of the triangular array
`Z_{ni}(t) = f_{n,t}(Xᵢ)/√n` (`changingClassArray`, p. 311), so the library's Theorem 2.11.1
(`Donsker/IndependentProcessesCLT.lean`) applies.

## Main declarations

* `asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`: **Theorem 2.11.24,
  asymptotic equicontinuity** in probability (hence asymptotic tightness when `T` is totally
  bounded; total boundedness is not used for the equicontinuity).
* `exists_weakConv_changingClasses_of_uniformEntropy`: **Theorem 2.11.24**: weak convergence in
  `ℓ^∞(T)` to a tight Borel law with marginals `N(0, K)` and uniformly continuous paths, when
  the covariances `P f_{n,s} f_{n,t} − P f_{n,s} P f_{n,t}` converge to `K`.
  `ChangingClassUniformEntropy` bundles the hypotheses
  (`ChangingClassUniformEntropy.exists_weakConv`).
* `tendsto_uniformEntropyIntegral_of_vcSubgraph_le`: **Example 2.11.26** (VC-subgraph classes of
  bounded index satisfy the uniform entropy condition).
* `tendsto_lintegral_sqDev_of_changingClasses`: the uniform law of large numbers in mean for the
  squared differences of changing classes, under the Lindeberg condition of (2.11.23) and a
  bounded `J(1, 𝓕ₙ | Fₙ)`; with `tendsto_measure_dist_pathVec_changingClassArray` it proves the
  hypothesis `θₙ → 0` of the library's Theorem 2.11.1 in this setting.
* `tendsto_measure_coveringIntegral_of_uniformEntropy` (with the per-sample bound
  `coveringIntegral_image_evalVec_le`): the random entropy condition (2.11.2) from the uniform
  entropy condition (the proof on p. 312).

## Hypotheses and deviations (the library's own conventions)

* The uniform entropy integral is `uniformEntropyIntegral` (`Maximal/UniformEntropy.lean`):
  packing numbers, `ψ₂⁻¹(m) = √log(1 + m)`, and the supremum over the empirical measures (a
  subfamily of the book's finitely discrete `Q`); as in the book's Theorem 2.11.24 the supremum
  is outside the integral. Since `D(ε) ≤ N(ε/2)` and `√log(1 + N) ≤ √log 2 + √log N` (`N ≥ 1`),
  `J_lib(δ) ≤ δ √log 2 + 2 J_book(δ/2)`, so the book's condition `J_book(δₙ) → 0` implies the
  library's `J_lib(δₙ) → 0`; this comparison is not formalized.
* (2.11.23): `P* Fₙ² = O(1)` is a bound `‖Fₙ‖_{P,2} ≤ C` for all `n` with `Fₙ` measurable; the
  Lindeberg condition is `P Fₙ² 1{Fₙ > η√n} → 0` (Bochner integral); the third condition is the
  book's with the supremum in `[0, ∞]`. "For every `δₙ ↓ 0`" ranges over nonincreasing sequences
  of positive reals tending to `0`.
* Measurability: the book's `P`-measurability of `𝓕_{n,δ}` and `𝓕²_{n,δ}` is replaced by (i)
  measurability of `x ↦ sup_{ρ(s,t)<δ} |∑ eᵢ (f_{n,s} − f_{n,t})(xᵢ)|` for sign vectors `e`
  (the hypothesis of p. 296 used by the library's Theorem 2.11.1) and (ii) pointwise
  separability: every `f_{n,t}` is a pointwise limit of a sequence in a countable subset of
  `𝓕ₙ`. Pointwise separability is a different condition, not implied by `P`-measurability, so
  the hypotheses here are weaker than the book's except for this measurability replacement.
* **Improvement over the library's Theorem 2.11.1.** `exists_weakConv_of_randomEntropy` assumes
  `θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in probability. For changing classes in the i.i.d. case it
  is derived here from the Lindeberg condition, the `L₂` condition and the uniform entropy
  condition, through a uniform law of large numbers for the squared classes (truncation at
  `η√n`) instead of the book's Hoffmann-Jørgensen argument (p. 298). No hypothesis of
  Theorem 2.11.24 is added.
* The book's reduction "replace `Fₙ` by `Fₙ ∨ 1`" is replaced by the bound
  `(‖Fₙ‖ₙ + 1) J(δ) + δ ψ₂⁻¹(1)` (`coveringIntegral_image_evalVec_le`).

## Not formalized

* Theorem 2.11.25 (bracketing) is not in this file: it is
  `exists_weakConv_changingClasses_of_bracketing` in `EmpiricalProcess.Donsker.BracketingArrays`,
  derived there from Theorem 2.11.9 as in the book (p. 312); under the book's normalized
  bracketing condition it is `exists_weakConv_changingClasses_of_normalizedBracketing` in
  `EmpiricalProcess.Donsker.ChangingClassesNormalized`.
* The comparison `J_lib(δ) ≤ δ √log 2 + 2 J_book(δ/2)` of the entropy integrals.
* The `P`-measurable form of the measurability hypotheses.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section PerSample

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **The random entropy integral of a class at a sample** (proof of Theorem 2.11.24, p. 312:
"Insert the bound on the covering numbers and next make a change of variables"): for a class
`𝓕` with envelope `F` and a sample `y`,
`∫₀^δ ψ₂⁻¹(D(ε, 𝓕, L₂(ℙₙ))) dε ≤ (‖F‖ₙ + 1) J(δ, 𝓕 | F) + δ ψ₂⁻¹(1)`, where the left side is
the covering integral of the sample vectors `(f(yᵢ)/√n)ᵢ`. The book first replaces `Fₙ` by
`Fₙ ∨ 1`; here the cases `‖F‖ₙ ≥ 1` (change of variables), `0 < ‖F‖ₙ < 1` (the integrand is
nonincreasing) and `‖F‖ₙ = 0` (all sample vectors vanish, which gives the term `δ ψ₂⁻¹(1)`) are
treated separately; the form of the bound is the library's own. -/
theorem coveringIntegral_image_evalVec_le {𝓕 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hFm : Measurable F)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (h𝓕F : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ}
    (y : Fin n → 𝒳) (δ : ℝ≥0) :
    coveringIntegral (psiExp 2) (evalVec y '' 𝓕) δ ≤
      (eLpNorm F 2 (empiricalMeasure y) + 1) * uniformEntropyIntegral 𝓕 F δ +
        youngInv (psiExp 2) 1 * ENNReal.ofReal δ := by
  set Q := empiricalMeasure y
  set N := eLpNorm F 2 Q with hNdef
  have hNt : N ≠ ⊤ := eLpNorm_empiricalMeasure_ne_top y hFm
  have hnorm : ∀ f ∈ 𝓕, ‖evalVec y f‖ₑ ≤ N := fun f hf => by
    rw [enorm_evalVec y (h𝓕m f hf)]
    exact eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs]; exact h𝓕F f hf z
  rcases eq_or_ne N 0 with hN0 | hN0
  · -- all sample vectors vanish
    have hsub : evalVec y '' 𝓕 ⊆ {0} := by
      rintro _ ⟨f, hf, rfl⟩
      exact eNorm_eq_zero.1 (le_antisymm ((hnorm f hf).trans hN0.le) bot_le)
    have hpk : ∀ ε : ℝ≥0, (Metric.packingNumber ε (evalVec y '' 𝓕) : ℝ≥0∞) ≤ 1 := by
      intro ε
      have h1 : Metric.packingNumber ε (evalVec y '' 𝓕) ≤ 1 :=
        (Metric.packingNumber_le_encard_self _).trans
          ((Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]))
      exact_mod_cast h1
    refine le_trans ?_ le_add_self
    unfold coveringIntegral
    calc ∫⁻ ε in Ioc (0 : ℝ) δ, youngInv (psiExp 2)
          (Metric.packingNumber ε.toNNReal (evalVec y '' 𝓕))
        ≤ ∫⁻ _ in Ioc (0 : ℝ) δ, youngInv (psiExp 2) 1 :=
          lintegral_mono fun ε => youngInv_mono _ (hpk _)
      _ = youngInv (psiExp 2) 1 * ENNReal.ofReal δ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  -- the change of variables `ε = u ‖F‖ₙ`
  set c := N.toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hN0 hNt
  set s := (δ : ℝ) / c with hsdef
  have hδc : ((δ : ℝ≥0) : ℝ) = c * s := by rw [hsdef]; field_simp
  have hcov : coveringIntegral (psiExp 2) (evalVec y '' 𝓕) δ ≤
      N * sampleEntropyIntegral 𝓕 F y s := by
    unfold coveringIntegral
    rw [hδc, setLIntegral_Ioc_mul_left hc, hcdef, ENNReal.ofReal_toReal hNt]
    unfold sampleEntropyIntegral
    refine mul_le_mul_right (lintegral_mono fun u => youngInv_mono _ (ENat.toENNReal_le.2 ?_)) _
    rw [mul_comm u]
    exact packingNumber_image_evalVec_le y h𝓕m _
  refine le_trans ?_ le_self_add
  refine hcov.trans ?_
  have hJ : sampleEntropyIntegral 𝓕 F y δ ≤ uniformEntropyIntegral 𝓕 F δ :=
    sampleEntropyIntegral_le_uniform 𝓕 F y hN0 δ
  rcases le_or_gt 1 c with hc1 | hc1
  · -- `‖F‖ₙ ≥ 1`: `s ≤ δ`
    have hs : s ≤ δ := by
      rw [hsdef, div_le_iff₀ hc]
      nlinarith [δ.coe_nonneg]
    calc N * sampleEntropyIntegral 𝓕 F y s ≤ N * uniformEntropyIntegral 𝓕 F δ :=
          mul_le_mul_right ((sampleEntropyIntegral_mono 𝓕 F y hs).trans hJ) _
      _ ≤ (N + 1) * uniformEntropyIntegral 𝓕 F δ := by gcongr; exact le_self_add
  · -- `0 < ‖F‖ₙ < 1`: `J_y(δ/c) ≤ c⁻¹ J_y(δ)`
    have ha : 1 ≤ c⁻¹ := by rw [le_inv_comm₀ one_pos hc, inv_one]; exact hc1.le
    have h1 := sampleEntropyIntegral_mul_le 𝓕 F y ha δ
    have hsa : c⁻¹ * (δ : ℝ) = s := by rw [hsdef, div_eq_inv_mul]
    rw [hsa] at h1
    have hNc : N * ENNReal.ofReal c⁻¹ = 1 := by
      rw [ENNReal.ofReal_inv_of_pos hc, hcdef, ENNReal.ofReal_toReal hNt]
      exact ENNReal.mul_inv_cancel hN0 hNt
    calc N * sampleEntropyIntegral 𝓕 F y s
        ≤ N * (ENNReal.ofReal c⁻¹ * sampleEntropyIntegral 𝓕 F y δ) := mul_le_mul_right h1 _
      _ = sampleEntropyIntegral 𝓕 F y δ := by rw [← mul_assoc, hNc, one_mul]
      _ ≤ (N + 1) * uniformEntropyIntegral 𝓕 F δ :=
          hJ.trans (le_mul_of_one_le_left bot_le le_add_self)

/-- **Countable reduction of the squared-difference deviation**: if `f, g` are pointwise limits
of sequences in `𝓖` dominated by an envelope `F ∈ L₂(P)`, then
`|ℙₙ(f − g)² − P(f − g)²| ≤ sup_{f', g' ∈ 𝓖} |ℙₙ(f' − g')² − P(f' − g')²|` (dominated convergence
for `P`). This is how the library replaces the book's `P`-measurability of `𝓕²_{n,δ}` (p. 312). -/
theorem enorm_sqDev_le_of_tendsto (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P) {f g : 𝒳 → ℝ}
    {a b : ℕ → 𝒳 → ℝ} (ha𝓖 : ∀ k, a k ∈ 𝓖) (hb𝓖 : ∀ k, b k ∈ 𝓖)
    (ham : ∀ k, Measurable (a k)) (hbm : ∀ k, Measurable (b k))
    (haF : ∀ k z, |a k z| ≤ F z) (hbF : ∀ k z, |b k z| ≤ F z)
    (ha : ∀ z, Tendsto (fun k => a k z) atTop (𝓝 (f z)))
    (hb : ∀ z, Tendsto (fun k => b k z) atTop (𝓝 (g z))) {n : ℕ} (y : Fin n → 𝒳) :
    ‖(n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 - ∫ z, (f z - g z) ^ 2 ∂P‖ₑ ≤ sqDev P 𝓖 y := by
  have hsum : Tendsto (fun k => (n : ℝ)⁻¹ * ∑ i, (a k (y i) - b k (y i)) ^ 2) atTop
      (𝓝 ((n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2)) :=
    (tendsto_finsetSum _ fun i _ => ((ha (y i)).sub (hb (y i))).pow 2).const_mul _
  have hint : Tendsto (fun k => ∫ z, (a k z - b k z) ^ 2 ∂P) atTop
      (𝓝 (∫ z, (f z - g z) ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 4 * F z ^ 2)
      (fun k => (((ham k).sub (hbm k)).pow_const 2).aestronglyMeasurable)
      (hF2.integrable_sq.const_mul 4) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ((ha z).sub (hb z)).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_sub_le_four_mul_sq (haF k z) (hbF k z)
  have hlim := (hsum.sub hint).eNorm
  refine le_of_tendsto' hlim fun k => ?_
  exact le_iSup₂_of_le (a k) (ha𝓖 k) (le_iSup₂_of_le (b k) (hb𝓖 k) le_rfl)

omit [MeasurableSpace 𝒳] in
/-- The sample `L₂` distance through sample vectors: `‖v_f − v_g‖² = ℙₙ(f − g)²`. -/
theorem dist_evalVec_sq {n : ℕ} (y : Fin n → 𝒳) (f g : 𝒳 → ℝ) :
    dist (evalVec y f) (evalVec y g) ^ 2 = (n : ℝ)⁻¹ * ∑ i, (f (y i) - g (y i)) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalVec_apply, evalVec_apply, Real.dist_eq, sq_abs, ← mul_sub, mul_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]

end PerSample

/-! ### The uniform law of large numbers for changing classes -/

section ULLN

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `P(4F² 1{F > M}) = 4 P(F² 1{F > M})`, the tail of `sqTail` in the book's form. -/
theorem lintegral_sqTail_eq (P : Measure 𝒳) {F : 𝒳 → ℝ} (hF2 : MemLp F 2 P) (M : ℝ) :
    ∫⁻ z, ENNReal.ofReal (sqTail F M z) ∂P =
      ENNReal.ofReal (4 * ∫ z, {x : ℝ | M < x}.indicator (fun x => x ^ 2) (F z) ∂P) := by
  have hpt : ∀ z, sqTail F M z = 4 * {x : ℝ | M < x}.indicator (fun x => x ^ 2) (F z) := by
    intro z
    by_cases hz : M < F z
    · simp [sqTail, hz]
    · simp [sqTail, hz]
  have hint : Integrable (fun z => {x : ℝ | M < x}.indicator (fun x => x ^ 2) (F z)) P := by
    refine hF2.integrable_sq.mono ?_ (Eventually.of_forall fun z => ?_)
    · exact (((measurable_id.pow_const 2).indicator (measurableSet_Ioi (a := M))).comp_aemeasurable
        hF2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _),
        Real.norm_of_nonneg (sq_nonneg _)]
      exact indicator_le_self' (fun _ _ => sq_nonneg _) _
  simp_rw [hpt]
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul 4)
    (Eventually.of_forall fun z => mul_nonneg (by norm_num)
      (indicator_nonneg (fun _ _ => sq_nonneg _) _))]

/-- `P(F + 1)² ≤ 2 ‖F‖²_{P,2} + 2` for a probability measure `P`. -/
theorem lintegral_ofReal_add_one_sq_le (P : Measure 𝒳) [IsProbabilityMeasure P] {F : 𝒳 → ℝ}
    (hFm : Measurable F) {C : ℝ≥0∞} (hF : eLpNorm F 2 P ≤ C) :
    ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P ≤ 2 * C ^ 2 + 2 := by
  have hq : Measurable fun z => ‖F z‖ₑ ^ (2 : ℝ) := hFm.eNorm.pow_const _
  have hpt : ∀ z, ENNReal.ofReal ((F z + 1) ^ 2) ≤ 2 * ‖F z‖ₑ ^ (2 : ℝ) + 2 := by
    intro z
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.norm_eq_abs, Real.rpow_two, sq_abs,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by rw [ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (F z - 1)])
  have hL : ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂P ≤ C ^ 2 := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hFm.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat] at h
    have h2 := ENNReal.rpow_le_rpow (h ▸ hF) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.rpow_two] at h2
    exact h2
  calc ∫⁻ z, ENNReal.ofReal ((F z + 1) ^ 2) ∂P ≤ ∫⁻ z, (2 * ‖F z‖ₑ ^ (2 : ℝ) + 2) ∂P :=
        lintegral_mono hpt
    _ = 2 * ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂P + 2 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hq, lintegral_const,
          measure_univ, mul_one]
    _ ≤ 2 * C ^ 2 + 2 := by gcongr

/-- **The uniform law of large numbers for squared differences, classes changing with `n`**
(the step "`θₙ → 0`" of the proof of Theorem 2.11.1, p. 298, as used for Theorem 2.11.24,
p. 312, in the i.i.d. case): let `𝓖ₙ` be countable classes of measurable functions with
envelopes `Fₙ ≥ 0`, `‖Fₙ‖_{P,2} ≤ C`, the Lindeberg condition `P Fₙ² 1{Fₙ > η√n} → 0` for every
`η > 0` (the second condition of (2.11.23), p. 311), and `J(1, 𝓖ₙ | Fₙ) ≤ B < ∞` eventually.
Then `E sup_{f, g ∈ 𝓖ₙ} |ℙₙ(f − g)² − P(f − g)²| → 0`.

The book obtains `θₙ → 0` from Hoffmann-Jørgensen's inequality for general triangular arrays;
here, in the i.i.d. case, the bound of `lintegral_sup_sq_sub_le` (truncation at `M = η√n`,
symmetrization, and the entropy bound for the truncated squares
`lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy`) gives
`E sup ≤ 64 K η B (1 + P(Fₙ + 1)²) + 8 P Fₙ² 1{Fₙ > η√n}`. -/
theorem tendsto_lintegral_sqDev_of_changingClasses (P : Measure 𝒳) [IsProbabilityMeasure P]
    {𝓖 : ℕ → Set (𝒳 → ℝ)} (h𝓖c : ∀ n, (𝓖 n).Countable)
    (h𝓖m : ∀ n, ∀ f ∈ 𝓖 n, Measurable f) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hF0 : ∀ n z, 0 ≤ F n z) (h𝓖F : ∀ n, ∀ f ∈ 𝓖 n, ∀ z, |f z| ≤ F n z) {C : ℝ≥0}
    (hFb : ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hJ : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ B) :
    Tendsto (fun n => ∫⁻ y, sqDev P (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P)) atTop (𝓝 0) := by
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)
  set K : ℝ≥0∞ := (rademacherConst : ℝ≥0∞)
  set D : ℝ≥0∞ := 2 * (C : ℝ≥0∞) ^ 2 + 2
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.coe_ne_top), by norm_num⟩
  set Cst : ℝ≥0∞ := 2 * (K * (2 * B) * (1 + D))
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (by norm_num) hB))
    (ENNReal.add_ne_top.2 ⟨by norm_num, hD⟩))
  have hg : Tendsto (fun η : ℝ => ENNReal.ofReal (16 * η) * Cst) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal (16 * η)) (𝓝 0) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((continuous_const_mul (16 : ℝ)).tendsto 0)
      simpa using this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hCst)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hηε, hη0⟩ := (((hg.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
    (gt_mem_nhds hε2)).and self_mem_nhdsWithin).exists
  have hη : (0 : ℝ) < η := hη0
  -- the tail term
  have htail : Tendsto (fun n : ℕ => 2 * ∫⁻ z, ENNReal.ofReal (sqTail (F n) (η * Real.sqrt n) z)
      ∂P) atTop (𝓝 0) := by
    simp_rw [lintegral_sqTail_eq P (hF2 _)]
    have h1 := ENNReal.tendsto_ofReal (((hLind η hη).const_mul 4))
    rw [mul_zero, ENNReal.ofReal_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 htail) (ε / 2) hε2, hJ, eventually_gt_atTop 0]
    with n hn1 hnJ hn
  set M : ℝ := η * Real.sqrt n with hM
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hM0 : 0 < M := mul_pos hη hsqrt
  set J := uniformEntropyIntegral (𝓖 n) (F n) 1
  set C' : ℝ≥0∞ := K * (2 * ENNReal.ofReal (16 * M) * J) with hC'
  have hCy : ∀ y : Fin n → 𝒳,
      ∫⁻ e, symmetrizedSup (sqTruncClass (𝓖 n) (F n) M) n (y, e) ∂(rademacherMeasure n) ≤
        ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal ((F n (y i) + 1) ^ 2))) := by
    intro y
    calc _ ≤ _ := lintegral_symmetrizedSup_sqTruncClass_le_uniformEntropy (hFm n) (h𝓖m n)
          (h𝓖F n) hM0 hn y
      _ = ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * eLpNorm (F n) 2 (empiricalMeasure y)) := by
          rw [hC']; ring
      _ ≤ ENNReal.ofReal (Real.sqrt n)⁻¹ * (C' * (1 + (n : ℝ≥0∞)⁻¹ *
            ∑ i, ENNReal.ofReal ((F n (y i) + 1) ^ 2))) := by
          gcongr
          exact eLpNorm_empiricalMeasure_le_one_add y (hFm n) (hF0 n)
      _ = _ := by ring
  have hs : ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (Real.sqrt n) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hsqrt.le), inv_mul_cancel₀ hsqrt.ne',
      ENNReal.ofReal_one]
  have hscale : ENNReal.ofReal (Real.sqrt n)⁻¹ * C' = K * (2 * ENNReal.ofReal (16 * η) * J) := by
    rw [hC', hM, show 16 * (η * Real.sqrt n) = 16 * η * Real.sqrt n by ring,
      ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (K * (2 * (ENNReal.ofReal (16 * η) * ENNReal.ofReal (Real.sqrt n)) * J))
        = K * (2 * ENNReal.ofReal (16 * η) * J) *
          (ENNReal.ofReal (Real.sqrt n)⁻¹ * ENNReal.ofReal (Real.sqrt n)) := by ring
      _ = _ := by rw [hs, mul_one]
  have hDn : ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P ≤ D :=
    lintegral_ofReal_add_one_sq_le P (hFm n) (hFb n)
  calc ∫⁻ y, sqDev P (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P)
      ≤ 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
          (C' + C' * ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) +
        2 * ∫⁻ z, ENNReal.ofReal (sqTail (F n) M z) ∂P :=
        lintegral_sup_sq_sub_le P (h𝓖c n) (h𝓖m n) (hFm n) (hF2 n) (h𝓖F n) hn hCy
    _ ≤ ENNReal.ofReal (16 * η) * Cst + ε / 2 := by
        refine add_le_add ?_ hn1
        calc 2 * (ENNReal.ofReal (Real.sqrt n)⁻¹ *
              (C' + C' * ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P))
            = 2 * ((ENNReal.ofReal (Real.sqrt n)⁻¹ * C') *
              (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) := by ring
          _ = 2 * (K * (2 * ENNReal.ofReal (16 * η) * J) *
              (1 + ∫⁻ z, ENNReal.ofReal ((F n z + 1) ^ 2) ∂P)) := by rw [hscale]
          _ ≤ 2 * (K * (2 * ENNReal.ofReal (16 * η) * B) * (1 + D)) := by gcongr
          _ = ENNReal.ofReal (16 * η) * Cst := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add hηε.le le_rfl
    _ = ε := ENNReal.add_halves ε

end ULLN

/-! ### The i.i.d. array of a changing class -/

section IID

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*}

/-- The triangular array `Z_{ni}(x, t) = f_{n,t}(x)/√n` of §2.11.3 (p. 311: "This situation fits
in the general set-up of this section upon setting `Z_{ni}(t) = f_{n,t}(Xᵢ)/√n`"), with
`m_n = n`, `𝒳ₙ = 𝒳` and `P_{ni} = P` in the setting of `Donsker/IndependentProcesses.lean`. -/
noncomputable def changingClassArray (f : ℕ → T → 𝒳 → ℝ) (n : ℕ) : Fin n → 𝒳 → T → ℝ :=
  fun _ y t => (Real.sqrt n)⁻¹ * f n t y

variable [PseudoMetricSpace T]

omit [MeasurableSpace 𝒳] [PseudoMetricSpace T] in
/-- The sample paths of the array are the sample vectors of the class: `dₙ` is the `L₂(ℙₙ)`
distance of `f_{n,s}` and `f_{n,t}` (p. 312). -/
theorem range_pathVec_changingClassArray (f : ℕ → T → 𝒳 → ℝ) (n : ℕ) (x : Fin n → 𝒳) :
    range (pathVec (changingClassArray f n) x) = evalVec x '' range (f n) := by
  rw [← range_comp]
  rfl

omit [PseudoMetricSpace T] in
/-- **The entropy condition (2.11.2) from the uniform entropy condition** (proof of
Theorem 2.11.24, p. 312): if `‖Fₙ‖_{P,2} ≤ C` and `J(δₙ, 𝓕ₙ | Fₙ) → 0` for every `δₙ ↓ 0`, then
`∫₀^{δₙ} ψ₂⁻¹(D(ε, T, dₙ)) dε → 0` in outer probability for every `δₙ ↓ 0`. The book bounds the
random entropy integral by `J(δₙ) ‖Fₙ‖ₙ` after replacing `Fₙ` by `Fₙ ∨ 1`; here
`coveringIntegral_image_evalVec_le` gives `(‖Fₙ‖ₙ + 1) J(δₙ) + δₙ ψ₂⁻¹(1)` and Markov's
inequality with `E ‖Fₙ‖ₙ ≤ ‖Fₙ‖_{P,2}` concludes. -/
theorem tendsto_measure_coveringIntegral_of_uniformEntropy (P : Measure 𝒳)
    [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ} (hfm : ∀ n t, Measurable (f n t))
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hfF : ∀ n t z, |f n t z| ≤ F n z)
    {C : ℝ≥0} (hFb : ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (changingClassArray f n) x)) (δ n)})
      atTop (𝓝 0) := by
  set ψ1 := youngInv (psiExp 2) 1
  have hψ1 : ψ1 ≠ ⊤ := by
    simp only [ψ1]
    rw [youngInv_psiExp one_le_two ENNReal.one_ne_top]
    exact ENNReal.ofReal_ne_top
  have hη2 : ENNReal.ofReal (η / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hη)).ne'
  set Jn := fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)
  have hJn : Tendsto Jn atTop (𝓝 0) := hJ δ hδa hδp hδ0
  have hg : Tendsto (fun n => Jn n * ((C : ℝ≥0∞) + 1) / ENNReal.ofReal (η / 2)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const hJn
      (b := (C : ℝ≥0∞) + 1)
      (Or.inr (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))) (Or.inr hη2)
    simpa using this
  have hψδ : Tendsto (fun n => ψ1 * ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (δ n : ℝ)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (NNReal.tendsto_coe.2 hδ0)
      simpa using this
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hψ1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hψδ) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη)), eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P
  set c : (Fin n → 𝒳) → ℝ≥0∞ := fun x => eLpNorm (F n) 2 (empiricalMeasure x)
  have hcm : Measurable c := measurable_eLpNorm_empiricalMeasure (hFm n) n
  have hsub : {x | ENNReal.ofReal η <
      coveringIntegral (psiExp 2) (range (pathVec (changingClassArray f n) x)) (δ n)} ⊆
      {x | ENNReal.ofReal (η / 2) ≤ (c x + 1) * Jn n} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rw [range_pathVec_changingClassArray] at hx
    have hb := coveringIntegral_image_evalVec_le (𝓕 := range (f n)) (hFm n)
      (by rintro _ ⟨t, rfl⟩; exact hfm n t) (by rintro _ ⟨t, rfl⟩; exact hfF n t) x (δ n)
    by_contra hcon
    push Not at hcon
    have hψt : ψ1 * ENNReal.ofReal (δ n : ℝ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
    have : ENNReal.ofReal η < ENNReal.ofReal η := by
      calc ENNReal.ofReal η < _ := hx
        _ ≤ (c x + 1) * Jn n + ψ1 * ENNReal.ofReal (δ n : ℝ) := hb
        _ < ENNReal.ofReal (η / 2) + ψ1 * ENNReal.ofReal (δ n : ℝ) :=
            ENNReal.add_lt_add_right hψt hcon
        _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add le_rfl hn
        _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
    exact lt_irrefl _ this
  have hgm : Measurable fun x => (c x + 1) * Jn n := (hcm.add_const 1).mul_const _
  calc Pn _ ≤ Pn {x | ENNReal.ofReal (η / 2) ≤ (c x + 1) * Jn n} := measure_mono hsub
    _ ≤ (∫⁻ x, (c x + 1) * Jn n ∂Pn) / ENNReal.ofReal (η / 2) :=
        meas_ge_le_lintegral_div hgm.aemeasurable hη2 ENNReal.ofReal_ne_top
    _ ≤ Jn n * ((C : ℝ≥0∞) + 1) / ENNReal.ofReal (η / 2) := by
        gcongr
        rw [lintegral_mul_const _ (hcm.add_const 1), lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one, mul_comm]
        gcongr
        exact (lintegral_eLpNorm_empiricalMeasure_le P (hFm n) hn0).trans (hFb n)

/-- **`θₙ → 0` in outer probability for a changing class** (the step of the proof of
Theorem 2.11.1, p. 298, in the setting of Theorem 2.11.24): if
`sup_{ρ(s,t)<δₙ} P(f_{n,s} − f_{n,t})² → 0` for every `δₙ ↓ 0` (the third condition of
(2.11.23)), every `f_{n,t}` is a pointwise limit of a sequence in a countable `𝓖ₙ ⊆ 𝓕ₙ`, and
`E sup_{f, g ∈ 𝓖ₙ} |(ℙₙ − P)(f − g)²| → 0` (`tendsto_lintegral_sqDev_of_changingClasses`), then
`θₙ = sup_{ρ(s,t)<δₙ} dₙ(s, t) → 0` in outer probability for every `δₙ ↓ 0`:
`dₙ²(s, t) = ℙₙ(f_{n,s} − f_{n,t})² ≤ P(f_{n,s} − f_{n,t})² + sup_{𝓖ₙ} |(ℙₙ − P)(f − g)²|`. -/
theorem tendsto_measure_dist_pathVec_changingClassArray (P : Measure 𝒳)
    [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ} (hfm : ∀ n t, Measurable (f n t))
    {F : ℕ → 𝒳 → ℝ} (hF2 : ∀ n, MemLp (F n) 2 P) (hfF : ∀ n t z, |f n t z| ≤ F n z)
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    {𝓖 : ℕ → Set (𝒳 → ℝ)} (h𝓖 : ∀ n, 𝓖 n ⊆ range (f n)) (h𝓖c : ∀ n, (𝓖 n).Countable)
    (happrox : ∀ n t, ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖 n) ∧
      ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hdev : Tendsto (fun n => ∫⁻ y, sqDev P (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P)) atTop
      (𝓝 0))
    (δ : ℕ → ℝ≥0) (hδa : Antitone δ) (hδp : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n => Measure.pi (fun _ : Fin n => P) {x | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (changingClassArray f n) x s) (pathVec (changingClassArray f n) x t)})
      atTop (𝓝 0) := by
  have hη2 : (0 : ℝ) < η ^ 2 / 2 := by positivity
  have hη2' : ENNReal.ofReal (η ^ 2 / 2) ≠ 0 := (ENNReal.ofReal_pos.2 hη2).ne'
  have hg : Tendsto (fun n => (∫⁻ y, sqDev P (𝓖 n) y ∂(Measure.pi fun _ : Fin n => P)) /
      ENNReal.ofReal (η ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const hdev (Or.inr hη2')
  have h𝓖m : ∀ n, ∀ g ∈ 𝓖 n, Measurable g := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfm n t
  have h𝓖F : ∀ n, ∀ g ∈ 𝓖 n, ∀ z, |g z| ≤ F n z := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfF n t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hL2 δ hδa hδp hδ0)) (ENNReal.ofReal (η ^ 2 / 2))
    (ENNReal.ofReal_pos.2 hη2)] with n hn
  have hsub : {x : Fin n → 𝒳 | ∃ s t, dist s t < δ n ∧
      η < dist (pathVec (changingClassArray f n) x s) (pathVec (changingClassArray f n) x t)} ⊆
      {x | ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev P (𝓖 n) x} := by
    rintro x ⟨s, t, hst, hlt⟩
    have h1 : η ^ 2 < (n : ℝ)⁻¹ * ∑ i, (f n s (x i) - f n t (x i)) ^ 2 := by
      rw [← dist_evalVec_sq]
      exact pow_lt_pow_left₀ hlt hη.le two_ne_zero
    have h2 : ∫ z, (f n s z - f n t z) ^ 2 ∂P ≤ η ^ 2 / 2 := by
      have := (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))).trans hn
      exact (ENNReal.ofReal_le_ofReal_iff hη2.le).1 this
    obtain ⟨a, ha𝓖, ha⟩ := happrox n s
    obtain ⟨b, hb𝓖, hb⟩ := happrox n t
    have h3 := enorm_sqDev_le_of_tendsto P (hF2 n) ha𝓖 hb𝓖 (fun k => h𝓖m n _ (ha𝓖 k))
      (fun k => h𝓖m n _ (hb𝓖 k)) (fun k => h𝓖F n _ (ha𝓖 k)) (fun k => h𝓖F n _ (hb𝓖 k)) ha hb x
    show ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev P (𝓖 n) x
    refine le_trans ?_ h3
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by
      refine le_trans ?_ (le_abs_self _)
      linarith)
  calc _ ≤ Measure.pi (fun _ : Fin n => P) {x | ENNReal.ofReal (η ^ 2 / 2) ≤ sqDev P (𝓖 n) x} :=
        measure_mono hsub
    _ ≤ _ := meas_ge_le_lintegral_div (measurable_sqDev P (h𝓖c n) (h𝓖m n) n).aemeasurable hη2'
        ENNReal.ofReal_ne_top

omit [PseudoMetricSpace T] in
/-- `∑_{i ≤ n} E(Z_{ni}(s) − Z_{ni}(t))² ≤ P(f_{n,s} − f_{n,t})²` for the i.i.d. array (equality
for `n ≥ 1`). -/
theorem sum_integral_sq_changingClassArray_le (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) (n : ℕ)
    (s t : T) :
    ∑ i : Fin n, ∫ y, (changingClassArray f n i y s - changingClassArray f n i y t) ^ 2 ∂P ≤
      ∫ z, (f n s z - f n t z) ^ 2 ∂P := by
  simp only [changingClassArray]
  have hpt : ∀ y, ((Real.sqrt n)⁻¹ * f n s y - (Real.sqrt n)⁻¹ * f n t y) ^ 2 =
      (n : ℝ)⁻¹ * (f n s y - f n t y) ^ 2 := fun y => by
    rw [← mul_sub, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (integral_nonneg fun z => sq_nonneg _)
    (mul_inv_le_one_of_le₀ le_rfl (Nat.cast_nonneg n))

omit [PseudoMetricSpace T] in
/-- The Lindeberg sums of the i.i.d. array with envelope `Fₙ/√n` are `P Fₙ² 1{Fₙ > η√n}`
(`n ≥ 1`). -/
theorem sum_integral_indicator_changingClassArray (P : Measure 𝒳) (F : ℕ → 𝒳 → ℝ) {n : ℕ}
    (hn : 0 < n) (η : ℝ) :
    ∑ _i : Fin n, ∫ y, {x : ℝ | η < x}.indicator (fun x => x ^ 2) ((Real.sqrt n)⁻¹ * F n y) ∂P =
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hpt : ∀ a : ℝ, {x : ℝ | η < x}.indicator (fun x => x ^ 2) ((Real.sqrt n)⁻¹ * a) =
      (n : ℝ)⁻¹ * {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) a := by
    intro a
    have hiff : η < (Real.sqrt n)⁻¹ * a ↔ η * Real.sqrt n < a := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hs]
    by_cases h : η * Real.sqrt n < a
    · rw [indicator_of_mem (show (Real.sqrt n)⁻¹ * a ∈ {x : ℝ | η < x} from hiff.2 h),
        indicator_of_mem (show a ∈ {x : ℝ | η * Real.sqrt n < x} from h), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    · rw [indicator_of_notMem (show (Real.sqrt n)⁻¹ * a ∉ {x : ℝ | η < x} from
          fun h' => h (hiff.1 h')),
        indicator_of_notMem (show a ∉ {x : ℝ | η * Real.sqrt n < x} from h), mul_zero]
  simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit [PseudoMetricSpace T] in
/-- The covariance sums of the i.i.d. array are `P f_{n,s} f_{n,t} − P f_{n,s} P f_{n,t}`
(`n ≥ 1`). -/
theorem sum_integral_cov_changingClassArray (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) {n : ℕ}
    (hn : 0 < n) (s t : T) :
    ∑ i : Fin n, ∫ y, (changingClassArray f n i y s - ∫ y', changingClassArray f n i y' s ∂P) *
      (changingClassArray f n i y t - ∫ y', changingClassArray f n i y' t ∂P) ∂P =
      ∫ z, (f n s z - ∫ z', f n s z' ∂P) * (f n t z - ∫ z', f n t z' ∂P) ∂P := by
  simp only [changingClassArray, integral_const_mul]
  have hpt : ∀ y, ((Real.sqrt n)⁻¹ * f n s y - (Real.sqrt n)⁻¹ * ∫ y', f n s y' ∂P) *
      ((Real.sqrt n)⁻¹ * f n t y - (Real.sqrt n)⁻¹ * ∫ y', f n t y' ∂P) =
      (n : ℝ)⁻¹ * ((f n s y - ∫ y', f n s y' ∂P) * (f n t y - ∫ y', f n t y' ∂P)) := fun y => by
    rw [← mul_sub, ← mul_sub, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp_rw [hpt, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit [PseudoMetricSpace T] in
/-- The empirical process `𝔾ₙ f_{n,t}` is the centered sum of the i.i.d. array. -/
theorem sum_changingClassArray_sub (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) (n : ℕ)
    (x : Fin n → 𝒳) (t : T) :
    ∑ i, (changingClassArray f n i (x i) t - ∫ y, changingClassArray f n i y t ∂P) =
      (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P) := by
  simp only [changingClassArray, integral_const_mul, ← mul_sub, Finset.mul_sum]

/-- **Theorem 2.11.24, asymptotic equicontinuity** (van der Vaart and Wellner (2023), §2.11.3,
pp. 311–312; proof p. 312 through Theorem 2.11.1). Let `X₁, X₂, …` be i.i.d. with law `P` on `𝒳`
and, for each `n`, let `𝓕ₙ = {f_{n,t} : t ∈ T}` be a class of measurable functions indexed by a
semimetric space `(T, ρ)`, with measurable envelopes `Fₙ` (`|f_{n,t}| ≤ Fₙ`). Assume:
* (2.11.23, p. 311) `‖Fₙ‖_{P,2} ≤ C` for all `n`; `P Fₙ² 1{Fₙ > η√n} → 0` for every `η > 0`;
  `sup_{ρ(s,t)<δₙ} P(f_{n,s} − f_{n,t})² → 0` for every `δₙ ↓ 0`;
* (uniform entropy) `J(δₙ, 𝓕ₙ | Fₙ) → 0` for every `δₙ ↓ 0`, with the library's uniform
  entropy integral `uniformEntropyIntegral` (packing numbers, `ψ₂⁻¹(m) = √log(1 + m)`, the
  supremum over empirical measures; implied by the book's condition, see the module docstring);
* (measurability, replacing the book's `P`-measurability of `𝓕_{n,δ}` and `𝓕²_{n,δ}`) the maps
  `x ↦ sup_{ρ(s,t)<δ} |∑ eᵢ (f_{n,s} − f_{n,t})(xᵢ)|` are measurable for every sign vector `e`
  (the hypothesis of p. 296), and every `f_{n,t}` is a pointwise limit of a sequence in a
  countable subset of `𝓕ₙ` (not implied by `P`-measurability: this is the one place where the
  hypotheses are not weaker than the book's).
Then `𝔾ₙ f_{n,t} = n^{-1/2} ∑ᵢ (f_{n,t}(Xᵢ) − P f_{n,t})` is asymptotically uniformly
`ρ`-equicontinuous in probability (hence asymptotically tight in `ℓ^∞(T)` when `T` is totally
bounded, Theorem 1.5.7).

Proof: Theorem 2.11.1 with `θₙ → 0` assumed (`asymptoticallyEquicontinuous_of_randomEntropy`)
for `Z_{ni} = f_{n,t}(Xᵢ)/√n`; the entropy condition (2.11.2) comes from
`tendsto_measure_coveringIntegral_of_uniformEntropy`, and `θₙ → 0` is **proved** here
(`tendsto_measure_dist_pathVec_changingClassArray`) from the uniform law of large numbers
`tendsto_lintegral_sqDev_of_changingClasses`, which uses the Lindeberg condition. The book's
total boundedness of `T` is not needed for this part. -/
theorem asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy
    (P : Measure 𝒳) [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    AsymptoticallyEquicontinuous (fun n => Measure.pi fun _ : Fin n => P) X atTop := by
  rcases isEmpty_or_nonempty T with hTe | hTne
  · -- no pairs of indices
    intro ε η _ hη
    refine ⟨1, one_pos, ?_⟩
    simp only [IsEmpty.exists_iff, ofPred_false, measure_empty, limsup_const]
    exact ENNReal.ofReal_pos.2 hη
  obtain ⟨C, hFb⟩ := hFb
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFb n) ENNReal.coe_lt_top)
  have hF0 : ∀ n z, 0 ≤ F n z := fun n z =>
    (abs_nonneg _).trans (hfF n (Classical.arbitrary T) z)
  choose 𝓖 h𝓖 h𝓖c happrox using hsep
  have h𝓖m : ∀ n, ∀ g ∈ 𝓖 n, Measurable g := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfm n t
  have h𝓖F : ∀ n, ∀ g ∈ 𝓖 n, ∀ z, |g z| ≤ F n z := fun n g hg => by
    obtain ⟨t, rfl⟩ := h𝓖 n hg; exact hfF n t
  -- a uniform bound on `J(1, 𝓖ₙ | Fₙ)`
  obtain ⟨δ₀, hδ₀, hev₀⟩ := exists_pos_eventually_le_of_forall_antitone
    (u := fun n δ => uniformEntropyIntegral (range (f n)) (F n) δ) hJ one_pos
  set δ₁ : ℝ := min (δ₀ : ℝ) 1 with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by exact_mod_cast hδ₀) one_pos
  have hJ1 : ∀ᶠ n in atTop, uniformEntropyIntegral (𝓖 n) (F n) 1 ≤ ENNReal.ofReal δ₁⁻¹ := by
    filter_upwards [hev₀] with n hn
    have ha : 1 ≤ δ₁⁻¹ := by rw [le_inv_comm₀ one_pos hδ₁0, inv_one]; exact min_le_right _ _
    have h1 := uniformEntropyIntegral_mul_le (range (f n)) (F n) ha δ₁
    rw [inv_mul_cancel₀ hδ₁0.ne'] at h1
    calc uniformEntropyIntegral (𝓖 n) (F n) 1
        ≤ uniformEntropyIntegral (range (f n)) (F n) 1 :=
          uniformEntropyIntegral_mono_set (h𝓖 n) (F n) 1
      _ ≤ ENNReal.ofReal δ₁⁻¹ * uniformEntropyIntegral (range (f n)) (F n) δ₁ := h1
      _ ≤ ENNReal.ofReal δ₁⁻¹ * 1 := by
          gcongr
          exact (uniformEntropyIntegral_mono _ _ (min_le_left _ _)).trans hn
      _ = ENNReal.ofReal δ₁⁻¹ := mul_one _
  have hdev := tendsto_lintegral_sqDev_of_changingClasses P h𝓖c h𝓖m hFm hF0 h𝓖F hFb hLind
    ENNReal.ofReal_ne_top hJ1
  refine asymptoticallyEquicontinuous_of_randomEntropy (𝒳 := fun _ => 𝒳) (m := fun n => n)
    (P := fun _ _ => P) (Z := changingClassArray f) (fun n i t => ?_) (fun n x t => ?_) hmeas
    (fun δ hδa hδp hδ0 => ?_)
    (tendsto_measure_coveringIntegral_of_uniformEntropy P hfm hFm hfF hFb hJ)
    (tendsto_measure_dist_pathVec_changingClassArray P hfm hF2 hfF hL2 h𝓖 h𝓖c happrox hdev)
  · exact (memLp_two_of_abs_le_envelope (fun t => hfm n t) (hF2 n)
      (fun y t => hfF n t y) t).const_mul _
  · rw [hX, sum_changingClassArray_sub]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL2 δ hδa hδp hδ0)
      (fun _ => zero_le) fun n => ?_
    exact iSup_mono fun s => iSup_mono fun t => iSup_mono fun _ =>
      ENNReal.ofReal_le_ofReal (sum_integral_sq_changingClassArray_le P f n s t)

/-- **Theorem 2.11.24** (van der Vaart and Wellner (2023), §2.11.3, pp. 311–312: changing classes
under a uniform entropy condition). Under the hypotheses of
`asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`, if `(T, ρ)` is totally bounded
and the covariance functions `P f_{n,s} f_{n,t} − P f_{n,s} P f_{n,t}` converge pointwise to `K`,
then `𝔾ₙ f_{n,t}` converges weakly in `ℓ^∞(T)` to a tight Borel law whose marginals are the
centered Gaussian laws `N(0, (K(tⱼ, tₗ))ⱼₗ)`, and almost all of its paths are uniformly
`ρ`-continuous.

**Hypotheses compared with the book.** (2.11.23) as in the book, with `P*` replaced by `P` for the
measurable envelope and `P Fₙ² = O(1)` written as a bound for all `n`. The uniform entropy
condition is the library's (see `uniformEntropyIntegral`): the supremum runs over the empirical
measures only, which is weaker than the book's supremum over all finitely discrete `Q`, and
`J_lib(δ) ≤ δ √log 2 + 2 J_book(δ/2)` (not formalized). The book's `P`-measurability of
`𝓕_{n,δ}` and `𝓕²_{n,δ}` is replaced by the measurability of the symmetrized suprema over sign
vectors and by pointwise separability of each `𝓕ₙ`; pointwise separability is not implied by
`P`-measurability, so apart from measurability the hypotheses are weaker than the book's.
**Proof**: Theorem 2.11.1 (`exists_weakConv_of_equicontinuous` with the equicontinuity of
`asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy`), and the marginals from the
Lindeberg–Feller theorem with envelope `Fₙ/√n`. Unlike the library's general Theorem 2.11.1
(`exists_weakConv_of_randomEntropy`), no `θₙ → 0` hypothesis remains: in this i.i.d. setting it
is derived from the uniform law of large numbers for the changing squared classes. -/
theorem exists_weakConv_changingClasses_of_uniformEntropy [Nonempty T]
    (hT : TotallyBounded (univ : Set T))
    (P : Measure 𝒳) [IsProbabilityMeasure P] {f : ℕ → T → 𝒳 → ℝ}
    (hfm : ∀ n t, Measurable (f n t)) {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n))
    (hfF : ∀ n t z, |f n t z| ≤ F n z) (hFb : ∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C)
    (hLind : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0))
    (hL2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
        ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0))
    (hJ : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0))
    (hsep : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t, ∃ g : ℕ → 𝒳 → ℝ,
      (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z)))
    (hmeas : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
      Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e))
    {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  have heq := asymptoticallyEquicontinuous_changingClasses_of_uniformEntropy P hfm hFm hfF hFb
    hLind hL2 hJ hsep hmeas hX
  obtain ⟨C, hFbC⟩ := hFb
  have hF2 : ∀ n, MemLp (F n) 2 P := fun n => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt (hFbC n) ENNReal.coe_lt_top)
  have hX' : ∀ n x t, X n x t = ∑ i, (changingClassArray f n i (x i) t -
      ∫ y, changingClassArray f n i y t ∂P) := fun n x t => by
    rw [hX, sum_changingClassArray_sub]
  refine exists_weakConv_of_equicontinuous hT heq _ fun k c =>
    weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope (𝒳 := fun _ => 𝒳)
      (m := fun n => n) (P := fun _ _ => P) (Z := changingClassArray f)
      (fun n i t => (hfm n t).const_mul _) hX' (fun n _ y => (Real.sqrt n)⁻¹ * F n y)
      (fun n _ => (hF2 n).const_mul _) (fun n i y t => ?_) (fun η hη => ?_) (fun s t => ?_) k c
  · simp only [changingClassArray]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hfF n t y) (inv_nonneg.2 (Real.sqrt_nonneg _))
  · refine (hLind η hη).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_indicator_changingClassArray P F hn η).symm
  · refine (hK s t).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (sum_integral_cov_changingClassArray P f hn s t).symm

end IID

/-! ### The hypotheses of Theorem 2.11.24, bundled -/

section Bundled

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*} [PseudoMetricSpace T]

/-- **The hypotheses of Theorem 2.11.24** (p. 312) on a changing class `𝓕ₙ = {f_{n,t} : t ∈ T}`
of measurable functions on `(𝒳, P)`, in the form of
`exists_weakConv_changingClasses_of_uniformEntropy`: a measurable envelope `Fₙ` with (2.11.23)
(`‖Fₙ‖_{P,2} ≤ C`, the Lindeberg condition `P Fₙ² 1{Fₙ > η√n} → 0`, and
`sup_{ρ(s,t)<δₙ} P(f_{n,s} − f_{n,t})² → 0`), the uniform entropy condition
`J(δₙ, 𝓕ₙ | Fₙ) → 0` for every `δₙ ↓ 0`, and the library's measurability conditions (pointwise
separability and measurable symmetrized suprema). The bundle is the library's own device; the
covariance condition and total boundedness of `T` are kept separate. -/
structure ChangingClassUniformEntropy (P : Measure 𝒳) (f : ℕ → T → 𝒳 → ℝ) : Prop where
  measurable : ∀ n t, Measurable (f n t)
  exists_envelope : ∃ F : ℕ → 𝒳 → ℝ, (∀ n, Measurable (F n)) ∧
    (∀ n t z, |f n t z| ≤ F n z) ∧ (∃ C : ℝ≥0, ∀ n, eLpNorm (F n) 2 P ≤ C) ∧
    (∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ =>
      ∫ z, {x : ℝ | η * Real.sqrt n < x}.indicator (fun x => x ^ 2) (F n z) ∂P) atTop (𝓝 0)) ∧
    ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0)
  L2 : ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun n => ⨆ (s : T) (t : T) (_ : dist s t < δ n),
      ENNReal.ofReal (∫ z, (f n s z - f n t z) ^ 2 ∂P)) atTop (𝓝 0)
  separable : ∀ n, ∃ 𝓖 : Set (𝒳 → ℝ), 𝓖 ⊆ range (f n) ∧ 𝓖.Countable ∧ ∀ t,
    ∃ g : ℕ → 𝒳 → ℝ, (∀ k, g k ∈ 𝓖) ∧ ∀ z, Tendsto (fun k => g k z) atTop (𝓝 (f n t z))
  measurable_signedSup : ∀ n (δ : ℝ), 0 < δ → ∀ e : Fin n → Bool,
    Measurable fun x => indepSignedSup (closePairIncr (changingClassArray f n) δ) (x, e)

/-- **Theorem 2.11.24** with the hypotheses bundled (`ChangingClassUniformEntropy`). -/
theorem ChangingClassUniformEntropy.exists_weakConv [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : ℕ → T → 𝒳 → ℝ} (hf : ChangingClassUniformEntropy P f) {K : T → T → ℝ}
    (hK : ∀ s t, Tendsto (fun n => ∫ z, (f n s z - ∫ z', f n s z' ∂P) *
      (f n t z - ∫ z', f n t z' ∂P) ∂P) atTop (𝓝 (K s t)))
    {X : ∀ n, (Fin n → 𝒳) → LInf T}
    (hX : ∀ n x t, X n x t = (Real.sqrt n)⁻¹ * ∑ i, (f n t (x i) - ∫ z, f n t z ∂P)) :
    ∃ ν : Measure (LInf T), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X atTop ν ∧
      (∀ k (c : Fin k → T) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ),
        ∫ z, g (coordVec c z) ∂ν =
          ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian 0
            (Matrix.of fun j l => K (c j) (c l)))) ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s - z t| ≤ ε := by
  obtain ⟨F, hFm, hfF, hFb, hLind, hJ⟩ := hf.exists_envelope
  exact exists_weakConv_changingClasses_of_uniformEntropy hT P hf.measurable hFm hfF hFb hLind
    hf.L2 hJ hf.separable hf.measurable_signedSup hK hX

/-- **Example 2.11.26** (p. 312): the uniform entropy condition of Theorem 2.11.24 holds if the
classes `𝓕ₙ` are VC-subgraph classes whose subgraphs shatter no set of more than `V` points, `V`
independent of `n`: by `uniformEntropyIntegral_le_of_vcSubgraph`,
`J(δ, 𝓕ₙ | Fₙ) ≤ a δ + b √δ` with `a, b` depending only on `V`. -/
theorem tendsto_uniformEntropyIntegral_of_vcSubgraph_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {T : Type*} (V : ℕ) {f : ℕ → T → 𝒳 → ℝ} (hfm : ∀ n t, Measurable (f n t))
    {F : ℕ → 𝒳 → ℝ} (hFm : ∀ n, Measurable (F n)) (hfF : ∀ n t z, |f n t z| ≤ F n z)
    (hV : ∀ n (s : Finset (𝒳 × ℝ)), Shatters (subgraph '' range (f n)) s → s.card ≤ V)
    (δ : ℕ → ℝ≥0) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => uniformEntropyIntegral (range (f n)) (F n) (δ n)) atTop (𝓝 0) := by
  obtain ⟨a, b, -, -, h⟩ := uniformEntropyIntegral_le_of_vcSubgraph (𝒳 := 𝒳) V
  have hc : Tendsto (fun n => ENNReal.ofReal (a * δ n + b * Real.sqrt (δ n))) atTop (𝓝 0) := by
    have hcont : Continuous fun θ : ℝ => a * θ + b * Real.sqrt θ := by fun_prop
    have h1 := (hcont.tendsto (0 : ℝ)).comp (NNReal.tendsto_coe.2 hδ0)
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [Function.comp_def] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => zero_le) fun n => ?_
  have h2 := h (𝓕 := range (f n)) (F := fun z => |F n z|) (continuous_abs.measurable.comp (hFm n))
    (fun _ => abs_nonneg _) (by rintro _ ⟨t, rfl⟩; exact hfm n t)
    (by rintro _ ⟨t, rfl⟩ z; exact (hfF n t z).trans (le_abs_self _)) (hV n) (δ n)
  rwa [uniformEntropyIntegral_abs _ (hFm n)] at h2

end Bundled

end EmpiricalProcess
