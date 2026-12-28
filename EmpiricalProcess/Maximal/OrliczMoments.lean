/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.Moments
import EmpiricalProcess.Maximal.FiniteMax
import EmpiricalProcess.Maximal.Exponential
import EmpiricalProcess.Maximal.GenericChaining

/-!
# Orlicz norms of the supremum of the empirical process (Theorem 2.14.23, Orlicz lines)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.14.5
"Bounds on Orlicz Norms" (pp. 344–345), Theorem 2.14.23, second and third lines:
`‖‖𝔾ₙ‖_𝓕‖_{P,ψ_p} ≲ E‖𝔾ₙ‖_𝓕 + n^{-1/2} (1 + log n)^{1/p} ‖F‖_{P,ψ_p}` for `0 < p ≤ 1` and
`‖‖𝔾ₙ‖_𝓕‖_{P,ψ_p} ≲ E‖𝔾ₙ‖_𝓕 + n^{-1/2+1/q} ‖F‖_{P,ψ_p}` for `1 < p ≤ 2`, `1/p + 1/q = 1`.
The first line (`L_p` norms) is `lintegral_empProcSup_rpow_le` in
`EmpiricalProcess.Maximal.Moments`.

The book's proof applies the `ψ_p` parts of Proposition A.1.6 (p. 599) to the processes
`Zᵢ(f) = f(Xᵢ) − P f` and bounds the remaining Orlicz norms of the maximal term with
Lemma 2.2.2. The book does not prove those parts of Proposition A.1.6; it refers to Talagrand
(1989) and Ledoux and Talagrand (1991), pp. 172–175. Here they enter as explicit hypotheses:

* `OrliczMaxInequality ψ K`: `‖‖Sₙ‖‖_ψ ≤ K (E‖Sₙ‖ + ‖max_{k ≤ n} ‖X_k‖‖_ψ)` for independent
  mean-zero processes (the second display of Proposition A.1.6, for `ψ = ψ_p`, `0 < p ≤ 1`);
* `OrliczSumInequality ψ q K`:
  `‖‖Sₙ‖‖_ψ ≤ K (E‖Sₙ‖ + (∑_{k ≤ n} ‖‖X_k‖‖_ψ^q)^{1/q})` (the third display, for `ψ = ψ_p`,
  `1 < p ≤ 2`, `1/p + 1/q = 1`).

The hypotheses are claimed true, with a constant depending only on `p`, only in two cases:
`OrliczMaxInequality (psiExp 1) K` (max form, `ψ₁(x) = eˣ − 1`, which is convex, so no
modification near `0` is needed) and `OrliczSumInequality (psiExp p) (p / (p − 1)) K` for
`1 < p ≤ 2` (sum form). The source is Ledoux and Talagrand (1991), *Probability in Banach
Spaces*, Springer, Theorem 6.21 (p. 172), for independent mean-zero random vectors in a separable
Banach space; this locator follows the book's own reference (pp. 172–175) and has not been
checked against the source. For a countable index set `T` the statements follow from those for
finite `T` (where `ℓ^∞(T)` is finite dimensional) by monotone convergence, since `‖Sₙ‖_T` is the
increasing limit of the norms over finite subsets and the right sides only grow with `T`. For
`0 < p < 1` Ledoux and Talagrand use a convexified `ψ_α`; no truth claim is made here for the
library's non-convex `psiExp p` with `p < 1`.

## Main results

* `IsYoung.orliczNormENN_comp_eq_of_map`, `IsYoung.orliczNormENN_sample_succ_eq`: Orlicz norms
  depend only on laws.
* `IsYoung.exists_orliczNormENN_supNorm_centeredEval_le`: `‖‖Zₖ‖_𝓗‖_ψ ≤ L ‖F‖_{P,ψ}`.
* `IsYoung.exists_orliczNormENN_empProcSup_le_of_sum`: **Theorem 2.14.23, third line**, from
  `OrliczSumInequality`: `‖‖𝔾ₙ‖_𝓗‖_ψ ≤ K (E‖𝔾ₙ‖_𝓗 + L n^{1/q − 1/2} ‖F‖_{P,ψ})`.
* `IsYoung.exists_orliczNormENN_empProcSup_le_of_max`: **Theorem 2.14.23, second line**, from
  `OrliczMaxInequality` and Lemma 2.2.2:
  `‖‖𝔾ₙ‖_𝓗‖_ψ ≤ K (E‖𝔾ₙ‖_𝓗 + L n^{-1/2} (1 + ψ⁻¹(n)) ‖F‖_{P,ψ})`; for `ψ = ψ₁`,
  `ψ₁⁻¹(n) = log(1 + n)` (`youngInv_psiExp`).

## Conventions and deviations (the library's own)

* As in `lintegral_empProcSup_rpow_le`: a countable class `𝓗` of measurable functions with a
  measurable envelope `F`, an i.i.d. sequence `X : ℕ → Ω → 𝒳` with law `P`, ordinary expectations;
  the book's arbitrary classes and outer expectations are not formalized. Orlicz norms are
  `orliczNormENN` of `[0, ∞]`-valued variables.
* The results hold for every Young function `ψ` satisfying the respective hypothesis (and, for
  the second line, the growth condition of Lemma 2.2.2); the constants `L` depend only on `ψ`.
* The second line is proved only for Young functions, so for `ψ_p` only at `p = 1`. For
  `0 < p < 1` the book uses a convexified `ψ_p`; that case is not formalized.
* No non-vacuity examples: the hypotheses `OrliczMaxInequality` and `OrliczSumInequality` are
  literature results that the library does not prove.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace EmpiricalProcess

universe u v

/-! ### The `ψ`-parts of Proposition A.1.6 as hypotheses -/

/-- **Proposition A.1.6, second display** (van der Vaart and Wellner (2023), p. 599; stated there
for `ψ = ψ_p`, `0 < p ≤ 1`, and not proved), in the library's setting of countable index sets:
for all independent, measurable, mean-zero processes `X₁, X₂, …` indexed by a countable `T` and
every `n`,
`‖‖Sₙ‖_T‖_ψ ≤ K (E‖Sₙ‖_T + ‖max_{1 ≤ k ≤ n} ‖X_k‖_T‖_ψ)`, `Sₙ = X₁ + ⋯ + Xₙ` (`partialSum`).
Claimed true for `ψ = ψ₁` only: Ledoux and Talagrand (1991), Theorem 6.21, p. 172 (locator
following the book's reference, not checked against the source). -/
def OrliczMaxInequality (ψ : ℝ → ℝ) (K : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Type v)
    [Countable T] (X : ℕ → Ω → T → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i t, Integrable (fun ω => X i ω t) μ) → (∀ i t, ∫ ω, X i ω t ∂μ = 0) → ∀ n : ℕ,
      orliczNormENN ψ (fun ω => supNorm (partialSum X n ω)) μ ≤
        K * (∫⁻ ω, supNorm (partialSum X n ω) ∂μ + orliczNormENN ψ (maxTerm supNorm X n) μ)

/-- **Proposition A.1.6, third display** (van der Vaart and Wellner (2023), p. 599; stated there
for `ψ = ψ_p`, `1 < p ≤ 2`, `1/p + 1/q = 1`, and not proved), in the library's setting of
countable index sets: for all independent, measurable, mean-zero processes `X₁, X₂, …` indexed
by a countable `T` and every `n`,
`‖‖Sₙ‖_T‖_ψ ≤ K (E‖Sₙ‖_T + (∑_{1 ≤ k ≤ n} ‖‖X_k‖_T‖_ψ^q)^{1/q})`. Claimed true for `ψ = ψ_p`,
`1 < p ≤ 2`, `q = p/(p − 1)`: Ledoux and Talagrand (1991), Theorem 6.21, p. 172 (locator
following the book's reference, not checked against the source). -/
def OrliczSumInequality (ψ : ℝ → ℝ) (q : ℝ) (K : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Type v)
    [Countable T] (X : ℕ → Ω → T → ℝ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i t, Integrable (fun ω => X i ω t) μ) → (∀ i t, ∫ ω, X i ω t ∂μ = 0) → ∀ n : ℕ,
      orliczNormENN ψ (fun ω => supNorm (partialSum X n ω)) μ ≤
        K * (∫⁻ ω, supNorm (partialSum X n ω) ∂μ +
          (∑ k ∈ Finset.Icc 1 n, orliczNormENN ψ (fun ω => supNorm (X k ω)) μ ^ q) ^ q⁻¹)

/-! ### Orlicz norms of constants and of transformed variables -/

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

/-- The Orlicz norm of `g(Y)` depends only on the law of `Y`. -/
theorem orliczNormENN_comp_eq_of_map {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} {P : Measure 𝒳} {Y : Ω → 𝒳} (hY : Measurable Y) (hmap : μ.map Y = P)
    {g : 𝒳 → ℝ≥0∞} (hg : Measurable g) :
    orliczNormENN ψ (fun ω => g (Y ω)) μ = orliczNormENN ψ g P := by
  have h : ∀ C : ℝ≥0, ∫⁻ ω, youngExt ψ (g (Y ω) / C) ∂μ = ∫⁻ x, youngExt ψ (g x / C) ∂P :=
    fun C => by
      rw [← hmap]
      exact (lintegral_map (f := fun x => youngExt ψ (g x / C))
        (hψ.measurable_youngExt.comp (hg.div_const _)) hY).symm
  simp only [orliczNormENN, h]

/-- The observations `X₁, …, Xₙ` and `X₀, …, X_{n−1}` of an i.i.d. sequence give the same Orlicz
norms. -/
theorem orliczNormENN_sample_succ_eq {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {n : ℕ}
    {G : (Fin n → 𝒳) → ℝ≥0∞} (hG : Measurable G) :
    orliczNormENN ψ (fun ω => G (fun i : Fin n => X (i + 1) ω)) μ =
      orliczNormENN ψ (fun ω => G (fun i : Fin n => X i ω)) μ := by
  have h : ∀ C : ℝ≥0, ∫⁻ ω, youngExt ψ (G (fun i : Fin n => X (i + 1) ω) / C) ∂μ =
      ∫⁻ ω, youngExt ψ (G (fun i : Fin n => X i ω) / C) ∂μ := fun C =>
    lintegral_sample_succ_eq hX hind hlaw (F := fun y => youngExt ψ (G y / C))
      (hψ.measurable_youngExt.comp (hG.div_const _))
  simp only [orliczNormENN, h]

end IsYoung

/-! ### The centered evaluations -/

section CentredEval

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

omit [MeasurableSpace Ω] in
/-- `‖Zₖ‖_𝓗 ≤ F(Xₖ) + P F` for `Zₖ(h) = h(Xₖ) − P h` and an envelope `F`. -/
theorem supNorm_centeredEval_le {𝓗 : Set (𝒳 → ℝ)} {F : 𝒳 → ℝ}
    (hFenv : ∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) (k : ℕ) (ω : Ω) :
    supNorm (centeredEval P 𝓗 X k ω) ≤ ‖F (X k ω)‖ₑ + ∫⁻ x, ‖F x‖ₑ ∂P := by
  refine iSup_le fun h => ?_
  simp only [centeredEval]
  refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
  · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hFenv h h.2 _).trans (le_abs_self _))
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => ?_)
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hFenv h h.2 _).trans (le_abs_self _))

end CentredEval

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

/-- **The Orlicz norm of the centered evaluations**: `‖‖Zₖ‖_𝓗‖_ψ ≤ L ‖F‖_{P,ψ}` for
`Zₖ(h) = h(Xₖ) − P h`, `Xₖ ∼ P` and an envelope `F`, with `L` depending only on `ψ` (from
`‖Zₖ‖_𝓗 ≤ F(Xₖ) + P F`, the triangle inequality, `‖P F‖_ψ ≲ P F ≲ ‖F‖_{P,ψ}`). -/
theorem exists_orliczNormENN_supNorm_centeredEval_le : ∃ L : ℝ≥0, ∀ {𝒳 : Type u}
    [MeasurableSpace 𝒳] {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → 𝒳) (P : Measure 𝒳) [IsProbabilityMeasure P], (∀ i, Measurable (X i)) →
    (∀ i, μ.map (X i) = P) → ∀ (𝓗 : Set (𝒳 → ℝ)) (F : 𝒳 → ℝ), Measurable F →
    (∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) → ∀ k,
      orliczNormENN ψ (fun ω => supNorm (centeredEval P 𝓗 X k ω)) μ ≤
        L * orliczNormENN ψ (fun x => ‖F x‖ₑ) P := by
  obtain ⟨ℓ, hℓ⟩ := hψ.exists_orliczNormENN_const_le
  obtain ⟨κ, hκ⟩ := hψ.exists_lintegral_le
  refine ⟨1 + ℓ * κ, fun {𝒳} _ {Ω} _ μ _ X P _ hX hlaw 𝓗 F hFm hFenv k => ?_⟩
  set N := orliczNormENN ψ (fun x => ‖F x‖ₑ) P
  have hFe : Measurable fun x => ‖F x‖ₑ := hFm.eNorm
  have ha : ∫⁻ x, ‖F x‖ₑ ∂P ≤ κ * N := hκ P _ hFe.aemeasurable
  calc orliczNormENN ψ (fun ω => supNorm (centeredEval P 𝓗 X k ω)) μ
      ≤ orliczNormENN ψ (fun ω => ‖F (X k ω)‖ₑ + ∫⁻ x, ‖F x‖ₑ ∂P) μ :=
        hψ.orliczNormENN_mono fun ω => supNorm_centeredEval_le hFenv k ω
    _ ≤ orliczNormENN ψ (fun ω => ‖F (X k ω)‖ₑ) μ +
          orliczNormENN ψ (fun _ => ∫⁻ x, ‖F x‖ₑ ∂P) μ :=
        hψ.orliczNormENN_add_le (hFe.comp (hX k)).aemeasurable
    _ ≤ N + ℓ * (κ * N) := by
        gcongr
        · exact (hψ.orliczNormENN_comp_eq_of_map (hX k) (hlaw k) hFe).le
        · exact (hℓ μ _).trans (by gcongr)
    _ = ((1 + ℓ * κ : ℝ≥0) : ℝ≥0∞) * N := by
        push_cast
        ring

end IsYoung

/-! ### Theorem 2.14.23, Orlicz lines -/

/-- `n^{-1/2} n^{1/q} = n^{1/q − 1/2}` in `[0, ∞]`, for `n ≥ 1`. -/
theorem ofReal_inv_sqrt_mul_natCast_rpow {n : ℕ} (hn : 0 < n) (q : ℝ) :
    ENNReal.ofReal (√(n : ℝ))⁻¹ * (n : ℝ≥0∞) ^ q⁻¹ = ENNReal.ofReal ((n : ℝ) ^ (q⁻¹ - 1 / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hn',
    ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn'.le, ← Real.rpow_add hn']
  ring_nf

namespace IsYoung

variable {ψ : ℝ → ℝ} (hψ : IsYoung ψ)
include hψ

/-- The reduction common to both Orlicz lines of Theorem 2.14.23: with `c = n^{-1/2}`,
`‖‖𝔾ₙ‖_𝓗‖_ψ ≤ c ‖‖Sₙ‖‖_ψ` and `E‖𝔾ₙ‖_𝓗 = c E‖Sₙ‖` for the partial sums `Sₙ` of the centered
evaluations `Zₖ(h) = h(Xₖ) − P h`. -/
theorem orliczNormENN_empProcSup_le_partialSum {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}
    {P : Measure 𝒳} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {𝓗 : Set (𝒳 → ℝ)} (hc : 𝓗.Countable)
    (hm : ∀ h ∈ 𝓗, Measurable h) (n : ℕ) :
    orliczNormENN ψ (fun ω => empProcSup P 𝓗 (fun i : Fin n => X i ω)) μ ≤
        ENNReal.ofReal (√(n : ℝ))⁻¹ *
          orliczNormENN ψ (fun ω => supNorm (partialSum (centeredEval P 𝓗 X) n ω)) μ ∧
      ∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ =
        ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, supNorm (partialSum (centeredEval P 𝓗 X) n ω) ∂μ := by
  have : Countable 𝓗 := hc.to_subtype
  set Z := centeredEval P 𝓗 X
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun h => ((hm h h.2).comp (hX i)).sub_const _
  have hSm : Measurable fun ω => supNorm (partialSum Z n ω) :=
    isSupNormLike_supNorm.measurable.comp (measurable_partialSum hZm n)
  have hFm := measurable_empProcSup (P := P) hc hm n
  constructor
  · rw [← hψ.orliczNormENN_sample_succ_eq hX hind hlaw hFm]
    simp_rw [empProcSup_succ_eq]
    exact hψ.orliczNormENN_const_mul_le (√(n : ℝ))⁻¹.toNNReal
  · rw [← lintegral_sample_succ_eq hX hind hlaw hFm]
    simp_rw [empProcSup_succ_eq]
    rw [lintegral_const_mul _ hSm]

/-- **Theorem 2.14.23, third line** (van der Vaart and Wellner (2023), p. 344), from the third
display of Proposition A.1.6 as the hypothesis `OrliczSumInequality ψ q K` (true for
`ψ = ψ_p`, `1 < p ≤ 2`, `q = p/(p − 1)`; Ledoux and Talagrand (1991), Theorem 6.21, p. 172,
locator following the book's reference, unchecked). There is a constant `L` depending only
on `ψ` such that for every i.i.d. sequence with law `P`, countable class `𝓗` of measurable
`P`-integrable functions with measurable envelope `F` and `n ≥ 1`,
`‖‖𝔾ₙ‖_𝓗‖_ψ ≤ K (E‖𝔾ₙ‖_𝓗 + L n^{1/q − 1/2} ‖F‖_{P,ψ})`.
For `ψ = ψ_p` this is the book's `‖‖𝔾ₙ‖_𝓕‖_{P,ψ_p} ≲ E‖𝔾ₙ‖_𝓕 + n^{-1/2+1/q} ‖F‖_{P,ψ_p}`. The
book proves it this way ("immediate from Proposition A.1.6"); the constant `L` comes from
`exists_orliczNormENN_supNorm_centeredEval_le`. No non-vacuity example: the hypothesis is a
literature result not proved in the library. -/
theorem exists_orliczNormENN_empProcSup_le_of_sum : ∃ L : ℝ≥0, ∀ {𝒳 : Type u}
    [MeasurableSpace 𝒳] {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → 𝒳) (P : Measure 𝒳), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i, μ.map (X i) = P) → ∀ (𝓗 : Set (𝒳 → ℝ)), 𝓗.Countable → (∀ h ∈ 𝓗, Measurable h) →
    (∀ h ∈ 𝓗, Integrable h P) → ∀ (F : 𝒳 → ℝ), Measurable F → (∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) →
    ∀ {q : ℝ} {K : ℝ≥0}, 0 < q → OrliczSumInequality.{v, u} ψ q K → ∀ {n : ℕ}, 0 < n →
      orliczNormENN ψ (fun ω => empProcSup P 𝓗 (fun i : Fin n => X i ω)) μ ≤
        K * (∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ +
          L * ENNReal.ofReal ((n : ℝ) ^ (q⁻¹ - 1 / 2)) *
            orliczNormENN ψ (fun x => ‖F x‖ₑ) P) := by
  obtain ⟨L, hL⟩ := hψ.exists_orliczNormENN_supNorm_centeredEval_le.{u, v}
  refine ⟨L, fun {𝒳} _ {Ω} _ μ _ X P hX hind hlaw 𝓗 hc hm hi F hFm hFenv q K hq hH n hn => ?_⟩
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  have : Countable 𝓗 := hc.to_subtype
  set Z := centeredEval P 𝓗 X
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun h => ((hm h h.2).comp (hX i)).sub_const _
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ z (h : 𝓗) => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P)
      fun _ => measurable_pi_iff.2 fun h => (hm h h.2).sub_const _
  have hcomp : ∀ i (h : 𝓗), Integrable (fun ω => (h : 𝒳 → ℝ) (X i ω)) μ := fun i h => by
    have := hi h h.2
    rw [← hlaw i] at this
    exact (integrable_map_measure (hm h h.2).aestronglyMeasurable (hX i).aemeasurable).1 this
  have hint : ∀ i (h : 𝓗), Integrable (fun ω => Z i ω h) μ := fun i h =>
    (hcomp i h).sub (integrable_const _)
  have hmean : ∀ i (h : 𝓗), ∫ ω, Z i ω h ∂μ = 0 := fun i h => by
    simp only [Z, centeredEval]
    rw [integral_sub (hcomp i h) (integrable_const _), integral_const, ← hlaw i,
      integral_map (hX i).aemeasurable (hm h h.2).aestronglyMeasurable]
    simp
  obtain ⟨h1, h2⟩ := hψ.orliczNormENN_empProcSup_le_partialSum hX hind hlaw hc hm n
  have hHn := hH Ω μ 𝓗 Z hZm hZind hint hmean n
  set N := orliczNormENN ψ (fun x => ‖F x‖ₑ) P
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹
  have hsum : (∑ k ∈ Finset.Icc 1 n, orliczNormENN ψ (fun ω => supNorm (Z k ω)) μ ^ q) ^ q⁻¹ ≤
      (n : ℝ≥0∞) ^ q⁻¹ * (L * N) := by
    calc (∑ k ∈ Finset.Icc 1 n, orliczNormENN ψ (fun ω => supNorm (Z k ω)) μ ^ q) ^ q⁻¹
        ≤ (∑ _k ∈ Finset.Icc 1 n, ((L : ℝ≥0∞) * N) ^ q) ^ q⁻¹ := by
          gcongr with k hk
          exact hL μ X P hX hlaw 𝓗 F hFm hFenv k
      _ = (n : ℝ≥0∞) ^ q⁻¹ * (L * N) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le),
            ENNReal.rpow_rpow_inv hq.ne']
  calc orliczNormENN ψ (fun ω => empProcSup P 𝓗 (fun i : Fin n => X i ω)) μ
      ≤ c * orliczNormENN ψ (fun ω => supNorm (partialSum Z n ω)) μ := h1
    _ ≤ c * (K * (∫⁻ ω, supNorm (partialSum Z n ω) ∂μ + (n : ℝ≥0∞) ^ q⁻¹ * (L * N))) := by
        gcongr
        exact hHn.trans (by gcongr)
    _ = K * (c * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ +
          L * (c * (n : ℝ≥0∞) ^ q⁻¹) * N) := by ring
    _ = _ := by rw [← h2, ofReal_inv_sqrt_mul_natCast_rpow hn]

/-- **Theorem 2.14.23, second line** (van der Vaart and Wellner (2023), p. 344), from the second
display of Proposition A.1.6 as the hypothesis `OrliczMaxInequality ψ K` (true for `ψ = ψ₁`;
Ledoux and Talagrand (1991), Theorem 6.21, p. 172, locator following the book's reference,
unchecked) and Lemma 2.2.2 for `ψ` (under its growth condition). There is a constant `L`
depending only on `ψ` such that for every i.i.d. sequence with law `P`, countable class `𝓗` of
measurable `P`-integrable functions with measurable envelope `F` and `n ≥ 1`,
`‖‖𝔾ₙ‖_𝓗‖_ψ ≤ K (E‖𝔾ₙ‖_𝓗 + L n^{-1/2} (1 + ψ⁻¹(n)) ‖F‖_{P,ψ})`.
For `ψ = ψ₁`, `ψ₁⁻¹(n) = log(1 + n)`, which is the book's line for `p = 1`,
`‖‖𝔾ₙ‖_𝓕‖_{P,ψ₁} ≲ E‖𝔾ₙ‖_𝓕 + n^{-1/2}(1 + log n) ‖F‖_{P,ψ₁}`. As in the book, the maximal term
is bounded by Lemma 2.2.2 (`exists_finiteMaxBound`); the centring constants `P F` are absorbed
into the `1` of `1 + ψ⁻¹(n)`. The book's line for `0 < p < 1` (convexified `ψ_p`) is not
formalized. No non-vacuity example: the hypothesis is a literature result not proved in the
library. -/
theorem exists_orliczNormENN_empProcSup_le_of_max (hg : GrowthCondition ψ) :
    ∃ L : ℝ≥0, ∀ {𝒳 : Type u} [MeasurableSpace 𝒳] {Ω : Type v} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (P : Measure 𝒳),
    (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, μ.map (X i) = P) →
    ∀ (𝓗 : Set (𝒳 → ℝ)), 𝓗.Countable → (∀ h ∈ 𝓗, Measurable h) →
    (∀ h ∈ 𝓗, Integrable h P) → ∀ (F : 𝒳 → ℝ), Measurable F → (∀ h ∈ 𝓗, ∀ x, |h x| ≤ F x) →
    ∀ {K : ℝ≥0}, OrliczMaxInequality.{v, u} ψ K → ∀ {n : ℕ}, 0 < n →
      orliczNormENN ψ (fun ω => empProcSup P 𝓗 (fun i : Fin n => X i ω)) μ ≤
        K * (∫⁻ ω, empProcSup P 𝓗 (fun i : Fin n => X i ω) ∂μ +
          L * ENNReal.ofReal (√(n : ℝ))⁻¹ * (1 + youngInv ψ n) *
            orliczNormENN ψ (fun x => ‖F x‖ₑ) P) := by
  obtain ⟨ℓ, hℓ⟩ := hψ.exists_orliczNormENN_const_le.{v}
  obtain ⟨κ, hκ⟩ := hψ.exists_lintegral_le.{u}
  obtain ⟨K', hK'⟩ := hψ.exists_finiteMaxBound.{v} hg
  refine ⟨K' + ℓ * κ, fun {𝒳} _ {Ω} _ μ _ X P hX hind hlaw 𝓗 hc hm hi F hFm hFenv K hH n hn =>
    ?_⟩
  have : IsProbabilityMeasure P := by rw [← hlaw 0]; infer_instance
  have : Countable 𝓗 := hc.to_subtype
  set Z := centeredEval P 𝓗 X
  have hZm : ∀ i, Measurable (Z i) := fun i =>
    measurable_pi_iff.2 fun h => ((hm h h.2).comp (hX i)).sub_const _
  have hZind : iIndepFun Z μ :=
    hind.comp (fun _ z (h : 𝓗) => (h : 𝒳 → ℝ) z - ∫ y, (h : 𝒳 → ℝ) y ∂P)
      fun _ => measurable_pi_iff.2 fun h => (hm h h.2).sub_const _
  have hcomp : ∀ i (h : 𝓗), Integrable (fun ω => (h : 𝒳 → ℝ) (X i ω)) μ := fun i h => by
    have := hi h h.2
    rw [← hlaw i] at this
    exact (integrable_map_measure (hm h h.2).aestronglyMeasurable (hX i).aemeasurable).1 this
  have hint : ∀ i (h : 𝓗), Integrable (fun ω => Z i ω h) μ := fun i h =>
    (hcomp i h).sub (integrable_const _)
  have hmean : ∀ i (h : 𝓗), ∫ ω, Z i ω h ∂μ = 0 := fun i h => by
    simp only [Z, centeredEval]
    rw [integral_sub (hcomp i h) (integrable_const _), integral_const, ← hlaw i,
      integral_map (hX i).aemeasurable (hm h h.2).aestronglyMeasurable]
    simp
  obtain ⟨h1, h2⟩ := hψ.orliczNormENN_empProcSup_le_partialSum hX hind hlaw hc hm n
  have hHn := hH Ω μ 𝓗 Z hZm hZind hint hmean n
  set N := orliczNormENN ψ (fun x => ‖F x‖ₑ) P
  set c := ENNReal.ofReal (√(n : ℝ))⁻¹
  set a := ∫⁻ x, ‖F x‖ₑ ∂P
  have hFe : Measurable fun x => ‖F x‖ₑ := hFm.eNorm
  -- the maximal term
  have hmaxm : Measurable fun ω => (Finset.Icc 1 n).sup fun k => ‖F (X k ω)‖ₑ :=
    measurable_finset_sup_ennreal _ fun k _ => hFe.comp (hX k)
  have hmax : orliczNormENN ψ (maxTerm supNorm Z n) μ ≤
      K' * youngInv ψ n * N + ℓ * (κ * N) := by
    have hpt : ∀ ω, maxTerm supNorm Z n ω ≤ ((Finset.Icc 1 n).sup fun k => ‖F (X k ω)‖ₑ) + a :=
      fun ω => Finset.sup_le fun k hk => (supNorm_centeredEval_le hFenv k ω).trans
        (add_le_add (Finset.le_sup (f := fun k => ‖F (X k ω)‖ₑ) hk) le_rfl)
    have hfm := (hK' μ).le_indexed (Finset.Icc 1 n) (fun k ω => ‖F (X k ω)‖ₑ)
      fun k _ => (hFe.comp (hX k)).aemeasurable
    have hsup : ((Finset.Icc 1 n).sup fun k => orliczNormENN ψ (fun ω => ‖F (X k ω)‖ₑ) μ) ≤ N :=
      Finset.sup_le fun k _ => (hψ.orliczNormENN_comp_eq_of_map (hX k) (hlaw k) hFe).le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hfm
    calc orliczNormENN ψ (maxTerm supNorm Z n) μ
        ≤ orliczNormENN ψ (fun ω => ((Finset.Icc 1 n).sup fun k => ‖F (X k ω)‖ₑ) + a) μ :=
          hψ.orliczNormENN_mono hpt
      _ ≤ orliczNormENN ψ (fun ω => (Finset.Icc 1 n).sup fun k => ‖F (X k ω)‖ₑ) μ +
            orliczNormENN ψ (fun _ => a) μ := hψ.orliczNormENN_add_le hmaxm.aemeasurable
      _ ≤ K' * youngInv ψ n * N + ℓ * (κ * N) := by
          gcongr
          · exact hfm.trans (by gcongr)
          · exact (hℓ μ a).trans (by gcongr; exact hκ P _ hFe.aemeasurable)
  have hfin : (K' : ℝ≥0∞) * youngInv ψ n * N + ℓ * (κ * N) ≤
      ((K' + ℓ * κ : ℝ≥0) : ℝ≥0∞) * (1 + youngInv ψ n) * N := by
    push_cast
    have e : ((K' : ℝ≥0∞) + ℓ * κ) * (1 + youngInv ψ n) * N =
        K' * youngInv ψ n * N + ℓ * (κ * N) + (K' * N + ℓ * κ * youngInv ψ n * N) := by ring
    rw [e]
    exact le_self_add
  calc orliczNormENN ψ (fun ω => empProcSup P 𝓗 (fun i : Fin n => X i ω)) μ
      ≤ c * orliczNormENN ψ (fun ω => supNorm (partialSum Z n ω)) μ := h1
    _ ≤ c * (K * (∫⁻ ω, supNorm (partialSum Z n ω) ∂μ +
          ((K' + ℓ * κ : ℝ≥0) : ℝ≥0∞) * (1 + youngInv ψ n) * N)) := by
        gcongr
        exact hHn.trans (by gcongr; exact hmax.trans hfin)
    _ = K * (c * ∫⁻ ω, supNorm (partialSum Z n ω) ∂μ +
          ((K' + ℓ * κ : ℝ≥0) : ℝ≥0∞) * c * (1 + youngInv ψ n) * N) := by ring
    _ = _ := by rw [← h2]

end IsYoung

end EmpiricalProcess
