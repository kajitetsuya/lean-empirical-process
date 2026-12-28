/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.Predicates
import EmpiricalProcess.Outer.Transform
import EmpiricalProcess.Bootstrap.Bracketing
import EmpiricalProcess.Symmetrization.Desymmetrization
import EmpiricalProcess.Bracketing.L2Aux
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Maximal.UniformEntropy
import EmpiricalProcess.VC.Hulls
import EmpiricalProcess.VC.Examples
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Random sample size, Poissonization and Kac processes

van der Vaart and Wellner (2023), §3.6, pp. 487–491 (§3.6.2 Poissonization, pp. 489–491).

Let `Z₁, Z₂, …` be i.i.d. zero-mean stochastic processes indexed by an arbitrary set `T`, and let
`Sₖ = Z₁ + ⋯ + Zₖ`. The library writes them as `Zᵢ = Z(Xᵢ)` for i.i.d. observations `Xᵢ ~ P` and a
map `Z : 𝒳 → T → E` into a real Banach space `E` with `∫ Z(x)(t) dP(x) = 0` for every `t`; this
covers the book's i.i.d. processes (take `𝒳` to be the path space) and the empirical process
(`Z(x)(f) = f(x) − Pf`, `T = 𝓕`, `E = ℝ`). The norm `‖Sₖ‖_T = sup_t ‖Sₖ(t)‖` is taken in `[0, ∞]`,
so no boundedness or measurability of the supremum is assumed; expectations of it are outer
integrals (`outerLIntegral`).

## Main results

* `outerLIntegral_iSup_enorm_le_prod_of_integral`: Jensen's inequality for outer expectations of
  suprema, `E*‖∫ Φ(·, y) dν(y)‖_T ≤ E*‖Φ‖_T` on `μ × ν`, with no measurability of the supremum.
  Its special case `E*‖Z₁‖ ≤ E*‖Z₁ + Z₂‖` (independent, `EZ₂ = 0`) is the inequality in the proof
  of Lemma 3.6.5 (p. 491); the mean-zero sub-sum form is `piSumOuterMean_subtype_le`.
* `piSumOuterMean_fin_mono`: `k ↦ E*‖Sₖ‖` is nondecreasing (proof of Theorem 3.6.6, p. 491,
  "non-decreasing in `|k|` by Jensen's inequality").
* `measure_ne_zero_mul_piSumOuterMean_le`: general thinning form of **Le Cam's Poissonization
  lemma**: for i.i.d. `Y₁, …, Yₙ ~ q` on `ℕ` independent of the `Zᵢ`,
  `q{Y ≠ 0} E*‖Sₙ‖ ≤ E E*‖S_{Y₁+⋯+Yₙ}‖`.
* `leCam_poissonization` (rate `r`), `leCam_poissonization_canonLaw` (the book's form on
  `(𝒳^∞, P^∞) × (ℕ, Po(n))`), `leCam_poissonization_empirical`: **Lemma 3.6.5** (p. 490),
  `(1 − e⁻¹) E*‖Sₙ‖ ≤ E*‖S_{Nₙ}‖` for `Nₙ ~ Po(n)` independent of the data. The rate form gives
  `(1 − e^{−r}) E*‖Sₙ‖ ≤ E*‖S_N‖` for `N ~ Po(nr)`; `r = 1` is the book's.
* `measure_lt_randomPartialSum_sub_le`: the core estimate of **Theorem 3.6.6** (p. 491) for an
  arbitrary sample-size law `ρ` independent of the data:
  `P*(‖S_N − Sₙ‖ > c) ≤ ρ{|N − n| > m} + E*‖Sₘ‖ / c`.
* `measure_lt_poissonPartialSum_sub_le`, `measure_lt_kacEmpirical_sub_le`: **Theorem 3.6.6**, the
  rate `‖𝔾ₙ − 𝔾'ₙ‖*_𝓕 = O_P(n^{−1/4})`, `𝔾'ₙ = n^{−1/2} ∑_{i ≤ Nₙ} (δ_{Xᵢ} − P)`, in explicit form:
  if `E*‖Sₘ‖ ≤ C √m` for all `m`, then for `n ≥ 1`, `M, K > 0`,
  `P*(‖S_{Nₙ} − Sₙ‖ > K n^{1/4}) ≤ M⁻² + C √M / K`. (Here `n^{1/4}` is written `√√n`.)
  Dividing by `√n`, `P*(‖𝔾'ₙ − 𝔾ₙ‖ > K n^{−1/4}) ≤ M⁻² + C√M/K`, which is the book's `O_P`.
  Throughout, `Nₙ ~ Po(n)` means the law `poissonMeasure (n : ℝ≥0)` on `ℕ`, and the product space
  is `(canonLaw P).prod (poissonMeasure n)`.
* The mean bound `E*‖Sₘ‖_𝓕 ≤ C √m` is discharged for concrete classes:
  `exists_piSumOuterMean_centered_le_of_bracketing` (finite Bernstein bracketing integral,
  Theorem 2.14.18′, p. 339) and `exists_piSumOuterMean_centered_le_of_vcSubgraph` (countable
  VC-subgraph class with measurable square-integrable envelope, uniform entropy bound). They give
  `exists_measure_lt_kacEmpirical_sub_le_of_bracketing` and
  `exists_measure_lt_kacEmpirical_sub_le_of_vcSubgraph`; an `example` applies the latter to the
  rational half-line indicators `{1_{(−∞, q]} : q ∈ ℚ}` under any law on `ℝ`.
* Supporting facts: `map_sum_pi_poissonMeasure` (a sum of `n` i.i.d. `Po(r)` is `Po(nr)`),
  `poissonMeasure_lt_abs_sub_le` (Chebyshev's inequality for `Po(r)`, with the second moment
  computed in `hasSum_poisson_mul_sub_sq`), `measurePreserving_seqSplitAt` (`P^∞` splits as
  `P^k × P^∞`), `outerLIntegral_seqPartialSumSup` (`E*‖Sₖ‖` on `𝒳^∞` equals that on `𝒳^k`),
  `outerLIntegral_prod_eq_lintegral_of_countable` (Lemma 1.2.7, p. 11, with equality, for a
  countable discrete factor: `E*` over `μ × ν` is `E_ν E*_μ`).

## Deviations and conventions (the library's own)

* The hypothesis of Theorem 3.6.6 that `𝓕` is Donsker enters only through the mean bound
  `E*‖Sₘ‖_𝓕 ≤ C √m` (hypothesis `hC`), which the book derives from the Donsker property by
  Lemmas 2.3.9 and 2.3.11 (pp. 177–178). The bound is an explicit hypothesis of the general
  theorems. It is derived for bracketing and VC-subgraph classes (see above), and for
  `IsDonskerL2` classes under an envelope tail condition `t² P(G > t) → 0` in
  `Symmetrization/DonskerMoments.lean` (`IsDonskerL2.exists_piSumOuterMean_centered_le`, through
  Lemma 2.3.11 (ii) ⇔ (iii)).
* Chebyshev's bound `P(|Nₙ − n| ≥ M √n) ≤ M⁻²` for the Poisson law, used by the book without
  proof, is proved here (strict inequality `>` in the event, as the proof needs).
* The book's identity in law between `Hₙ = ∑_{i ≤ n} ∑_{j ≤ Yᵢ} (δ_{X_{i,j}} − P)` and
  `∑_{i ≤ Nₙ} (δ_{Xᵢ} − P)` (p. 490) and the factorization `E* = E_Y E*_Z` by Lemma 1.2.7 are
  replaced by two exact facts: the law of `Y₁ + ⋯ + Yₙ` (`map_sum_pi_poissonMeasure`) and the
  invariance of `E*‖∑_{i ∈ A} Zᵢ‖` under relabelling, so that only `#A` matters.

## Related files

* §3.6.1 (random sample size) is in `Statistics/RandomSampleSize.lean` (Theorems 3.6.1 and
  3.6.4, Corollary 3.6.3 in the conditional form) and `Statistics/RandomSampleSizeStable.lean`
  (Theorem 3.6.2 on `[0, M] × 𝓕` for natural `M`, and Corollary 3.6.3 as stable
  convergence).
* `Statistics/KacProcess.lean` has "Donsker ⇒ Kac" in Theorem 3.6.6 with the limit `𝔾 + ξP`
  in marginal form (`exists_weakConv_kacProcLInf`, `IsDonskerL2.kac_weakConv`), the Poisson
  central limit theorem (`weakConv_poisson_standardized`), the normalization step
  `‖𝔾'ₙ − 𝔾_{Nₙ}‖ = O_P(n^{−1/2})` (`measure_lt_poissonPartialSum_normalize_le`) and the rate
  `‖𝔾_{Nₙ} − 𝔾ₙ‖ = O_P(n^{−1/4})` as stated (`measure_lt_randomEmpProc_sub_le`).
* §3.5 (model selection) is not treated in this file.

* "Kac ⇒ Donsker" in Theorem 3.6.6 and the equivalence are in
  `EmpiricalProcess.Statistics.KacDonskerConverse` (`IsKac.isDonsker`, `isKac_iff_isDonsker`),
  through Lemma 2.3.11 for i.i.d. Poisson processes combined with Le Cam's lemma (formalized
  here).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal

section Jensen

variable {α β T E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Jensen's inequality for outer suprema** (the step `E*‖Z₁‖ ≤ E*‖Z₁ + EZ₂‖ ≤ E*‖Z₁ + Z₂‖` in the
proof of Lemma 3.6.5, p. 491, in general form): if `a(x)(t) = ∫ Φ(x, y)(t) dν(y)` for all `x, t`,
then `E*_μ sup_t ‖a(·)(t)‖ ≤ E*_{μ × ν} sup_t ‖Φ(t)‖`. Neither `Φ` nor the suprema need be
measurable; the Bochner integrals need not even exist (then `a = 0`). -/
theorem outerLIntegral_iSup_enorm_le_prod_of_integral {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (Φ : α → β → T → E) (a : α → T → E)
    (ha : ∀ x t, ∫ y, Φ x y t ∂ν = a x t) :
    outerLIntegral μ (fun x => ⨆ t, ‖a x t‖ₑ) ≤
      outerLIntegral (μ.prod ν) (fun p => ⨆ t, ‖Φ p.1 p.2 t‖ₑ) := by
  refine (outerLIntegral_mono fun x => ?_).trans
    (outerLIntegral_lintegral_le_outerLIntegral_prod (μ := μ) (ν := ν)
      (fun p => ⨆ t, ‖Φ p.1 p.2 t‖ₑ))
  refine iSup_le fun t => ?_
  rw [← ha x t]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_mono fun y => le_iSup (fun t => ‖Φ x y t‖ₑ) t)

end Jensen

/-- **Outer integrals over a countable discrete factor** (the factorization `E* = E_Y E*_Z` of
Lemma 1.2.7, p. 11, used in the proof of Lemma 3.6.5, p. 491, here with equality): on `μ × ν`
with `ν` on a countable space with measurable singletons, `E*T = ∫ E*_μ T(·, b) dν(b)`. -/
theorem outerLIntegral_prod_eq_lintegral_of_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] {μ : Measure α}
    [IsFiniteMeasure μ] {ν : Measure β} [SFinite ν] (T : α × β → ℝ≥0∞) :
    outerLIntegral (μ.prod ν) T = ∫⁻ b, outerLIntegral μ (fun a => T (a, b)) ∂ν := by
  refine le_antisymm (outerLIntegral_prod_le_lintegral_outerLIntegral T) ?_
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hTU => ?_
  rw [lintegral_prod_symm _ hU.aemeasurable]
  exact lintegral_mono fun b => outerLIntegral_le_lintegral
    (hU.comp measurable_prodMk_right) fun a => hTU (a, b)

section FiniteSums

variable {𝒳 T E : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup E]

/-- The outer mean `E*‖∑_{i ∈ ι} Z(Xᵢ)‖_T`, `X ~ P^ι`, of the sum of `#ι` i.i.d. processes
`Z(Xᵢ)`, with `‖z‖_T = sup_t ‖z(t)‖` in `[0, ∞]` (library notation for the book's
`E*‖∑ Zᵢ‖_𝓕`, §3.6.2, p. 490). -/
noncomputable def piSumOuterMean (P : Measure 𝒳) (Z : 𝒳 → T → E) (ι : Type*) [Fintype ι] :
    ℝ≥0∞ :=
  outerLIntegral (Measure.pi fun _ : ι => P) (fun x => ⨆ t, ‖∑ i, Z (x i) t‖ₑ)

variable (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → T → E)

/-- `piSumOuterMean` depends only on the number of summands: it is invariant under relabelling
of the index type. -/
theorem piSumOuterMean_congr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    piSumOuterMean P Z ι = piSumOuterMean P Z κ := by
  have he := measurePreserving_piCongrLeft (α := fun _ : κ => 𝒳) (fun _ : κ => P) e
  rw [piSumOuterMean, piSumOuterMean,
    ← outerLIntegral_comp_measurableEquiv _ he]
  congr 1
  funext x
  simp only [Function.comp_apply]
  congr 1
  funext t
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- The outer mean of a sub-sum over `{i : p i}` under `P^ι` equals the outer mean of a sum of
`#{i : p i}` terms (the coordinate projection is perfect, Lemma 1.2.5, p. 10). -/
theorem outerLIntegral_pi_sum_filter {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    outerLIntegral (Measure.pi fun _ : ι => P)
        (fun x => ⨆ t, ‖∑ i ∈ univ.filter p, Z (x i) t‖ₑ) =
      piSumOuterMean P Z {i // p i} := by
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => P) p
  rw [piSumOuterMean, ← outerLIntegral_comp_fst (μ₂ := Measure.pi fun _ : {i // ¬p i} => P)
    (fun y : {i // p i} → 𝒳 => ⨆ t, ‖∑ j, Z (y j) t‖ₑ),
    ← outerLIntegral_comp_measurableEquiv _ he]
  congr 1
  funext x
  show _ = ⨆ t, ‖∑ j : {i // p i}, Z (x j) t‖ₑ
  congr 1
  funext t
  congr 1
  exact Finset.sum_subtype _ (fun i => by simp) (fun i => Z (x i) t)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- **Adding independent mean-zero terms increases the outer mean** (proof of Lemma 3.6.5,
p. 491): for zero-mean `Z`, `E*‖∑_{i : p i} Zᵢ‖ ≤ E*‖∑_{i ∈ ι} Zᵢ‖`. -/
theorem piSumOuterMean_subtype_le (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    piSumOuterMean P Z {i // p i} ≤ piSumOuterMean P Z ι := by
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => P) p
  have key : piSumOuterMean P Z ι =
      outerLIntegral ((Measure.pi fun _ : {i // p i} => P).prod
        (Measure.pi fun _ : {i // ¬p i} => P))
        (fun q => ⨆ t, ‖(∑ j, Z (q.1 j) t) + ∑ l, Z (q.2 l) t‖ₑ) := by
    rw [piSumOuterMean, ← outerLIntegral_comp_measurableEquiv _ he]
    congr 1
    funext x
    show _ = ⨆ t, ‖(∑ j : {i // p i}, Z (x j) t) + ∑ l : {i // ¬p i}, Z (x l) t‖ₑ
    congr 1
    funext t
    rw [Fintype.sum_subtype_add_sum_subtype p (fun i => Z (x i) t)]
  rw [key, piSumOuterMean]
  refine outerLIntegral_iSup_enorm_le_prod_of_integral
    (μ := Measure.pi fun _ : {i // p i} => P) (ν := Measure.pi fun _ : {i // ¬p i} => P)
    (fun y w t => (∑ j, Z (y j) t) + ∑ l, Z (w l) t) (fun y t => ∑ j, Z (y j) t)
    fun y t => ?_
  have hint : ∀ l : {i // ¬p i}, Integrable (fun w : {i // ¬p i} → 𝒳 => Z (w l) t)
      (Measure.pi fun _ : {i // ¬p i} => P) := fun l =>
    integrable_comp_eval (μ := fun _ : {i // ¬p i} => P) (i := l) (f := fun x => Z x t) (hZi t)
  have hl : ∀ l : {i // ¬p i},
      ∫ w : {i // ¬p i} → 𝒳, Z (w l) t ∂(Measure.pi fun _ : {i // ¬p i} => P) = 0 := by
    intro l
    rw [integral_comp_eval (μ := fun _ : {i // ¬p i} => P) (i := l) (f := fun x => Z x t)
      (hZi t).aestronglyMeasurable, hZ0 t]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ => hint l),
    integral_finsetSum _ fun l _ => hint l]
  simp [hl]

/-- **Monotonicity of `k ↦ E*‖Sₖ‖`** (proof of Theorem 3.6.6, p. 491: "non-decreasing in `|k|` by
Jensen's inequality"), for zero-mean `Z`. -/
theorem piSumOuterMean_fin_mono (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) {a b : ℕ} (h : a ≤ b) :
    piSumOuterMean P Z (Fin a) ≤ piSumOuterMean P Z (Fin b) := by
  let e : Fin a ≃ {i : Fin b // (i : ℕ) < a} :=
    { toFun := fun j => ⟨⟨j, j.2.trans_le h⟩, j.2⟩
      invFun := fun i => ⟨i.1, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [piSumOuterMean_congr P Z e]
  exact piSumOuterMean_subtype_le P Z hZi hZ0 _

/-- `E*‖∑_{i ∈ ι} Zᵢ‖ ≤ E*‖S_b‖` whenever `#ι ≤ b`, for zero-mean `Z`. -/
theorem piSumOuterMean_le_of_card_le (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) {ι : Type*} [Fintype ι] {b : ℕ}
    (h : Fintype.card ι ≤ b) : piSumOuterMean P Z ι ≤ piSumOuterMean P Z (Fin b) := by
  rw [piSumOuterMean_congr P Z (Fintype.equivFin ι)]
  exact piSumOuterMean_fin_mono P Z hZi hZ0 h

/-- **Le Cam's Poissonization lemma, general thinning form** (Lemma 3.6.5, p. 490, and its proof,
p. 491, for an arbitrary multiplicity law): if `Y₁, …, Yₙ` are i.i.d. with law `q` on `ℕ` and
independent of the i.i.d. zero-mean processes, then
`q{Y ≠ 0} · E*‖Sₙ‖ ≤ E E*‖S_{Y₁ + ⋯ + Yₙ}‖`. The book's case is `q = Po(1)`,
`q{Y ≠ 0} = 1 − e⁻¹`. -/
theorem measure_ne_zero_mul_piSumOuterMean_le (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) (q : Measure ℕ) [IsProbabilityMeasure q] (n : ℕ) :
    q {k | k ≠ 0} * piSumOuterMean P Z (Fin n) ≤
      ∫⁻ y, piSumOuterMean P Z (Fin (∑ i, y i)) ∂(Measure.pi fun _ : Fin n => q) := by
  set Q := Measure.pi fun _ : Fin n => q
  set c : ℝ≥0 := (q {k | k ≠ 0}).toNNReal
  have hc : (c : ℝ≥0∞) = q {k | k ≠ 0} := ENNReal.coe_toNNReal (measure_ne_top _ _)
  set Φ : (Fin n → 𝒳) → (Fin n → ℕ) → T → E :=
    fun x y t => ∑ i, (if y i = 0 then (0 : ℝ) else 1) • Z (x i) t
  have hind : (fun k : ℕ => if k = 0 then (0 : ℝ) else 1) =
      {k | k ≠ 0}.indicator (fun _ => 1) := by
    funext k
    by_cases hk : k = 0 <;> simp [hk]
  have hint : ∀ x t, ∫ y, Φ x y t ∂Q = (c : ℝ) • ∑ i, Z (x i) t := by
    intro x t
    rw [integral_finsetSum _ fun i _ => Integrable.smul_const
      (integrable_comp_eval (μ := fun _ : Fin n => q) (i := i)
        (f := fun k : ℕ => if k = 0 then (0 : ℝ) else 1)
        (by rw [hind]; exact (integrable_const _).indicator (to_countable _).measurableSet)) _,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_const, integral_comp_eval (μ := fun _ : Fin n => q) (i := i)
      (f := fun k : ℕ => if k = 0 then (0 : ℝ) else 1)
      (measurable_of_countable _).aestronglyMeasurable, hind,
      integral_indicator_const _ (to_countable _).measurableSet, smul_eq_mul, mul_one,
      measureReal_def, ← hc, ENNReal.coe_toReal]
  have h1 : (c : ℝ≥0∞) * piSumOuterMean P Z (Fin n) =
      outerLIntegral (Measure.pi fun _ : Fin n => P)
        (fun x => ⨆ t, ‖(c : ℝ) • ∑ i, Z (x i) t‖ₑ) := by
    rw [piSumOuterMean, ← outerLIntegral_const_mul]
    congr 1
    funext x
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun t => ?_
    rw [eNorm_smul]
    congr 1
    rw [← ofReal_norm, Real.norm_eq_abs]
    simp [NNReal.abs_eq]
  have hsec : ∀ y : Fin n → ℕ, outerLIntegral (Measure.pi fun _ : Fin n => P)
      (fun x => ⨆ t, ‖Φ x y t‖ₑ) ≤ piSumOuterMean P Z (Fin (∑ i, y i)) := by
    intro y
    have hrw : (fun x : Fin n → 𝒳 => ⨆ t, ‖Φ x y t‖ₑ) =
        fun x => ⨆ t, ‖∑ i ∈ univ.filter (fun i => y i ≠ 0), Z (x i) t‖ₑ := by
      funext x
      congr 1
      funext t
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : y i = 0 <;> simp [hi]
    rw [hrw, outerLIntegral_pi_sum_filter]
    refine piSumOuterMean_le_of_card_le P Z hZi hZ0 ?_
    rw [Fintype.card_subtype]
    calc (univ.filter fun i => y i ≠ 0).card
        = ∑ i ∈ univ.filter (fun i => y i ≠ 0), 1 := by simp
      _ ≤ ∑ i ∈ univ.filter (fun i => y i ≠ 0), y i :=
          Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, y i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc q {k | k ≠ 0} * piSumOuterMean P Z (Fin n)
      = (c : ℝ≥0∞) * piSumOuterMean P Z (Fin n) := by rw [hc]
    _ = _ := h1
    _ ≤ outerLIntegral ((Measure.pi fun _ : Fin n => P).prod Q)
          (fun p => ⨆ t, ‖Φ p.1 p.2 t‖ₑ) :=
        outerLIntegral_iSup_enorm_le_prod_of_integral Φ _ hint
    _ ≤ ∫⁻ y, outerLIntegral (Measure.pi fun _ : Fin n => P)
          (fun x => ⨆ t, ‖Φ x y t‖ₑ) ∂Q :=
        outerLIntegral_prod_le_lintegral_outerLIntegral _
    _ ≤ _ := lintegral_mono hsec

end FiniteSums

section PoissonLaw

/-- `Po(0)` is the point mass at `0`. -/
theorem poissonMeasure_zero_eq_dirac : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [poissonMeasure_singleton]
  rcases k with _ | k
  · simp
  · simp

/-- The sum of `n` i.i.d. `Po(r)` variables is `Po(nr)` (used in §3.6.2, p. 490, to write the
Kac process as a sum of `n` i.i.d. Poisson processes). -/
theorem map_sum_pi_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    (Measure.pi fun _ : Fin n => poissonMeasure r).map (fun y => ∑ i, y i) =
      poissonMeasure (n * r) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_of_countable _)]
    simp [poissonMeasure_zero_eq_dirac]
  | succ n ih =>
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => poissonMeasure r) 0
    have hg : Measurable fun p : ℕ × (Fin n → ℕ) => p.1 + ∑ i, p.2 i :=
      measurable_of_countable _
    have hcomp : (fun y : Fin (n + 1) → ℕ => ∑ i, y i) =
        (fun p : ℕ × (Fin n → ℕ) => p.1 + ∑ i, p.2 i) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℕ) 0 := by
      funext y
      simp [Fin.sum_univ_succ, Fin.tail]
    rw [hcomp, ← Measure.map_map hg he.measurable, he.map_eq]
    have hsplit : (fun p : ℕ × (Fin n → ℕ) => p.1 + ∑ i, p.2 i) =
        (fun p : ℕ × ℕ => p.1 + p.2) ∘ Prod.map id (fun w : Fin n → ℕ => ∑ i, w i) := rfl
    rw [hsplit, ← Measure.map_map (measurable_of_countable _)
      (measurable_id.prodMap (measurable_of_countable _)),
      ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable _), Measure.map_id]
    rw [ih]
    change poissonMeasure r ∗ poissonMeasure (n * r) = _
    rw [poissonMeasure_conv_poissonMeasure]
    congr 1
    push_cast
    ring

end PoissonLaw

section PoissonMoments

open scoped Nat

/-- The mean of `Po(r)` is `r`, as a series. -/
theorem hasSum_poisson_mul_self (r : ℝ≥0) :
    HasSum (fun k : ℕ => Real.exp (-r) * r ^ k / k ! * k) r := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  convert h using 1
  funext j
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  push_cast
  field_simp

/-- The second factorial moment of `Po(r)` is `r²`, as a series. -/
theorem hasSum_poisson_mul_descFactorial (r : ℝ≥0) :
    HasSum (fun k : ℕ => Real.exp (-r) * r ^ k / k ! * (k * (k - 1 : ℝ))) (r ^ 2) := by
  have h := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    Nat.cast_one, zero_mul, mul_zero, sub_self, zero_add, sub_zero]
  convert h using 1
  funext j
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_add]
  push_cast
  field_simp
  ring

/-- The variance of `Po(r)` is `r`, as a series. -/
theorem hasSum_poisson_mul_sub_sq (r : ℝ≥0) :
    HasSum (fun k : ℕ => Real.exp (-r) * r ^ k / k ! * ((k : ℝ) - r) ^ 2) r := by
  have h := ((hasSum_poisson_mul_descFactorial r).add
    ((hasSum_poisson_mul_self r).mul_left (1 - 2 * (r : ℝ)))).add
    ((hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ 2))
  convert h using 1
  · funext k
    ring
  · ring

/-- **Chebyshev's inequality for the Poisson law** (used in the proof of Theorem 3.6.6, p. 491):
`Po(r){k : |k − r| > a} ≤ r / a²` for `a > 0`. -/
theorem poissonMeasure_lt_abs_sub_le (r : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    poissonMeasure r {k | a < |(k : ℝ) - r|} ≤ ENNReal.ofReal (r / a ^ 2) := by
  set g : ℕ → ℝ := fun k => ((k : ℝ) - r) ^ 2
  have hs := hasSum_poisson_mul_sub_sq r
  have hgi : Integrable g (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun k => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hint : ∫ k, g k ∂poissonMeasure r = r := by
    rw [integral_poissonMeasure]
    simpa [smul_eq_mul] using hs.tsum_eq
  have hlin : ∫⁻ k, ENNReal.ofReal (g k) ∂poissonMeasure r = ENNReal.ofReal r := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun k => sq_nonneg _),
      hint]
  have ha2 : (0 : ℝ) < a ^ 2 := by positivity
  calc poissonMeasure r {k | a < |(k : ℝ) - r|}
      ≤ poissonMeasure r {k | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (g k)} := by
        refine measure_mono fun k (hk : a < |(k : ℝ) - r|) => ?_
        show ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (((k : ℝ) - r) ^ 2)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs ((k : ℝ) - r)]
        exact pow_le_pow_left₀ ha.le hk.le 2
    _ ≤ (∫⁻ k, ENNReal.ofReal (g k) ∂poissonMeasure r) / ENNReal.ofReal (a ^ 2) :=
        meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
          (ENNReal.ofReal_pos.2 ha2).ne' ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (r / a ^ 2) := by
        rw [hlin, ENNReal.ofReal_div_of_pos ha2]

end PoissonMoments

section LeCam

variable {𝒳 T E : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → T → E)

/-- **Le Cam's Poissonization lemma** (Lemma 3.6.5, p. 490), with Poisson rate `r`:
`(1 − e^{−r}) E*‖Sₙ‖ ≤ E E*‖S_N‖ = ∑_k Po(nr){k} E*‖S_k‖`. For `r = 1` this is the book's
`(1 − e⁻¹) E*‖∑_{i ≤ n} Zᵢ‖ ≤ E*‖∑_{i ≤ Nₙ} Zᵢ‖`, `Nₙ ~ Po(n)`; the right side is identified as an
outer expectation on the product space in `leCam_poissonization_canonLaw`. -/
theorem leCam_poissonization (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) (r : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (1 - Real.exp (-r)) * piSumOuterMean P Z (Fin n) ≤
      ∫⁻ k, piSumOuterMean P Z (Fin k) ∂poissonMeasure (n * r) := by
  have hq : poissonMeasure r {k | k ≠ 0} = ENNReal.ofReal (1 - Real.exp (-r)) := by
    have : {k : ℕ | k ≠ 0} = {0}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    simp
  rw [← hq, ← map_sum_pi_poissonMeasure r n,
    lintegral_map measurable_from_nat (measurable_of_countable _)]
  exact measure_ne_zero_mul_piSumOuterMean_le P Z hZi hZ0 _ n

end LeCam

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Split a sequence into its first `k` terms and the shifted tail. -/
def seqSplitAt (k : ℕ) : (ℕ → 𝒳) ≃ᵐ (Fin k → 𝒳) × (ℕ → 𝒳) where
  toFun ω := (fun j => ω j, fun i => ω (k + i))
  invFun p i := if h : i < k then p.1 ⟨i, h⟩ else p.2 (i - k)
  left_inv ω := by
    funext i
    by_cases h : i < k
    · simp [h]
    · simp only [h, dite_false]
      congr 1
      omega
  right_inv p := by
    refine Prod.ext (funext fun j => by simp [j.2]) (funext fun i => ?_)
    simp
  measurable_toFun :=
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i => ?_
    show Measurable fun p : (Fin k → 𝒳) × (ℕ → 𝒳) =>
      if h : i < k then p.1 ⟨i, h⟩ else p.2 (i - k)
    by_cases h : i < k
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, dite_false]
      exact (measurable_pi_apply _).comp measurable_snd

/-- The split `ω ↦ ((ω₀, …, ω_{k−1}), (ω_k, ω_{k+1}, …))` carries `P^∞` to `P^k × P^∞`. -/
theorem measurePreserving_seqSplitAt (P : Measure 𝒳) [IsProbabilityMeasure P] (k : ℕ) :
    MeasurePreserving (seqSplitAt k) (canonLaw P)
      ((Measure.pi fun _ : Fin k => P).prod (canonLaw P)) := by
  set A : (ℕ → 𝒳) → Fin k → 𝒳 := fun ω j => ω j
  set B : (ℕ → 𝒳) → ℕ → 𝒳 := fun ω i => ω (k + i)
  have hA : Measurable A := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hB : Measurable B := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x)
    (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hi
  have hST : Disjoint {i : ℕ | i < k} {i | k ≤ i} :=
    Set.disjoint_left.2 fun i (h1 : i < k) (h2 : k ≤ i) => absurd h1 (not_lt.2 h2)
  have hind := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi hST
  have hAB : IndepFun A B (canonLaw P) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
    · show MeasurableSpace.comap A MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : ℕ | i < k}) =>
        MeasurableSpace.comap (fun ω : ℕ → 𝒳 => ω i) inferInstance) (j : ℕ) j.2 le_rfl
    · show MeasurableSpace.comap B MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : ℕ | k ≤ i}) =>
        MeasurableSpace.comap (fun ω : ℕ → 𝒳 => ω i) inferInstance) (k + i)
        (Nat.le_add_right k i) le_rfl
  have hmA : (canonLaw P).map A = Measure.pi fun _ : Fin k => P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) Fin.val_injective
  have hmB : (canonLaw P).map B = canonLaw P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P)
      (f := fun i => k + i) fun i j h => by simpa using h
  refine ⟨(seqSplitAt k).measurable, ?_⟩
  have : (seqSplitAt k : (ℕ → 𝒳) → (Fin k → 𝒳) × (ℕ → 𝒳)) = fun ω => (A ω, B ω) := rfl
  rw [this, (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB,
    hmA, hmB]

/-- `‖Sₖ‖_T = sup_t ‖∑_{i < k} Z(ωᵢ)(t)‖` on the sequence space, in `[0, ∞]`. -/
noncomputable def seqPartialSumSup {T E : Type*} [NormedAddCommGroup E] (Z : 𝒳 → T → E)
    (k : ℕ) (ω : ℕ → 𝒳) : ℝ≥0∞ :=
  ⨆ t, ‖∑ i ∈ range k, Z (ω i) t‖ₑ

variable {T E : Type*} [NormedAddCommGroup E] (P : Measure 𝒳) [IsProbabilityMeasure P]
  (Z : 𝒳 → T → E)

/-- `E*‖Sₖ‖` on the canonical space `(𝒳^∞, P^∞)` equals `E*‖Sₖ‖` on `(𝒳^k, P^k)`. -/
theorem outerLIntegral_seqPartialSumSup (k : ℕ) :
    outerLIntegral (canonLaw P) (seqPartialSumSup Z k) = piSumOuterMean P Z (Fin k) := by
  rw [piSumOuterMean, ← outerLIntegral_comp_fst (μ₂ := canonLaw P)
    (fun y : Fin k → 𝒳 => ⨆ t, ‖∑ j, Z (y j) t‖ₑ),
    ← outerLIntegral_comp_measurableEquiv _ (measurePreserving_seqSplitAt P k)]
  congr 1
  funext ω
  simp only [Function.comp_apply, seqPartialSumSup, Finset.sum_range]
  rfl

/-- The block sum `∑_{s ≤ i < s + d} Zᵢ` has outer mean at most `E*‖S_d‖`. -/
theorem outerLIntegral_seqPartialSumSup_shift_le (s d : ℕ) :
    outerLIntegral (canonLaw P) (fun ω => seqPartialSumSup Z d (fun i => ω (s + i))) ≤
      piSumOuterMean P Z (Fin d) := by
  have hY : Measurable fun (ω : ℕ → 𝒳) (i : ℕ) => ω (s + i) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  refine (outerLIntegral_comp_le (Pr := canonLaw P) hY (seqPartialSumSup Z d)).trans_eq ?_
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P)
    (f := fun i => s + i) fun i j h => by simpa using h]
  exact outerLIntegral_seqPartialSumSup P Z d

/-- **Le Cam's Poissonization lemma** (Lemma 3.6.5, p. 490), in the book's form: on
`(𝒳^∞, P^∞) × (ℕ, Po(n))`, with `Nₙ` the second coordinate (independent of the data),
`(1 − e⁻¹) E*‖∑_{i < n} Zᵢ‖ ≤ E*‖∑_{i < Nₙ} Zᵢ‖`. -/
theorem leCam_poissonization_canonLaw [NormedSpace ℝ E] [CompleteSpace E]
    (hZi : ∀ t, Integrable (fun x => Z x t) P) (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) (n : ℕ) :
    ENNReal.ofReal (1 - Real.exp (-1)) * outerLIntegral (canonLaw P) (seqPartialSumSup Z n) ≤
      outerLIntegral ((canonLaw P).prod (poissonMeasure n))
        (fun p => seqPartialSumSup Z p.2 p.1) := by
  rw [outerLIntegral_prod_eq_lintegral_of_countable]
  simp_rw [outerLIntegral_seqPartialSumSup]
  have := leCam_poissonization P Z hZi hZ0 1 n
  simpa using this

/-- `E*‖S_k − S_n‖ ≤ E*‖S_m‖` whenever `|k − n| ≤ m` (proof of Theorem 3.6.6, p. 491). -/
theorem outerLIntegral_seqPartialSumSup_sub_le [NormedSpace ℝ E] [CompleteSpace E]
    (hZi : ∀ t, Integrable (fun x => Z x t) P) (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0)
    {k n m : ℕ} (hk : k ≤ n + m) (hn : n ≤ k + m) :
    outerLIntegral (canonLaw P)
        (fun ω => ⨆ t, ‖∑ i ∈ range k, Z (ω i) t - ∑ i ∈ range n, Z (ω i) t‖ₑ) ≤
      piSumOuterMean P Z (Fin m) := by
  rcases le_total n k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hrw : (fun ω : ℕ → 𝒳 =>
        ⨆ t, ‖∑ i ∈ range (n + d), Z (ω i) t - ∑ i ∈ range n, Z (ω i) t‖ₑ) =
        fun ω => seqPartialSumSup Z d (fun i => ω (n + i)) := by
      funext ω
      simp [seqPartialSumSup, Finset.sum_range_add]
    rw [hrw]
    exact (outerLIntegral_seqPartialSumSup_shift_le P Z n d).trans
      (piSumOuterMean_fin_mono P Z hZi hZ0 (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hrw : (fun ω : ℕ → 𝒳 =>
        ⨆ t, ‖∑ i ∈ range k, Z (ω i) t - ∑ i ∈ range (k + d), Z (ω i) t‖ₑ) =
        fun ω => seqPartialSumSup Z d (fun i => ω (k + i)) := by
      funext ω
      simp [seqPartialSumSup, Finset.sum_range_add]
    rw [hrw]
    exact (outerLIntegral_seqPartialSumSup_shift_le P Z k d).trans
      (piSumOuterMean_fin_mono P Z hZi hZ0 (by omega))

/-- **Core estimate of Theorem 3.6.6** (p. 491), for any sample-size law `ρ` independent of the
data: on `(𝒳^∞, P^∞) × (ℕ, ρ)`, for `0 < c < ∞` and `m ∈ ℕ`,
`P*(‖S_N − S_n‖ > c) ≤ ρ{k : |k − n| > m} + E*‖S_m‖ / c`. -/
theorem measure_lt_randomPartialSum_sub_le [NormedSpace ℝ E] [CompleteSpace E]
    (hZi : ∀ t, Integrable (fun x => Z x t) P) (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n m : ℕ) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hc' : c ≠ ⊤) :
    ((canonLaw P).prod ρ)
        {p | c < ⨆ t, ‖∑ i ∈ range p.2, Z (p.1 i) t - ∑ i ∈ range n, Z (p.1 i) t‖ₑ} ≤
      ρ {k | n + m < k ∨ k + m < n} + piSumOuterMean P Z (Fin m) / c := by
  set A := {p : (ℕ → 𝒳) × ℕ |
    c < ⨆ t, ‖∑ i ∈ range p.2, Z (p.1 i) t - ∑ i ∈ range n, Z (p.1 i) t‖ₑ}
  set F := {k : ℕ | n + m < k ∨ k + m < n}
  have hF : MeasurableSet F := (to_countable _).measurableSet
  have hpt : ∀ k, outerLIntegral (canonLaw P)
      (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (ω, k)) ≤
      F.indicator (fun _ => (1 : ℝ≥0∞)) k + piSumOuterMean P Z (Fin m) / c := by
    intro k
    have hsec : (fun ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (ω, k)) =
        {ω : ℕ → 𝒳 | c < ⨆ t, ‖∑ i ∈ range k, Z (ω i) t - ∑ i ∈ range n, Z (ω i) t‖ₑ}.indicator
          fun _ => (1 : ℝ≥0∞) := by
      funext ω
      simp only [Set.indicator, A, Set.mem_ofPred_eq]
    rw [hsec, ← measure_eq_outerLIntegral_indicator]
    by_cases hk : k ∈ F
    · rw [Set.indicator_of_mem hk]
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hk, zero_add]
      simp only [F, Set.mem_ofPred_eq, not_or, not_lt] at hk
      exact (measure_lt_le_outerLIntegral_div _ _ hc hc').trans
        (ENNReal.div_le_div_right
          (outerLIntegral_seqPartialSumSup_sub_le P Z hZi hZ0 hk.1 hk.2) c)
  rw [measure_eq_outerLIntegral_indicator]
  refine (outerLIntegral_prod_le_lintegral_outerLIntegral _).trans ?_
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator hF), lintegral_indicator_const hF,
    lintegral_const, measure_univ, mul_one, one_mul]

end Canonical

section KacRate

variable {𝒳 T E : Type*} [MeasurableSpace 𝒳] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (P : Measure 𝒳) [IsProbabilityMeasure P] (Z : 𝒳 → T → E)

/-- **Theorem 3.6.6, rate part** (p. 491), explicit form: if `E*‖S_m‖ ≤ C √m` for all `m` (for a
Donsker class this is Lemma 2.3.11, p. 178, taken here as the hypothesis `hC`), then for
`Nₙ ~ Po(n)` independent of the data, `n ≥ 1` and `M, K > 0`,
`P*(‖S_{Nₙ} − Sₙ‖ > K n^{1/4}) ≤ M⁻² + C √M / K`; hence
`‖𝔾ₙ − 𝔾'ₙ‖* = n^{−1/2} ‖Sₙ − S_{Nₙ}‖* = O_P(n^{−1/4})`. -/
theorem measure_lt_poissonPartialSum_sub_le (hZi : ∀ t, Integrable (fun x => Z x t) P)
    (hZ0 : ∀ t, ∫ x, Z x t ∂P = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P Z (Fin m) ≤ ENNReal.ofReal (C * Real.sqrt m))
    {n : ℕ} (hn : 0 < n) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ t, ‖∑ i ∈ range p.2, Z (p.1 i) t - ∑ i ∈ range n, Z (p.1 i) t‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hn')
  have hKs : 0 < K * Real.sqrt (Real.sqrt n) := mul_pos hK hs
  have hc : ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hKs
  refine (measure_lt_randomPartialSum_sub_le P Z hZi hZ0 _ n ⌊M * Real.sqrt n⌋₊ hc
    ENNReal.ofReal_ne_top).trans (add_le_add ?_ ?_)
  · have hMn : 0 < M * Real.sqrt n := mul_pos hM (Real.sqrt_pos.2 hn')
    have hlt : M * Real.sqrt n < (⌊M * Real.sqrt n⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    refine (measure_mono fun k hk => ?_).trans
      ((poissonMeasure_lt_abs_sub_le (n : ℝ≥0) hMn).trans (le_of_eq ?_))
    · simp only [Set.mem_ofPred_eq, NNReal.coe_natCast] at hk ⊢
      rcases hk with hk | hk
      · have : (n : ℝ) + ⌊M * Real.sqrt n⌋₊ + 1 ≤ k := by exact_mod_cast hk
        rw [abs_of_pos (by linarith)]
        linarith
      · have : (k : ℝ) + ⌊M * Real.sqrt n⌋₊ + 1 ≤ n := by exact_mod_cast hk
        rw [abs_of_neg (by linarith)]
        linarith
    · congr 1
      rw [NNReal.coe_natCast, mul_pow, Real.sq_sqrt hn'.le]
      field_simp
  · refine (ENNReal.div_le_div_right (hC _) _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hKs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm : Real.sqrt (⌊M * Real.sqrt n⌋₊ : ℝ) ≤ Real.sqrt M * Real.sqrt (Real.sqrt n) := by
      rw [← Real.sqrt_mul hM.le]
      exact Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
    rw [div_le_div_iff₀ hKs hK]
    calc C * Real.sqrt (⌊M * Real.sqrt n⌋₊ : ℝ) * K
        ≤ C * (Real.sqrt M * Real.sqrt (Real.sqrt n)) * K := by gcongr
      _ = C * Real.sqrt M * (K * Real.sqrt (Real.sqrt n)) := by ring

end KacRate

section EmpiricalProcessCase

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- The centered evaluations `x ↦ f(x) − Pf` are integrable. -/
theorem integrable_centered_of_mem (h𝓕 : ∀ f ∈ 𝓕, Integrable f P) (f : 𝓕) :
    Integrable (fun x => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) P :=
  (h𝓕 f f.2).sub (integrable_const _)

/-- The centered evaluations `x ↦ f(x) − Pf` have mean zero. -/
theorem integral_centered_of_mem (h𝓕 : ∀ f ∈ 𝓕, Integrable f P) (f : 𝓕) :
    ∫ x, ((f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) ∂P = 0 := by
  rw [integral_sub (h𝓕 f f.2) (integrable_const _)]
  simp

/-- **Lemma 3.6.5 for the empirical process** (p. 490): for a class `𝓕` of integrable functions,
`(1 − e⁻¹) E*‖∑_{i < n} (δ_{Xᵢ} − P)‖_𝓕 ≤ E*‖∑_{i < Nₙ} (δ_{Xᵢ} − P)‖_𝓕`, `Nₙ ~ Po(n)`. -/
theorem leCam_poissonization_empirical (h𝓕 : ∀ f ∈ 𝓕, Integrable f P) (n : ℕ) :
    ENNReal.ofReal (1 - Real.exp (-1)) * outerLIntegral (canonLaw P)
        (seqPartialSumSup (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) n) ≤
      outerLIntegral ((canonLaw P).prod (poissonMeasure n))
        (fun p => seqPartialSumSup
          (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) p.2 p.1) :=
  leCam_poissonization_canonLaw P _ (integrable_centered_of_mem P h𝓕)
    (integral_centered_of_mem P h𝓕) n

/-- **Theorem 3.6.6, rate part, for the empirical process** (p. 491): if
`E*‖∑_{i < m} (δ_{Xᵢ} − P)‖_𝓕 ≤ C √m` for all `m`, then
`P*(‖∑_{i < Nₙ} (δ_{Xᵢ} − P) − ∑_{i < n} (δ_{Xᵢ} − P)‖_𝓕 > K n^{1/4}) ≤ M⁻² + C √M / K`, i.e.
`‖𝔾ₙ − 𝔾'ₙ‖*_𝓕 = O_P(n^{−1/4})` with `𝔾'ₙ = n^{−1/2}(𝐍ₙ − Nₙ P)` the Kac-type process. -/
theorem measure_lt_kacEmpirical_sub_le (h𝓕 : ∀ f ∈ 𝓕, Integrable f P) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, piSumOuterMean P
      (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m))
    {n : ℕ} (hn : 0 < n) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) :=
  measure_lt_poissonPartialSum_sub_le P _ (integrable_centered_of_mem P h𝓕)
    (integral_centered_of_mem P h𝓕) hC0 hC hn hM hK

/-! ### The mean bound `E*‖Sₘ‖_𝓕 ≤ C √m` for concrete classes -/

omit [IsProbabilityMeasure P] in
/-- `‖∑_{i<m} (δ_{xᵢ} − P)‖_𝓕 = √m ‖𝔾ₘ‖_𝓕` (`empProcSup`), for `m ≥ 1`. -/
theorem iSup_enorm_sum_centered_eq_empProcSup {m : ℕ} (hm : 0 < m) (x : Fin m → 𝒳) :
    (⨆ f : 𝓕, ‖∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) =
      ENNReal.ofReal (Real.sqrt m) * empProcSup P 𝓕 x := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  rw [empProcSup, iSup_subtype', ENNReal.mul_iSup]
  refine iSup_congr fun f => ?_
  rw [empProc, abs_mul, abs_of_pos (inv_pos.2 hs), ← ENNReal.ofReal_mul hs.le, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul, Real.eNorm_eq_ofReal_abs]

theorem piSumOuterMean_centered_fin_zero :
    piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin 0) = 0 := by
  have h0 : (fun x : Fin 0 → 𝒳 =>
      ⨆ f : 𝓕, ‖∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) = fun _ => 0 := by
    funext x
    simp
  rw [piSumOuterMean, h0, outerLIntegral_of_measurable measurable_const]
  simp

/-- **The mean bound under bracketing** (Theorem 2.14.18′, p. 339, through
`outerLIntegral_empProcSup_le_bracketing_of_le`): if every `f ∈ 𝓕` is measurable with
`‖f‖_{P,B} ≤ δ`, then `E*‖Sₘ‖_𝓕 ≤ √m · 80 J̃ (1 + J̃/δ²)`, `J̃ = J̃_[](δ, 𝓕, ‖·‖_{P,B})`. -/
theorem piSumOuterMean_centered_le_bracketing {δ : ℝ} (hδ : 0 < δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ) (m : ℕ) :
    piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
      ENNReal.ofReal (Real.sqrt m) * (((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral P δ 𝓕 *
        (1 + bBracketingIntegral P δ 𝓕 / ENNReal.ofReal (δ ^ 2))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [piSumOuterMean_centered_fin_zero]
    exact bot_le
  rw [piSumOuterMean]
  simp_rw [iSup_enorm_sum_centered_eq_empProcSup P hm]
  refine (outerLIntegral_const_mul_le _ _).trans (mul_le_mul_right ?_ _)
  refine (outerLIntegral_empProcSup_le_bracketing_of_le P 𝓕 hm hδ h𝓕).trans
    (mul_le_mul_right (add_le_add le_rfl (ENNReal.div_le_div_left ?_ _)) _)
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.2 (Nat.one_le_cast.2 hm)))

/-- `hC` under a finite Bernstein bracketing integral: there is `C ≥ 0` with
`E*‖Sₘ‖_𝓕 ≤ C √m` for all `m`. -/
theorem exists_piSumOuterMean_centered_le_of_bracketing {δ : ℝ} (hδ : 0 < δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral P δ 𝓕 ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  have hB : ((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral P δ 𝓕 *
      (1 + bBracketingIntegral P δ 𝓕 / ENNReal.ofReal (δ ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hJ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.div_ne_top hJ (ENNReal.ofReal_pos.2 (pow_pos hδ 2)).ne'⟩)
  refine ⟨(((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral P δ 𝓕 *
      (1 + bBracketingIntegral P δ 𝓕 / ENNReal.ofReal (δ ^ 2))).toReal,
    ENNReal.toReal_nonneg, fun m => ?_⟩
  refine (piSumOuterMean_centered_le_bracketing P hδ h𝓕 m).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB, mul_comm]

/-- **The mean bound under a uniform entropy condition** (Theorem 2.14.1 in the library's form
`lintegral_empiricalSup_le_uniformEntropy`): for a countable class of measurable functions with
measurable envelope `F`, `E*‖Sₘ‖_𝓕 ≤ √m · 2 (1 + K J(1, 𝓕)) ‖F‖_{P,2}`. -/
theorem piSumOuterMean_centered_le_uniformEntropy (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (m : ℕ) :
    piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
      ENNReal.ofReal (Real.sqrt m) *
        (2 * (1 + rademacherConst * uniformEntropyIntegral 𝓕 F 2) * eLpNorm F 2 P) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [piSumOuterMean_centered_fin_zero]
    exact bot_le
  have := h𝓕c.to_subtype
  have hG : Measurable fun x : Fin m → 𝒳 =>
      ⨆ f : 𝓕, ‖∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ :=
    Measurable.iSup fun f => (Finset.measurable_sum _ fun i _ =>
      ((h𝓕m f f.2).comp (measurable_pi_apply i)).sub_const _).eNorm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hk : ENNReal.ofReal (Real.sqrt m) * ENNReal.ofReal (Real.sqrt m) *
      ‖((m : ℝ))⁻¹‖ₑ = 1 := by
    rw [Real.eNorm_of_nonneg (inv_nonneg.2 hm'.le), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_self_sqrt hm'.le,
      mul_inv_cancel₀ hm'.ne', ENNReal.ofReal_one]
  have hpt : ∀ x : Fin m → 𝒳,
      (⨆ f : 𝓕, ‖∑ i, ((f : 𝒳 → ℝ) (x i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ) =
        ENNReal.ofReal (Real.sqrt m) * (ENNReal.ofReal (Real.sqrt m) * empiricalSup P 𝓕 m x) := by
    intro x
    rw [empiricalSup, iSup_subtype', ENNReal.mul_iSup, ENNReal.mul_iSup]
    refine iSup_congr fun f => ?_
    rw [eNorm_mul, ← mul_assoc, ← mul_assoc, hk, one_mul]
  rw [piSumOuterMean, outerLIntegral_of_measurable hG]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_empiricalSup_le_uniformEntropy P h𝓕c h𝓕m hFm hF hm) _

/-- `hC` for a countable VC-subgraph class (Theorem 2.6.7 with Theorem 2.14.1, through
`uniformEntropyIntegral_lt_top_of_vcSubgraph`), with a measurable square-integrable envelope. -/
theorem exists_piSumOuterMean_centered_le_of_vcSubgraph (h𝓕c : 𝓕.Countable)
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) (hVC : IsVCSubgraph 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      piSumOuterMean P (fun x (f : 𝓕) => (f : 𝒳 → ℝ) x - ∫ z, (f : 𝒳 → ℝ) z ∂P) (Fin m) ≤
        ENNReal.ofReal (C * Real.sqrt m) := by
  obtain ⟨V, hV⟩ := hVC
  have hJ := uniformEntropyIntegral_lt_top_of_vcSubgraph V hFm hF0 h𝓕m hF hV 2
  have hB : 2 * (1 + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral 𝓕 F 2) *
      eLpNorm F 2 P ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hJ.ne⟩)) hF2.eLpNorm_ne_top
  refine ⟨(2 * (1 + (rademacherConst : ℝ≥0∞) * uniformEntropyIntegral 𝓕 F 2) *
      eLpNorm F 2 P).toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
  refine (piSumOuterMean_centered_le_uniformEntropy P h𝓕c h𝓕m hFm hF m).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB, mul_comm]

/-- **Theorem 3.6.6, rate part, for countable VC-subgraph classes** (p. 491): with
`Nₙ ~ Po(n)` independent of the data, there is `C ≥ 0` such that for all `n ≥ 1` and `M, K > 0`,
`P*(‖∑_{i<Nₙ} (δ_{Xᵢ} − P) − ∑_{i<n} (δ_{Xᵢ} − P)‖_𝓕 > K n^{1/4}) ≤ M⁻² + C √M / K`. -/
theorem exists_measure_lt_kacEmpirical_sub_le_of_vcSubgraph
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) (h𝓕c : 𝓕.Countable) (h𝓕m : ∀ f ∈ 𝓕, Measurable f)
    (hVC : IsVCSubgraph 𝓕) {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hF2 : MemLp F 2 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_piSumOuterMean_centered_le_of_vcSubgraph P h𝓕c h𝓕m hVC hFm hF0 hF hF2
  exact ⟨C, hC0, fun n hn M K hM hK => measure_lt_kacEmpirical_sub_le P h𝓕i hC0 hC hn hM hK⟩

/-- **Theorem 3.6.6, rate part, under bracketing** (p. 491): the same conclusion as
`exists_measure_lt_kacEmpirical_sub_le_of_vcSubgraph` for a class of measurable functions with
`‖f‖_{P,B} ≤ δ` and finite Bernstein bracketing integral `J̃_[](δ, 𝓕, ‖·‖_{P,B})`. -/
theorem exists_measure_lt_kacEmpirical_sub_le_of_bracketing
    (h𝓕i : ∀ f ∈ 𝓕, Integrable f P) {δ : ℝ} (hδ : 0 < δ)
    (h𝓕 : ∀ f ∈ 𝓕, Measurable f ∧ bernsteinFun P f ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral P δ 𝓕 ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : 𝓕, ‖∑ i ∈ range p.2, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P) -
            ∑ i ∈ range n, ((f : 𝒳 → ℝ) (p.1 i) - ∫ z, (f : 𝒳 → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  obtain ⟨C, hC0, hC⟩ := exists_piSumOuterMean_centered_le_of_bracketing P hδ h𝓕 hJ
  exact ⟨C, hC0, fun n hn M K hM hK => measure_lt_kacEmpirical_sub_le P h𝓕i hC0 hC hn hM hK⟩

end EmpiricalProcessCase

/-! ### Non-vacuity -/

/-- Le Cam's lemma applies to the half-line indicators `{1_{(−∞, s]} : s ∈ ℝ}` under any law on
`ℝ`: its hypotheses are met by a concrete, uncountable class. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] (n : ℕ) :
    ENNReal.ofReal (1 - Real.exp (-1)) * outerLIntegral (canonLaw P)
        (seqPartialSumSup (fun x (f : range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))) =>
          (f : ℝ → ℝ) x - ∫ z, (f : ℝ → ℝ) z ∂P) n) ≤
      outerLIntegral ((canonLaw P).prod (poissonMeasure n))
        (fun p => seqPartialSumSup
          (fun x (f : range fun s : ℝ => (Iic s).indicator (fun _ => (1 : ℝ))) =>
            (f : ℝ → ℝ) x - ∫ z, (f : ℝ → ℝ) z ∂P) p.2 p.1) :=
  leCam_poissonization_empirical P (by
    rintro _ ⟨s, rfl⟩
    exact (integrable_const 1).indicator measurableSet_Iic) n

/-- The rate theorem is not vacuous: its hypothesis `hC` holds for the rational half-line
indicators `{1_{(−∞, q]} : q ∈ ℚ}` under any law on `ℝ` (a countable VC-subgraph class with
envelope `1`), so `exists_measure_lt_kacEmpirical_sub_le_of_vcSubgraph` applies to it. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ M K : ℝ, 0 < M → 0 < K →
      ((canonLaw P).prod (poissonMeasure n))
        {p | ENNReal.ofReal (K * Real.sqrt (Real.sqrt n)) <
          ⨆ f : indicatorClass (range fun q : ℚ => Iic (q : ℝ)),
            ‖∑ i ∈ range p.2, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P) -
              ∑ i ∈ range n, ((f : ℝ → ℝ) (p.1 i) - ∫ z, (f : ℝ → ℝ) z ∂P)‖ₑ} ≤
      ENNReal.ofReal (1 / M ^ 2) + ENNReal.ofReal (C * Real.sqrt M / K) := by
  refine exists_measure_lt_kacEmpirical_sub_le_of_vcSubgraph P ?_
    ((countable_range _).image _) ?_
    (isVCSubgraph_indicatorClass (isVCClass_Iic.mono ?_)) (F := fun _ => 1) measurable_const
    (fun _ => zero_le_one) ?_ (memLp_const 1)
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact measurable_const.indicator measurableSet_Iic
  · rintro _ ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ z
    by_cases h : z ∈ Iic (q : ℝ) <;> simp [Set.indicator, h]

/-- The Poisson Chebyshev bound is not vacuous: for `Po(4)` and `a = 4` it gives `1/4`. -/
example : poissonMeasure 4 {k | (4 : ℝ) < |(k : ℝ) - (4 : ℝ≥0)|} ≤ ENNReal.ofReal (1 / 4) := by
  have h := poissonMeasure_lt_abs_sub_le 4 (a := 4) (by norm_num)
  norm_num at h ⊢
  exact h

end EmpiricalProcess
