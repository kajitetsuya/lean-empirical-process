/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ConvolutionProof
import EmpiricalProcess.Statistics.Poissonization
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Weak.FiniteDimCLT
import EmpiricalProcess.Weak.Marginals
import EmpiricalProcess.Donsker.LipschitzHypotheses

/-!
# The empirical process under contiguous alternatives

van der Vaart and Wellner (2023), §3.11, pp. 552–555: Lemma 3.11.11 (local asymptotic
normality, p. 554), the discussion before Theorem 3.11.12 (p. 554) and Theorem 3.11.12
(p. 555), with Example 3.11.6 (p. 552), Theorem 3.11.7 and Example 3.11.8 (pp. 552–553).

Under the null hypothesis the observations are the first `n` coordinates of `(𝒳^∞, P^∞)`
(`canonLaw P`, the space of the library's Donsker predicates), or equivalently `(𝒳ⁿ, Pⁿ)`
(`outerExp_canonLaw_seqTake`: the coordinate projection is perfect); under the alternative
they are `(𝒳ⁿ, Pₙⁿ)`. `seqTake n ω` is `(ω₀, …, ω_{n−1})`. The remainder of the expansion of
Lemma 3.11.11 is `lanRemainderSmall` of `EmpiricalProcess.Statistics.Contiguity`.

## Main results

* `weakConv_empProc_of_lan`: **Theorem 3.11.12, first assertion**, given the null half of
  Lemma 3.11.11 (`Rₙ → 0` in `Pⁿ`-probability) for a measurable `h ∈ L₂(P)` with `Ph = 0`:
  `Pₙⁿ ◁▷ Pⁿ`, and if `𝔾ₙ ⇝ ν` (tight) in `ℓ^∞(𝓕)` under `P`, then `𝔾ₙ ⇝ ν ∘ (· + c)⁻¹`
  under `Pₙⁿ`, `c(f) = P(fh)`; `weakConv_empProc_of_lan_of_isDonsker` is the form with
  `IsDonsker P 𝓕` and `‖P‖_𝓕 < ∞`, with `c ∈ ℓ^∞(𝓕)` supplied by `exists_lInf_integral_mul`.
* `mutuallyContiguous_of_lan`: the alternative half of Lemma 3.11.11 follows from the null half
  (contiguity).
* `tendsto_lanRemainderSmall_linPath`: Lemma 3.11.11 (null half) for the paths
  `dPₙ = (1 + g/√n) dP` (`linPath`) with measurable `|g| ≤ 1`.
* Non-vacuity: `weakConv_empProc_linPath_ratHalfLine` (rational half-line indicators under any
  law on `ℝ`, the path `linPath`), with `exists_linPath_score_nontrivial` (a nonzero score).
* Supporting results: `likelihoodRatio_pi_ae` (`dQⁿ/dPⁿ = ∏ dQ/dP(xᵢ)`), `pi_withDensity_eq`,
  `weakConv_canonLaw_seqTake_iff`, `exists_weakConv_sumLInf_empProc` (joint convergence of
  `(𝔾ₙ, 𝔾ₙ)` on a formal union of classes), `integral_cexp_mul_I_mul_cexp_of_char` (Gaussian
  tilting by analytic continuation), `leCamLaw_map_coordVec_eq` (Example 3.11.8 in `ℓ^∞`: the
  marginals of Le Cam's limit law are those of the shifted Gaussian process).

## Deviations from the book (the library's own choices)

* The book's proof shows joint asymptotic tightness of `(𝔾ₙ, Λₙ)` in `ℓ^∞(𝓕) × ℝ` and uses
  Prohorov's theorem twice. Here `(𝔾ₙ, 𝔾ₙh)` converges jointly on the formal union `𝓕 ⊕ {h}`
  (Problem 1.5.3, p. 40, via `exists_weakConv_sumLInf`), Slutsky's lemma (Lemma 1.10.2 (i))
  passes to `(𝔾ₙ, log dPₙⁿ/dPⁿ)` and `(𝔾ₙ, dPₙⁿ/dPⁿ)`, Le Cam's third lemma
  (`Contiguous.leCam_third`) gives the limit under `Pₙⁿ`, and that limit is identified with the
  law of `𝔾 + P(·h)` through its finite-dimensional marginals (both laws are tight,
  `measure_eq_of_map_coordVec_eq_of_isTight`) and characteristic functions, continued
  analytically in the direction of `𝔾h`.
* Only the null half of Lemma 3.11.11 is assumed; the alternative half is derived.
* Measurability of `h` and of the members of `𝓕` is the book's own assumption. The departures
  are: `𝓕 ⊆ L₂(P)` (`hF2`, used by the book's multivariate central limit theorem before the
  theorem), and, in the theorems that do not assume (3.11.10), `Ph = 0` and `Ph² < ∞` as
  hypotheses (under (3.11.10) they are part of Lemma 3.11.11, see `weakConv_empProc_of_dqm`).
  `‖P‖_𝓕 < ∞` is needed only for `c ∈ ℓ^∞(𝓕)`.
* `linPath` and its expansion are the library's own example; that `linPath` satisfies (3.11.10)
  is not formalized.

Lemma 3.11.11 for a general path satisfying (3.11.10) is proved in
`EmpiricalProcess.Statistics.LANDQM`, which imports this file: `lanExpansionStatement` discharges
`LANExpansionStatement`, and `weakConv_empProc_of_differentiableInQuadraticMean` is
`weakConv_empProc_of_dqm` without that hypothesis.

## Related files

* The second assertion of Theorem 3.11.12 (`‖√n(Pₙ − P)f − Pfh‖_𝓕 → 0` and
  `√n(ℙₙ − Pₙ) ⇝ 𝔾` under `‖Pₙf²‖_𝓕 = O(1)`) and Example 3.11.13 are in
  `EmpiricalProcess.Statistics.ContiguousAlternativesCentered` and (Example 3.11.13 in the book's
  form for `𝔾 ≢ 0`) `EmpiricalProcess.Statistics.KolmogorovSmirnovPower`; Theorem 3.11.9 is in
  `EmpiricalProcess.Statistics.ContiguityLogLikelihood`; §3.11.2 is in
  `EmpiricalProcess.Statistics.LANTriangular`, `ChangePointAlternatives`,
  `ChangePointSequential` and `Statistics.ChangePointCentered`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction

section Transfer

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- The first `n` coordinates of a sequence. -/
def seqTake (n : ℕ) (ω : ℕ → 𝒳) : Fin n → 𝒳 := fun i => ω i

/-- The coordinate projection `𝒳^∞ → 𝒳ⁿ` is perfect (Lemma 1.2.5, p. 10): for bounded `g`,
`E*g(X₁, …, Xₙ)` is the same on `(𝒳^∞, P^∞)` and on `(𝒳ⁿ, Pⁿ)`. -/
theorem outerExp_canonLaw_seqTake {n : ℕ} {g : (Fin n → 𝒳) → ℝ} (hg : IsBoundedMap g) :
    outerExp (canonLaw P) (fun ω => g (seqTake n ω)) =
      outerExp (Measure.pi fun _ : Fin n => P) g := by
  obtain ⟨C, hC⟩ := hg
  have hg' : IsBoundedMap fun ω => g (seqTake n ω) := ⟨C, fun ω => hC _⟩
  have h0 : ∀ y, 0 ≤ g y + C := fun y => by linarith [neg_abs_le (g y), hC y]
  have key : outerExp (canonLaw P) (fun ω => g (seqTake n ω) + C) =
      outerExp (Measure.pi fun _ : Fin n => P) (fun y => g y + C) := by
    rw [outerExp_eq_toReal_outerLIntegral (hg'.add_const C) fun ω => h0 _,
      outerExp_eq_toReal_outerLIntegral (IsBoundedMap.add_const ⟨C, hC⟩ C) h0]
    congr 1
    rw [← outerLIntegral_comp_fst (μ₂ := canonLaw P) (fun y => ENNReal.ofReal (g y + C)),
      ← outerLIntegral_comp_measurableEquiv _ (measurePreserving_seqSplitAt P n)]
    rfl
  rwa [outerExp_add_const hg', outerExp_add_const ⟨C, hC⟩, add_left_inj] at key

/-- Weak convergence of maps of the first `n` coordinates is the same on `(𝒳^∞, P^∞)` and on
`(𝒳ⁿ, Pⁿ)` (the projection is perfect). -/
theorem weakConv_canonLaw_seqTake_iff {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {X : ∀ n : ℕ, (Fin n → 𝒳) → D} {l : Filter ℕ} {L : Measure D} :
    WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => X n (seqTake n ω)) l L ↔
      WeakConv (fun n => Measure.pi fun _ : Fin n => P) X l L := by
  refine forall_congr' fun f => ?_
  have : ∀ n, outerExp (canonLaw P) (fun ω => f (X n (seqTake n ω))) =
      outerExp (Measure.pi fun _ : Fin n => P) fun y => f (X n y) := fun n =>
    outerExp_canonLaw_seqTake P (isBoundedMap_comp f (X n))
  simp only [this]

end Transfer

section ProductLR

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `(fP)ⁿ = (∏ᵢ f(xᵢ)) Pⁿ`. -/
theorem pi_withDensity_eq {ι : Type*} [Fintype ι] (P : Measure 𝒳) [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (P.withDensity f)] :
    Measure.pi (fun _ : ι => P.withDensity f) =
      (Measure.pi fun _ : ι => P).withDensity fun x => ∏ i, f (x i) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : iIndepFun (fun i (x : ι → 𝒳) => (s i).indicator f (x i))
      (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (μ := fun _ => P) (X := fun i => (s i).indicator f)
      fun i => (hf.indicator (hs i)).aemeasurable
  calc ∫⁻ x in univ.pi s, ∏ i, f (x i) ∂Measure.pi (fun _ => P)
      = ∫⁻ x, ∏ i, (s i).indicator f (x i) ∂Measure.pi (fun _ => P) := by
        rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
        congr 1; funext x
        by_cases hx : x ∈ univ.pi s
        · rw [indicator_of_mem hx]
          exact Finset.prod_congr rfl fun i _ =>
            (indicator_of_mem (hx i (mem_univ i)) f).symm
        · rw [indicator_of_notMem hx]
          simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
          obtain ⟨i, hi⟩ := hx
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
    _ = ∏ i, ∫⁻ x, (s i).indicator f (x i) ∂Measure.pi (fun _ => P) :=
        lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
          fun i => (hf.indicator (hs i)).comp (measurable_pi_apply i)
    _ = ∏ i, (P.withDensity f) (s i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
        exact (measurePreserving_eval (fun _ => P) i).lintegral_comp (hf.indicator (hs i))

/-- **The likelihood ratio of product measures** is the product of the likelihood ratios:
`dQⁿ/dPⁿ (x) = ∏ᵢ dQ/dP (xᵢ)` for `Pⁿ`-almost every `x` (the identity used without comment in
§3.11.1, p. 554, to write `Λₙ(Pₙ, P) = ∑ᵢ log dPₙ/dP (Xₙᵢ)`). -/
theorem likelihoodRatio_pi_ae (P Q : Measure 𝒳) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ι : Type*) [Fintype ι] :
    likelihoodRatio (Measure.pi fun _ : ι => Q) (Measure.pi fun _ : ι => P)
      =ᵐ[Measure.pi fun _ : ι => P] fun x => ∏ i, likelihoodRatio Q P (x i) := by
  classical
  set r := Q.rnDeriv P
  have hr : Measurable r := Measure.measurable_rnDeriv Q P
  have hs : Q.singularPart P ⟂ₘ P := Measure.mutuallySingular_singularPart Q P
  set S := hs.nullSet
  have hSm : MeasurableSet S := hs.measurableSet_nullSet
  have hQsS : Q.singularPart P S = 0 := hs.measure_nullSet
  have hPS : P Sᶜ = 0 := hs.measure_compl_nullSet
  have hfin : IsFiniteMeasure (P.withDensity r) :=
    isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le Q P)
  have hQS : Q.restrict S = P.withDensity r := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add Q P]
    rw [Measure.restrict_add, Measure.restrict_eq_zero.2 hQsS, zero_add]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (withDensity_absolutelyContinuous P r).ae_le (measure_eq_zero_iff_ae_notMem.1 hPS
      |>.mono fun x hx => by simpa using hx)
  set B : Set (ι → 𝒳) := univ.pi fun _ => S
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => hSm
  have hPB : (Measure.pi fun _ : ι => P) Bᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hBm, Measure.pi_pi]
    have : P S = 1 := by rw [← prob_compl_eq_zero_iff hSm]; exact hPS
    simp [this]
  have hdec : Measure.pi (fun _ : ι => Q) =
      (Measure.pi fun _ : ι => Q).restrict Bᶜ +
        (Measure.pi fun _ : ι => P).withDensity fun x => ∏ i, r (x i) := by
    rw [← pi_withDensity_eq P hr, ← hQS, ← Measure.restrict_pi_pi, add_comm,
      Measure.restrict_add_restrict_compl hBm]
  have hsing : (Measure.pi fun _ : ι => Q).restrict Bᶜ ⟂ₘ Measure.pi fun _ : ι => P :=
    ⟨B, hBm, by rw [Measure.restrict_apply hBm, inter_compl_self, measure_empty], hPB⟩
  have heq := Measure.eq_rnDeriv (Finset.measurable_prod _ fun i _ =>
    hr.comp (measurable_pi_apply i)) hsing hdec
  filter_upwards [heq] with x hx
  simp only [likelihoodRatio, ← hx, ENNReal.toReal_prod]
  rfl

end ProductLR

section Joint

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- A member of the formal union `𝓕 ⊕ 𝓖` of two classes, as a function. -/
def sumVal {𝓕 𝓖 : Set (𝒳 → ℝ)} : 𝓕 ⊕ 𝓖 → 𝒳 → ℝ := Sum.elim Subtype.val Subtype.val

omit [IsProbabilityMeasure P] in
theorem integral_comp_canonSample_zero [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : Measurable f) : (canonLaw P)[f ∘ canonSample 0] = ∫ x, f x ∂P := by
  have := integral_map (μ := canonLaw P) (measurable_canonSample 0).aemeasurable
    (hf.aestronglyMeasurable (μ := (canonLaw P).map (canonSample 0)))
  rw [map_canonSample] at this
  exact this.symm

/-- `𝔾ₙ f` at the first `n` coordinates, in the form of `empiricalVec`. -/
theorem empProc_seqTake {f : 𝒳 → ℝ} (hf : Measurable f) (n : ℕ) (ω : ℕ → 𝒳) :
    empProc P f (seqTake n ω) = (Real.sqrt n)⁻¹ *
      (∑ i ∈ Finset.range n, f (canonSample i ω) - n * (canonLaw P)[f ∘ canonSample 0]) := by
  rw [integral_comp_canonSample_zero hf, empProc, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_range]
  rfl

/-- The finite-dimensional marginals of `(𝔾ₙ, 𝔾ₙ)` on the formal union `𝓕 ⊕ 𝓖` are the
vectors of the multivariate central limit theorem. -/
theorem coordVec_sumLInf_empProcLInfOf {𝓕 𝓖 : Set (𝒳 → ℝ)} (hB𝓕 : IsPointwiseCenteredBounded P 𝓕)
    (hB𝓖 : IsPointwiseCenteredBounded P 𝓖) (hm : ∀ t : 𝓕 ⊕ 𝓖, Measurable (sumVal t)) {k : ℕ}
    (c : Fin k → 𝓕 ⊕ 𝓖) (n : ℕ) (ω : ℕ → 𝒳) :
    coordVec c (sumLInf (empProcLInfOf P hB𝓕 (seqTake n ω), empProcLInfOf P hB𝓖 (seqTake n ω))) =
      empiricalVec (canonLaw P) canonSample (fun j => sumVal (c j)) n ω := by
  simp only [coordVec, empiricalVec]
  congr 1
  funext j
  rw [← empProc_seqTake (hm (c j))]
  cases c j with
  | inl f => rfl
  | inr g => rfl

/-- **Joint convergence on a formal union**: if `𝔾ₙ` is asymptotically tight in `ℓ^∞(𝓕)` and in
`ℓ^∞(𝓖)` (classes of measurable `L₂(P)` functions, on `(𝒳^∞, P^∞)`), then `(𝔾ₙ, 𝔾ₙ)` converges
weakly in `ℓ^∞(𝓕 ⊕ 𝓖)` to a tight Borel law with centered Gaussian marginals of covariance
`cov(f, g)`. This is the joint step in the proof of Theorem 3.11.12 (p. 555), with `𝓖 = {h}`. -/
theorem exists_weakConv_sumLInf_empProc {𝓕 𝓖 : Set (𝒳 → ℝ)} [Nonempty (𝓕 ⊕ 𝓖)]
    (hB𝓕 : IsPointwiseCenteredBounded P 𝓕) (hB𝓖 : IsPointwiseCenteredBounded P 𝓖)
    (hm : ∀ t : 𝓕 ⊕ 𝓖, Measurable (sumVal t)) (h2 : ∀ t : 𝓕 ⊕ 𝓖, MemLp (sumVal t) 2 P)
    (hT𝓕 : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB𝓕 (seqTake n ω)) atTop)
    (hT𝓖 : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB𝓖 (seqTake n ω)) atTop) :
    ∃ ν : Measure (LInf (𝓕 ⊕ 𝓖)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (𝓕 ⊕ 𝓖)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => sumLInf
        (empProcLInfOf P hB𝓕 (seqTake n ω), empProcLInfOf P hB𝓖 (seqTake n ω))) atTop ν ∧
      ∀ k (c : Fin k → 𝓕 ⊕ 𝓖), ν.map (coordVec c) =
        multivariateGaussian 0 (empiricalCovMatrix (canonLaw P) canonSample
          fun j => sumVal (c j)) := by
  refine exists_weakConv_sumLInf hT𝓕 hT𝓖 _ fun k c => ?_
  have hmp : MeasurePreserving (canonSample 0) (canonLaw P) P :=
    ⟨measurable_canonSample 0, map_canonSample P 0⟩
  have := weakConv_empiricalVec (μ := canonLaw P) (X := canonSample) (f := fun j => sumVal (c j))
    measurable_canonSample (fun j => hm (c j)) (fun j => (h2 (c j)).comp_measurePreserving hmp)
    (iIndepFun_canonSample P) (identDistrib_canonSample P)
  convert this using 1
  funext n ω
  exact coordVec_sumLInf_empProcLInfOf hB𝓕 hB𝓖 hm c n ω

end Joint

section Tilt

open Complex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Gaussian tilting** (the computation of Example 3.11.8, pp. 552–553, as it enters the proof of
Theorem 3.11.12): if `X + uV` has characteristic function `exp(−(A + 2uB + u²s)/2)` at `1` for
every real `u` (as for a centered Gaussian pair with `var X = A`, `cov(X, V) = B`, `var V = s`) and
`exp(tV)` is integrable for every `t`, then `E e^{iX} e^{V} = exp(iB − A/2 + s/2)`. The proof
continues `z ↦ E e^{iX} e^{zV}` analytically from the imaginary axis (the library's own route,
as in `charFunDual_eq_mul_of_tiltIdentity`). -/
theorem integral_cexp_mul_I_mul_cexp_of_char {X V : Ω → ℝ} (hX : Measurable X)
    (hV : Measurable V) (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * V ω)) μ)
    {A B s : ℝ} (hchar : ∀ u : ℝ, ∫ ω, cexp ((X ω + u * V ω : ℝ) * I) ∂μ =
      cexp (-((A + 2 * u * B + u ^ 2 * s : ℝ) : ℂ) / 2)) :
    ∫ ω, cexp (X ω * I) * cexp (V ω) ∂μ = cexp (B * I - A / 2 + s / 2) := by
  let F : ℂ → ℂ := fun z => ∫ ω, cexp (X ω * I) * cexp (z * V ω) ∂μ
  let G : ℂ → ℂ := fun z => cexp (-(A - 2 * z * B * I - z ^ 2 * s) / 2)
  have hF : AnalyticOnNhd ℂ F univ := analyticOnNhd_integral_cexp_mul_I_mul_cexp hX hV hint
  have hG : AnalyticOnNhd ℂ G univ :=
    (Differentiable.differentiableOn (by fun_prop)).analyticOnNhd isOpen_univ
  have himag : ∀ u : ℝ, F (u * I) = G (u * I) := by
    intro u
    have h1 : ∀ ω, cexp (X ω * I) * cexp (u * I * V ω) = cexp ((X ω + u * V ω : ℝ) * I) := by
      intro ω
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [F, G, h1, hchar u]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z := by
    have hu : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hc : Continuous fun x : ℝ => (x : ℂ) * I :=
          Complex.continuous_ofReal.mul continuous_const
        have := (hc.tendsto 0).comp h0
        simp only [ofReal_zero, zero_mul] at this
        convert this using 2
        simp
      · simp only [mem_compl_iff, mem_singleton_iff, mul_eq_zero, ofReal_eq_zero, I_ne_zero,
          or_false]
        positivity
    exact hu.frequently (Frequently.of_forall fun n => himag _)
  have hFG : F = G := hF.eq_of_frequently_eq hG hfreq
  have h1 : F 1 = G 1 := by rw [hFG]
  simp only [F, G, one_mul, one_pow] at h1
  rw [h1]
  congr 1
  ring

end Tilt

section Shift

open Complex
open scoped InnerProductSpace

variable {S T : Type*}

/-- The restriction of `z ∈ ℓ^∞(S ⊕ T)` to `S`. -/
noncomputable def lInfInl (z : LInf (S ⊕ T)) : LInf S :=
  ⟨fun s => z (Sum.inl s), memℓp_infty_iff.2 ⟨‖z‖, by
    rintro _ ⟨s, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero z _⟩⟩

@[simp] theorem lInfInl_apply (z : LInf (S ⊕ T)) (s : S) : lInfInl z s = z (Sum.inl s) := rfl

theorem lipschitzWith_lInfInl : LipschitzWith 1 (lInfInl (S := S) (T := T)) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun s => ?_
  simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (z - w) (Sum.inl s)

theorem continuous_lInfInl : Continuous (lInfInl (S := S) (T := T)) :=
  lipschitzWith_lInfInl.continuous

theorem lInfInl_sumLInf (p : LInf S × LInf T) : lInfInl (sumLInf p) = p.1 := rfl

/-- The pair `(z|_S, exp(z(t₀) − s/2))`, whose law under the joint limit is the `M` of Le Cam's
third lemma in the proof of Theorem 3.11.12. -/
noncomputable def tiltPair (t₀ : T) (s : ℝ) (z : LInf (S ⊕ T)) : LInf S × ℝ :=
  (lInfInl z, Real.exp (z (Sum.inr t₀) - s / 2))

theorem continuous_tiltPair (t₀ : T) (s : ℝ) : Continuous (tiltPair (S := S) t₀ s) :=
  continuous_lInfInl.prodMk (Real.continuous_exp.comp
    ((continuous_apply_linf (Sum.inr t₀)).sub continuous_const))

/-- A coordinate of a law on `ℓ^∞(T)` with centered Gaussian marginals of covariance `K` is
`N(0, K(t, t))`. -/
theorem map_apply_linf_eq_gaussianReal {U : Type*} {ν : Measure (LInf U)} [IsProbabilityMeasure ν]
    {K : U → U → ℝ} (hK : ∀ k (c : Fin k → U), (Matrix.of fun j l => K (c j) (c l)).PosSemidef)
    (hmarg : ∀ k (c : Fin k → U),
      ν.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)))
    (u : U) : ν.map (fun z => z u) = gaussianReal 0 (K u u).toNNReal := by
  have hc : (fun z : LInf U => z u) =
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0) ∘ coordVec (fun _ : Fin 1 => u) := by
    funext z
    simp [coordVec]
  rw [hc, ← Measure.map_map (by fun_prop) (continuous_coordVec _).measurable, hmarg,
    (measurePreserving_eval_multivariateGaussian (hK 1 _)).map_eq]
  simp

/-- **The marginals of the shifted limit** (Example 3.11.8, pp. 552–553, in `ℓ^∞`; the
identification step in the proof of Theorem 3.11.12, p. 555). Let `ν` be a law on `ℓ^∞(S ⊕ T)` whose
finite-dimensional marginals are centered Gaussian with a symmetric covariance kernel `K`, and
`t₀ ∈ T`. Then for `M = law (z|_S, exp(z(t₀) − K(t₀, t₀)/2))`, every marginal of Le Cam's law
`L(B) = E 1_B(z|_S) exp(z(t₀) − K(t₀, t₀)/2)` is that of `z|_S + c` with `c(x) = K(x, t₀)`. -/
theorem leCamLaw_map_coordVec_eq {ν : Measure (LInf (S ⊕ T))} [IsProbabilityMeasure ν]
    {K : S ⊕ T → S ⊕ T → ℝ} (hKs : ∀ a b, K a b = K b a)
    (hK : ∀ k (c : Fin k → S ⊕ T), (Matrix.of fun j l => K (c j) (c l)).PosSemidef)
    (hmarg : ∀ k (c : Fin k → S ⊕ T),
      ν.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)))
    (t₀ : T) {cv : LInf S} (hcv : ∀ x, cv x = K (Sum.inl x) (Sum.inr t₀)) {k : ℕ}
    (c : Fin k → S) :
    (leCamLaw (ν.map (tiltPair t₀ (K (Sum.inr t₀) (Sum.inr t₀))))).map (coordVec c) =
      ((ν.map lInfInl).map (· + cv)).map (coordVec c) := by
  set s := K (Sum.inr t₀) (Sum.inr t₀) with hs
  set c' : Fin (k + 1) → S ⊕ T := Fin.snoc (α := fun _ => S ⊕ T) (fun j => Sum.inl (c j))
    (Sum.inr t₀) with hc'
  set Sg : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun j l => K (c' j) (c' l)
  have hSg := hK (k + 1) c'
  have hm' := hmarg (k + 1) c'
  have hcm : ∀ {m} (d : Fin m → S ⊕ T), Measurable (coordVec (T := S ⊕ T) d) :=
    fun d => (continuous_coordVec d).measurable
  set V : LInf (S ⊕ T) → ℝ := fun z => z (Sum.inr t₀) with hVdef
  have hVm : Measurable V := (continuous_apply_linf (Sum.inr t₀)).measurable
  -- the law of `V` is `N(0, s)`
  have hVc : V = (fun x : EuclideanSpace ℝ (Fin (k + 1)) => x (Fin.last k)) ∘ coordVec c' := by
    funext z
    simp [V, coordVec, hc']
  have hVlaw : ν.map V = gaussianReal 0 s.toNNReal := by
    rw [hVc, ← Measure.map_map (by fun_prop) (hcm c'), hm',
      (measurePreserving_eval_multivariateGaussian hSg).map_eq]
    simp [hc', s]
  have hint : ∀ τ : ℝ, Integrable (fun z => Real.exp (τ * V z)) ν := by
    intro τ
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := s.toNNReal) τ
    rw [← hVlaw] at this
    exact (integrable_map_measure (by fun_prop) hVm.aemeasurable).1 this
  set M := ν.map (tiltPair t₀ s) with hM
  have htm : Measurable (tiltPair (S := S) t₀ s) := (continuous_tiltPair t₀ s).measurable
  have hfin : IsFiniteMeasure (leCamLaw M) := by
    refine ⟨?_⟩
    rw [leCamLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ, hM,
      lintegral_map (f := fun p : LInf S × ℝ => ENNReal.ofReal p.2) (by fun_prop) htm]
    have h1 := (hint 1).const_mul (Real.exp (-(s / 2)))
    refine lt_of_le_of_lt (le_of_eq ?_) h1.lintegral_lt_top
    congr 1
    funext z
    simp only [tiltPair, one_mul, ← Real.exp_add, V]
    ring_nf
  refine Measure.ext_of_charFun (funext fun t => ?_)
  -- the vectors `w(u) = (t, u)` and the pair `(X, V)`
  let w : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun u =>
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun j => t j) u)
  set X : LInf (S ⊕ T) → ℝ := fun z => ⟪coordVec c (lInfInl z), t⟫_ℝ with hXdef
  have hXm : Measurable X :=
    (((continuous_coordVec c).comp continuous_lInfInl).inner continuous_const).measurable
  have hinner : ∀ z u, ⟪coordVec c' z, w u⟫_ℝ = X z + u * V z := by
    intro z u
    simp only [coordVec, w, X, V, PiLp.inner_apply, Fin.sum_univ_castSucc, hc',
      Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial, lInfInl_apply]
  set A : ℝ := ∑ i, t i * ∑ j, K (Sum.inl (c i)) (Sum.inl (c j)) * t j with hA
  set B : ℝ := ∑ i, t i * K (Sum.inl (c i)) (Sum.inr t₀) with hB
  have hquad : ∀ u, (w u : Fin (k + 1) → ℝ) ⬝ᵥ Sg.mulVec (w u : Fin (k + 1) → ℝ) =
      A + 2 * u * B + u ^ 2 * s := by
    intro u
    simp only [w, Sg, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, hc',
      Fin.snoc_castSucc, Fin.snoc_last, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have hsym : ∑ x, K (Sum.inr t₀) (Sum.inl (c x)) * t x = B := by
      rw [hB]
      exact Finset.sum_congr rfl fun i _ => by rw [hKs]; ring
    have h2 : ∑ x, t x * (K (Sum.inl (c x)) (Sum.inr t₀) * u) = u * B := by
      rw [hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsym, h2, ← hA]
    ring
  have hchar : ∀ u : ℝ, ∫ z, cexp ((X z + u * V z : ℝ) * I) ∂ν =
      cexp (-((A + 2 * u * B + u ^ 2 * s : ℝ) : ℂ) / 2) := by
    intro u
    have h := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin (k + 1)))) hSg (w u)
    rw [← hm', charFun_apply, integral_map (hcm c').aemeasurable (by fun_prop)] at h
    simp only [hinner] at h
    rw [h, inner_zero_right, ofReal_zero, zero_mul, zero_sub]
    congr 1
    have := hquad u
    simp only [Sg] at this
    rw [this]
    push_cast
    ring
  have htilt := integral_cexp_mul_I_mul_cexp_of_char hXm hVm hint hchar
  -- the left side
  have hL : charFun ((leCamLaw M).map (coordVec c)) t = cexp (B * I - A / 2) := by
    have hg : Continuous fun x : EuclideanSpace ℝ (Fin k) => cexp (⟪x, t⟫_ℝ * I) := by fun_prop
    rw [charFun_apply, integral_map (continuous_coordVec c).measurable.aemeasurable
      hg.aestronglyMeasurable, leCamLaw,
      integral_map (f := fun x : LInf S => cexp (⟪coordVec c x, t⟫_ℝ * I))
        measurable_fst.aemeasurable (hg.comp (continuous_coordVec c)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hM,
      integral_map htm.aemeasurable]
    swap
    · exact ((ENNReal.measurable_ofReal.comp measurable_snd).ennreal_toReal.smul
        ((hg.comp ((continuous_coordVec c).comp continuous_fst)).measurable)).aestronglyMeasurable
    have hpt : ∀ z, (ENNReal.ofReal (tiltPair t₀ s z).2).toReal •
        cexp (⟪coordVec c (tiltPair t₀ s z).1, t⟫_ℝ * I) =
        cexp (X z * I) * cexp (V z) * cexp (-(s / 2 : ℝ)) := by
      intro z
      simp only [tiltPair, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
        Complex.ofReal_exp, X, V, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const, htilt, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the right side
  have hR : charFun (((ν.map lInfInl).map (· + cv)).map (coordVec c)) t =
      cexp (B * I - A / 2) := by
    have hg : Continuous fun x : EuclideanSpace ℝ (Fin k) => cexp (⟪x, t⟫_ℝ * I) := by fun_prop
    have hadd : Continuous fun x : LInf S => x + cv := continuous_id.add continuous_const
    have hcont : Continuous ((coordVec c ∘ fun x => x + cv) ∘ lInfInl (T := T)) :=
      ((continuous_coordVec c).comp hadd).comp continuous_lInfInl
    rw [Measure.map_map (continuous_coordVec c).measurable hadd.measurable,
      Measure.map_map ((continuous_coordVec c).measurable.comp hadd.measurable)
        continuous_lInfInl.measurable, charFun_apply,
      integral_map hcont.measurable.aemeasurable hg.aestronglyMeasurable]
    have hb : ⟪coordVec c cv, t⟫_ℝ = B := by
      simp only [coordVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hcv, hB]
    have hpt : ∀ z, cexp (⟪((coordVec c ∘ fun x => x + cv) ∘ lInfInl) z, t⟫_ℝ * I) =
        cexp ((X z + 0 * V z : ℝ) * I) * cexp (B * I) := by
      intro z
      have hadd : coordVec c (lInfInl z + cv) = coordVec c (lInfInl z) + coordVec c cv := by
        ext j
        simp [coordVec]
      simp only [Function.comp_apply, hadd, inner_add_left, hb, X]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
    rw [integral_mul_const, hchar 0, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hL, hR]

end Shift

section Main

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

-- Overlaps with `covariance_canonSample_eq` (`EmpiricalProcess.Symmetrization.MultiplierCLT`),
-- which gives the centered form without square integrability; this form is the one used here.
/-- `cov(f(X₀), g(X₀)) = P(fg)` on `(𝒳^∞, P^∞)` when `Pg = 0`. -/
theorem covariance_canonSample_of_integral_eq_zero {f g : 𝒳 → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P) (hg0 : ∫ x, g x ∂P = 0) :
    cov[f ∘ canonSample 0, g ∘ canonSample 0; canonLaw P] = ∫ x, f x * g x ∂P := by
  have hmp : MeasurePreserving (canonSample 0) (canonLaw P) P :=
    ⟨measurable_canonSample 0, map_canonSample P 0⟩
  rw [covariance_eq_sub (hf2.comp_measurePreserving hmp) (hg2.comp_measurePreserving hmp),
    integral_comp_canonSample_zero hg, hg0, mul_zero, sub_zero]
  exact integral_comp_canonSample_zero (hf.mul hg)

/-- **Theorem 3.11.12, first assertion, from the local asymptotic normality expansion**
(van der Vaart and Wellner (2023), p. 555). Let `𝓕` be a class of measurable `L₂(P)`
functions, pointwise centered-bounded, such that `𝔾ₙ ⇝ ν` in `ℓ^∞(𝓕)` on `(𝒳^∞, P^∞)` with `ν`
tight (the `P`-Donsker property), and let `h ∈ L₂(P)` be measurable with `Ph = 0` such that the
remainder `Rₙ` of the expansion of Lemma 3.11.11 tends to zero in `Pⁿ`-probability. Then
`Pₙⁿ ◁▷ Pⁿ`, and under `Pₙⁿ` the empirical process `√n(ℙₙ − P)` converges weakly in `ℓ^∞(𝓕)` to
the law of `f ↦ 𝔾(f) + P(fh)`, `𝔾 ~ ν`; `c ∈ ℓ^∞(𝓕)` is any element with `c(f) = P(fh)`.

Compared with the book: (3.11.10) is replaced by the null-hypothesis half of Lemma 3.11.11
together with `Ph = 0` and `Ph² < ∞` (which the book derives from (3.11.10)); the expansion
under `Pₙⁿ` is not needed. `‖P‖_𝓕 < ∞` is not assumed (it enters only through the existence of
`c`, see `weakConv_empProc_of_lan_of_isDonsker`). The square integrability of the members of
`𝓕` (`hF2`), which the book's discussion before the theorem uses for the multivariate central
limit theorem, is a hypothesis; measurability of `h` and of the members of `𝓕` is the book's.
Tightness of `𝔾ₙ` in `ℓ^∞(𝓕) × ℝ` and Prohorov's theorem are replaced by joint convergence
on the formal union `𝓕 ⊕ {h}` (`exists_weakConv_sumLInf_empProc`), and the limit is
identified through its marginals (`leCamLaw_map_coordVec_eq`). -/
theorem weakConv_empProc_of_lan {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)]
    {h : 𝒳 → ℝ} (hhm : Measurable h) (hh2 : MemLp h 2 P) (hh0 : ∫ x, h x ∂P = 0)
    (hLAN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      (lanRemainderSmall P Pn h n ε)ᶜ) atTop (𝓝 0))
    {𝓕 : Set (𝒳 → ℝ)} (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hν : WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω))
      atTop ν)
    {cv : LInf 𝓕} (hcv : ∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
      (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
    WeakConv (fun n => Measure.pi fun _ : Fin n => Pn n) (fun _ y => empProcLInfOf P hB y) atTop
      (ν.map (· + cv)) := by
  classical
  set H : Set (𝒳 → ℝ) := {h} with hH
  let h₀ : H := ⟨h, rfl⟩
  obtain ⟨hBh, νh, hνhp, hνht, hνhw⟩ := isDonsker_singleton (P := P) hhm hh2
  have hT𝓕 : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop := hν.asymptoticallyTight_of_isTight hνt
  have hTH : AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hBh (seqTake n ω)) atTop :=
    hνhw.asymptoticallyTight_of_isTight hνht
  have hmem : ∀ g : H, (g : 𝒳 → ℝ) = h := fun g => g.2
  have hm : ∀ t : 𝓕 ⊕ H, Measurable (sumVal t) := by
    rintro (f | g)
    · exact hFm f f.2
    · show Measurable (g : 𝒳 → ℝ); rw [hmem g]; exact hhm
  have h2 : ∀ t : 𝓕 ⊕ H, MemLp (sumVal t) 2 P := by
    rintro (f | g)
    · exact hF2 f f.2
    · show MemLp (g : 𝒳 → ℝ) 2 P; rw [hmem g]; exact hh2
  have : Nonempty (𝓕 ⊕ H) := ⟨Sum.inr h₀⟩
  obtain ⟨ν', hν'p, hν't, hν'w, hν'm⟩ := exists_weakConv_sumLInf_empProc hB hBh hm h2 hT𝓕 hTH
  have hmp : MeasurePreserving (canonSample 0) (canonLaw P) P :=
    ⟨measurable_canonSample 0, map_canonSample P 0⟩
  -- the covariance kernel of the joint limit
  set K : 𝓕 ⊕ H → 𝓕 ⊕ H → ℝ := fun a b =>
    cov[sumVal a ∘ canonSample 0, sumVal b ∘ canonSample 0; canonLaw P] with hKdef
  have hKs : ∀ a b, K a b = K b a := fun a b => covariance_comm _ _
  have hKpsd : ∀ k (c : Fin k → 𝓕 ⊕ H), (Matrix.of fun j l => K (c j) (c l)).PosSemidef :=
    fun k c => posSemidef_empiricalCovMatrix fun j => (h2 (c j)).comp_measurePreserving hmp
  have hmarg : ∀ k (c : Fin k → 𝓕 ⊕ H),
      ν'.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => K (c j) (c l)) :=
    hν'm
  have hKh : ∀ t : 𝓕 ⊕ H, K t (Sum.inr h₀) = ∫ x, sumVal t x * h x ∂P := fun t =>
    covariance_canonSample_of_integral_eq_zero (hm t) hhm (h2 t) hh2 hh0
  set s : ℝ := ∫ x, h x ^ 2 ∂P with hsdef
  have hs : K (Sum.inr h₀) (Sum.inr h₀) = s := by
    rw [hKh]; simp only [hsdef, sq]; rfl
  have hs0 : 0 ≤ s := integral_nonneg fun x => sq_nonneg _
  have hcvK : ∀ f : 𝓕, cv f = K (Sum.inl f) (Sum.inr h₀) := fun f => by rw [hcv, hKh]; rfl
  -- null hypothesis: `(𝔾ₙ, 𝔾ₙh − s/2)` converges jointly under `Pⁿ`
  set Φ : LInf (𝓕 ⊕ H) → LInf 𝓕 × ℝ := fun z => (lInfInl z, z (Sum.inr h₀) - s / 2) with hΦdef
  have hΦ : Continuous Φ :=
    continuous_lInfInl.prodMk ((continuous_apply_linf _).sub continuous_const)
  have hnull : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (empProcLInfOf P hB y, empProc P h y - s / 2)) atTop (ν'.map Φ) := by
    have h1 := hν'w.map hΦ
    have heq : (fun n (ω : ℕ → 𝒳) => Φ (sumLInf (empProcLInfOf P hB (seqTake n ω),
        empProcLInfOf P hBh (seqTake n ω)))) =
        fun n ω => (empProcLInfOf P hB (seqTake n ω), empProc P h (seqTake n ω) - s / 2) := by
      funext n ω
      exact Prod.ext (lInfInl_sumLInf _) rfl
    rw [heq] at h1
    exact (weakConv_canonLaw_seqTake_iff P
      (X := fun n y => (empProcLInfOf P hB y, empProc P h y - s / 2))).1 h1
  -- the likelihood ratios
  set LR : ∀ n, (Fin n → 𝒳) → ℝ := fun n => likelihoodRatio
    (Measure.pi fun _ : Fin n => Pn n) (Measure.pi fun _ : Fin n => P) with hLRdef
  have hbad : ∀ n, (Measure.pi fun _ : Fin n => P)
      {y | LR n y ≠ ∏ i, likelihoodRatio (Pn n) P (y i)} = 0 := fun n =>
    ae_iff.1 (likelihoodRatio_pi_ae P (Pn n) (Fin n))
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ T : ∀ n, Set (Fin n → 𝒳),
      (∀ n y, y ∈ T n → y ∈ lanRemainderSmall P Pn h n ε →
        LR n y = ∏ i, likelihoodRatio (Pn n) P (y i) → False) →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (T n)) atTop (𝓝 0) := by
    intro ε hε T hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLAN ε hε)
      (fun _ => zero_le) fun n => ?_
    calc (Measure.pi fun _ : Fin n => P) (T n)
        ≤ (Measure.pi fun _ : Fin n => P) ((lanRemainderSmall P Pn h n ε)ᶜ ∪
            {y | LR n y ≠ ∏ i, likelihoodRatio (Pn n) P (y i)}) := by
          refine measure_mono fun y hy => ?_
          by_contra hc
          simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hc
          exact hT n y hy hc.1 hc.2
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hbad, add_zero])
  have hgood : ∀ n y ε, y ∈ lanRemainderSmall P Pn h n ε →
      LR n y = ∏ i, likelihoodRatio (Pn n) P (y i) →
      0 < LR n y ∧ |(empProc P h y - s / 2) - Real.log (LR n y)| ≤ ε := by
    intro n y ε hy hLR
    obtain ⟨hpos, hle⟩ := hy
    refine ⟨hLR ▸ Finset.prod_pos fun i _ => hpos i, ?_⟩
    rw [hLR, Real.log_prod fun i _ => (hpos i).ne', empProc]
    simp only [hh0, sub_zero]
    rw [abs_sub_comm]
    convert hle using 2
    ring
  -- Slutsky: `(𝔾ₙ, log dPₙⁿ/dPⁿ)`
  have hstep4 : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (empProcLInfOf P hB y, Real.log (LR n y))) atTop (ν'.map Φ) := by
    have : IsProbabilityMeasure (ν'.map Φ) := inferInstance
    refine hnull.of_distTendstoOuterProb fun ε hε => hsmall (ε / 2) (half_pos hε) _ ?_
    intro n y hy hlan hLR
    have h1 := (hgood n y _ hlan hLR).2
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq] at hy
    rw [max_eq_right (abs_nonneg _)] at hy
    linarith
  -- `(𝔾ₙ, dPₙⁿ/dPⁿ)` converges under `Pⁿ` to `M`
  set M := ν'.map (tiltPair h₀ s) with hMdef
  have htm : Measurable (tiltPair (S := 𝓕) h₀ s) := (continuous_tiltPair h₀ s).measurable
  have : IsProbabilityMeasure M := inferInstance
  have hψ : Continuous fun p : LInf 𝓕 × ℝ => (p.1, Real.exp p.2) :=
    continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)
  have hMeq : (ν'.map Φ).map (fun p : LInf 𝓕 × ℝ => (p.1, Real.exp p.2)) = M := by
    rw [Measure.map_map hψ.measurable hΦ.measurable]
    rfl
  have hstep5 : WeakConv (fun n => Measure.pi fun _ : Fin n => P)
      (fun n y => (empProcLInfOf P hB y, LR n y)) atTop M := by
    have h5 := hstep4.map hψ
    rw [hMeq] at h5
    refine h5.of_distTendstoOuterProb fun ε hε => hsmall 1 one_pos _ ?_
    intro n y hy hlan hLR
    have h1 := (hgood n y _ hlan hLR).1
    simp only [mem_ofPred_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.exp_log h1, sub_self,
      abs_zero, max_self] at hy
    linarith
  -- contiguity (Le Cam's first lemma, Example 3.11.6)
  have hVlaw := map_apply_linf_eq_gaussianReal hKpsd hmarg (Sum.inr h₀)
  rw [hs] at hVlaw
  have hMsnd : M.map Prod.snd = (gaussianReal (-s / 2) s.toNNReal).map Real.exp := by
    have hf : (Prod.snd ∘ tiltPair (S := 𝓕) h₀ s) =
        Real.exp ∘ (fun x => x + -s / 2) ∘ fun z : LInf (𝓕 ⊕ H) => z (Sum.inr h₀) := by
      funext z
      simp only [Function.comp_apply, tiltPair]
      ring_nf
    rw [hMdef, Measure.map_map measurable_snd htm, hf,
      ← Measure.map_map Real.measurable_exp ((measurable_add_const _).comp
        (continuous_apply_linf _).measurable),
      ← Measure.map_map (measurable_add_const _) (continuous_apply_linf _).measurable,
      hVlaw, gaussianReal_map_add_const, zero_add]
  have hLR : WeakConv (fun n => Measure.pi fun _ : Fin n => P) (fun n => LR n) atTop
      ((gaussianReal (-s / 2) s.toNNReal).map Real.exp) := by
    have := hstep5.map continuous_snd
    rwa [hMsnd] at this
  have hmc : MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
      (fun n => Measure.pi fun _ : Fin n => P) atTop :=
    (contiguous_of_logNormal hLR).2.2 (by rw [Real.coe_toNNReal _ hs0])
  refine ⟨hmc, ?_⟩
  -- Le Cam's third lemma
  obtain ⟨hLp, hLw⟩ := hmc.2.leCam_third (X := fun n y => empProcLInfOf P hB y) hstep5
  -- identification of the limit
  have hνeq : ν = ν'.map lInfInl := by
    have h1 := hν'w.map continuous_lInfInl
    have heq : (fun n (ω : ℕ → 𝒳) => lInfInl (sumLInf (empProcLInfOf P hB (seqTake n ω),
        empProcLInfOf P hBh (seqTake n ω)))) = fun n ω => empProcLInfOf P hB (seqTake n ω) := by
      funext n ω
      exact lInfInl_sumLInf _
    rw [heq] at h1
    exact WeakConv.unique hν h1
  have hLt := leCamLaw_isTight M fun ε hε => by
    obtain ⟨K, hK, hνK⟩ := hνt ε hε
    refine ⟨K, hK, hνK.trans (le_of_eq ?_)⟩
    rw [hνeq, Measure.map_apply continuous_lInfInl.measurable hK.isClosed.measurableSet, hMdef,
      Measure.map_apply htm (measurable_fst hK.isClosed.measurableSet)]
    congr 1
  have : IsProbabilityMeasure (ν.map (· + cv)) := inferInstance
  have hLeq : leCamLaw M = ν.map (· + cv) := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLt (isTight_map_of_continuous hνt
      (continuous_id.add continuous_const))
      fun k c => ?_
    have := leCamLaw_map_coordVec_eq hKs hKpsd hmarg h₀ hcvK c
    rw [hs] at this
    rw [hνeq]
    exact this
  rwa [hLeq] at hLw

omit [IsProbabilityMeasure P] in
/-- `|P(fh)| ≤ ‖f‖_{P,2} ‖h‖_{P,2}` (Cauchy–Schwarz in `L₂(P)`). -/
theorem abs_integral_mul_le_eLpNorm {f g : 𝒳 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x * g x ∂P| ≤ (eLpNorm f 2 P).toReal * (eLpNorm g 2 P).toReal := by
  have h1 : ∫ x, f x * g x ∂P = @inner ℝ _ _ (hf.toLp f) (hg.toLp g) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  rw [h1, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

/-- **The shift `f ↦ P(fh)` is bounded on a class totally bounded in `L₂(P)`**: under
`IsDonskerL2` (in particular for a `P`-Donsker class of measurable `L₂(P)` functions with
`‖P‖_𝓕 < ∞`, `IsDonsker.isDonskerL2`), `f ↦ P(fh)` is an element of `ℓ^∞(𝓕)` for `h ∈ L₂(P)`.
This is implicit in the book's statement of Theorem 3.11.12 (p. 555). -/
theorem exists_lInf_integral_mul {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonskerL2 P 𝓕) {h : 𝒳 → ℝ}
    (hh2 : MemLp h 2 P) :
    ∃ cv : LInf 𝓕, ∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P := by
  obtain ⟨hF2, hnet, -⟩ := hD
  obtain ⟨S, hS, hSf⟩ := hnet 1 one_pos
  set C : ℝ := (∑ g ∈ S, (eLpNorm g 2 P).toReal + 1) * (eLpNorm h 2 P).toReal
  refine ⟨⟨fun f => ∫ x, (f : 𝒳 → ℝ) x * h x ∂P, memℓp_infty_iff.2 ⟨C, ?_⟩⟩, fun f => rfl⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨g, hgS, hfg⟩ := hSf f f.2
  have hf2 := hF2 f f.2
  have hg2 := hF2 g (hS hgS)
  have hfn : (eLpNorm (f : 𝒳 → ℝ) 2 P).toReal ≤ ∑ g ∈ S, (eLpNorm g 2 P).toReal + 1 := by
    have h1 : (eLpNorm ((f : 𝒳 → ℝ) - g) 2 P).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg.le
      rwa [ENNReal.toReal_ofReal zero_le_one] at this
    have h2 : (eLpNorm g 2 P).toReal ≤ ∑ g ∈ S, (eLpNorm g 2 P).toReal :=
      Finset.single_le_sum (f := fun g => (eLpNorm g 2 P).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hgS
    have h3 : (eLpNorm (f : 𝒳 → ℝ) 2 P).toReal ≤
        (eLpNorm g 2 P).toReal + (eLpNorm ((f : 𝒳 → ℝ) - g) 2 P).toReal := by
      rw [← Lp.norm_toLp _ hf2, ← Lp.norm_toLp _ hg2, ← Lp.norm_toLp _ (hf2.sub hg2),
        MemLp.toLp_sub hf2 hg2]
      calc ‖hf2.toLp _‖ = ‖hg2.toLp g + (hf2.toLp _ - hg2.toLp g)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  show ‖∫ x, (f : 𝒳 → ℝ) x * h x ∂P‖ ≤ C
  rw [Real.norm_eq_abs]
  exact (abs_integral_mul_le_eLpNorm hf2 hh2).trans
    (mul_le_mul_of_nonneg_right hfn ENNReal.toReal_nonneg)

/-- **Theorem 3.11.12, first assertion, for a `P`-Donsker class** (p. 555), given the local
asymptotic normality expansion of Lemma 3.11.11 under the null hypothesis: if `𝓕` is a
`P`-Donsker class of measurable `L₂(P)` functions with `‖P‖_𝓕 < ∞` (the book's hypotheses, with
square integrability of the members added), then `Pₙⁿ ◁▷ Pⁿ` and `√n(ℙₙ − P) ⇝ 𝔾 + P(·h)` under
`Pₙⁿ` in `ℓ^∞(𝓕)`, where `𝔾 ~ ν` is the Donsker limit. -/
theorem weakConv_empProc_of_lan_of_isDonsker {Pn : ℕ → Measure 𝒳}
    [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ} (hhm : Measurable h) (hh2 : MemLp h 2 P)
    (hh0 : ∫ x, h x ∂P = 0)
    (hLAN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      (lanRemainderSmall P Pn h n ε)ᶜ) atTop (𝓝 0))
    {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pn n) (fun _ y => empProcLInfOf P hB y)
        atTop (ν.map (· + cv)) := by
  obtain ⟨cv, hcv⟩ := exists_lInf_integral_mul (hD.isDonskerL2 hFm hF2 hM) hh2
  obtain ⟨hB, ν, hνp, hνt, hν⟩ := hD
  exact ⟨hB, ν, hνp, hνt, hν, cv, hcv,
    weakConv_empProc_of_lan hhm hh2 hh0 hLAN hB hFm hF2 hνt hν hcv⟩

/-- **Theorem 3.11.12, first assertion, in the book's hypotheses** (p. 555), given Lemma 3.11.11
as the `Prop` `LANExpansionStatement 𝒳` (the book cites it without proof): if `𝓕` is a
`P`-Donsker class of measurable `L₂(P)` functions with `‖P‖_𝓕 < ∞` and `Pₙ` satisfies (3.11.10)
with a measurable `h`, then `Pₙⁿ ◁▷ Pⁿ` and `√n(ℙₙ − P) ⇝ 𝔾 + P(·h)` under `Pₙⁿ`. Beyond the
book, only `𝓕 ⊆ L₂(P)` is assumed. The hypothesis `LANExpansionStatement 𝒳` holds for every
`𝒳` (`lanExpansionStatement` in `EmpiricalProcess.Statistics.LANDQM`, where the unconditional
form `weakConv_empProc_of_differentiableInQuadraticMean` is stated). -/
theorem weakConv_empProc_of_dqm (hLANst : LANExpansionStatement 𝒳) {Pn : ℕ → Measure 𝒳}
    [∀ n, IsProbabilityMeasure (Pn n)] {h : 𝒳 → ℝ} (hhm : Measurable h)
    (hdqm : DifferentiableInQuadraticMean P Pn h)
    {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hF2 : ∀ f ∈ 𝓕, MemLp f 2 P) {M : ℝ} (hM : ∀ f ∈ 𝓕, |∫ x, f x ∂P| ≤ M) :
    ∃ hB : IsPointwiseCenteredBounded P 𝓕, ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf 𝓕, (∀ f : 𝓕, cv f = ∫ x, (f : 𝒳 → ℝ) x * h x ∂P) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => Pn n) (fun _ y => empProcLInfOf P hB y)
        atTop (ν.map (· + cv)) := by
  obtain ⟨hh2, hh0, hrem⟩ := hLANst P Pn h hhm hdqm
  exact weakConv_empProc_of_lan_of_isDonsker hhm hh2 hh0 (fun ε hε => (hrem ε hε).1) hD hFm
    hF2 hM

/-- **Lemma 3.11.11, the alternative half, from the null half** (p. 554): if the remainder `Rₙ`
of the expansion tends to zero in `Pⁿ`-probability (with `h` measurable, `Ph² < ∞`, `Ph = 0`),
then `Pₙⁿ ◁▷ Pⁿ` (Le Cam's first lemma, Example 3.11.6, through the central limit theorem for
`n^{-1/2} ∑ h(Xᵢ)`) and hence `Rₙ → 0` in `Pₙⁿ`-probability as well. -/
theorem mutuallyContiguous_of_lan {Pn : ℕ → Measure 𝒳} [∀ n, IsProbabilityMeasure (Pn n)]
    {h : 𝒳 → ℝ} (hhm : Measurable h) (hh2 : MemLp h 2 P) (hh0 : ∫ x, h x ∂P = 0)
    (hLAN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => P)
      (lanRemainderSmall P Pn h n ε)ᶜ) atTop (𝓝 0)) :
    MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => Pn n)
      (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n)
      (lanRemainderSmall P Pn h n ε)ᶜ) atTop (𝓝 0) := by
  have h2 : ∀ f ∈ ({h} : Set (𝒳 → ℝ)), MemLp f 2 P := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hh2
  have hFm : ∀ f ∈ ({h} : Set (𝒳 → ℝ)), Measurable f := fun f hf => by
    rw [mem_singleton_iff.1 hf]; exact hhm
  obtain ⟨cv, hcv⟩ := exists_lInf_integral_mul (isDonskerL2_of_finite (finite_singleton h) h2) hh2
  obtain ⟨hB, ν, hνp, hνt, hν⟩ := isDonsker_singleton (P := P) hhm hh2
  have hmc := (weakConv_empProc_of_lan hhm hh2 hh0 hLAN hB hFm h2 hνt hν hcv).1
  exact ⟨hmc, fun ε hε => hmc.2.tendsto_measure le_rfl _ (hLAN ε hε)⟩

end Main


section LinearPath

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The one-parameter path `dPₜ = (1 + t g) dP` at `t = n^{-1/2}`: `dPₙ = (1 + g/√n) dP` (the
library's own example of contiguous alternatives; for bounded `g` with `Pg = 0` it satisfies
(3.11.10) with score `h = g`, which is not formalized here; its expansion of Lemma 3.11.11 is
proved directly in `tendsto_lanRemainderSmall_linPath`). -/
noncomputable def linPath (P : Measure 𝒳) (g : 𝒳 → ℝ) (n : ℕ) : Measure 𝒳 :=
  P.withDensity fun x => ENNReal.ofReal (1 + g x / Real.sqrt n)

variable {P : Measure 𝒳} [IsProbabilityMeasure P] {g : 𝒳 → ℝ}

omit [MeasurableSpace 𝒳] in
theorem abs_div_sqrt_le_inv_sqrt (hg1 : ∀ x, |g x| ≤ 1) (n : ℕ) (x : 𝒳) :
    |g x / Real.sqrt n| ≤ (Real.sqrt n)⁻¹ := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (hg1 x)

omit [MeasurableSpace 𝒳] in
theorem one_add_div_sqrt_nonneg (hg1 : ∀ x, |g x| ≤ 1) (n : ℕ) (x : 𝒳) :
    0 ≤ 1 + g x / Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (Real.sqrt n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hn))
    have := (abs_div_sqrt_le_inv_sqrt hg1 n x).trans h1
    linarith [neg_abs_le (g x / Real.sqrt n)]

omit [IsProbabilityMeasure P] in
theorem memLp_of_abs_le_one [IsFiniteMeasure P] (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1)
    (p : ℝ≥0∞) : MemLp g p P :=
  (memLp_top_of_bound hgm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg1 x)).mono_exponent le_top

theorem isProbabilityMeasure_linPath (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1)
    (hg0 : ∫ x, g x ∂P = 0) (n : ℕ) : IsProbabilityMeasure (linPath P g n) := by
  constructor
  have hgi : Integrable g P := (memLp_of_abs_le_one hgm hg1 1).integrable le_rfl
  have hi : Integrable (fun x => 1 + g x / Real.sqrt n) P :=
    (integrable_const 1).add (hgi.div_const _)
  rw [linPath, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => one_add_div_sqrt_nonneg hg1 n x),
    integral_add (integrable_const 1) (hgi.div_const _), integral_div, hg0]
  simp

theorem likelihoodRatio_linPath_ae (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) (n : ℕ) :
    likelihoodRatio (linPath P g n) P =ᵐ[P] fun x => 1 + g x / Real.sqrt n := by
  have hd : Measurable fun x => ENNReal.ofReal (1 + g x / Real.sqrt n) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (hgm.div_const _))
  filter_upwards [Measure.rnDeriv_withDensity P hd] with x hx
  rw [likelihoodRatio, linPath, hx, ENNReal.toReal_ofReal (one_add_div_sqrt_nonneg hg1 n x)]

/-- `|log(1 + x) − x + x²/2| ≤ 2|x|³` for `|x| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have h1 : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ |x| ^ (2 + 1) / (1 - |x|) := by
    convert h using 2
    push_cast
    ring
  rw [show |x| ^ (2 + 1) = |x| ^ 3 by norm_num] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hc : 0 ≤ |x| ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |x|) by linarith) hc]

omit [IsProbabilityMeasure P] in
/-- On the event where `(1/n) ∑ g(xᵢ)² − Pg²` is small, the remainder of the expansion of
Lemma 3.11.11 for the path `linPath` is small. -/
theorem mem_lanRemainderSmall_linPath (hg1 : ∀ x, |g x| ≤ 1) {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    (hεn : 2 / Real.sqrt n ≤ ε / 2) {y : Fin n → 𝒳}
    (hy : ∀ i, likelihoodRatio (linPath P g n) P (y i) = 1 + g (y i) / Real.sqrt n)
    (hZ : |(∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P| ≤ ε) :
    y ∈ lanRemainderSmall P (linPath P g) g n ε := by
  set r := Real.sqrt n with hr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr2 : (2 : ℝ) ≤ r := by
    rw [hr, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = n := Real.sq_sqrt hn0.le
  have hx : ∀ i, |g (y i) / r| ≤ 1 / 2 := fun i =>
    (abs_div_sqrt_le_inv_sqrt hg1 n (y i)).trans (by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr2)
  refine ⟨fun i => ?_, ?_⟩
  · rw [hy i]
    have := neg_abs_le (g (y i) / r)
    linarith [hx i]
  · simp only [hy]
    have hsum : ∑ i, Real.log (1 + g (y i) / r) - r⁻¹ * ∑ i, g (y i) +
        (∫ x, g x ^ 2 ∂P) / 2 =
        ∑ i, (Real.log (1 + g (y i) / r) - g (y i) / r + (g (y i) / r) ^ 2 / 2) -
          ((∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P) / 2 := by
      have h1 : ∑ i, g (y i) / r = r⁻¹ * ∑ i, g (y i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]
      have h2 : ∑ i, (g (y i) / r) ^ 2 / 2 = (∑ i, g (y i) ^ 2) / n / 2 := by
        rw [← hrr, Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by rw [div_pow]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
      ring
    rw [hsum]
    have hcube : |∑ i, (Real.log (1 + g (y i) / r) - g (y i) / r + (g (y i) / r) ^ 2 / 2)| ≤
        2 / r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |Real.log (1 + g (y i) / r) - g (y i) / r + (g (y i) / r) ^ 2 / 2|
          ≤ ∑ _i : Fin n, 2 * (1 / r) ^ 3 := Finset.sum_le_sum fun i _ =>
            (abs_log_one_add_sub_le (hx i)).trans (by
              gcongr
              exact (abs_div_sqrt_le_inv_sqrt hg1 n (y i)).trans (by rw [inv_eq_one_div]))
        _ = 2 / r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hrr]
          field_simp
    calc |∑ i, (Real.log (1 + g (y i) / r) - g (y i) / r + (g (y i) / r) ^ 2 / 2) -
          ((∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P) / 2|
        ≤ |∑ i, (Real.log (1 + g (y i) / r) - g (y i) / r + (g (y i) / r) ^ 2 / 2)| +
          |((∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P) / 2| := abs_sub _ _
      _ ≤ 2 / r + ε / 2 := by
          gcongr
          rw [abs_div, abs_two]
          linarith
      _ ≤ ε := by linarith

/-- Chebyshev's inequality for `(1/n) ∑ g(xᵢ)²` under `Pⁿ`, for `|g| ≤ 1`. -/
theorem measure_lt_abs_mean_sq_sub_le (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) {y | ε < |(∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P|} ≤
      ENNReal.ofReal (1 / (n * ε ^ 2)) := by
  set μ := Measure.pi fun _ : Fin n => P
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Y : Fin n → (Fin n → 𝒳) → ℝ := fun i y => g (y i) ^ 2 with hYdef
  have hYm : ∀ i, Measurable (Y i) := fun i => (hgm.comp (measurable_pi_apply i)).pow_const 2
  have hY1 : ∀ i y, |Y i y| ≤ 1 := fun i y => by
    simp only [Y, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hg1 _)
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i =>
    (memLp_top_of_bound (hYm i).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hY1 i y)).mono_exponent le_top
  have hind : iIndepFun Y μ :=
    iIndepFun_pi (μ := fun _ => P) (X := fun _ x => g x ^ 2)
      fun _ => (hgm.pow_const 2).aemeasurable
  have hEY : ∀ i, ∫ y, Y i y ∂μ = ∫ x, g x ^ 2 ∂P := fun i => by
    have hmap := (measurePreserving_eval (fun _ : Fin n => P) i).map_eq
    have h := integral_map (μ := μ) (φ := fun y : Fin n → 𝒳 => y i)
      (measurable_pi_apply i).aemeasurable (f := fun x => g x ^ 2)
      (hgm.pow_const 2).aestronglyMeasurable
    rw [hmap] at h
    exact h.symm
  have hvar : variance (∑ i, Y i) μ ≤ n := by
    rw [IndepFun.variance_sum (fun i _ => hY2 i)
      (fun i _ j _ hij => hind.indepFun hij)]
    calc ∑ i, variance (Y i) μ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          refine (variance_le_expectation_sq (hYm i).aestronglyMeasurable).trans ?_
          refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
            (integrable_const (1 : ℝ)) (ae_of_all _ fun y => ?_)).trans (by simp)
          simp only [Pi.pow_apply]
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hY1 i y)
      _ = n := by simp
  have hmean : μ[∑ i, Y i] = n * ∫ x, g x ^ 2 ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hY2 i).integrable one_le_two]
    simp [hEY]
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hY2 i)
    (mul_pos hn0 hε)
  rw [hmean] at hcheb
  refine (measure_mono fun y hy => ?_).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [mem_ofPred_eq, Finset.sum_apply] at hy ⊢
    have : (∑ i, Y i y) - n * ∫ x, g x ^ 2 ∂P =
        n * ((∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P) := by
      simp only [Y]
      field_simp
    rw [this, abs_mul, abs_of_pos hn0]
    exact (mul_lt_mul_of_pos_left hy hn0).le
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ε, mul_pos hn0 (sq_pos_of_pos hε)]

/-- **Lemma 3.11.11 for the path `dPₙ = (1 + g/√n) dP`** (p. 554) with `|g| ≤ 1`: the
remainder `Rₙ` of the expansion `∑ log dPₙ/dP(Xᵢ) = n^{-1/2} ∑ g(Xᵢ) − ½ Pg² + Rₙ` tends to
zero in `Pⁿ`-probability, and the likelihood ratios are eventually positive. For bounded scores
Chebyshev's inequality replaces the law of large numbers of the general proof. -/
theorem tendsto_lanRemainderSmall_linPath (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (lanRemainderSmall P (linPath P g) g n ε)ᶜ)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n * ε ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => (n : ℝ) * ε ^ 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    exact this.inv_tendsto_atTop.congr fun n => by rw [Pi.inv_apply, one_div]
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 4 ≤ n ∧ 2 / Real.sqrt n ≤ ε / 2 := by
    filter_upwards [eventually_ge_atTop 4, hsq.eventually_ge_atTop (4 / ε)] with n hn hs
    refine ⟨hn, ?_⟩
    have hs0 : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) hs
    rw [div_le_iff₀ hs0]
    have := (div_le_iff₀ hε).1 hs
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with n ⟨hn, hεn⟩
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => P),
      ∀ i, likelihoodRatio (linPath P g n) P (y i) = 1 + g (y i) / Real.sqrt n := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae
      (likelihoodRatio_linPath_ae hgm hg1 n)
  calc (Measure.pi fun _ : Fin n => P) (lanRemainderSmall P (linPath P g) g n ε)ᶜ
      ≤ (Measure.pi fun _ : Fin n => P)
          ({y | ε < |(∑ i, g (y i) ^ 2) / n - ∫ x, g x ^ 2 ∂P|} ∪
            {y | ¬ ∀ i, likelihoodRatio (linPath P g n) P (y i) =
              1 + g (y i) / Real.sqrt n}) := by
        refine measure_mono fun y hy => ?_
        by_contra hc
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hc
        exact hy (mem_lanRemainderSmall_linPath hg1 hn hεn hc.2 hc.1)
    _ ≤ ENNReal.ofReal (1 / (n * ε ^ 2)) + 0 :=
        (measure_union_le _ _).trans (add_le_add
          (measure_lt_abs_mean_sq_sub_le hgm hg1 (by omega) hε) (ae_iff.1 hae).le)
    _ = _ := add_zero _

end LinearPath


section Example

/-- **Non-vacuity of Theorem 3.11.12** (`weakConv_empProc_of_lan_of_isDonsker`): for any law `P`
on `ℝ`, the rational half-line indicators `{1_{[q, ∞)} : q ∈ ℚ}` (a `P`-Donsker class,
`isDonskerL2_ratHalfLineClass`), and the path `dPₙ = (1 + g/√n) dP` with measurable `|g| ≤ 1`
and `Pg = 0` (score `h = g`), `Pₙⁿ ◁▷ Pⁿ` and under `Pₙⁿ` the empirical process converges in
`ℓ^∞` to `𝔾 + P(·g)`. -/
theorem weakConv_empProc_linPath_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P]
    {g : ℝ → ℝ} (hgm : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) (hg0 : ∫ x, g x ∂P = 0) :
    ∃ hB : IsPointwiseCenteredBounded P ratHalfLineClass,
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInfOf P hB (seqTake n ω)) atTop ν ∧
      ∃ cv : LInf ratHalfLineClass, (∀ f : ratHalfLineClass, cv f = ∫ x, (f : ℝ → ℝ) x * g x ∂P) ∧
      MutuallyContiguous (fun n => Measure.pi fun _ : Fin n => linPath P g n)
        (fun n => Measure.pi fun _ : Fin n => P) atTop ∧
      WeakConv (fun n => Measure.pi fun _ : Fin n => linPath P g n)
        (fun _ y => empProcLInfOf P hB y) atTop (ν.map (· + cv)) := by
  have := isProbabilityMeasure_linPath hgm hg1 hg0
  have hFm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  have hD : IsDonsker P ratHalfLineClass :=
    (isDonskerL2_ratHalfLineClass P).isDonsker hFm (integrable_const 1) ratHalfLineClass_le_one
  exact weakConv_empProc_of_lan_of_isDonsker hgm (memLp_of_abs_le_one hgm hg1 2) hg0
    (fun ε hε => tendsto_lanRemainderSmall_linPath hgm hg1 hε) hD hFm
    (fun f hf => memLp_of_abs_le_one (hFm f hf) (ratHalfLineClass_le_one f hf) 2)
    (fun f hf => abs_integral_le_integral_of_envelope (integrable_const 1)
      ratHalfLineClass_le_one hf)

/-- The hypotheses of `weakConv_empProc_linPath_ratHalfLine` hold with a nonzero score:
`P = ½(δ₀ + δ₁)` and `g = −1` on `(−∞, 1/2]`, `1` elsewhere, with `Pg = 0` and `Pg² = 1`. The
shift of `weakConv_empProc_linPath_ratHalfLine` is then nonzero: `c(1_{[q,∞)}) = ½ g(1) = ½` for
`q ∈ (0, 1]` (a direct computation, not stated as a lemma). -/
theorem exists_linPath_score_nontrivial :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (g : ℝ → ℝ), Measurable g ∧
      (∀ x, |g x| ≤ 1) ∧ ∫ x, g x ∂P = 0 ∧ ∫ x, g x ^ 2 ∂P = 1 := by
  set P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, _root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  set g : ℝ → ℝ := fun x => if x ≤ 1 / 2 then -1 else 1
  have hgm : Measurable g := measurable_const.ite measurableSet_Iic measurable_const
  refine ⟨P, hP, g, hgm, fun x => ?_, ?_, ?_⟩
  · simp only [g]; split_ifs <;> simp
  · have hg1 : ∀ x, |g x| ≤ 1 := fun x => by simp only [g]; split_ifs <;> simp
    simp only [P, integral_smul_measure,
      integral_add_measure ((memLp_of_abs_le_one hgm hg1 1).integrable le_rfl)
        ((memLp_of_abs_le_one hgm hg1 1).integrable le_rfl), integral_dirac, g]
    norm_num
  · have hg2 : ∀ x, g x ^ 2 = 1 := fun x => by simp only [g]; split_ifs <;> norm_num
    rw [show (fun x => g x ^ 2) = fun _ => (1 : ℝ) from funext hg2, integral_const]
    simp

end Example

end EmpiricalProcess
