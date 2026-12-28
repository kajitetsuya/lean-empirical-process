/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.LogConcave
import EmpiricalProcess.Probability.PrekopaLeindler

/-!
# Corollaries 3.1 and 4.1 of [CCK17] for laws with log-concave densities

Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: definition of log-concave measures (compact
sets) and Corollary 3.1, p. 2316; Corollary 4.1, p. 2320; Remark 4.2, pp. 2319–2320.

`EmpiricalProcess.GaussianApproximation.LogConcave` states Corollaries 3.1 and 4.1 (and Remark 4.2
for Corollary 4.1) with log-concavity of the law of each `Xᵢ` (`LogConcave.IsLogConcaveMeasure`)
as the hypothesis, and proves `HighDimFacetBootstrap.PsiOneL2Bound P Z 20` for every log-concave
law. With the Prékopa–Leindler inequality (`EmpiricalProcess.Probability.PrekopaLeindler`), the
log-concavity hypothesis is discharged for every law with a log-concave Lebesgue density and for
every uniform law on a convex set, the standard examples of log-concave laws.

## Main results

* `psiOneL2Bound_of_map_eq_withDensity`: if the law of `Z` is `ρ(x) dx` with `ρ` measurable and
  log-concave (`LogConcave.IsLogConcaveFun`), then `PsiOneL2Bound P Z 20`.
* `psiOneL2Bound_of_isUniform`: the same if `Z` is uniformly distributed on a convex measurable
  set.
* **Corollary 3.1** (`simpleConvex_sub_le_of_logConcaveDensity`), **Corollary 4.1**
  (`multiplierBootstrap_of_logConcaveDensity`) and **Remark 4.2 for Corollary 4.1**
  (`multiplierBootstrap_of_logConcaveDensity_ae`) with `P ∘ Xᵢ⁻¹ = ρᵢ(x) dx`, `ρᵢ` log-concave,
  in place of the log-concavity of `P ∘ Xᵢ⁻¹`; the conclusions and constants are those of
  `GaussianApproximation.LogConcave` (`c = 20`).
* `gaussPi_eq_withDensity`: the standard Gaussian law on `ℝᵖ` has density `∏ⱼ φ(xⱼ)`, which is
  log-concave (`isLogConcaveFun_prod_gaussianPDF`).
* **Non-vacuity**: `psiOneL2Bound_uniformCube` (a non-Gaussian law: the uniform law on
  `[0, 1]ᵖ`); `gaussTriple_simpleConvex_of_logConcaveDensity`,
  `gaussTriple_multiplierBootstrap_of_logConcaveDensity` and
  `gaussSeq_multiplierBootstrap_of_logConcaveDensity_ae` (standard Gaussian designs through
  their densities) discharge every hypothesis of the three corollaries.

## Conventions

* `ℝᵖ` is `Fin p → ℝ` with Lebesgue measure `volume`; densities take values in `[0, ∞]`.
* A law is assumed to have a density only in the wrappers; the theorems of
  `GaussianApproximation.LogConcave` (log-concave laws, possibly degenerate, without density) remain
  the general forms.

## Not formalized

* A full design for the corollaries with non-Gaussian log-concave `Xᵢ` (e.g. uniform on a cube,
  with covariance and moment computations): the examples above use Gaussian designs for the
  corollaries and the uniform cube for `PsiOneL2Bound`.
-/

namespace EmpiricalProcess
namespace HighDimLogConcaveDensity

open MeasureTheory ProbabilityTheory Real Set Filter HighDimCLTRate HighDimCLTRateApplications
  HighDimCLT HighDimBootstrap HighDimBootstrapMaximal HighDimCLTConvex HighDimBootstrapConvex
  GaussianComparison GaussianComparisonMax HighDimFacetBootstrap HighDimCLTConvexTrunc LogConcave
  HighDimLogConcave
open scoped ENNReal NNReal Matrix Topology

/-! ### `PsiOneL2Bound` for laws with log-concave densities -/

section PsiOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

/-- **Laws with log-concave densities satisfy `PsiOneL2Bound` with `c = 20`**: if
`P ∘ Z⁻¹ = ρ(x) dx` with `ρ` measurable and log-concave, then `PsiOneL2Bound P Z 20` (via the
Prékopa–Leindler inequality, `LogConcave.isLogConcaveMeasure_withDensity`, and Borell's lemma,
`HighDimLogConcave.psiOneL2Bound_of_isLogConcaveMeasure`). -/
theorem psiOneL2Bound_of_map_eq_withDensity {Z : Ω → Fin p → ℝ} (hZ : AEMeasurable Z P)
    {ρ : (Fin p → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) (hlc : IsLogConcaveFun ρ)
    (hlaw : P.map Z = volume.withDensity ρ) : PsiOneL2Bound P Z 20 :=
  psiOneL2Bound_of_isLogConcaveMeasure hZ (hlaw ▸ isLogConcaveMeasure_withDensity _ hρ hlc)

/-- **Uniform laws on convex sets satisfy `PsiOneL2Bound` with `c = 20`**: if `Z` is uniformly
distributed on a convex measurable `K ⊆ ℝᵖ` (`pdf.IsUniform Z K P`, with respect to Lebesgue
measure), then `PsiOneL2Bound P Z 20`. -/
theorem psiOneL2Bound_of_isUniform {Z : Ω → Fin p → ℝ} {K : Set (Fin p → ℝ)}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hZ : pdf.IsUniform Z K P) :
    PsiOneL2Bound P Z 20 :=
  psiOneL2Bound_of_isLogConcaveMeasure hZ.aemeasurable
    (isLogConcaveMeasure_map_of_isUniform volume hK hKm hZ)

end PsiOne

/-! ### Corollaries 3.1 and 4.1 of [CCK17] for laws with log-concave densities -/

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m p n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- **[CCK17], Corollary 3.1, p. 2316, for laws with log-concave densities.** The hypotheses
of `HighDimLogConcave.simpleConvex_sub_le_of_isLogConcave`, with the log-concavity of the law of
each `Xᵢ` replaced by `P ∘ Xᵢ⁻¹ = ρᵢ(x) dx` for measurable log-concave `ρᵢ`. Then for every `A`
with `{v w ≤ c'} ⊆ A ⊆ {v w ≤ c' + a/n}` (`1 ≤ m ≤ (pn)^d` unit facet normals),
`|P(S^X ∈ A) − P(S^Y ∈ A)| ≤ C n^{-1/6} log^{7/6}(pn)`, `C = logConcaveConstExp a d k₁ k₂ 20`. -/
theorem simpleConvex_sub_le_of_logConcaveDensity {a d : ℝ} (ha : 0 ≤ a)
    (v : Matrix (Fin m) (Fin p) ℝ) (hv : ∀ k, ∑ j, v k j ^ 2 = 1)
    (hm0 : 0 < m) (hmd : (m : ℝ) ≤ ((p : ℝ) * n) ^ d) (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (ρ : Fin n → (Fin p → ℝ) → ℝ≥0∞) (hρ : ∀ i, Measurable (ρ i))
    (hρlc : ∀ i, IsLogConcaveFun (ρ i)) (hlaw : ∀ i, P.map (X i) = volume.withDensity (ρ i))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hlow₁ : ∀ i (u : Fin p → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hup₂ : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2)
    {A : Set (Fin p → ℝ)} {c' : Fin m → ℝ}
    (hlow : polySet v c' ⊆ A) (hup : A ⊆ polySet v (fun k => c' k + a / n)) :
    |P.real {ω | normSum X ω ∈ A} - P.real {ω | normSum Y ω ∈ A}|
      ≤ logConcaveConstExp a d k₁ k₂ 20 * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) :=
  simpleConvex_sub_le_of_isLogConcave ha v hv hm0 hmd hn hp hX hY hW hind hG hlawW hX1 hY1 hYY
    (fun i => hlaw i ▸ isLogConcaveMeasure_withDensity _ (hρ i) (hρlc i)) hk₁ hlow₁ hup₂
    hlow hup

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Corollary 4.1, p. 2320, for laws with log-concave densities.** The hypotheses
of `HighDimLogConcave.multiplierBootstrap_of_isLogConcave`, with the log-concavity of the law of
each `Xᵢ` replaced by `P ∘ Xᵢ⁻¹ = ρᵢ(x) dx` for measurable log-concave `ρᵢ`. Then for
`α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which
`|P_e(S^{eX} ∈ A) − P(Bη ∈ A)| ≤ C n^{-1/6} log^{5/6}(pn) log^{1/3}(1/α)` for all sandwiched `A`,
`C = logConcaveFacetBootConst a d k₁ k₂ 20`. -/
theorem multiplierBootstrap_of_logConcaveDensity (hp : 1 ≤ Real.log p) (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    (ρ : Fin n → (Fin p → ℝ) → ℝ≥0∞) (hρ : ∀ i, Measurable (ρ i))
    (hρlc : ∀ i, IsLogConcaveFun (ρ i)) (hlaw : ∀ i, P.map (X i) = volume.withDensity (ρ i))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hlow₁ : ∀ i (u : Fin p → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P)
    (hup₂ : ∀ i (u : Fin p → ℝ), ∫ ω, (u ⬝ᵥ X i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2)
    {M : ℕ} (V : Matrix (Fin M) (Fin p) ℝ) (hV : ∀ r, ∑ j, V r j ^ 2 = 1) {d : ℝ}
    (hMd : (M : ℝ) ≤ ((p : ℝ) * n) ^ d) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ (a : ℝ) (m : ℕ)
      (σ : Fin m → Fin M), 0 ≤ a → 0 < m → (m : ℝ) ≤ ((p : ℝ) * n) ^ d →
      ∀ (A : Set (Fin p → ℝ)) (c' : Fin m → ℝ),
      polySet (V.submatrix σ id) c' ⊆ A →
      A ⊆ polySet (V.submatrix σ id) (fun k => c' k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X i ω) e ∈ A}
          - (gaussPi κ).real {y | B *ᵥ y ∈ A}|
        ≤ logConcaveFacetBootConst a d k₁ k₂ 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) :=
  multiplierBootstrap_of_isLogConcave hp hn hX hind h0 B hB
    (fun i => hlaw i ▸ isLogConcaveMeasure_withDensity _ (hρ i) (hρlc i)) hk₁ hlow₁ hup₂
    V hV hMd hα hαe

omit [Fintype κ] [DecidableEq κ] in
/-- **[CCK17], Remark 4.2, pp. 2319–2320, for Corollary 4.1 with log-concave densities.** As
`HighDimLogConcave.multiplierBootstrap_of_isLogConcave_ae`, with `P ∘ (X^{(n)}ᵢ)⁻¹ = ρ^{(n)}ᵢ(x) dx`
for measurable log-concave `ρ^{(n)}ᵢ` (the densities are given explicitly) in place of the
log-concavity of each law. -/
theorem multiplierBootstrap_of_logConcaveDensity_ae {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    [∀ n, DecidableEq (κ n)] {p : ℕ → ℕ} (X : ∀ n, Fin n → Ω → Fin (p n) → ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (κ n) ℝ) (ρ : ∀ n, Fin n → (Fin (p n) → ℝ) → ℝ≥0∞)
    {k₁ k₂ d : ℝ} (hk₁ : 0 < k₁) {M : ℕ → ℕ}
    (V : ∀ n, Matrix (Fin (M n)) (Fin (p n)) ℝ) (α : ℕ → ℝ) (hsum : Summable α)
    (h : ∀ᶠ n in atTop, 1 ≤ Real.log (p n) ∧ (∀ i, Measurable (X n i)) ∧ iIndepFun (X n) P ∧
      (∀ i j, ∫ ω, X n i ω j ∂P = 0) ∧
      (∀ j k, (B n * (B n).transpose) j k = popCov P (X n) j k) ∧
      (∀ i, Measurable (ρ n i)) ∧ (∀ i, IsLogConcaveFun (ρ n i)) ∧
      (∀ i, P.map (X n i) = volume.withDensity (ρ n i)) ∧
      (∀ i (u : Fin (p n) → ℝ), k₁ * ∑ j, u j ^ 2 ≤ ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P) ∧
      (∀ i (u : Fin (p n) → ℝ), ∫ ω, (u ⬝ᵥ X n i ω) ^ 2 ∂P ≤ k₂ * ∑ j, u j ^ 2) ∧
      (∀ r, ∑ j, V n r j ^ 2 = 1) ∧ (M n : ℝ) ≤ ((p n : ℝ) * n) ^ d ∧
      0 < α n ∧ α n < rexp (-1)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ (a : ℝ) (m : ℕ) (σ : Fin m → Fin (M n)), 0 ≤ a → 0 < m →
      (m : ℝ) ≤ ((p n : ℝ) * n) ^ d →
      ∀ (A : Set (Fin (p n) → ℝ)) (c' : Fin m → ℝ),
      polySet ((V n).submatrix σ id) c' ⊆ A →
      A ⊆ polySet ((V n).submatrix σ id) (fun k => c' k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => X n i ω) e ∈ A}
          - (gaussPi (κ n)).real {y | B n *ᵥ y ∈ A}|
        ≤ logConcaveFacetBootConst a d k₁ k₂ 20
          * (Real.log (p n * n) ^ 5 * Real.log (1 / α n) ^ 2 / n) ^ (1 / 6 : ℝ) :=
  multiplierBootstrap_of_isLogConcave_ae X B hk₁ V α hsum (h.mono fun n hn => by
    obtain ⟨hp, hX, hind, h0, hB, hρ, hρlc, hlaw, hlow₁, hup₂, hV, hMd, hα, hαe⟩ := hn
    exact ⟨hp, hX, hind, h0, hB,
      fun i => hlaw i ▸ isLogConcaveMeasure_withDensity _ (hρ i) (hρlc i), hlow₁, hup₂,
      hV, hMd, hα, hαe⟩)

end Corollaries

/-! ### Densities of the standard Gaussian and uniform laws -/

section Densities

/-- The standard normal density `φ` is log-concave. -/
theorem isLogConcaveFun_gaussianPDF : IsLogConcaveFun (gaussianPDF 0 1) := by
  intro x y lam hl0 hl1
  have hl1' : 0 < 1 - lam := by linarith
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  set c := (√(2 * π))⁻¹
  have hc : 0 < c := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hl0.le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hl1'.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (c * rexp (-x ^ 2 / 2)) ^ lam * (c * rexp (-y ^ 2 / 2)) ^ (1 - lam)
      = (c ^ lam * c ^ (1 - lam)) * (rexp (-x ^ 2 / 2 * lam) * rexp (-y ^ 2 / 2 * (1 - lam))) := by
        rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul]; ring
    _ = c * rexp (-x ^ 2 / 2 * lam + -y ^ 2 / 2 * (1 - lam)) := by
        rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one, Real.exp_add]
    _ ≤ c * rexp (-(lam * x + (1 - lam) * y) ^ 2 / 2) := by
        gcongr
        nlinarith [mul_nonneg (mul_nonneg hl0.le hl1'.le) (sq_nonneg (x - y))]

/-- `∫ ∏ᵢ gᵢ(xᵢ) dx = ∏ᵢ ∫ gᵢ` on `ℝⁿ` (Tonelli, by induction on `n`). -/
private theorem lintegral_pi_fin_prod (n : ℕ) :
    ∀ g : Fin n → ℝ → ℝ≥0∞, (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin n → ℝ, ∏ i, g i (x i) = ∏ i, ∫⁻ t, g i t := by
  induction n with
  | zero =>
    intro g _
    have hd : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => Fin.elim0 i) := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    simp [hd]
  | succ n ih =>
    intro g hg
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ))
      0).symm
    have hm : Measurable fun x : Fin (n + 1) → ℝ => ∏ i, g i (x i) :=
      Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
    rw [volume_pi, ← hmp.lintegral_comp hm]
    have e : ∀ z : ℝ × (Fin n → ℝ),
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm z i) =
          g 0 z.1 * ∏ j : Fin n, g j.succ (z.2 j) := fun z => by
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [e]
    rw [lintegral_prod_mul (f := g 0) (g := fun y : Fin n → ℝ => ∏ j : Fin n, g j.succ (y j))
      (hg 0).aemeasurable (Finset.measurable_prod _ fun (j : Fin n) _ =>
        (hg j.succ).comp (measurable_pi_apply j)).aemeasurable,
      Fin.prod_univ_succ, ← volume_pi, ih _ fun j => hg j.succ]

/-- **The standard Gaussian law on `ℝᵖ` has the density `x ↦ ∏ⱼ φ(xⱼ)`.** -/
theorem gaussPi_eq_withDensity (p : ℕ) :
    gaussPi (Fin p) = volume.withDensity fun x => ∏ j, gaussianPDF 0 1 (x j) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (univ.pi s).indicator (fun x : Fin p → ℝ => ∏ j, gaussianPDF 0 1 (x j)) =
      fun x => ∏ j, (s j).indicator (gaussianPDF 0 1) (x j) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (indicator_of_mem (hx i (mem_univ i)) (gaussianPDF 0 1)).symm
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hi (gaussianPDF 0 1))).symm
  rw [e, lintegral_pi_fin_prod _ _ fun j => (measurable_gaussianPDF 0 1).indicator (hs j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs j),
    lintegral_indicator (hs j)]

/-- The density of the standard Gaussian law on `ℝᵖ` is log-concave. -/
theorem isLogConcaveFun_prod_gaussianPDF (p : ℕ) :
    IsLogConcaveFun fun x : Fin p → ℝ => ∏ j, gaussianPDF 0 1 (x j) :=
  IsLogConcaveFun.prod_pi fun _ => isLogConcaveFun_gaussianPDF

/-- The density `∏ⱼ φ(xⱼ)` is measurable. -/
theorem measurable_prod_gaussianPDF (p : ℕ) :
    Measurable fun x : Fin p → ℝ => ∏ j, gaussianPDF 0 1 (x j) :=
  Finset.measurable_prod _ fun j _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply j)

end Densities

/-! ### Non-vacuity -/

section Examples

/-- The unit cube `[0, 1]ᵖ` has Lebesgue measure one. -/
private lemma volume_Icc_zero_one_pi (p : ℕ) : volume (Icc (0 : Fin p → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

/-- **Non-vacuity of `psiOneL2Bound_of_isUniform`, a non-Gaussian law**: the identity on
`[0, 1]ᵖ` with the uniform law (Lebesgue measure restricted to the cube). -/
theorem psiOneL2Bound_uniformCube (p : ℕ) :
    PsiOneL2Bound (volume.restrict (Icc (0 : Fin p → ℝ) 1)) id 20 := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : Fin p → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Icc_zero_one_pi]⟩
  refine psiOneL2Bound_of_isUniform (convex_Icc 0 1) measurableSet_Icc ⟨aemeasurable_id, ?_⟩
  rw [Measure.map_id, ProbabilityTheory.cond, volume_Icc_zero_one_pi, inv_one, one_smul]

/-- **Non-vacuity of `simpleConvex_sub_le_of_logConcaveDensity`.** Independent standard
Gaussian `Xᵢ`, `Yᵢ`, `Wᵢ` in `ℝᵖ` (density `∏ⱼ φ(xⱼ)`, identity covariance: `k₁ = k₂ = 1`),
identity facets (`m = p`, `d = 1`): for `n ≥ 1`, `log p ≥ 1`, `a ≥ 0` and every `A` with
`{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem gaussTriple_simpleConvex_of_logConcaveDensity (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {a : ℝ} (ha : 0 ≤ a) {A : Set (Fin p → ℝ)} {c : Fin p → ℝ}
    (hlow : polySet 1 c ⊆ A) (hup : A ⊆ polySet 1 (fun k => c k + a / n)) :
    |(gaussTripleMeasure n p).real {ω | normSum (gaussTripleVec n p 0) ω ∈ A}
      - (gaussTripleMeasure n p).real {ω | normSum (gaussTripleVec n p 1) ω ∈ A}|
      ≤ logConcaveConstExp a 1 1 1 20 * (Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, hY, hW, hind, -, hG, hlawW, hYY⟩ := gaussTriple_hypotheses n p
  obtain ⟨-, hX1, -, hdot, -⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 0)
  obtain ⟨-, hY1, -, -, -⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 1)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  exact simpleConvex_sub_le_of_logConcaveDensity ha 1 sum_one_apply_sq hp0
    (radGaussCopy_le_rpow_one n p hn) hn hp hX hY hW hind hG hlawW hX1 hY1 hYY
    (fun _ x => ∏ j, gaussianPDF 0 1 (x j)) (fun _ => measurable_prod_gaussianPDF p)
    (fun _ => isLogConcaveFun_prod_gaussianPDF p)
    (fun i => by rw [(measurePreserving_gaussTripleVec n p 0 i).map_eq, gaussPi_eq_withDensity])
    one_pos (fun i u => by rw [hdot, one_mul]) (fun i u => by rw [hdot, one_mul]) hlow hup

/-- **Non-vacuity of `multiplierBootstrap_of_logConcaveDensity`.** Independent standard Gaussian
data (density `∏ⱼ φ(xⱼ)`, `Σ = B = I`, `k₁ = k₂ = 1`), `V = I` (`M = p ≤ (pn)¹`, `d = 1`),
`σ = id`: for `n ≥ 1`, `log p ≥ 1` and `α ∈ (0, e⁻¹)`, on a measurable event of probability at
least `1 − α`, for all `a ≥ 0` and every `A` with `{w ≤ c} ⊆ A ⊆ {w ≤ c + a/n}`. -/
theorem gaussTriple_multiplierBootstrap_of_logConcaveDensity (n p : ℕ) (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (gaussTripleMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a : ℝ, 0 ≤ a → ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => gaussTripleVec n p 0 i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have := ne_zero_of_one_le_log hp
  obtain ⟨hX, -, -, -, hind, -, -, -⟩ := gaussTriple_hypotheses n p
  obtain ⟨-, hX1, -, hdot, hB⟩ :=
    gaussian_design_facts hn (measurePreserving_gaussTripleVec n p 0)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨G, hGm, hPG, hG⟩ := multiplierBootstrap_of_logConcaveDensity hp hn hX hind hX1
    (1 : Matrix (Fin p) (Fin p) ℝ) hB (fun _ x => ∏ j, gaussianPDF 0 1 (x j))
    (fun _ => measurable_prod_gaussianPDF p) (fun _ => isLogConcaveFun_prod_gaussianPDF p)
    (fun i => by rw [(measurePreserving_gaussTripleVec n p 0 i).map_eq, gaussPi_eq_withDensity])
    one_pos (fun i u => by rw [hdot, one_mul]) (fun i u => by rw [hdot, one_mul]) 1
    sum_one_apply_sq (radGaussCopy_le_rpow_one n p hn) hα hαe
  exact ⟨G, hGm, hPG, fun ω hω a ha A c hlow hup => by
    simpa using hG ω hω a p id ha hp0 (radGaussCopy_le_rpow_one n p hn) A c
      (by simpa using hlow) (by simpa using hup)⟩

/-- **Non-vacuity of `multiplierBootstrap_of_logConcaveDensity_ae`**: the first `n` vectors of
one infinite i.i.d. standard Gaussian sequence in `ℝᵖ` (`log p ≥ 1`; density `∏ⱼ φ(xⱼ)`,
`k₁ = k₂ = 1`, `Σ = B = I`), the identity as facet matrix (`d = 1`), `αₙ = n⁻¹ (log n)⁻²`. -/
theorem gaussSeq_multiplierBootstrap_of_logConcaveDensity_ae (p : ℕ) (hp : 1 ≤ Real.log p) :
    ∀ᵐ ω ∂gaussSeqMeasure p, ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, 0 ≤ a →
      ∀ (A : Set (Fin p → ℝ)) (c : Fin p → ℝ),
      polySet 1 c ⊆ A → A ⊆ polySet 1 (fun k => c k + a / n) →
      |(gaussPi (Fin n)).real {e | multStat (fun i => gaussSeqVec n p i ω) e ∈ A}
          - (gaussPi (Fin p)).real {y | y ∈ A}|
        ≤ logConcaveFacetBootConst a 1 1 1 20
          * (Real.log (p * n) ^ 5 * Real.log (1 / bootstrapLevel n) ^ 2 / n) ^ (1 / 6 : ℝ) := by
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h] at hp; linarith
    · exact h
  have key := multiplierBootstrap_of_logConcaveDensity_ae (P := gaussSeqMeasure p)
    (κ := fun _ => Fin p) (p := fun _ => p) (fun n => gaussSeqVec n p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) (fun _ _ x => ∏ j, gaussianPDF 0 1 (x j))
    (k₂ := 1) (d := 1) one_pos (M := fun _ => p)
    (fun _ => (1 : Matrix (Fin p) (Fin p) ℝ)) bootstrapLevel summable_bootstrapLevel (by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : 0 < n := by omega
      obtain ⟨-, h0, -, hdot, hB⟩ :=
        gaussian_design_facts hn0 (measurePreserving_gaussSeqVec n p)
      exact ⟨hp, fun i => (measurePreserving_gaussSeqVec n p i).measurable,
        iIndepFun_gaussSeqVec n p, h0, hB, fun _ => measurable_prod_gaussianPDF p,
        fun _ => isLogConcaveFun_prod_gaussianPDF p,
        fun i => by rw [(measurePreserving_gaussSeqVec n p i).map_eq, gaussPi_eq_withDensity],
        fun i u => by rw [hdot, one_mul], fun i u => by rw [hdot, one_mul], sum_one_apply_sq,
        radGaussCopy_le_rpow_one n p hn0, bootstrapLevel_mem hn⟩)
  filter_upwards [key] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  intro a ha A c hlow hup
  simpa using hn a p id ha hp0 (radGaussCopy_le_rpow_one n p hn1) A c
    (by simpa using hlow) (by simpa using hup)

end Examples

end HighDimLogConcaveDensity
end EmpiricalProcess
