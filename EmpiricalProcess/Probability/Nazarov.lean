/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Nazarov's inequality

Sources:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352: Lemma A.1, pp. 2323–2324 (proof via
  Klivans–O'Donnell–Servedio's bound on the Gaussian surface area of polytopes, credited to
  Nazarov).
* [CCK17b] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Detailed proof of Nazarov's
  inequality, arXiv:1711.10696: the explicit bound
  `P(Y ≤ y + a) − P(Y ≤ y) ≤ (a / √b) (√(2 log p) + 2)` for a Gaussian vector `Y` in `ℝᵖ` with
  `E Yⱼ² ≥ b > 0`. (Not checked against a local copy: the locator "Lemma 1" and whether
  centring is assumed there.)
* [SupremumCoupling] V. Chernozhukov, D. Chetverikov, K. Kato and Y. Koike (2023), High-dimensional
  data bootstrap, *Annu. Rev. Stat. Appl.* 10, 427–449: Proposition 1 (Nazarov's inequality), p.
  433, display (6): for a not necessarily centered Gaussian `W` in `ℝᵖ` with
  `min_j Var Wⱼ ≥ σ² > 0`, `P(t < max_j Wⱼ ≤ t + δ) ≤ (δ/σ)(√(2 log p) + 2)`; attributed there to
  Nazarov (2003), with the self-contained proof in [CCK17b].

## Main results

* `measureReal_rect_sub_le`: for a Gaussian measure `μ` on `Fin p → ℝ` (Mathlib's `IsGaussian`)
  whose coordinates have variance at least `b > 0`, every `y` and `a ≥ 0`,
  `μ{x ≤ y + a} − μ{x ≤ y} ≤ (a / √b) (√(2 log p) + 2)`.
* `measureReal_rect_sub_le_sharp`: the same with the sharper constant
  `√(2 log p) + 1 + (2π)^{-1/2}` that the proof gives.
* `hasGaussianLaw_rect_sub_le`, `hasGaussianLaw_rect_sub_le_sharp`: the same for a random vector
  `Y` with `HasGaussianLaw Y P`.
* `measure_sdiff_le_unitVar`, `measureReal_sub_le_unitVar`: the unit-variance form
  `ν{0 < max_j xⱼ ≤ a} ≤ a (√(2 log p) + 1 + (2π)^{-1/2})`.

## Method

The proof follows the standard argument (conditioning on one coordinate and a Mills-ratio
bound, as in [CCK17b]), written at the level of measures: instead of densities of the whole
vector it uses the independence of one coordinate from its regression residual, so no
non-degeneracy of the covariance is assumed.

1. *Scaling.* With `σⱼ = (Var xⱼ)^{1/2} ≥ √b` and `Zⱼ = (xⱼ − yⱼ)/σⱼ`, `{x ≤ y} = {Z ≤ 0}` and
   `{x ≤ y + a} ⊆ {Z ≤ a/√b}`; `Z` is Gaussian with unit variances.
2. *First maximizer.* `{0 < max Z ≤ a}` is covered by the events "`j` is the first index of the
   maximum and `Zⱼ ∈ (0, a]`" (`IsFirstMax`).
3. *Regression on one coordinate.* For fixed `j`, `V = Z − Zⱼ ρⱼ` with `ρⱼₖ = cov(Zₖ, Zⱼ)` is
   independent of `Zⱼ ~ N(mⱼ, 1)` (uncorrelated jointly Gaussian; Mathlib's
   `HasGaussianLaw.indepFun_of_covariance_eval`). Given `V = v`, "`j` is the first maximizer when
   `Zⱼ = r`" is an upward-closed condition on `r`, because `ρⱼₖ ≤ 1` (`firstMaxSet_mono`).
4. *Mills ratio.* For `r − mⱼ ≤ R` the density satisfies `φ(r − mⱼ) ≤ (R + 1) P(N(mⱼ,1) > r)`
   (`gaussianPDF_le_of_sub_le`, from `exp_div_le_integral_Ioi`), and for `r − mⱼ > R`,
   `φ(r − mⱼ) ≤ φ(R)`. Hence, pointwise in `v`, the density on the upward-closed section is at
   most `φ(R) + (R + 1) P(Zⱼ > r, j first maximizer | V = v)`.
5. *Summation.* Integrating over `r ∈ (0, a]` and `v`, and summing over `j` (the events "`j` is
   the first maximizer and `Zⱼ > r`" are disjoint), gives
   `P(0 < max Z ≤ a) ≤ a (p φ(R) + R + 1)`. With `R = √(2 log p)`, `p φ(R) ≤ (2π)^{-1/2} ≤ 1`.

Conventions: no centering is assumed (it is not used), the covariance may be singular, and `p`
is arbitrary (for `p = 0` the increment is `0`). Where `p = 0`, `log 0 = 0` by Mathlib's
convention. The discharge of the literature hypothesis
`GaussianApprox.NazarovInequality` and its consequences are in
`EmpiricalProcess.GaussianApproximation.NazarovCorollaries`.
-/

namespace EmpiricalProcess
namespace Nazarov

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### A Mills-ratio bound -/

private lemma integrable_exp_neg_sq_sub (m : ℝ) :
    Integrable fun s : ℝ => rexp (-(s - m) ^ 2 / 2) := by
  have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right m
  refine this.congr (ae_of_all _ fun s => ?_)
  simp only
  ring_nf

/-- `exp(-(r-m)²/2) / (r - m + 1) ≤ ∫_r^∞ exp(-(s-m)²/2) ds` for `r ≥ m` (a Mills-ratio
bound, proved by comparing with the derivative of `-exp(-(s-m)²/2)/(s-m+1)`). -/
lemma exp_div_le_integral_Ioi {m r : ℝ} (hr : m ≤ r) :
    rexp (-(r - m) ^ 2 / 2) / (r - m + 1) ≤ ∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2) := by
  set g : ℝ → ℝ := fun s => -(rexp (-(s - m) ^ 2 / 2) / (s - m + 1)) with hg
  set g' : ℝ → ℝ := fun s => rexp (-(s - m) ^ 2 / 2) * ((s - m) ^ 2 + (s - m) + 1)
    / (s - m + 1) ^ 2 with hg'
  have hderiv : ∀ s, m ≤ s → HasDerivAt g (g' s) s := by
    intro s hs
    have hne : s - m + 1 ≠ 0 := by linarith
    have h0 : HasDerivAt (fun s => s - m) 1 s := (hasDerivAt_id' s).sub_const m
    have h1 : HasDerivAt (fun s => -(s - m) ^ 2 / 2) (-(s - m)) s := by
      have := (h0.pow 2).neg.div_const 2
      convert this using 1
      push_cast; ring
    have h3 : HasDerivAt (fun s => s - m + 1) 1 s := h0.add_const 1
    have h4 := (h1.exp.div h3 hne).neg
    convert h4 using 1
    simp only [hg']
    field_simp
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have he : Tendsto (fun s : ℝ => rexp (-(s - m) ^ 2 / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have : Tendsto (fun s : ℝ => (s - m) ^ 2 / 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-m)
          tendsto_id)).atTop_div_const two_pos |>.congr fun s => by simp [sub_eq_add_neg]
      simpa [neg_div] using this
    have hlin : Tendsto (fun s : ℝ => s - m + 1) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 - m) tendsto_id).congr fun s => by
        simp only [id_eq]; ring
    have hi : Tendsto (fun s : ℝ => (s - m + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlin
    simpa [hg, div_eq_mul_inv] using (he.mul hi).neg
  have hpos : ∀ s ∈ Ioi r, 0 ≤ g' s := fun s hs => by
    have : 0 ≤ s - m := by linarith [mem_Ioi.1 hs]
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg
    (hderiv r hr).continuousAt.continuousWithinAt (fun s hs => hderiv s (hr.trans hs.le))
    hpos hlim
  have hgint : IntegrableOn g' (Ioi r) := integrableOn_Ioi_deriv_of_nonneg
    (hderiv r hr).continuousAt.continuousWithinAt (fun s hs => hderiv s (hr.trans hs.le))
    hpos hlim
  have hmono : ∫ s in Ioi r, g' s ≤ ∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2) := by
    refine setIntegral_mono_on hgint (integrable_exp_neg_sq_sub m).integrableOn
      measurableSet_Ioi fun s hs => ?_
    have hs' : 0 ≤ s - m := by linarith [mem_Ioi.1 hs]
    have hq : 0 < (s - m + 1) ^ 2 := by positivity
    simp only [hg']
    rw [mul_div_assoc]
    refine mul_le_of_le_one_right (exp_pos _).le ?_
    rw [div_le_one hq]
    nlinarith
  rw [hint] at hmono
  simpa [hg] using hmono

/-- The Mills-ratio bound used in Nazarov's inequality: if `r - m ≤ R` with `R ≥ 0`, then
`exp(-(r-m)²/2) ≤ (R + 1) ∫_r^∞ exp(-(s-m)²/2) ds`. -/
lemma exp_le_mul_integral_Ioi {m r R : ℝ} (hR : 0 ≤ R) (hrR : r - m ≤ R) :
    rexp (-(r - m) ^ 2 / 2) ≤ (R + 1) * ∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2) := by
  have hint0 : ∀ t, 0 ≤ ∫ s in Ioi t, rexp (-(s - m) ^ 2 / 2) :=
    fun t => setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le
  rcases le_or_gt m r with hmr | hmr
  · have h := exp_div_le_integral_Ioi hmr
    have hpos : 0 < r - m + 1 := by linarith
    rw [div_le_iff₀ hpos] at h
    calc _ ≤ (∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2)) * (r - m + 1) := h
      _ ≤ _ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (hint0 r)
  · have h := exp_div_le_integral_Ioi (le_refl m)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, exp_zero, zero_add, div_one] at h
    have hsub : ∫ s in Ioi m, rexp (-(s - m) ^ 2 / 2) ≤ ∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2) :=
      setIntegral_mono_set (integrable_exp_neg_sq_sub m).integrableOn
        (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun _ hx => Ioi_subset_Ioi hmr.le hx)
    have he : rexp (-(r - m) ^ 2 / 2) ≤ 1 :=
      exp_le_one_iff.2 (by nlinarith [sq_nonneg (r - m)])
    nlinarith [hint0 r]

private lemma gaussianPDFReal_one (m r : ℝ) :
    gaussianPDFReal m 1 r = (√(2 * π))⁻¹ * rexp (-(r - m) ^ 2 / 2) := by
  simp [gaussianPDFReal]

/-- Mills-ratio bound for the unit-variance Gaussian law: if `r - m ≤ R`, `R ≥ 0`, the density
at `r` is at most `(R + 1)` times the mass of `(r, ∞)`. -/
lemma gaussianPDF_le_of_sub_le {m r R : ℝ} (hR : 0 ≤ R) (hrR : r - m ≤ R) :
    gaussianPDF m 1 r ≤ ENNReal.ofReal (R + 1) * gaussianReal m 1 (Ioi r) := by
  rw [gaussianReal_apply_eq_integral m one_ne_zero, ← ENNReal.ofReal_mul (by linarith),
    gaussianPDF]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal_one]
  rw [integral_const_mul]
  calc (√(2 * π))⁻¹ * rexp (-(r - m) ^ 2 / 2)
      ≤ (√(2 * π))⁻¹ * ((R + 1) * ∫ s in Ioi r, rexp (-(s - m) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (exp_le_mul_integral_Ioi hR hrR) (by positivity)
    _ = _ := by ring

/-- Beyond `R` the unit-variance Gaussian density is at most `φ(R)`. -/
lemma gaussianPDF_le_of_lt_sub {m r R : ℝ} (hR : 0 ≤ R) (h : R < r - m) :
    gaussianPDF m 1 r ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * rexp (-R ^ 2 / 2)) := by
  rw [gaussianPDF]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_one]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have : R ^ 2 ≤ (r - m) ^ 2 := by nlinarith
  linarith

/-- The pointwise inequality behind Nazarov's inequality: if `(r, ∞) ⊆ B`, then the unit-variance
Gaussian density at `r` is at most `φ(R) + (R + 1) γ(B)`, for every `R ≥ 0`. -/
lemma gaussianPDF_le_add {m r R : ℝ} (hR : 0 ≤ R) {B : Set ℝ} (hB : Ioi r ⊆ B) :
    gaussianPDF m 1 r ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * rexp (-R ^ 2 / 2))
      + ENNReal.ofReal (R + 1) * gaussianReal m 1 B := by
  rcases le_or_gt (r - m) R with h | h
  · exact (gaussianPDF_le_of_sub_le hR h).trans
      ((mul_le_mul_right (measure_mono hB) _).trans le_add_self)
  · exact (gaussianPDF_le_of_lt_sub hR h).trans le_self_add

/-! ### First maximizers -/

variable {p : ℕ}

/-- `j` is the first index at which `x` attains its maximum. -/
def IsFirstMax (x : Fin p → ℝ) (j : Fin p) : Prop :=
  (∀ k < j, x k < x j) ∧ ∀ k, j < k → x k ≤ x j

/-- If some coordinate is positive, there is a first maximizer, and the maximum is positive. -/
lemma exists_isFirstMax (x : Fin p → ℝ) {i : Fin p} (hi : 0 < x i) :
    ∃ j, IsFirstMax x j ∧ 0 < x j := by
  have : Nonempty (Fin p) := ⟨i⟩
  obtain ⟨j0, hj0⟩ := Finite.exists_max x
  set S := Finset.univ.filter fun k => x k = x j0 with hSdef
  have hS : S.Nonempty := ⟨j0, by simp [S]⟩
  have hmin : x (S.min' hS) = x j0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  refine ⟨S.min' hS, ⟨fun k hk => ?_, fun k _ => ?_⟩, ?_⟩
  · rw [hmin]
    refine lt_of_le_of_ne (hj0 k) fun hk' => ?_
    exact absurd (S.min'_le k (by simp [S, hk'])) (not_le.2 hk)
  · rw [hmin]; exact hj0 k
  · rw [hmin]; exact hi.trans_le (hj0 i)

/-- The first maximizer is unique. -/
lemma IsFirstMax.unique {x : Fin p → ℝ} {j k : Fin p} (hj : IsFirstMax x j)
    (hk : IsFirstMax x k) : j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd (hj.2 k h) (not_le.2 (hk.1 j h))
  · exact absurd (hk.2 j h) (not_le.2 (hj.1 k h))

/-! ### The Gaussian decomposition along one coordinate -/

variable (ν : Measure (Fin p → ℝ))

/-- The regression coefficient `cov(xₖ, xⱼ)` (the coefficient of `xⱼ` in the regression of `xₖ`
on `xⱼ` when `Var xⱼ = 1`). -/
noncomputable def regCoef (j k : Fin p) : ℝ := cov[fun x => x k, fun x => x j; ν]

/-- The residual `x - xⱼ ρⱼ` of the regression on the `j`-th coordinate. -/
noncomputable def resid (j : Fin p) : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
  ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j
    ).smulRight (fun k => regCoef ν j k)

private lemma resid_apply (j : Fin p) (x : Fin p → ℝ) (k : Fin p) :
    resid ν j x k = x k - x j * regCoef ν j k := by
  simp [resid]

/-- The set of pairs `(r, v)` such that `j` is the first maximizer of `v + r ρⱼ`, where `r` plays
the role of the `j`-th coordinate. -/
def firstMaxSet (j : Fin p) : Set (ℝ × (Fin p → ℝ)) :=
  {q | (∀ k < j, q.2 k + q.1 * regCoef ν j k < q.1) ∧
    ∀ k, j < k → q.2 k + q.1 * regCoef ν j k ≤ q.1}

private lemma isFirstMax_iff (j : Fin p) (x : Fin p → ℝ) :
    IsFirstMax x j ↔ (x j, resid ν j x) ∈ firstMaxSet ν j := by
  simp [IsFirstMax, firstMaxSet, resid_apply]

private lemma measurableSet_firstMaxSet (j : Fin p) : MeasurableSet (firstMaxSet ν j) := by
  simp only [firstMaxSet, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)

private lemma setOf_isFirstMax_and (j : Fin p) (P : ℝ → Prop) :
    {x : Fin p → ℝ | IsFirstMax x j ∧ P (x j)}
      = (fun x => (x j, resid ν j x)) ⁻¹' (firstMaxSet ν j ∩ {q | P q.1}) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
  rw [isFirstMax_iff]

variable [IsGaussian ν]

private lemma memLp_coord (k : Fin p) : MemLp (fun x : Fin p → ℝ => x k) 2 ν :=
  IsGaussian.memLp_dual ν (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k) 2
    (by simp)

/-- With unit variances, `cov(xₖ, xⱼ) ≤ 1`, from `0 ≤ Var(xₖ − xⱼ) = 2 − 2 cov(xₖ, xⱼ)`. -/
lemma regCoef_le_one (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j k : Fin p) :
    regCoef ν j k ≤ 1 := by
  have h := variance_nonneg (fun x : Fin p → ℝ => x k - x j) ν
  rw [variance_fun_sub (memLp_coord ν k) (memLp_coord ν j), hvar, hvar] at h
  rw [regCoef]
  linarith

/-- Monotonicity of `firstMaxSet` in the first variable: if `j` is the first maximizer when the
`j`-th coordinate equals `r`, it still is when the coordinate is raised to `r' ≥ r`. -/
lemma firstMaxSet_mono (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j : Fin p) {r r' : ℝ}
    {v : Fin p → ℝ} (h : (r, v) ∈ firstMaxSet ν j) (hr : r ≤ r') :
    (r', v) ∈ firstMaxSet ν j := by
  have key : ∀ k, r' * regCoef ν j k - r * regCoef ν j k ≤ r' - r := fun k => by
    have := regCoef_le_one ν hvar j k
    nlinarith
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have := h.1 k hk
    simp only at this ⊢
    linarith [key k]
  · have := h.2 k hk
    simp only at this ⊢
    linarith [key k]

/-- Under a Gaussian law with unit variances, the `j`-th coordinate is independent of the
residual `x − xⱼ ρⱼ` (they are jointly Gaussian and uncorrelated). -/
lemma indepFun_coord_resid (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j : Fin p) :
    IndepFun (fun x : Fin p → ℝ => x j) (resid ν j) ν := by
  let L : (Fin p → ℝ) →L[ℝ] (Unit → ℝ) × (Fin p → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).prod (resid ν j)
  have hG : HasGaussianLaw (fun x : Fin p → ℝ => (fun _ : Unit => x j, fun k => resid ν j x k))
      ν := (IsGaussian.hasGaussianLaw_id (μ := ν)).map_fun L
  have h := hG.indepFun_of_covariance_eval (X := fun _ x => x j)
    (Y := fun k x => resid ν j x k) (fun _ k => by
      simp only [resid_apply]
      rw [covariance_fun_sub_right (memLp_coord ν j) (memLp_coord ν k)
        ((memLp_coord ν j).mul_const _), covariance_mul_const_right,
        covariance_self (measurable_pi_apply j).aemeasurable, hvar j, regCoef, covariance_comm]
      ring)
  exact h.comp (measurable_pi_apply ()) measurable_id

private lemma map_coord (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j : Fin p) :
    ν.map (fun x => x j) = gaussianReal (ν[fun x => x j]) 1 := by
  have hc : (fun x : Fin p → ℝ => x j)
      = ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j) := rfl
  have hv : Var[⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j); ν] = 1 :=
    hvar j
  rw [hc, IsGaussian.map_eq_gaussianReal, hv, Real.toNNReal_one]

private lemma measure_preimage_eq_lintegral (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j : Fin p)
    {T : Set (ℝ × (Fin p → ℝ))} (hT : MeasurableSet T) :
    ν ((fun x => (x j, resid ν j x)) ⁻¹' T)
      = ∫⁻ v, gaussianReal (ν[fun x => x j]) 1 ((fun r => (r, v)) ⁻¹' T)
          ∂(ν.map (resid ν j)) := by
  have hF : Measurable fun x : Fin p → ℝ => (x j, resid ν j x) :=
    (measurable_pi_apply j).prodMk (resid ν j).continuous.measurable
  rw [← Measure.map_apply hF hT,
    (indepFun_coord_resid ν hvar j).map_prod_eq_prod_map_map
      (measurable_pi_apply j).aemeasurable
      (resid ν j).continuous.measurable.aemeasurable, map_coord ν hvar j,
    Measure.prod_apply_symm hT]

/-! ### Nazarov's inequality for unit variances -/

/-- The contribution of the event "`j` is the first maximizer and `xⱼ ∈ (0, a]`" is controlled by
the tail masses of "`j` is the first maximizer and `xⱼ > r`", `0 < r ≤ a`. -/
private lemma measure_firstMax_Ioc_le (hvar : ∀ j, Var[fun x => x j; ν] = 1) (j : Fin p) {R a : ℝ}
    (hR : 0 ≤ R) :
    ν {x | IsFirstMax x j ∧ x j ∈ Ioc 0 a}
      ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * rexp (-R ^ 2 / 2)) * ENNReal.ofReal a
        + ENNReal.ofReal (R + 1) * ∫⁻ r in Ioc 0 a, ν {x | IsFirstMax x j ∧ r < x j} := by
  set S := firstMaxSet ν j with hSdef
  set γ := gaussianReal (ν[fun x => x j]) 1 with hγ
  set L := ν.map (resid ν j) with hL
  set φR := ENNReal.ofReal ((√(2 * π))⁻¹ * rexp (-R ^ 2 / 2)) with hφR
  set c := ENNReal.ofReal (R + 1) with hc
  have hS : MeasurableSet S := measurableSet_firstMaxSet ν j
  let G : (Fin p → ℝ) → ℝ → ℝ≥0∞ := fun v r => γ ((fun r' => (r', v)) ⁻¹' (S ∩ {q | r < q.1}))
  have hW : MeasurableSet {z : ((Fin p → ℝ) × ℝ) × ℝ | (z.2, z.1.1) ∈ S ∧ z.1.2 < z.2} :=
    (hS.preimage (f := fun z : ((Fin p → ℝ) × ℝ) × ℝ => (z.2, z.1.1))
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)
  have hGm : Measurable (Function.uncurry G) := measurable_measure_prodMk_left (ν := γ) hW
  have hTr : ∀ r, MeasurableSet (S ∩ {q : ℝ × (Fin p → ℝ) | r < q.1}) := fun r =>
    hS.inter (measurableSet_lt measurable_const measurable_fst)
  have hE : ∀ r, ν {x | IsFirstMax x j ∧ r < x j} = ∫⁻ v, G v r ∂L := fun r => by
    rw [setOf_isFirstMax_and ν j (fun s => r < s), measure_preimage_eq_lintegral ν hvar j (hTr r)]
  have hTa : MeasurableSet (S ∩ {q : ℝ × (Fin p → ℝ) | q.1 ∈ Ioc 0 a}) :=
    hS.inter (measurable_fst measurableSet_Ioc)
  rw [setOf_isFirstMax_and ν j (fun s => s ∈ Ioc 0 a),
    measure_preimage_eq_lintegral ν hvar j hTa]
  have hv : ∀ v, γ ((fun r => (r, v)) ⁻¹' (S ∩ {q | q.1 ∈ Ioc 0 a}))
      ≤ φR * ENNReal.ofReal a + c * ∫⁻ r in Ioc 0 a, G v r := by
    intro v
    have hB : MeasurableSet ((fun r => (r, v)) ⁻¹' S) := measurable_prodMk_right hS
    have hsec : (fun r => (r, v)) ⁻¹' (S ∩ {q | q.1 ∈ Ioc 0 a})
        = (fun r => (r, v)) ⁻¹' S ∩ Ioc 0 a := rfl
    rw [hsec, hγ, gaussianReal_apply _ one_ne_zero]
    calc ∫⁻ r in (fun r => (r, v)) ⁻¹' S ∩ Ioc 0 a, gaussianPDF (ν[fun x => x j]) 1 r
        ≤ ∫⁻ r in (fun r => (r, v)) ⁻¹' S ∩ Ioc 0 a, (φR + c * G v r) := by
          refine setLIntegral_mono' (hB.inter measurableSet_Ioc) fun r hr => ?_
          exact gaussianPDF_le_add hR fun r' hr' =>
            ⟨firstMaxSet_mono ν hvar j hr.1 (le_of_lt hr'), hr'⟩
      _ ≤ ∫⁻ r in Ioc 0 a, (φR + c * G v r) := lintegral_mono_set inter_subset_right
      _ = φR * ENNReal.ofReal a + c * ∫⁻ r in Ioc 0 a, G v r := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ∫⁻ v, (φR * ENNReal.ofReal a + c * ∫⁻ r in Ioc 0 a, G v r) ∂L := lintegral_mono hv
    _ = φR * ENNReal.ofReal a + c * ∫⁻ r in Ioc 0 a, ∫⁻ v, G v r ∂L := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hGm.aemeasurable]
    _ = _ := by simp_rw [hE]

private lemma measurableSet_forall_le (t : ℝ) : MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ t} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const

private lemma inv_sqrt_two_pi_le_one : (√(2 * π))⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √(2 * π) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  exact inv_le_one_of_one_le₀ h1

private lemma measurableSet_forall_le' (t : Fin p → ℝ) :
    MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ t j} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const

private lemma natCast_mul_gaussian_le :
    (p : ℝ) * ((√(2 * π))⁻¹ * rexp (-(√(2 * Real.log p)) ^ 2 / 2)) ≤ (√(2 * π))⁻¹ := by
  have hc0 : 0 ≤ (√(2 * π))⁻¹ := by positivity
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [hp]
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [Real.sq_sqrt (by have := Real.log_natCast_nonneg p; positivity),
      show -(2 * Real.log p) / 2 = -Real.log p by ring, Real.exp_neg, Real.exp_log hp']
    exact le_of_eq (by field_simp)

/-- **Nazarov's inequality, unit-variance form**: for a Gaussian measure `ν` on `ℝᵖ` (any mean,
any covariance, possibly degenerate) whose coordinates have unit variance, and `a ≥ 0`,
`ν(max_j xⱼ ∈ (0, a]) ≤ a (√(2 log p) + 1 + (2π)^{-1/2})`. -/
theorem measure_sdiff_le_unitVar (hvar : ∀ j, Var[fun x => x j; ν] = 1) {a : ℝ} (ha : 0 ≤ a) :
    ν ({x | ∀ j, x j ≤ a} \ {x | ∀ j, x j ≤ 0})
      ≤ ENNReal.ofReal (a * (√(2 * Real.log p) + 1 + (√(2 * π))⁻¹)) := by
  set R := √(2 * Real.log p) with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  set φR := ENNReal.ofReal ((√(2 * π))⁻¹ * rexp (-R ^ 2 / 2)) with hφR
  set c := ENNReal.ofReal (R + 1) with hc
  have hsub : {x : Fin p → ℝ | ∀ j, x j ≤ a} \ {x | ∀ j, x j ≤ 0}
      ⊆ ⋃ j, {x | IsFirstMax x j ∧ x j ∈ Ioc 0 a} := by
    rintro x ⟨hxa, hx0⟩
    obtain ⟨i, hi⟩ := not_forall.1 hx0
    obtain ⟨j, hj, hj0⟩ := exists_isFirstMax x (lt_of_not_ge hi)
    exact mem_iUnion.2 ⟨j, hj, hj0, hxa j⟩
  have hdisj : ∀ r, ∑ j, ν {x | IsFirstMax x j ∧ r < x j} ≤ 1 := fun r => by
    have := sum_measure_le_measure_univ (μ := ν) (s := Finset.univ)
      (t := fun j => {x | IsFirstMax x j ∧ r < x j}) (fun j _ => ?_)
      (fun j _ k _ hjk => ?_)
    · simpa using this
    · rw [setOf_isFirstMax_and ν j (fun s => r < s)]
      exact (((measurable_pi_apply j).prodMk (resid ν j).continuous.measurable)
        ((measurableSet_firstMaxSet ν j).inter
          (measurableSet_lt measurable_const measurable_fst))).nullMeasurableSet
    · exact Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hy => hjk (hx.1.unique hy.1))
  have hanti : ∀ j, Measurable fun r => ν {x : Fin p → ℝ | IsFirstMax x j ∧ r < x j} :=
    fun j => Antitone.measurable fun r r' hrr' =>
      measure_mono fun x hx => ⟨hx.1, lt_of_le_of_lt hrr' hx.2⟩
  have hpφ : (p : ℝ≥0∞) * φR ≤ ENNReal.ofReal (√(2 * π))⁻¹ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
    exact ENNReal.ofReal_le_ofReal natCast_mul_gaussian_le
  calc _ ≤ ν (⋃ j, {x | IsFirstMax x j ∧ x j ∈ Ioc 0 a}) := measure_mono hsub
    _ ≤ ∑ j, ν {x | IsFirstMax x j ∧ x j ∈ Ioc 0 a} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, (φR * ENNReal.ofReal a
          + c * ∫⁻ r in Ioc 0 a, ν {x | IsFirstMax x j ∧ r < x j}) :=
        Finset.sum_le_sum fun j _ => measure_firstMax_Ioc_le ν hvar j hR
    _ = p * φR * ENNReal.ofReal a
          + c * ∫⁻ r in Ioc 0 a, ∑ j, ν {x | IsFirstMax x j ∧ r < x j} := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum,
          lintegral_finsetSum' _ fun j _ => (hanti j).aemeasurable]
        ring
    _ ≤ ENNReal.ofReal (√(2 * π))⁻¹ * ENNReal.ofReal a + c * ∫⁻ _ in Ioc 0 a, 1 := by
        gcongr with r
        exact hdisj r
    _ = ENNReal.ofReal (a * (R + 1 + (√(2 * π))⁻¹)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul, hc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Nazarov's inequality, unit-variance form**, for probabilities. -/
theorem measureReal_sub_le_unitVar (hvar : ∀ j, Var[fun x => x j; ν] = 1) {a : ℝ}
    (ha : 0 ≤ a) :
    ν.real {x | ∀ j, x j ≤ a} - ν.real {x | ∀ j, x j ≤ 0}
      ≤ a * (√(2 * Real.log p) + 1 + (√(2 * π))⁻¹) := by
  have hsub : {x : Fin p → ℝ | ∀ j, x j ≤ 0} ⊆ {x | ∀ j, x j ≤ a} :=
    fun x hx j => (hx j).trans ha
  rw [← measureReal_sdiff hsub (measurableSet_forall_le 0), measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (measure_sdiff_le_unitVar ν hvar ha)

/-! ### Nazarov's inequality -/

/-- **Nazarov's inequality, sharper constant**: if `μ` is a Gaussian measure on `ℝᵖ` whose
coordinates have variance at least `b > 0`, then for every `y ∈ ℝᵖ` and `a ≥ 0`,
`μ{x ≤ y + a} − μ{x ≤ y} ≤ (a / √b) (√(2 log p) + 1 + (2π)^{-1/2})`. This is the constant the
proof gives; `measureReal_rect_sub_le` rounds `1 + (2π)^{-1/2}` up to `2`. -/
theorem measureReal_rect_sub_le_sharp (μ : Measure (Fin p → ℝ)) [IsGaussian μ] {b : ℝ}
    (hb : 0 < b) (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (y : Fin p → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | ∀ j, x j ≤ y j + a} - μ.real {x | ∀ j, x j ≤ y j}
      ≤ a / √b * (√(2 * Real.log p) + 1 + (√(2 * π))⁻¹) := by
  set σ : Fin p → ℝ := fun j => √(Var[fun x => x j; μ]) with hσ
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hσb : ∀ j, √b ≤ σ j := fun j => Real.sqrt_le_sqrt (hvar j)
  have hσpos : ∀ j, 0 < σ j := fun j => hsb.trans_le (hσb j)
  let D : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := ContinuousLinearMap.pi fun j =>
    (σ j)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j
  set T : (Fin p → ℝ) → (Fin p → ℝ) := fun x j => (x j - y j) / σ j with hT
  have hsubm : Measurable fun x : Fin p → ℝ => x - y := by fun_prop
  have hTD : T = D ∘ fun x => x - y := by
    ext x j
    simp [D, T, div_eq_inv_mul]
  have hTm : Measurable T := by
    rw [hTD]; exact D.continuous.measurable.comp hsubm
  have hν : μ.map T = (μ.map fun x => x - y).map D := by
    rw [Measure.map_map D.continuous.measurable hsubm, ← hTD]
  have : IsGaussian (μ.map T) := by rw [hν]; infer_instance
  have hvarν : ∀ j, Var[fun x => x j; μ.map T] = 1 := fun j => by
    rw [variance_map (measurable_pi_apply j).aemeasurable hTm.aemeasurable]
    change Var[fun x => (x j - y j) / σ j; μ] = 1
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, variance_sub_const (measurable_pi_apply j).aestronglyMeasurable]
    have h2 : σ j ^ 2 = Var[fun x => x j; μ] := Real.sq_sqrt (hb.le.trans (hvar j))
    rw [inv_pow, ← h2]
    exact mul_inv_cancel₀ (pow_ne_zero 2 (hσpos j).ne')
  have key := measureReal_sub_le_unitVar (μ.map T) hvarν (a := a / √b) (by positivity)
  rw [map_measureReal_apply hTm (measurableSet_forall_le _),
    map_measureReal_apply hTm (measurableSet_forall_le _)] at key
  have h1 : μ.real {x | ∀ j, x j ≤ y j + a}
      ≤ μ.real (T ⁻¹' {x | ∀ j, x j ≤ a / √b}) := by
    refine measureReal_mono fun x hx j => ?_
    have hxj : x j - y j ≤ a := by linarith [hx j]
    change (x j - y j) / σ j ≤ a / √b
    rw [div_le_div_iff₀ (hσpos j) hsb]
    nlinarith [hσb j]
  have h2 : T ⁻¹' {x | ∀ j, x j ≤ 0} = {x | ∀ j, x j ≤ y j} := by
    ext x
    refine forall_congr' fun j => ?_
    change (x j - y j) / σ j ≤ 0 ↔ x j ≤ y j
    rw [div_le_iff₀ (hσpos j), zero_mul, sub_nonpos]
  rw [h2] at key
  linarith

/-- **Nazarov's inequality** with an explicit constant ([CCK17], Lemma A.1, pp. 2323–2324;
[SupremumCoupling], Proposition 1, p. 433; [CCK17b]): if `μ` is a Gaussian measure on `ℝᵖ` whose
coordinates have variance at least `b > 0`, then for every `y ∈ ℝᵖ` and `a ≥ 0`,
`μ{x ≤ y + a} − μ{x ≤ y} ≤ (a / √b) (√(2 log p) + 2)`.
No centering and no non-degeneracy of the covariance are assumed; the statement holds for every
`p` (for `p = 0` the left side is `0`). -/
theorem measureReal_rect_sub_le (μ : Measure (Fin p → ℝ)) [IsGaussian μ] {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ Var[fun x => x j; μ]) (y : Fin p → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {x | ∀ j, x j ≤ y j + a} - μ.real {x | ∀ j, x j ≤ y j}
      ≤ a / √b * (√(2 * Real.log p) + 2) := by
  refine (measureReal_rect_sub_le_sharp μ hb hvar y ha).trans ?_
  have := inv_sqrt_two_pi_le_one
  have : 0 ≤ a / √b := by positivity
  nlinarith

section RandomVector

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Fin p → ℝ}

/-- **Nazarov's inequality for a random vector, sharper constant**: if `Y` has a Gaussian law
under `P` and `Var Yⱼ ≥ b > 0` for all `j`, then for `y ∈ ℝᵖ` and `a ≥ 0`,
`P(Y ≤ y + a) − P(Y ≤ y) ≤ (a / √b) (√(2 log p) + 1 + (2π)^{-1/2})`. -/
theorem hasGaussianLaw_rect_sub_le_sharp (hY : HasGaussianLaw Y P) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ Var[fun ω => Y ω j; P]) (y : Fin p → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∀ j, Y ω j ≤ y j + a} - P.real {ω | ∀ j, Y ω j ≤ y j}
      ≤ a / √b * (√(2 * Real.log p) + 1 + (√(2 * π))⁻¹) := by
  have := hY.isGaussian_map
  have hv : ∀ j, b ≤ Var[fun x => x j; P.map Y] := fun j => by
    rw [variance_map (measurable_pi_apply j).aemeasurable hY.aemeasurable]
    exact hvar j
  have h := measureReal_rect_sub_le_sharp (P.map Y) hb hv y ha
  rwa [map_measureReal_apply_of_aemeasurable hY.aemeasurable
      (measurableSet_forall_le' fun j => y j + a),
    map_measureReal_apply_of_aemeasurable hY.aemeasurable (measurableSet_forall_le' y)] at h

/-- **Nazarov's inequality for a random vector** ([CCK17], Lemma A.1, pp. 2323–2324;
[SupremumCoupling], Proposition 1, p. 433): if `Y` has a Gaussian law under `P` and `Var Yⱼ ≥ b > 0`
for all `j`, then `P(Y ≤ y + a) − P(Y ≤ y) ≤ (a / √b) (√(2 log p) + 2)` for `y ∈ ℝᵖ` and `a ≥ 0`. -/
theorem hasGaussianLaw_rect_sub_le (hY : HasGaussianLaw Y P) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ Var[fun ω => Y ω j; P]) (y : Fin p → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | ∀ j, Y ω j ≤ y j + a} - P.real {ω | ∀ j, Y ω j ≤ y j}
      ≤ a / √b * (√(2 * Real.log p) + 2) := by
  refine (hasGaussianLaw_rect_sub_le_sharp hY hb hvar y ha).trans ?_
  have := inv_sqrt_two_pi_le_one
  have : 0 ≤ a / √b := by positivity
  nlinarith

end RandomVector

end Nazarov
end EmpiricalProcess
