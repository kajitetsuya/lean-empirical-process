/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTKeyLemma
import EmpiricalProcess.GaussianApproximation.CLTGaussian

/-!
# The `n^{-1/6}` high-dimensional CLT of [CCK17]: Lemma 5.1, Corollary 5.1, Theorem 2.1

Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: notation, §1.1, p. 2312; `Lₙ`, `Mₙ(φ)` and (5),
p. 2312; Theorem 2.1, (6)–(7), p. 2313; `ϱₙ`, Lemma 5.1, p. 2322; `ϱₙ'`, Corollary 5.1 and
Lemma A.1 (Nazarov), p. 2323; proof of Lemma 5.1: `F_β`, (21), `g`, `m`, p. 2325; (22)–(25), the
Slepian interpolant `Z(t)`, (26), (27), p. 2326; `Ż(t)`, `I`, `II`, `III`, `χᵢ`, `III₁`, `III₂`,
p. 2327; (28), (29), (30), pp. 2328–2329; (31) and Step 2, pp. 2329–2331; proof of Corollary 5.1,
p. 2331; proof of Theorem 2.1, pp. 2331–2332. This file builds on
`EmpiricalProcess.GaussianApproximation.CLTKeyLemma` (Lemma B.1, (22)–(24), the leave-one-out Taylor
step, `le_rate_of_selfBound`).

## Main results

1. **Interpolation identity** ([CCK17], (27)): `integral_sub_eq_integral_slepianDeriv`,
   `E F(A) − E F(B) = ∫₀^{π/2} E[∑ⱼ ∂ⱼF(Z(θ)) Żⱼ(θ)] dθ` with `Z(θ) = sin θ A + cos θ B`.
2. **Localized leave-one-out step** ([CCK17], `I = II = 0`, (28)–(31)):
   `abs_integral_D1_mul_le_loc` (one summand, with a stable majorant `G`, localization sets
   `S₁ ⊆ S₂` and truncation `s ≤ r`), `abs_integral_slepianDeriv_le` (sum over `i`),
   `abs_integral_sum_sub_le_loc` (integration along the path: Step 1 in abstract form).
3. **The smoothed indicator** ([CCK17], (22)–(25), (29)): `compSoftMax_D3_eq_zero`,
   `mem_rectShell_of_D3_ne_zero` (localization to the shell `rectShell`, the event `h(·, t) = 1`),
   `abs_stepD3_le_indicator`, `indicator_stepMaj_le`, and Step 1 for `m = g ∘ F_β`:
   `abs_integral_step_sum_sub_le`.
4. **Lemma 5.1** ([CCK17], p. 2322): `abs_rect_interp_sub_le` (explicit constants, any
   `β, e > 0`, `0 < r ≤ β⁻¹`), and `rhoInterp_le_of_phi`: for every `φ > 0`,
   `ϱₙ ≤ K (φ² log² p/√n (φ L ϱₙ + L √(log p) + φ Mₙ(φ)) + √(log p)/φ)` with
   `K = keyConst A` explicit.
5. **Corollary 5.1** ([CCK17], p. 2323): `rhoRect_le_of_phi`, for `ϱₙ' = rhoRect P X Y` (closed
   rectangles with finite endpoints), with `Mₙ(2φ)` and the constant `8K`, via the
   augmentation `x ↦ (x, −x)` (`rhoRect_eq_rhoInterp_augVec`).
6. **Theorem 2.1** ([CCK17], p. 2313), `≤ 5 K² ((L² ℓ⁷/n)^{1/6} + Mₙ(φₙ)/L)`,
   `φₙ = K⁻¹ (L² ℓ⁴/n)^{-1/6}`, in all cases with `ℓ = log p`:
   `rhoInterp_le_rate` (`K = keyConst A`; for `ϱₙ`, which contains all orthants `{w ≤ y}`) and
   `rhoRect_le_rate`, `abs_rect_sub_le_rate` (`K = 8 keyConst A`; rectangles). The
   anti-concentration modulus is `A √(log p)` for orthants and `A √(log 2p)` for rectangles.
7. **Discharging `hac` and `hlaw` in the Gaussian case**: `hac_of_hasGaussianLaw` (Nazarov's
   inequality, [CCK17], Lemma A.1), `hacRect_of_hasGaussianLaw` (the same for `(S^Y, −S^Y)`),
   `hlaw_of_hasGaussianLaw` (Gaussian stability via characteristic functions:
   `γ S^Y + δ S^W =ᵈ √(γ² + δ²) S^Y` for independent centered Gaussian `S^Y =ᵈ S^W`, jointly with
   an independent `S^X`), and `hlaw_of_iIndepFun` (the same from the summand-level assumptions of
   [CCK17]: all `3n` vectors independent, `Yᵢ` centered Gaussian, `Wᵢ =ᵈ Yᵢ`).

## Deviations and conventions (the library's own)

* **Angular interpolation.** `Z(θ) = sin θ ∑ aᵢ + cos θ ∑ bᵢ`, `θ ∈ [0, π/2]`, replaces
  [CCK17]'s `Z(t) = √t (…) + √(1 − t) W`; the substitution `t = sin² θ` turns
  `Ż(t) dt` into `(cos θ A − sin θ W) dθ`, so the `t^{-1/2}`, `(1 − t)^{-1/2}` singularities and
  the weight `ω(t)` disappear and the path length `π/2` replaces `∫₀¹ ω(t) dt`. The integral
  identity is proved pointwise by the fundamental theorem of calculus and Fubini; no
  differentiation under the integral sign is needed.
* **Truncation.** The truncation event is `‖aᵢ‖ + ‖bᵢ‖ ≤ r` for the scaled summands; with
  `r = 3/(4β)` the resulting tail threshold is `√n/(4β)`, [CCK17]'s. The products
  `P(χᵢ = 0) E[…]` are bounded by `P(s > r) E s³ ≤ 2 E[s³; s > r]` instead of Lemma B.1.
* **Localization.** For the shift `c` of the smooth step, `h(·, 1)`, `h(·, 2)` are the shells
  `(−c − β⁻¹ log p − 2r, −c + e + r]` and `(−c − β⁻¹ log p − 3r, −c + e + 2r]`.
* **Moments.** `L` bounds `n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³ + E|Wᵢⱼ|³)` for every `j` (in [CCK17], `Lₙ`
  involves `X` only and `E|Yᵢⱼ|³ ≲ E|Xᵢⱼ|³` is used for Gaussian `Y`); the tail functional
  `tailSum` includes the `W`-term (equal to the `Y`-term when `W` is a copy of `Y`).
* **Hypotheses on `Y` and `W`.** `Y`, `W` need not be Gaussian. The proof uses only: the triples
  `(Xᵢ, Yᵢ, Wᵢ)` independent across `i`; centring; vanishing cross moments; equal second moments;
  `hlaw` (`α S^X + γ S^Y + δ S^W =ᵈ α S^X + √(γ² + δ²) S^Y`), and linear anti-concentration
  `hac` of `S^Y`. Both are derived in the Gaussian case (item 7). The existence of the copy `W`
  on the same probability space is assumed ([CCK17]: "we may assume").
* **Constants.** `e⁶`, `e¹²`, `π/2`, `keyConst A = 100 e¹² (c₃ + 6c₂ + 6c₁ + 1)(A + 1)`, the
  factor `8` of Corollary 5.1 and `5K²` are the library's own; [CCK17] gives constants
  depending only on `b`.
* **Rectangles** have finite endpoints; [CCK17] allows infinite ones. The extension to
  endpoints in `[−∞, ∞]` is in `EmpiricalProcess.GaussianApproximation.RectExtended`
  (`abs_rect_sub_le_rate_extRect`).
* `φ > 0` suffices in `rhoInterp_le_of_phi` ([CCK17]: `φ ≥ 1`).

## Continued in

* `EmpiricalProcess.GaussianApproximation.CLTRateApplications`: the bound `E|Yᵢⱼ|³ ≲ E|Xᵢⱼ|³` for
  Gaussian `Yᵢ`, the discharge of all structural hypotheses for Gaussian copies `Y`, `W` (so
  that the bound involves only `Lₙ` of `X` and `M_{n,X} + 2 M_{n,Y}`), and a concrete witness
  (Rademacher `X`, Gaussian `Y`, `W`): `rhoRect_le_rate_gaussCopy`,
  `abs_rect_sub_le_rate_gaussCopy`, `rhoInterp_le_rate_gaussCopy`, `radGaussCopy_rect_rate`.
* `EmpiricalProcess.GaussianApproximation.CLTRectangles`: Proposition 2.1 (cases (E.1) and (E.2),
  the latter for `q ≥ 3`) and Lemma C.1 of [CCK17]: `abs_rect_sub_le_of_expMoment`,
  `abs_rect_sub_le_of_polyMoment`, `setIntegral_pow_three_le_of_exp_tail`.

## Not formalized

* Proposition 2.1, case (E.2), for `2 < q < 3` here; it is proved in
  `EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated`.

Rectangles with infinite endpoints are covered in
`EmpiricalProcess.GaussianApproximation.RectExtended` (`abs_rect_sub_le_rate_extRect`).
-/

namespace EmpiricalProcess
namespace HighDimCLTRate

open MeasureTheory ProbabilityTheory Real Set GaussianApprox GaussianComparison HighDimCLT
  HighDimCLTKeyLemma GaussianComparisonMax
open scoped ENNReal NNReal Topology

/-! ### The Slepian interpolant in angular form -/

section Interpolation

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}

/-- The angular Slepian path `θ ↦ sin θ • a + cos θ • b` has derivative `cos θ • a − sin θ • b`. -/
lemma hasDerivAt_slepian (a b : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => sin t • a + cos t • b) (cos θ • a - sin θ • b) θ := by
  have := ((hasDerivAt_sin θ).smul_const a).add ((hasDerivAt_cos θ).smul_const b)
  convert this using 1
  rw [neg_smul, sub_eq_add_neg]

lemma hasDerivAt_comp_slepian (h : ThirdDerivBdd F) (a b : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => F (sin t • a + cos t • b))
      (∑ i, h.D1 i (sin θ • a + cos θ • b) * (cos θ * a i - sin θ * b i)) θ := by
  have := (h.hasFDerivAt (sin θ • a + cos θ • b)).comp_hasDerivAt θ (hasDerivAt_slepian a b θ)
  exact this.congr_deriv (by rw [sum_smul_prj_apply]; simp)

/-- The integrand `∑ᵢ ∂ᵢF(Z(θ)) Żᵢ(θ)` of the interpolation identity, with
`Z(θ) = sin θ • a + cos θ • b`. -/
noncomputable def slepianDeriv (h : ThirdDerivBdd F) (a b : ι → ℝ) (θ : ℝ) : ℝ :=
  ∑ i, h.D1 i (sin θ • a + cos θ • b) * (cos θ * a i - sin θ * b i)

lemma continuous_slepianDeriv (h : ThirdDerivBdd F) (a b : ι → ℝ) :
    Continuous (slepianDeriv h a b) := by
  unfold slepianDeriv
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((h.continuous_D1 i).comp (by fun_prop)).mul (by fun_prop)

lemma abs_slepianDeriv_le (h : ThirdDerivBdd F) (a b : ι → ℝ) (θ : ℝ) :
    |slepianDeriv h a b θ| ≤ Fintype.card ι * h.C1 * (‖a‖ + ‖b‖) := by
  unfold slepianDeriv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hC1 : ∀ i, |h.D1 i (sin θ • a + cos θ • b) * (cos θ * a i - sin θ * b i)|
      ≤ h.C1 * (‖a‖ + ‖b‖) := by
    intro i
    rw [abs_mul]
    refine mul_le_mul (h.abs_D1_le _ _) ?_ (abs_nonneg _)
      ((abs_nonneg _).trans (h.abs_D1_le i 0))
    calc |cos θ * a i - sin θ * b i| ≤ |cos θ| * |a i| + |sin θ| * |b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * ‖a‖ + 1 * ‖b‖ := by
          gcongr
          · exact abs_cos_le_one θ
          · exact abs_coord_le_norm a i
          · exact abs_sin_le_one θ
          · exact abs_coord_le_norm b i
      _ = ‖a‖ + ‖b‖ := by ring
  refine (Finset.sum_le_sum fun i _ => hC1 i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Pointwise interpolation identity**: `F(a) − F(b) = ∫₀^{π/2} ∑ᵢ ∂ᵢF(Z(θ)) Żᵢ(θ) dθ` for
`Z(θ) = sin θ • a + cos θ • b`. -/
lemma sub_eq_integral_slepianDeriv (h : ThirdDerivBdd F) (a b : ι → ℝ) :
    F a - F b = ∫ θ in (0 : ℝ)..(π / 2), slepianDeriv h a b θ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (sin t • a + cos t • b))
    (f' := slepianDeriv h a b) (fun θ _ => hasDerivAt_comp_slepian h a b θ)
    ((continuous_slepianDeriv h a b).intervalIntegrable _ _)]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Interpolation identity** ([CCK17], (27), p. 2326, in angular form). For random vectors
`A, B` with integrable norms,
`E F(A) − E F(B) = ∫₀^{π/2} E[∑ᵢ ∂ᵢF(Z(θ)) Żᵢ(θ)] dθ`, `Z(θ) = sin θ • A + cos θ • B`,
`Ż(θ) = cos θ • A − sin θ • B`. [CCK17] uses `Z(t) = √t A + √(1 − t) B`, `t ∈ [0, 1]`, whose
derivative has the integrable singularities `t^{-1/2}`, `(1 − t)^{-1/2}`; the substitution
`t = sin² θ` removes them (`Ż(t) dt = Ż(θ) dθ`), so no improper integral is needed. -/
theorem integral_sub_eq_integral_slepianDeriv (h : ThirdDerivBdd F) {A B : Ω → ι → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hA1 : Integrable (fun ω => ‖A ω‖) P)
    (hB1 : Integrable (fun ω => ‖B ω‖) P) :
    ∫ ω, F (A ω) ∂P - ∫ ω, F (B ω) ∂P
      = ∫ θ in (0 : ℝ)..(π / 2), ∫ ω, slepianDeriv h (A ω) (B ω) θ ∂P := by
  have hFi : ∀ {C : Ω → ι → ℝ}, Measurable C → Integrable (fun ω => F (C ω)) P :=
    fun hC => Integrable.of_bound (h.continuous.measurable.comp hC).aestronglyMeasurable h.C0
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_le _)
  rw [← integral_sub (hFi hA) (hFi hB)]
  simp_rw [sub_eq_integral_slepianDeriv h]
  rw [intervalIntegral_integral_swap]
  -- integrability on the product
  have hm : Measurable (Function.uncurry fun θ ω => slepianDeriv h (A ω) (B ω) θ) := by
    unfold slepianDeriv
    refine Finset.measurable_sum _ fun i _ => ?_
    refine ((h.continuous_D1 i).measurable.comp ?_).mul ?_
    · exact (measurable_sin.comp measurable_fst).smul (hA.comp measurable_snd) |>.add
        ((measurable_cos.comp measurable_fst).smul (hB.comp measurable_snd))
    · exact ((measurable_cos.comp measurable_fst).mul
        ((measurable_pi_apply i).comp (hA.comp measurable_snd))).sub
        ((measurable_sin.comp measurable_fst).mul
          ((measurable_pi_apply i).comp (hB.comp measurable_snd)))
  have hbd : Integrable (fun z : ℝ × Ω => Fintype.card ι * h.C1 * (‖A z.2‖ + ‖B z.2‖))
      ((volume.restrict (Set.uIoc 0 (π / 2))).prod P) := by
    have : Integrable (fun ω => Fintype.card ι * h.C1 * (‖A ω‖ + ‖B ω‖)) P :=
      (hA1.add hB1).const_mul _
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (π / 2))) := by
      rw [Set.uIoc_of_le (by positivity)]; infer_instance
    exact this.comp_snd (volume.restrict (Set.uIoc 0 (π / 2)))
  exact hbd.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact abs_slepianDeriv_le h _ _ _)

end Interpolation

/-! ### The leave-one-out step with localization and truncation -/

section LeaveOneOutLoc

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(s > r) E s³ ≤ 2 E[s³; s > r]` for `s ≥ 0` and `r ≥ 0` (Markov's inequality on the
event `s > r` and `E[s³; s ≤ r] ≤ r³`). This replaces the use of [CCK17], Lemma B.1,
(18)–(19), in the bound on `III₁`, p. 2329. -/
lemma measureReal_mul_integral_pow_three_le {s : Ω → ℝ} (hs : Measurable s)
    (hs0 : ∀ ω, 0 ≤ s ω) (hs3 : Integrable (fun ω => s ω ^ 3) P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < s ω} * ∫ ω, s ω ^ 3 ∂P ≤ 2 * ∫ ω in {ω | r < s ω}, s ω ^ 3 ∂P := by
  set A := {ω | r < s ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hs
  have hsplit := integral_add_compl hA hs3
  have h1 : ∫ ω in Aᶜ, s ω ^ 3 ∂P ≤ r ^ 3 := by
    calc ∫ ω in Aᶜ, s ω ^ 3 ∂P ≤ ∫ ω in Aᶜ, r ^ 3 ∂P :=
          setIntegral_mono_on hs3.integrableOn (integrable_const _).integrableOn hA.compl
            (fun ω hω => pow_le_pow_left₀ (hs0 ω) (not_lt.1 hω) 3)
      _ = P.real Aᶜ * r ^ 3 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * r ^ 3 := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = r ^ 3 := one_mul _
  have h2 : P.real A * r ^ 3 ≤ ∫ ω in A, s ω ^ 3 ∂P := by
    calc P.real A * r ^ 3 = ∫ ω in A, r ^ 3 ∂P := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hs3.integrableOn hA
            (fun ω hω => pow_le_pow_left₀ hr (le_of_lt hω) 3)
  have h3 : 0 ≤ ∫ ω in A, s ω ^ 3 ∂P := setIntegral_nonneg hA fun ω _ => pow_nonneg (hs0 ω) 3
  have h4 : P.real A ≤ 1 := measureReal_le_one
  have h5 : 0 ≤ P.real A := measureReal_nonneg
  rw [← hsplit]
  nlinarith [mul_le_mul_of_nonneg_left h1 h5]

/-- The first two Taylor terms of `E ∑ᵢ ∂ᵢF(W + U) Vᵢ` vanish when `W` is independent of
`(U, V)`, `E V = 0` and `E[V Uᵀ] = 0` ([CCK17], `I = II = 0`, p. 2327). -/
lemma integral_D1_mul_eq_integral_remainder (h : ThirdDerivBdd F) {W U V : Ω → ι → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hV : Measurable V)
    (hind : IndepFun W (fun ω => (U ω, V ω)) P)
    (hU3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (hV3 : Integrable (fun ω => ‖V ω‖ ^ 3) P)
    (hV1 : ∀ i, ∫ ω, V ω i ∂P = 0) (hUV : ∀ i j, ∫ ω, U ω j * V ω i ∂P = 0) :
    ∫ ω, ∑ i, h.D1 i (W ω + U ω) * V ω i ∂P
      = ∫ ω, (∑ i, h.D1 i (W ω + U ω) * V ω i - ∑ i, h.D1 i (W ω) * V ω i
          - ∑ i, ∑ j, h.D2 i j (W ω) * U ω j * V ω i) ∂P := by
  have hUVm : Measurable fun ω => (U ω, V ω) := hU.prodMk hV
  have hLi : Integrable (fun ω => ∑ i, h.D1 i (W ω + U ω) * V ω i) P :=
    integrable_finsetSum _ fun i _ => h.integrable_D1_mul (hW.add hU) hV hV3 i
  have hT1i : ∀ i, Integrable (fun ω => h.D1 i (W ω) * V ω i) P := fun i =>
    h.integrable_D1_mul hW hV hV3 i
  have hT2i : ∀ i j, Integrable (fun ω => h.D2 i j (W ω) * U ω j * V ω i) P := fun i j => by
    have := (integrable_coord_mul_coord hU hV hU3 hV3 i j).bdd_mul
      ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.abs_D2_le i j (W ω))
    simpa only [mul_assoc, Function.comp_apply] using this
  have hT1s : Integrable (fun ω => ∑ i, h.D1 i (W ω) * V ω i) P :=
    integrable_finsetSum _ fun i _ => hT1i i
  have hT2s : Integrable (fun ω => ∑ i, ∑ j, h.D2 i j (W ω) * U ω j * V ω i) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT2i i j
  have z1 : ∀ i, ∫ ω, h.D1 i (W ω) * V ω i ∂P = 0 := by
    intro i
    have hi : IndepFun (fun ω => h.D1 i (W ω)) (fun ω => V ω i) P :=
      hind.comp (h.continuous_D1 i).measurable ((measurable_pi_apply i).comp measurable_snd)
    rw [hi.integral_fun_mul_eq_mul_integral
      ((h.continuous_D1 i).measurable.comp hW).aestronglyMeasurable
      ((measurable_pi_apply i).comp hV).aestronglyMeasurable, hV1 i, mul_zero]
  have z2 : ∀ i j, ∫ ω, h.D2 i j (W ω) * U ω j * V ω i ∂P = 0 := by
    intro i j
    have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) => q.1 j * q.2 i := by fun_prop
    have hi : IndepFun (fun ω => h.D2 i j (W ω)) (fun ω => U ω j * V ω i) P :=
      hind.comp (h.continuous_D2 i j).measurable hm
    simp only [mul_assoc]
    rw [hi.integral_fun_mul_eq_mul_integral
      ((h.continuous_D2 i j).measurable.comp hW).aestronglyMeasurable
      (hm.comp hUVm).aestronglyMeasurable, hUV i j, mul_zero]
  have hLT : Integrable (fun ω => ∑ i, h.D1 i (W ω + U ω) * V ω i
      - ∑ i, h.D1 i (W ω) * V ω i) P := hLi.sub hT1s
  rw [integral_sub hLT hT2s, integral_sub hLi hT1s,
    integral_finsetSum _ fun i _ => hT1i i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hT2i i j]
  simp only [z1, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_zero fun i _ => by
    rw [integral_finsetSum _ fun j _ => hT2i i j]; exact Finset.sum_eq_zero fun j _ => z2 i j,
    sub_zero]

/-- **Leave-one-out step with localization and truncation** ([CCK17], proof of Lemma 5.1,
Step 1, pp. 2327–2330: the terms `I = II = 0`, `III₂` as in (28) and `III₁` as in (29)–(31)).
Let `W` be independent of `(U, V, s)`, where `s ≥ ‖U‖, ‖V‖` has a finite third moment,
`E V = 0` and `E[Uⱼ Vᵢ] = 0`. Let `G ≥ 0` be a measurable majorant with
`∑ᵢⱼₖ Gᵢⱼₖ ≤ CG`, and `S₁, S₂` measurable sets such that, for `‖u‖ ≤ r` and `τ ∈ [0, 1]`,
* (localization, (22) and (24)) `|∂ₖ∂ⱼ∂ᵢF(w + τu)| ≤ 1_{S₁}(w) Gᵢⱼₖ(w)`, and
* (stability (24) and the passage from `h(·, 1)` to `h(·, 2)`)
  `1_{S₁}(w) Gᵢⱼₖ(w) ≤ κ 1_{S₂}(w + u) Gᵢⱼₖ(w + u)`.
Then
`|E ∑ᵢ ∂ᵢF(W + U) Vᵢ| ≤ (κ/2) ∑ᵢⱼₖ E[1_{S₂}(W + U) Gᵢⱼₖ(W + U)] E|Vᵢ Uⱼ Uₖ|
  + (CG + C3/2) E[s³; s > r]`.
In [CCK17], `W = Z⁽ⁱ⁾`, `U = Zᵢ`, `V = Żᵢ`, `S₁, S₂` are the events `h(·, 1) = 1`,
`h(·, 2) = 1` of (25), and the truncation `χᵢ` is the event `s ≤ r`. -/
theorem abs_integral_D1_mul_le_loc (h : ThirdDerivBdd F) {W U V : Ω → ι → ℝ} {s : Ω → ℝ}
    (hW : Measurable W) (hU : Measurable U) (hV : Measurable V) (hs : Measurable s)
    (hind : IndepFun W (fun ω => (U ω, V ω, s ω)) P)
    (hUs : ∀ ω, ‖U ω‖ ≤ s ω) (hVs : ∀ ω, ‖V ω‖ ≤ s ω)
    (hs3 : Integrable (fun ω => s ω ^ 3) P)
    (hV1 : ∀ i, ∫ ω, V ω i ∂P = 0) (hUV : ∀ i j, ∫ ω, U ω j * V ω i ∂P = 0)
    {r : ℝ} (hr : 0 ≤ r) {G : (ι → ℝ) → ι → ι → ι → ℝ}
    (hGm : ∀ i j k, Measurable fun w => G w i j k) (hG0 : ∀ w i j k, 0 ≤ G w i j k)
    {CG : ℝ} (hGs : ∀ w, ∑ i, ∑ j, ∑ k, G w i j k ≤ CG)
    {S₁ S₂ : Set (ι → ℝ)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hloc : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |h.D3 i j k (w + τ • u)| ≤ S₁.indicator (fun w => G w i j k) w)
    (hstab : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ i j k,
      S₁.indicator (fun w => G w i j k) w ≤ κ * S₂.indicator (fun w => G w i j k) (w + u)) :
    |∫ ω, ∑ i, h.D1 i (W ω + U ω) * V ω i ∂P|
      ≤ κ / 2 * ∑ i, ∑ j, ∑ k, (∫ ω, S₂.indicator (fun w => G w i j k) (W ω + U ω) ∂P)
          * ∫ ω, |V ω i| * |U ω j| * |U ω k| ∂P
        + (CG + h.C3 / 2) * ∫ ω in {ω | r < s ω}, s ω ^ 3 ∂P := by
  classical
  have hs0 : ∀ ω, 0 ≤ s ω := fun ω => (norm_nonneg _).trans (hUs ω)
  have hpow : ∀ {X : Ω → ι → ℝ}, Measurable X → (∀ ω, ‖X ω‖ ≤ s ω) →
      Integrable (fun ω => ‖X ω‖ ^ 3) P := fun hX hXs =>
    hs3.mono' (hX.norm.pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hXs ω) 3)
  have hU3 := hpow hU hUs
  have hV3 := hpow hV hVs
  have hCG : 0 ≤ CG := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => hG0 0 i j k).trans (hGs 0)
  have hGle : ∀ w i j k, G w i j k ≤ CG := fun w i j k => by
    refine le_trans ?_ (hGs w)
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => hG0 w i j k) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ =>
      hG0 w i j k) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => G w i j k) (fun k _ => hG0 w i j k)
      (Finset.mem_univ k)
  have hC3 : 0 ≤ h.C3 := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => abs_nonneg (h.D3 i j k 0)).trans (h.sum_abs_D3_le 0)
  -- the localized majorants
  set g₁ : ι → ι → ι → (ι → ℝ) → ℝ := fun i j k => S₁.indicator (fun w => G w i j k)
    with hg₁_def
  set g₂ : ι → ι → ι → (ι → ℝ) → ℝ := fun i j k => S₂.indicator (fun w => G w i j k)
    with hg₂_def
  have hg₁m : ∀ i j k, Measurable (g₁ i j k) := fun i j k => (hGm i j k).indicator hS₁
  have hg₂m : ∀ i j k, Measurable (g₂ i j k) := fun i j k => (hGm i j k).indicator hS₂
  have hg₁0 : ∀ i j k w, 0 ≤ g₁ i j k w := fun i j k w =>
    Set.indicator_nonneg (fun w _ => hG0 w i j k) w
  have hg₂0 : ∀ i j k w, 0 ≤ g₂ i j k w := fun i j k w =>
    Set.indicator_nonneg (fun w _ => hG0 w i j k) w
  have hg₁le : ∀ i j k w, g₁ i j k w ≤ G w i j k := fun i j k w =>
    Set.indicator_le_self' (fun w _ => hG0 w i j k) w
  have hg₂le : ∀ i j k w, g₂ i j k w ≤ G w i j k := fun i j k w =>
    Set.indicator_le_self' (fun w _ => hG0 w i j k) w
  -- the third-moment products
  set m3 : ι → ι → ι → Ω → ℝ := fun i j k ω => |V ω i| * |U ω j| * |U ω k| with hm3_def
  have hm3m : ∀ i j k, Measurable (m3 i j k) := fun i j k => by
    simp only [m3]; fun_prop
  have hm3le : ∀ i j k ω, m3 i j k ω ≤ s ω ^ 3 := fun i j k ω => by
    refine (abs_mul_abs_mul_abs_le (U ω) (V ω) i j k).trans ?_
    calc ‖V ω‖ * ‖U ω‖ ^ 2 ≤ s ω * s ω ^ 2 :=
          mul_le_mul (hVs ω) (pow_le_pow_left₀ (norm_nonneg _) (hUs ω) 2) (by positivity)
            (hs0 ω)
      _ = s ω ^ 3 := by ring
  have hm30 : ∀ i j k ω, 0 ≤ m3 i j k ω := fun i j k ω => by positivity
  have hm3i : ∀ i j k, Integrable (m3 i j k) P := fun i j k =>
    hs3.mono' (hm3m i j k).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm30 i j k ω)]; exact hm3le i j k ω)
  -- the tail
  set A : Set Ω := {ω | r < s ω} with hA_def
  have hA : MeasurableSet A := measurableSet_lt measurable_const hs
  set tail : Ω → ℝ := A.indicator fun ω => s ω ^ 3 with htail_def
  have htaili : Integrable tail P := hs3.indicator hA
  have hint_tail : ∫ ω, tail ω ∂P = ∫ ω in A, s ω ^ 3 ∂P := integral_indicator hA
  -- the bound function
  have hprodi : ∀ i j k, Integrable (fun ω => g₁ i j k (W ω) * m3 i j k ω) P := fun i j k =>
    (hm3i i j k).bdd_mul ((hg₁m i j k).comp hW).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg₁0 _ _ _ _)]
        exact (hg₁le _ _ _ _).trans (hGle _ _ _ _))
  have hSi : Integrable (fun ω => ∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hprodi i j k
  set Q : Ω → ℝ := fun ω => (∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω) / 2
    + h.C3 / 2 * tail ω with hQ_def
  have hQi : Integrable Q P := (hSi.div_const _).add (htaili.const_mul _)
  have hS0 : ∀ ω, 0 ≤ ∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω := fun ω =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hg₁0 _ _ _ _) (hm30 _ _ _ _)
  have htail0 : ∀ ω, 0 ≤ tail ω := fun ω =>
    Set.indicator_nonneg (fun ω _ => pow_nonneg (hs0 ω) 3) ω
  -- the pointwise remainder bound
  have hpt : ∀ ω, |∑ i, h.D1 i (W ω + U ω) * V ω i - ∑ i, h.D1 i (W ω) * V ω i
      - ∑ i, ∑ j, h.D2 i j (W ω) * U ω j * V ω i| ≤ Q ω := by
    intro ω
    rcases le_or_gt (s ω) r with hr' | hr'
    · have := abs_D1_taylor_le h (W ω) (U ω) (V ω)
        (K := ∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω)
        (fun τ hτ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (hloc (W ω) (U ω) ((hUs ω).trans hr') τ hτ i j k) (hm30 i j k ω))
      refine this.trans ?_
      simp only [Q]
      have := htail0 ω
      nlinarith
    · have htω : tail ω = s ω ^ 3 := by simp [tail, A, hr']
      have := abs_D1_taylor_le h (W ω) (U ω) (V ω) (K := h.C3 * s ω ^ 3)
        (fun τ _ => by
          calc ∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)| * (|V ω i| * |U ω j| * |U ω k|)
              ≤ ∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)| * s ω ^ 3 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                    (hm3le i j k ω) (abs_nonneg _)
            _ = (∑ i, ∑ j, ∑ k, |h.D3 i j k (W ω + τ • U ω)|) * s ω ^ 3 := by
                simp only [Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (h.sum_abs_D3_le _) (pow_nonneg (hs0 ω) 3))
      refine this.trans ?_
      simp only [Q, htω]
      have := hS0 ω
      nlinarith
  -- reduce to the remainder and integrate the bound
  have hind2 : IndepFun W (fun ω => (U ω, V ω)) P :=
    hind.comp measurable_id (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [integral_D1_mul_eq_integral_remainder h hW hU hV hind2 hU3 hV3 hV1 hUV]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hQi
    (ae_of_all _ hpt)).trans ?_
  simp only [Q]
  rw [integral_add (hSi.div_const _) (htaili.const_mul _), integral_div, integral_const_mul,
    hint_tail]
  -- factorize the localized terms
  have hfac : ∀ i j k, ∫ ω, g₁ i j k (W ω) * m3 i j k ω ∂P
      = (∫ ω, g₁ i j k (W ω) ∂P) * ∫ ω, m3 i j k ω ∂P := fun i j k => by
    have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) × ℝ =>
        |q.2.1 i| * |q.1 j| * |q.1 k| := by fun_prop
    have hi : IndepFun (fun ω => g₁ i j k (W ω)) (fun ω => m3 i j k ω) P :=
      hind.comp (hg₁m i j k) hm
    exact hi.integral_fun_mul_eq_mul_integral ((hg₁m i j k).comp hW).aestronglyMeasurable
      (hm3m i j k).aestronglyMeasurable
  -- the localized weight at `W`
  set ind : Ω → ℝ := A.indicator 1 with hind_def
  have hindm : Measurable ind := measurable_const.indicator hA
  have hGWi : ∀ i j k, Integrable (fun ω => G (W ω) i j k) P := fun i j k =>
    Integrable.of_bound ((hGm i j k).comp hW).aestronglyMeasurable CG
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _ _ _ _)]; exact hGle _ _ _ _)
  have hweight : ∀ i j k, ∫ ω, g₁ i j k (W ω) ∂P
      ≤ κ * ∫ ω, g₂ i j k (W ω + U ω) ∂P + P.real A * ∫ ω, G (W ω) i j k ∂P := by
    intro i j k
    have hg₂i : Integrable (fun ω => g₂ i j k (W ω + U ω)) P :=
      Integrable.of_bound ((hg₂m i j k).comp (hW.add hU)).aestronglyMeasurable CG
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg₂0 _ _ _ _)]
          exact (hg₂le _ _ _ _).trans (hGle _ _ _ _))
    have hg₁i : Integrable (fun ω => g₁ i j k (W ω)) P :=
      Integrable.of_bound ((hg₁m i j k).comp hW).aestronglyMeasurable CG
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg₁0 _ _ _ _)]
          exact (hg₁le _ _ _ _).trans (hGle _ _ _ _))
    have hprod : Integrable (fun ω => G (W ω) i j k * ind ω) P :=
      (hGWi i j k).mul_bdd hindm.aestronglyMeasurable (c := 1) (ae_of_all _ fun ω => by
        simp only [ind, Set.indicator, Pi.one_apply]; split_ifs <;> simp)
    have hpt2 : ∀ ω, g₁ i j k (W ω)
        ≤ κ * g₂ i j k (W ω + U ω) + G (W ω) i j k * ind ω := by
      intro ω
      rcases le_or_gt (s ω) r with hr' | hr'
      · have h1 := hstab (W ω) (U ω) ((hUs ω).trans hr') i j k
        have h2 : ind ω = 0 := by simp [ind, A, not_lt.2 hr']
        rw [h2, mul_zero, add_zero]; exact h1
      · have h2 : ind ω = 1 := by simp [ind, A, hr']
        rw [h2, mul_one]
        have := mul_nonneg hκ (hg₂0 i j k (W ω + U ω))
        linarith [hg₁le i j k (W ω)]
    have hiG : IndepFun (fun ω => G (W ω) i j k) ind P := by
      have hm : Measurable fun q : (ι → ℝ) × (ι → ℝ) × ℝ =>
          ({x : ℝ | r < x}.indicator (1 : ℝ → ℝ)) q.2.2 :=
        (measurable_const.indicator (measurableSet_lt measurable_const measurable_id)).comp
          (measurable_snd.comp measurable_snd)
      exact hind.comp (hGm i j k) hm
    calc ∫ ω, g₁ i j k (W ω) ∂P
        ≤ ∫ ω, (κ * g₂ i j k (W ω + U ω) + G (W ω) i j k * ind ω) ∂P :=
          integral_mono hg₁i ((hg₂i.const_mul κ).add hprod) hpt2
      _ = κ * ∫ ω, g₂ i j k (W ω + U ω) ∂P + P.real A * ∫ ω, G (W ω) i j k ∂P := by
          rw [integral_add (hg₂i.const_mul κ) hprod, integral_const_mul,
            hiG.integral_fun_mul_eq_mul_integral ((hGm i j k).comp hW).aestronglyMeasurable
              hindm.aestronglyMeasurable, mul_comm (∫ ω, G (W ω) i j k ∂P)]
          congr 2
          exact integral_indicator_one hA
  -- assemble the localized sum
  have hEs : ∀ i j k, ∫ ω, m3 i j k ω ∂P ≤ ∫ ω, s ω ^ 3 ∂P := fun i j k =>
    integral_mono (hm3i i j k) hs3 (hm3le i j k)
  have hEm0 : ∀ i j k, 0 ≤ ∫ ω, m3 i j k ω ∂P := fun i j k =>
    integral_nonneg (hm30 i j k)
  have hEG0 : ∀ i j k, 0 ≤ ∫ ω, G (W ω) i j k ∂P := fun i j k =>
    integral_nonneg fun ω => hG0 _ i j k
  have hEGs : ∑ i, ∑ j, ∑ k, ∫ ω, G (W ω) i j k ∂P ≤ CG := by
    calc ∑ i, ∑ j, ∑ k, ∫ ω, G (W ω) i j k ∂P = ∫ ω, ∑ i, ∑ j, ∑ k, G (W ω) i j k ∂P := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun k _ => hGWi i j k]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hGWi i j k]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun k _ => hGWi i j k]
      _ ≤ ∫ ω, CG ∂P := integral_mono (integrable_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hGWi i j k)
            (integrable_const _) fun ω => hGs (W ω)
      _ = CG := by simp
  have hPA := measureReal_mul_integral_pow_three_le hs hs0 hs3 hr (P := P)
  have hPA0 : 0 ≤ P.real A := measureReal_nonneg
  have hEs3 : 0 ≤ ∫ ω, s ω ^ 3 ∂P := integral_nonneg fun ω => pow_nonneg (hs0 ω) 3
  have hsum3 : ∀ f : ι → ι → ι → Ω → ℝ, (∀ i j k, Integrable (f i j k) P) →
      ∫ ω, ∑ i, ∑ j, ∑ k, f i j k ω ∂P = ∑ i, ∑ j, ∑ k, ∫ ω, f i j k ω ∂P := by
    intro f hf
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hf i j k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf i j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hf i j k]
  have hmain : ∫ ω, ∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω ∂P
      ≤ κ * ∑ i, ∑ j, ∑ k, (∫ ω, g₂ i j k (W ω + U ω) ∂P) * ∫ ω, m3 i j k ω ∂P
        + CG * (P.real A * ∫ ω, s ω ^ 3 ∂P) := by
    rw [hsum3 (fun i j k ω => g₁ i j k (W ω) * m3 i j k ω) hprodi]
    simp_rw [hfac]
    have step : ∀ i j k, (∫ ω, g₁ i j k (W ω) ∂P) * ∫ ω, m3 i j k ω ∂P
        ≤ κ * ((∫ ω, g₂ i j k (W ω + U ω) ∂P) * ∫ ω, m3 i j k ω ∂P)
          + P.real A * (∫ ω, s ω ^ 3 ∂P) * ∫ ω, G (W ω) i j k ∂P := by
      intro i j k
      have h1 := mul_le_mul_of_nonneg_right (hweight i j k) (hEm0 i j k)
      have h2 := mul_le_mul_of_nonneg_left (hEs i j k) (mul_nonneg hPA0 (hEG0 i j k))
      nlinarith
    calc _ ≤ ∑ i, ∑ j, ∑ k, (κ * ((∫ ω, g₂ i j k (W ω + U ω) ∂P) * ∫ ω, m3 i j k ω ∂P)
          + P.real A * (∫ ω, s ω ^ 3 ∂P) * ∫ ω, G (W ω) i j k ∂P) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => step i j k
      _ = κ * ∑ i, ∑ j, ∑ k, (∫ ω, g₂ i j k (W ω + U ω) ∂P) * ∫ ω, m3 i j k ω ∂P
          + P.real A * (∫ ω, s ω ^ 3 ∂P) * ∑ i, ∑ j, ∑ k, ∫ ω, G (W ω) i j k ∂P := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hEGs (mul_nonneg hPA0 hEs3)
          linarith
  have := mul_le_mul_of_nonneg_left hPA hCG
  have hfin : (∫ ω, ∑ i, ∑ j, ∑ k, g₁ i j k (W ω) * m3 i j k ω ∂P) / 2
        + h.C3 / 2 * ∫ ω in A, s ω ^ 3 ∂P
      ≤ (κ * ∑ i, ∑ j, ∑ k, (∫ ω, g₂ i j k (W ω + U ω) ∂P) * ∫ ω, m3 i j k ω ∂P
        + CG * (2 * ∫ ω in A, s ω ^ 3 ∂P)) / 2 + h.C3 / 2 * ∫ ω in A, s ω ^ 3 ∂P := by
    linarith
  refine hfin.trans (le_of_eq ?_)
  simp only [g₂, m3]
  ring

end LeaveOneOutLoc

/-! ### Summation over the leave-one-out terms and integration along the path -/

section Interp

variable {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

lemma norm_sin_smul_add_cos_smul_le (θ : ℝ) (a b : ι → ℝ) :
    ‖sin θ • a + cos θ • b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one θ))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one θ))

lemma norm_cos_smul_sub_sin_smul_le (θ : ℝ) (a b : ι → ℝ) :
    ‖cos θ • a - sin θ • b‖ ≤ ‖a‖ + ‖b‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one θ))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one θ))

lemma add_pow_three_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]

lemma mul_mul_le_pow_three_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz)
    (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

omit [IsProbabilityMeasure P] in
/-- The leave-one-out sum `Z⁽ⁱ⁾(θ)` is independent of `(Zᵢ(θ), Żᵢ(θ), ‖aᵢ‖ + ‖bᵢ‖)` when the
pairs `(aᵢ, bᵢ)` are independent. -/
lemma indepFun_leaveOneOut {a b : Fin n → Ω → ι → ℝ} (ha : ∀ i, Measurable (a i))
    (hb : ∀ i, Measurable (b i)) (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P) (θ : ℝ)
    (i : Fin n) :
    IndepFun (fun ω => ∑ k ∈ Finset.univ.erase i, (sin θ • a k ω + cos θ • b k ω))
      (fun ω => (sin θ • a i ω + cos θ • b i ω, cos θ • a i ω - sin θ • b i ω,
        ‖a i ω‖ + ‖b i ω‖)) P := by
  classical
  set Z : Fin n → Ω → (ι → ℝ) × (ι → ℝ) := fun i ω => (a i ω, b i ω)
  have hZ : ∀ i, Measurable (Z i) := fun i => (ha i).prodMk (hb i)
  have hdisj : Disjoint (Finset.univ.erase i) {i} :=
    Finset.disjoint_singleton_right.2 (Finset.notMem_erase i _)
  have hI := hind.indepFun_finset (Finset.univ.erase i) {i} hdisj hZ
  set φ : (↥(Finset.univ.erase i) → (ι → ℝ) × (ι → ℝ)) → ι → ℝ := fun z =>
    ∑ k : ↥(Finset.univ.erase i), (sin θ • (z k).1 + cos θ • (z k).2)
  have hφ : Measurable φ := by
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    fun_prop
  set ψ : (↥({i} : Finset (Fin n)) → (ι → ℝ) × (ι → ℝ)) → (ι → ℝ) × (ι → ℝ) × ℝ :=
    fun z => (sin θ • (z ⟨i, Finset.mem_singleton_self i⟩).1
      + cos θ • (z ⟨i, Finset.mem_singleton_self i⟩).2,
      cos θ • (z ⟨i, Finset.mem_singleton_self i⟩).1
      - sin θ • (z ⟨i, Finset.mem_singleton_self i⟩).2,
      ‖(z ⟨i, Finset.mem_singleton_self i⟩).1‖ + ‖(z ⟨i, Finset.mem_singleton_self i⟩).2‖)
  have hψ : Measurable ψ := by fun_prop
  have := hI.comp hφ hψ
  convert this using 1
  · funext ω
    simp only [φ, Function.comp, Z]
    exact (Finset.sum_coe_sort _ (fun k : Fin n => sin θ • a k ω + cos θ • b k ω)).symm
  · rfl

/-- **The interpolation integrand at a fixed point of the path** ([CCK17], proof of Lemma 5.1,
Step 1, pp. 2327–2330). For independent pairs `(aᵢ, bᵢ)` (`i = 1, …, n`) with `E aᵢ = E bᵢ = 0`,
`E[aᵢⱼ bᵢₖ] = 0`, `E[aᵢⱼ aᵢₖ] = E[bᵢⱼ bᵢₖ]` and `∑ᵢ (E|aᵢⱼ|³ + E|bᵢⱼ|³) ≤ Lc` for all `j`,
and a test function with a localized stable majorant as in `abs_integral_D1_mul_le_loc`,
`|E ∑ⱼ ∂ⱼF(Z(θ)) Żⱼ(θ)| ≤ 2κ CG Lc P(Z(θ) ∈ S₂) + (CG + C3/2) ∑ᵢ E[sᵢ³; sᵢ > r]`,
where `Z(θ) = sin θ ∑ aᵢ + cos θ ∑ bᵢ` and `sᵢ = ‖aᵢ‖ + ‖bᵢ‖`. -/
theorem abs_integral_slepianDeriv_le (h : ThirdDerivBdd F) {a b : Fin n → Ω → ι → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P)
    (ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P)
    (hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P)
    (ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0) (hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0)
    (hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P)
    {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hL : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ Lc)
    {r : ℝ} (hr : 0 ≤ r) {G : (ι → ℝ) → ι → ι → ι → ℝ}
    (hGm : ∀ i j k, Measurable fun w => G w i j k) (hG0 : ∀ w i j k, 0 ≤ G w i j k)
    {CG : ℝ} (hGs : ∀ w, ∑ i, ∑ j, ∑ k, G w i j k ≤ CG)
    {S₁ S₂ : Set (ι → ℝ)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hloc : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |h.D3 i j k (w + τ • u)| ≤ S₁.indicator (fun w => G w i j k) w)
    (hstab : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ i j k,
      S₁.indicator (fun w => G w i j k) w ≤ κ * S₂.indicator (fun w => G w i j k) (w + u))
    (θ : ℝ) :
    |∫ ω, slepianDeriv h (∑ i, a i ω) (∑ i, b i ω) θ ∂P|
      ≤ 2 * κ * CG * Lc * P.real {ω | sin θ • ∑ i, a i ω + cos θ • ∑ i, b i ω ∈ S₂}
        + (CG + h.C3 / 2) * ∑ i, ∫ ω in {ω | r < ‖a i ω‖ + ‖b i ω‖},
            (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P := by
  classical
  set U : Fin n → Ω → ι → ℝ := fun i ω => sin θ • a i ω + cos θ • b i ω with hU_def
  set V : Fin n → Ω → ι → ℝ := fun i ω => cos θ • a i ω - sin θ • b i ω with hV_def
  set s : Fin n → Ω → ℝ := fun i ω => ‖a i ω‖ + ‖b i ω‖ with hs_def
  set Z : Ω → ι → ℝ := fun ω => sin θ • ∑ i, a i ω + cos θ • ∑ i, b i ω with hZ_def
  set W' : Fin n → Ω → ι → ℝ := fun i ω => ∑ k ∈ Finset.univ.erase i, U k ω with hW'_def
  have hSa : Measurable fun ω => ∑ i, a i ω := Finset.measurable_fun_sum _ fun i _ => ha i
  have hSb : Measurable fun ω => ∑ i, b i ω := Finset.measurable_fun_sum _ fun i _ => hb i
  have hZm : Measurable Z := (hSa.const_smul (sin θ)).add (hSb.const_smul (cos θ))
  have hZU : ∀ ω, Z ω = ∑ i, U i ω := fun ω => by
    simp only [Z, U, Finset.smul_sum, Finset.sum_add_distrib]
  have hWU : ∀ i ω, W' i ω + U i ω = Z ω := fun i ω => by
    rw [hZU]; exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hUm : ∀ i, Measurable (U i) := fun i => by
    have := ha i; have := hb i; simp only [U]; fun_prop
  have hVm : ∀ i, Measurable (V i) := fun i => by
    have := ha i; have := hb i; simp only [V]; fun_prop
  have hsm : ∀ i, Measurable (s i) := fun i => (ha i).norm.add (hb i).norm
  have hW'm : ∀ i, Measurable (W' i) := fun i =>
    Finset.measurable_fun_sum _ fun k _ => hUm k
  have hUs : ∀ i ω, ‖U i ω‖ ≤ s i ω := fun i ω => norm_sin_smul_add_cos_smul_le θ _ _
  have hVs : ∀ i ω, ‖V i ω‖ ≤ s i ω := fun i ω => norm_cos_smul_sub_sin_smul_le θ _ _
  have hs0 : ∀ i ω, 0 ≤ s i ω := fun i ω => by positivity
  have hs3 : ∀ i, Integrable (fun ω => s i ω ^ 3) P := fun i =>
    (((ha3 i).add (hb3 i)).const_mul 4).mono' ((hsm i).pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hs0 i ω) 3)]
        exact add_pow_three_le (norm_nonneg _) (norm_nonneg _))
  have hV3 : ∀ i, Integrable (fun ω => ‖V i ω‖ ^ 3) P := fun i =>
    (hs3 i).mono' ((hVm i).norm.pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hVs i ω) 3)
  -- moments of `V` and `U Vᵀ`
  have hai : ∀ i j, Integrable (fun ω => a i ω j) P := fun i j =>
    integrable_coord_of_pow_three (ha i) (ha3 i) j
  have hbi : ∀ i j, Integrable (fun ω => b i ω j) P := fun i j =>
    integrable_coord_of_pow_three (hb i) (hb3 i) j
  have hV1 : ∀ i j, ∫ ω, V i ω j ∂P = 0 := fun i j => by
    simp only [V, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_sub ((hai i j).const_mul _) ((hbi i j).const_mul _), integral_const_mul,
      integral_const_mul, ha1, hb1]
    ring
  have hUV : ∀ i j k, ∫ ω, U i ω k * V i ω j ∂P = 0 := fun i j k => by
    have e : (fun ω => U i ω k * V i ω j) = fun ω =>
        sin θ * cos θ * (a i ω k * a i ω j) - sin θ ^ 2 * (a i ω k * b i ω j)
          + (cos θ ^ 2 * (a i ω j * b i ω k) - sin θ * cos θ * (b i ω k * b i ω j)) := by
      funext ω; simp only [U, V, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have i1 := (integrable_coord_mul_of_pow_three (ha i) (ha3 i) k j).const_mul (sin θ * cos θ)
    have i2 := (integrable_coord_mul_coord (ha i) (hb i) (ha3 i) (hb3 i) j k).const_mul
      (sin θ ^ 2)
    have i3 := (integrable_coord_mul_coord (ha i) (hb i) (ha3 i) (hb3 i) k j).const_mul
      (cos θ ^ 2)
    have i4 := (integrable_coord_mul_of_pow_three (hb i) (hb3 i) k j).const_mul
      (sin θ * cos θ)
    have i12 : Integrable (fun ω => sin θ * cos θ * (a i ω k * a i ω j)
        - sin θ ^ 2 * (a i ω k * b i ω j)) P := i1.sub i2
    have i34 : Integrable (fun ω => cos θ ^ 2 * (a i ω j * b i ω k)
        - sin θ * cos θ * (b i ω k * b i ω j)) P := i3.sub i4
    rw [e, integral_add i12 i34, integral_sub i1 i2, integral_sub i3 i4,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hab i k j, hab i j k, h2 i k j]
    ring
  -- the integrand as a sum of leave-one-out terms
  have hsd : ∀ ω, slepianDeriv h (∑ i, a i ω) (∑ i, b i ω) θ
      = ∑ i, ∑ j, h.D1 j (W' i ω + U i ω) * V i ω j := fun ω => by
    simp only [hWU, slepianDeriv, V, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i, Integrable (fun ω => ∑ j, h.D1 j (W' i ω + U i ω) * V i ω j) P :=
    fun i => integrable_finsetSum _ fun j _ =>
      h.integrable_D1_mul ((hW'm i).add (hUm i)) (hVm i) (hV3 i) j
  have hsplit : ∫ ω, slepianDeriv h (∑ i, a i ω) (∑ i, b i ω) θ ∂P
      = ∑ i, ∫ ω, ∑ j, h.D1 j (W' i ω + U i ω) * V i ω j ∂P := by
    simp_rw [hsd]
    exact integral_finsetSum _ fun i _ => hterm i
  -- the leave-one-out bound for each summand
  have hone : ∀ i, |∫ ω, ∑ j, h.D1 j (W' i ω + U i ω) * V i ω j ∂P|
      ≤ κ / 2 * ∑ j, ∑ k, ∑ l, (∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P)
          * ∫ ω, |V i ω j| * |U i ω k| * |U i ω l| ∂P
        + (CG + h.C3 / 2) * ∫ ω in {ω | r < s i ω}, s i ω ^ 3 ∂P := fun i => by
    have := abs_integral_D1_mul_le_loc h (hW'm i) (hUm i) (hVm i) (hsm i)
      (indepFun_leaveOneOut ha hb hind θ i) (hUs i) (hVs i) (hs3 i) (hV1 i)
      (fun j k => hUV i j k) hr hGm hG0 hGs hS₁ hS₂ hκ hloc hstab
    simpa only [hWU] using this
  -- the third-moment sums
  have hm3 : ∀ j k l, ∑ i, ∫ ω, |V i ω j| * |U i ω k| * |U i ω l| ∂P ≤ 4 * Lc := by
    intro j k l
    have hA : ∀ (i : Fin n) (m : ι), Integrable (fun ω => |a i ω m| ^ 3) P := fun i m =>
      (ha3 i).mono' (by have := ha i; fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ m) 3)
    have hB : ∀ (i : Fin n) (m : ι), Integrable (fun ω => |b i ω m| ^ 3) P := fun i m =>
      (hb3 i).mono' (by have := hb i; fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ m) 3)
    have hcube : ∀ (i : Fin n) (m : ι), Integrable (fun ω => |a i ω m| ^ 3 + |b i ω m| ^ 3) P :=
      fun i m => (hA i m).add (hB i m)
    have hsum2 : ∀ i, Integrable (fun ω => (|a i ω j| ^ 3 + |b i ω j| ^ 3)
        + (|a i ω k| ^ 3 + |b i ω k| ^ 3)) P := fun i => (hcube i j).add (hcube i k)
    have hsum3 : ∀ i, Integrable (fun ω => (|a i ω j| ^ 3 + |b i ω j| ^ 3)
        + (|a i ω k| ^ 3 + |b i ω k| ^ 3) + (|a i ω l| ^ 3 + |b i ω l| ^ 3)) P := fun i =>
      (hsum2 i).add (hcube i l)
    have hpt : ∀ i ω, |V i ω j| * |U i ω k| * |U i ω l|
        ≤ 4 / 3 * ((|a i ω j| ^ 3 + |b i ω j| ^ 3) + (|a i ω k| ^ 3 + |b i ω k| ^ 3)
          + (|a i ω l| ^ 3 + |b i ω l| ^ 3)) := by
      intro i ω
      have hx : ∀ m, |V i ω m| ≤ |a i ω m| + |b i ω m| := fun m => by
        simp only [V, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ))
      have hy : ∀ m, |U i ω m| ≤ |a i ω m| + |b i ω m| := fun m => by
        simp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ))
      have e1 := add_pow_three_le (abs_nonneg (a i ω j)) (abs_nonneg (b i ω j))
      have e2 := add_pow_three_le (abs_nonneg (a i ω k)) (abs_nonneg (b i ω k))
      have e3 := add_pow_three_le (abs_nonneg (a i ω l)) (abs_nonneg (b i ω l))
      have amgm := mul_mul_le_pow_three_add (add_nonneg (abs_nonneg (a i ω j))
        (abs_nonneg (b i ω j))) (add_nonneg (abs_nonneg (a i ω k)) (abs_nonneg (b i ω k)))
        (add_nonneg (abs_nonneg (a i ω l)) (abs_nonneg (b i ω l)))
      have hprod : |V i ω j| * |U i ω k| * |U i ω l|
          ≤ (|a i ω j| + |b i ω j|) * (|a i ω k| + |b i ω k|) * (|a i ω l| + |b i ω l|) :=
        mul_le_mul (mul_le_mul (hx j) (hy k) (abs_nonneg _) (by positivity)) (hy l)
          (abs_nonneg _) (by positivity)
      linarith
    have hmi : ∀ i, Integrable (fun ω => |V i ω j| * |U i ω k| * |U i ω l|) P := fun i =>
      ((hsum3 i).const_mul (4 / 3)).mono'
        (by have := hUm i; have := hVm i; fun_prop) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt i ω)
    calc ∑ i, ∫ ω, |V i ω j| * |U i ω k| * |U i ω l| ∂P
        ≤ ∑ i, 4 / 3 * ((∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P)
          + (∫ ω, |a i ω k| ^ 3 ∂P + ∫ ω, |b i ω k| ^ 3 ∂P)
          + (∫ ω, |a i ω l| ^ 3 ∂P + ∫ ω, |b i ω l| ^ 3 ∂P)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (integral_mono (hmi i) ((hsum3 i).const_mul (4 / 3)) (hpt i)).trans
            (le_of_eq ?_)
          rw [integral_const_mul, integral_add (hsum2 i) (hcube i l),
            integral_add (hcube i j) (hcube i k), integral_add (hA i j) (hB i j),
            integral_add (hA i k) (hB i k), integral_add (hA i l) (hB i l)]
      _ = 4 / 3 * (∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P)
          + ∑ i, (∫ ω, |a i ω k| ^ 3 ∂P + ∫ ω, |b i ω k| ^ 3 ∂P)
          + ∑ i, (∫ ω, |a i ω l| ^ 3 ∂P + ∫ ω, |b i ω l| ^ 3 ∂P)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 4 / 3 * (Lc + Lc + Lc) := by gcongr <;> exact hL _
      _ = 4 * Lc := by ring
  -- the localized weights at `Z`
  have hgZi : ∀ j k l, Integrable (fun ω => S₂.indicator (fun w => G w j k l) (Z ω)) P := by
    intro j k l
    have hGle : ∀ w, G w j k l ≤ CG := fun w => by
      refine le_trans ?_ (hGs w)
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => hG0 w i j k) (Finset.mem_univ j))
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ =>
        hG0 w _ j k) (Finset.mem_univ k))
      exact Finset.single_le_sum (f := fun l => G w j k l) (fun l _ => hG0 w j k l)
        (Finset.mem_univ l)
    refine Integrable.of_bound (((hGm j k l).indicator hS₂).comp hZm).aestronglyMeasurable CG
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun w _ => hG0 w j k l) _)]
    exact (Set.indicator_le_self' (fun w _ => hG0 w j k l) _).trans (hGle _)
  have hgZ0 : ∀ j k l, 0 ≤ ∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P := fun j k l =>
    integral_nonneg fun ω => Set.indicator_nonneg (fun w _ => hG0 w j k l) _
  have hZS : ∑ j, ∑ k, ∑ l, ∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P
      ≤ CG * P.real {ω | Z ω ∈ S₂} := by
    have hset : MeasurableSet {ω | Z ω ∈ S₂} := hZm hS₂
    calc ∑ j, ∑ k, ∑ l, ∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P
        = ∫ ω, ∑ j, ∑ k, ∑ l, S₂.indicator (fun w => G w j k l) (Z ω) ∂P := by
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
            integrable_finsetSum _ fun l _ => hgZi j k l]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hgZi j k l]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum _ fun l _ => hgZi j k l]
      _ ≤ ∫ ω, CG * {ω | Z ω ∈ S₂}.indicator 1 ω ∂P := by
          refine integral_mono (integrable_finsetSum _ fun j _ => integrable_finsetSum _
            fun k _ => integrable_finsetSum _ fun l _ => hgZi j k l)
            (((integrable_const (1 : ℝ)).indicator hset).const_mul CG) fun ω => ?_
          by_cases hω : Z ω ∈ S₂
          · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ {ω | Z ω ∈ S₂}
              from hω), Pi.one_apply, mul_one]
            exact hGs (Z ω)
          · simp only [Set.indicator_of_notMem hω, Finset.sum_const_zero,
              Set.indicator_of_notMem (show ω ∉ {ω | Z ω ∈ S₂} from hω), mul_zero, le_refl]
      _ = CG * P.real {ω | Z ω ∈ S₂} := by
          rw [integral_const_mul, integral_indicator_one hset]
  -- assemble
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hone i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hloc' : ∑ i, ∑ j, ∑ k, ∑ l, (∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P)
        * ∫ ω, |V i ω j| * |U i ω k| * |U i ω l| ∂P
      ≤ 4 * Lc * (CG * P.real {ω | Z ω ∈ S₂}) := by
    calc _ = ∑ j, ∑ k, ∑ l, (∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P)
          * ∑ i, ∫ ω, |V i ω j| * |U i ω k| * |U i ω l| ∂P := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ j, ∑ k, ∑ l, (∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P) * (4 * Lc) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum
            fun l _ => mul_le_mul_of_nonneg_left (hm3 j k l) (hgZ0 j k l)
      _ = 4 * Lc * ∑ j, ∑ k, ∑ l, ∫ ω, S₂.indicator (fun w => G w j k l) (Z ω) ∂P := by
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZS (by positivity)
  have := mul_le_mul_of_nonneg_left hloc' (by positivity : 0 ≤ κ / 2)
  have e : κ / 2 * (4 * Lc * (CG * P.real {ω | Z ω ∈ S₂}))
      = 2 * κ * CG * Lc * P.real {ω | Z ω ∈ S₂} := by ring
  rw [e] at this
  exact add_le_add this le_rfl

/-- **Step 1 of the proof of [CCK17], Lemma 5.1, abstract form** (pp. 2326–2330). Under the
hypotheses of `abs_integral_slepianDeriv_le`, if `P(Z(θ) ∈ S₂) ≤ ε` for every `θ ∈ [0, π/2]`,
then
`|E F(∑ aᵢ) − E F(∑ bᵢ)| ≤ (π/2) (2κ CG Lc ε + (CG + C3/2) ∑ᵢ E[sᵢ³; sᵢ > r])`,
`sᵢ = ‖aᵢ‖ + ‖bᵢ‖`. The factor `π/2` is the length of the angular path (the library's
parametrization; [CCK17] uses `∫₀¹ ω(t) dt ≲ 1`). -/
theorem abs_integral_sum_sub_le_loc (h : ThirdDerivBdd F) {a b : Fin n → Ω → ι → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P)
    (ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P)
    (hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P)
    (ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0) (hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0)
    (hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P)
    {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hL : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ Lc)
    {r : ℝ} (hr : 0 ≤ r) {G : (ι → ℝ) → ι → ι → ι → ℝ}
    (hGm : ∀ i j k, Measurable fun w => G w i j k) (hG0 : ∀ w i j k, 0 ≤ G w i j k)
    {CG : ℝ} (hGs : ∀ w, ∑ i, ∑ j, ∑ k, G w i j k ≤ CG)
    {S₁ S₂ : Set (ι → ℝ)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hloc : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j k,
      |h.D3 i j k (w + τ • u)| ≤ S₁.indicator (fun w => G w i j k) w)
    (hstab : ∀ w u : ι → ℝ, ‖u‖ ≤ r → ∀ i j k,
      S₁.indicator (fun w => G w i j k) w ≤ κ * S₂.indicator (fun w => G w i j k) (w + u))
    {ε : ℝ} (hε : ∀ θ ∈ Icc (0 : ℝ) (π / 2),
      P.real {ω | sin θ • ∑ i, a i ω + cos θ • ∑ i, b i ω ∈ S₂} ≤ ε) :
    |∫ ω, F (∑ i, a i ω) ∂P - ∫ ω, F (∑ i, b i ω) ∂P|
      ≤ π / 2 * (2 * κ * CG * Lc * ε + (CG + h.C3 / 2) * ∑ i,
          ∫ ω in {ω | r < ‖a i ω‖ + ‖b i ω‖}, (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P) := by
  have hnorm1 : ∀ {c : Fin n → Ω → ι → ℝ}, (∀ i, Measurable (c i)) →
      (∀ i, Integrable (fun ω => ‖c i ω‖ ^ 3) P) →
      Integrable (fun ω => ‖∑ i, c i ω‖) P := by
    intro c hc hc3
    refine (integrable_finsetSum Finset.univ fun i _ =>
      ((integrable_const (1 : ℝ)).add (hc3 i))).mono'
      (Finset.measurable_fun_sum _ fun i _ => hc i).norm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact le_one_add_pow_three (norm_nonneg _)
  rw [integral_sub_eq_integral_slepianDeriv h (Finset.measurable_fun_sum _ fun i _ => ha i)
    (Finset.measurable_fun_sum _ fun i _ => hb i) (hnorm1 ha ha3) (hnorm1 hb hb3)]
  have hC : 0 ≤ 2 * κ * CG * Lc := by
    have hCG : 0 ≤ CG := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => hG0 0 i j k).trans (hGs 0)
    positivity
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2)
    (C := 2 * κ * CG * Lc * ε + (CG + h.C3 / 2) * ∑ i,
      ∫ ω in {ω | r < ‖a i ω‖ + ‖b i ω‖}, (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P)
    (f := fun θ => ∫ ω, slepianDeriv h (∑ i, a i ω) (∑ i, b i ω) θ ∂P) (fun θ hθ => by
      rw [Set.uIoc_of_le (show (0 : ℝ) ≤ π / 2 by positivity)] at hθ
      rw [Real.norm_eq_abs]
      refine (abs_integral_slepianDeriv_le h ha hb hind ha3 hb3 ha1 hb1 hab h2 hLc hL hr hGm
        hG0 hGs hS₁ hS₂ hκ hloc hstab θ).trans ?_
      gcongr
      exact hε θ ⟨hθ.1.le, hθ.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (show (0 : ℝ) < π / 2 by positivity)] at this
  rw [mul_comm (π / 2)]
  exact this

end Interp

/-! ### The smoothed indicator: localization -/

section Localization

variable {p : ℕ}

/-- Directional derivatives of a function that is locally constant on an open set vanish
near every point of that set. -/
lemma eventually_fderiv_apply_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {O : Set E} (hO : IsOpen O) (hf : ∀ w ∈ O, ∃ c, f =ᶠ[𝓝 w] fun _ => c)
    (v : E) : ∀ w ∈ O, (fun x => fderiv ℝ f x v) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
  intro w hw
  filter_upwards [hO.mem_nhds hw] with x hx
  obtain ⟨c, hc⟩ := hf x hx
  rw [hc.fderiv_eq]
  simp

/-- The third partials of `w ↦ smoothStep e c (F_β(w))` vanish where `F_β(w)` lies outside the
transition interval `[−c, −c + e]` of the smooth step. -/
lemma compSoftMax_D3_eq_zero [NeZero p] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ) {w : Fin p → ℝ}
    (hw : softMax β w ∉ Icc (-c) (-c + e)) (i j k : Fin p) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => fderiv ℝ (fun w => smoothStep e c (softMax β w)) x
      (Pi.single i 1)) y (Pi.single j 1)) w (Pi.single k 1) = 0 := by
  set O : Set (Fin p → ℝ) := softMax β ⁻¹' (Icc (-c) (-c + e))ᶜ
  have hO : IsOpen O := isClosed_Icc.isOpen_compl.preimage (continuous_softMax hβ.ne')
  have h0 : ∀ w ∈ O, ∃ d, (fun w => smoothStep e c (softMax β w)) =ᶠ[𝓝 w] fun _ => d := by
    intro w hw
    simp only [O, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hw
    rcases hw with hw | hw
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_Iio.preimage (continuous_softMax hβ.ne')).mem_nhds
        (show w ∈ softMax β ⁻¹' Iio (-c) from hw)] with x hx
      exact smoothStep_eq_one he (by simp only [Set.mem_preimage, Set.mem_Iio] at hx; linarith)
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_Ioi.preimage (continuous_softMax hβ.ne')).mem_nhds
        (show w ∈ softMax β ⁻¹' Ioi (-c + e) from hw)] with x hx
      exact smoothStep_eq_zero he (by simp only [Set.mem_preimage, Set.mem_Ioi] at hx; linarith)
  have h1 := eventually_fderiv_apply_eq_zero hO h0 (Pi.single i 1)
  have h2 := eventually_fderiv_apply_eq_zero hO (fun w hw => ⟨0, h1 w hw⟩) (Pi.single j 1)
  have h3 := eventually_fderiv_apply_eq_zero hO (fun w hw => ⟨0, h2 w hw⟩) (Pi.single k 1)
  exact (h3 w hw).self_of_nhds

/-- The shell `{w ≤ y + hi} \ {w ≤ y + lo}`, i.e. the event `lo < maxⱼ (wⱼ − yⱼ) ≤ hi`. This is
the localization event `h(w, t) = 1` of [CCK17], (25), p. 2326, for a general interval. -/
def rectShell (y : Fin p → ℝ) (lo hi : ℝ) : Set (Fin p → ℝ) :=
  {w | ∀ j, w j ≤ y j + hi} \ {w | ∀ j, w j ≤ y j + lo}

lemma measurableSet_rectShell (y : Fin p → ℝ) (lo hi : ℝ) : MeasurableSet (rectShell y lo hi) :=
  (measurableSet_le_all fun j => y j + hi).diff (measurableSet_le_all fun j => y j + lo)

lemma abs_coord_smul_le {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : Fin p → ℝ) (j : Fin p) :
    |(τ • u) j| ≤ ‖u‖ := by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hτ.1]
  calc τ * |u j| ≤ 1 * ‖u‖ := mul_le_mul hτ.2 (abs_coord_le_norm u j) (abs_nonneg _) zero_le_one
    _ = ‖u‖ := one_mul _

/-- **Localization** ([CCK17], (29), p. 2328): if a third partial of the smoothed indicator is
nonzero at `w + τu` with `‖u‖ ≤ r`, `r > 0`, then `w` lies in the shell
`(−c − β⁻¹ log p − 2r, −c + e + r]`. -/
lemma mem_rectShell_of_D3_ne_zero [NeZero p] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ)
    (y w u : Fin p → ℝ) {r : ℝ} (hr : 0 < r) (hu : ‖u‖ ≤ r) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {i j k : Fin p} (hne : (stepSoftMaxThird hβ he c y).D3 i j k (w + τ • u) ≠ 0) :
    w ∈ rectShell y (-c - Real.log p / β - 2 * r) (-c + e + r) := by
  have hin : softMax β (w + τ • u - y) ∈ Icc (-c) (-c + e) := by
    by_contra hc
    exact hne (compSoftMax_D3_eq_zero hβ he c hc i j k)
  have hτu : ∀ l, |(τ • u) l| ≤ r := fun l => (abs_coord_smul_le hτ u l).trans hu
  refine ⟨fun l => ?_, fun hall => ?_⟩
  · have h1 := le_softMax hβ (w + τ • u - y) l
    have h2 := (abs_le.1 (hτu l)).1
    simp only [Pi.sub_apply, Pi.add_apply] at h1
    linarith [hin.2]
  · have h1 := softMax_le hβ (w + τ • u - y) (c := -c - Real.log p / β - 2 * r + r)
      fun l => by
        have h2 := (abs_le.1 (hτu l)).2
        have h3 := hall l
        simp only [Pi.sub_apply, Pi.add_apply]
        linarith
    linarith [hin.1]

lemma rectShell_add {y w u : Fin p → ℝ} {lo hi r : ℝ} (hw : w ∈ rectShell y lo hi)
    (hu : ‖u‖ ≤ r) : w + u ∈ rectShell y (lo - r) (hi + r) := by
  have hul : ∀ l, |u l| ≤ r := fun l => (abs_coord_le_norm u l).trans hu
  refine ⟨fun l => ?_, fun hall => hw.2 fun l => ?_⟩
  · have := hw.1 l; have := (abs_le.1 (hul l)).2; simp only [Pi.add_apply]; linarith
  · have := hall l; have := (abs_le.1 (hul l)).1; simp only [Pi.add_apply] at *; linarith

lemma measurable_stepMaj [NeZero p] {β e : ℝ} (hβ : 0 < β) (y : Fin p → ℝ) (i j k : Fin p) :
    Measurable fun w => stepMaj β e y w i j k :=
  (((continuous_thirdMaj _ _ _ _ i j k).comp ((continuous_softMaxWeight hβ.ne').comp
    (continuous_id.sub continuous_const))).measurable).const_mul _

lemma stepMaj_nonneg [NeZero p] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (y w : Fin p → ℝ)
    (i j k : Fin p) :
    0 ≤ stepMaj β e y w i j k := by
  have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
  exact mul_nonneg (Real.exp_pos _).le (thirdMaj_nonneg (softMaxWeight_nonneg β _)
    (by positivity) (by positivity) (by positivity) hβ.le i j k)

/-- [CCK17], (23), p. 2326, for `stepMaj`: `∑ⱼₖₗ e⁶ Uⱼₖₗ = e⁶ (c₃/e³ + 6 c₂ β/e² + 6 c₁ β²/e)`. -/
lemma sum_stepMaj [NeZero p] {β e : ℝ} (y w : Fin p → ℝ) :
    ∑ i, ∑ j, ∑ k, stepMaj β e y w i j k
      = rexp 6 * (stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2) := by
  simp only [stepMaj, ← Finset.mul_sum]
  rw [sum_thirdMaj (sum_softMaxWeight β (w - y))]

/-- The localized majorant bound `hloc` of `abs_integral_D1_mul_le_loc` for the smoothed
indicator, with `S₁` the shell of `mem_rectShell_of_D3_ne_zero` and `0 < r ≤ β⁻¹`. -/
lemma abs_stepD3_le_indicator [NeZero p] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ)
    (y : Fin p → ℝ) {r : ℝ} (hr : 0 < r) (hrβ : r ≤ β⁻¹) (w u : Fin p → ℝ) (hu : ‖u‖ ≤ r)
    (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (i j k : Fin p) :
    |(stepSoftMaxThird hβ he c y).D3 i j k (w + τ • u)|
      ≤ (rectShell y (-c - Real.log p / β - 2 * r) (-c + e + r)).indicator
        (fun w => stepMaj β e y w i j k) w := by
  by_cases h0 : (stepSoftMaxThird hβ he c y).D3 i j k (w + τ • u) = 0
  · rw [h0, abs_zero]
    exact Set.indicator_nonneg (fun w _ => stepMaj_nonneg hβ he y w i j k) w
  · rw [Set.indicator_of_mem (mem_rectShell_of_D3_ne_zero hβ he c y w u hr hu hτ h0)]
    exact abs_stepSoftMaxThird_D3_le hβ he c y w u (hu.trans hrβ) hτ i j k

/-- The stability bound `hstab` of `abs_integral_D1_mul_le_loc` for the smoothed indicator
([CCK17], (24) and the passage `h(Z⁽ⁱ⁾, 1) ≤ h(Z, 2)`, p. 2329), with `κ = e⁶`. -/
lemma indicator_stepMaj_le [NeZero p] {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (y : Fin p → ℝ)
    {lo hi r : ℝ} (hrβ : r ≤ β⁻¹) (w u : Fin p → ℝ) (hu : ‖u‖ ≤ r) (i j k : Fin p) :
    (rectShell y lo hi).indicator (fun w => stepMaj β e y w i j k) w
      ≤ rexp 6 * (rectShell y (lo - r) (hi + r)).indicator
        (fun w => stepMaj β e y w i j k) (w + u) := by
  by_cases hw : w ∈ rectShell y lo hi
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (rectShell_add hw hu)]
    have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
    have h := thirdMaj_le_add hβ (M₁ := stepC₁ / e) (M₂ := stepC₂ / e ^ 2)
      (M₃ := stepC₃ / e ^ 3) (by positivity) (by positivity) (by positivity) (w - y) u
      (fun l => (abs_coord_le_norm u l).trans (hu.trans hrβ)) i j k
    have e1 : w - y + u = w + u - y := by abel
    rw [e1] at h
    simp only [stepMaj]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem hw]
    exact mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun w _ => stepMaj_nonneg hβ he y w i j k) _)

end Localization

/-! ### Step 1 for the smoothed indicator -/

section StepOne

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

/-- The third-derivative constant `c₃/e³ + 6 c₂ β/e² + 6 c₁ β²/e` of the smoothed indicator
(`HighDimCLT.stepSoftMaxThird_C3`; [CCK17], (23): `≲ φβ²` for `e = φ⁻¹`, `β = φ log p`). -/
noncomputable def stepC (β e : ℝ) : ℝ :=
  stepC₃ / e ^ 3 + 6 * (stepC₂ / e ^ 2) * β + 6 * (stepC₁ / e) * β ^ 2

lemma stepC_nonneg {β e : ℝ} (hβ : 0 ≤ β) (he : 0 < e) : 0 ≤ stepC β e := by
  have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
  unfold stepC; positivity

/-- **Step 1 of the proof of [CCK17], Lemma 5.1, for the smoothed indicator** (pp. 2326–2330,
bound (26) before the substitution of `ϱₙ`). Let `m(z) = smoothStep e c (F_β(z − y))`,
`0 < r ≤ β⁻¹`, and let the pairs `(aᵢ, bᵢ)` satisfy the hypotheses of
`abs_integral_sum_sub_le_loc`. If the interpolant `Z(θ) = sin θ ∑ aᵢ + cos θ ∑ bᵢ` falls in
the shell `(−c − β⁻¹ log p − 3r, −c + e + 2r]` (the event `h(Z, 2) = 1` of [CCK17], (25)) with
probability at most `ε` for every `θ ∈ [0, π/2]`, then
`|E m(∑ aᵢ) − E m(∑ bᵢ)| ≤ (π/2) (2 e¹² C Lc ε + (e⁶ + ½) C ∑ᵢ E[sᵢ³; sᵢ > r])`
with `C = stepC β e` and `sᵢ = ‖aᵢ‖ + ‖bᵢ‖`. The constants `e⁶`, `e¹²`, `π/2` are the
library's own. -/
theorem abs_integral_step_sum_sub_le {β e : ℝ} (hβ : 0 < β) (he : 0 < e) (c : ℝ)
    (y : Fin p → ℝ) {a b : Fin n → Ω → Fin p → ℝ}
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hind : iIndepFun (fun i ω => (a i ω, b i ω)) P)
    (ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P)
    (hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P)
    (ha1 : ∀ i j, ∫ ω, a i ω j ∂P = 0) (hb1 : ∀ i j, ∫ ω, b i ω j ∂P = 0)
    (hab : ∀ i j k, ∫ ω, a i ω j * b i ω k ∂P = 0)
    (h2 : ∀ i j k, ∫ ω, a i ω j * a i ω k ∂P = ∫ ω, b i ω j * b i ω k ∂P)
    {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hL : ∀ j, ∑ i, (∫ ω, |a i ω j| ^ 3 ∂P + ∫ ω, |b i ω j| ^ 3 ∂P) ≤ Lc)
    {r : ℝ} (hr : 0 < r) (hrβ : r ≤ β⁻¹) {ε : ℝ}
    (hε : ∀ θ ∈ Icc (0 : ℝ) (π / 2), P.real {ω | sin θ • ∑ i, a i ω + cos θ • ∑ i, b i ω
      ∈ rectShell y (-c - Real.log p / β - 2 * r - r) (-c + e + r + r)} ≤ ε) :
    |∫ ω, smoothStep e c (softMax β (∑ i, a i ω - y)) ∂P
        - ∫ ω, smoothStep e c (softMax β (∑ i, b i ω - y)) ∂P|
      ≤ π / 2 * (2 * rexp 6 * (rexp 6 * stepC β e) * Lc * ε
        + (rexp 6 * stepC β e + stepC β e / 2) * ∑ i,
          ∫ ω in {ω | r < ‖a i ω‖ + ‖b i ω‖}, (‖a i ω‖ + ‖b i ω‖) ^ 3 ∂P) := by
  have h := abs_integral_sum_sub_le_loc (stepSoftMaxThird hβ he c y) ha hb hind ha3 hb3 ha1
    hb1 hab h2 hLc hL hr.le (G := stepMaj β e y) (measurable_stepMaj hβ y)
    (stepMaj_nonneg hβ he y) (CG := rexp 6 * stepC β e) (fun w => (sum_stepMaj y w).le)
    (measurableSet_rectShell _ _ _) (measurableSet_rectShell _ _ _) (Real.exp_pos 6).le
    (abs_stepD3_le_indicator hβ he c y hr hrβ) (indicator_stepMaj_le hβ he y hrβ) hε
  rw [stepSoftMaxThird_C3] at h
  exact h

end StepOne

/-! ### The interpolated summands of [CCK17], Lemma 5.1 -/

section Summands

variable {ι : Type*} {Ω : Type*} {n : ℕ}

/-- The normalized sum `S_n^X = n^{-1/2} ∑ᵢ Xᵢ` ([CCK17], §2). -/
noncomputable def normSum (X : Fin n → Ω → ι → ℝ) (ω : Ω) : ι → ℝ :=
  (√(n : ℝ))⁻¹ • ∑ i, X i ω

/-- The end-point summands `n^{-1/2} (√v Xᵢ + √(1 − v) Yᵢ)` of the interpolation. -/
noncomputable def interpA (X Y : Fin n → Ω → ι → ℝ) (v : ℝ) (i : Fin n) (ω : Ω) : ι → ℝ :=
  (√(n : ℝ))⁻¹ • (√v • X i ω + √(1 - v) • Y i ω)

/-- The start-point summands `n^{-1/2} Wᵢ` of the interpolation. -/
noncomputable def interpB (W : Fin n → Ω → ι → ℝ) (i : Fin n) (ω : Ω) : ι → ℝ :=
  (√(n : ℝ))⁻¹ • W i ω

/-- The tail functional `n⁻¹ ∑ᵢ E[‖Xᵢ‖³; ‖Xᵢ‖ > T]` (sup norm). With
`T = √n / (4 φ log p)` this is [CCK17]'s `M_{n,X}(φ)`, (5), p. 2312. -/
noncomputable def tailMoment [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → ι → ℝ) (T : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, ∫ ω in {ω | T < ‖X i ω‖}, ‖X i ω‖ ^ 3 ∂P

lemma sum_interpA (X Y : Fin n → Ω → ι → ℝ) (v : ℝ) (ω : Ω) :
    ∑ i, interpA X Y v i ω = √v • normSum X ω + √(1 - v) • normSum Y ω := by
  ext j
  simp only [interpA, normSum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_interpB (W : Fin n → Ω → ι → ℝ) (ω : Ω) : ∑ i, interpB W i ω = normSum W ω := by
  simp only [interpB, normSum, Finset.smul_sum]

lemma interpA_apply (X Y : Fin n → Ω → ι → ℝ) (v : ℝ) (i : Fin n) (ω : Ω) (j : ι) :
    interpA X Y v i ω j = (√(n : ℝ))⁻¹ * (√v * X i ω j + √(1 - v) * Y i ω j) := by
  simp [interpA]

lemma interpB_apply (W : Fin n → Ω → ι → ℝ) (i : Fin n) (ω : Ω) (j : ι) :
    interpB W i ω j = (√(n : ℝ))⁻¹ * W i ω j := by
  simp [interpB]

lemma sqrt_le_one_of_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : √v ≤ 1 ∧ √(1 - v) ≤ 1 :=
  ⟨Real.sqrt_le_one.mpr hv.2, Real.sqrt_le_one.mpr (by linarith [hv.1])⟩

lemma norm_interpA_le [Fintype ι] (X Y : Fin n → Ω → ι → ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (i : Fin n)
    (ω : Ω) : ‖interpA X Y v i ω‖ ≤ (√(n : ℝ))⁻¹ * (‖X i ω‖ + ‖Y i ω‖) := by
  obtain ⟨h1, h2⟩ := sqrt_le_one_of_mem hv
  rw [interpA, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
    (mul_le_of_le_one_left (norm_nonneg _) h2)

lemma norm_interpB [Fintype ι] (W : Fin n → Ω → ι → ℝ) (i : Fin n) (ω : Ω) :
    ‖interpB W i ω‖ = (√(n : ℝ))⁻¹ * ‖W i ω‖ := by
  rw [interpB, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma abs_interpA_apply_le (X Y : Fin n → Ω → ι → ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (i : Fin n) (ω : Ω) (j : ι) :
    |interpA X Y v i ω j| ≤ (√(n : ℝ))⁻¹ * (|X i ω j| + |Y i ω j|) := by
  obtain ⟨h1, h2⟩ := sqrt_le_one_of_mem hv
  rw [interpA_apply, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1)
    (mul_le_of_le_one_left (abs_nonneg _) h2)

/-- `(x + y + z)³ ≤ 27 ∑ x³ 1{x > R}` when `x + y + z > 3R` and `x, y, z ≥ 0`: the largest of the
three exceeds `R`. -/
lemma add_add_pow_three_le_tail {x y z R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 3 * R < x + y + z) :
    (x + y + z) ^ 3 ≤ 27 * ({t : ℝ | R < t}.indicator (fun t => t ^ 3) x
      + {t : ℝ | R < t}.indicator (fun t => t ^ 3) y
      + {t : ℝ | R < t}.indicator (fun t => t ^ 3) z) := by
  have hind : ∀ t, 0 ≤ t → 0 ≤ {t : ℝ | R < t}.indicator (fun t => t ^ 3) t := fun t ht =>
    Set.indicator_nonneg (fun t _ => pow_nonneg ht 3) t
  have e1 := hind x hx; have e2 := hind y hy; have e3 := hind z hz
  have hcase : ∀ t, x ≤ t → y ≤ t → z ≤ t →
      {t : ℝ | R < t}.indicator (fun t => t ^ 3) t = t ^ 3 → (x + y + z) ^ 3 ≤ 27 * t ^ 3 := by
    intro t h1 h2 h3 _
    calc (x + y + z) ^ 3 ≤ (3 * t) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 27 * t ^ 3 := by ring
  rcases le_total y x with hyx | hxy
  · rcases le_total z x with hzx | hxz
    · have hR : R < x := by linarith
      have hi := Set.indicator_of_mem (show x ∈ {t : ℝ | R < t} from hR) (fun t => t ^ 3)
      have := hcase x le_rfl hyx hzx hi
      rw [hi]; linarith
    · have hR : R < z := by linarith
      have hi := Set.indicator_of_mem (show z ∈ {t : ℝ | R < t} from hR) (fun t => t ^ 3)
      have := hcase z hxz (hyx.trans hxz) le_rfl hi
      rw [hi]; linarith
  · rcases le_total z y with hzy | hyz
    · have hR : R < y := by linarith
      have hi := Set.indicator_of_mem (show y ∈ {t : ℝ | R < t} from hR) (fun t => t ^ 3)
      have := hcase y hxy le_rfl hzy hi
      rw [hi]; linarith
    · have hR : R < z := by linarith
      have hi := Set.indicator_of_mem (show z ∈ {t : ℝ | R < t} from hR) (fun t => t ^ 3)
      have := hcase z (hxy.trans hyz) hyz le_rfl hi
      rw [hi]; linarith

end Summands

/-! ### Moments of the interpolated summands -/

section Transfer

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X Y W : Fin n → Ω → Fin p → ℝ}

lemma measurable_interpA (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (v : ℝ)
    (i : Fin n) : Measurable (interpA X Y v i) := by
  have := hX i; have := hY i; unfold interpA; fun_prop

lemma measurable_interpB (hW : ∀ i, Measurable (W i)) (i : Fin n) :
    Measurable (interpB W i) := by
  have := hW i; unfold interpB; fun_prop

omit [IsProbabilityMeasure P] in
lemma measurable_normSum (hX : ∀ i, Measurable (X i)) : Measurable (normSum X) := by
  have : Measurable fun ω => ∑ i, X i ω := Finset.measurable_fun_sum _ fun i _ => hX i
  unfold normSum; exact this.const_smul ((√(n : ℝ))⁻¹)

lemma integral_interpA_apply (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0) (v : ℝ)
    (i : Fin n) (j : Fin p) : ∫ ω, interpA X Y v i ω j ∂P = 0 := by
  simp_rw [interpA_apply]
  rw [integral_const_mul, integral_add
    ((integrable_coord_of_pow_three (hX i) (hX3 i) j).const_mul _)
    ((integrable_coord_of_pow_three (hY i) (hY3 i) j).const_mul _), integral_const_mul,
    integral_const_mul, hX1, hY1]
  ring

omit [IsProbabilityMeasure P] in
lemma integral_interpB_apply (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0) (i : Fin n) (j : Fin p) :
    ∫ ω, interpB W i ω j ∂P = 0 := by
  simp_rw [interpB_apply]
  rw [integral_const_mul, hW1, mul_zero]

lemma integral_interpA_mul_interpB (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0) (v : ℝ) (i : Fin n) (j k : Fin p) :
    ∫ ω, interpA X Y v i ω j * interpB W i ω k ∂P = 0 := by
  have e : (fun ω => interpA X Y v i ω j * interpB W i ω k) = fun ω =>
      (√(n : ℝ))⁻¹ ^ 2 * (√v * (X i ω j * W i ω k)) + (√(n : ℝ))⁻¹ ^ 2
        * (√(1 - v) * (Y i ω j * W i ω k)) := by
    funext ω; rw [interpA_apply, interpB_apply]; ring
  have i1 := ((integrable_coord_mul_coord (hX i) (hW i) (hX3 i) (hW3 i) k j).const_mul
    √v).const_mul ((√(n : ℝ))⁻¹ ^ 2)
  have i2 := ((integrable_coord_mul_coord (hY i) (hW i) (hY3 i) (hW3 i) k j).const_mul
    √(1 - v)).const_mul ((√(n : ℝ))⁻¹ ^ 2)
  rw [e, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hXW, hYW]
  ring

lemma integral_interpA_mul_interpA (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (i : Fin n) (j k : Fin p) :
    ∫ ω, interpA X Y v i ω j * interpA X Y v i ω k ∂P
      = ∫ ω, interpB W i ω j * interpB W i ω k ∂P := by
  set c := (√(n : ℝ))⁻¹ ^ 2
  have e : (fun ω => interpA X Y v i ω j * interpA X Y v i ω k) = fun ω =>
      c * (√v * √v * (X i ω j * X i ω k)) + c * (√v * √(1 - v) * (X i ω j * Y i ω k))
        + (c * (√v * √(1 - v) * (X i ω k * Y i ω j))
          + c * (√(1 - v) * √(1 - v) * (Y i ω j * Y i ω k))) := by
    funext ω; rw [interpA_apply, interpA_apply]; ring
  have i1 := ((integrable_coord_mul_of_pow_three (hX i) (hX3 i) j k).const_mul
    (√v * √v)).const_mul c
  have i2 := ((integrable_coord_mul_coord (hX i) (hY i) (hX3 i) (hY3 i) k j).const_mul
    (√v * √(1 - v))).const_mul c
  have i3 := ((integrable_coord_mul_coord (hX i) (hY i) (hX3 i) (hY3 i) j k).const_mul
    (√v * √(1 - v))).const_mul c
  have i4 := ((integrable_coord_mul_of_pow_three (hY i) (hY3 i) j k).const_mul
    (√(1 - v) * √(1 - v))).const_mul c
  have i12 : Integrable (fun ω => c * (√v * √v * (X i ω j * X i ω k))
      + c * (√v * √(1 - v) * (X i ω j * Y i ω k))) P := i1.add i2
  have i34 : Integrable (fun ω => c * (√v * √(1 - v) * (X i ω k * Y i ω j))
      + c * (√(1 - v) * √(1 - v) * (Y i ω j * Y i ω k))) P := i3.add i4
  have eB : (fun ω => interpB W i ω j * interpB W i ω k) = fun ω => c * (W i ω j * W i ω k) := by
    funext ω; rw [interpB_apply, interpB_apply]; ring
  rw [e, eB, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4]
  simp only [integral_const_mul]
  rw [hXY, hXY, hYY, hWW, Real.mul_self_sqrt hv.1, Real.mul_self_sqrt (by linarith [hv.2])]
  ring

lemma sqrt_natCast_inv_sq (hn : 0 < n) : (√(n : ℝ))⁻¹ ^ 2 * n = 1 := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')

omit [IsProbabilityMeasure P] in
/-- The third-moment sum of the interpolated summands: `∑ᵢ (E|aᵢⱼ|³ + E|bᵢⱼ|³) ≤ 4 L/√n`
whenever `n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³ + E|Wᵢⱼ|³) ≤ L` ([CCK17], p. 2330, the bound on (31)). -/
lemma sum_integral_abs_interp_pow_three_le (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L) (j : Fin p) :
    ∑ i, (∫ ω, |interpA X Y v i ω j| ^ 3 ∂P + ∫ ω, |interpB W i ω j| ^ 3 ∂P)
      ≤ 4 * (√(n : ℝ))⁻¹ * L := by
  set s := (√(n : ℝ))⁻¹ with hs_def
  have hs0 : 0 ≤ s := by positivity
  have hcube : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i, Measurable (Z i)) →
      (∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 3) P) → ∀ i,
      Integrable (fun ω => |Z i ω j| ^ 3) P := fun hZ hZ3 i =>
    (hZ3 i).mono' (by have := hZ i; fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ j) 3)
  have hXc := hcube hX hX3; have hYc := hcube hY hY3; have hWc := hcube hW hW3
  have hA : ∀ i ω, |interpA X Y v i ω j| ^ 3 ≤ 4 * s ^ 3 * (|X i ω j| ^ 3 + |Y i ω j| ^ 3) :=
    fun i ω => by
      have h1 := abs_interpA_apply_le X Y hv i ω j
      calc |interpA X Y v i ω j| ^ 3 ≤ (s * (|X i ω j| + |Y i ω j|)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 3
        _ = s ^ 3 * (|X i ω j| + |Y i ω j|) ^ 3 := by ring
        _ ≤ s ^ 3 * (4 * (|X i ω j| ^ 3 + |Y i ω j| ^ 3)) :=
            mul_le_mul_of_nonneg_left (add_pow_three_le (abs_nonneg _) (abs_nonneg _))
              (by positivity)
        _ = _ := by ring
  have hB : ∀ i ω, |interpB W i ω j| ^ 3 = s ^ 3 * |W i ω j| ^ 3 := fun i ω => by
    rw [interpB_apply, abs_mul, abs_of_nonneg hs0, mul_pow]
  have hAi : ∀ i, Integrable (fun ω => |interpA X Y v i ω j| ^ 3) P := fun i =>
    (((hXc i).add (hYc i)).const_mul (4 * s ^ 3)).mono'
      (by have := measurable_interpA hX hY v i; fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hA i ω)
  have step : ∀ i, ∫ ω, |interpA X Y v i ω j| ^ 3 ∂P + ∫ ω, |interpB W i ω j| ^ 3 ∂P
      ≤ 4 * s ^ 3 * (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
        + ∫ ω, |W i ω j| ^ 3 ∂P) := fun i => by
    have h1 : ∫ ω, |interpA X Y v i ω j| ^ 3 ∂P
        ≤ 4 * s ^ 3 * (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P) := by
      rw [← integral_add (hXc i) (hYc i), ← integral_const_mul]
      exact integral_mono (hAi i) (((hXc i).add (hYc i)).const_mul _) (hA i)
    have h2 : ∫ ω, |interpB W i ω j| ^ 3 ∂P = s ^ 3 * ∫ ω, |W i ω j| ^ 3 ∂P := by
      simp_rw [hB]; rw [integral_const_mul]
    have h3 : 0 ≤ ∫ ω, |W i ω j| ^ 3 ∂P := integral_nonneg fun ω => by positivity
    have h4 : 0 ≤ s ^ 3 := by positivity
    rw [h2]; nlinarith
  have hsn : s ^ 3 * n = s := by
    have := sqrt_natCast_inv_sq hn
    calc s ^ 3 * n = s * (s ^ 2 * n) := by ring
      _ = s := by rw [this, mul_one]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc ∑ i, (∫ ω, |interpA X Y v i ω j| ^ 3 ∂P + ∫ ω, |interpB W i ω j| ^ 3 ∂P)
      ≤ ∑ i, 4 * s ^ 3 * (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
        + ∫ ω, |W i ω j| ^ 3 ∂P) := Finset.sum_le_sum fun i _ => step i
    _ = 4 * s ^ 3 * n * ((n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
        + ∫ ω, |W i ω j| ^ 3 ∂P)) := by
        rw [← Finset.mul_sum]; field_simp
    _ ≤ 4 * s ^ 3 * n * L := mul_le_mul_of_nonneg_left (hL j) (by positivity)
    _ = 4 * s * L := by rw [mul_assoc 4, hsn]

omit [IsProbabilityMeasure P] in
/-- The truncated third moments of the interpolated summands:
`∑ᵢ E[sᵢ³; sᵢ > r] ≤ 27 n^{-1/2} (M_X + M_Y + M_W)` with `sᵢ = ‖aᵢ‖ + ‖bᵢ‖` and the tails
taken at `T = r √n / 3` ([CCK17], (28) and the bound on `III₂`, p. 2328). -/
lemma sum_setIntegral_interp_le (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (r : ℝ) :
    ∑ i, ∫ ω in {ω | r < ‖interpA X Y v i ω‖ + ‖interpB W i ω‖},
        (‖interpA X Y v i ω‖ + ‖interpB W i ω‖) ^ 3 ∂P
      ≤ 27 * (√(n : ℝ))⁻¹ * (tailMoment P X (r * √(n : ℝ) / 3)
        + tailMoment P Y (r * √(n : ℝ) / 3) + tailMoment P W (r * √(n : ℝ) / 3)) := by
  set s := (√(n : ℝ))⁻¹ with hs_def
  set T := r * √(n : ℝ) / 3 with hT_def
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hs0 : 0 < s := inv_pos.2 hsq
  set ind : (Fin n → Ω → Fin p → ℝ) → Fin n → Ω → ℝ := fun Z i =>
    {ω | T < ‖Z i ω‖}.indicator fun ω => ‖Z i ω‖ ^ 3 with hind_def
  have hindi : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i, Measurable (Z i)) →
      (∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 3) P) → ∀ i, Integrable (ind Z i) P :=
    fun hZ hZ3 i => (hZ3 i).indicator (measurableSet_lt measurable_const (hZ i).norm)
  have hindint : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i, Measurable (Z i)) → ∀ i,
      ∫ ω, ind Z i ω ∂P = ∫ ω in {ω | T < ‖Z i ω‖}, ‖Z i ω‖ ^ 3 ∂P :=
    fun hZ i => integral_indicator (measurableSet_lt measurable_const (hZ i).norm)
  have hpt : ∀ i ω, {ω | r < ‖interpA X Y v i ω‖ + ‖interpB W i ω‖}.indicator
      (fun ω => (‖interpA X Y v i ω‖ + ‖interpB W i ω‖) ^ 3) ω
      ≤ 27 * s ^ 3 * (ind X i ω + ind Y i ω + ind W i ω) := by
    intro i ω
    have hi0 : 0 ≤ ind X i ω + ind Y i ω + ind W i ω := by
      simp only [ind]
      have := Set.indicator_nonneg (s := {ω | T < ‖X i ω‖})
        (f := fun ω => ‖X i ω‖ ^ 3) (fun ω _ => by positivity) ω
      have := Set.indicator_nonneg (s := {ω | T < ‖Y i ω‖})
        (f := fun ω => ‖Y i ω‖ ^ 3) (fun ω _ => by positivity) ω
      have := Set.indicator_nonneg (s := {ω | T < ‖W i ω‖})
        (f := fun ω => ‖W i ω‖ ^ 3) (fun ω _ => by positivity) ω
      linarith
    by_cases hω : r < ‖interpA X Y v i ω‖ + ‖interpB W i ω‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω | r < ‖interpA X Y v i ω‖
        + ‖interpB W i ω‖} from hω)]
      have hle : ‖interpA X Y v i ω‖ + ‖interpB W i ω‖
          ≤ s * (‖X i ω‖ + ‖Y i ω‖ + ‖W i ω‖) := by
        have := norm_interpA_le X Y hv i ω
        rw [norm_interpB]; nlinarith
      have h3T : 3 * T < ‖X i ω‖ + ‖Y i ω‖ + ‖W i ω‖ := by
        have : r < s * (‖X i ω‖ + ‖Y i ω‖ + ‖W i ω‖) := hω.trans_le hle
        have e : 3 * T = r * √(n : ℝ) := by rw [hT_def]; ring
        rw [e]
        rw [hs_def, inv_mul_eq_div, lt_div_iff₀ hsq] at this
        exact this
      have htail := add_add_pow_three_le_tail (norm_nonneg (X i ω)) (norm_nonneg (Y i ω))
        (norm_nonneg (W i ω)) h3T
      have hind_eq : ∀ Z : Fin n → Ω → Fin p → ℝ,
          {t : ℝ | T < t}.indicator (fun t => t ^ 3) ‖Z i ω‖ = ind Z i ω := fun Z => by
        simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hind_eq X, hind_eq Y, hind_eq W] at htail
      calc (‖interpA X Y v i ω‖ + ‖interpB W i ω‖) ^ 3
          ≤ (s * (‖X i ω‖ + ‖Y i ω‖ + ‖W i ω‖)) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3
        _ = s ^ 3 * (‖X i ω‖ + ‖Y i ω‖ + ‖W i ω‖) ^ 3 := by ring
        _ ≤ s ^ 3 * (27 * (ind X i ω + ind Y i ω + ind W i ω)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | r < ‖interpA X Y v i ω‖
        + ‖interpB W i ω‖} from hω)]
      positivity
  have hXi := hindi hX hX3; have hYi := hindi hY hY3; have hWi := hindi hW hW3
  have hsum : ∀ i, Integrable (fun ω => ind X i ω + ind Y i ω + ind W i ω) P := fun i =>
    ((hXi i).add (hYi i)).add (hWi i)
  have hsn : s ^ 3 * n = s := by
    have := sqrt_natCast_inv_sq hn
    calc s ^ 3 * n = s * (s ^ 2 * n) := by ring
      _ = s := by rw [this, mul_one]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc ∑ i, ∫ ω in {ω | r < ‖interpA X Y v i ω‖ + ‖interpB W i ω‖},
        (‖interpA X Y v i ω‖ + ‖interpB W i ω‖) ^ 3 ∂P
      ≤ ∑ i, 27 * s ^ 3 * (∫ ω, ind X i ω ∂P + ∫ ω, ind Y i ω ∂P + ∫ ω, ind W i ω ∂P) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hms : MeasurableSet {ω | r < ‖interpA X Y v i ω‖ + ‖interpB W i ω‖} :=
          measurableSet_lt measurable_const
            ((measurable_interpA hX hY v i).norm.add (measurable_interpB hW i).norm)
        have hXY : Integrable (fun ω => ind X i ω + ind Y i ω) P := (hXi i).add (hYi i)
        rw [← integral_indicator hms, ← integral_add (hXi i) (hYi i),
          ← integral_add hXY (hWi i), ← integral_const_mul]
        exact integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg
          (fun ω _ => by positivity) ω) ((hsum i).const_mul _) (ae_of_all _ (hpt i))
    _ = 27 * s ^ 3 * n * (tailMoment P X T + tailMoment P Y T + tailMoment P W T) := by
        simp only [tailMoment, ← hindint hX, ← hindint hY, ← hindint hW]
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        field_simp
    _ = 27 * s * (tailMoment P X T + tailMoment P Y T + tailMoment P W T) := by
        rw [mul_assoc 27, hsn]

omit [IsProbabilityMeasure P] in
/-- The third-moment bound `L` is nonnegative. -/
lemma nonneg_of_thirdMoment_le [NeZero p] {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L) : 0 ≤ L := by
  refine le_trans ?_ (hL 0)
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => ?_)
  have : 0 ≤ ∫ ω, |X i ω 0| ^ 3 ∂P := integral_nonneg fun ω => by positivity
  have : 0 ≤ ∫ ω, |Y i ω 0| ^ 3 ∂P := integral_nonneg fun ω => by positivity
  have : 0 ≤ ∫ ω, |W i ω 0| ^ 3 ∂P := integral_nonneg fun ω => by positivity
  linarith

/-- A modulus `A √ℓ` (`ℓ > 0`) bounding a nonnegative quantity is nonnegative. -/
lemma nonneg_of_le_mul_sqrt {A ℓ d : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d) (h : d ≤ A * √ℓ * 1) :
    0 ≤ A := by
  by_contra hA
  have := mul_neg_of_neg_of_pos (not_le.1 hA) (Real.sqrt_pos.2 hℓ)
  linarith

/-- The orthant anti-concentration hypothesis forces `A ≥ 0`. -/
lemma nonneg_of_antiConc {Z : Ω → Fin p → ℝ} {A ℓ : ℝ} (hℓ : 0 < ℓ)
    (hac : ∀ (y : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, Z ω j ≤ y j + t} - P.real {ω | ∀ j, Z ω j ≤ y j} ≤ A * √ℓ * t) :
    0 ≤ A := by
  refine nonneg_of_le_mul_sqrt hℓ ?_ (hac 0 1 zero_le_one)
  exact sub_nonneg.2 (measureReal_mono fun ω h j => (h j).trans (by simp))

/-- The rectangle anti-concentration hypothesis forces `A ≥ 0`. -/
lemma nonneg_of_antiConcRect {Z : Ω → Fin p → ℝ} {A ℓ : ℝ} (hℓ : 0 < ℓ)
    (hac : ∀ (a b : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ Z ω j ∧ Z ω j ≤ b j + t}
        - P.real {ω | ∀ j, a j ≤ Z ω j ∧ Z ω j ≤ b j} ≤ A * √ℓ * t) :
    0 ≤ A := by
  refine nonneg_of_le_mul_sqrt hℓ ?_ (hac 0 0 1 zero_le_one)
  exact sub_nonneg.2 (measureReal_mono fun ω h j =>
    ⟨by linarith [(h j).1], by linarith [(h j).2]⟩)

end Transfer

/-! ### The key lemma -/

section KeyLemma

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The interpolation distance `ϱₙ` of [CCK17], §5, p. 2322:
`sup_{y ∈ ℝᵖ, v ∈ [0,1]} |P(√v S^X + √(1 − v) S^Y ≤ y) − P(S^Y ≤ y)|`. This is [CCK17]'s `ϱₙ`
when `S^Y` is independent of `S^X`, as assumed there; the results below do not require that
independence (only the hypotheses stated), so they hold for this formula in general. -/
noncomputable def rhoInterp (P : Measure Ω) (X Y : Fin n → Ω → Fin p → ℝ) : ℝ :=
  ⨆ q : (Fin p → ℝ) × Icc (0 : ℝ) 1,
    |P.real {ω | ∀ j, (√(q.2 : ℝ) • normSum X ω + √(1 - (q.2 : ℝ)) • normSum Y ω) j ≤ q.1 j}
      - P.real {ω | ∀ j, normSum Y ω j ≤ q.1 j}|

lemma abs_measureReal_sub_le_one [IsProbabilityMeasure P] (A B : Set Ω) :
    |P.real A - P.real B| ≤ 1 := by
  have := measureReal_nonneg (μ := P) (s := A); have := measureReal_le_one (μ := P) (s := A)
  have := measureReal_nonneg (μ := P) (s := B); have := measureReal_le_one (μ := P) (s := B)
  rw [abs_le]; constructor <;> linarith

lemma abs_sub_le_rhoInterp [IsProbabilityMeasure P] (X Y : Fin n → Ω → Fin p → ℝ)
    (y : Fin p → ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |P.real {ω | ∀ j, (√v • normSum X ω + √(1 - v) • normSum Y ω) j ≤ y j}
      - P.real {ω | ∀ j, normSum Y ω j ≤ y j}| ≤ rhoInterp P X Y :=
  le_ciSup (f := fun q : (Fin p → ℝ) × Icc (0 : ℝ) 1 =>
    |P.real {ω | ∀ j, (√(q.2 : ℝ) • normSum X ω + √(1 - (q.2 : ℝ)) • normSum Y ω) j ≤ q.1 j}
      - P.real {ω | ∀ j, normSum Y ω j ≤ q.1 j}|)
    ⟨1, by rintro _ ⟨q, rfl⟩; exact abs_measureReal_sub_le_one _ _⟩ (y, ⟨v, hv⟩)

lemma rhoInterp_nonneg : 0 ≤ rhoInterp P X Y := Real.iSup_nonneg fun _ => abs_nonneg _

lemma rhoInterp_le_one [IsProbabilityMeasure P] : rhoInterp P X Y ≤ 1 := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact ciSup_le fun _ => abs_measureReal_sub_le_one _ _

omit [MeasurableSpace Ω] in
lemma slepian_normSum_eq (v θ : ℝ) (ω : Ω) :
    sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω
      = (sin θ * √v) • normSum X ω + (sin θ * √(1 - v)) • normSum Y ω
        + cos θ • normSum W ω := by
  rw [sum_interpA, sum_interpB, smul_add, smul_smul, smul_smul]

/-- **The interpolant has the law of a point of the family defining `ϱₙ`** ([CCK17], p. 2330:
`Z =ᵈ n^{-1/2} ∑ (√(tv) Xᵢ + √(1 − tv) Yᵢ)`, here with `t = sin² θ`). The hypothesis `hlaw` is
the Gaussian stability `γ S^Y + δ S^W =ᵈ √(γ² + δ²) S^Y` jointly with `S^X`. -/
lemma measureReal_slepian_eq [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (π / 2))
    {S : Set (Fin p → ℝ)} (hS : MeasurableSet S) :
    P.real {ω | sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω ∈ S}
      = P.real {ω | √(sin θ ^ 2 * v) • normSum X ω
          + √(1 - sin θ ^ 2 * v) • normSum Y ω ∈ S} := by
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hSX := measurable_normSum hX
  have hSY := measurable_normSum hY
  have hSW := measurable_normSum hW
  have e2 : √(sin θ ^ 2 * v) = sin θ * √v := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin]
  have e3 : √((sin θ * √(1 - v)) ^ 2 + cos θ ^ 2) = √(1 - sin θ ^ 2 * v) := by
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith [hv.2])]
    linear_combination sin_sq_add_cos_sq θ
  have hf : Measurable fun ω => (sin θ * √v) • normSum X ω + (sin θ * √(1 - v)) • normSum Y ω
      + cos θ • normSum W ω := by fun_prop
  have hg : Measurable fun ω => (sin θ * √v) • normSum X ω
      + √((sin θ * √(1 - v)) ^ 2 + cos θ ^ 2) • normSum Y ω := by fun_prop
  calc P.real {ω | sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω ∈ S}
      = P.real ((fun ω => (sin θ * √v) • normSum X ω + (sin θ * √(1 - v)) • normSum Y ω
          + cos θ • normSum W ω) ⁻¹' S) := by
        congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, slepian_normSum_eq]
    _ = (P.map fun ω => (sin θ * √v) • normSum X ω + (sin θ * √(1 - v)) • normSum Y ω
          + cos θ • normSum W ω).real S := (map_measureReal_apply hf hS).symm
    _ = (P.map fun ω => (sin θ * √v) • normSum X ω
          + √((sin θ * √(1 - v)) ^ 2 + cos θ ^ 2) • normSum Y ω).real S := by rw [hlaw]
    _ = _ := by
        rw [map_measureReal_apply hg hS, e3, e2]
        rfl

omit [MeasurableSpace Ω] in
lemma preimage_rectShell {Z : Ω → Fin p → ℝ} (y : Fin p → ℝ) (lo hi : ℝ) :
    {ω | Z ω ∈ rectShell y lo hi}
      = {ω | ∀ j, Z ω j ≤ y j + hi} \ {ω | ∀ j, Z ω j ≤ y j + lo} := rfl

lemma measureReal_rectShell [IsProbabilityMeasure P] {Z : Ω → Fin p → ℝ} (hZ : Measurable Z)
    (y : Fin p → ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    P.real {ω | Z ω ∈ rectShell y lo hi}
      = P.real {ω | ∀ j, Z ω j ≤ y j + hi} - P.real {ω | ∀ j, Z ω j ≤ y j + lo} := by
  rw [preimage_rectShell]
  refine measureReal_sdiff (fun ω hω j => (hω j).trans (by linarith)) ?_
  exact hZ (measurableSet_le_all fun j => y j + lo)

/-- The bound `E h(Z, 2) ≤ 2 ϱₙ + L_ac (hi − lo)` of [CCK17], p. 2330, for the shell
`(lo, hi]`, where `L_ac` is a linear anti-concentration modulus of `S^Y` (by Nazarov's inequality,
[CCK17], Lemma A.1, `L_ac ≲ √(log p)`). -/
lemma measureReal_slepian_rectShell_le [IsProbabilityMeasure P] (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {Lac : ℝ} (hac : ∀ (y : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, normSum Y ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}
        ≤ Lac * t)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (π / 2))
    (y : Fin p → ℝ) {lo hi : ℝ} (h : lo ≤ hi) :
    P.real {ω | sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω
      ∈ rectShell y lo hi} ≤ 2 * rhoInterp P X Y + Lac * (hi - lo) := by
  have hZm : Measurable fun ω => sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω := by
    have h1 : Measurable fun ω => ∑ i, interpA X Y v i ω :=
      Finset.measurable_fun_sum _ fun i _ => measurable_interpA hX hY v i
    have h2 : Measurable fun ω => ∑ i, interpB W i ω :=
      Finset.measurable_fun_sum _ fun i _ => measurable_interpB hW i
    exact (h1.const_smul (sin θ)).add (h2.const_smul (cos θ))
  have hv' : sin θ ^ 2 * v ∈ Icc (0 : ℝ) 1 := ⟨by have := hv.1; positivity,
    by nlinarith [sin_sq_le_one θ, hv.1, hv.2, sq_nonneg (sin θ)]⟩
  rw [measureReal_rectShell hZm y h]
  have hlaw' : ∀ y' : Fin p → ℝ, P.real {ω | ∀ j,
      (sin θ • ∑ i, interpA X Y v i ω + cos θ • ∑ i, interpB W i ω) j ≤ y' j}
      = P.real {ω | ∀ j, (√(sin θ ^ 2 * v) • normSum X ω
          + √(1 - sin θ ^ 2 * v) • normSum Y ω) j ≤ y' j} := fun y' =>
    measureReal_slepian_eq hX hY hW hlaw hv hθ (measurableSet_le_all y')
  have h1 := abs_sub_le_rhoInterp (P := P) X Y (fun j => y j + hi) hv'
  have h2 := abs_sub_le_rhoInterp (P := P) X Y (fun j => y j + lo) hv'
  have h3 := hac (fun j => y j + lo) (hi - lo) (by linarith)
  have e : ∀ j, y j + lo + (hi - lo) = y j + hi := fun j => by ring
  simp only [e] at h3
  rw [hlaw' (fun j => y j + hi), hlaw' (fun j => y j + lo)]
  rw [abs_le] at h1 h2
  linarith [h1.2, h2.1]

end KeyLemma

/-! ### Lemma 5.1 with explicit constants -/

section KeyLemmaMain

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The explicit right-hand side of `abs_rect_interp_sub_le`. -/
noncomputable def keyBound (n : ℕ) (L ϱ Lac M β e r logp : ℝ) : ℝ :=
  π / 2 * (2 * rexp 6 * (rexp 6 * stepC β e) * (4 * (√(n : ℝ))⁻¹ * L)
      * (2 * ϱ + Lac * (e + logp / β + 5 * r))
    + (rexp 6 * stepC β e + stepC β e / 2) * (27 * (√(n : ℝ))⁻¹ * M))
  + Lac * (logp / β + e)

/-- **[CCK17], Lemma 5.1, with explicit constants** (statement p. 2322, proof pp. 2325–2331).
Let `X₁, …, Xₙ`, `Y₁, …, Yₙ`, `W₁, …, Wₙ` be random vectors in `ℝᵖ` such that the triples
`(Xᵢ, Yᵢ, Wᵢ)` are independent across `i`, with finite third moments, centered, with
`E[Xᵢⱼ Yᵢₖ] = E[Xᵢⱼ Wᵢₖ] = E[Yᵢⱼ Wᵢₖ] = 0` and `E[Yᵢⱼ Yᵢₖ] = E[Wᵢⱼ Wᵢₖ] = E[Xᵢⱼ Xᵢₖ]`.
Assume the Gaussian-type stability `hlaw` (`α S^X + γ S^Y + δ S^W =ᵈ α S^X + √(γ² + δ²) S^Y`;
true when `Y, W` are independent centered Gaussian copies independent of `X`) and that `S^Y`
has the linear anti-concentration modulus `L_ac` on rectangle increments (by Nazarov's inequality,
[CCK17], Lemma A.1, `L_ac ≲ √(log p)` under `Var S^Y_j ≥ b`). Let
`n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³ + E|Wᵢⱼ|³) ≤ L` for all `j`. Then for `β, e > 0`, `0 < r ≤ β⁻¹`,
all `y ∈ ℝᵖ` and `v ∈ [0, 1]`,
`|P(√v S^X + √(1 − v) S^Y ≤ y) − P(S^Y ≤ y)| ≤ keyBound n L ϱₙ L_ac M β e r (log p)`, where
`ϱₙ = rhoInterp P X Y` and `M` is the sum of the tail functionals of `X, Y, W` at
`T = r √n / 3`. With `e = φ⁻¹`, `β = φ log p` and `r = 3/(4β)` (so `T = √n/(4 φ log p)`, the
threshold of [CCK17], (5)) this is the inequality of Lemma 5.1; see
`rhoInterp_le_of_phi`. The constants are the library's own. -/
theorem abs_rect_interp_sub_le (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {Lac : ℝ} (hac : ∀ (y : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, normSum Y ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}
        ≤ Lac * t)
    {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    {β e : ℝ} (hβ : 0 < β) (he : 0 < e) {r : ℝ} (hr : 0 < r) (hrβ : r ≤ β⁻¹)
    (y : Fin p → ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |P.real {ω | ∀ j, (√v • normSum X ω + √(1 - v) • normSum Y ω) j ≤ y j}
      - P.real {ω | ∀ j, normSum Y ω j ≤ y j}|
      ≤ keyBound n L (rhoInterp P X Y) Lac (tailMoment P X (r * √(n : ℝ) / 3)
          + tailMoment P Y (r * √(n : ℝ) / 3) + tailMoment P W (r * √(n : ℝ) / 3))
          β e r (Real.log p) := by
  set s := (√(n : ℝ))⁻¹ with hs_def
  have hs0 : 0 ≤ s := by positivity
  set a := interpA X Y v
  set b := interpB W
  have ha : ∀ i, Measurable (a i) := measurable_interpA hX hY v
  have hb : ∀ i, Measurable (b i) := measurable_interpB hW
  have hind' : iIndepFun (fun i ω => (a i ω, b i ω)) P := by
    have := hind.comp (fun _ q => (s • (√v • q.1 + √(1 - v) • q.2.1), s • q.2.2))
      (fun _ => by fun_prop)
    exact this
  have ha3 : ∀ i, Integrable (fun ω => ‖a i ω‖ ^ 3) P := fun i =>
    ((((hX3 i).add (hY3 i)).const_mul (4 * s ^ 3))).mono'
      ((ha i).norm.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc ‖a i ω‖ ^ 3 ≤ (s * (‖X i ω‖ + ‖Y i ω‖)) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_interpA_le X Y hv i ω) 3
          _ = s ^ 3 * (‖X i ω‖ + ‖Y i ω‖) ^ 3 := by ring
          _ ≤ s ^ 3 * (4 * (‖X i ω‖ ^ 3 + ‖Y i ω‖ ^ 3)) :=
              mul_le_mul_of_nonneg_left (add_pow_three_le (norm_nonneg _) (norm_nonneg _))
                (by positivity)
          _ = _ := by simp only [Pi.add_apply]; ring)
  have hb3 : ∀ i, Integrable (fun ω => ‖b i ω‖ ^ 3) P := fun i => by
    have e : (fun ω => ‖b i ω‖ ^ 3) = fun ω => s ^ 3 * ‖W i ω‖ ^ 3 := by
      funext ω; simp only [b]; rw [norm_interpB, mul_pow]
    rw [e]; exact (hW3 i).const_mul _
  have ha1 := integral_interpA_apply hX hY hX3 hY3 hX1 hY1 v
  have hb1 := integral_interpB_apply hW1 (P := P)
  have hab := integral_interpA_mul_interpB hX hY hW hX3 hY3 hW3 hXW hYW v
  have h2 := integral_interpA_mul_interpA hX hY hX3 hY3 hXY hYY hWW hv
  have hL0 : 0 ≤ L := nonneg_of_thirdMoment_le hL
  have hLc : 0 ≤ 4 * s * L := by positivity
  have hL' := sum_integral_abs_interp_pow_three_le hn hX hY hW hX3 hY3 hW3 hv hL
  -- the tail term
  set M := tailMoment P X (r * √(n : ℝ) / 3) + tailMoment P Y (r * √(n : ℝ) / 3)
    + tailMoment P W (r * √(n : ℝ) / 3) with hM_def
  have hMc := sum_setIntegral_interp_le hn hX hY hW hX3 hY3 hW3 hv r (P := P)
  -- the smooth comparison for both shifts
  set ϱ := rhoInterp P X Y
  set D := keyBound n L ϱ Lac M β e r (Real.log p) - Lac * (Real.log p / β + e) with hD_def
  have hstep : ∀ c : ℝ, |∫ ω, smoothStep e c (softMax β (∑ i, a i ω - y)) ∂P
      - ∫ ω, smoothStep e c (softMax β (∑ i, b i ω - y)) ∂P| ≤ D := by
    intro c
    have hε : ∀ θ ∈ Icc (0 : ℝ) (π / 2), P.real {ω | sin θ • ∑ i, a i ω + cos θ • ∑ i, b i ω
        ∈ rectShell y (-c - Real.log p / β - 2 * r - r) (-c + e + r + r)}
        ≤ 2 * ϱ + Lac * (e + Real.log p / β + 5 * r) := by
      intro θ hθ
      have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      have hlh : -c - Real.log p / β - 2 * r - r ≤ -c + e + r + r := by
        have : 0 ≤ Real.log p / β := div_nonneg hlogp hβ.le
        linarith
      have := measureReal_slepian_rectShell_le hX hY hW hlaw hac hv hθ y hlh
      have e1 : -c + e + r + r - (-c - Real.log p / β - 2 * r - r) = e + Real.log p / β + 5 * r :=
        by ring
      rwa [e1] at this
    have h := abs_integral_step_sum_sub_le hβ he c y ha hb hind' ha3 hb3 ha1 hb1 hab h2 hLc
      (fun j => hL' j) hr hrβ hε
    refine h.trans ?_
    have hC : 0 ≤ stepC β e := stepC_nonneg hβ.le he
    have hcoef : 0 ≤ rexp 6 * stepC β e + stepC β e / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hMc hcoef
    simp only [hD_def, keyBound]
    have hpi : 0 < π / 2 := by positivity
    nlinarith
  -- equal laws of `S^W` and `S^Y`
  have hWY : P.map (normSum W) = P.map (normSum Y) := by
    have h := hlaw 0 0 1
    simp only [zero_smul, zero_add, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow, Real.sqrt_one] at h
    exact h
  have hSX := measurable_normSum hX
  have hSY := measurable_normSum hY
  have hSW := measurable_normSum hW
  set V : Ω → Fin p → ℝ := fun ω => √v • normSum X ω + √(1 - v) • normSum Y ω with hV_def
  have hVm : Measurable V := (hSX.const_smul (√v)).add (hSY.const_smul (√(1 - v)))
  have hVa : ∀ ω, ∑ i, a i ω = V ω := fun ω => sum_interpA X Y v ω
  have hWb : ∀ ω, ∑ i, b i ω = normSum W ω := fun ω => sum_interpB W ω
  have hcont : ∀ c : ℝ, Continuous fun w : Fin p → ℝ => smoothStep e c (softMax β (w - y)) :=
    fun c => (continuous_smoothStep e c).comp ((continuous_softMax hβ.ne').comp
      (continuous_id.sub continuous_const))
  have hD : ∀ c : ℝ, |∫ w, smoothStep e c (softMax β (w - y)) ∂(P.map V)
      - ∫ w, smoothStep e c (softMax β (w - y)) ∂(P.map (normSum Y))| ≤ D := by
    intro c
    rw [← hWY, integral_map hVm.aemeasurable (hcont c).aestronglyMeasurable,
      integral_map hSW.aemeasurable (hcont c).aestronglyMeasurable]
    have := hstep c
    simp only [hVa, hWb] at this
    exact this
  set t := Real.log p / β + e
  have ht : 0 ≤ t := by
    have := Real.log_natCast_nonneg p
    have := div_nonneg this hβ.le
    positivity
  have hρ₁ : (P.map (normSum Y)).real {w | ∀ j, w j ≤ y j + t}
      - (P.map (normSum Y)).real {w | ∀ j, w j ≤ y j} ≤ Lac * t := by
    rw [map_measureReal_apply hSY (measurableSet_le_all _),
      map_measureReal_apply hSY (measurableSet_le_all _)]
    exact hac y t ht
  have hρ₂ : (P.map (normSum Y)).real {w | ∀ j, w j ≤ y j}
      - (P.map (normSum Y)).real {w | ∀ j, w j ≤ y j - t} ≤ Lac * t := by
    rw [map_measureReal_apply hSY (measurableSet_le_all _),
      map_measureReal_apply hSY (measurableSet_le_all _)]
    have := hac (fun j => y j - t) t ht
    simp only [sub_add_cancel] at this
    exact this
  have h := abs_measureReal_rect_sub_le (P.map V) (P.map (normSum Y)) hβ he y
    (hD (-(Real.log p / β))) (hD e) hρ₁ hρ₂
  rw [map_measureReal_apply hVm (measurableSet_le_all _),
    map_measureReal_apply hSY (measurableSet_le_all _)] at h
  calc _ = |P.real (V ⁻¹' {w | ∀ j, w j ≤ y j})
        - P.real (normSum Y ⁻¹' {w | ∀ j, w j ≤ y j})| := rfl
    _ ≤ D + Lac * t := h
    _ = _ := by simp only [hD_def, t]; ring

end KeyLemmaMain

/-! ### Lemma 5.1 in the form of [CCK17] and Theorem 2.1 for orthants -/

section PaperForm

/-- The library's explicit constant for [CCK17], Lemma 5.1:
`K(A) = 100 e¹² (c₃ + 6 c₂ + 6 c₁ + 1) (A + 1)`, where `A √(log p)` is the anti-concentration
modulus of `S^Y` (by Nazarov's inequality `A ≤ (√2 + 2)/√b`). [CCK17] only asserts the
existence of a constant depending on `b`. -/
noncomputable def keyConst (A : ℝ) : ℝ :=
  100 * rexp 12 * (stepC₃ + 6 * stepC₂ + 6 * stepC₁ + 1) * (A + 1)

lemma one_le_keyConst {A : ℝ} (hA : 0 ≤ A) : 1 ≤ keyConst A := by
  have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
  have h12 : 1 ≤ rexp 12 := Real.one_le_exp (by norm_num)
  unfold keyConst
  have : 1 ≤ stepC₃ + 6 * stepC₂ + 6 * stepC₁ + 1 := by linarith
  have : 1 ≤ A + 1 := by linarith
  have : 1 ≤ 100 * rexp 12 := by linarith
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

lemma stepC_phi_le {φ ℓ : ℝ} (hφ : 0 < φ) (hℓ : 1 ≤ ℓ) :
    stepC (φ * ℓ) φ⁻¹ ≤ (stepC₃ + 6 * stepC₂ + 6 * stepC₁) * φ ^ 3 * ℓ ^ 2 := by
  have := stepC₁_nonneg; have := stepC₂_nonneg; have := stepC₃_nonneg
  have e : stepC (φ * ℓ) φ⁻¹
      = stepC₃ * φ ^ 3 + 6 * stepC₂ * φ ^ 3 * ℓ + 6 * stepC₁ * φ ^ 3 * ℓ ^ 2 := by
    unfold stepC; field_simp
  rw [e]
  have h1 : ℓ ≤ ℓ ^ 2 := by nlinarith
  have h0 : 1 ≤ ℓ ^ 2 := by nlinarith
  have hφ3 : 0 < φ ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
    stepC₂_nonneg) hφ3.le), mul_le_mul_of_nonneg_left h0 (mul_nonneg stepC₃_nonneg hφ3.le)]

lemma keyConst_bounds {A : ℝ} (hA : 0 ≤ A) :
    8 * π * rexp 12 * (stepC₃ + 6 * stepC₂ + 6 * stepC₁) ≤ keyConst A ∧
    24 * π * rexp 12 * (stepC₃ + 6 * stepC₂ + 6 * stepC₁) * A ≤ keyConst A ∧
    54 * rexp 12 * (stepC₃ + 6 * stepC₂ + 6 * stepC₁) ≤ keyConst A ∧
    2 * A ≤ keyConst A := by
  have hc1 := stepC₁_nonneg; have hc2 := stepC₂_nonneg; have hc3 := stepC₃_nonneg
  have hK : keyConst A = 100 * rexp 12 * (stepC₃ + 6 * stepC₂ + 6 * stepC₁ + 1) * (A + 1) :=
    rfl
  have hc : 0 ≤ stepC₃ + 6 * stepC₂ + 6 * stepC₁ := by positivity
  generalize stepC₃ + 6 * stepC₂ + 6 * stepC₁ = c at *
  generalize keyConst A = K at *
  have hE : 1 ≤ rexp 12 := Real.one_le_exp (by norm_num)
  generalize rexp 12 = E at *
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hEc : 0 ≤ E * c := by positivity
  have hEcA : 0 ≤ E * c * A := by positivity
  have hEA : A ≤ E * A := by nlinarith
  have hKe : K = 100 * (E * c * A) + 100 * (E * c) + 100 * (E * A) + 100 * E := by
    rw [hK]; ring
  have p1 : π * (E * c) ≤ 4 * (E * c) := mul_le_mul_of_nonneg_right hpi hEc
  have p2 : π * (E * c * A) ≤ 4 * (E * c * A) := mul_le_mul_of_nonneg_right hpi hEcA
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 8 * π * E * c = 8 * (π * (E * c)) := by ring
    rw [this]; linarith
  · have : 24 * π * E * c * A = 24 * (π * (E * c * A)) := by ring
    rw [this]; linarith
  · have : 54 * E * c = 54 * (E * c) := by ring
    rw [this]; linarith
  · linarith

/-- The explicit bound of `abs_rect_interp_sub_le` at `e = φ⁻¹`, `β = φ log p`,
`r = 3/(4β)` and `L_ac = A √(log p)` has the form of [CCK17], Lemma 5.1. -/
lemma keyBound_le_keyConst {n : ℕ} (hn : 0 < n) {ℓ φ A L ϱ M : ℝ} (hℓ : 1 ≤ ℓ) (hφ : 0 < φ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hϱ : 0 ≤ ϱ) (hM : 0 ≤ M) :
    keyBound n L ϱ (A * √ℓ) M (φ * ℓ) φ⁻¹ (3 / (4 * (φ * ℓ))) ℓ
      ≤ keyConst A * (φ ^ 2 * ℓ ^ 2 / √(n : ℝ) * (φ * L * ϱ + L * √ℓ + φ * M) + √ℓ / φ) := by
  have hc1 := stepC₁_nonneg; have hc2 := stepC₂_nonneg; have hc3 := stepC₃_nonneg
  have hℓ0 : 0 < ℓ := by linarith
  have hφ' : φ ≠ 0 := hφ.ne'
  have hCle : stepC (φ * ℓ) φ⁻¹ ≤ (stepC₃ + 6 * stepC₂ + 6 * stepC₁) * φ ^ 3 * ℓ ^ 2 :=
    stepC_phi_le hφ hℓ
  have hC0 : 0 ≤ stepC (φ * ℓ) φ⁻¹ := stepC_nonneg (by positivity) (inv_pos.2 hφ)
  have hw : φ⁻¹ + ℓ / (φ * ℓ) + 5 * (3 / (4 * (φ * ℓ))) ≤ 6 / φ := by
    have e1 : ℓ / (φ * ℓ) = φ⁻¹ := by field_simp
    have e2 : 3 / (4 * (φ * ℓ)) ≤ 3 / (4 * φ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have e3 : φ⁻¹ + φ⁻¹ + 5 * (3 / (4 * φ)) = (23 / 4) / φ := by field_simp; ring
    have e4 : (23 / 4) / φ ≤ 6 / φ := div_le_div_of_nonneg_right (by norm_num) hφ.le
    rw [e1]; linarith
  have hw0 : 0 ≤ φ⁻¹ + ℓ / (φ * ℓ) + 5 * (3 / (4 * (φ * ℓ))) := by positivity
  have hlast : ℓ / (φ * ℓ) + φ⁻¹ = 2 / φ := by field_simp; ring
  have he6 : rexp 6 * rexp 6 = rexp 12 := by rw [← Real.exp_add]; norm_num
  have he6' : rexp 6 + 1 / 2 ≤ rexp 12 := by
    have h1 : 2 ≤ rexp 6 := by have := Real.add_one_le_exp 6; linarith
    nlinarith
  have hlhs : keyBound n L ϱ (A * √ℓ) M (φ * ℓ) φ⁻¹ (3 / (4 * (φ * ℓ))) ℓ
      = 4 * π * (rexp 6 * rexp 6) * stepC (φ * ℓ) φ⁻¹ * (√(n : ℝ))⁻¹ * L * (2 * ϱ)
        + 4 * π * (rexp 6 * rexp 6) * stepC (φ * ℓ) φ⁻¹ * (√(n : ℝ))⁻¹ * L
          * (A * √ℓ * (φ⁻¹ + ℓ / (φ * ℓ) + 5 * (3 / (4 * (φ * ℓ)))))
        + π / 2 * (rexp 6 + 1 / 2) * stepC (φ * ℓ) φ⁻¹ * 27 * (√(n : ℝ))⁻¹ * M
        + A * √ℓ * (2 / φ) := by
    unfold keyBound; rw [hlast]; ring
  have hrhs : φ ^ 2 * ℓ ^ 2 / √(n : ℝ) * (φ * L * ϱ + L * √ℓ + φ * M) + √ℓ / φ
      = φ ^ 3 * ℓ ^ 2 * (√(n : ℝ))⁻¹ * L * ϱ + φ ^ 2 * ℓ ^ 2 * (√(n : ℝ))⁻¹ * L * √ℓ
        + φ ^ 3 * ℓ ^ 2 * (√(n : ℝ))⁻¹ * M + √ℓ / φ := by ring
  rw [hlhs, hrhs, he6]
  obtain ⟨hk1, hk2, hk3, hk4⟩ := keyConst_bounds hA
  have hs : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  have hq : 0 ≤ √ℓ := Real.sqrt_nonneg _
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have h54 : π / 2 * (rexp 6 + 1 / 2) * 27 ≤ 54 * rexp 12 := by
    calc π / 2 * (rexp 6 + 1 / 2) * 27 = (π / 2 * 27) * (rexp 6 + 1 / 2) := by ring
      _ ≤ 54 * rexp 12 := mul_le_mul (by linarith) he6' (by positivity) (by norm_num)
  have hE : 0 < rexp 12 := Real.exp_pos _
  have hE6 : 0 < rexp 6 := Real.exp_pos _
  generalize stepC (φ * ℓ) φ⁻¹ = C at *
  generalize (√(n : ℝ))⁻¹ = s at *
  generalize √ℓ = q at *
  generalize φ⁻¹ + ℓ / (φ * ℓ) + 5 * (3 / (4 * (φ * ℓ))) = w at *
  have hc : 0 ≤ stepC₃ + 6 * stepC₂ + 6 * stepC₁ := by positivity
  generalize stepC₃ + 6 * stepC₂ + 6 * stepC₁ = c at *
  generalize keyConst A = K at *
  generalize rexp 12 = E at *
  have t1 : 4 * π * E * C * s * L * (2 * ϱ) ≤ 8 * π * E * c * (φ ^ 3 * ℓ ^ 2 * s * L * ϱ) := by
    calc 4 * π * E * C * s * L * (2 * ϱ) = (8 * π * E * s * L * ϱ) * C := by ring
      _ ≤ (8 * π * E * s * L * ϱ) * (c * φ ^ 3 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left hCle (by positivity)
      _ = _ := by ring
  have t2 : 4 * π * E * C * s * L * (A * q * w)
      ≤ 24 * π * E * c * A * (φ ^ 2 * ℓ ^ 2 * s * L * q) := by
    calc 4 * π * E * C * s * L * (A * q * w) = (4 * π * E * s * L * A * q * w) * C := by ring
      _ ≤ (4 * π * E * s * L * A * q * w) * (c * φ ^ 3 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left hCle (by positivity)
      _ = (4 * π * E * s * L * A * q * (c * φ ^ 3 * ℓ ^ 2)) * w := by ring
      _ ≤ (4 * π * E * s * L * A * q * (c * φ ^ 3 * ℓ ^ 2)) * (6 / φ) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by field_simp; ring
  have t3 : π / 2 * (rexp 6 + 1 / 2) * C * 27 * s * M ≤ 54 * E * c * (φ ^ 3 * ℓ ^ 2 * s * M) := by
    calc π / 2 * (rexp 6 + 1 / 2) * C * 27 * s * M
        = (π / 2 * (rexp 6 + 1 / 2) * 27 * s * M) * C := by ring
      _ ≤ (π / 2 * (rexp 6 + 1 / 2) * 27 * s * M) * (c * φ ^ 3 * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left hCle (by positivity)
      _ = (π / 2 * (rexp 6 + 1 / 2) * 27) * (c * (φ ^ 3 * ℓ ^ 2 * s * M)) := by ring
      _ ≤ (54 * E) * (c * (φ ^ 3 * ℓ ^ 2 * s * M)) :=
          mul_le_mul_of_nonneg_right h54 (by positivity)
      _ = _ := by ring
  have t4 : A * q * (2 / φ) = 2 * A * (q / φ) := by ring
  have u1 := mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ φ ^ 3 * ℓ ^ 2 * s * L * ϱ)
  have u2 := mul_le_mul_of_nonneg_right hk2 (by positivity : 0 ≤ φ ^ 2 * ℓ ^ 2 * s * L * q)
  have u3 := mul_le_mul_of_nonneg_right hk3 (by positivity : 0 ≤ φ ^ 3 * ℓ ^ 2 * s * M)
  have u4 := mul_le_mul_of_nonneg_right hk4 (by positivity : 0 ≤ q / φ)
  have hexp : K * (φ ^ 3 * ℓ ^ 2 * s * L * ϱ + φ ^ 2 * ℓ ^ 2 * s * L * q
      + φ ^ 3 * ℓ ^ 2 * s * M + q / φ) = K * (φ ^ 3 * ℓ ^ 2 * s * L * ϱ)
      + K * (φ ^ 2 * ℓ ^ 2 * s * L * q) + K * (φ ^ 3 * ℓ ^ 2 * s * M) + K * (q / φ) := by ring
  rw [hexp]
  linarith

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

lemma tailMoment_nonneg (X : Fin n → Ω → Fin p → ℝ) (T : ℝ) : 0 ≤ tailMoment P X T :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity)

/-- The tail functional is nonincreasing in the threshold. -/
lemma tailMoment_anti {X : Fin n → Ω → Fin p → ℝ}
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) {T T' : ℝ} (h : T ≤ T') :
    tailMoment P X T' ≤ tailMoment P X T := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
    (inv_nonneg.2 (Nat.cast_nonneg _))
  refine setIntegral_mono_set (hX3 i).integrableOn
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun ω hω => ?_)
  exact lt_of_le_of_lt h hω

end PaperForm

/-! ### Lemma 5.1 and Theorem 2.1 of [CCK17] (orthants) -/

section Rate

variable {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ} {X Y W : Fin n → Ω → Fin p → ℝ}

/-- The truncated third moments `M_{n,X}(φ) + M_{n,Y}(φ) + M_{n,W}(φ)` of [CCK17], (5), p. 2312,
with threshold `√n / (4 φ log p)` (the `W`-term equals the `Y`-term when `W` is a copy of `Y`). -/
noncomputable def tailSum (P : Measure Ω) (X Y W : Fin n → Ω → Fin p → ℝ) (φ : ℝ) : ℝ :=
  tailMoment P X (√(n : ℝ) / (4 * φ * Real.log p))
    + tailMoment P Y (√(n : ℝ) / (4 * φ * Real.log p))
    + tailMoment P W (√(n : ℝ) / (4 * φ * Real.log p))

omit [NeZero p] [IsProbabilityMeasure P] in
lemma tailSum_nonneg (φ : ℝ) : 0 ≤ tailSum P X Y W φ := by
  unfold tailSum
  have := tailMoment_nonneg (P := P) X (√(n : ℝ) / (4 * φ * Real.log p))
  have := tailMoment_nonneg (P := P) Y (√(n : ℝ) / (4 * φ * Real.log p))
  have := tailMoment_nonneg (P := P) W (√(n : ℝ) / (4 * φ * Real.log p))
  linarith

omit [NeZero p] [IsProbabilityMeasure P] in
lemma tailSum_le_two_mul (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P) (hp : 0 < Real.log p) {φ : ℝ}
    (hφ : 0 < φ) : tailSum P X Y W φ ≤ tailSum P X Y W (2 * φ) := by
  have h : √(n : ℝ) / (4 * (2 * φ) * Real.log p) ≤ √(n : ℝ) / (4 * φ * Real.log p) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by nlinarith)
  unfold tailSum
  linarith [tailMoment_anti hX3 h, tailMoment_anti hY3 h, tailMoment_anti hW3 h]

/-- **[CCK17], Lemma 5.1, p. 2322**: under the hypotheses of `abs_rect_interp_sub_le` with the
anti-concentration modulus `L_ac = A √(log p)` and `log p ≥ 1`, for every `φ > 0`,
`ϱₙ ≤ K (φ² log² p / √n · (φ L ϱₙ + L √(log p) + φ Mₙ(φ)) + √(log p) / φ)`
with `K = keyConst A` and `Mₙ(φ) = tailSum P X Y W φ`. [CCK17] states it for `φ ≥ 1` with an
unspecified constant depending on `b`, `L = Lₙ` (the `X`-moments only) and `Mₙ = M_{n,X} + M_{n,Y}`;
here `L` bounds the averaged third moments of `X`, `Y` and `W` (for Gaussian `Y`, `W` these are at
most a universal multiple of those of `X`; not formalized). -/
theorem rhoInterp_le_of_phi (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (y : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, normSum Y ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}
        ≤ A * √(Real.log p) * t)
    {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) {φ : ℝ} (hφ : 0 < φ) :
    rhoInterp P X Y ≤ keyConst A * (φ ^ 2 * Real.log p ^ 2 / √(n : ℝ)
      * (φ * L * rhoInterp P X Y + L * √(Real.log p) + φ * tailSum P X Y W φ)
      + √(Real.log p) / φ) := by
  set ℓ := Real.log p with hℓ_def
  have hℓ0 : 0 < ℓ := by linarith
  have hβ : 0 < φ * ℓ := by positivity
  have hr : 0 < 3 / (4 * (φ * ℓ)) := by positivity
  have hrβ : 3 / (4 * (φ * ℓ)) ≤ (φ * ℓ)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hβ]; nlinarith
  have hT : 3 / (4 * (φ * ℓ)) * √(n : ℝ) / 3 = √(n : ℝ) / (4 * φ * ℓ) := by
    field_simp
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ciSup_le fun q => ?_
  have h := abs_rect_interp_sub_le hn hX hY hW hind hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW
    hlaw hac hL hβ (inv_pos.2 hφ) hr hrβ q.1 q.2.2
  rw [hT] at h
  refine h.trans ?_
  exact keyBound_le_keyConst hn hp hφ (nonneg_of_antiConc hℓ0 hac)
    (nonneg_of_thirdMoment_le hL) rhoInterp_nonneg (tailSum_nonneg φ)

/-- **[CCK17], Theorem 2.1, p. 2313, for orthants** (and for the interpolated family defining
`ϱₙ`). Under the hypotheses of `rhoInterp_le_of_phi`, with `L > 0`, `K = keyConst A` and
`φₙ = K⁻¹ (L² log⁴ p / n)^{-1/6}`,
`ϱₙ ≤ 5 K² ((L² log⁷ p / n)^{1/6} + Mₙ(φₙ)/L)`.
In particular `sup_y |P(S^X ≤ y) − P(S^Y ≤ y)| ≤ ϱₙ` (take `v = 1`). [CCK17] states the bound for
rectangles, `ρₙ(A^re)`; see `abs_rect_sub_le_rate` for that form. The proof is the
self-referential argument of [CCK17], pp. 2331–2332 (`HighDimCLTKeyLemma.le_rate_of_selfBound`),
applied with `M(φ) = Mₙ(2φ) ≥ Mₙ(φ)`. -/
theorem rhoInterp_le_rate (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (y : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, normSum Y ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}
        ≤ A * √(Real.log p) * t)
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) :
    rhoInterp P X Y ≤ 5 * keyConst A ^ 2 * ((L ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
      + tailSum P X Y W (keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ / L) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hℓ0 : 0 < Real.log p := by linarith
  have hK := one_le_keyConst (nonneg_of_antiConc hℓ0 hac)
  have h := le_rate_of_selfBound (ϱ := rhoInterp P X Y) (M := fun φ => tailSum P X Y W (2 * φ))
    hK hL0 hp hn' (tailSum_nonneg _) rhoInterp_nonneg rhoInterp_le_one (fun φ hφ => by
      have hφ0 : 0 < φ := by linarith
      refine (rhoInterp_le_of_phi hn hX hY hW hind hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY
        hWW hlaw hac hL hp hφ0).trans ?_
      have hM := tailSum_le_two_mul (P := P) (X := X) (Y := Y) (W := W) hX3 hY3 hW3 hℓ0 hφ0
      have hK0 : 0 ≤ keyConst A := by linarith
      gcongr)
  have e : 2 * (2 * keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
      = (keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ := by
    have : 0 < (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ) := by positivity
    have : 0 < keyConst A := by linarith
    field_simp
  rwa [e] at h

end Rate

/-! ### Rectangles: Corollary 5.1 and Theorem 2.1 of [CCK17] -/

section Augment

variable {p : ℕ}

/-- The augmentation `x ↦ (x, −x) ∈ ℝ^{2p}` of [CCK17], proof of Corollary 5.1, p. 2331. -/
def augVec (x : Fin p → ℝ) : Fin (p + p) → ℝ := Fin.append x (-x)

lemma augVec_castAdd (x : Fin p → ℝ) (j : Fin p) : augVec x (Fin.castAdd p j) = x j :=
  Fin.append_left _ _ _

lemma augVec_natAdd (x : Fin p → ℝ) (j : Fin p) : augVec x (Fin.natAdd p j) = -x j := by
  rw [augVec, Fin.append_right]; rfl

lemma augVec_apply_eq (k : Fin (p + p)) :
    ∃ j : Fin p, ∃ σ : ℝ, |σ| = 1 ∧ ∀ x, augVec x k = σ * x j := by
  induction k using Fin.addCases with
  | left j => exact ⟨j, 1, by norm_num, fun x => by rw [augVec_castAdd, one_mul]⟩
  | right j => exact ⟨j, -1, by norm_num, fun x => by rw [augVec_natAdd]; ring⟩

lemma augVec_add_smul (a b : ℝ) (x y : Fin p → ℝ) :
    augVec (a • x + b • y) = a • augVec x + b • augVec y := by
  ext k
  obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma augVec_add (x y : Fin p → ℝ) : augVec (x + y) = augVec x + augVec y := by
  ext k
  obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
  simp only [h, Pi.add_apply]; ring

lemma augVec_smul (c : ℝ) (x : Fin p → ℝ) : augVec (c • x) = c • augVec x := by
  ext k
  obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
  simp only [h, Pi.smul_apply, smul_eq_mul]; ring

lemma augVec_smul_sum {n : ℕ} (c : ℝ) (x : Fin n → Fin p → ℝ) :
    augVec (c • ∑ i, x i) = c • ∑ i, augVec (x i) := by
  ext k
  obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
  simp only [h, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma continuous_augVec : Continuous (augVec (p := p)) :=
  continuous_pi fun k => by
    obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
    have e : (fun x : Fin p → ℝ => augVec x k) = fun x => σ * x j := funext h
    rw [e]; fun_prop

lemma measurable_augVec : Measurable (augVec (p := p)) := continuous_augVec.measurable

lemma norm_augVec (x : Fin p → ℝ) : ‖augVec x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
  · obtain ⟨j, σ, hσ, h⟩ := augVec_apply_eq k
    rw [h, norm_mul, Real.norm_eq_abs σ, hσ, one_mul]; exact norm_le_pi_norm x j
  · rw [← augVec_castAdd x j]; exact norm_le_pi_norm _ _

/-- Rectangles in `ℝᵖ` are orthants of the augmented vector. -/
lemma augVec_le_iff (x a b : Fin p → ℝ) :
    (∀ k, augVec x k ≤ Fin.append b (-a) k) ↔ ∀ j, a j ≤ x j ∧ x j ≤ b j := by
  rw [Fin.forall_fin_add]
  simp only [augVec_castAdd, augVec_natAdd, Fin.append_left, Fin.append_right, Pi.neg_apply,
    neg_le_neg_iff]
  exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

omit [MeasurableSpace Ω] in
lemma normSum_augVec (X : Fin n → Ω → Fin p → ℝ) (ω : Ω) :
    normSum (fun i ω => augVec (X i ω)) ω = augVec (normSum X ω) := by
  simp only [normSum, augVec_smul_sum]

lemma tailMoment_augVec (X : Fin n → Ω → Fin p → ℝ) (T : ℝ) :
    tailMoment P (fun i ω => augVec (X i ω)) T = tailMoment P X T := by
  simp only [tailMoment, norm_augVec]

end Augment

section RectRate

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
  {X Y W : Fin n → Ω → Fin p → ℝ}

lemma append_split (y : Fin (p + p) → ℝ) :
    y = Fin.append (fun j => y (Fin.castAdd p j)) (-(fun j => -y (Fin.natAdd p j))) := by
  ext k
  induction k using Fin.addCases with
  | left j => rw [Fin.append_left]
  | right j => rw [Fin.append_right]; simp

lemma append_add_sub (a b : Fin p → ℝ) (t : ℝ) :
    Fin.append (fun j => b j + t) (-(fun j => a j - t)) = fun k => Fin.append b (-a) k + t := by
  ext k
  induction k using Fin.addCases with
  | left j => simp only [Fin.append_left]
  | right j => simp only [Fin.append_right, Pi.neg_apply]; ring

omit [MeasurableSpace Ω] in
lemma rect_eq_orthant (Z : Ω → Fin p → ℝ) (a b : Fin p → ℝ) :
    {ω | ∀ k, augVec (Z ω) k ≤ Fin.append b (-a) k}
      = {ω | ∀ j, a j ≤ Z ω j ∧ Z ω j ≤ b j} := by
  ext ω; exact augVec_le_iff _ _ _

omit [MeasurableSpace Ω] in
lemma interp_augVec (X Y : Fin n → Ω → Fin p → ℝ) (v : ℝ) (ω : Ω) :
    √v • normSum (fun i ω => augVec (X i ω)) ω + √(1 - v) • normSum (fun i ω => augVec (Y i ω)) ω
      = augVec (√v • normSum X ω + √(1 - v) • normSum Y ω) := by
  rw [normSum_augVec, normSum_augVec, augVec_add, augVec_smul, augVec_smul]

/-- [CCK17]'s `ϱₙ'`, p. 2323, over closed rectangles with finite endpoints:
`sup_{a, b, v ∈ [0,1]} |P(a ≤ √v S^X + √(1 − v) S^Y ≤ b) − P(a ≤ S^Y ≤ b)|`. -/
noncomputable def rhoRect (P : Measure Ω) (X Y : Fin n → Ω → Fin p → ℝ) : ℝ :=
  ⨆ q : (Fin p → ℝ) × (Fin p → ℝ) × Icc (0 : ℝ) 1,
    |P.real {ω | ∀ j, q.1 j ≤ (√(q.2.2 : ℝ) • normSum X ω + √(1 - (q.2.2 : ℝ)) • normSum Y ω) j
        ∧ (√(q.2.2 : ℝ) • normSum X ω + √(1 - (q.2.2 : ℝ)) • normSum Y ω) j ≤ q.2.1 j}
      - P.real {ω | ∀ j, q.1 j ≤ normSum Y ω j ∧ normSum Y ω j ≤ q.2.1 j}|

lemma abs_sub_le_rhoRect [IsProbabilityMeasure P] (X Y : Fin n → Ω → Fin p → ℝ)
    (a b : Fin p → ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    |P.real {ω | ∀ j, a j ≤ (√v • normSum X ω + √(1 - v) • normSum Y ω) j
        ∧ (√v • normSum X ω + √(1 - v) • normSum Y ω) j ≤ b j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}| ≤ rhoRect P X Y :=
  le_ciSup (f := fun q : (Fin p → ℝ) × (Fin p → ℝ) × Icc (0 : ℝ) 1 =>
    |P.real {ω | ∀ j, q.1 j ≤ (√(q.2.2 : ℝ) • normSum X ω + √(1 - (q.2.2 : ℝ)) • normSum Y ω) j
        ∧ (√(q.2.2 : ℝ) • normSum X ω + √(1 - (q.2.2 : ℝ)) • normSum Y ω) j ≤ q.2.1 j}
      - P.real {ω | ∀ j, q.1 j ≤ normSum Y ω j ∧ normSum Y ω j ≤ q.2.1 j}|)
    ⟨1, by rintro _ ⟨q, rfl⟩; exact abs_measureReal_sub_le_one _ _⟩ (a, b, ⟨v, hv⟩)

lemma rhoRect_nonneg : 0 ≤ rhoRect P X Y := Real.iSup_nonneg fun _ => abs_nonneg _

lemma rhoRect_le_one [IsProbabilityMeasure P] : rhoRect P X Y ≤ 1 := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  exact ciSup_le fun _ => abs_measureReal_sub_le_one _ _

/-- `ϱₙ'` is `ϱₙ` of the augmented vectors `(Xᵢ, −Xᵢ)`, `(Yᵢ, −Yᵢ)` ([CCK17], proof of
Corollary 5.1, p. 2331). -/
lemma rhoRect_eq_rhoInterp_augVec [IsProbabilityMeasure P] :
    rhoRect P X Y
      = rhoInterp P (fun i ω => augVec (X i ω)) (fun i ω => augVec (Y i ω)) := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine le_antisymm (ciSup_le fun q => ?_) (ciSup_le fun q => ?_)
  · have h := abs_sub_le_rhoInterp (P := P) (fun i ω => augVec (X i ω))
      (fun i ω => augVec (Y i ω)) (Fin.append q.2.1 (-q.1)) q.2.2.2
    simp only [normSum_augVec, ← augVec_smul, ← augVec_add] at h
    simpa only [augVec_le_iff] using h
  · obtain ⟨y, v⟩ := q
    rw [append_split y]
    simp only [normSum_augVec, ← augVec_smul, ← augVec_add]
    simp only [augVec_le_iff]
    exact abs_sub_le_rhoRect X Y _ _ v.2

variable [NeZero p] [IsProbabilityMeasure P]

/-- **[CCK17], Corollary 5.1, p. 2323**: under the hypotheses of `rhoInterp_le_of_phi`, with
anti-concentration of `S^Y` on rectangle increments at modulus `A √(log 2p)` and `log p ≥ 1`,
for every `φ > 0`,
`ϱₙ' ≤ 8K (φ² log² p/√n (φ L ϱₙ' + L √(log p) + φ Mₙ(2φ)) + √(log p)/φ)`, `K = keyConst A`.
The factor `8` (from `log(2p) ≤ 2 log p`) is the library's own. -/
theorem rhoRect_le_of_phi (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (a b : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j + t}
        - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}
        ≤ A * √(Real.log (2 * p)) * t)
    {L : ℝ}
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) {φ : ℝ} (hφ : 0 < φ) :
    rhoRect P X Y ≤ 8 * keyConst A * (φ ^ 2 * Real.log p ^ 2 / √(n : ℝ)
      * (φ * L * rhoRect P X Y + L * √(Real.log p) + φ * tailSum P X Y W (2 * φ))
      + √(Real.log p) / φ) := by
  have : NeZero (p + p) := ⟨by have := NeZero.ne p; omega⟩
  set X' : Fin n → Ω → Fin (p + p) → ℝ := fun i ω => augVec (X i ω) with hX'_def
  set Y' : Fin n → Ω → Fin (p + p) → ℝ := fun i ω => augVec (Y i ω) with hY'_def
  set W' : Fin n → Ω → Fin (p + p) → ℝ := fun i ω => augVec (W i ω) with hW'_def
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have e2 : Real.log ((p + p : ℕ) : ℝ) = Real.log (2 * p) := by push_cast; ring_nf
  have hlog2 : Real.log (2 * p) = Real.log 2 + Real.log p :=
    Real.log_mul (by norm_num) hp0.ne'
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i, Measurable (Z i)) →
      ∀ i, Measurable (fun ω => augVec (Z i ω)) := fun hZ i => measurable_augVec.comp (hZ i)
  have h3 : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 3) P) →
      ∀ i, Integrable (fun ω => ‖augVec (Z i ω)‖ ^ 3) P := fun hZ i => by
    simpa only [norm_augVec] using hZ i
  have h1 : ∀ {Z : Fin n → Ω → Fin p → ℝ}, (∀ i j, ∫ ω, Z i ω j ∂P = 0) →
      ∀ i k, ∫ ω, augVec (Z i ω) k ∂P = 0 := fun hZ i k => by
    obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
    simp only [h]; rw [integral_const_mul, hZ, mul_zero]
  have h2 : ∀ {Z Z' : Fin n → Ω → Fin p → ℝ}, (∀ i j k, ∫ ω, Z i ω j * Z' i ω k ∂P = 0) →
      ∀ i k l, ∫ ω, augVec (Z i ω) k * augVec (Z' i ω) l ∂P = 0 := by
    intro Z Z' hZ i k l
    obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
    obtain ⟨j', σ', -, h'⟩ := augVec_apply_eq l
    simp only [h, h']
    have e : (fun ω => σ * Z i ω j * (σ' * Z' i ω j'))
        = fun ω => (σ * σ') * (Z i ω j * Z' i ω j') := by funext ω; ring
    rw [e, integral_const_mul, hZ, mul_zero]
  have h2' : ∀ {Z Z' : Fin n → Ω → Fin p → ℝ},
      (∀ i j k, ∫ ω, Z i ω j * Z i ω k ∂P = ∫ ω, Z' i ω j * Z' i ω k ∂P) →
      ∀ i k l, ∫ ω, augVec (Z i ω) k * augVec (Z i ω) l ∂P
        = ∫ ω, augVec (Z' i ω) k * augVec (Z' i ω) l ∂P := by
    intro Z Z' hZ i k l
    obtain ⟨j, σ, -, h⟩ := augVec_apply_eq k
    obtain ⟨j', σ', -, h'⟩ := augVec_apply_eq l
    simp only [h, h']
    have e : ∀ Z : Fin n → Ω → Fin p → ℝ, (fun ω => σ * Z i ω j * (σ' * Z i ω j'))
        = fun ω => (σ * σ') * (Z i ω j * Z i ω j') := fun Z => by funext ω; ring
    rw [e, e, integral_const_mul, integral_const_mul, hZ]
  have hind' : iIndepFun (fun i ω => (X' i ω, Y' i ω, W' i ω)) P :=
    hind.comp (fun _ q => (augVec q.1, augVec q.2.1, augVec q.2.2)) (fun _ => by
      have := measurable_augVec (p := p); fun_prop)
  have hlaw' : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X' ω + γ • normSum Y' ω + δ • normSum W' ω)
        = P.map (fun ω => α • normSum X' ω + √(γ ^ 2 + δ ^ 2) • normSum Y' ω) := by
    intro α γ δ
    have hf : Measurable fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω := by
      have := measurable_normSum hX; have := measurable_normSum hY
      have := measurable_normSum hW; fun_prop
    have hg : Measurable fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω := by
      have := measurable_normSum hX; have := measurable_normSum hY; fun_prop
    have e1 : (fun ω => α • normSum X' ω + γ • normSum Y' ω + δ • normSum W' ω)
        = augVec ∘ fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω := by
      funext ω
      simp only [Function.comp, hX'_def, hY'_def, hW'_def, normSum_augVec]
      rw [augVec_add, augVec_add, augVec_smul, augVec_smul, augVec_smul]
    have e2 : (fun ω => α • normSum X' ω + √(γ ^ 2 + δ ^ 2) • normSum Y' ω)
        = augVec ∘ fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω := by
      funext ω
      simp only [Function.comp, hX'_def, hY'_def, normSum_augVec]
      rw [augVec_add, augVec_smul, augVec_smul]
    rw [e1, e2, ← Measure.map_map measurable_augVec hf, ← Measure.map_map measurable_augVec hg,
      hlaw]
  have hac' : ∀ (y : Fin (p + p) → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, normSum Y' ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y' ω j ≤ y j}
        ≤ A * √(Real.log ((p + p : ℕ) : ℝ)) * t := by
    intro y t ht
    set b : Fin p → ℝ := fun j => y (Fin.castAdd p j)
    set a : Fin p → ℝ := fun j => -y (Fin.natAdd p j)
    have hy : y = Fin.append b (-a) := append_split y
    have hyt : (fun k => y k + t) = Fin.append (fun j => b j + t) (-(fun j => a j - t)) := by
      rw [append_add_sub, ← hy]
    have s1 : {ω | ∀ k, normSum Y' ω k ≤ y k + t}
        = {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j + t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hY'_def, normSum_augVec]
      have := augVec_le_iff (normSum Y ω) (fun j => a j - t) (fun j => b j + t)
      rw [← hyt] at this
      exact this
    have s2 : {ω | ∀ k, normSum Y' ω k ≤ y k}
        = {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hY'_def, normSum_augVec]
      rw [hy]; exact augVec_le_iff _ _ _
    rw [s1, s2, e2]; exact hac a b t ht
  have hL' : ∀ k, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X' i ω k| ^ 3 ∂P + ∫ ω, |Y' i ω k| ^ 3 ∂P
      + ∫ ω, |W' i ω k| ^ 3 ∂P) ≤ L := by
    intro k
    obtain ⟨j, σ, hσ, h⟩ := augVec_apply_eq k
    have e : ∀ x : Fin p → ℝ, |augVec x k| ^ 3 = |x j| ^ 3 := fun x => by
      rw [h, abs_mul, hσ, one_mul]
    simp only [hX'_def, hY'_def, hW'_def, e]
    exact hL j
  have hp' : 1 ≤ Real.log ((p + p : ℕ) : ℝ) := by rw [e2, hlog2]; linarith
  have h := rhoInterp_le_of_phi hn (hm hX) (hm hY) (hm hW) hind' (h3 hX3) (h3 hY3) (h3 hW3)
    (h1 hX1) (h1 hY1) (h1 hW1) (h2 hXY) (h2 hXW) (h2 hYW) (h2' hYY) (h2' hWW) hlaw' hac' hL'
    hp' hφ
  rw [← rhoRect_eq_rhoInterp_augVec, e2] at h
  -- compare `log (2p)` with `log p` and the tails
  set ℓ := Real.log p with hℓ_def
  set ℓ' := Real.log (2 * (p : ℝ)) with hℓ'_def
  have hℓ0 : 0 < ℓ := by linarith
  have hℓℓ : ℓ' ≤ 2 * ℓ := by rw [hlog2]; linarith
  have hℓ'p : 0 < ℓ' := by rw [hlog2]; linarith
  have hℓ'0 : 0 ≤ ℓ' := hℓ'p.le
  have hsq : √ℓ' ≤ 2 * √ℓ := by
    rw [show 2 * √ℓ = √(2 ^ 2 * ℓ) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hT : tailSum P X' Y' W' φ ≤ tailSum P X Y W (2 * φ) := by
    have hthr : √(n : ℝ) / (4 * (2 * φ) * ℓ) ≤ √(n : ℝ) / (4 * φ * ℓ') := by
      have h0 : 0 < ℓ' := hℓ'p
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by nlinarith)
    have e3 : ((p + p : ℕ) : ℝ) = 2 * p := by push_cast; ring
    simp only [tailSum, hX'_def, hY'_def, hW'_def, tailMoment_augVec, e3]
    linarith [tailMoment_anti hX3 hthr, tailMoment_anti hY3 hthr, tailMoment_anti hW3 hthr]
  have hK : 0 ≤ keyConst A := by
    have := one_le_keyConst (nonneg_of_antiConcRect (ℓ := ℓ') hℓ'p hac)
    linarith
  have hL0 : 0 ≤ L := nonneg_of_thirdMoment_le hL
  have hρ := rhoRect_nonneg (P := P) (X := X) (Y := Y)
  have hT0 := tailSum_nonneg (P := P) (X := X') (Y := Y') (W := W') φ
  have hM0 := tailSum_nonneg (P := P) (X := X) (Y := Y) (W := W) (2 * φ)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hq : 0 ≤ √ℓ := Real.sqrt_nonneg _
  have hq' : 0 ≤ √ℓ' := Real.sqrt_nonneg _
  have hA12 : φ ^ 2 * ℓ' ^ 2 / √(n : ℝ) ≤ 4 * (φ ^ 2 * ℓ ^ 2 / √(n : ℝ)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have : ℓ' ^ 2 ≤ (2 * ℓ) ^ 2 := pow_le_pow_left₀ hℓ'0 hℓℓ 2
    nlinarith [sq_nonneg φ]
  have hin : φ * L * rhoRect P X Y + L * √ℓ' + φ * tailSum P X' Y' W' φ
      ≤ 2 * (φ * L * rhoRect P X Y + L * √ℓ + φ * tailSum P X Y W (2 * φ)) := by
    have a1 : L * √ℓ' ≤ L * (2 * √ℓ) := mul_le_mul_of_nonneg_left hsq hL0
    have a2 : φ * tailSum P X' Y' W' φ ≤ φ * tailSum P X Y W (2 * φ) :=
      mul_le_mul_of_nonneg_left hT hφ.le
    have a3 : 0 ≤ φ * L * rhoRect P X Y := by positivity
    have a4 : 0 ≤ φ * tailSum P X Y W (2 * φ) := by positivity
    nlinarith
  have hlast : √ℓ' / φ ≤ 2 * (√ℓ / φ) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsq hφ.le
  have hB0 : 0 ≤ φ ^ 2 * ℓ ^ 2 / √(n : ℝ) := by positivity
  have hI0 : 0 ≤ φ * L * rhoRect P X Y + L * √ℓ + φ * tailSum P X Y W (2 * φ) := by positivity
  have hI'0 : 0 ≤ φ * L * rhoRect P X Y + L * √ℓ' + φ * tailSum P X' Y' W' φ := by positivity
  have hprod := mul_le_mul hA12 hin hI'0 (by positivity)
  refine h.trans ?_
  have hq0 : 0 ≤ √ℓ / φ := by positivity
  calc keyConst A * (φ ^ 2 * ℓ' ^ 2 / √(n : ℝ)
        * (φ * L * rhoRect P X Y + L * √ℓ' + φ * tailSum P X' Y' W' φ) + √ℓ' / φ)
      ≤ keyConst A * (4 * (φ ^ 2 * ℓ ^ 2 / √(n : ℝ)) * (2 * (φ * L * rhoRect P X Y
          + L * √ℓ + φ * tailSum P X Y W (2 * φ))) + 2 * (√ℓ / φ)) := by
        gcongr
    _ ≤ 8 * keyConst A * (φ ^ 2 * ℓ ^ 2 / √(n : ℝ)
        * (φ * L * rhoRect P X Y + L * √ℓ + φ * tailSum P X Y W (2 * φ)) + √ℓ / φ) := by
        have := mul_nonneg hB0 hI0
        nlinarith

/-- **[CCK17], Theorem 2.1, p. 2313**, for closed rectangles with finite endpoints, in the
form of (6)–(7): with `K' = 8 · keyConst A` and `φₙ = K'⁻¹ (L² log⁴ p / n)^{-1/6}`,
`ϱₙ' ≤ 5 K'² ((L² log⁷ p / n)^{1/6} + Mₙ(φₙ)/L)`, where
`Mₙ = tailSum P X Y W` (threshold `√n / (4 φ log p)`). The proof is [CCK17]'s, pp. 2331–2332:
Corollary 5.1 (`rhoRect_le_of_phi`) and `le_rate_of_selfBound`. For endpoints in `[−∞, ∞]`
see `HighDimRectExtended.abs_rect_sub_le_rate_extRect`. -/
theorem rhoRect_le_rate (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (a b : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j + t}
        - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}
        ≤ A * √(Real.log (2 * p)) * t)
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) :
    rhoRect P X Y ≤ 5 * (8 * keyConst A) ^ 2 * ((L ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
      + tailSum P X Y W (8 * keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ / L) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hlog2 : Real.log (2 * p) = Real.log 2 + Real.log p :=
    Real.log_mul (by norm_num) hp0.ne'
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hA := nonneg_of_antiConcRect (by rw [hlog2]; linarith) hac
  have hK : 1 ≤ 8 * keyConst A := by have := one_le_keyConst hA; linarith
  have h := le_rate_of_selfBound (ϱ := rhoRect P X Y) (M := fun φ => tailSum P X Y W (2 * φ))
    hK hL0 hp hn' (tailSum_nonneg _) rhoRect_nonneg rhoRect_le_one (fun φ hφ =>
      rhoRect_le_of_phi hn hX hY hW hind hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW hlaw hac
        hL hp (by linarith))
  have e : 2 * (2 * (8 * keyConst A) * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
      = (8 * keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹ := by
    have : 0 < (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ) := by positivity
    have : 0 < 8 * keyConst A := by linarith
    field_simp
  rwa [e] at h

/-- **[CCK17], Theorem 2.1, p. 2313** (rectangles with finite endpoints): under the hypotheses
of `rhoRect_le_rate`,
`|P(a ≤ S^X ≤ b) − P(a ≤ S^Y ≤ b)| ≤ 5 K'² ((L² log⁷ p/n)^{1/6} + Mₙ(φₙ)/L)`. Extended
endpoints: `HighDimRectExtended.abs_rect_sub_le_rate_extRect`. -/
theorem abs_rect_sub_le_rate (hn : 0 < n) (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (hW3 : ∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0)
    (hXY : ∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0)
    (hXW : ∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0)
    (hYW : ∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hWW : ∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    (hlaw : ∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω))
    {A : ℝ} (hac : ∀ (a b : Fin p → ℝ) (t : ℝ), 0 ≤ t →
      P.real {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j + t}
        - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}
        ≤ A * √(Real.log (2 * p)) * t)
    {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ L)
    (hp : 1 ≤ Real.log p) (a b : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ b j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ b j}|
      ≤ 5 * (8 * keyConst A) ^ 2 * ((L ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y W (8 * keyConst A * (L ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / L) := by
  have h := abs_sub_le_rhoRect (P := P) X Y a b (v := 1) ⟨zero_le_one, le_rfl⟩
  simp only [Real.sqrt_one, one_smul, sub_self, Real.sqrt_zero, zero_smul, add_zero] at h
  exact h.trans (rhoRect_le_rate hn hX hY hW hind hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW
    hlaw hac hL0 hL hp)

end RectRate

/-! ### Anti-concentration of a Gaussian `S^Y` (Nazarov's inequality) -/

section Gaussian

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- **The anti-concentration hypothesis `hac` for Gaussian `S^Y`** ([CCK17], Lemma A.1, p. 2323,
via `Nazarov.hasGaussianLaw_rect_sub_le`): if `S^Y` has a Gaussian law with coordinate variances
at least `b > 0` and `log p ≥ 1`, then `hac` of `rhoInterp_le_rate` holds with
`A = (√2 + 2)/√b`. For independent Gaussian `Yᵢ` the law of `S^Y` is Gaussian by
`HighDimCLTGaussian.hasGaussianLaw_normalizedSum`, with coordinate variances
`n⁻¹ ∑ᵢ Var Yᵢⱼ` (`HighDimCLTGaussian.variance_normalizedSum_coord`), which is [CCK17]'s
`n⁻¹ ∑ᵢ E[Xᵢⱼ²] ≥ b` for centered `Yᵢ` with the covariances of `Xᵢ`. -/
theorem hac_of_hasGaussianLaw {Y : Fin n → Ω → Fin p → ℝ} (hY : HasGaussianLaw (normSum Y) P)
    {b : ℝ} (hb : 0 < b) (hvar : ∀ j, b ≤ Var[fun ω => normSum Y ω j; P])
    (hp : 1 ≤ Real.log p) (y : Fin p → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ j, normSum Y ω j ≤ y j + t} - P.real {ω | ∀ j, normSum Y ω j ≤ y j}
      ≤ (√2 + 2) / √b * √(Real.log p) * t := by
  refine (Nazarov.hasGaussianLaw_rect_sub_le hY hb hvar y ht).trans ?_
  have hq : 1 ≤ √(Real.log p) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hp
  have e : √(2 * Real.log p) = √2 * √(Real.log p) := Real.sqrt_mul (by norm_num) _
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  rw [e]
  have h1 : √2 * √(Real.log p) + 2 ≤ (√2 + 2) * √(Real.log p) := by nlinarith
  calc t / √b * (√2 * √(Real.log p) + 2) ≤ t / √b * ((√2 + 2) * √(Real.log p)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (√2 + 2) / √b * √(Real.log p) * t := by ring

end Gaussian

/-! ### Gaussian stability (the hypothesis `hlaw`) -/

section GaussianStability

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The characteristic function of `c U` for a centered Gaussian `U`:
`exp(−c² Var[L(U)]/2)`. -/
lemma charFunDual_map_smul_of_hasGaussianLaw {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (hG : HasGaussianLaw U P) (hmean : ∀ L : StrongDual ℝ (Fin p → ℝ), ∫ ω, L (U ω) ∂P = 0)
    (c : ℝ) (L : StrongDual ℝ (Fin p → ℝ)) :
    charFunDual (P.map fun ω => c • U ω) L
      = Complex.exp (((-(c ^ 2 * Var[L; P.map U] / 2) : ℝ) : ℂ)) := by
  have := hG.isGaussian_map
  have e : P.map (fun ω => c • U ω)
      = (P.map U).map (c • ContinuousLinearMap.id ℝ (Fin p → ℝ)) := by
    rw [Measure.map_map (by fun_prop) hU]; rfl
  rw [e, charFunDual_map, IsGaussian.charFunDual_eq]
  have hcomp : ∀ x, (L.comp (c • ContinuousLinearMap.id ℝ (Fin p → ℝ))) x = c * L x := by
    intro x; simp
  have hfun : ⇑(L.comp (c • ContinuousLinearMap.id ℝ (Fin p → ℝ))) = fun x => c * L x :=
    funext hcomp
  have hm : ∫ x, (L.comp (c • ContinuousLinearMap.id ℝ (Fin p → ℝ))) x ∂(P.map U) = 0 := by
    rw [hfun, integral_const_mul, integral_map hU.aemeasurable (by fun_prop), hmean, mul_zero]
  have hv : Var[⇑(L.comp (c • ContinuousLinearMap.id ℝ (Fin p → ℝ))); P.map U]
      = c ^ 2 * Var[L; P.map U] := by
    rw [hfun]
    exact variance_const_mul c _ _
  rw [integral_complex_ofReal, hm, hv]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] in
lemma integral_dual_eq_zero {U : Ω → Fin p → ℝ} (hG : HasGaussianLaw U P)
    (h0 : ∫ ω, U ω ∂P = 0) (L : StrongDual ℝ (Fin p → ℝ)) : ∫ ω, L (U ω) ∂P = 0 := by
  rw [L.integral_comp_comm hG.integrable, h0, map_zero]

/-- **Gaussian stability**: if `U₁, U₂` are independent, `U₁` is centered Gaussian and
`U₂ =ᵈ U₁`, then `γ U₁ + δ U₂ =ᵈ √(γ² + δ²) U₁`. -/
lemma map_smul_add_smul_eq_of_hasGaussianLaw {U₁ U₂ : Ω → Fin p → ℝ} (h₁ : Measurable U₁)
    (h₂ : Measurable U₂) (hind : IndepFun U₁ U₂ P) (hG : HasGaussianLaw U₁ P)
    (hlaw : P.map U₂ = P.map U₁)
    (h0 : ∫ ω, U₁ ω ∂P = 0) (γ δ : ℝ) :
    P.map (fun ω => γ • U₁ ω + δ • U₂ ω) = P.map (fun ω => √(γ ^ 2 + δ ^ 2) • U₁ ω) := by
  have hmean := integral_dual_eq_zero hG h0
  have hG₂ : HasGaussianLaw U₂ P := ⟨h₂.aemeasurable, by rw [hlaw]; exact hG.isGaussian_map⟩
  have hmean₂ : ∀ L : StrongDual ℝ (Fin p → ℝ), ∫ ω, L (U₂ ω) ∂P = 0 := fun L => by
    rw [← integral_map h₂.aemeasurable (by fun_prop), hlaw,
      integral_map h₁.aemeasurable (by fun_prop), hmean]
  apply Measure.ext_of_charFunDual
  ext L
  have hi : IndepFun (fun ω => γ • U₁ ω) (fun ω => δ • U₂ ω) P :=
    hind.comp (measurable_const_smul γ) (measurable_const_smul δ)
  rw [hi.charFunDual_map_fun_add_eq_mul (by fun_prop) (by fun_prop), Pi.mul_apply,
    charFunDual_map_smul_of_hasGaussianLaw h₁ hG hmean,
    charFunDual_map_smul_of_hasGaussianLaw h₂ hG₂ hmean₂,
    charFunDual_map_smul_of_hasGaussianLaw h₁ hG hmean, hlaw, ← Complex.exp_add]
  congr 1
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- Adding an independent summand preserves equality of laws. -/
lemma map_add_eq_of_indepFun {U V V' : Ω → Fin p → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hV' : Measurable V') (h : IndepFun U V P) (h' : IndepFun U V' P)
    (hlaw : P.map V = P.map V') :
    P.map (fun ω => U ω + V ω) = P.map (fun ω => U ω + V' ω) := by
  apply Measure.ext_of_charFunDual
  rw [h.charFunDual_map_fun_add_eq_mul hU.aemeasurable hV.aemeasurable,
    h'.charFunDual_map_fun_add_eq_mul hU.aemeasurable hV'.aemeasurable, hlaw]

/-- **The hypothesis `hlaw` for Gaussian `S^Y`, `S^W`**: if `S^X` is independent of
`(S^Y, S^W)`, `S^Y` is independent of `S^W`, `S^Y` is centered Gaussian and `S^W =ᵈ S^Y`, then
`α S^X + γ S^Y + δ S^W =ᵈ α S^X + √(γ² + δ²) S^Y` (the identity
`√(t(1 − v)) Yᵢ + √(1 − t) Wᵢ =ᵈ √(1 − tv) Yᵢ` of [CCK17], p. 2330). -/
theorem hlaw_of_hasGaussianLaw {SX SY SW : Ω → Fin p → ℝ} (hX : Measurable SX)
    (hY : Measurable SY) (hW : Measurable SW) (hXYW : IndepFun SX (fun ω => (SY ω, SW ω)) P)
    (hYW : IndepFun SY SW P) (hG : HasGaussianLaw SY P) (hlaw : P.map SW = P.map SY)
    (h0 : ∫ ω, SY ω ∂P = 0) (α γ δ : ℝ) :
    P.map (fun ω => α • SX ω + γ • SY ω + δ • SW ω)
      = P.map (fun ω => α • SX ω + √(γ ^ 2 + δ ^ 2) • SY ω) := by
  have h1 : IndepFun (fun ω => α • SX ω) (fun ω => γ • SY ω + δ • SW ω) P :=
    hXYW.comp (measurable_const_smul α)
      (show Measurable fun q : (Fin p → ℝ) × (Fin p → ℝ) => γ • q.1 + δ • q.2 by fun_prop)
  have h2 : IndepFun (fun ω => α • SX ω) (fun ω => √(γ ^ 2 + δ ^ 2) • SY ω) P :=
    hXYW.comp (measurable_const_smul α)
      ((measurable_const_smul (√(γ ^ 2 + δ ^ 2))).comp measurable_fst)
  have e : (fun ω => α • SX ω + γ • SY ω + δ • SW ω)
      = fun ω => α • SX ω + (γ • SY ω + δ • SW ω) := by funext ω; rw [add_assoc]
  rw [e]
  exact map_add_eq_of_indepFun (by fun_prop) (by fun_prop) (by fun_prop) h1 h2
    (map_smul_add_smul_eq_of_hasGaussianLaw hY hW hYW hG hlaw h0 γ δ)

end GaussianStability

/-! ### Rectangle anti-concentration of a Gaussian `S^Y` -/

section GaussianRect

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- `augVec` as a continuous linear map. -/
noncomputable def augCLM (p : ℕ) : (Fin p → ℝ) →L[ℝ] (Fin (p + p) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := augVec, map_add' := augVec_add, map_smul' := fun c x => augVec_smul c x }

lemma augCLM_apply (x : Fin p → ℝ) : augCLM p x = augVec x := rfl

/-- **The rectangle anti-concentration hypothesis `hac` of `rhoRect_le_rate` for Gaussian
`S^Y`** (Nazarov's inequality, [CCK17], Lemma A.1, for `(S^Y, −S^Y)` in dimension `2p`): if `S^Y`
has a Gaussian law with coordinate variances at least `b > 0` and `log(2p) ≥ 1`, then
`hac` holds with `A = (√2 + 2)/√b`. -/
theorem hacRect_of_hasGaussianLaw [NeZero p] {Y : Fin n → Ω → Fin p → ℝ}
    (hY : HasGaussianLaw (normSum Y) P) {b : ℝ} (hb : 0 < b)
    (hvar : ∀ j, b ≤ Var[fun ω => normSum Y ω j; P]) (hp : 1 ≤ Real.log (2 * p))
    (a c : Fin p → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j + t}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}
      ≤ (√2 + 2) / √b * √(Real.log (2 * p)) * t := by
  set Y' : Fin n → Ω → Fin (p + p) → ℝ := fun i ω => augVec (Y i ω) with hY'_def
  have hS : normSum Y' = fun ω => augCLM p (normSum Y ω) :=
    funext fun ω => normSum_augVec Y ω
  have hY' : HasGaussianLaw (normSum Y') P := by rw [hS]; exact hY.map_fun (augCLM p)
  have hvar' : ∀ k, b ≤ Var[fun ω => normSum Y' ω k; P] := by
    intro k
    obtain ⟨j, σ, hσ, h⟩ := augVec_apply_eq k
    have e : (fun ω => normSum Y' ω k) = fun ω => σ * normSum Y ω j := funext fun ω => by
      rw [hS]; exact h _
    rw [e, variance_const_mul, ← sq_abs, hσ, one_pow, one_mul]
    exact hvar j
  have e2 : Real.log ((p + p : ℕ) : ℝ) = Real.log (2 * p) := by push_cast; ring_nf
  have h := hac_of_hasGaussianLaw hY' hb hvar' (by rw [e2]; exact hp) (Fin.append c (-a)) ht
  rw [e2] at h
  have s1 : {ω | ∀ k, normSum Y' ω k ≤ Fin.append c (-a) k + t}
      = {ω | ∀ j, a j - t ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j + t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hY'_def, normSum_augVec]
    have := augVec_le_iff (normSum Y ω) (fun j => a j - t) (fun j => c j + t)
    rw [append_add_sub] at this
    exact this
  have s2 : {ω | ∀ k, normSum Y' ω k ≤ Fin.append c (-a) k}
      = {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hY'_def, normSum_augVec]
    exact augVec_le_iff _ _ _
  rwa [s1, s2] at h

end GaussianRect

/-! ### `hlaw` from summand-level independence and Gaussianity -/

section GaussianSummands

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- Normalized sums over disjoint blocks of an independent family are independent. -/
lemma indepFun_normSum_block {Z : Fin 3 → Fin n → Ω → Fin p → ℝ}
    (hZ : ∀ a i, Measurable (Z a i)) (hind : iIndepFun (fun k : Fin 3 × Fin n => Z k.1 k.2) P)
    (a : Fin 3) (b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) :
    IndepFun (normSum (Z a)) (fun ω => (normSum (Z b) ω, normSum (Z c) ω)) P := by
  classical
  set S : Finset (Fin 3 × Fin n) := Finset.univ.filter fun k => k.1 = a
  set T : Finset (Fin 3 × Fin n) := Finset.univ.filter fun k => k.1 ≠ a
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]; intro k _ h; exact fun h' => h' h
  have hI := hind.indepFun_finset S T hST (fun k => hZ k.1 k.2)
  have hS : ∀ i, (a, i) ∈ S := fun i => by simp [S]
  have hTb : ∀ i, (b, i) ∈ T := fun i => by simp [T, Ne.symm hab]
  have hTc : ∀ i, (c, i) ∈ T := fun i => by simp [T, Ne.symm hac]
  set φ : (↥S → Fin p → ℝ) → Fin p → ℝ := fun z => (√(n : ℝ))⁻¹ • ∑ i, z ⟨(a, i), hS i⟩
  set ψ : (↥T → Fin p → ℝ) → (Fin p → ℝ) × (Fin p → ℝ) := fun z =>
    ((√(n : ℝ))⁻¹ • ∑ i, z ⟨(b, i), hTb i⟩, (√(n : ℝ))⁻¹ • ∑ i, z ⟨(c, i), hTc i⟩)
  have hφ : Measurable φ := by
    have : Measurable fun z : ↥S → Fin p → ℝ => ∑ i, z ⟨(a, i), hS i⟩ :=
      Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _
    exact this.const_smul ((√(n : ℝ))⁻¹)
  have hψ : Measurable ψ := by
    have h1 : Measurable fun z : ↥T → Fin p → ℝ => ∑ i, z ⟨(b, i), hTb i⟩ :=
      Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _
    have h2 : Measurable fun z : ↥T → Fin p → ℝ => ∑ i, z ⟨(c, i), hTc i⟩ :=
      Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _
    exact (h1.const_smul ((√(n : ℝ))⁻¹)).prodMk (h2.const_smul ((√(n : ℝ))⁻¹))
  exact hI.comp hφ hψ

/-- **The hypothesis `hlaw` from summand-level assumptions** ([CCK17], proof of Lemma 5.1:
`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` independent, `Yᵢ` centered Gaussian, `Wᵢ =ᵈ Yᵢ`). With
`X = Z 0`, `Y = Z 1`, `W = Z 2`:
`α S^X + γ S^Y + δ S^W =ᵈ α S^X + √(γ² + δ²) S^Y`. -/
theorem hlaw_of_iIndepFun {Z : Fin 3 → Fin n → Ω → Fin p → ℝ}
    (hZ : ∀ a i, Measurable (Z a i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => Z k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Z 1 i) P) (hlawW : ∀ i, P.map (Z 2 i) = P.map (Z 1 i))
    (hY1 : ∀ i j, ∫ ω, Z 1 i ω j ∂P = 0) (α γ δ : ℝ) :
    P.map (fun ω => α • normSum (Z 0) ω + γ • normSum (Z 1) ω + δ • normSum (Z 2) ω)
      = P.map (fun ω => α • normSum (Z 0) ω + √(γ ^ 2 + δ ^ 2) • normSum (Z 1) ω) := by
  have hm : ∀ a, Measurable (normSum (Z a)) := fun a => measurable_normSum (hZ a)
  have hXYW := indepFun_normSum_block hZ hind 0 1 2 (by decide) (by decide)
  have hYW : IndepFun (normSum (Z 1)) (normSum (Z 2)) P := by
    have := indepFun_normSum_block hZ hind 1 2 2 (by decide) (by decide)
    exact this.comp measurable_id measurable_fst
  have hindY : ∀ a, iIndepFun (Z a) P := fun a =>
    hind.precomp (g := fun i : Fin n => (a, i)) fun i j h => (Prod.ext_iff.1 h).2
  have hGY : HasGaussianLaw (normSum (Z 1)) P :=
    HighDimCLTGaussian.hasGaussianLaw_normalizedSum (hindY 1) hG
  -- equal laws of the normalized sums
  have hpi : ∀ a, P.map (fun ω i => Z a i ω) = Measure.pi fun i => P.map (Z a i) := fun a =>
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hZ a i).aemeasurable).1 (hindY a)
  have hg0 : Measurable fun z : Fin n → Fin p → ℝ => ∑ i, z i :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hg : Measurable fun z : Fin n → Fin p → ℝ => (√(n : ℝ))⁻¹ • ∑ i, z i :=
    hg0.const_smul ((√(n : ℝ))⁻¹)
  have hlaw : P.map (normSum (Z 2)) = P.map (normSum (Z 1)) := by
    have e : ∀ a, P.map (normSum (Z a))
        = (P.map fun ω i => Z a i ω).map fun z => (√(n : ℝ))⁻¹ • ∑ i, z i := fun a => by
      rw [Measure.map_map hg (Measurable.of_eval fun i => hZ a i)]; rfl
    rw [e, e, hpi, hpi]
    simp_rw [hlawW]
  -- centring
  have h0 : ∫ ω, normSum (Z 1) ω ∂P = 0 := by
    ext j
    rw [eval_integral (fun j => hGY.integrable.eval j)]
    simp only [normSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hG i).integrable.eval j]
    simp [hY1]
  exact hlaw_of_hasGaussianLaw (hm 0) (hm 1) (hm 2) hXYW hYW hGY hlaw h0 α γ δ

end GaussianSummands

end HighDimCLTRate
end EmpiricalProcess
