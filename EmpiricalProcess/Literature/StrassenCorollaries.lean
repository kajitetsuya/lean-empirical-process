/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.StrassenProof
import EmpiricalProcess.Literature.CCKGaussianMoments

/-!
# Gaussian couplings without the Strassen hypothesis

Sources:

* [Str65] V. Strassen (1965), The existence of probability measures with given marginals,
  *Ann. Math. Statist.* 36(2), 423–439, Theorem 11.
* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597: Lemma 4.1 (p. 1584), Theorem 4.1
  (p. 1582).
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651: Theorem 2.1 (p. 3636).

The coupling results of the library take Strassen's theorem as the explicit hypothesis
`StrassenCoupling.StrassenTheorem`. It is proved in `EmpiricalProcess.Literature.StrassenProof`
(`StrassenProof.strassenTheorem` for Polish spaces, `StrassenProof.strassenTheorem_real`), and
this file restates the main coupling results with the hypothesis discharged (the suffix
`_unconditional` marks a result without the hypothesis `StrassenTheorem ℝ`).

## Main results

* `exists_coupled_iff_strassenCondition_polish`: [CCK14], Lemma 4.1, for every Polish metric
  space (in [CCK14], `ℝ`).
* `exists_vmax_coupled_of_uniform_unconditional`: the coupling of maxima, the library's analogue
  of [CCK14], Theorem 4.1.
* `exists_shiftedSup_coupled_of_isVCType_gaussian_unconditional`: the Gaussian coupling of the
  supremum of the empirical process over a VC-type class, the library's analogue of [CCK16],
  Theorem 2.1.

The other theorems with the hypothesis `hS : StrassenTheorem ℝ` are discharged in the same way,
by supplying `StrassenProof.strassenTheorem_real`.
-/

namespace EmpiricalProcess
namespace StrassenProof

open MeasureTheory ProbabilityTheory Real Set Metric StrassenCoupling
open scoped ENNReal NNReal

/-! ### [CCK14], Lemma 4.1 -/

section Lemma41

open unitInterval

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [Nonempty X]

/-- **[CCK14], Lemma 4.1, without the Strassen hypothesis** (p. 1584). Let `X` be a Polish
metric space with its Borel σ-algebra, `V : Ω → X` measurable with law `μ`, and `U` a uniform
random variable on `(Ω, P)` independent of `V`. For a probability measure `ν` on `X`, `δ ≥ 0`
and any `ε`, there is a measurable `W : Ω → X` with law `ν` and `P(d(V, W) > δ) ≤ ε` if and only
if `μ(A) ≤ ν(A^δ) + ε` for every Borel `A`. [CCK14] states it for `X = ℝ` and `δ, ε > 0`.
This is `StrassenCoupling.exists_coupled_iff_strassenCondition` with `StrassenTheorem X`
discharged by `strassenTheorem`. Non-vacuity: `StrassenCoupling.randomization_hypotheses`
supplies `V` and `U` on `X × [0, 1]`; `exists_coupling_dirac_halfDiracs` exhibits a pair
`μ`, `ν` satisfying the condition with `δ = ε = 1/2` and `μ ≠ ν`. -/
theorem exists_coupled_iff_strassenCondition_polish {V : Ω → X} (hV : Measurable V)
    {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume) (hind : IndepFun V U P)
    {ν : Measure X}
    [IsProbabilityMeasure ν] {δ ε : ℝ} (hδ : 0 ≤ δ) :
    (∃ W : Ω → X, Measurable W ∧ P.map W = ν ∧ P.real {ω | δ < dist (V ω) (W ω)} ≤ ε) ↔
      StrassenCondition (P.map V) ν δ ε :=
  exists_coupled_iff_strassenCondition strassenTheorem hV hU hUlaw hind hδ

end Lemma41

/-! ### Coupling of maxima ([CCK14], Theorem 4.1) -/

section MaximaCoupling

open CCKCoupling GaussianApprox unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
  [NeZero p]

/-- **Coupling of maxima without the Strassen hypothesis** (the library's analogue of [CCK14],
Theorem 4.1, p. 1582): `CCKCoupling.exists_vmax_coupled_of_uniform` with `StrassenTheorem ℝ`
discharged by `strassenTheorem_real`. For independent pairs `(Xᵢ, Yᵢ)` in `ℝᵖ` with matching
first and second moments and finite third moments, and a uniform `U` independent of
`Z = maxⱼ (∑Xᵢ + a)ⱼ`, there is a measurable `Z̃` with the law of `maxⱼ (∑Yᵢ + a)ⱼ` and
`P(|Z − Z̃| > 2r + 2β⁻¹ log p) ≤ K(β, r)/6 · M`, `K(β, r) = smoothCost β r`,
`M = ∑ᵢ (E‖Xᵢ‖³ + E‖Yᵢ‖³)`. Deviations from [CCK14] are those listed in
`EmpiricalProcess.Literature.CCKCoupling`. No full example is formalized (see the docstring of
the original theorem). -/
theorem exists_vmax_coupled_of_uniform_unconditional {n : ℕ}
    {X Y : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) P)
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hY3 : ∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P)
    (h1 : ∀ i j, ∫ ω, X i ω j ∂P = ∫ ω, Y i ω j ∂P)
    (h2 : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = ∫ ω, Y i ω j * Y i ω k ∂P)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (a : Fin p → ℝ)
    {U : Ω → I} (hU : Measurable U) (hUlaw : P.map U = volume)
    (hZU : IndepFun (fun ω => vmax (∑ i, X i ω + a)) U P) :
    ∃ W : Ω → ℝ, Measurable W ∧ P.map W = P.map (fun ω => vmax (∑ i, Y i ω + a)) ∧
      P.real {ω | 2 * r + 2 * (Real.log p / β) < |vmax (∑ i, X i ω + a) - W ω|}
        ≤ smoothCost β r / 6 * ∑ i, (∫ ω, ‖X i ω‖ ^ 3 ∂P + ∫ ω, ‖Y i ω‖ ^ 3 ∂P) :=
  exists_vmax_coupled_of_uniform strassenTheorem_real hX hY hind hX3 hY3 h1 h2 hβ hr a hU hUlaw hZU

end MaximaCoupling

/-! ### Gaussian coupling of the supremum ([CCK16], Theorem 2.1) -/

section VCRate

open SupremumGaussianApprox CCKCoupling CCKModuli CCKConcentration CCKUnboundedEnvelope CCKStein
  HighDimCLTRate

universe u v w

variable {S : Type w} [MeasurableSpace S] {μ : Measure S} {n p : ℕ}

/-- **Gaussian coupling of the supremum for VC-type classes, without the Strassen hypothesis**
(the library's analogue of [CCK16], Theorem 2.1, p. 3636):
`CCKGaussianMoments.exists_shiftedSup_coupled_of_isVCType_gaussian` with `StrassenTheorem ℝ`
discharged by `strassenTheorem_real`. All other hypotheses and the conclusion are those of the
original theorem (i.i.d. data on the canonical product space, a countable VC-type class with
envelope `F ∈ L^q`, `q ≥ 3`, the net, Gaussian comparison vectors with the covariances of the
centred net evaluations, a centred Gaussian process `G` with its moduli hypotheses, and a
uniform `U` independent of `Z`): there is a measurable `W` with the law of
`Z̃ = sup_s (c s + G s)` and the stated bound on `P(|Z − W| > ·)`. Deviations from [CCK16] are
those listed for the original theorem. No full example is formalized (see the docstring of the
original theorem). -/
theorem exists_shiftedSup_coupled_of_isVCType_gaussian_unconditional
    {T : Type v} [PseudoEMetricSpace T] [Countable T] {Ω' : Type u} [MeasurableSpace Ω']
    [IsProbabilityMeasure μ] {Q : Measure Ω'} [NeZero p] (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t)) {F : S → ℝ} (hFm : Measurable F)
    (hF3 : MemLp F 3 μ) (hfF : ∀ t x, |f t x| ≤ F x) {m₃ : ℝ} (hm₃0 : 0 < m₃)
    (hm₃ : ∀ t, ∫ x, |f t x| ^ 3 ∂μ ≤ m₃) {σf : ℝ} (hσf : 0 < σf)
    (hf2 : ∀ t, ∫ x, f t x ^ 2 ∂μ ≤ σf ^ 2) {q : ℝ} (hq : 3 ≤ q)
    (hFq : Integrable (fun x => |F x| ^ q) μ) {mq : ℝ} (hmq0 : 0 < mq)
    (hmq : ∫ x, |F x| ^ q ∂μ ≤ mq) {γ : ℝ} (hγ : 0 < γ)
    (hF0 : eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ ≠ 0)
    {A v : ℝ} (hA : 0 ≤ A) (hv : 0 ≤ v) (hVC : IsVCType (range f) F A v)
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hnet : ∀ t, eLpNorm (envelopeTrunc F (momentLevel n mq γ q) (f t) -
        envelopeTrunc F (momentLevel n mq γ q) (f (τ (pr t)))) 2 μ ≤
      ENNReal.ofReal δ * eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ)
    {Y : Fin n → (Fin n → S) → Fin p → ℝ} (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i y => (netEvalVec (Measure.pi fun _ : Fin n => μ)
      (fun i y => y i) f τ i y, Y i y)) (Measure.pi fun _ : Fin n => μ))
    (hGY : ∀ i, HasGaussianLaw (Y i) (Measure.pi fun _ : Fin n => μ))
    (hY1 : ∀ i j, ∫ y, Y i y j ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hXY : ∀ i j k, ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j
        * Y i y k ∂(Measure.pi fun _ : Fin n => μ) = 0)
    (hYY : ∀ i j k, ∫ y, Y i y j * Y i y k ∂(Measure.pi fun _ : Fin n => μ) =
        ∫ y, netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y j *
          netEvalVec (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f τ i y k
            ∂(Measure.pi fun _ : Fin n => μ))
    {G : Ω' → T → ℝ} (hG : IsGaussianProcess (fun t ω' => G ω' t) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = (Measure.pi fun _ : Fin n => μ).map (normSum Y))
    (hsg : IsSubGaussianProcess (fun t ω' => G ω' t) Q)
    {σ : ℝ} (hσ : ∀ t, Var[fun ω' => G ω' t - G ω' (τ (pr t)); Q] ≤ σ ^ 2)
    (hbdd : ∀ ω', BddAbove (range fun t => |G ω' t - G ω' (τ (pr t))|))
    {η : ℝ≥0} (hη : 0 < η) (hnet' : ∀ t, edist t (τ (pr t)) ≤ η) {K' c' κ : ℝ}
    (hK' : 0 ≤ K') (hc' : 0 ≤ c') (hηκ : (η : ℝ) ≤ κ)
    (hpack : ∀ u : ℝ, 0 < u → u ≤ κ →
      (packingNumber u.toNNReal (univ : Set T) : ℝ≥0∞) ≤ ENNReal.ofReal (K' * (κ / u) ^ c'))
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hZ' : AEMeasurable (fun ω' => shiftedSup c (G ω')) Q)
    {U : (Fin n → S) → unitInterval} (hU : Measurable U)
    (hUlaw : (Measure.pi fun _ : Fin n => μ).map U = volume)
    (hZU : IndepFun (fun y => shiftedSup c (fun s =>
      centredEmpProc (Measure.pi fun _ : Fin n => μ) (fun i y => y i) f s y)) U
        (Measure.pi fun _ : Fin n => μ)) :
    ∃ W : (Fin n → S) → ℝ, Measurable W ∧
      (Measure.pi fun _ : Fin n => μ).map W = Q.map (fun ω' => shiftedSup c (G ω')) ∧
      (Measure.pi fun _ : Fin n => μ).real {y |
          2 * ε + 2 * (momentLevel n mq γ q * vcModulusDeviation A v δ
              ((eLpNorm (envelopeTrunc F (momentLevel n mq γ q) F) 2 μ).toReal /
                momentLevel n mq γ q) n t + γ * (momentLevel n mq γ q / √(n : ℝ)))
            + (subGaussianConst.{u, v} * polyPackingIntegralBound K' c' κ η + x)
            + 4 * steinDelta (max 1 (Real.log p)) (8 * (1 + 12 * √3) * m₃)
                (2 ^ (q + 1) * mq + 2 * (√(q + 2) * (σf * √(Real.log p) + σf)) ^ q) γ q n
          < |shiftedSup c (fun s => centredEmpProc (Measure.pi fun _ : Fin n => μ)
              (fun i y => y i) f s y) - W y|}
        ≤ 2 * steinConst * γ + (Real.exp (-t) + γ)
          + Real.exp (-(2 * x ^ 2 / (π ^ 2 * σ ^ 2))) :=
  CCKGaussianMoments.exists_shiftedSup_coupled_of_isVCType_gaussian strassenTheorem_real hn hfm hFm
    hF3 hfF hm₃0 hm₃ hσf hf2 hq hFq hmq0 hmq hγ hF0 hA hv hVC hc hδ hδ1 hnet hY hind hGY hY1 hXY
    hYY hG hGlaw hsg hσ hbdd hη hnet' hK' hc' hηκ hpack ht hx hZ' hU hUlaw hZU

end VCRate

end StrassenProof
end EmpiricalProcess
