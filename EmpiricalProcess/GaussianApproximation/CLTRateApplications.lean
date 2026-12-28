/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.CLTRate
import Mathlib.Probability.Independence.InfinitePi

/-!
# Applications of the `n^{-1/6}` high-dimensional CLT of [CCK17]

Continuation of `EmpiricalProcess.GaussianApproximation.CLTRate`. Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators checked against a local copy of [CCK17]: `Lₙ`, `M_{n,X}(φ)`, `M_{n,Y}(φ)`,
`Mₙ = M_{n,X} + M_{n,Y}` and (5), p. 2312; Theorem 2.1, (6)–(7) and the condition
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b`, p. 2313; (M.1), (M.2), (E.1), (E.2), (9) and Proposition 2.1, p. 2314;
proof of Lemma 5.1 (the independent copies `W`, "all `3n` vectors independent"), p. 2325;
proof of Theorem 2.1, pp. 2331–2332; Lemma C.1 and proof of Proposition 2.1, pp. 2332–2333.

`HighDimCLTRate.rhoRect_le_rate` (Theorem 2.1 for rectangles) takes abstract hypotheses on
`(X, Y, W)`: independence of the triples, vanishing cross moments, Gaussian stability `hlaw`,
anti-concentration `hac` and a bound `L` on the averaged third moments of `X`, `Y` *and* `W`.
This file discharges all of them in [CCK17]'s setting, leaving only moment conditions on `X`.

## Main results

1. **Rows of an independent array** (`iIndepFun_rows_of_iIndepFun_prod`): if `(Xᵢⱼ)_{(i,j)}`
   is an independent family, so are the rows `(Xᵢⱼ)ⱼ` (a partial converse of Mathlib's
   `iIndepFun_uncurry'`: only independence of the rows is concluded).
2. **Gaussian third moments** (`integral_abs_pow_three_le_of_hasGaussianLaw`,
   `integral_abs_pow_three_le_mul_of_hasGaussianLaw`): for a centered real Gaussian `V`,
   `E|V|³ ≤ 6√3 σ³` whenever `0 < σ` and `Var V ≤ σ²`, hence `E|V|³ ≤ 6√3 E|U|³` whenever
   `Var V ≤ E U²` (Lyapunov,
   `integral_sq_le_of_abs_pow_three`). This is the bound `E|Yᵢⱼ|³ ≲ E|Xᵢⱼ|³` used by [CCK17].
3. **Discharging the hypotheses for Gaussian copies** (`gaussCopy_hypotheses`,
   `hasGaussianLaw_normSum_and_variance`, `thirdMoment_le_of_gaussCopy`,
   `tailSum_eq_of_map_eq`): if the `3n` vectors `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` are
   independent, `Xᵢ` centered with `E‖Xᵢ‖³ < ∞`, `Yᵢ` centered Gaussian with the covariance of
   `Xᵢ` and `Wᵢ =ᵈ Yᵢ`, then every structural hypothesis of `rhoRect_le_rate` holds, `S^Y` is
   Gaussian with coordinate variances `n⁻¹ ∑ᵢ E Xᵢⱼ²`, the triple moment bound holds with
   `L' = (1 + 12√3) L` whenever `L ≥ Lₙ`, and the tail functional is
   `M_{n,X} + 2 M_{n,Y}`.
4. **Theorem 2.1 in terms of `X`** (`rhoRect_le_rate_gaussCopy`,
   `abs_rect_sub_le_rate_gaussCopy`, and `rhoInterp_le_rate_gaussCopy` for `ϱₙ`): under (M.1)
   with `b > 0`, `L ≥ Lₙ`, `log p ≥ 1`, with `A = (√2 + 2)/√b`, `K' = 8 keyConst A`,
   `L' = (1 + 12√3) L` and `φₙ = K'⁻¹ (L'² log⁴ p/n)^{-1/6}`,
   `sup_{a,c} |P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)| ≤ ϱₙ'
     ≤ 5 K'² ((L'² log⁷ p/n)^{1/6} + (M_{n,X}(φₙ) + 2 M_{n,Y}(φₙ))/L')`.
5. **Non-vacuity** (`radGaussCopy_hypotheses`, `radGaussCopy_rect_rate`): Rademacher `Xᵢ`
   against standard Gaussian `Yᵢ`, `Wᵢ` on the product space `Fin 3 × Fin n → ℝᵖ` satisfy every
   hypothesis of item 4 with `b = L = 1`, for every `n ≥ 1` and `log p ≥ 1`.

## Deviations and conventions (the library's own)

* **Independence.** The array `![X, Y, W] a i`, `(a, i) ∈ Fin 3 × Fin n`, is assumed independent
  ([CCK17], p. 2325: `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` independent); the copy `W` is assumed to
  exist on the same probability space ([CCK17]: "we may assume").
* **Moments.** `Lₙ` of [CCK17] is a maximum over `j`; here `L` is any bound with
  `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` for all `j` ([CCK17]'s "every constant `L̄ₙ ≥ Lₙ`"). The rate is stated
  with `L' = (1 + 12√3) L`; `6√3` replaces the exact Gaussian constant `2√(2/π)`.
* **Tail functional.** `tailSum P X Y Y φ = M_{n,X}(φ) + 2 M_{n,Y}(φ) ≤ 2 Mₙ(φ)` (the `W`-term
  of `rhoRect_le_rate` equals the `Y`-term). The Gaussian tail `M_{n,Y}` is not bounded by
  `M_{n,X}` (it cannot be in general: bounded `X` has `M_{n,X}(φ) = 0` for small `φ`); [CCK17]
  keep it in (6) as well.
* **Constants.** All constants (`keyConst`, `8`, `5`, `1 + 12√3`, `(√2 + 2)/√b`) are the
  library's own; [CCK17] gives constants depending only on `b`. Rectangles have finite
  endpoints; for endpoints in `[−∞, ∞]` see `EmpiricalProcess.GaussianApproximation.RectExtended`
  (`abs_rect_sub_le_rate_gaussCopy_extRect`).

## Continued in

* `EmpiricalProcess.GaussianApproximation.CLTRectangles`: [CCK17], Proposition 2.1 and Lemma C.1
  (`abs_rect_sub_le_of_expMoment`, `abs_rect_sub_le_of_polyMoment`,
  `setIntegral_pow_three_le_of_exp_tail`), with (E.2) for `q ≥ 3` and the `ψ₁` maximal
  inequality replaced by a union bound; see that file's docstring.

## Not formalized

* Proposition 2.1, case (E.2), for `2 < q < 3` here; it is proved in
  `EmpiricalProcess.GaussianApproximation.CLTRectanglesTruncated`.

Rectangles with infinite endpoints are covered in
`EmpiricalProcess.GaussianApproximation.RectExtended` (`abs_rect_sub_le_rate_gaussCopy_extRect`).
-/

namespace EmpiricalProcess
namespace HighDimCLTRateApplications

open MeasureTheory ProbabilityTheory Real Set HighDimCLT HighDimCLTRate HighDimCLTGaussian
  GaussianComparisonMax GaussianComparison
open scoped ENNReal NNReal

/-! ### Independence of blocks -/

section Blocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Grouping an independent array by rows.** If `(Xᵢⱼ)_{(i,j)}` is an independent family,
then the rows `(Xᵢⱼ)ⱼ`, `i ∈ ι`, are independent. This is a partial converse of Mathlib's
`iIndepFun_uncurry'`: it concludes only the independence of the rows (independence within each
row is `iIndepFun.precomp`). -/
lemma iIndepFun_rows_of_iIndepFun_prod {ι κ 𝓧 : Type*} [MeasurableSpace 𝓧] {X : ι → κ → Ω → 𝓧}
    (mX : ∀ i j, Measurable (X i j)) (h : iIndepFun (fun q : ι × κ => X q.1 q.2) P) :
    iIndepFun (fun i ω j => X i j ω) P := by
  have hσ : iIndepFun (fun q : (_ : ι) × κ => X q.1 q.2) P :=
    h.precomp (g := Equiv.sigmaEquivProd ι κ) (Equiv.sigmaEquivProd ι κ).injective
  have hrow : ∀ i, iIndepFun (X i) P := fun i =>
    h.precomp (g := fun j : κ => (i, j)) fun j j' e => (Prod.ext_iff.1 e).2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => Measurable.of_eval (mX i))]
  have e : (fun ω i j => X i j ω)
      = (MeasurableEquiv.piCurry fun (_ : ι) (_ : κ) => 𝓧) ∘ fun ω q => X q.1 q.2 ω := by
    funext ω i j; rfl
  have hm : Measurable fun ω (q : (_ : ι) × κ) => X q.1 q.2 ω :=
    Measurable.of_eval fun q => mX q.1 q.2
  have hjoint : P.map (fun ω (q : (_ : ι) × κ) => X q.1 q.2 ω)
      = Measure.infinitePi fun q : (_ : ι) × κ => P.map (X q.1 q.2) :=
    hσ.map_fun_eq_infinitePi_map fun q => mX q.1 q.2
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) hm, hjoint,
    Measure.infinitePi_map_piCurry (fun i j => P.map (X i j))]
  congr 1
  funext i
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (mX i)).1 (hrow i)).symm

end Blocks

/-! ### Third moments of Gaussian coordinates -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Lyapunov's inequality `E U² ≤ t²` when `E|U|³ ≤ t³`, `t > 0` (one coordinate). -/
lemma integral_sq_le_of_abs_pow_three {U : Ω → ℝ} (h3 : Integrable (fun ω => |U ω| ^ 3) P)
    {t : ℝ} (ht : 0 < t) (hB : ∫ ω, |U ω| ^ 3 ∂P ≤ t ^ 3) : ∫ ω, U ω ^ 2 ∂P ≤ t ^ 2 := by
  have hn : ∀ ω, ‖(fun _ : Fin 1 => U ω)‖ = |U ω| := fun ω => by
    rw [pi_norm_const, Real.norm_eq_abs]
  have h3' : Integrable (fun ω => ‖(fun _ : Fin 1 => U ω)‖ ^ 3) P := by simpa only [hn] using h3
  have hB' : ∫ ω, ‖(fun _ : Fin 1 => U ω)‖ ^ 3 ∂P ≤ t ^ 3 := by simpa only [hn] using hB
  exact integral_sq_coord_le (U := fun ω (_ : Fin 1) => U ω) h3' ht hB' 0

/-- **Third absolute moment of a centered real Gaussian**: `E|U|³ ≤ 6√3 σ³` if `Var U ≤ σ²`,
`σ > 0` (via `integral_norm_pow_three_le_of_hasGaussianLaw` in dimension one with `L = 3/2`).
The exact value is `2 √(2/π) (Var U)^{3/2}`; the constant `6√3` is the library's own. -/
lemma integral_abs_pow_three_le_of_hasGaussianLaw {U : Ω → ℝ} (hG : HasGaussianLaw U P)
    (hU : Measurable U) (h0 : ∫ ω, U ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ) (hvar : Var[U; P] ≤ σ ^ 2) :
    ∫ ω, |U ω| ^ 3 ∂P ≤ 6 * √3 * σ ^ 3 := by
  set c : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hG' : HasGaussianLaw (fun ω => c (U ω)) P := hG.map_fun c
  have hc : ∀ x, c x = fun _ => x := fun x => rfl
  have hn : ∀ ω, ‖c (U ω)‖ = |U ω| := fun ω => by
    rw [hc, pi_norm_const, Real.norm_eq_abs]
  have h := integral_norm_pow_three_le_of_hasGaussianLaw (p := 1) hG' (by fun_prop)
    (fun _ => h0) hσ (fun _ => hvar) (L := 3 / 2)
    (by have := Real.log_two_lt_d9; norm_num; linarith) le_rfl
  simp only [hn] at h
  refine h.trans (le_of_eq ?_)
  rw [show 2 * (3 / 2 : ℝ) = 3 by norm_num, mul_pow]
  have : √3 ^ 3 = 3 * √3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  rw [this]; ring

/-- **Gaussian third moments are dominated by those of the matched variable**: if `V` is a
centered real Gaussian with `Var V ≤ E U²`, then `E|V|³ ≤ 6√3 E|U|³` (Lyapunov:
`(E U²)^{3/2} ≤ E|U|³`). -/
lemma integral_abs_pow_three_le_mul_of_hasGaussianLaw {U V : Ω → ℝ} (hG : HasGaussianLaw V P)
    (hV : Measurable V) (h0 : ∫ ω, V ω ∂P = 0) (hU3 : Integrable (fun ω => |U ω| ^ 3) P)
    (hvar : Var[V; P] ≤ ∫ ω, U ω ^ 2 ∂P) :
    ∫ ω, |V ω| ^ 3 ∂P ≤ 6 * √3 * ∫ ω, |U ω| ^ 3 ∂P := by
  set m := ∫ ω, |U ω| ^ 3 ∂P
  have hm : 0 ≤ m := integral_nonneg fun _ => by positivity
  have hc : 0 < 6 * √3 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := (m + ε / (6 * √3)) ^ ((3 : ℕ) : ℝ)⁻¹
  have hpos : 0 < m + ε / (6 * √3) := by positivity
  have ht : 0 < t := Real.rpow_pos_of_pos hpos _
  have ht3 : t ^ 3 = m + ε / (6 * √3) := Real.rpow_inv_natCast_pow hpos.le (by norm_num)
  have h2 := integral_sq_le_of_abs_pow_three hU3 ht
    (by rw [ht3]; exact le_add_of_nonneg_right (by positivity))
  have := integral_abs_pow_three_le_of_hasGaussianLaw hG hV h0 ht (hvar.trans h2)
  rw [ht3] at this
  calc _ ≤ 6 * √3 * (m + ε / (6 * √3)) := this
    _ = 6 * √3 * m + ε := by field_simp

end Moments

/-! ### Gaussian copies: discharging the hypotheses of Theorem 2.1 -/

section GaussianCopy

variable {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y W : Fin n → Ω → Fin p → ℝ}

omit [IsProbabilityMeasure P] in
lemma measurable_vecXYW (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hW : ∀ i, Measurable (W i)) (a : Fin 3) (i : Fin n) : Measurable (![X, Y, W] a i) := by
  fin_cases a
  exacts [hX i, hY i, hW i]

omit [IsProbabilityMeasure P] in
/-- Two vectors of the array `(X, Y, W)` in different positions are independent. -/
lemma indepFun_vecXYW (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    {a b : Fin 3} (hab : a ≠ b) (i : Fin n) :
    IndepFun (![X, Y, W] a i) (![X, Y, W] b i) P :=
  hind.indepFun (i := (a, i)) (j := (b, i)) fun h => hab (Prod.ext_iff.1 h).1

/-- The triples `(Xᵢ, Yᵢ, Wᵢ)` are independent across `i` when all `3n` vectors are. -/
lemma iIndepFun_triple_of_vecXYW (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P) :
    iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P := by
  have hsw : iIndepFun (fun q : Fin n × Fin 3 => ![X, Y, W] q.2 q.1) P :=
    hind.precomp (g := Prod.swap) Prod.swap_injective
  have hc := iIndepFun_rows_of_iIndepFun_prod (X := fun i a => ![X, Y, W] a i)
    (fun i a => measurable_vecXYW hX hY hW a i) hsw
  exact hc.comp (fun _ u => (u 0, u 1, u 2)) fun _ => by fun_prop

omit [IsProbabilityMeasure P] in
/-- The vectors `Yᵢ` are independent across `i`. -/
lemma iIndepFun_Y_of_vecXYW
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P) : iIndepFun Y P :=
  hind.precomp (g := fun i : Fin n => ((1 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2

omit [IsProbabilityMeasure P] in
lemma integral_comp_eq_of_map_eq {E : Type*} [MeasurableSpace E] {U V : Ω → E}
    (hU : Measurable U) (hV : Measurable V) (h : P.map U = P.map V) {g : E → ℝ}
    (hg : Measurable g) : ∫ ω, g (U ω) ∂P = ∫ ω, g (V ω) ∂P := by
  rw [← integral_map hU.aemeasurable hg.aestronglyMeasurable, h,
    integral_map hV.aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
lemma integrable_abs_coord_pow_three {U : Ω → Fin p → ℝ} (hU : Measurable U)
    (h3 : Integrable (fun ω => ‖U ω‖ ^ 3) P) (j : Fin p) :
    Integrable (fun ω => |U ω j| ^ 3) P := by
  refine h3.mono' (by fun_prop : Measurable fun ω => |U ω j| ^ 3).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := norm_le_pi_norm (U ω) j
  rw [Real.norm_eq_abs] at this
  exact pow_le_pow_left₀ (abs_nonneg _) this 3

omit [IsProbabilityMeasure P] in
lemma integral_mul_eq_zero_of_indepFun {U V : Ω → Fin p → ℝ} (hU : Measurable U)
    (hV : Measurable V) (h : IndepFun U V P) (hU1 : ∀ j, ∫ ω, U ω j ∂P = 0) (j k : Fin p) :
    ∫ ω, U ω j * V ω k ∂P = 0 := by
  have h' := (h.comp (measurable_pi_apply j)
    (measurable_pi_apply k)).integral_fun_mul_eq_mul_integral
    ((measurable_pi_apply j).comp hU).aestronglyMeasurable
    ((measurable_pi_apply k).comp hV).aestronglyMeasurable
  simp only [Function.comp_apply] at h'
  rw [h']
  change (∫ ω, U ω j ∂P) * _ = 0
  rw [hU1, zero_mul]

/-- `Var Vⱼ = E Uⱼ²` for centered `V` with `E VⱼVⱼ = E UⱼUⱼ`. -/
lemma variance_coord_eq_of_moments {U V : Ω → Fin p → ℝ} (hV : ∀ j, MemLp (fun ω => V ω j) 2 P)
    (hV1 : ∀ j, ∫ ω, V ω j ∂P = 0)
    (hVV : ∀ j, ∫ ω, V ω j * V ω j ∂P = ∫ ω, U ω j * U ω j ∂P) (j : Fin p) :
    Var[fun ω => V ω j; P] = ∫ ω, U ω j ^ 2 ∂P := by
  rw [variance_eq_sub (hV j)]
  simp only [Pi.pow_apply, sq]
  rw [hV1 j, hVV j]
  ring

/-- **The hypotheses of `rhoRect_le_rate` other than `hac` and the moment bounds, for Gaussian
copies.** Let `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be independent (as a family indexed by
`Fin 3 × Fin n`), `Xᵢ` centered with `E‖Xᵢ‖³ < ∞`, `Yᵢ` centered Gaussian with the covariance of
`Xᵢ`, and `Wᵢ =ᵈ Yᵢ` ([CCK17], proof of Lemma 5.1, p. 2325). Then the triples are independent
across `i`, `Yᵢ`, `Wᵢ` have finite third moments, `Wᵢ` is centered, all cross moments within a
triple vanish, `Wᵢ` has the covariance of `Xᵢ`, and Gaussian stability `hlaw` holds. -/
theorem gaussCopy_hypotheses (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) :
    iIndepFun (fun i ω => (X i ω, Y i ω, W i ω)) P ∧
    (∀ i, Integrable (fun ω => ‖Y i ω‖ ^ 3) P) ∧
    (∀ i, Integrable (fun ω => ‖W i ω‖ ^ 3) P) ∧
    (∀ i j, ∫ ω, W i ω j ∂P = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * Y i ω k ∂P = 0) ∧
    (∀ i j k, ∫ ω, X i ω j * W i ω k ∂P = 0) ∧
    (∀ i j k, ∫ ω, Y i ω j * W i ω k ∂P = 0) ∧
    (∀ i j k, ∫ ω, W i ω j * W i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) ∧
    (∀ α γ δ : ℝ,
      P.map (fun ω => α • normSum X ω + γ • normSum Y ω + δ • normSum W ω)
        = P.map (fun ω => α • normSum X ω + √(γ ^ 2 + δ ^ 2) • normSum Y ω)) := by
  have hGW : ∀ i, HasGaussianLaw (W i) P := fun i =>
    ⟨(hW i).aemeasurable, by rw [hlawW]; exact (hG i).isGaussian_map⟩
  have h3G : ∀ {U : Ω → Fin p → ℝ}, HasGaussianLaw U P → Integrable (fun ω => ‖U ω‖ ^ 3) P :=
    fun hU => (hU.memLp (p := ((3 : ℕ) : ℝ≥0∞)) (by simp)).integrable_norm_pow (by norm_num)
  have hW1 : ∀ i j, ∫ ω, W i ω j ∂P = 0 := fun i j => by
    rw [integral_comp_eq_of_map_eq (hW i) (hY i) (hlawW i) (measurable_pi_apply j), hY1]
  refine ⟨iIndepFun_triple_of_vecXYW hX hY hW hind, fun i => h3G (hG i), fun i => h3G (hGW i),
    hW1, fun i j k => ?_, fun i j k => ?_, fun i j k => ?_, fun i j k => ?_, ?_⟩
  · exact integral_mul_eq_zero_of_indepFun (hX i) (hY i)
      (indepFun_vecXYW hind (a := 0) (b := 1) (by decide) i) (hX1 i) j k
  · exact integral_mul_eq_zero_of_indepFun (hX i) (hW i)
      (indepFun_vecXYW hind (a := 0) (b := 2) (by decide) i) (hX1 i) j k
  · exact integral_mul_eq_zero_of_indepFun (hY i) (hW i)
      (indepFun_vecXYW hind (a := 1) (b := 2) (by decide) i) (hY1 i) j k
  · rw [integral_comp_eq_of_map_eq (g := fun x => x j * x k) (hW i) (hY i) (hlawW i)
      (by fun_prop), hYY]
  · exact hlaw_of_iIndepFun (Z := ![X, Y, W]) (measurable_vecXYW hX hY hW) hind hG hlawW hY1

/-- **The Gaussian comparison sum has a Gaussian law with coordinate variances
`n⁻¹ ∑ᵢ E Xᵢⱼ²`** (so that [CCK17]'s (M.1) gives the variance lower bound of Nazarov's
inequality). -/
lemma hasGaussianLaw_normSum_and_variance
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) :
    HasGaussianLaw (normSum Y) P ∧
    ∀ j, Var[fun ω => normSum Y ω j; P] = (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P := by
  have hindY := iIndepFun_Y_of_vecXYW hind
  have hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  refine ⟨hasGaussianLaw_normalizedSum hindY hG, fun j => ?_⟩
  have := variance_normalizedSum_coord hindY hm j
  change Var[fun ω => ((√(n : ℝ))⁻¹ • ∑ i, Y i ω) j; P] = _
  rw [this]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    variance_coord_eq_of_moments (hm i) (hY1 i) (fun j => hYY i j j) j

/-- **The moment hypothesis `hL` from the third moments of `X` alone**: if
`n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` for all `j` (that is, `L ≥ Lₙ` of [CCK17], p. 2312), then
`n⁻¹ ∑ᵢ (E|Xᵢⱼ|³ + E|Yᵢⱼ|³ + E|Wᵢⱼ|³) ≤ (1 + 12√3) L`, using
`E|Wᵢⱼ|³ = E|Yᵢⱼ|³ ≤ 6√3 E|Xᵢⱼ|³` (`integral_abs_pow_three_le_mul_of_hasGaussianLaw`).
The constant `1 + 12√3` is the library's own. -/
lemma thirdMoment_le_of_gaussCopy (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hW : ∀ i, Measurable (W i))
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L) (j : Fin p) :
    (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
      + ∫ ω, |W i ω j| ^ 3 ∂P) ≤ (1 + 12 * √3) * L := by
  have hm : ∀ i j, MemLp (fun ω => Y i ω j) 2 P := fun i j =>
    ((hG i).map_fun (ContinuousLinearMap.proj j)).memLp_two
  have hYi : ∀ i, ∫ ω, |Y i ω j| ^ 3 ∂P ≤ 6 * √3 * ∫ ω, |X i ω j| ^ 3 ∂P := fun i =>
    integral_abs_pow_three_le_mul_of_hasGaussianLaw
      ((hG i).map_fun (ContinuousLinearMap.proj j)) ((measurable_pi_apply j).comp (hY i))
      (hY1 i j) (integrable_abs_coord_pow_three (hX i) (hX3 i) j)
      (variance_coord_eq_of_moments (hm i) (hY1 i) (fun j => hYY i j j) j).le
  have hWi : ∀ i, ∫ ω, |W i ω j| ^ 3 ∂P = ∫ ω, |Y i ω j| ^ 3 ∂P := fun i =>
    integral_comp_eq_of_map_eq (g := fun x => |x j| ^ 3) (hW i) (hY i) (hlawW i) (by fun_prop)
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc (n : ℝ)⁻¹ * ∑ i, (∫ ω, |X i ω j| ^ 3 ∂P + ∫ ω, |Y i ω j| ^ 3 ∂P
        + ∫ ω, |W i ω j| ^ 3 ∂P)
      ≤ (n : ℝ)⁻¹ * ∑ i, (1 + 12 * √3) * ∫ ω, |X i ω j| ^ 3 ∂P := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hn
        rw [hWi]; linarith [hYi i]
    _ = (1 + 12 * √3) * ((n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 + 12 * √3) * L := mul_le_mul_of_nonneg_left (hL j) (by positivity)

omit [IsProbabilityMeasure P] in
lemma tailMoment_eq_of_map_eq (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hlawW : ∀ i, P.map (W i) = P.map (Y i)) (T : ℝ) : tailMoment P W T = tailMoment P Y T := by
  unfold tailMoment
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ U : Ω → Fin p → ℝ, Measurable U →
      ∫ ω in {ω | T < ‖U ω‖}, ‖U ω‖ ^ 3 ∂P
        = ∫ ω, ({x : Fin p → ℝ | T < ‖x‖}.indicator (fun x => ‖x‖ ^ 3)) (U ω) ∂P := by
    intro U hU
    rw [← integral_indicator (measurableSet_lt measurable_const hU.norm)]
    rfl
  rw [key _ (hW i), key _ (hY i)]
  exact integral_comp_eq_of_map_eq (hW i) (hY i) (hlawW i)
    ((measurable_norm.pow_const 3).indicator (measurableSet_lt measurable_const measurable_norm))

omit [IsProbabilityMeasure P] in
/-- With `Wᵢ =ᵈ Yᵢ`, `tailSum P X Y W = tailSum P X Y Y`, which is `M_{n,X} + 2 M_{n,Y}` in
the notation of [CCK17], (5), p. 2312. -/
lemma tailSum_eq_of_map_eq [NeZero p] (hY : ∀ i, Measurable (Y i))
    (hW : ∀ i, Measurable (W i)) (hlawW : ∀ i, P.map (W i) = P.map (Y i)) (φ : ℝ) :
    tailSum P X Y W φ = tailSum P X Y Y φ := by
  unfold tailSum
  rw [tailMoment_eq_of_map_eq hY hW hlawW]

end GaussianCopy

/-! ### Theorem 2.1 of [CCK17] for Gaussian copies, in terms of `Lₙ` of `X` -/

section GaussianCopyRate

variable {p n : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y W : Fin n → Ω → Fin p → ℝ}

lemma one_le_log_two_mul (hp : 1 ≤ Real.log p) : 1 ≤ Real.log (2 * p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [Real.log_mul (by norm_num) hp0.ne']
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- **(M.1) forces `n ≥ 1` and `L > 0`**: if `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0` and
`n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` for all `j` (with `p ≥ 1`), then `n > 0` and `L > 0` (if `L ≤ 0`, all
`E|Xᵢⱼ|³` vanish and Lyapunov's inequality gives `E Xᵢⱼ² ≤ b/2`). -/
lemma pos_of_moment_bounds (hX : ∀ i, Measurable (X i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L) : 0 < n ∧ 0 < L := by
  set j0 : Fin p := ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have := hM1 j0
      simp at this
      linarith
    · exact h
  refine ⟨hn, ?_⟩
  by_contra hL0
  push Not at hL0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsum : ∑ i, ∫ ω, |X i ω j0| ^ 3 ∂P ≤ 0 := by
    have := hL j0
    rw [inv_mul_le_iff₀ hn'] at this
    nlinarith
  set t := √(b / 2)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = b / 2 := Real.sq_sqrt (by positivity)
  have hi : ∀ i, ∫ ω, X i ω j0 ^ 2 ∂P ≤ b / 2 := fun i => by
    rw [← ht2]
    refine integral_sq_le_of_abs_pow_three (integrable_abs_coord_pow_three (hX i) (hX3 i) j0)
      ht ?_
    have hle := Finset.single_le_sum (f := fun i => ∫ ω, |X i ω j0| ^ 3 ∂P)
      (fun i _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ i)
    have : 0 < t ^ 3 := by positivity
    linarith
  have h1 := hM1 j0
  have h2 : (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j0 ^ 2 ∂P ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, b / 2 :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have e : (n : ℝ)⁻¹ * (n * (b / 2)) = b / 2 := by field_simp
  linarith

/-- **[CCK17], Theorem 2.1, p. 2313, for Gaussian copies** (closed rectangles with finite
endpoints, through `ϱₙ'`). Let `X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` be independent random vectors
in `ℝᵖ` (the family `![X, Y, W] a i`, `(a, i) ∈ Fin 3 × Fin n`, is independent), with `Xᵢ`
centered, `E‖Xᵢ‖³ < ∞`, `Yᵢ` centered Gaussian with `E Yᵢⱼ Yᵢₖ = E Xᵢⱼ Xᵢₖ`, and `Wᵢ =ᵈ Yᵢ`.
Assume (M.1), `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, and `n⁻¹ ∑ᵢ E|Xᵢⱼ|³ ≤ L` for all `j` (`L ≥ Lₙ`), and
`log p ≥ 1`. With `A = (√2 + 2)/√b`, `K' = 8 keyConst A`, `L' = (1 + 12√3) L` and
`φₙ = K'⁻¹ (L'² log⁴ p / n)^{-1/6}`,
`ϱₙ' ≤ 5 K'² ((L'² log⁷ p / n)^{1/6} + (M_{n,X}(φₙ) + 2 M_{n,Y}(φₙ)) / L')`,
where `tailSum P X Y Y φ = M_{n,X}(φ) + 2 M_{n,Y}(φ)` ([CCK17], (5)). Up to the constants (the
library's own; [CCK17]'s depend on `b` only), this is [CCK17], (6)–(7) with `L̄ₙ = L'` and `Mₙ`
replaced by `M_{n,X} + 2 M_{n,Y} ≤ 2 Mₙ`. `n ≥ 1` and `L > 0` are not assumed: they follow
from (M.1) (`pos_of_moment_bounds`). Every hypothesis of `rhoRect_le_rate` other than the
moment conditions on `X` is discharged: `gaussCopy_hypotheses`, Nazarov's inequality
(`hacRect_of_hasGaussianLaw`), and `thirdMoment_le_of_gaussCopy`. -/
theorem rhoRect_le_rate_gaussCopy (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    (hp : 1 ≤ Real.log p) :
    rhoRect P X Y ≤ 5 * (8 * keyConst ((√2 + 2) / √b)) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y Y (8 * keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L)) := by
  obtain ⟨hn, hL0⟩ := pos_of_moment_bounds hX hX3 hb hM1 hL
  obtain ⟨hind3, hY3, hW3, hW1, hXY, hXW, hYW, hWW, hlaw⟩ :=
    gaussCopy_hypotheses hX hY hW hind hG hlawW hX1 hY1 hYY
  obtain ⟨hSG, hSvar⟩ := hasGaussianLaw_normSum_and_variance hind hG hY1 hYY
  have hvar : ∀ j, b ≤ Var[fun ω => normSum Y ω j; P] := fun j => by rw [hSvar]; exact hM1 j
  have h := rhoRect_le_rate hn hX hY hW hind3 hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW hlaw
    (fun a c t ht => hacRect_of_hasGaussianLaw hSG hb hvar (one_le_log_two_mul hp) a c ht)
    (by positivity) (thirdMoment_le_of_gaussCopy hX hY hW hG hlawW hX3 hY1 hYY hL) hp
  rwa [tailSum_eq_of_map_eq hY hW hlawW] at h

/-- **[CCK17], Theorem 2.1, p. 2313, for Gaussian copies, on rectangles**: under the
hypotheses of `rhoRect_le_rate_gaussCopy`, for all `a, c ∈ ℝᵖ`,
`|P(a ≤ S^X ≤ c) − P(a ≤ S^Y ≤ c)|` is at most the bound of `rhoRect_le_rate_gaussCopy`. For
endpoints in `[−∞, ∞]` see `HighDimRectExtended.abs_rect_sub_le_rate_gaussCopy_extRect`. -/
theorem abs_rect_sub_le_rate_gaussCopy (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    (hp : 1 ≤ Real.log p) (a c : Fin p → ℝ) :
    |P.real {ω | ∀ j, a j ≤ normSum X ω j ∧ normSum X ω j ≤ c j}
      - P.real {ω | ∀ j, a j ≤ normSum Y ω j ∧ normSum Y ω j ≤ c j}|
      ≤ 5 * (8 * keyConst ((√2 + 2) / √b)) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y Y (8 * keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L)) := by
  have h := abs_sub_le_rhoRect (P := P) X Y a c (v := 1) ⟨zero_le_one, le_rfl⟩
  simp only [Real.sqrt_one, one_smul, sub_self, Real.sqrt_zero, zero_smul, add_zero] at h
  exact h.trans (rhoRect_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY hb hM1
    hL hp)

/-- **[CCK17], Theorem 2.1, for Gaussian copies, for `ϱₙ`** (orthants `{w ≤ y}` and the
interpolated family): as `rhoRect_le_rate_gaussCopy` with `K = keyConst ((√2 + 2)/√b)` in
place of `K' = 8K` (via `rhoInterp_le_rate` and `hac_of_hasGaussianLaw`). -/
theorem rhoInterp_le_rate_gaussCopy (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX3 : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P)
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {L : ℝ} (hL : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ L)
    (hp : 1 ≤ Real.log p) :
    rhoInterp P X Y ≤ 5 * keyConst ((√2 + 2) / √b) ^ 2
      * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum P X Y Y (keyConst ((√2 + 2) / √b)
            * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / ((1 + 12 * √3) * L)) := by
  obtain ⟨hn, hL0⟩ := pos_of_moment_bounds hX hX3 hb hM1 hL
  obtain ⟨hind3, hY3, hW3, hW1, hXY, hXW, hYW, hWW, hlaw⟩ :=
    gaussCopy_hypotheses hX hY hW hind hG hlawW hX1 hY1 hYY
  obtain ⟨hSG, hSvar⟩ := hasGaussianLaw_normSum_and_variance hind hG hY1 hYY
  have hvar : ∀ j, b ≤ Var[fun ω => normSum Y ω j; P] := fun j => by rw [hSvar]; exact hM1 j
  have h := rhoInterp_le_rate hn hX hY hW hind3 hX3 hY3 hW3 hX1 hY1 hW1 hXY hXW hYW hYY hWW
    hlaw (fun y t ht => hac_of_hasGaussianLaw hSG hb hvar hp y ht)
    (by positivity) (thirdMoment_le_of_gaussCopy hX hY hW hG hlawW hX3 hY1 hYY hL) hp
  rwa [tailSum_eq_of_map_eq hY hW hlawW] at h

end GaussianCopyRate

/-! ### Non-vacuity: Rademacher `X` with Gaussian copies `Y`, `W` -/

section Example

/-- The law of the vectors in block `a`: i.i.d. Rademacher coordinates for `a = 0`, a standard
Gaussian vector for `a = 1, 2`. -/
noncomputable def radGaussCopyLaw (p : ℕ) (a : Fin 3) : Measure (Fin p → ℝ) :=
  if a = 0 then Measure.pi fun _ : Fin p => rademacherReal else gaussPi (Fin p)

instance (p : ℕ) (a : Fin 3) : IsProbabilityMeasure (radGaussCopyLaw p a) := by
  unfold radGaussCopyLaw; split_ifs <;> infer_instance

/-- The product law of the `3n` independent vectors `(Xᵢ)`, `(Yᵢ)`, `(Wᵢ)` on
`Fin 3 × Fin n → ℝᵖ`. -/
noncomputable def radGaussCopyMeasure (n p : ℕ) : Measure (Fin 3 × Fin n → Fin p → ℝ) :=
  Measure.pi fun k => radGaussCopyLaw p k.1

instance (n p : ℕ) : IsProbabilityMeasure (radGaussCopyMeasure n p) := by
  unfold radGaussCopyMeasure; infer_instance

/-- The `i`-th vector of block `a` (`a = 0`: `Xᵢ`; `a = 1`: `Yᵢ`; `a = 2`: `Wᵢ`). -/
def radGaussCopyVec (n p : ℕ) (a : Fin 3) (i : Fin n) (ω : Fin 3 × Fin n → Fin p → ℝ) :
    Fin p → ℝ :=
  ω (a, i)

lemma measurePreserving_radGaussCopyVec (n p : ℕ) (a : Fin 3) (i : Fin n) :
    MeasurePreserving (radGaussCopyVec n p a i) (radGaussCopyMeasure n p)
      (radGaussCopyLaw p a) :=
  measurePreserving_eval (fun k : Fin 3 × Fin n => radGaussCopyLaw p k.1) (a, i)

lemma radGaussCopyLaw_zero (p : ℕ) :
    radGaussCopyLaw p 0 = Measure.pi fun _ : Fin p => rademacherReal := by
  simp [radGaussCopyLaw]

lemma radGaussCopyLaw_one (p : ℕ) : radGaussCopyLaw p 1 = gaussPi (Fin p) := by
  simp [radGaussCopyLaw]

lemma radGaussCopyLaw_two (p : ℕ) : radGaussCopyLaw p 2 = gaussPi (Fin p) := by
  simp [radGaussCopyLaw]

lemma integral_abs_coord_pow_three_rademacher {p : ℕ} (j : Fin p) :
    ∫ x, |x j| ^ 3 ∂(Measure.pi fun _ : Fin p => rademacherReal) = 1 := by
  rw [integral_comp_eval (μ := fun _ : Fin p => rademacherReal) (f := fun t : ℝ => |t| ^ 3)
    (i := j) (by fun_prop), integral_rademacherReal]
  norm_num

/-- **Non-vacuity of `rhoRect_le_rate_gaussCopy`.** Under `radGaussCopyMeasure n p`, the
vectors `Xᵢ` with i.i.d. Rademacher coordinates and the standard Gaussian vectors `Yᵢ`, `Wᵢ`
satisfy the hypotheses of `rhoRect_le_rate_gaussCopy` with `b = L = 1`, for `n ≥ 1`. Not
contained in the conjunction: `0 < b` (here `b = 1`), `[NeZero p]` and `1 ≤ log p` (that is,
`p ≥ 3`); `radGaussCopy_rect_rate` supplies `0 < 1` and assumes the other two. -/
theorem radGaussCopy_hypotheses (n p : ℕ) (hn : 0 < n) :
    let P := radGaussCopyMeasure n p
    let X := radGaussCopyVec n p 0
    let Y := radGaussCopyVec n p 1
    let W := radGaussCopyVec n p 2
    (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧ (∀ i, Measurable (W i)) ∧
    iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P ∧
    (∀ i, HasGaussianLaw (Y i) P) ∧ (∀ i, P.map (W i) = P.map (Y i)) ∧
    (∀ i, Integrable (fun ω => ‖X i ω‖ ^ 3) P) ∧
    (∀ i j, ∫ ω, X i ω j ∂P = 0) ∧ (∀ i j, ∫ ω, Y i ω j ∂P = 0) ∧
    (∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P) ∧
    (∀ j, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P) ∧
    (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ 1) := by
  intro P X Y W
  have mp := measurePreserving_radGaussCopyVec n p
  have hint : ∀ a i {g : (Fin p → ℝ) → ℝ}, Continuous g →
      ∫ ω, g (radGaussCopyVec n p a i ω) ∂P = ∫ x, g x ∂(radGaussCopyLaw p a) := by
    intro a i g hg
    rw [← (mp a i).map_eq, integral_map (mp a i).measurable.aemeasurable
      hg.aestronglyMeasurable]
  have rmean : ∫ t, t ∂rademacherReal = 0 := by rw [integral_rademacherReal]; ring
  have rvar : ∫ t, t ^ 2 ∂rademacherReal = 1 := by rw [integral_rademacherReal]; ring
  have hX2 : ∀ i j, ∫ ω, X i ω j ^ 2 ∂P = 1 := fun i j => by
    rw [hint 0 i (g := fun x => x j ^ 2) (by fun_prop), radGaussCopyLaw_zero]
    have := integral_coord_mul_pi (p := p) rademacherReal rmean rvar j j
    simpa [sq] using this
  have hX3abs : ∀ i j, ∫ ω, |X i ω j| ^ 3 ∂P = 1 := fun i j => by
    rw [hint 0 i (g := fun x => |x j| ^ 3) (by fun_prop), radGaussCopyLaw_zero]
    exact integral_abs_coord_pow_three_rademacher j
  have hsum : (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne']
  refine ⟨fun i => (mp 0 i).measurable, fun i => (mp 1 i).measurable,
    fun i => (mp 2 i).measurable, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_,
    fun i j => ?_, fun i j k => ?_, fun j => ?_, fun j => ?_⟩
  · have e : (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2)
        = fun k (ω : Fin 3 × Fin n → Fin p → ℝ) => id (ω k) := by
      funext k ω
      obtain ⟨a, i⟩ := k
      fin_cases a <;> rfl
    rw [e]
    exact iIndepFun_pi (μ := fun k : Fin 3 × Fin n => radGaussCopyLaw p k.1)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  · refine ⟨(mp 1 i).measurable.aemeasurable, ?_⟩
    rw [(mp 1 i).map_eq, radGaussCopyLaw_one]
    exact isGaussian_gaussPi
  · rw [(mp 2 i).map_eq, (mp 1 i).map_eq, radGaussCopyLaw_one, radGaussCopyLaw_two]
  · have := (mp 0 i).integrable_comp_of_integrable (g := fun x : Fin p → ℝ => ‖x‖ ^ 3)
      (by rw [radGaussCopyLaw_zero]
          exact integrable_norm_pow_three_pi rademacherReal (integrable_rademacherReal _))
    exact this
  · rw [hint 0 i (g := fun x => x j) (by fun_prop), radGaussCopyLaw_zero,
      integral_coord_pi _ rmean]
  · rw [hint 1 i (g := fun x => x j) (by fun_prop), radGaussCopyLaw_one,
      integral_coord_pi _ integral_id_gaussianReal]
  · rw [hint 1 i (g := fun x => x j * x k) (by fun_prop),
      hint 0 i (g := fun x => x j * x k) (by fun_prop), radGaussCopyLaw_one,
      radGaussCopyLaw_zero, integral_coord_mul_pi _ rmean rvar,
      integral_coord_mul_pi _ integral_id_gaussianReal integral_sq_gaussianReal_std]
  · simp only [hX2]; rw [hsum]
  · simp only [hX3abs]; rw [hsum]

/-- **Non-vacuity of the Gaussian-copy form of [CCK17], Theorem 2.1.** For Rademacher `Xᵢ`
against standard Gaussian `Yᵢ`, `Wᵢ` (all `3n` vectors independent), `n ≥ 1` and `log p ≥ 1`,
every hypothesis of `abs_rect_sub_le_rate_gaussCopy` is discharged (`b = L = 1`). -/
theorem radGaussCopy_rect_rate (n p : ℕ) [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (a c : Fin p → ℝ) :
    |(radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 0) ω j
          ∧ normSum (radGaussCopyVec n p 0) ω j ≤ c j}
      - (radGaussCopyMeasure n p).real
        {ω | ∀ j, a j ≤ normSum (radGaussCopyVec n p 1) ω j
          ∧ normSum (radGaussCopyVec n p 1) ω j ≤ c j}|
      ≤ 5 * (8 * keyConst (√2 + 2)) ^ 2
      * (((1 + 12 * √3) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
        + tailSum (radGaussCopyMeasure n p) (radGaussCopyVec n p 0) (radGaussCopyVec n p 1)
            (radGaussCopyVec n p 1) (8 * keyConst (√2 + 2)
            * ((1 + 12 * √3) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
          / (1 + 12 * √3)) := by
  obtain ⟨hX, hY, hW, hind, hG, hlawW, hX3, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  have h := abs_rect_sub_le_rate_gaussCopy hX hY hW hind hG hlawW hX3 hX1 hY1 hYY one_pos hM1
    hL hp a c
  simp only [Real.sqrt_one, div_one, mul_one] at h
  exact h

/-- Rademacher coordinates are bounded by `1` almost surely. -/
lemma ae_norm_le_one_rademacher_pi {p : ℕ} :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin p => rademacherReal), ‖x‖ ≤ 1 := by
  have hs : MeasurableSet {t : ℝ | 1 < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h0 : rademacherReal {t : ℝ | 1 < |t|} = 0 := by
    rw [rademacherReal, _root_.smul_apply, _root_.add_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ hs]
    simp
  have h1 : ∀ᵐ t ∂rademacherReal, |t| ≤ 1 := by
    rw [ae_iff]
    simpa only [not_le] using h0
  have hj : ∀ j : Fin p, ∀ᵐ x ∂(Measure.pi fun _ : Fin p => rademacherReal), |x j| ≤ 1 :=
    fun j => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin p => rademacherReal) (i := j)).eventually
      (p := fun t : ℝ => |t| ≤ 1) h1
  filter_upwards [ae_all_iff.2 hj] with x hx
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    rw [Real.norm_eq_abs]; exact hx j

/-- The tail functional of the Rademacher vectors vanishes at thresholds `T ≥ 1`
(`‖Xᵢ‖ ≤ 1` a.s.); in `radGaussCopy_rect_rate` the threshold is
`√n / (4 φₙ log p)`, so for large `n` only the Gaussian term `2 M_{n,Y}` remains. -/
lemma tailMoment_radGaussCopyVec_zero (n p : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    tailMoment (radGaussCopyMeasure n p) (radGaussCopyVec n p 0) T = 0 := by
  unfold tailMoment
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  refine setIntegral_measure_zero _ ?_
  have h : ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 :=
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h] with ω hω
  simp only [not_lt]
  linarith

end Example

end HighDimCLTRateApplications
end EmpiricalProcess
