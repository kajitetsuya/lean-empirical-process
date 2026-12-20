/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LeastSquaresSubGaussian
import EmpiricalProcess.Bracketing.SmoothFunctions
import EmpiricalProcess.Donsker.UniformEntropyDonsker
import EmpiricalProcess.Literature.ConvexRegressionChaining

/-!
# Least squares over smooth functions with sub-Gaussian errors (Example 3.4.18)

van der Vaart and Wellner (2023), §3.4.6 "Least-Squares Regression with Fixed Design"
(pp. 445–449), Example 3.4.18 (p. 448), the sub-Gaussian half: if the regression functions are
known to lie in a Hölder ball `C^α_1(K)` over a compact convex `K ⊂ ℝ^d`, then for errors with
sub-Gaussian tails the unsieved least-squares estimator converges in `L₂(ℙₙ)` at rate at least
`n^{−α/(2α+d)}`. The route is the one of p. 446: the multiplier process is sub-Gaussian, so
Corollary 2.2.9 gives the modulus `φₙ(δ) = ∫₀^δ √(log N(ε, Θ, L₂(ℙₙ))) dε` in Theorem 3.4.1
(`boundedOuterProb_leastSquares_subGaussian`); by Theorem 2.7.1 the entropy is
`log N(ε, C^α, ‖·‖_∞) ≲ ε^{−d/α}`, and `‖·‖_{ℙₙ,2} ≤ ‖·‖_∞`.

## Main declarations

* `coveringIntegral_psiExp_two_le_rpow`: if `D(ε, A) ≤ exp(K(1 + ε^{−V}))` for all `ε > 0` and
  `V < 2`, then `∫₀^δ ψ₂⁻¹(D(ε, A)) dε ≤ √(log 2 + K) δ + √K/(1 − V/2) δ^{1−V/2}`.
* `boundedOuterProb_leastSquares_subGaussian_rpow`: **polynomial entropy gives the rate
  `n^{−1/(2+V)}`**: under the sub-Gaussian fixed-design model of p. 446, if the `L₂(ℙₙ)`
  packing numbers of `Sₙ ∪ {θ₀}` satisfy `D(ε) ≤ exp(K(1 + ε^{−V}))` eventually in `n`, with
  `0 ≤ V < 2`, then a near-minimizer of the sum of squares over `Sₙ` has
  `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−1/(2+V)})`.
* `packingNumber_ladVec_le_of_supNet`: a uniform `r`-net of a class on a set containing the
  design points bounds the `L₂(ℙₙ)` packing numbers at radius `2r`.
* `exists_packingNumber_ladVec_holderBall_le`: the `L₂(ℙₙ)` packing numbers of the Hölder ball
  satisfy `D(ε) ≤ exp(K(1 + ε^{−d/α}))` for all `ε > 0`, every design in the domain and every
  `n` (Theorem 2.7.1, `exists_supNet_holderBall_box`).
* `boundedOuterProb_leastSquares_holderBall`: **Example 3.4.18, sub-Gaussian errors**: for
  `θ₀` in the Hölder ball, `α > d/2` and a near-minimizer `θ̂ₙ` of the sum of squares over the
  Hölder ball, `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−α/(2α+d)})`.
* `boundedOuterProb_leastSquares_holderBall_of_isLSE`: the same for an exact least-squares
  estimator over the Hölder ball (the book's "unsieved least-squares estimator").
* `leastSquares_holderBall_nonvacuous`: an instance with `d = 1`, `α = 2`, a grid design,
  i.i.d. standard Gaussian errors and a data-dependent estimator in the Hölder ball.

## Deviations from the book

* The class is the library's Hölder ball `holderBall U m α M L` of Theorem 2.7.1
  (`Bracketing/SmoothFunctions.lean`): `U` an open convex subset of a box `c + [−R, R]^d`,
  `m < α` a natural number (`m = α̲` is the book's class), derivatives of order `≤ m` bounded by
  `M` and those of order `m` Hölder of order `α − m` with constant `L`, sup norm on `ℝ^d`. The
  book's `C^α_1(K)` over a compact convex `K` (sum of the two bounds at most `1`, Euclidean
  norm) is replaced by this open-domain form, with the design points in `U`; `d ≥ 1`. Design
  points on the boundary of `K` (e.g. the endpoint `1` of an `i/n` design on `[0, 1]`) are
  excluded, since `holderBall` constrains functions only on `U`.
* The book does not state `α > d/2` in the example; it is needed for the entropy integral
  `∫₀ ε^{−d/(2α)} dε` to converge, and is the condition `m > 1/2` (with `m = α/d`) on the
  preceding page.
* "Sub-Gaussian" errors are independent and measurable with a common moment generating function
  bound `E e^{λ eᵢ} ≤ e^{σ² λ²/2}` (as in `boundedOuterProb_leastSquares_subGaussian`).
* The least-squares estimator may be a near-minimizer: the hypothesis is that the excess of its
  sum of squares over that of `θ₀`, divided by `n δₙ²`, is `O*_P(1)`; for an exact
  least-squares estimator over the class (`…_of_isLSE`) the excess is `≤ 0`. Existence of an
  exact minimizer over the Hölder ball is not proved.
* The entropy bound of Theorem 2.7.1 is used in the form `log D(ε) ≤ K(1 + ε^{−d/α})`, which
  absorbs the `log(1/ε)` term of the counting argument (`d ≥ 1`).

## Not formalized

* The half of Example 3.4.18 under finite `2q`-th moments of the errors (rate
  `n^{−αp/((4p−2)α+d)}`), which goes through the uniform-entropy route of p. 447.
* Existence of an exact least-squares estimator over the Hölder ball.
-/

namespace EmpiricalProcess.SievedMEstimators

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
open MEstimators (BoundedOuterProb)
open ConvexRegression
open LeastAbsoluteDeviation (ladVec ladVec_apply dist_ladVec)

variable {𝒳 : Type*} {n : ℕ}

/-! ### The covering integral under polynomial entropy -/

/-- `ψ₂⁻¹(e^{K(1 + ε^{−V})}) ≤ √(log 2 + K) + √K ε^{−V/2}`. -/
theorem youngInv_psiExp_two_exp_le {K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    youngInv (psiExp 2) (ENNReal.ofReal (Real.exp (K * (1 + ε ^ (-V))))) ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2 + K) + Real.sqrt K * ε ^ (-(V / 2))) := by
  rw [youngInv_psiExp one_le_two ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set E := Real.exp (K * (1 + ε ^ (-V))) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (1 + E) ≤ (Real.log 2 + K) + K * ε ^ (-V) := by
    have h1 : 1 + E ≤ 2 * E := by linarith
    calc Real.log (1 + E) ≤ Real.log (2 * E) := Real.log_le_log (by linarith) h1
      _ = Real.log 2 + K * (1 + ε ^ (-V)) := by
          rw [Real.log_mul (by norm_num) (by positivity), hE, Real.log_exp]
      _ = _ := by ring
  rw [← Real.sqrt_eq_rpow]
  calc Real.sqrt (Real.log (1 + E)) ≤ Real.sqrt ((Real.log 2 + K) + K * ε ^ (-V)) :=
        Real.sqrt_le_sqrt hlog
    _ ≤ Real.sqrt (Real.log 2 + K) + Real.sqrt (K * ε ^ (-V)) :=
        sqrt_add_le_add_sqrt (by linarith) (mul_nonneg hK (Real.rpow_nonneg hε.le _))
    _ = _ := by
        rw [Real.sqrt_mul hK, Real.sqrt_eq_rpow (ε ^ (-V)), ← Real.rpow_mul hε.le]
        ring_nf

/-- **The covering integral under polynomial entropy** (the computation behind
Example 3.4.18): if `D(ε, A) ≤ exp(K(1 + ε^{−V}))` for every `ε > 0`, with `K ≥ 0` and `V < 2`,
then `∫₀^θ ψ₂⁻¹(D(ε, A)) dε ≤ √(log 2 + K) θ + √K/(1 − V/2) θ^{1−V/2}`. -/
theorem coveringIntegral_psiExp_two_le_rpow {T : Type*} [PseudoEMetricSpace T] {A : Set T}
    {K V : ℝ} (hK : 0 ≤ K) (hV : V < 2)
    (hD : ∀ ε : ℝ, 0 < ε → (Metric.packingNumber ε.toNNReal A : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (K * (1 + ε ^ (-V)))))
    (θ : ℝ≥0) :
    coveringIntegral (psiExp 2) A θ ≤
      ENNReal.ofReal (Real.sqrt (Real.log 2 + K) * θ +
        Real.sqrt K / (1 - V / 2) * (θ : ℝ) ^ (1 - V / 2)) := by
  set a := Real.sqrt (Real.log 2 + K)
  set b := Real.sqrt K
  have hs : V / 2 < 1 := by linarith
  have hpt : ∀ ε ∈ Ioc (0 : ℝ) θ, youngInv (psiExp 2) (Metric.packingNumber ε.toNNReal A) ≤
      ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(V / 2))) := by
    intro ε hε
    refine (youngInv_mono _ (hD ε hε.1)).trans ?_
    refine (youngInv_psiExp_two_exp_le hK hε.1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε.1.le _)),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hq : 0 ≤ (θ : ℝ) ^ (1 - V / 2) / (1 - V / 2) :=
    div_nonneg (Real.rpow_nonneg θ.coe_nonneg _) (by linarith)
  calc coveringIntegral (psiExp 2) A θ
      ≤ ∫⁻ ε in Ioc (0 : ℝ) θ,
          ENNReal.ofReal a + ENNReal.ofReal b * ENNReal.ofReal (ε ^ (-(V / 2))) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal a * ENNReal.ofReal θ +
          ENNReal.ofReal b * ENNReal.ofReal ((θ : ℝ) ^ (1 - V / 2) / (1 - V / 2)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg hs θ.coe_nonneg]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hq)]
        congr 1
        ring

/-! ### The rate under polynomial entropy -/

/-- The rate identity `√n δₙ² = δₙ^{1−V/2}` for `δₙ = n^{−1/(2+V)}`. -/
private theorem sqrt_mul_rpow_rate_sq {V : ℝ} (hV : 0 ≤ V) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * ((n : ℝ) ^ (-(1 / (2 + V)))) ^ 2 =
      ((n : ℝ) ^ (-(1 / (2 + V)))) ^ (1 - V / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2V : 2 + V ≠ 0 := by linarith
  rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le,
    ← Real.rpow_add hn0]
  congr 1
  field_simp
  ring

/-- **Fixed-design least squares under sub-Gaussian errors and polynomial entropy** (§3.4.6,
p. 446, the computation of Example 3.4.18, p. 448): in the model of
`boundedOuterProb_leastSquares_subGaussian`, if the `L₂(ℙₙ)` packing numbers of `Sₙ ∪ {θ₀}`
(those of its image under `ladVec`, by `dist_ladVec`) satisfy `D(ε) ≤ exp(K(1 + ε^{−V}))` for
every `ε > 0`, eventually in `n`, with `K ≥ 0` and `0 ≤ V < 2`, then for `δₙ = n^{−1/(2+V)}`,
`θₙ ∈ Sₙ` with `‖θₙ − θ₀‖ₙ ≤ δₙ` and `θ̂ₙ ∈ Sₙ` whose sum of squares exceeds that of `θₙ` by
`O*_P(n δₙ²)`, `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−1/(2+V)})`.

The modulus is `φₙ(δ) = √(log 2 + K) δ + √K/(1 − V/2) δ^{1−V/2}`
(`coveringIntegral_psiExp_two_le_rpow`); `φₙ(tδ) ≤ t φₙ(δ)` for `t > 1`, and
`φₙ(δₙ) ≲ δₙ^{1−V/2} = √n δₙ²`. -/
theorem boundedOuterProb_leastSquares_subGaussian_rpow {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x : ∀ n, Fin n → 𝒳) (e : ∀ n, Ω n → Fin n → ℝ)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    (hm : ∀ n i, Measurable fun ω => e n ω i) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) (σ ^ 2) (μ n)) (θ0 : 𝒳 → ℝ)
    (S : ℕ → Set (𝒳 → ℝ)) (θ1 : ℕ → 𝒳 → ℝ) (θh : ∀ n, Ω n → 𝒳 → ℝ)
    (hθh : ∀ n ω, θh n ω ∈ S n) {K V : ℝ} (hK : 0 ≤ K) (hV0 : 0 ≤ V) (hV : V < 2)
    (hent : ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε →
      (Metric.packingNumber ε.toNNReal (ladVec (x n) θ0 '' insert θ0 (S n)) : ℝ≥0∞) ≤
        ENNReal.ofReal (Real.exp (K * (1 + ε ^ (-V)))))
    (h1 : ∀ᶠ n in atTop, θ1 n ∈ S n)
    (hdisc : ∀ᶠ n in atTop, empNorm (x n) (θ1 n) θ0 ≤ (n : ℝ) ^ (-(1 / (2 + V))))
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        sumSq (x n) (response (x n) θ0 (e n ω)) (θ1 n)) / ((n : ℝ) ^ (-(1 / (2 + V)))) ^ 2)) :
    BoundedOuterProb μ fun n ω => empNorm (x n) (θh n ω) θ0 / (n : ℝ) ^ (-(1 / (2 + V))) := by
  set a := Real.sqrt (Real.log 2 + K) with ha_def
  set b := Real.sqrt K / (1 - V / 2) with hb_def
  set s := 1 - V / 2 with hs_def
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hs1 : s ≤ 1 := by linarith
  refine boundedOuterProb_leastSquares_subGaussian μ x e hind hm hσ hsub θ0 S θ1 θh hθh
    (fun n => (n : ℝ) ^ (-(1 / (2 + V)))) (fun _ δ' => a * δ' + b * δ' ^ s)
    (α := 1) (C := a + b) (by norm_num) (by positivity) h1 ?_ hdisc ?_ ?_ ?_ hnear
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  · filter_upwards [hent] with n hn δ' hδ'
    have hδ'0 : 0 ≤ δ' :=
      (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hδ'.le
    refine (coveringIntegral_mono_set (image_mono (by exact fun θ hθ => hθ.1)) _).trans
      ((coveringIntegral_psiExp_two_le_rpow hK hV hn _).trans (le_of_eq ?_))
    rw [Real.coe_toNNReal _ hδ'0]
  · filter_upwards [eventually_ge_atTop 1] with n hn t ht
    have hδ0 : 0 ≤ (n : ℝ) ^ (-(1 / (2 + V))) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have ht0 : 0 ≤ t := by linarith
    have hts : t ^ s ≤ t := by
      calc t ^ s ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le hs1
        _ = t := Real.rpow_one t
    simp only [Real.rpow_one]
    rw [Real.mul_rpow ht0 hδ0]
    have hds : 0 ≤ ((n : ℝ) ^ (-(1 / (2 + V)))) ^ s := Real.rpow_nonneg hδ0 _
    nlinarith [mul_le_mul_of_nonneg_right hts (mul_nonneg hb hds)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    set δn := (n : ℝ) ^ (-(1 / (2 + V))) with hδn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ0 : 0 < δn := Real.rpow_pos_of_pos hn0 _
    have hδ1 : δn ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
        (neg_nonpos.2 (by positivity))
    have hδs : δn ≤ δn ^ s := by
      calc δn = δn ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ δn ^ s := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hs1
    rw [mul_assoc, sqrt_mul_rpow_rate_sq hV0 hn]
    nlinarith

/-! ### From uniform nets to `L₂(ℙₙ)` packing numbers -/

/-- **Uniform nets bound empirical packing numbers**: if every member of `F` is within `r` of a
member of the finite set `T` uniformly on a set `U` containing the design points, then the
`L₂(ℙₙ)` packing numbers of `F` (those of its image under `ladVec`) at radius `2r` are at most
`#T` (`‖·‖_{ℙₙ,2} ≤ ‖·‖_∞`; packing at `2r` is at most covering at `r`). -/
theorem packingNumber_ladVec_le_of_supNet (x : Fin n → 𝒳) (θ0 : 𝒳 → ℝ) {F : Set (𝒳 → ℝ)}
    {U : Set 𝒳} (hx : ∀ i, x i ∈ U) {T : Finset (𝒳 → ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ f ∈ F, ∃ g ∈ T, ∀ y ∈ U, |f y - g y| ≤ r) :
    Metric.packingNumber (2 * r.toNNReal) (ladVec x θ0 '' F) ≤ T.card := by
  refine (Metric.packingNumber_two_mul_le_externalCoveringNumber _ _).trans ?_
  have hcov : Metric.IsCover r.toNNReal (ladVec x θ0 '' F)
      (ladVec x θ0 '' (T : Set (𝒳 → ℝ))) := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := hT f hf
    refine ⟨ladVec x θ0 g, mem_image_of_mem _ hg, ?_⟩
    change edist (ladVec x θ0 f) (ladVec x θ0 g) ≤ (r.toNNReal : ℝ≥0∞)
    rw [edist_dist, dist_ladVec]
    exact ENNReal.ofReal_le_ofReal (empNorm_le_of_forall_abs_le hr fun i => hfg _ (hx i))
  refine hcov.externalCoveringNumber_le_encard.trans ?_
  calc (ladVec x θ0 '' (T : Set (𝒳 → ℝ))).encard ≤ (T : Set (𝒳 → ℝ)).encard :=
        encard_image_le _ _
    _ = T.card := encard_coe_eq_coe_finsetCard T

/-! ### The entropy of the Hölder ball in `L₂(ℙₙ)` -/

/-- **The `L₂(ℙₙ)` entropy of the Hölder ball** (Theorem 2.7.1 with `‖·‖_{ℙₙ,2} ≤ ‖·‖_∞`): for
the Hölder ball `holderBall U m α M L` over an open convex subset `U` of a box
`c + [−R, R]^d`, `d ≥ 1`, `m < α`, there is a constant `K ≥ 0` such that for every `n`, every
design `x₁, …, xₙ ∈ U`, every `θ₀` and every `ε > 0`, the `L₂(ℙₙ)` packing numbers of the ball
satisfy `D(ε) ≤ exp(K(1 + ε^{−d/α}))`. -/
theorem exists_packingNumber_ladVec_holderBall_le {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U) {c : Fin d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hUR : ∀ y ∈ U, ∀ i, |y i - c i| ≤ R) {α M L : ℝ} (hα : (m : ℝ) < α)
    (hM : 0 ≤ M) (hL : 0 < L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (x : Fin n → Fin d → ℝ), (∀ i, x i ∈ U) →
      ∀ (θ0 : (Fin d → ℝ) → ℝ) (ε : ℝ), 0 < ε →
        (Metric.packingNumber ε.toNNReal (ladVec x θ0 '' holderBall U m α M L) : ℝ≥0∞) ≤
          ENNReal.ofReal (Real.exp (K * (1 + ε ^ (-((d : ℝ) / α))))) := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg m) hα
  have hd0 : d ≠ 0 := by omega
  set L' : ℝ := (d + 1) ^ m * L with hL'
  have hL'0 : 0 < L' := by positivity
  set r0 : ℝ := (2 + Real.exp d) * L' with hr0
  have hr00 : 0 < r0 := by positivity
  set N : ℕ := Fintype.card (Σ n : Fin (m + 1), Fin n → Fin d) with hN
  set B : ℝ := (((2 * ⌈2 ^ α + Real.exp (2 * d)⌉₊ + 1) ^ N : ℕ) : ℝ) with hB
  have hB1 : 1 ≤ B := by
    rw [hB]
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  set A1 : ℝ := 2 * M / L' + 2 with hA1
  have hA11 : 1 ≤ A1 := by
    have : 0 ≤ 2 * M / L' := by positivity
    linarith
  set V : ℝ := (d : ℝ) / α with hV
  set c2 : ℝ := N * α + Real.log B * (2 * R + 2) ^ d with hc2
  have hc20 : 0 ≤ c2 := by positivity
  set c1 : ℝ := N * Real.log A1 with hc1
  have hc10 : 0 ≤ c1 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hA11)
  have hrV : 0 ≤ (2 * r0) ^ V := Real.rpow_nonneg (by positivity) _
  refine ⟨c1 + c2 + c2 * (2 * r0) ^ V, by positivity, fun {n} x hx θ0 ε hε => ?_⟩
  -- the scale `u = max(1, (2r₀/ε)^{1/α})` and `δ = 1/u`
  set y : ℝ := (2 * r0 / ε) ^ α⁻¹ with hy
  have hy0 : 0 ≤ y := by positivity
  set u : ℝ := max 1 y with hu
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := by linarith
  set δ : ℝ := u⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hu0
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hu1
  obtain ⟨T, -, hcard, hnet⟩ := exists_supNet_holderBall_box hU hUc hR hUR hα hM hL hδ0 hδ1
    (subset_refl (holderBall U m α M L))
  have hδα : δ ^ α = (u ^ α)⁻¹ := Real.inv_rpow hu0.le α
  have huα1 : 1 ≤ u ^ α := Real.one_le_rpow hu1 hα0.le
  have huαpos : 0 < u ^ α := by linarith
  have hyα : y ^ α = 2 * r0 / ε := by
    rw [hy, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have huα : 2 * r0 / ε ≤ u ^ α := hyα ▸ Real.rpow_le_rpow hy0 (le_max_right _ _) hα0.le
  -- the radius of the net
  have hrad : 2 * (r0 * δ ^ α) ≤ ε := by
    have h2 : 2 * r0 ≤ u ^ α * ε := (div_le_iff₀ hε).1 huα
    rw [hδα, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ huαpos]
    linarith
  have hr : 0 ≤ r0 * δ ^ α := by positivity
  have hP : Metric.packingNumber ε.toNNReal (ladVec x θ0 '' holderBall U m α M L) ≤ T.card := by
    refine (packingNumber_anti ?_).trans
      (packingNumber_ladVec_le_of_supNet x θ0 hx hr hnet)
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hr,
      Real.coe_toNNReal _ hε.le]
    push_cast
    exact hrad
  -- the counting bound in entropy form
  set A : ℝ := 2 * M / (L' * δ ^ α) + 2 with hA
  have hA0 : 0 < A := by positivity
  have hAle : A ≤ A1 * u ^ α := by
    have : 2 * M / (L' * δ ^ α) = 2 * M / L' * u ^ α := by
      rw [hδα]; field_simp
    have hM' : 0 ≤ 2 * M / L' := by positivity
    rw [hA, this, hA1]
    linarith
  have hlogu : Real.log u ≤ u ^ d :=
    (Real.log_le_sub_one_of_pos hu0).trans (by linarith [le_self_pow₀ hu1 hd0])
  have hlogA : Real.log A ≤ Real.log A1 + α * u ^ d := by
    calc Real.log A ≤ Real.log (A1 * u ^ α) := Real.log_le_log hA0 hAle
      _ = Real.log A1 + α * Real.log u := by
          rw [Real.log_mul (by positivity) huαpos.ne', Real.log_rpow hu0]
      _ ≤ Real.log A1 + α * u ^ d := by gcongr
  set w : ℝ := (2 * R / δ + 2) ^ d with hw
  have hw0 : 0 ≤ w := by positivity
  have hwle : w ≤ (2 * R + 2) ^ d * u ^ d := by
    rw [hw, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [hδ, div_inv_eq_mul]
    linarith
  have hud : u ^ d ≤ 1 + (2 * r0) ^ V * ε ^ (-V) := by
    have hyd : y ^ d = (2 * r0) ^ V * ε ^ (-V) := by
      have he : α⁻¹ * (d : ℝ) = V := by rw [hV, inv_mul_eq_div]
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), he,
        Real.div_rpow (by positivity) hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]
    have hpos : 0 ≤ (2 * r0) ^ V * ε ^ (-V) := by positivity
    rcases le_total y 1 with h | h
    · rw [hu, max_eq_left h, one_pow]; linarith
    · rw [hu, max_eq_right h, hyd]; linarith
  have hlogP : Real.log (A ^ N * B ^ w) ≤ c1 + c2 * u ^ d := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hB0]
    have h1 : (N : ℝ) * Real.log A ≤ N * (Real.log A1 + α * u ^ d) :=
      mul_le_mul_of_nonneg_left hlogA (Nat.cast_nonneg _)
    have h2 : w * Real.log B ≤ (2 * R + 2) ^ d * u ^ d * Real.log B :=
      mul_le_mul_of_nonneg_right hwle hlogB
    calc (N : ℝ) * Real.log A + w * Real.log B
        ≤ N * (Real.log A1 + α * u ^ d) + (2 * R + 2) ^ d * u ^ d * Real.log B :=
          add_le_add h1 h2
      _ = c1 + c2 * u ^ d := by rw [hc1, hc2]; ring
  have hfinal : (T.card : ℝ) ≤ Real.exp ((c1 + c2 + c2 * (2 * r0) ^ V) * (1 + ε ^ (-V))) := by
    have hPpos : 0 < A ^ N * B ^ w := by positivity
    calc (T.card : ℝ) ≤ A ^ N * B ^ w := hcard
      _ = Real.exp (Real.log (A ^ N * B ^ w)) := (Real.exp_log hPpos).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (hlogP.trans ?_)
          have hεV : 0 ≤ ε ^ (-V) := Real.rpow_nonneg hε.le _
          have h3 : c2 * u ^ d ≤ c2 * (1 + (2 * r0) ^ V * ε ^ (-V)) :=
            mul_le_mul_of_nonneg_left hud hc20
          have h4 : 0 ≤ (c1 + c2) * ε ^ (-V) + c2 * (2 * r0) ^ V := by positivity
          linarith
  calc (Metric.packingNumber ε.toNNReal (ladVec x θ0 '' holderBall U m α M L) : ℝ≥0∞)
      ≤ (T.card : ℝ≥0∞) := by exact_mod_cast hP
    _ = ENNReal.ofReal (T.card : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

/-! ### Example 3.4.18: the rate over the Hölder ball -/

/-- A nonpositive excess of the sum of squares gives a vanishing slack term. -/
private theorem abs_max_zero_excess_le {a b q : ℝ} (n : ℕ) (h : a ≤ b) :
    |max 0 ((n : ℝ)⁻¹ * (a - b) / q ^ 2)| ≤ 0 := by
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.2 (Nat.cast_nonneg n)) (by linarith)) (sq_nonneg _)), abs_zero]

/-- **Example 3.4.18, sub-Gaussian errors** (p. 448): least squares over a Hölder ball converges
at rate `n^{−α/(2α+d)}`. Let `U` be an open convex subset of a box `c + [−R, R]^d`, `d ≥ 1`,
`m < α` natural (`m = α̲` is the book's class), `d < 2α`, `M ≥ 0`, `L > 0`, and let the
regression function `θ₀` lie in the Hölder ball `holderBall U m α M L`. Fixed design
`xₙ,₁, …, xₙ,ₙ ∈ U`; errors independent and measurable for each `n` with a common sub-Gaussian
bound `E e^{λ eₙ,ᵢ} ≤ e^{σ² λ²/2}`, `σ > 0`; `θ̂ₙ` in the Hölder ball, nearly minimizing the sum
of squares: its excess over the sum of squares of `θ₀`, divided by `n δₙ²` with
`δₙ = n^{−α/(2α+d)}`, is `O*_P(1)`. Then `‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−α/(2α+d)})`.

The proof is the book's: the entropy bound `log D(ε) ≲ 1 + ε^{−d/α}` in `L₂(ℙₙ)`
(`exists_packingNumber_ladVec_holderBall_le`) and `boundedOuterProb_leastSquares_subGaussian_rpow`
with `V = d/α < 2` (`1/(2 + d/α) = α/(2α + d)`), `θₙ = θ₀`. -/
theorem boundedOuterProb_leastSquares_holderBall {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U) {c : Fin d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hUR : ∀ y ∈ U, ∀ i, |y i - c i| ≤ R) {α M L : ℝ} (hα : (m : ℝ) < α)
    (hαd : (d : ℝ) < 2 * α) (hM : 0 ≤ M) (hL : 0 < L) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x : ∀ n, Fin n → Fin d → ℝ) (hx : ∀ n i, x n i ∈ U) (e : ∀ n, Ω n → Fin n → ℝ)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    (hm : ∀ n i, Measurable fun ω => e n ω i) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) (σ ^ 2) (μ n))
    (θ0 : (Fin d → ℝ) → ℝ) (hθ0 : θ0 ∈ holderBall U m α M L)
    (θh : ∀ n, Ω n → (Fin d → ℝ) → ℝ) (hθh : ∀ n ω, θh n ω ∈ holderBall U m α M L)
    (hnear : BoundedOuterProb μ fun n ω => max 0 ((n : ℝ)⁻¹ *
      (sumSq (x n) (response (x n) θ0 (e n ω)) (θh n ω) -
        sumSq (x n) (response (x n) θ0 (e n ω)) θ0) / ((n : ℝ) ^ (-(α / (2 * α + d)))) ^ 2)) :
    BoundedOuterProb μ fun n ω =>
      empNorm (x n) (θh n ω) θ0 / (n : ℝ) ^ (-(α / (2 * α + d))) := by
  have hα0 : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg m) hα
  have hexp : α / (2 * α + d) = 1 / (2 + d / α) := by
    have : (0 : ℝ) < 2 * α + d := by positivity
    field_simp
  rw [hexp] at hnear ⊢
  obtain ⟨K, hK, hent⟩ := exists_packingNumber_ladVec_holderBall_le hd hU hUc hR hUR hα hM hL
  refine boundedOuterProb_leastSquares_subGaussian_rpow μ x e hind hm hσ hsub θ0
    (fun _ => holderBall U m α M L) (fun _ => θ0) θh hθh hK
    (div_nonneg (Nat.cast_nonneg d) hα0.le) ?_ ?_ (Eventually.of_forall fun _ => hθ0) ?_ hnear
  · rw [div_lt_iff₀ hα0]
    linarith
  · refine Eventually.of_forall fun n ε hε => ?_
    rw [insert_eq_of_mem hθ0]
    exact hent (x n) (hx n) θ0 ε hε
  · refine Eventually.of_forall fun n => ?_
    simp only [empNorm, empSq_self, Real.sqrt_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- **Example 3.4.18 for the least-squares estimator** (p. 448): if `θ̂ₙ` minimizes the sum of
squares over the Hölder ball (`IsLSE`, the book's unsieved least-squares estimator), then
`‖θ̂ₙ − θ₀‖_{ℙₙ,2} = O*_P(n^{−α/(2α+d)})` under the hypotheses of
`boundedOuterProb_leastSquares_holderBall`. -/
theorem boundedOuterProb_leastSquares_holderBall_of_isLSE {d m : ℕ} (hd : 1 ≤ d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUc : Convex ℝ U) {c : Fin d → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hUR : ∀ y ∈ U, ∀ i, |y i - c i| ≤ R) {α M L : ℝ} (hα : (m : ℝ) < α)
    (hαd : (d : ℝ) < 2 * α) (hM : 0 ≤ M) (hL : 0 < L) {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x : ∀ n, Fin n → Fin d → ℝ) (hx : ∀ n i, x n i ∈ U) (e : ∀ n, Ω n → Fin n → ℝ)
    (hind : ∀ n, iIndepFun (fun i ω => e n ω i) (μ n))
    (hm : ∀ n i, Measurable fun ω => e n ω i) {σ : ℝ≥0} (hσ : 0 < σ)
    (hsub : ∀ n i, HasSubgaussianMGF (fun ω => e n ω i) (σ ^ 2) (μ n))
    (θ0 : (Fin d → ℝ) → ℝ) (hθ0 : θ0 ∈ holderBall U m α M L)
    (θh : ∀ n, Ω n → (Fin d → ℝ) → ℝ)
    (hθh : ∀ n ω, IsLSE (holderBall U m α M L) (x n) (response (x n) θ0 (e n ω)) (θh n ω)) :
    BoundedOuterProb μ fun n ω =>
      empNorm (x n) (θh n ω) θ0 / (n : ℝ) ^ (-(α / (2 * α + d))) :=
  boundedOuterProb_leastSquares_holderBall hd hU hUc hR hUR hα hαd hM hL μ x hx e hind hm hσ
    hsub θ0 hθ0 θh (fun n ω => (hθh n ω).1)
    (boundedOuterProb_of_abs_le 0 fun n ω => abs_max_zero_excess_le n ((hθh n ω).2 θ0 hθ0))

/-! ### Non-vacuity -/

section NonVacuity

/-- The coordinates of the standard Gaussian product law are sub-Gaussian with proxy `1 = 1²`. -/
private theorem hasSubgaussianMGF_pi_gaussianReal_coord (i : Fin n) :
    HasSubgaussianMGF (fun ω : Fin n → ℝ => ω i) ((1 : ℝ≥0) ^ 2)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hid : HasSubgaussianMGF id ((1 : ℝ≥0) ^ 2) (gaussianReal 0 1) :=
    ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by simp [mgf_id_gaussianReal]⟩
  have hmap : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun ω => ω i) =
      gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  rw [← hmap] at hid
  exact HasSubgaussianMGF.of_map (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (Y := fun ω : Fin n → ℝ => ω i) (measurable_pi_apply i).aemeasurable hid

/-- The least-squares slope of `Y` on `z`, clamped to `[−1, 1]`:
`max(−1, min(1, ∑ zᵢ Yᵢ / ∑ zᵢ²))` (`0` if `z = 0`). -/
noncomputable def clampSlope (z Y : Fin n → ℝ) : ℝ :=
  max (-1) (min 1 ((∑ i, z i * Y i) / ∑ i, z i ^ 2))

theorem abs_clampSlope_le (z Y : Fin n → ℝ) : |clampSlope z Y| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The clamped slope does not increase the sum of squares relative to the slope `0`:
`∑ᵢ (Yᵢ − t̂ zᵢ)² ≤ ∑ᵢ Yᵢ²` (it minimizes the convex quadratic over `[−1, 1] ∋ 0`). -/
theorem sum_sub_clampSlope_sq_le (z Y : Fin n → ℝ) :
    ∑ i, (Y i - clampSlope z Y * z i) ^ 2 ≤ ∑ i, Y i ^ 2 := by
  set A := ∑ i, z i ^ 2 with hA
  set B := ∑ i, z i * Y i with hB
  set t := clampSlope z Y with ht
  have ht' : t = max (-1) (min 1 (B / A)) := rfl
  have hexp : ∑ i, (Y i - t * z i) ^ 2 - ∑ i, Y i ^ 2 = t * (t * A - 2 * B) := by
    rw [hA, hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : t * (t * A - 2 * B) ≤ 0 := by
    rcases hA0.eq_or_lt with hA' | hA'
    · have : t = 0 := by rw [ht', ← hA', div_zero]; norm_num
      rw [this]; simp
    · set s := B / A with hs
      have hBs : B = s * A := by rw [hs, div_mul_cancel₀ _ hA'.ne']
      have hts : t * (t - 2 * s) ≤ 0 := by
        rcases le_or_gt 0 s with h0 | h0
        · have hm : 0 ≤ min 1 s := le_min zero_le_one h0
          have h1 : t = min 1 s := by rw [ht']; exact max_eq_right (by linarith)
          have h2 : t ≤ s := h1 ▸ min_le_right _ _
          have h3 : 0 ≤ t := h1 ▸ hm
          nlinarith
        · have h1 : t = max (-1) s := by rw [ht', min_eq_right (by linarith)]
          have h2 : s ≤ t := h1 ▸ le_max_right _ _
          have h3 : t ≤ 0 := h1 ▸ max_le (by norm_num) h0.le
          nlinarith
      calc t * (t * A - 2 * B) = A * (t * (t - 2 * s)) := by rw [hBs]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA'.le hts
  linarith

/-- The grid design `xₙ,ᵢ = i/(n + 1) ∈ [0, 1)` on `ℝ¹`. -/
noncomputable def smoothGridDesign (n : ℕ) : Fin n → Fin 1 → ℝ :=
  fun i _ => (i : ℝ) / (n + 1)

theorem smoothGridDesign_mem_ball (n : ℕ) (i : Fin n) :
    smoothGridDesign n i ∈ Metric.ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball_zero_iff]
  change ‖fun _ : Fin 1 => (i : ℝ) / (n + 1)‖ < 1
  rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_lt_one (by positivity)]
  have : (i : ℝ) < n := by exact_mod_cast i.2
  linarith

/-- The clamped linear least-squares fit on the grid design: `y ↦ t̂ y₀`, with `t̂` the
least-squares slope of the responses on the design points, clamped to `[−1, 1]`
(`clampSlope`); the least-squares estimator over the subfamily `{y ↦ t y₀ : |t| ≤ 1}` of the
Hölder ball. -/
noncomputable def clampLinFit (n : ℕ) (ω : Fin n → ℝ) : (Fin 1 → ℝ) → ℝ :=
  fun y => clampSlope (fun i => smoothGridDesign n i 0)
    (response (smoothGridDesign n) 0 ω) * y 0

theorem sumSq_clampLinFit_le (n : ℕ) (ω : Fin n → ℝ) :
    sumSq (smoothGridDesign n) (response (smoothGridDesign n) 0 ω) (clampLinFit n ω) ≤
      sumSq (smoothGridDesign n) (response (smoothGridDesign n) 0 ω) 0 := by
  simp only [sumSq, clampLinFit, Pi.zero_apply, sub_zero]
  exact sum_sub_clampSlope_sq_le _ _

/-- **Non-vacuity of `boundedOuterProb_leastSquares_holderBall`** (Example 3.4.18): `d = 1`,
`U` the open unit ball of `ℝ¹` (in the box `[−1, 1]`), the Hölder ball with `m = 1`, `α = 2`,
`M = L = 1` (infinite: `holderBall_ball_infinite`), the grid design `xₙ,ᵢ = i/(n + 1)`
(`smoothGridDesign`), i.i.d. standard Gaussian errors (the coordinates of the product law,
`σ = 1`), `θ₀ = 0`, and the genuinely random estimator `clampLinFit`, which lies in the Hölder
ball and does not increase the sum of squares relative to `θ₀`, so the slack hypothesis holds
with excess `≤ 0`. Every hypothesis is discharged (`α = 2 > d/2`); the conclusion is the rate
`n^{−2/5} = n^{−α/(2α+d)}`. -/
theorem leastSquares_holderBall_nonvacuous :
    BoundedOuterProb (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1) fun n ω =>
      empNorm (smoothGridDesign n) (clampLinFit n ω) 0 / (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
  have hθ0 : (0 : (Fin 1 → ℝ) → ℝ) ∈ holderBall (Metric.ball 0 1) 1 2 1 1 := by
    have h := smul_coord_mem_holderBall (t := 0) (by norm_num)
    convert h using 1
    funext y
    simp
  have hUR : ∀ y ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∀ i, |y i - (0 : Fin 1 → ℝ) i| ≤ 1 := by
    intro y hy i
    rw [Pi.zero_apply, sub_zero, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm y i).trans (mem_ball_zero_iff.1 hy).le
  have h := boundedOuterProb_leastSquares_holderBall (d := 1) (m := 1) le_rfl Metric.isOpen_ball
    (convex_ball 0 1) zero_le_one hUR (α := 2) (M := 1) (L := 1) (by norm_num) (by norm_num)
    zero_le_one one_pos (fun n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
    smoothGridDesign smoothGridDesign_mem_ball (fun _ ω => ω)
    (fun n => iIndepFun_pi (X := fun _ (y : ℝ) => y) fun _ => aemeasurable_id)
    (fun n i => measurable_pi_apply i) one_pos
    (fun n i => hasSubgaussianMGF_pi_gaussianReal_coord i) 0 hθ0 clampLinFit
    (fun n ω => smul_coord_mem_holderBall (abs_clampSlope_le _ _))
    (boundedOuterProb_of_abs_le 0 fun n ω => abs_max_zero_excess_le n (sumSq_clampLinFit_le n ω))
  have he : (2 : ℝ) / (2 * 2 + ((1 : ℕ) : ℝ)) = 2 / 5 := by norm_num
  rw [he] at h
  exact h

end NonVacuity

end EmpiricalProcess.SievedMEstimators
