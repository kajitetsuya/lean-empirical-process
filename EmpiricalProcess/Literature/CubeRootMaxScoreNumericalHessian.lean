/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap
import EmpiricalProcess.Literature.CubeRootNumericalHessianMulti

/-!
# Cattaneo, Jansson and Nagasawa (2020): the feasible numerical derivative Hessian for `d > 1`

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 3.1 (the numerical derivative
estimator and Lemma 1, p. 2210), Theorem 1, display (10) (p. 2210), and Section 4.1 (maximum
score, pp. 2211–2212); Supplemental Material, proof of Lemma 1 (pp. 11–12) and Section A.2.

The numerical derivative estimator of `H₀` built from the paper's sample criterion
`M̂ₙ(θ) = n⁻¹ ∑ᵢ (2yᵢ − 1) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)` of the maximum score estimator has element
`(k, l)`
`H̃ₙ^{ND}(k, l) = −(4εₙ²)⁻¹ [M̂ₙ(θ̂ₙ + eₖεₙ + eₗεₙ) − M̂ₙ(θ̂ₙ + eₖεₙ − eₗεₙ)
  − M̂ₙ(θ̂ₙ − eₖεₙ + eₗεₙ) + M̂ₙ(θ̂ₙ − eₖεₙ − eₗεₙ)]` (`ndHessianDir`); as a bilinear form on `E`
in an orthonormal basis `b` (the paper: the standard basis of `ℝᵈ`) it is `ndHessianForm`.
This estimator is feasible: it needs neither `θ₀` nor a kernel.

## Main declarations

* `abs_ndHessianDir_sub_le`: perturbing the criterion by at most `c` moves the estimator by at
  most `c/ε²`.
* `tendstoOuterProb_ndHessianDir_msVec`, `tendstoOuterProb_ndHessianForm_msVec`: **Lemma 1 for
  the maximum score estimator with `d ≥ 1`**, entrywise and in operator norm, with no literature
  hypothesis.
* `tendstoOuterProb_ndHessianForm_msVec_of_signedDensity`: the same with the derivatives of
  `M_MS` derived from the signed conditional density `κ`.
* `condWeakConvOuterProb_msVecBootstrap_argmax_ndHessian`: **Theorem 1, display (10), for
  maximum score with `d ≥ 1` and the feasible `H̃ₙ^{ND}`**.
* `tendstoOuterProb_ndHessianForm_msVecExample`: non-vacuity of Lemma 1 for a law with `d = 2`.

## Method

Lemma 1 for every `d` (`tendstoOuterProb_ndHessianDir`) needs Pollard's maximal inequality for
the localized classes of the criterion. The classes of `m_MS` are not pointwise separable for
`d ≥ 1`; the library proves the inequality for the tie-broken criterion `m̃`
(`exists_pollard_msTilt`), whose sample average equals `M̂ₙ` up to `dim E / n` at every `θ`
outside a null event (no `θ` is a tie for more than `dim E` observations). The four-point
difference therefore changes by at most `dim E/(nεₙ²)`, which tends to zero because
`nεₙ² = n^{1/3}(n^{1/3}εₙ)² → ∞`.

## Deviations

* As in `tendstoOuterProb_ndHessianDir`: Condition CRA (ii) enters through derivatives of
  `M_MS` on a ball with `D²M_MS` continuous at `θ₀`; positive definiteness of `H_MS` is not used
  in Lemma 1. The density and moment conditions are those of the library's maximum score results
  (a bounded conditional density of `x₁` given `x₂`, `E‖x₂‖ < ∞`), weaker than Condition MS.
* `θ̂ₙ` is any estimator with `n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)` (Lemma 1's hypothesis); no
  measurability is needed.
* Display (10) with `H̃ₙ^{ND}` inherits the deviations of
  `condWeakConvOuterProb_msVecBootstrap_argmax` (convex `Θ`, uniqueness of `θ₀`, the limit
  process through its properties, measurable `θ̂ₙ`, `θ̃*ₙ`).

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Perturbations of the criterion -/

section Perturb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The numerical derivative estimator moves by at most `c/ε²` when the criterion moves by at
most `c` at every point. -/
theorem abs_ndHessianDir_sub_le {M M' : E → ℝ} {c : ℝ} (hM : ∀ θ, |M θ - M' θ| ≤ c) (θ : E)
    {ε : ℝ} (hε : 0 < ε) (u v : E) :
    |ndHessianDir M θ ε u v - ndHessianDir M' θ ε u v| ≤ c / ε ^ 2 := by
  unfold ndHessianDir
  have hε2 : 0 < 4 * ε ^ 2 := by positivity
  rw [div_sub_div_same, abs_div, abs_of_pos hε2, div_le_div_iff₀ hε2 (by positivity)]
  have h1 := hM (θ + ε • u + ε • v)
  have h2 := hM (θ + ε • u - ε • v)
  have h3 := hM (θ - ε • u + ε • v)
  have h4 := hM (θ - ε • u - ε • v)
  have e : -(M (θ + ε • u + ε • v) - M (θ + ε • u - ε • v) - M (θ - ε • u + ε • v) +
      M (θ - ε • u - ε • v)) - -(M' (θ + ε • u + ε • v) - M' (θ + ε • u - ε • v) -
      M' (θ - ε • u + ε • v) + M' (θ - ε • u - ε • v)) =
      -((M (θ + ε • u + ε • v) - M' (θ + ε • u + ε • v)) -
        (M (θ + ε • u - ε • v) - M' (θ + ε • u - ε • v)) -
        (M (θ - ε • u + ε • v) - M' (θ - ε • u + ε • v)) +
        (M (θ - ε • u - ε • v) - M' (θ - ε • u - ε • v))) := by ring
  rw [e, abs_neg]
  calc |(M (θ + ε • u + ε • v) - M' (θ + ε • u + ε • v)) -
        (M (θ + ε • u - ε • v) - M' (θ + ε • u - ε • v)) -
        (M (θ - ε • u + ε • v) - M' (θ - ε • u + ε • v)) +
        (M (θ - ε • u - ε • v) - M' (θ - ε • u - ε • v))| * ε ^ 2
      ≤ (c + c + c + c) * ε ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
        have a1 := abs_le.1 h1; have a2 := abs_le.1 h2
        have a3 := abs_le.1 h3; have a4 := abs_le.1 h4
        rw [abs_le]; constructor <;> linarith
    _ = c * (4 * ε ^ 2) := by ring

end Perturb

/-! ### Lemma 1 for the maximum score criterion -/

section LemmaOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 1 (p. 2210) for the maximum score estimator with `d ≥ 1`, along `(u, v)`**: the
feasible numerical derivative estimator built from the paper's sample criterion
`M̂ₙ(θ) = n⁻¹ ∑ᵢ (2yᵢ − 1) 1(x₁ᵢ + ⟪x₂ᵢ, θ⟫ ≥ 0)`,
`H̃ₙ^{ND}(u, v) = −(4εₙ²)⁻¹ [M̂ₙ(θ̂ₙ + εₙu + εₙv) − M̂ₙ(θ̂ₙ + εₙu − εₙv) − M̂ₙ(θ̂ₙ − εₙu + εₙv)
  + M̂ₙ(θ̂ₙ − εₙu − εₙv)]`,
converges in outer probability to `H_MS(u, v) = −D²M_MS(θ₀)(u, v)` whenever
`n^{1/3}‖θ̂ₙ − θ₀‖ = O*_P(1)`, `εₙ → 0` and `n^{1/3}εₙ → ∞` (the paper's `rₙεₙ → ∞`).

**Conditions.** `x₁` has a conditional density given `x₂` bounded by `B` (`hd`, `hf0`, `hfB`),
`E‖x₂‖ < ∞`, and `M_MS(θ) = E m_MS(z, θ)` has derivatives `DM`, `D²M` on `ball θ₀ η` with `D²M`
continuous at `θ₀` (Condition MS (iv) without positive definiteness; Condition CRA (ii)).
Pollard's maximal inequality, a literature hypothesis of `tendstoOuterProb_ndHessianDir`, is
proved here for the classes of the tie-broken criterion (`exists_pollard_msTilt`), so there is
no literature hypothesis.

**Proof.** Lemma 1 (`tendstoOuterProb_ndHessianDir`) applies to the tie-broken criterion
`m̃` of `EmpiricalProcess.Literature.CubeRootMaxScoreMultiCrit`, whose sample average differs
from `M̂ₙ` by at most `dim E / n` at every `θ` outside a null event (`measure_msManyTies`,
`abs_sampleMean_msTiltCrit_sub_le`); the four-point difference then moves by at most
`dim E/(nεₙ²) = o(1)`, since `nεₙ² = n^{1/3}(n^{1/3}εₙ)² → ∞`. -/
theorem tendstoOuterProb_ndHessianDir_msVec (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) {θ0 : E} {η : ℝ} (hη : 0 < η)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * ε n) atTop atTop) (u v : E) :
    TendstoOuterProb μ (fun n ω => ndHessianDir
        (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i ω)) (θhat n ω) (ε n) u v)
      atTop fun _ => -D2M θ0 u v := by
  set m : E → Bool × ℝ × E → ℝ := msTiltCrit θ0 with hmdef
  have hB : 0 ≤ B := (hf0 0 0).trans (hfB 0 0)
  set L := 2 * B * ∫ z, ‖z.2.2‖ ∂P with hLdef
  set r : ℕ → ℝ := fun n => (n : ℝ) ^ (1 / 3 : ℝ) with hrdef
  set M0 : E → ℝ := fun θ => ∫ z, m θ z ∂P with hM0
  have hM0eq : M0 = fun θ => ∫ z, msCritVec θ z ∂P := funext fun θ =>
    integral_msTiltCrit_eq hd hfB θ0 θ
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hrq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * 1 = r n ^ 3 := Eventually.of_forall fun n => by
    simp only [hrdef, mul_one]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hmom : ∀ᶠ n : ℕ in atTop, ∀ δ, 0 < δ → δ < η →
      (1 : ℝ) * ∫ z, msEnv θ0 δ z ^ 2 ∂P ≤ L * δ :=
    Eventually.of_forall fun n δ hδ _ => by
      rw [one_mul]
      have := integral_msEnv_sq_le hd hf0 hfB hx2 θ0 hδ.le
      rw [hLdef]; linarith
  obtain ⟨Cp, -, hCp⟩ := exists_pollard_msTilt θ0
  have hmaxμ : ∀ᶠ n in atTop, ∀ δ, 0 < δ → δ < η →
      outerLIntegral μ (fun ω => MEstimators.locSup
        (fun θ => sampleMean (fun z θ => m θ z) (fun i : Fin n => X i ω) θ - M0 θ)
        (fun θ => ‖θ - θ0‖) θ0 δ) ≤
        ENNReal.ofReal (Cp * Real.sqrt ((∫ z, msEnv θ0 δ z ^ 2 ∂P) / n)) :=
    eventually_atTop.2 ⟨1, fun n hn δ hδ _ => (outerLIntegral_comp_sample_le hX (hlawn n)
      (fun x => MEstimators.locSup (fun θ => (n : ℝ)⁻¹ * ∑ i, m θ (x i) -
        ∫ z, m θ z ∂P) (fun θ => ‖θ - θ0‖) θ0 δ)).trans ((hCp P (by omega)).2 δ hδ)⟩
  have hDM' : ∀ n : ℕ, ∀ θ ∈ ball θ0 η, HasFDerivAt ((fun _ : ℕ => M0) n) (DM θ) θ := by
    intro n θ hθ
    have := hDM θ hθ
    rwa [← hM0eq] at this
  have hT := tendstoOuterProb_ndHessianDir (μ := μ) hη hr hrq
    (Eventually.of_forall fun _ => one_pos) (M := fun _ => M0) (DM := fun _ => DM)
    (D2M := fun _ => D2M) (D2M0 := D2M) hDM' (fun _ θ hθ => hD2M θ hθ)
    (fun ε hε => Eventually.of_forall fun n θ _ => by simp [hε.le]) hD2c hmaxμ hmom hrate
    hεpos hε0 hrε u v
  -- the tie correction
  set dE : ℝ := (Module.finrank ℝ E : ℝ) with hdE
  have hdE0 : 0 ≤ dE := Nat.cast_nonneg _
  have hcorr : Tendsto (fun n : ℕ => dE / n / ε n ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => r n * (r n * ε n) ^ 2) atTop atTop :=
      hr.atTop_mul_atTop₀ ((tendsto_pow_atTop (by norm_num)).comp hrε)
    have := (tendsto_const_nhds (x := dE)).div_atTop h3
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hεpos] with n hn hεn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr3 : r n ^ 3 = n := by
      simp only [hrdef]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have e : r n * (r n * ε n) ^ 2 = n * ε n ^ 2 := by rw [← hr3]; ring
    rw [e, div_div]
  intro t ht
  have hT2 := hT (t / 2) (half_pos ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hcorr.eventually (gt_mem_nhds (half_pos ht)), hεpos,
    eventually_gt_atTop 0] with n hn hεn hn0
  set S := (fun ω (i : Fin n) => X i ω) ⁻¹' msManyTies n with hS
  have hSnull : μ S = 0 := by
    have hsm : AEMeasurable (fun ω (i : Fin n) => X i ω) μ :=
      (measurable_pi_iff.2 fun (i : Fin n) => hX i).aemeasurable
    refine le_antisymm ((Measure.le_map_apply hsm _).trans ?_) zero_le
    rw [hlawn n, measure_msManyTies (measure_msIndex_eq_zero hd hfB) n]
  calc μ {ω | t < dist (ndHessianDir (sampleMean (fun z θ => msCritVec θ z)
        (fun i : Fin n => X i ω)) (θhat n ω) (ε n) u v) (-D2M θ0 u v)}
      ≤ μ ({ω | t / 2 < dist (ndHessianDir (sampleMean (fun z θ => m θ z)
          (fun i : Fin n => X i ω)) (θhat n ω) (ε n) u v) (-D2M θ0 u v)} ∪ S) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, not_or, mem_ofPred_eq, not_lt, hS, mem_preimage] at hcon hω
        obtain ⟨h1, h2⟩ := hcon
        have hpt : ∀ θ, |sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i ω) θ -
            sampleMean (fun z θ => m θ z) (fun i : Fin n => X i ω) θ| ≤ dE / n := by
          intro θ
          rw [abs_sub_comm]
          exact abs_sampleMean_msTiltCrit_sub_le h2 θ0 θ
        have hd2 := abs_ndHessianDir_sub_le hpt (θhat n ω) hεn u v
        rw [Real.dist_eq] at hω h1
        have := abs_sub_le (ndHessianDir (sampleMean (fun z θ => msCritVec θ z)
          (fun i : Fin n => X i ω)) (θhat n ω) (ε n) u v)
          (ndHessianDir (sampleMean (fun z θ => m θ z) (fun i : Fin n => X i ω)) (θhat n ω)
            (ε n) u v) (-D2M θ0 u v)
        linarith
    _ ≤ _ + μ S := measure_union_le _ _
    _ = _ := by rw [hSnull, add_zero]

/-- **The numerical derivative estimator of Section 3.1 as a bilinear form**: for an
orthonormal basis `b` of `E` (the paper: the standard basis of `ℝᵈ`), the form with entries
`H̃^{ND}(bₖ, bₗ)`, `H̃(u, w) = ∑ₖₗ ⟪bₖ, u⟫⟪bₗ, w⟫ H̃^{ND}(bₖ, bₗ)`; this is the paper's matrix
`H̃ₙ^{ND}` acting on `ℝᵈ`. -/
noncomputable def ndHessianForm {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (M : E → ℝ) (θ : E) (ε : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ k, ∑ l, ndHessianDir M θ ε (b k) (b l) • (innerSL ℝ (b k)).smulRight (innerSL ℝ (b l))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ndHessianForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (M : E → ℝ) (θ : E) (ε : ℝ) (i j : ι) :
    ndHessianForm b M θ ε (b i) (b j) = ndHessianDir M θ ε (b i) (b j) := by
  simp [ndHessianForm, ContinuousLinearMap.smulRight_apply,
    orthonormal_iff_ite.1 b.orthonormal]

/-- **Lemma 1 for the maximum score estimator with `d ≥ 1`, in operator norm**: under the
conditions of `tendstoOuterProb_ndHessianDir_msVec`, the feasible numerical derivative
estimator `H̃ₙ^{ND}` (`ndHessianForm`, built from the paper's `M̂ₙ`) converges in outer
probability to `H_MS = −D²M_MS(θ₀)` in operator norm. -/
theorem tendstoOuterProb_ndHessianForm_msVec (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) {θ0 : E} {η : ℝ} (hη : 0 < η)
    {DM : E → E →L[ℝ] ℝ} {D2M : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hDM : ∀ θ ∈ ball θ0 η, HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (DM θ) θ)
    (hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt DM (D2M θ) θ) (hD2c : ContinuousAt D2M θ0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * ε n) atTop atTop)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    TendstoOuterProb μ (fun n ω => ndHessianForm b
        (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i ω)) (θhat n ω) (ε n))
      atTop fun _ => -D2M θ0 := by
  classical
  refine tendstoOuterProb_bilin_of_entries b fun k l t ht => ?_
  have h := tendstoOuterProb_ndHessianDir_msVec P hd hf0 hfB hx2 hη hDM hD2M hD2c hX hlawn
    hrate hεpos hε0 hrε (b k) (b l) t ht
  refine h.congr fun n => ?_
  congr 1
  ext ω
  simp only [mem_ofPred_eq, ndHessianForm_apply, Real.dist_eq, _root_.neg_apply]

end LemmaOne

/-! ### Display (10) with the feasible numerical derivative estimator -/

section Display10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lemma 1 for the maximum score estimator with `d ≥ 1`, with the derivatives of `M_MS`
derived from the signed conditional density**: as `tendstoOuterProb_ndHessianForm_msVec`, with
`D²M_MS = indexHess Q κ′` from `IndexRegular` and continuity of `κ′(v, ·)` at the band centre,
so `H̃ₙ^{ND} →_P H_MS = −indexHess Q κ′ θ₀` (`H_MS(u, w) = E[η_MS(x₂)⟪x₂, u⟫⟪x₂, w⟫]`). -/
theorem tendstoOuterProb_ndHessianForm_msVec_of_signedDensity (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f)
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P) {θ0 : E} {η : ℝ} (hη : 0 < η)
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' : ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hreg : IndexRegular (P.map fun z : Bool × ℝ × E => z.2.2) κ κ' θ0 η Bκ Bκ')
    (hκc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ)
      fun n ω => (n : ℝ) ^ (1 / 3 : ℝ) * ‖θhat n ω - θ0‖)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * ε n) atTop atTop)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    TendstoOuterProb μ (fun n ω => ndHessianForm b
        (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i ω)) (θhat n ω) (ε n))
      atTop fun _ => -indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂P) = fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q :=
    funext fun θ => by
      rw [msCritVec_eq_indexCrit]
      exact integral_indexCrit_eq hκ hx2m hreg.measurable θ
  have hDM : ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (indexGrad Q κ θ) θ := fun θ hθ => by
    rw [hMfun]; exact hasFDerivAt_integral_indexTail hreg hθ
  exact tendstoOuterProb_ndHessianForm_msVec P hd hf0 hfB hx2 hη hDM
    (fun θ hθ => hasFDerivAt_indexGrad hreg hθ) (continuousAt_indexHess hreg hη hκc) hX hlawn
    hrate hεpos hε0 hrε b

/-- **Theorem 1, display (10), for the maximum score estimator with the feasible numerical
derivative Hessian estimator** (Cattaneo, Jansson and Nagasawa (2020), Section 3.1 and
Theorem 1, pp. 2210–2212): as `condWeakConvOuterProb_msVecBootstrap_argmax_msKernelHess`, with
the reshaped bootstrap criterion built from `H̃ₙ^{ND}` (`ndHessianForm` in an orthonormal basis
`b`, with step `εₙ → 0`, `n^{1/3}εₙ → ∞`, from the paper's sample criterion `M̂ₙ`) instead of
the kernel estimator: `n^{1/3}(θ̃*ₙ − θ̂ₙ) ⇝_P argmax_s {G₀(s) − ½ s′H_MS s}` conditionally on
the data, in outer probability, with `H_MS = −indexHess Q κ′ θ₀`.

**Conditions.** Those of `condWeakConvOuterProb_msVecBootstrap_argmax` with the derivatives of
`M_MS` derived from `κ` (`hκ`, `hreg`, `hκc`), positive definiteness `hpd` of `H_MS` and
uniqueness `huniq` of `θ₀` assumed (Condition MS (iii)–(iv)). No kernel, bandwidth or extra
moment condition is needed (`E‖x₂‖ < ∞` suffices). Consistency of `H̃ₙ^{ND}` (Lemma 1,
`tendstoOuterProb_ndHessianForm_msVec`) and the rate of `θ̂ₙ` it needs
(`tendstoOuterProb_and_boundedOuterProb_msVec`) are derived.

**Literature input.** None (the limit process enters through its properties).

**Non-vacuity.** No hypothesis-free example with measurable bootstrap near maximizers built
from `H̃ₙ^{ND}` is given here; Lemma 1 itself is exercised by
`tendstoOuterProb_ndHessianForm_msVecExample`, and the remaining hypotheses are those of
`condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess` with `H̃ₙ^{ND}` in place of
`H̃ₙ^MS`. -/
theorem condWeakConvOuterProb_msVecBootstrap_argmax_ndHessian (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) (hfm : Measurable (Function.uncurry f))
    {B : ℝ} (hf0 : ∀ v t, 0 ≤ f v t) (hfB : ∀ v t, f v t ≤ B)
    (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖) P)
    {Θ : Set E} (hΘ : IsCompact Θ) (hΘc : Convex ℝ Θ) {θ0 : E} {η : ℝ} (hη : 0 < η)
    (hint : ball θ0 η ⊆ Θ) (hfc : ∀ᵐ z ∂P, ContinuousAt (f z.2.2) (-⟪z.2.2, θ0⟫))
    {κ κ' : E → ℝ → ℝ} {Bκ Bκ' : ℝ}
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hreg : IndexRegular (P.map fun z : Bool × ℝ × E => z.2.2) κ κ' θ0 η Bκ Bκ')
    (hκc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ContinuousAt (κ' v) (-⟪v, θ0⟫))
    (hpd : ∀ h : E, h ≠ 0 → indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 h h < 0)
    (huniq : ∀ θ ∈ Θ, θ ≠ θ0 → ∫ z, msCritVec θ z ∂P < ∫ z, msCritVec θ0 z ∂P)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {ε : ℕ → ℝ} (hεpos : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * ε n) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G0 : Ω' → E → ℝ} (hG0m : ∀ s, Measurable fun ω => G0 ω s)
    (hG0c : ∀ ω, Continuous (G0 ω))
    (hG0 : IsCenteredGaussianProcess (fun s ω => G0 ω s) (msCov P f θ0) P')
    {sl : Ω' → E} (hslm : Measurable sl)
    (hsl : ∀ᵐ ω ∂P', ∀ s, s ≠ sl ω →
      G0 ω s + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 s s / 2 <
        G0 ω (sl ω) + indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 (sl ω) (sl ω) / 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E} (hθhatm : ∀ n, Measurable (θhat n)) (hθhatΘ : ∀ n ω, θhat n ω ∈ Θ)
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ Θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec (θhat n ω) (X i ω) + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i : Fin n, msCritVec θ (X i ω)}) atTop (𝓝 0))
    {θt : ∀ n, Ω → (Fin n → Fin n) → E} (hθtm : ∀ n, Measurable (Function.uncurry (θt n)))
    (hθtΘ : ∀ n ω w, θt n ω w ∈ Θ)
    (hnearb : ∀ τ : ℝ, 0 < τ → Tendsto (fun n : ℕ => (μ.prod (efronMeasure n)) {p | ∃ θ ∈ Θ,
      reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianForm b (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (ε n))
          (θt n p.1 p.2) + τ / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        reshape (sampleMean (fun z θ => msCritVec θ z) (fun j => X (p.2 j) p.1))
          (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1)) (θhat n p.1)
          (ndHessianForm b (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => X i p.1))
            (θhat n p.1) (ε n)) θ}) atTop (𝓝 0)) :
    CondWeakConvOuterProb μ
      (fun n ω => (efronMeasure n).map fun w =>
        (n : ℝ) ^ (1 / 3 : ℝ) • (θt n ω w - θhat n ω)) atTop (P'.map sl) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hMfun : (fun θ => ∫ z, msCritVec θ z ∂P) = fun θ => ∫ v, indexTail κ v ⟪v, θ⟫ ∂Q :=
    funext fun θ => by
      rw [msCritVec_eq_indexCrit]
      exact integral_indexCrit_eq hκ hx2m hreg.measurable θ
  have hDM : ∀ θ ∈ ball θ0 η,
      HasFDerivAt (fun θ => ∫ z, msCritVec θ z ∂P) (indexGrad Q κ θ) θ := fun θ hθ => by
    rw [hMfun]; exact hasFDerivAt_integral_indexTail hreg hθ
  have hD2M : ∀ θ ∈ ball θ0 η, HasFDerivAt (indexGrad Q κ) (indexHess Q κ' θ) θ :=
    fun θ hθ => hasFDerivAt_indexGrad hreg hθ
  have hD2c : ContinuousAt (indexHess Q κ') θ0 := continuousAt_indexHess hreg hη hκc
  obtain ⟨-, hrate⟩ := tendstoOuterProb_and_boundedOuterProb_msVec P hd hf0 hfB hx2 hΘ hΘc
    hη hint hDM hD2M hD2c hpd huniq hX hlawn hθhatΘ hnear
  have hH := tendstoOuterProb_ndHessianForm_msVec P hd hf0 hfB hx2 hη hDM hD2M hD2c hX hlawn
    hrate hεpos hε0 hrε b
  exact condWeakConvOuterProb_msVecBootstrap_argmax P hd hfm hf0 hfB hx2 hΘ hΘc hη hint hfc
    hDM hD2M hD2c hpd huniq hG0m hG0c hG0 hslm hsl hX hlawn hθhatm hθhatΘ hnear hH hθtm hθtΘ
    hnearb

end Display10

/-! ### Non-vacuity: the law with `d = 2` -/

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Non-vacuity of Lemma 1 for the maximum score criterion with `d = 2`**
(`tendstoOuterProb_ndHessianForm_msVec_of_signedDensity`): for the law `msVecExample` (`x₂` a
standard basis vector of `ℝ²` with probability `1/2` each, `x₁ ~ Uniform[0, 1]` independent,
`P(y = 1 | x) = x₁`, `θ₀ = −(b₀ + b₁)/2`), the canonical i.i.d. data, the feasible numerical
derivative estimator from the paper's `M̂ₙ` at `θ̂ₙ = θ₀` with step `εₙ = n^{−1/6}` and the
standard basis converges in outer probability to `H_MS = −indexHess Q κ′ θ₀` (`H_MS = I`,
`indexHess_msVecExample`). The estimator is random (it is built from the sample criterion);
only the centring point is fixed. -/
theorem tendstoOuterProb_ndHessianForm_msVecExample :
    TendstoOuterProb (Measure.infinitePi fun _ : ℕ => msVecExample)
      (fun n ω => ndHessianForm msVecBasis
        (sampleMean (fun z θ => msCritVec θ z) (fun i : Fin n => ω i)) msVecTheta0
        ((n : ℝ) ^ (-(1 / 6 : ℝ)))) atTop
      fun _ => -indexHess (msVecExample.map fun z : Bool × ℝ × E2 => z.2.2) (fun _ _ => 2)
        msVecTheta0 := by
  have hε0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  have hεpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  have hrε : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop
      atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add (Nat.cast_pos.2 hn)]
    norm_num
  exact tendstoOuterProb_ndHessianForm_msVec_of_signedDensity msVecExample
    hasMsCondDensity_msVecExample msVecDensity_nonneg msVecDensity_le_one
    integrable_norm_x2_msVecExample (by norm_num : (0 : ℝ) < 2⁻¹)
    hasSignedIndexDensity_msVecExample indexRegular_msVecExample
    (Eventually.of_forall fun v => continuousAt_const) (fun i => measurable_pi_apply i)
    (fun n => Measure.map_infinitePi_fin_eq_pi msVecExample n) (θhat := fun _ _ => msVecTheta0)
    (fun e he => ⟨0, Eventually.of_forall fun n => by simp⟩) hεpos hε0 hrε msVecBasis

end Example

end CubeRoot

end EmpiricalProcess
