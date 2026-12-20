/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CubeRootMaxScoreMultiHessian
import EmpiricalProcess.Literature.DoubleML

/-!
# Cattaneo, Jansson and Nagasawa (2020): the kernel Hessian estimator `H̃ₙ^MS` (Lemma MS)

M. D. Cattaneo, M. Jansson and K. Nagasawa, *Bootstrap-based inference for cube root
asymptotics*, Econometrica 88 (2020), 2203–2219, Section 4.1 (the example-specific estimator
`H̃ₙ^MS`, p. 2212), and its Supplemental Material, Section A.2 (Condition K and Lemma MS,
pp. 15–16; proof of Lemma MS (i), pp. 17–18).

The data are i.i.d. copies of `z = (y, x₁, x₂)` with `y ∈ Bool` (`2y − 1 = boolSign y`), `x₁ ∈ ℝ`
and `x₂` in a finite-dimensional real inner product space `E` (the paper: `ℝᵈ`). For a function
`K̇` (the derivative of a kernel `K`; only `K̇` enters) and a bandwidth `h > 0`, with
`K̇ₕ(a) = K̇(a/h)/h²` (the derivative of `Kₕ(a) = K(a/h)/h`), the estimator of
`H_MS = −D²M_MS(θ₀) = E[η_MS(x₂) x₂x₂′]` is
`H̃^MS(θ) = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢx₂ᵢ′` at `θ = θ̂ₙ` (`msKernelHess`).
`H_MS` is written as `−indexHess Q κ′ θ₀`, `Q` the law of `x₂`, through the signed conditional
density `κ(v, t) = E[2y − 1 | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)` (`HasSignedIndexDensity`), so that
`η_MS(v) = κ′(v, −⟪v, θ₀⟫)`.

## Main declarations

* `tendstoOuterProb_msKernelHess`: **Lemma MS (i)**, `H̃ₙ^MS →_P H_MS` in operator norm, in outer
  probability, for any estimator with `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)`, under a bandwidth condition
  stronger than the paper's (see Deviations).
* `tendsto_measure_msKernelHess_apply`: the same entrywise.
* `tendsto_integral_msKernelWeight_mul`: the bias step, `E H̃^MS(θ₀) → H_MS`.
* `memLp_msKernelWeight_mul_and_le`, `measure_abs_sampleAvg_msKernelWeight_sub_ge_le`: the
  variance step, `Var = O(1/(nh³))`.
* `abs_sampleAvg_msKernelWeight_sub_le`, `abs_sampleAvg_msKernelWeight_sub_le_of_bounds`: the
  remainder `H̃^MS(θ̂ₙ) − H̃^MS(θ₀)` from Condition K (iii), deterministically.
* `HasSignedIndexDensity.integral_eq_of_integrable`: the signed density identity for integrable
  test functions.
* `norm_bilin_le_sum_abs`, `tendstoOuterProb_bilin_of_entries`: bilinear forms through their
  entries in an orthonormal basis.

Non-vacuity: `tendstoOuterProb_msKernelHess_msVecExample` and
`condWeakConvOuterProb_msVecExample_bootstrap_argmax_msKernelHess`
(`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap`), for a law with `d = 2`
and the biweight kernel.

## Method

As in the paper, `H̃ₙ^MS − H_MS` splits into the bias `E H̃^MS(θ₀) − H_MS`, the centred average
`H̃^MS(θ₀) − E H̃^MS(θ₀)` and the remainder `H̃^MS(θ̂ₙ) − H̃^MS(θ₀)`. The bias is handled by the
change of variables `t = −⟪v, θ₀⟫ + hs`, `∫ K̇ = 0`, `∫ s K̇(s) ds = −1` and dominated convergence
(the paper's display on p. 17); the centred average by Chebyshev's inequality with
`E K̇ₕ(x₁ + ⟪x₂, θ₀⟫)² ‖x₂‖⁴ = O(h⁻³)` (p. 18). For the remainder the paper applies Pollard's
maximal inequality (Pollard (1989), Theorem 4.2) to the kernel class indexed by
`‖θ − θ₀‖ ≤ Cn^{−1/3}`, giving `o_P(1/√(nhₙ³))` under `nhₙ³ → ∞`. Here the remainder is bounded
pathwise: Condition K (iii) gives
`|H̃^MS(θ)(u, w) − H̃^MS(θ₀)(u, w)| ≤ ‖u‖‖w‖‖θ − θ₀‖ h⁻³ n⁻¹ ∑ᵢ K̄ᵢ‖x₂ᵢ‖³`, and the average is
`O_P(h^{1/2})` by Markov's inequality, so the remainder is `O_P(rₙ⁻¹ hₙ^{−5/2})`.

## Deviations of this module

* **Bandwidth.** Besides the paper's `hₙ → 0` and `nhₙ³ → ∞`, the theorem assumes
  `rₙhₙ^{5/2} → ∞` (for `rₙ = n^{1/3}`: `nhₙ^{15/2} → ∞`, i.e. `hₙ ≫ n^{−2/15}`), which is what
  the pathwise remainder bound needs. This excludes the AMSE-optimal `hₙ ∝ n^{−1/7}` of Lemma MS
  (ii). The paper's route under `nhₙ³ → ∞` alone uses a manageability (uniform entropy) bound for
  the kernel class `{K̇ₕ(x₁ + ⟪x₂, θ⟫) x₂x₂′ : ‖θ − θ₀‖ ≤ Cn^{−1/3}}` with the `K̄`-based envelope;
  that bound under Condition K (iii) alone is not formalized.
* **Density conditions.** Condition MS (i)–(ii) are replaced by a bounded conditional density of
  `x₁` given `x₂`, a globally bounded `κ`, and differentiability of `κ(v, ·)` with bounded
  derivative on the band `|t + ⟪v, θ₀⟫| < η‖v‖` (the fields of `IndexRegular`). The two sets of
  conditions are incomparable: the band conditions follow from Condition MS when `S_F ≥ 2`; with
  `S_F = 1` they are an additional assumption (the paper needs only differentiability of
  `E[2y − 1 | x₁, x₂]` in `x₁` and continuity of `f_{x₁|x₂}`, i.e. differentiability of `κ(v, ·)`
  at the band centre). In exchange, positivity and continuity of the density and continuity of
  `κ′(v, ·)` are not needed.
* **Moments.** `E‖x₂‖⁴ < ∞` instead of the paper's `E‖x₂‖⁶ < ∞`.
* **Kernel.** Condition K is used in the form: `K̇`, `s K̇(s)` integrable, `K̇ ∈ L²`, `∫ K̇ = 0`,
  `∫ s K̇(s) ds = −1`, and `|K̇(s′) − K̇(s)| ≤ K̄(s)|s′ − s|` for all `s, s′` and some measurable
  real-valued `K̄ ∈ L²` (the paper's `K̄` is the smallest such function). `K̄` is required to be
  finite everywhere, whereas the paper only needs `K̄ ∈ L²`, which allows `K̄ = ∞` on a null
  set (e.g. `K̇(v) ~ |v|^{3/4}` near `0`); such kernels are not covered by this module.
  The third moment in K (i) and `∫ s² K̇ = 0` in K (ii) are not used here; they belong to
  the approximate-MSE analysis identified below.
* **Estimator.** `θ̂ₙ` is any estimator with `rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` (no measurability); the
  paper's `θ̂ₙ^MS` satisfies this with `rₙ = n^{1/3}`
  (`tendstoOuterProb_and_boundedOuterProb_msVec`).
* Lemma MS (ii) (the approximate mean squared error) is `tendsto_msKernelHess_mse`
  (`EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianMSE`).

The separate `CubeRootKernelSecantEnvelope`, `CubeRootKernelSourceMean` and
`CubeRootKernelSourceRate` modules prove the source `nh³ → ∞` route for cube-root-rate
estimators under their stated sixth-moment and SF=1 response-density boundary assumptions.
Their measurable extended global secant majorant may be infinite on a Lebesgue-null set.
They derive P-specific L2 brackets, not the unproved uniform-Q/manageability bound above.
The active quarter-power biweight client in `CubeRootKernelSourceRateExample` derives its
actual sample rate and full operator consistency to +I. These results do not assert CMS,
Honoré–Kyriazidou identification or bandwidth optimality.

## Literature input

None.
-/

namespace EmpiricalProcess

namespace CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Bilinear forms on a finite-dimensional space through their entries -/

section Entries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The operator norm of a bilinear form is at most the sum of the absolute values of its
entries in an orthonormal basis. -/
theorem norm_bilin_le_sum_abs (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ k, ∑ l, |A (b k) (b l)| := by
  have hS : 0 ≤ ∑ k, ∑ l, |A (b k) (b l)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hexp : A u w = ∑ k, ∑ l, ⟪b k, u⟫ * ⟪b l, w⟫ * A (b k) (b l) := by
    conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' w]
    simp only [map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hbu : ∀ k, |⟪b k, u⟫| ≤ ‖u‖ := fun k => by
    have := abs_real_inner_le_norm (b k) u
    rwa [b.orthonormal.1 k, one_mul] at this
  have hbw : ∀ l, |⟪b l, w⟫| ≤ ‖w‖ := fun l => by
    have := abs_real_inner_le_norm (b l) w
    rwa [b.orthonormal.1 l, one_mul] at this
  rw [hexp, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul, abs_mul]
  have h1 := hbu k
  have h2 := hbw l
  have h3 := abs_nonneg (A (b k) (b l))
  calc |⟪b k, u⟫| * |⟪b l, w⟫| * |A (b k) (b l)| ≤ ‖u‖ * ‖w‖ * |A (b k) (b l)| := by
        gcongr
    _ = |A (b k) (b l)| * ‖u‖ * ‖w‖ := by ring

/-- **Convergence in outer probability of bilinear forms from their entries**: if every entry
in an orthonormal basis converges in outer probability, so does the form, in operator norm. -/
theorem tendstoOuterProb_bilin_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (b : OrthonormalBasis ι ℝ E) {A : ℕ → Ω → E →L[ℝ] E →L[ℝ] ℝ} {A0 : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ k l, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε < |A n ω (b k) (b l) - A0 (b k) (b l)|}) atTop (𝓝 0)) :
    TendstoOuterProb μ A atTop fun _ => A0 := by
  intro ε hε
  set N : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1 with hN
  have hN0 : 0 < N := by positivity
  have hsub : ∀ n, {ω | ε < dist (A n ω) A0} ⊆
      ⋃ k, ⋃ l, {ω | ε / N < |A n ω (b k) (b l) - A0 (b k) (b l)|} := by
    intro n ω hω
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hc
    have h1 := norm_bilin_le_sum_abs b (A n ω - A0)
    have h2 : ∑ k, ∑ l, |(A n ω - A0) (b k) (b l)| ≤ ∑ _k : ι, ∑ _l : ι, ε / N :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
        simpa only [_root_.sub_apply] using hc k l
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (ε / N)) < ε := by
      rw [← mul_assoc, ← sq, mul_div_assoc', div_lt_iff₀ hN0, hN]
      nlinarith
    rw [mem_ofPred_eq, dist_eq_norm] at hω
    linarith
  have hlim : Tendsto (fun n => ∑ k, ∑ l,
      μ {ω | ε / N < |A n ω (b k) (b l) - A0 (b k) (b l)|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun k _ =>
      tendsto_finsetSum (Finset.univ : Finset ι) fun l _ => h k l (ε / N) (div_pos hε hN0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => (measure_mono (hsub n)).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact measure_iUnion_fintype_le _ _

end Entries

/-! ### The estimator and elementary bounds -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight `(2y − 1) K̇ₕ(x₁ + ⟪x₂, θ⟫)` of the kernel Hessian estimator, with
`K̇ₕ(a) = K̇(a/h)/h²` the derivative of `Kₕ(a) = K(a/h)/h`; `Kd` stands for `K̇`. -/
noncomputable def msKernelWeight (Kd : ℝ → ℝ) (h : ℝ) (θ : E) (z : Bool × ℝ × E) : ℝ :=
  boolSign z.1 * (Kd ((z.2.1 + ⟪z.2.2, θ⟫) / h) / h ^ 2)

/-- **The example-specific Hessian estimator of Section 4.1** (p. 2212):
`H̃^MS(θ) = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕ(x₁ᵢ + ⟪x₂ᵢ, θ⟫) x₂ᵢ x₂ᵢ′`, as a bilinear form; the paper's
`H̃ₙ^MS` is its value at `θ = θ̂ₙ^MS`. -/
noncomputable def msKernelHess (Kd : ℝ → ℝ) (h : ℝ) (θ : E) {n : ℕ}
    (x : Fin n → Bool × ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -((n : ℝ)⁻¹ • ∑ i, msKernelWeight Kd h θ (x i) • innerRankOne (x i).2.2)

theorem msKernelHess_apply (Kd : ℝ → ℝ) (h : ℝ) (θ : E) {n : ℕ} (x : Fin n → Bool × ℝ × E)
    (u w : E) : msKernelHess Kd h θ x u w =
      -((n : ℝ)⁻¹ * ∑ i, msKernelWeight Kd h θ (x i) * (⟪(x i).2.2, u⟫ * ⟪(x i).2.2, w⟫)) := by
  simp [msKernelHess, innerRankOne_apply]

/-- A function with `|K̇(s′) − K̇(s)| ≤ K̄(s)|s′ − s|` for a real-valued `K̄` (Condition K (iii))
is continuous. -/
theorem continuous_of_abs_sub_le_mul {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) : Continuous Kd := by
  rw [continuous_iff_continuousAt]
  intro s
  have h0 : Tendsto (fun s' => Kbar s * |s' - s|) (𝓝 s) (𝓝 0) := by
    have : Tendsto (fun s' : ℝ => |s' - s|) (𝓝 s) (𝓝 0) := by
      have hc : Continuous fun s' : ℝ => |s' - s| := (continuous_id.sub continuous_const).abs
      simpa using hc.tendsto s
    simpa using this.const_mul (Kbar s)
  have h1 : Tendsto (fun s' => Kd s' - Kd s) (𝓝 s) (𝓝 0) :=
    squeeze_zero_norm (fun s' => by rw [Real.norm_eq_abs]; exact hK s s') h0
  exact tendsto_sub_nhds_zero_iff.1 h1

/-- `∫ G(t/h) dt = h ∫ G` for `h > 0`. -/
theorem lintegral_comp_div_eq {G : ℝ → ℝ≥0∞} (hG : Measurable G) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t, G (t / h) = ENNReal.ofReal h * ∫⁻ s, G s := by
  have e : (fun t => G (t / h)) = fun t => G (h⁻¹ * t) := funext fun t => by
    rw [div_eq_inv_mul]
  rw [e, ← lintegral_map hG (measurable_const_mul _),
    Real.map_volume_mul_left (inv_ne_zero hh.ne'), lintegral_smul_measure, inv_inv,
    abs_of_pos hh, smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E]

/-- **Kernel moments through the conditional density**: for nonnegative measurable `F`, `G`,
`E[F(x₂) G((x₁ + ⟪x₂, θ⟫)/h)] ≤ B h ∫ G · E F(x₂)` when the conditional density of `x₁` given
`x₂` is bounded by `B`. -/
theorem lintegral_kernel_le {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {F : E → ℝ≥0∞} (hF : Measurable F) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (θ : E) {h : ℝ}
    (hh : 0 < h) :
    ∫⁻ z, F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h) ∂P ≤
      ENNReal.ofReal (B * h) * (∫⁻ s, G s) * ∫⁻ z, F z.2.2 ∂P := by
  have hgm : Measurable fun p : E × ℝ => F p.1 * G ((p.2 + ⟪p.1, θ⟫) / h) := by
    refine (hF.comp measurable_fst).mul (hG.comp ?_)
    have hi : Measurable fun v : E => ⟪v, θ⟫ := (continuous_id.inner continuous_const).measurable
    exact (measurable_snd.add (hi.comp measurable_fst)).div_const h
  have hsub : ∀ a : ℝ, ∫⁻ t, G ((t + a) / h) = ENNReal.ofReal h * ∫⁻ s, G s := fun a => by
    rw [lintegral_add_right_eq_self (fun t => G (t / h)) a, lintegral_comp_div_eq hG hh]
  have hF2 : Measurable fun z : Bool × ℝ × E => F z.2.2 :=
    hF.comp (measurable_snd.comp measurable_snd)
  calc ∫⁻ z, F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h) ∂P
      = ∫⁻ z, (∫⁻ t, F z.2.2 * G ((t + ⟪z.2.2, θ⟫) / h) * ENNReal.ofReal (f z.2.2 t)) ∂P :=
        hd _ hgm
    _ ≤ ∫⁻ z, F z.2.2 * (ENNReal.ofReal h * ∫⁻ s, G s) * ENNReal.ofReal B ∂P := by
        refine lintegral_mono fun z => ?_
        calc ∫⁻ t, F z.2.2 * G ((t + ⟪z.2.2, θ⟫) / h) * ENNReal.ofReal (f z.2.2 t)
            ≤ ∫⁻ t, F z.2.2 * G ((t + ⟪z.2.2, θ⟫) / h) * ENNReal.ofReal B :=
              lintegral_mono fun t => by gcongr; exact hfB _ _
          _ = F z.2.2 * (ENNReal.ofReal h * ∫⁻ s, G s) * ENNReal.ofReal B := by
              have hGm : Measurable fun t => G ((t + ⟪z.2.2, θ⟫) / h) :=
                hG.comp ((measurable_id.add_const _).div_const h)
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ hGm,
                hsub]
    _ = ENNReal.ofReal (B * h) * (∫⁻ s, G s) * ∫⁻ z, F z.2.2 ∂P := by
        rw [lintegral_mul_const _ ((hF2.mul_const _)), lintegral_mul_const _ hF2,
          ENNReal.ofReal_mul hB]
        ring

end Kernel

/-! ### Sample averages of i.i.d. data -/

section Sample

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}

theorem map_eq_of_map_pi (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P) {n : ℕ}
    (i : Fin n) : μ.map (X i) = P := by
  have e : X i = (fun x : Fin n → Z => x i) ∘ fun ω (j : Fin n) => X j ω := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 fun j => hX j),
    hlawn n]
  exact (measurePreserving_eval (fun _ => P) i).map_eq

/-- **Markov's inequality for a sample average**: for measurable `F ≥ 0`,
`μ(c < n⁻¹ ∑ᵢ F(Xᵢ)) ≤ E F / c`. -/
theorem measure_lt_sampleAvg_le (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {F : Z → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z) {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : 0 < c) :
    μ {ω | c < (n : ℝ)⁻¹ * ∑ i : Fin n, F (X i ω)} ≤
      (∫⁻ z, ENNReal.ofReal (F z) ∂P) / ENNReal.ofReal c := by
  set S : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, F (X i ω) with hS
  have hSm : Measurable S :=
    measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ => hF.comp (hX i))
  have hlaw : ∀ i : Fin n,
      ∫⁻ ω, ENNReal.ofReal (F (X i ω)) ∂μ = ∫⁻ z, ENNReal.ofReal (F z) ∂P := fun i => by
    rw [← lintegral_map hF.ennreal_ofReal (hX i), map_eq_of_map_pi hX hlawn i]
  have hint : ∫⁻ ω, ENNReal.ofReal (S ω) ∂μ = ∫⁻ z, ENNReal.ofReal (F z) ∂P := by
    have e : ∀ ω, ENNReal.ofReal (S ω) =
        ENNReal.ofReal (n : ℝ)⁻¹ * ∑ i : Fin n, ENNReal.ofReal (F (X i ω)) := fun ω => by
      rw [hS, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun i _ => hF0 _]
    simp_rw [e]
    have hmi : ∀ i : Fin n, AEMeasurable (fun ω => ENNReal.ofReal (F (X i ω))) μ := fun i =>
      (hF.comp (hX i)).ennreal_ofReal.aemeasurable
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun i _ => hmi i]
    simp only [hlaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul]
  calc μ {ω | c < S ω} ≤ μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (S ω)} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
    _ ≤ (∫⁻ ω, ENNReal.ofReal (S ω) ∂μ) / ENNReal.ofReal c :=
        meas_ge_le_lintegral_div hSm.ennreal_ofReal.aemeasurable (by simpa using hc)
          ENNReal.ofReal_ne_top
    _ = _ := by rw [hint]

/-- **Chebyshev's inequality for a sample average**: for `g ∈ L²(P)`,
`μ(ε ≤ |n⁻¹ ∑ᵢ g(Xᵢ) − E g|) ≤ E g² / (n ε²)`. -/
theorem measure_abs_sampleAvg_sub_ge_le (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {g : Z → ℝ} (hgm : Measurable g) (hg : MemLp g 2 P) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 0 < n) :
    μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) - ∫ z, g z ∂P|} ≤
      ENNReal.ofReal ((∫ z, g z ^ 2 ∂P) / (n * ε ^ 2)) := by
  set c := ∫ z, g z ∂P with hc
  have hsm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have habs : Measurable fun y : Fin n → Z => |empProc P g y| := by
    unfold empProc
    exact continuous_abs.measurable.comp (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin n))
      fun i _ => (hgm.comp (measurable_pi_apply i)).sub measurable_const))
  have hset : {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) - c|} =
      (fun ω (i : Fin n) => X i ω) ⁻¹' {y | Real.sqrt n * ε ≤ |empProc P g y|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, empProc, ← hc]
    have e : (Real.sqrt n)⁻¹ * ∑ i : Fin n, (g (X i ω) - c) =
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (X i ω) - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      set s := Real.sqrt n with hs
      rw [← hss]
      field_simp
    rw [e, abs_mul, abs_of_pos hsq, mul_le_mul_iff_right₀ hsq]
  rw [hset, ← Measure.map_apply hsm (measurableSet_le measurable_const habs), hlawn n]
  refine (DoubleML.measure_abs_empProc_ge_le P hg (by positivity) n).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [mul_pow, hss]

end Sample

/-! ### Real-variable lemmas for the bias -/

section RealLemmas

/-- `∫ φ = h ∫ φ(a + h s) ds` for `h > 0`. -/
theorem integral_eq_mul_integral_affine (φ : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∫ t, φ t = h * ∫ s, φ (a + h * s) := by
  have := Measure.integral_comp_mul_left (fun y => φ (a + y)) h
  rw [this, integral_add_left_eq_self (fun y => φ y) a, abs_inv, abs_of_pos hh, smul_eq_mul,
    mul_inv_cancel_left₀ hh.ne']

/-- **The difference quotient on and off a band**: if `|φ| ≤ B_g` everywhere and `φ` has
derivative bounded by `B′` on `(t₀ − ρ, t₀ + ρ)`, then
`|φ(t₀ + hs) − φ(t₀)|/h ≤ (B′ + 2B_g/ρ)|s|` for `h > 0`. -/
theorem abs_slope_le_of_band {φ φ' : ℝ → ℝ} {t0 ρ Bg B' : ℝ} (hρ : 0 < ρ)
    (hφB : ∀ t, |φ t| ≤ Bg) (hd : ∀ t, |t - t0| < ρ → HasDerivAt φ (φ' t) t)
    (hb : ∀ t, |t - t0| < ρ → |φ' t| ≤ B') {h : ℝ} (hh : 0 < h) (s : ℝ) :
    |(φ (t0 + h * s) - φ t0) / h| ≤ (B' + 2 * Bg / ρ) * |s| := by
  have hBg : 0 ≤ Bg := (abs_nonneg _).trans (hφB 0)
  have hB' : 0 ≤ B' := (abs_nonneg _).trans (hb t0 (by simpa using hρ))
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  by_cases hs : |h * s| < ρ
  · have hball : ∀ t ∈ ball t0 ρ, HasDerivWithinAt φ (φ' t) (ball t0 ρ) t := fun t ht =>
      (hd t (by rwa [mem_ball, Real.dist_eq] at ht)).hasDerivWithinAt
    have hbd : ∀ t ∈ ball t0 ρ, ‖φ' t‖ ≤ B' := fun t ht => by
      rw [Real.norm_eq_abs]; exact hb t (by rwa [mem_ball, Real.dist_eq] at ht)
    have hmem : t0 + h * s ∈ ball t0 ρ := by
      rw [mem_ball, Real.dist_eq]; simpa using hs
    have := (convex_ball t0 ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hball hbd
      (mem_ball_self hρ) hmem
    simp only [Real.norm_eq_abs, add_sub_cancel_left] at this
    rw [abs_mul, abs_of_pos hh] at this
    have h2 : 0 ≤ 2 * Bg / ρ * |s| * h := by positivity
    nlinarith
  · rw [not_lt] at hs
    have h1 : |φ (t0 + h * s) - φ t0| ≤ 2 * Bg := by
      have ha := abs_le.1 (hφB (t0 + h * s))
      have hb0 := abs_le.1 (hφB t0)
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hh] at hs
    have h3 : 2 * Bg ≤ 2 * Bg / ρ * |s| * h := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ]
      nlinarith
    have h4 : 0 ≤ B' * |s| * h := by positivity
    nlinarith

/-- **The kernel derivative smooths a difference quotient into a derivative**: if `φ` is
differentiable at `t₀` with derivative `d`, `∫ s K̇(s) ds = −1`, `hₙ ↓ 0` and the difference
quotients are dominated by `C|s|`, then `∫ (φ(t₀ + hₙs) − φ(t₀))/hₙ K̇(s) ds → −d`. -/
theorem tendsto_integral_slope_mul {φ : ℝ → ℝ} {t0 d C : ℝ} (hφm : Measurable φ)
    (hd : HasDerivAt φ d t0) {Kd : ℝ → ℝ} (hKdm : Measurable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hbd : ∀ n s, |(φ (t0 + h n * s) - φ t0) / h n| ≤ C * |s|) :
    Tendsto (fun n => ∫ s, (φ (t0 + h n * s) - φ t0) / h n * Kd s) atTop (𝓝 (-d)) := by
  have hlim : ∫ s, d * (s * Kd s) = -d := by rw [integral_const_mul, hK1]; ring
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun s => C * |s * Kd s|) (fun n => ?_)
    (hKdu.abs.const_mul C) (fun n => Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun s => ?_)
  · exact ((((hφm.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
      measurable_const).div_const _).mul hKdm).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd n s) (abs_nonneg _)
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have hsl := hd.tendsto_slope_zero
      have h0 : Tendsto (fun n => h n * s) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hh.mul_const s,
          Eventually.of_forall fun n => ?_⟩
        exact mul_ne_zero (hh0 n).ne' hs
      have := ((hsl.comp h0).const_mul s).mul_const (Kd s)
      have e : d * (s * Kd s) = s * d * Kd s := by ring
      rw [e]
      refine this.congr fun n => ?_
      simp only [Function.comp_apply, smul_eq_mul]
      have := (hh0 n).ne'
      field_simp

end RealLemmas

/-! ### The bias of the estimator at `θ₀` -/

section Bias

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
/-- **The signed density identity for integrable test functions**: `HasSignedIndexDensity`
(stated for `|g| ≤ 1`) extends, by truncation and dominated convergence, to every measurable `g`
with `g(x₂, x₁)` integrable and `E ∫ |g(x₂, t) κ(x₂, t)| dt < ∞`, when `|w| ≤ 1`. -/
theorem HasSignedIndexDensity.integral_eq_of_integrable {Z : Type*} [MeasurableSpace Z]
    {P : Measure Z} {w x1 : Z → ℝ} {x2 : Z → E} {κ : E → ℝ → ℝ}
    (hκ : HasSignedIndexDensity P w x1 x2 κ) (hwm : Measurable w) (hw : ∀ z, |w z| ≤ 1)
    (hx1 : Measurable x1) (hx2 : Measurable x2) (hκm : Measurable (Function.uncurry κ))
    {g : E × ℝ → ℝ} (hg : Measurable g)
    (hgi : Integrable (fun z => g (x2 z, x1 z)) P)
    (hgκ : ∀ᵐ z ∂P, Integrable (fun t => g (x2 z, t) * κ (x2 z) t))
    (hgκi : Integrable (fun z => ∫ t, |g (x2 z, t) * κ (x2 z) t|) P) :
    ∫ z, w z * g (x2 z, x1 z) ∂P = ∫ z, (∫ t, g (x2 z, t) * κ (x2 z) t) ∂P := by
  set gN : ℕ → E × ℝ → ℝ := fun N p => max (-((N : ℝ) + 1)) (min ((N : ℝ) + 1) (g p))
    with hgN
  have hN1 : ∀ N : ℕ, (0 : ℝ) < (N : ℝ) + 1 := fun N => by positivity
  have hgNm : ∀ N, Measurable (gN N) := fun N =>
    measurable_const.max (measurable_const.min hg)
  have hgNa : ∀ N p, |gN N p| ≤ |g p| := by
    intro N p
    have h1 := hN1 N
    rw [abs_le]
    constructor
    · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g p)]) (neg_abs_le _))
    · exact max_le (by linarith [abs_nonneg (g p)]) ((min_le_right _ _).trans (le_abs_self _))
  have hgNb : ∀ N p, |gN N p| ≤ (N : ℝ) + 1 := by
    intro N p
    have h1 := hN1 N
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgNt : ∀ p, Tendsto (fun N => gN N p) atTop (𝓝 (g p)) := by
    intro p
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge |g p|
    filter_upwards [eventually_ge_atTop N0] with N hN
    have hle : |g p| ≤ (N : ℝ) + 1 := by
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [abs_le] at hle
    simp only [hgN]
    rw [min_eq_right hle.2, max_eq_right hle.1]
  have hN : ∀ N : ℕ, ∫ z, w z * gN N (x2 z, x1 z) ∂P =
      ∫ z, (∫ t, gN N (x2 z, t) * κ (x2 z) t) ∂P := by
    intro N
    have h := hκ (fun p => gN N p / ((N : ℝ) + 1)) ((hgNm N).div_const _) fun p => by
      rw [abs_div, abs_of_pos (hN1 N), div_le_one (hN1 N)]; exact hgNb N p
    simp only [mul_div_assoc', div_mul_eq_mul_div] at h
    simp_rw [integral_div] at h
    exact (div_left_inj₀ (hN1 N).ne').1 h
  have hL : Tendsto (fun N : ℕ => ∫ z, w z * gN N (x2 z, x1 z) ∂P) atTop
      (𝓝 (∫ z, w z * g (x2 z, x1 z) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |g (x2 z, x1 z)|)
      (fun N => (hwm.mul ((hgNm N).comp (hx2.prodMk hx1))).aestronglyMeasurable) hgi.abs
      (fun N => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      calc |w z| * |gN N (x2 z, x1 z)| ≤ 1 * |g (x2 z, x1 z)| :=
            mul_le_mul (hw z) (hgNa N _) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · exact (hgNt _).const_mul (w z)
  have hjm : ∀ N, Measurable (Function.uncurry fun z t => gN N (x2 z, t) * κ (x2 z) t) :=
    fun N => ((hgNm N).comp ((hx2.comp measurable_fst).prodMk measurable_snd)).mul
      (hκm.comp ((hx2.comp measurable_fst).prodMk measurable_snd))
  have hR : Tendsto (fun N : ℕ => ∫ z, (∫ t, gN N (x2 z, t) * κ (x2 z) t) ∂P) atTop
      (𝓝 (∫ z, (∫ t, g (x2 z, t) * κ (x2 z) t) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ∫ t, |g (x2 z, t) * κ (x2 z) t|)
      (fun N => ((hjm N).stronglyMeasurable.integral_prod_right).aestronglyMeasurable) hgκi
      (fun N => ?_) ?_
    · filter_upwards [hgκ] with z hz
      refine norm_integral_le_of_norm_le hz.abs (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgNa N _) (abs_nonneg _)
    · filter_upwards [hgκ] with z hz
      refine tendsto_integral_of_dominated_convergence (fun t => |g (x2 z, t) * κ (x2 z) t|)
        (fun N => (((hgNm N).comp (measurable_const.prodMk measurable_id)).mul
          (hκm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) hz.abs
        (fun N => Eventually.of_forall fun t => ?_)
        (Eventually.of_forall fun t => (hgNt _).mul_const _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgNa N _) (abs_nonneg _)
  exact tendsto_nhds_unique (hL.congr hN) hR

/-- **Integrability of kernel terms**: if `F(x₂)` is integrable and `G ∈ L¹`, then
`F(x₂) G((x₁ + ⟪x₂, θ⟫)/h)` is integrable when `x₁` has a conditional density bounded by `B`. -/
theorem integrable_kernel_mul {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {F : E → ℝ} (hFm : Measurable F) (hF : Integrable (fun z : Bool × ℝ × E => F z.2.2) P)
    {G : ℝ → ℝ} (hGm : Measurable G) (hG : Integrable G) (θ : E) {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : Bool × ℝ × E => F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h)) P := by
  have hi : Measurable fun v : E => ⟪v, θ⟫ := (continuous_id.inner continuous_const).measurable
  refine ⟨((hFm.comp (measurable_snd.comp measurable_snd)).mul (hGm.comp
    (((measurable_fst.comp measurable_snd).add (hi.comp (measurable_snd.comp
      measurable_snd))).div_const h))).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [eNorm_mul]
  refine lt_of_le_of_lt (lintegral_kernel_le hd hB hfB hFm.eNorm hGm.eNorm θ hh) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.hasFiniteIntegral)
    hF.hasFiniteIntegral

/-- `indexHess` evaluated at `(u, w)` under a bound on `κ′` at the band centre. -/
theorem indexHess_apply_of_bound [FiniteDimensional ℝ E] {Q : Measure E} {κ' : E → ℝ → ℝ}
    {θ0 : E} {η B' : ℝ} (hη : 0 < η) (hκ'm : Measurable (Function.uncurry κ'))
    (hmom : Integrable (fun v => ‖v‖ ^ 2) Q)
    (hb : ∀ᵐ v ∂Q, ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ → |κ' v t| ≤ B') (u w : E) :
    indexHess Q κ' θ0 u w = -∫ v, κ' v (-⟪v, θ0⟫) * (⟪v, u⟫ * ⟪v, w⟫) ∂Q := by
  have hint : Integrable (fun v => (-κ' v (-⟪v, θ0⟫)) • innerRankOne v) Q := by
    refine Integrable.mono' (hmom.const_mul B')
      ((measurable_inner_neg_comp hκ'm θ0).neg.aestronglyMeasurable.smul
        continuous_innerRankOne.aestronglyMeasurable) ?_
    filter_upwards [hb] with v hv
    rw [norm_smul, norm_innerRankOne, Real.norm_eq_abs, abs_neg]
    rcases eq_or_ne v 0 with h0 | h0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right (hv _ ?_) (by positivity)
      rw [neg_add_cancel, abs_zero]
      exact mul_pos hη (norm_pos_iff.2 h0)
  have hint2 : Integrable (fun v => ((-κ' v (-⟪v, θ0⟫)) • innerRankOne v) u) Q :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).integrable_comp hint
  rw [indexHess, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.integral_apply hint2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [innerRankOne_apply]

end Bias

/-! ### The mean of the estimator at `θ₀` -/

section Mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The bias step of Lemma MS** (Supplemental Material, p. 17): the mean of an entry of
`H̃^MS(θ₀)` converges to the corresponding entry of `−H_MS = D²M_MS(θ₀) = indexHess Q κ′ θ₀`
(sign convention: `H̃^MS` carries the leading minus sign),
`E[(2y − 1) K̇ₕ(x₁ + ⟪x₂, θ₀⟫) ⟪x₂, u⟫⟪x₂, w⟫] → indexHess Q κ′ θ₀ (u, w)` as `h ↓ 0`.

The paper writes the mean through `F_{u|x₁x₂}` and `f_{x₁|x₂}`; here it is written through the
signed conditional density `κ(v, t) = E[2y − 1 | x₁ = t, x₂ = v] f_{x₁|x₂}(t | v)`
(`HasSignedIndexDensity`), with `η_MS(v) = κ′(v, −⟪v, θ₀⟫)`. Conditions: `|κ| ≤ B_κ`; `κ(v, ·)`
differentiable with `|κ′| ≤ B_κ′` on the band `|t + ⟪v, θ₀⟫| < η‖v‖` (as in `IndexRegular`);
`E‖x₂‖² < ∞`; `x₁` has a conditional density bounded by `B`; `K̇` integrable with
`∫ K̇ = 0`, `∫ s K̇(s) ds = −1` and `s K̇(s)` integrable (Condition K (i)–(ii) without the
third moment and without `∫ s² K̇ = 0`, which only enter the rate of part (ii)). The paper's
dominated convergence step uses `S_F ≥ 1` bounded derivatives of `F_{u|x₁x₂}` and
`F_{x₁|x₂}`; here differentiability is needed only on the band, with the global bound on `κ`
controlling the kernel tails. The band conditions follow from Condition MS when `S_F ≥ 2`; with
`S_F = 1` (where the paper needs differentiability of `κ(v, ·)` only at the band centre) they are
an additional assumption, so the two sets of conditions are incomparable. -/
theorem tendsto_integral_msKernelWeight_mul {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      |κ' v t| ≤ Bκ')
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd1 : Integrable Kd)
    (hKdu : Integrable fun s => s * Kd s) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (u w : E) :
    Tendsto (fun n => ∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P) atTop
      (𝓝 (indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 u w)) := by
  set Q := P.map fun z : Bool × ℝ × E => z.2.2 with hQ
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ :=
    (continuous_id.inner continuous_const).measurable
  set cuw : E → ℝ := fun v => ⟪v, u⟫ * ⟪v, w⟫ with hcuw
  have hcm : Measurable cuw :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hcb : ∀ v, |cuw v| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := fun v => by
    simp only [hcuw, abs_mul]
    have h1 := abs_real_inner_le_norm v u
    have h2 := abs_real_inner_le_norm v w
    calc |⟪v, u⟫| * |⟪v, w⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hQ2 : Integrable (fun v : E => ‖v‖ ^ 2) Q :=
    (integrable_map_measure (by fun_prop) hx2m.aemeasurable).2 hx2
  have hQ1 : Integrable (fun v : E => ‖v‖) Q := by
    refine (hQ2.add (integrable_const 1)).mono' (by fun_prop)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_norm]
    show ‖v‖ ≤ ‖v‖ ^ 2 + 1
    nlinarith [sq_nonneg (‖v‖ - 1)]
  -- the slope integral
  set A : ℕ → E → ℝ := fun n v =>
    ∫ s, (κ v (-⟪v, θ0⟫ + h n * s) - κ v (-⟪v, θ0⟫)) / h n * Kd s with hA
  have hAm : ∀ n, Measurable (A n) := by
    intro n
    have hj : Measurable (Function.uncurry fun v s =>
        (κ v (-⟪v, θ0⟫ + h n * s) - κ v (-⟪v, θ0⟫)) / h n * Kd s) := by
      refine (((hκm.comp (measurable_fst.prodMk ((hi0.comp measurable_fst).neg.add
        (measurable_const.mul measurable_snd)))).sub (hκm.comp (measurable_fst.prodMk
          (hi0.comp measurable_fst).neg))).div_const _).mul (hKdm.comp measurable_snd)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  -- Step 1: the mean as an integral over the law of `x₂`
  have hstep1 : ∀ n, ∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P =
      ∫ v, A n v * cuw v ∂Q := by
    intro n
    have hn := hh0 n
    set g : E × ℝ → ℝ := fun p => cuw p.1 / h n ^ 2 * Kd ((p.2 + ⟪p.1, θ0⟫) / h n) with hg
    have hgm : Measurable g := (hcm.comp measurable_fst).div_const _ |>.mul
      (hKdm.comp ((measurable_snd.add (hi0.comp measurable_fst)).div_const _))
    have hlhs : ∀ z : Bool × ℝ × E, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) =
        boolSign z.1 * g (z.2.2, z.2.1) := fun z => by
      simp only [msKernelWeight, hg, hcuw]
      ring
    have hFi : Integrable (fun z : Bool × ℝ × E => cuw z.2.2 / h n ^ 2) P := by
      refine ((hx2.mul_const (‖u‖ * ‖w‖)).div_const (h n ^ 2)).mono'
        ((hcm.comp hx2m).div_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < h n ^ 2)]
      exact div_le_div_of_nonneg_right (hcb _) (by positivity)
    have hgi : Integrable (fun z : Bool × ℝ × E => g (z.2.2, z.2.1)) P :=
      integrable_kernel_mul hd hB hfB (hcm.div_const _) hFi hKdm hKd1 θ0 hn
    have hKt : ∀ a : ℝ, Integrable fun t => Kd ((t + a) / h n) := fun a =>
      (hKd1.comp_div hn.ne').comp_add_right a
    have hgκ : ∀ v : E, Integrable fun t => g (v, t) * κ v t := by
      intro v
      refine (((hKt ⟪v, θ0⟫).const_mul (cuw v / h n ^ 2)).abs.mul_const Bκ).mono'
        ((hgm.comp (measurable_const.prodMk measurable_id)).mul
          (hκm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
    have hint_abs : ∀ v : E, ∫ t, |g (v, t) * κ v t| ≤
        |cuw v| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
      intro v
      have hb : ∫ t, |cuw v / h n ^ 2 * Kd ((t + ⟪v, θ0⟫) / h n)| * Bκ =
          |cuw v| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
        rw [integral_mul_const, integral_eq_mul_integral_affine _ hn (-⟪v, θ0⟫)]
        have e : ∀ s, |cuw v / h n ^ 2 * Kd ((-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n)| =
            |cuw v| / h n ^ 2 * |Kd s| := fun s => by
          rw [show (-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n = s by field_simp; ring, abs_mul,
            abs_div, abs_of_pos (by positivity : 0 < h n ^ 2)]
        simp_rw [e]
        rw [integral_const_mul]
        ring
      rw [← hb]
      refine integral_mono (hgκ v).abs (((hKt _).const_mul _).abs.mul_const _) fun t => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hκB v t) (abs_nonneg _)
    have hgκi : Integrable (fun z : Bool × ℝ × E => ∫ t, |g (z.2.2, t) * κ z.2.2 t|) P := by
      have hjm : Measurable (Function.uncurry fun (z : Bool × ℝ × E) t =>
          |g (z.2.2, t) * κ z.2.2 t|) :=
        continuous_abs.measurable.comp
          ((hgm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)).mul
            (hκm.comp ((hx2m.comp measurable_fst).prodMk measurable_snd)))
      refine ((hx2.mul_const (‖u‖ * ‖w‖ / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|)))).mono'
        hjm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => abs_nonneg _)]
      refine (hint_abs _).trans (le_of_eq_of_le rfl ?_)
      have hBκ : 0 ≤ Bκ := (abs_nonneg _).trans (hκB 0 0)
      have hI : 0 ≤ h n * ∫ s, |Kd s| :=
        mul_nonneg hn.le (integral_nonneg fun s => abs_nonneg _)
      calc |cuw z.2.2| / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|)
          ≤ ‖z.2.2‖ ^ 2 * (‖u‖ * ‖w‖) / h n ^ 2 * Bκ * (h n * ∫ s, |Kd s|) := by
            gcongr; exact hcb _
        _ = _ := by ring
    have hext := HasSignedIndexDensity.integral_eq_of_integrable hκ
      ((measurable_of_countable boolSign).comp measurable_fst) (fun z => (abs_boolSign z.1).le)
      (measurable_fst.comp measurable_snd) hx2m hκm hgm hgi
      (Eventually.of_forall fun z => hgκ z.2.2) hgκi
    have hinner : ∀ v : E, ∫ t, g (v, t) * κ v t = A n v * cuw v := by
      intro v
      have hKk : Integrable fun s => κ v (-⟪v, θ0⟫ + h n * s) * Kd s := by
        refine (hKd1.abs.const_mul Bκ).mono' ((hκm.comp (measurable_const.prodMk
          (measurable_const.add (measurable_const.mul measurable_id)))).mul
          hKdm).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hκB _ _) (abs_nonneg _)
      rw [integral_eq_mul_integral_affine _ hn (-⟪v, θ0⟫)]
      have e1 : ∀ s, g (v, -⟪v, θ0⟫ + h n * s) * κ v (-⟪v, θ0⟫ + h n * s) =
          cuw v / h n ^ 2 * (κ v (-⟪v, θ0⟫ + h n * s) * Kd s) := fun s => by
        simp only [hg]
        rw [show (-⟪v, θ0⟫ + h n * s + ⟪v, θ0⟫) / h n = s by field_simp; ring]
        ring
      have e2 : ∀ s, (κ v (-⟪v, θ0⟫ + h n * s) - κ v (-⟪v, θ0⟫)) / h n * Kd s =
          (h n)⁻¹ * (κ v (-⟪v, θ0⟫ + h n * s) * Kd s) - (h n)⁻¹ * κ v (-⟪v, θ0⟫) * Kd s :=
        fun s => by ring
      simp_rw [e1]
      simp only [hA]
      simp_rw [e2]
      rw [integral_sub (hKk.const_mul _) (hKd1.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, hK0]
      field_simp
      ring
    rw [integral_congr_ae (Eventually.of_forall hlhs), hext]
    simp_rw [hinner]
    rw [hQ]
    exact (integral_map hx2m.aemeasurable ((hAm n).mul hcm).aestronglyMeasurable).symm
  -- Step 2: dominated convergence over the law of `x₂`
  set I1 : ℝ := ∫ s, |s * Kd s| with hI1
  have hI1n : 0 ≤ I1 := integral_nonneg fun s => abs_nonneg _
  have hlim : ∫ v, -κ' v (-⟪v, θ0⟫) * cuw v ∂Q = indexHess Q κ' θ0 u w := by
    rw [indexHess_apply_of_bound hη hκ'm hQ2 hbound' u w, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hcuw]
    ring
  rw [← hlim]
  refine (tendsto_integral_of_dominated_convergence (F := fun n v => A n v * cuw v)
    (fun v => (Bκ' * ‖v‖ ^ 2 + 2 * Bκ / η * ‖v‖) * I1 * (‖u‖ * ‖w‖))
    (fun n => ((hAm n).mul hcm).aestronglyMeasurable)
    (((hQ2.const_mul Bκ').add (hQ1.const_mul (2 * Bκ / η))).mul_const _ |>.mul_const _)
    (fun n => ?_) ?_).congr fun n => (hstep1 n).symm
  · filter_upwards [hderiv, hbound'] with v hdv hbv
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hcuw]
    have hρ : 0 < η * ‖v‖ := mul_pos hη (norm_pos_iff.2 hv)
    have hband : ∀ t, |t - -⟪v, θ0⟫| < η * ‖v‖ → |t + ⟪v, θ0⟫| < η * ‖v‖ := fun t ht => by
      rwa [sub_neg_eq_add] at ht
    have hsl := abs_slope_le_of_band hρ (hκB v) (fun t ht => hdv t (hband t ht))
      (fun t ht => hbv t (hband t ht)) (hh0 n)
    have hAb : |A n v| ≤ (Bκ' + 2 * Bκ / (η * ‖v‖)) * I1 := by
      rw [hI1, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Eventually.of_forall fun s => abs_nonneg _) (hKdu.abs.const_mul _)
        (Eventually.of_forall fun s => ?_))
      simp only
      rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hsl s) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    calc |A n v| * |cuw v| ≤ (Bκ' + 2 * Bκ / (η * ‖v‖)) * I1 * (‖v‖ ^ 2 * (‖u‖ * ‖w‖)) :=
          mul_le_mul hAb (hcb v) (abs_nonneg _) ((abs_nonneg _).trans hAb)
      _ = _ := by
          have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
          field_simp
  · filter_upwards [hderiv, hbound'] with v hdv hbv
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hcuw]
    have hρ : 0 < η * ‖v‖ := mul_pos hη (norm_pos_iff.2 hv)
    have hband : ∀ t, |t - -⟪v, θ0⟫| < η * ‖v‖ → |t + ⟪v, θ0⟫| < η * ‖v‖ := fun t ht => by
      rwa [sub_neg_eq_add] at ht
    have hc0 : |-⟪v, θ0⟫ + ⟪v, θ0⟫| < η * ‖v‖ := by rw [neg_add_cancel, abs_zero]; exact hρ
    have hκv : Measurable (κ v) := hκm.comp (measurable_const.prodMk measurable_id)
    have := tendsto_integral_slope_mul (φ := κ v) hκv (hdv _ hc0) hKdm hKdu hK1 hh0 hh
      (fun n => abs_slope_le_of_band hρ (hκB v) (fun t ht => hdv t (hband t ht))
        (fun t ht => hbv t (hband t ht)) (hh0 n))
    exact this.mul_const (cuw v)

end Mean

/-! ### Lemma MS (i) -/

section LemmaMS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- `lintegral_kernel_le` for real integrands: `E[F(x₂) G((x₁ + ⟪x₂, θ⟫)/h)] ≤ B h ∫ G · E F(x₂)`
for nonnegative measurable `F`, `G` with `F(x₂)` and `G` integrable. -/
theorem integral_kernel_le {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {F : E → ℝ} (hFm : Measurable F) (hF0 : ∀ v, 0 ≤ F v)
    (hF : Integrable (fun z : Bool × ℝ × E => F z.2.2) P)
    {G : ℝ → ℝ} (hGm : Measurable G) (hG0 : ∀ s, 0 ≤ G s) (hG : Integrable G) (θ : E) {h : ℝ}
    (hh : 0 < h) :
    ∫ z, F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h) ∂P ≤ B * h * (∫ s, G s) * ∫ z, F z.2.2 ∂P := by
  have hi := integrable_kernel_mul hd hB hfB hFm hF hGm hG θ hh
  have hnn : 0 ≤ᵐ[P] fun z : Bool × ℝ × E => F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h) :=
    Eventually.of_forall fun z => mul_nonneg (hF0 _) (hG0 _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable]
  have e : ∀ z : Bool × ℝ × E, ENNReal.ofReal (F z.2.2 * G ((z.2.1 + ⟪z.2.2, θ⟫) / h)) =
      ENNReal.ofReal (F z.2.2) * ENNReal.ofReal (G ((z.2.1 + ⟪z.2.2, θ⟫) / h)) := fun z =>
    ENNReal.ofReal_mul (hF0 _)
  simp_rw [e]
  have hl := lintegral_kernel_le hd hB hfB (F := fun v => ENNReal.ofReal (F v))
    hFm.ennreal_ofReal (G := fun s => ENNReal.ofReal (G s)) hGm.ennreal_ofReal θ hh
  rw [← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall hG0),
    ← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun z => hF0 _)] at hl
  refine (ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top).ne hl).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg hG0),
    ENNReal.toReal_ofReal (integral_nonneg fun z => hF0 _)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Markov's inequality for a sample average, real form: `μ(c < n⁻¹ ∑ᵢ F(Xᵢ)) ≤ E F / c`. -/
theorem measure_lt_sampleAvg_le_ofReal {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Z}
    (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    [IsProbabilityMeasure P] {F : Z → ℝ} (hF : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFi : Integrable F P) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    μ {ω | c < (n : ℝ)⁻¹ * ∑ i : Fin n, F (X i ω)} ≤ ENNReal.ofReal ((∫ z, F z ∂P) / c) := by
  refine (measure_lt_sampleAvg_le hX hlawn hF hF0 hn hc).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hc,
    ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall hF0)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The remainder step of Lemma MS, deterministic form**: under Condition K (iii),
`|K̇(s′) − K̇(s)| ≤ K̄(s)|s′ − s|`, the entries of `H̃^MS(θ)` and `H̃^MS(θ₀)` differ by at most
`‖u‖‖w‖‖θ − θ₀‖ h⁻³ n⁻¹ ∑ᵢ K̄((x₁ᵢ + ⟪x₂ᵢ, θ₀⟫)/h) ‖x₂ᵢ‖³`. -/
theorem abs_sampleAvg_msKernelWeight_sub_le {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h : ℝ} (hh : 0 < h) (θ θ0 u w : E)
    {n : ℕ} (x : Fin n → Bool × ℝ × E) :
    |(n : ℝ)⁻¹ * ∑ i, msKernelWeight Kd h θ (x i) * (⟪(x i).2.2, u⟫ * ⟪(x i).2.2, w⟫) -
        (n : ℝ)⁻¹ * ∑ i, msKernelWeight Kd h θ0 (x i) * (⟪(x i).2.2, u⟫ * ⟪(x i).2.2, w⟫)| ≤
      ‖u‖ * ‖w‖ * ‖θ - θ0‖ / h ^ 3 *
        ((n : ℝ)⁻¹ * ∑ i, Kbar (((x i).2.1 + ⟪(x i).2.2, θ0⟫) / h) * ‖(x i).2.2‖ ^ 3) := by
  have hK0 : ∀ s, 0 ≤ Kbar s := fun s => by
    have := (abs_nonneg _).trans (hK s (s + 1))
    simpa using this
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
  set C := ‖u‖ * ‖w‖ * ‖θ - θ0‖ / h ^ 3 with hC
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => C * (Kbar (((x i).2.1 + ⟪(x i).2.2, θ0⟫) / h) *
      ‖(x i).2.2‖ ^ 3)) fun i _ => ?_)) (by positivity)).trans (le_of_eq (by
        rw [← Finset.mul_sum]; ring))
  set v := (x i).2.2
  set a := (x i).2.1
  have hs : |(a + ⟪v, θ⟫) / h - (a + ⟪v, θ0⟫) / h| ≤ ‖v‖ * ‖θ - θ0‖ / h := by
    rw [← sub_div, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have : a + ⟪v, θ⟫ - (a + ⟪v, θ0⟫) = ⟪v, θ - θ0⟫ := by rw [inner_sub_right]; ring
    rw [this]
    exact abs_real_inner_le_norm _ _
  have hc : |⟪v, u⟫ * ⟪v, w⟫| ≤ ‖v‖ ^ 2 * (‖u‖ * ‖w‖) := by
    rw [abs_mul]
    calc |⟪v, u⟫| * |⟪v, w⟫| ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
          mul_le_mul (abs_real_inner_le_norm v u) (abs_real_inner_le_norm v w) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have hd : |msKernelWeight Kd h θ (x i) - msKernelWeight Kd h θ0 (x i)| ≤
      Kbar ((a + ⟪v, θ0⟫) / h) * (‖v‖ * ‖θ - θ0‖ / h) / h ^ 2 := by
    simp only [msKernelWeight]
    rw [← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos (by positivity : 0 < h ^ 2)]
    have hb : |boolSign (x i).1| ≤ 1 := (abs_boolSign _).le
    have h1 := (hK ((a + ⟪v, θ0⟫) / h) ((a + ⟪v, θ⟫) / h)).trans
      (mul_le_mul_of_nonneg_left hs (hK0 _))
    calc |boolSign (x i).1| * (|Kd ((a + ⟪v, θ⟫) / h) - Kd ((a + ⟪v, θ0⟫) / h)| / h ^ 2)
        ≤ 1 * (Kbar ((a + ⟪v, θ0⟫) / h) * (‖v‖ * ‖θ - θ0‖ / h) / h ^ 2) := by
          gcongr
      _ = _ := one_mul _
  rw [← sub_mul, abs_mul]
  calc |msKernelWeight Kd h θ (x i) - msKernelWeight Kd h θ0 (x i)| * |⟪v, u⟫ * ⟪v, w⟫|
      ≤ Kbar ((a + ⟪v, θ0⟫) / h) * (‖v‖ * ‖θ - θ0‖ / h) / h ^ 2 *
          (‖v‖ ^ 2 * (‖u‖ * ‖w‖)) :=
        mul_le_mul hd hc (abs_nonneg _) (by have := hK0 ((a + ⟪v, θ0⟫) / h); positivity)
    _ = C * (Kbar ((a + ⟪v, θ0⟫) / h) * ‖v‖ ^ 3) := by
        rw [hC]
        field_simp

end LemmaMS

/-! ### Lemma MS (i): consistency -/

section Consistency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `ab ≤ (a²/s + s b²)/2` for `s > 0`. -/
theorem mul_le_half_div_add_mul {a b s : ℝ} (hs : 0 < s) : a * b ≤ (a ^ 2 / s + s * b ^ 2) / 2 := by
  have e : (a ^ 2 / s + s * b ^ 2) / 2 - a * b = (a - s * b) ^ 2 / (2 * s) := by
    field_simp
    ring
  have : 0 ≤ (a - s * b) ^ 2 / (2 * s) := by positivity
  linarith

omit [FiniteDimensional ℝ E] in
theorem measurable_msKernelWeight {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (h : ℝ) (θ : E) :
    Measurable (msKernelWeight Kd h θ) := by
  have hi : Measurable fun v : E => ⟪v, θ⟫ := (continuous_id.inner continuous_const).measurable
  unfold msKernelWeight
  exact ((measurable_of_countable boolSign).comp measurable_fst).mul ((hKdm.comp
    (((measurable_fst.comp measurable_snd).add (hi.comp (measurable_snd.comp
      measurable_snd))).div_const h)).div_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The remainder step of Lemma MS on the event of bounded averages**: if
`‖θ − θ₀‖ ≤ C/ρ`, `n⁻¹ ∑ᵢ ‖x₂ᵢ‖² K̄ᵢ² ≤ C h` and `n⁻¹ ∑ᵢ ‖x₂ᵢ‖⁴ ≤ C` with `h = s²`, then the entries
of `H̃^MS(θ)` and `H̃^MS(θ₀)` differ by at most `‖u‖‖w‖ C² / (ρ h² s)`. -/
theorem abs_sampleAvg_msKernelWeight_sub_le_of_bounds {Kd Kbar : ℝ → ℝ}
    (hK : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) {h s : ℝ} (hs : 0 < s) (hhs : h = s ^ 2)
    (θ θ0 u w : E) {n : ℕ} (x : Fin n → Bool × ℝ × E) {C ρ : ℝ} (hρ : 0 < ρ)
    (hθ : ‖θ - θ0‖ ≤ C / ρ)
    (h1 : (n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 2 * Kbar (((x i).2.1 + ⟪(x i).2.2, θ0⟫) / h) ^ 2 ≤
      C * h)
    (h2 : (n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 4 ≤ C) :
    |(n : ℝ)⁻¹ * ∑ i, msKernelWeight Kd h θ (x i) * (⟪(x i).2.2, u⟫ * ⟪(x i).2.2, w⟫) -
        (n : ℝ)⁻¹ * ∑ i, msKernelWeight Kd h θ0 (x i) * (⟪(x i).2.2, u⟫ * ⟪(x i).2.2, w⟫)| ≤
      ‖u‖ * ‖w‖ * C ^ 2 / (ρ * (h ^ 2 * s)) := by
  have hh : 0 < h := by rw [hhs]; positivity
  have hK0 : ∀ t, 0 ≤ Kbar t := fun t => by
    have := (abs_nonneg _).trans (hK t (t + 1))
    simpa using this
  have hC : 0 ≤ C := (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
    positivity)).trans h2
  set k : Fin n → ℝ := fun i => Kbar (((x i).2.1 + ⟪(x i).2.2, θ0⟫) / h) with hk
  have havg : (n : ℝ)⁻¹ * ∑ i, k i * ‖(x i).2.2‖ ^ 3 ≤ C * s := by
    have hle : (n : ℝ)⁻¹ * ∑ i, k i * ‖(x i).2.2‖ ^ 3 ≤
        (n : ℝ)⁻¹ * ∑ i, ((‖(x i).2.2‖ ^ 2 * k i ^ 2) / s + s * ‖(x i).2.2‖ ^ 4) / 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      have := mul_le_half_div_add_mul (a := k i * ‖(x i).2.2‖) (b := ‖(x i).2.2‖ ^ 2) hs
      convert this using 1 <;> ring
    have heq : (n : ℝ)⁻¹ * ∑ i, ((‖(x i).2.2‖ ^ 2 * k i ^ 2) / s + s * ‖(x i).2.2‖ ^ 4) / 2 =
        (((n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 2 * k i ^ 2) / s +
          s * ((n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 4)) / 2 := by
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [heq] at hle
    refine hle.trans ?_
    have e1 : ((n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 2 * k i ^ 2) / s ≤ C * s := by
      rw [div_le_iff₀ hs]
      calc _ ≤ C * h := h1
        _ = C * s * s := by rw [hhs]; ring
    have e2 : s * ((n : ℝ)⁻¹ * ∑ i, ‖(x i).2.2‖ ^ 4) ≤ C * s := by
      rw [mul_comm C]; exact mul_le_mul_of_nonneg_left h2 hs.le
    linarith
  have hst : 0 ≤ (n : ℝ)⁻¹ * ∑ i, k i * ‖(x i).2.2‖ ^ 3 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hK0 _) (by positivity))
  refine (abs_sampleAvg_msKernelWeight_sub_le hK hh θ θ0 u w x).trans ?_
  have hb1 : ‖u‖ * ‖w‖ * ‖θ - θ0‖ / h ^ 3 ≤ ‖u‖ * ‖w‖ * (C / ρ) / h ^ 3 := by gcongr
  calc ‖u‖ * ‖w‖ * ‖θ - θ0‖ / h ^ 3 * ((n : ℝ)⁻¹ * ∑ i, k i * ‖(x i).2.2‖ ^ 3)
      ≤ ‖u‖ * ‖w‖ * (C / ρ) / h ^ 3 * (C * s) := mul_le_mul hb1 havg hst (by positivity)
    _ = ‖u‖ * ‖w‖ * C ^ 2 / (ρ * (h ^ 2 * s)) := by
        rw [hhs]
        field_simp

omit [FiniteDimensional ℝ E] in
/-- **The variance step of Lemma MS** (Supplemental Material, p. 18): an entry of the summand of
`H̃^MS(θ₀)` is in `L²` with second moment at most `B ∫K̇² E‖x₂‖⁴ (‖u‖‖w‖)² / h³`. -/
theorem memLp_msKernelWeight_mul_and_le {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P) {Kd : ℝ → ℝ}
    (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2) {h : ℝ} (hh : 0 < h)
    (θ0 u w : E) :
    MemLp (fun z : Bool × ℝ × E => msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) 2 P ∧
      ∫ z, (msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 ∂P ≤
        B * (∫ s, Kd s ^ 2) * (∫ z, ‖z.2.2‖ ^ 4 ∂P) * (‖u‖ * ‖w‖) ^ 2 / h ^ 3 := by
  set cu := ‖u‖ * ‖w‖ with hcu
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hn4m : Measurable fun v : E => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  set g : Bool × ℝ × E → ℝ := fun z => msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)
    with hg
  have hcm : Measurable fun v : E => ⟪v, u⟫ * ⟪v, w⟫ :=
    ((continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)).measurable
  have hgm : Measurable g := (measurable_msKernelWeight hKdm _ _).mul (hcm.comp hx2m)
  have hgsq : ∀ z, g z ^ 2 ≤ (‖z.2.2‖ ^ 4 * cu ^ 2 / h ^ 4) *
      Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2 := by
    intro z
    have hb : boolSign z.1 ^ 2 = 1 := by cases z.1 <;> simp [boolSign]
    have hc : (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ^ 2 ≤ (‖z.2.2‖ ^ 2 * cu) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul]
      calc |⟪z.2.2, u⟫| * |⟪z.2.2, w⟫| ≤ (‖z.2.2‖ * ‖u‖) * (‖z.2.2‖ * ‖w‖) :=
            mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) (by positivity)
        _ = _ := by rw [hcu]; ring
    have hh4 : 0 < h ^ 4 := by positivity
    simp only [hg, msKernelWeight]
    calc (boolSign z.1 * (Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h) / h ^ 2) *
          (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2
        = boolSign z.1 ^ 2 * Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2 / h ^ 4 *
          (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ^ 2 := by ring
      _ ≤ 1 * Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2 / h ^ 4 * (‖z.2.2‖ ^ 2 * cu) ^ 2 := by
          rw [hb]; gcongr
      _ = _ := by ring
  have hFv : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4 * cu ^ 2 / h ^ 4) P :=
    (hx4.mul_const _).div_const _
  have hgsqi : Integrable (fun z => (‖z.2.2‖ ^ 4 * cu ^ 2 / h ^ 4) *
      Kd ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2) P :=
    integrable_kernel_mul hd hB hfB ((hn4m.mul_const _).div_const _) hFv
      (hKdm.pow_const 2) hKd2 θ0 hh
  have hgL2 : MemLp g 2 P := by
    refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_
    refine hgsqi.mono' (hgm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hgsq z
  refine ⟨hgL2, ?_⟩
  refine (integral_mono ((memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hgL2)
    hgsqi hgsq).trans ?_
  refine (integral_kernel_le hd hB hfB ((hn4m.mul_const _).div_const _)
    (fun v => by positivity) hFv (hKdm.pow_const 2) (fun s => sq_nonneg _) hKd2 θ0
    hh).trans (le_of_eq ?_)
  rw [integral_div, integral_mul_const]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- **The variance step of Lemma MS in probability**: Chebyshev's inequality for an entry of
`H̃^MS(θ₀)`: `μ(ε ≤ |H̃^MS(θ₀)(u, w) − E|) ≤ B ∫K̇² E‖x₂‖⁴ (‖u‖‖w‖)² / (n h³ ε²)`. -/
theorem measure_abs_sampleAvg_msKernelWeight_sub_ge_le {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {Kd : ℝ → ℝ} (hKdm : Measurable Kd) (hKd2 : Integrable fun s => Kd s ^ 2) {h : ℝ}
    (hh : 0 < h) (θ0 u w : E) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    μ {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
        msKernelWeight Kd h θ0 (X i ω) * (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫) -
        ∫ z, msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P|} ≤
      ENNReal.ofReal (B * (∫ s, Kd s ^ 2) * (∫ z, ‖z.2.2‖ ^ 4 ∂P) * (‖u‖ * ‖w‖) ^ 2 /
        (n * h ^ 3 * ε ^ 2)) := by
  obtain ⟨hL2, hvar⟩ := memLp_msKernelWeight_mul_and_le hd hB hfB hx4 hKdm hKd2 hh θ0 u w
  have hgm : Measurable fun z : Bool × ℝ × E =>
      msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) :=
    (measurable_msKernelWeight hKdm _ _).mul
      ((((continuous_id.inner continuous_const).mul
        (continuous_id.inner continuous_const)).measurable).comp
          (measurable_snd.comp measurable_snd))
  refine (measure_abs_sampleAvg_sub_ge_le hX hlawn hgm hL2 hε hn).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  generalize B * (∫ s, Kd s ^ 2) * (∫ z, ‖z.2.2‖ ^ 4 ∂P) * (‖u‖ * ‖w‖) ^ 2 = V at hvar ⊢
  generalize ∫ z, (msKernelWeight Kd h θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫)) ^ 2 ∂P = I at hvar ⊢
  calc I / (n * ε ^ 2) ≤ V / h ^ 3 / (n * ε ^ 2) :=
        div_le_div_of_nonneg_right hvar (by positivity)
    _ = V / (n * h ^ 3 * ε ^ 2) := by field_simp

omit [FiniteDimensional ℝ E] in
/-- **The remainder event of Lemma MS in probability**: Markov's inequality for the average of
`‖x₂ᵢ‖² K̄((x₁ᵢ + ⟪x₂ᵢ, θ₀⟫)/h)²`: `μ(C h < ·) ≤ B ∫K̄² E‖x₂‖² / C`. -/
theorem measure_lt_sampleAvg_kbar_le {P : Measure (Bool × ℝ × E)}
    [IsProbabilityMeasure P] {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ v t, f v t ≤ B) (hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P)
    {Kbar : ℝ → ℝ} (hKbarm : Measurable Kbar) (hKbar2 : Integrable fun s => Kbar s ^ 2) {h : ℝ}
    (hh : 0 < h) (θ0 : E) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {C : ℝ} (hC : 0 < C) {n : ℕ} (hn : 0 < n) :
    μ {ω | C * h < (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖(X i ω).2.2‖ ^ 2 * Kbar (((X i ω).2.1 + ⟪(X i ω).2.2, θ0⟫) / h) ^ 2} ≤
      ENNReal.ofReal (B * (∫ s, Kbar s ^ 2) * (∫ z, ‖z.2.2‖ ^ 2 ∂P) / C) := by
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hi0 : Measurable fun v : E => ⟪v, θ0⟫ := (continuous_id.inner continuous_const).measurable
  have hF1m : Measurable fun z : Bool × ℝ × E =>
      ‖z.2.2‖ ^ 2 * Kbar ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2 :=
    (hn2m.comp hx2m).mul ((hKbarm.comp (((measurable_fst.comp measurable_snd).add
      (hi0.comp hx2m)).div_const _)).pow_const 2)
  have hF1i := integrable_kernel_mul hd hB hfB hn2m hx2 (hKbarm.pow_const 2) hKbar2 θ0 hh
  have hF1int := integral_kernel_le hd hB hfB hn2m (fun v => by positivity) hx2
    (hKbarm.pow_const 2) (fun s => sq_nonneg _) hKbar2 θ0 hh
  refine (measure_lt_sampleAvg_le_ofReal hX hlawn hF1m
    (fun z => mul_nonneg (by positivity) (sq_nonneg _)) hF1i hn (mul_pos hC hh)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  generalize ∫ s, Kbar s ^ 2 = IK at hF1int ⊢
  generalize ∫ z, ‖z.2.2‖ ^ 2 ∂P = m2 at hF1int ⊢
  generalize ∫ z, ‖z.2.2‖ ^ 2 * Kbar ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ^ 2 ∂P = I at hF1int ⊢
  calc I / (C * h) ≤ B * h * IK * m2 / (C * h) :=
        div_le_div_of_nonneg_right hF1int (by positivity)
    _ = B * IK * m2 / C := by field_simp

/-- **Lemma MS (i), entrywise** (Supplemental Material, pp. 17–18): under the conditions of
`tendstoOuterProb_msKernelHess`, for all `u, w ∈ E`, `H̃ₙ^MS(u, w) → H_MS(u, w)` in outer
probability, with `H_MS = −indexHess Q κ′ θ₀`. -/
theorem tendsto_measure_msKernelHess_apply (P : Measure (Bool × ℝ × E))
    [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      |κ' v t| ≤ Bκ')
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖)
    (u w : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε <
      |msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w -
        (-indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0) u w|}) atTop (𝓝 0) := by
  have hKdm : Measurable Kd := (continuous_of_abs_sub_le_mul hKbar).measurable
  have hx2m : Measurable fun z : Bool × ℝ × E => z.2.2 := measurable_snd.comp measurable_snd
  have hn2m : Measurable fun v : E => ‖v‖ ^ 2 := continuous_norm.measurable.pow_const 2
  have hn4m : Measurable fun v : E => ‖v‖ ^ 4 := continuous_norm.measurable.pow_const 4
  have hx2 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 2) P := by
    refine (hx4.add (integrable_const 1)).mono' (hn2m.comp hx2m).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    show ‖z.2.2‖ ^ 2 ≤ ‖z.2.2‖ ^ 4 + 1
    nlinarith [sq_nonneg (‖z.2.2‖ ^ 2 - 1)]
  have hbias := tendsto_integral_msKernelWeight_mul hd hB hfB hx2 hη hκ hκm hκ'm hκB hderiv
    hbound' hKdm hKd1 hKdu hK0 hK1 hh0 hh u w
  simp only [_root_.neg_apply, sub_neg_eq_add]
  generalize indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 u w = Hq at hbias ⊢
  -- opaque constants
  obtain ⟨cu, hcu⟩ : ∃ c : ℝ, ‖u‖ * ‖w‖ = c := ⟨_, rfl⟩
  have hcu0 : 0 ≤ cu := by rw [← hcu]; positivity
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ, B * (∫ s, Kbar s ^ 2) * (∫ z, ‖z.2.2‖ ^ 2 ∂P) = a := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [← hAdef]
    exact mul_nonneg (mul_nonneg hB (integral_nonneg fun s => sq_nonneg _))
      (integral_nonneg fun z => by positivity)
  obtain ⟨m4, hm4⟩ : ∃ a : ℝ, (∫ z, ‖z.2.2‖ ^ 4 ∂P) = a := ⟨_, rfl⟩
  have hm40 : 0 ≤ m4 := by rw [← hm4]; exact integral_nonneg fun z => by positivity
  obtain ⟨Cv, hCv⟩ : ∃ a : ℝ,
      B * (∫ s, Kd s ^ 2) * (∫ z, ‖z.2.2‖ ^ 4 ∂P) * (‖u‖ * ‖w‖) ^ 2 = a := ⟨_, rfl⟩
  refine MEstimators.tendsto_of_forall_eventually_le (μ := fun _ : ℕ => μ) fun e he => ?_
  have hδ0 : 0 < e / 4 := by positivity
  obtain ⟨K, hK⟩ := hrate (e / 4) hδ0
  obtain ⟨C, hC1, hCK, hCa, hCb⟩ : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ A / C ≤ e / 4 ∧ m4 / C ≤ e / 4 := by
    refine ⟨max K 1 + A / (e / 4) + m4 / (e / 4), ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ A / (e / 4) := by positivity
      have : 0 ≤ m4 / (e / 4) := by positivity
      linarith [le_max_right K 1]
    · have : 0 ≤ A / (e / 4) := by positivity
      have : 0 ≤ m4 / (e / 4) := by positivity
      linarith [le_max_left K 1]
    · have hpos : 0 < max K 1 + A / (e / 4) + m4 / (e / 4) := by
        have : 0 ≤ m4 / (e / 4) := by positivity
        have : 0 ≤ A / (e / 4) := by positivity
        linarith [le_max_right K 1]
      rw [div_le_iff₀ hpos]
      have h1 : A = A / (e / 4) * (e / 4) := by field_simp
      have : 0 ≤ m4 / (e / 4) := by positivity
      nlinarith [le_max_right K 1]
    · have hpos : 0 < max K 1 + A / (e / 4) + m4 / (e / 4) := by
        have : 0 ≤ m4 / (e / 4) := by positivity
        have : 0 ≤ A / (e / 4) := by positivity
        linarith [le_max_right K 1]
      rw [div_le_iff₀ hpos]
      have h1 : m4 = m4 / (e / 4) * (e / 4) := by field_simp
      have : 0 ≤ A / (e / 4) := by positivity
      nlinarith [le_max_right K 1]
  have hC0 : 0 < C := by linarith
  have E3 : ∀ᶠ n in atTop, |∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P -
      Hq| < ε / 3 := by
    have := (Metric.tendsto_nhds.1 hbias) (ε / 3) (by positivity)
    simpa [Real.dist_eq] using this
  have E4 : ∀ᶠ n in atTop, 3 * cu * C ^ 2 / ε + 1 ≤ r n * (h n ^ 2 * Real.sqrt (h n)) :=
    hrh.eventually_ge_atTop _
  have E5 : ∀ᶠ n : ℕ in atTop, Cv / (e / 4 * (ε / 3) ^ 2) ≤ (n : ℝ) * h n ^ 3 :=
    hnh.eventually_ge_atTop _
  filter_upwards [hK, eventually_gt_atTop 0, E3, E4, E5] with n h1 h2 h3 h4 h5
  have hn0 : 0 < h n := hh0 n
  have hsq : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 hn0
  have hD : 0 < h n ^ 2 * Real.sqrt (h n) := by positivity
  have hr0 : 0 < r n := by
    have : 0 < 3 * cu * C ^ 2 / ε + 1 := by positivity
    exact pos_of_mul_pos_left (lt_of_lt_of_le this h4) hD.le
  have hbnd : cu * C ^ 2 / (r n * (h n ^ 2 * Real.sqrt (h n))) ≤ ε / 3 := by
    rw [div_le_iff₀ (mul_pos hr0 hD)]
    have : 3 * cu * C ^ 2 / ε ≤ r n * (h n ^ 2 * Real.sqrt (h n)) := by linarith
    rw [div_le_iff₀ hε] at this
    nlinarith
  -- the four events
  have hmA2 := measure_lt_sampleAvg_kbar_le hd hB hfB hx2 hKbarm hKbar2 hn0 θ0 hX hlawn hC0 h2
  rw [hAdef] at hmA2
  have hmA3 := measure_lt_sampleAvg_le_ofReal hX hlawn (hn4m.comp hx2m)
    (fun z => pow_nonneg (norm_nonneg _) 4) hx4 h2 hC0
  have hm4' : ∫ z, ((fun v : E => ‖v‖ ^ 4) ∘ fun z : Bool × ℝ × E => z.2.2) z ∂P = m4 := hm4
  rw [hm4'] at hmA3
  have hmV := measure_abs_sampleAvg_msKernelWeight_sub_ge_le hd hB hfB hx4 hKdm hKd2 hn0 θ0 u w
    hX hlawn (show (0 : ℝ) < ε / 3 by positivity) h2
  rw [hCv] at hmV
  have hVle : Cv / (n * h n ^ 3 * (ε / 3) ^ 2) ≤ e / 4 := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h5
    nlinarith
  set A1 := {ω | K < |r n * ‖θhat n ω - θ0‖|} with hA1
  set A2 := {ω | C * h n < (n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖(X i ω).2.2‖ ^ 2 * Kbar (((X i ω).2.1 + ⟪(X i ω).2.2, θ0⟫) / h n) ^ 2} with hA2
  set A3 := {ω | C < (n : ℝ)⁻¹ * ∑ i : Fin n, ((fun v : E => ‖v‖ ^ 4) ∘
    fun z : Bool × ℝ × E => z.2.2) (X i ω)} with hA3
  set V := {ω | ε / 3 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
    msKernelWeight Kd (h n) θ0 (X i ω) * (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫) -
    ∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P|} with hV
  have hsub : {ω | ε < |msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w + Hq|} ⊆
      A1 ∪ A2 ∪ A3 ∪ V := by
    intro ω hω
    by_contra hcon
    simp only [hA1, hA2, hA3, hV, mem_union, not_or, mem_ofPred_eq, not_lt, not_le,
      Function.comp_apply] at hcon
    obtain ⟨⟨⟨ha1, ha2⟩, ha3⟩, hv⟩ := hcon
    have hθ : ‖θhat n ω - θ0‖ ≤ C / r n := by
      rw [le_div_iff₀ hr0, mul_comm]
      exact (le_abs_self _).trans (ha1.trans hCK)
    have hTdiff := abs_sampleAvg_msKernelWeight_sub_le_of_bounds hKbar hsq
      (Real.sq_sqrt hn0.le).symm (θhat n ω) θ0 u w (fun i : Fin n => X i ω) hr0 hθ ha2 ha3
    rw [hcu] at hTdiff
    rw [mem_ofPred_eq, msKernelHess_apply] at hω
    generalize (n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) (θhat n ω) (X i ω) *
      (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫) = T1 at hω hTdiff
    generalize (n : ℝ)⁻¹ * ∑ i : Fin n, msKernelWeight Kd (h n) θ0 (X i ω) *
      (⟪(X i ω).2.2, u⟫ * ⟪(X i ω).2.2, w⟫) = T0 at hv hTdiff
    generalize ∫ z, msKernelWeight Kd (h n) θ0 z * (⟪z.2.2, u⟫ * ⟪z.2.2, w⟫) ∂P = m at hv h3
    have hTd := hTdiff.trans hbnd
    have e1 : -T1 + Hq = -(T1 - Hq) := by ring
    rw [e1, abs_neg] at hω
    have ht1 := abs_sub_le T1 T0 Hq
    have ht2 := abs_sub_le T0 m Hq
    linarith
  calc μ {ω | ε < |msKernelHess Kd (h n) (θhat n ω) (fun i : Fin n => X i ω) u w + Hq|}
      ≤ μ (A1 ∪ A2 ∪ A3 ∪ V) := measure_mono hsub
    _ ≤ μ A1 + μ A2 + μ A3 + μ V := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4) +
        ENNReal.ofReal (e / 4) := by
        gcongr
        · exact hmA2.trans (ENNReal.ofReal_le_ofReal hCa)
        · exact hmA3.trans (ENNReal.ofReal_le_ofReal hCb)
        · exact hmV.trans (ENNReal.ofReal_le_ofReal hVle)
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by positivity) hδ0.le,
          ← ENNReal.ofReal_add (by positivity) hδ0.le]
        ring_nf

/-- **Lemma MS (i)** (Cattaneo, Jansson and Nagasawa (2020), Supplemental Material, p. 16, with
the proof on pp. 17–18): **consistency of the example-specific Hessian estimator**
`H̃ₙ^MS = −n⁻¹ ∑ᵢ (2yᵢ − 1) K̇ₕₙ(x₁ᵢ + ⟪x₂ᵢ, θ̂ₙ⟫) x₂ᵢx₂ᵢ′` (`msKernelHess`, p. 2212):
`H̃ₙ^MS →_P H_MS` in operator norm, in outer probability, where
`H_MS = −indexHess Q κ′ θ₀ = E[η_MS(x₂) x₂x₂′]`, `η_MS(v) = κ′(v, −⟪v, θ₀⟫)`, `Q` the law of `x₂`
(Corollary MS, p. 15; by `hasFDerivAt_indexGrad` this is `−D²M_MS(θ₀)` under `IndexRegular`).

**Setting.** `Xᵢ = (yᵢ, x₁ᵢ, x₂ᵢ)` i.i.d. with law `P` on `(Ω, μ)`, `x₂` in a finite-dimensional
inner product space `E` (the paper: `ℝᵈ`), and `θ̂ₙ` any estimator with
`rₙ‖θ̂ₙ − θ₀‖ = O*_P(1)` (`hrate`; for the maximum score estimator `rₙ = n^{1/3}`, Lemma A.3,
`tendstoOuterProb_and_boundedOuterProb_msVec`). `Kd` stands for `K̇`.

**Conditions.** Density: `x₁` has a conditional density given `x₂` bounded by `B` (`hd`, `hfB`;
Condition MS (ii)); the signed density `κ(v, t) = E[2y − 1 | x₁ = t, x₂ = v] f(t | v)`
(`hκ`), jointly measurable with `|κ| ≤ B_κ`, and `κ(v, ·)` differentiable with `|κ′| ≤ B_κ′`
on the band `|t + ⟪v, θ₀⟫| < η‖v‖` (`hderiv`, `hbound'`; these replace the `S_F ≥ 1` bounded
derivatives of Condition MS (i)–(ii) and are incomparable with them: they follow from
Condition MS when `S_F ≥ 2`, are an additional assumption when `S_F = 1`, and need neither
positivity nor continuity of the density nor continuity of `κ′(v, ·)`). Moments:
`E‖x₂‖⁴ < ∞` (`hx4`; the paper assumes
`E‖x₂‖⁶ < ∞`). Kernel (Condition K): `K̇`, `s K̇(s)` integrable, `K̇ ∈ L²`, `∫ K̇ = 0`,
`∫ s K̇(s) ds = −1`, and `|K̇(s′) − K̇(s)| ≤ K̄(s)|s′ − s|` for all `s, s′` with `K̄`
real-valued, measurable and in `L²` (Condition K (iii), for any such `K̄`, not only the smallest
one; `K̄` must be finite everywhere, while the paper allows `K̄ = ∞` on a null set). Bandwidth:
`hₙ > 0`, `hₙ → 0`, `n hₙ³ → ∞` (the paper's conditions) **and** `rₙ hₙ^{5/2} → ∞` (`hrh`).

**Deviation.** The extra bandwidth condition `rₙ hₙ^{5/2} → ∞` (for `rₙ = n^{1/3}`:
`n hₙ^{15/2} → ∞`, i.e. `hₙ ≫ n^{−2/15}`, which excludes the AMSE-optimal `hₙ ∝ n^{−1/7}` of
Lemma MS (ii)) replaces the paper's use of Pollard (1989, Theorem 4.2) for the remainder
`R_n^MS = o_P(1/√(nhₙ³))`: here the remainder is bounded directly by
`‖θ̂ₙ − θ₀‖ hₙ⁻³ n⁻¹ ∑ᵢ K̄ᵢ‖x₂ᵢ‖³ = O_P(rₙ⁻¹ hₙ^{−5/2})` (Markov's inequality, `E K̄ₕ² = O(h)`),
which needs no maximal inequality for the kernel class (the manageability bound for this class
with the `K̄`-based envelope under Condition K (iii) alone is not formalized), but is
`o_P(1)` only under the stronger bandwidth condition. The paper's statement `nhₙ³ → ∞` alone
is not reached. The mean step uses differentiability of `κ(v, ·)` on the band only, with the
global bound on `κ` controlling the kernel tails; Condition K (i)'s third moment and the third
condition of K (ii) (`∫ s² K̇ = 0`) are not used (they enter part (ii), `tendsto_msKernelHess_mse`).

**Literature input.** None.

**Non-vacuity.** `tendstoOuterProb_msKernelHess_msVecExample` (a law with `d = 2`, the biweight
kernel, `hₙ = n^{−1/16}`; `EmpiricalProcess.Literature.CubeRootMaxScoreKernelHessianBootstrap`). -/
theorem tendstoOuterProb_msKernelHess (P : Measure (Bool × ℝ × E)) [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx4 : Integrable (fun z : Bool × ℝ × E => ‖z.2.2‖ ^ 4) P)
    {κ κ' : E → ℝ → ℝ} {θ0 : E} {η Bκ Bκ' : ℝ} (hη : 0 < η)
    (hκ : HasSignedIndexDensity P (fun z => boolSign z.1) (fun z => z.2.1) (fun z => z.2.2) κ)
    (hκm : Measurable (Function.uncurry κ)) (hκ'm : Measurable (Function.uncurry κ'))
    (hκB : ∀ v t, |κ v t| ≤ Bκ)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      HasDerivAt (κ v) (κ' v t) t)
    (hbound' : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E => z.2.2), ∀ t, |t + ⟪v, θ0⟫| < η * ‖v‖ →
      |κ' v t| ≤ Bκ')
    {Kd Kbar : ℝ → ℝ} (hKd1 : Integrable Kd) (hKdu : Integrable fun s => s * Kd s)
    (hKd2 : Integrable fun s => Kd s ^ 2) (hK0 : ∫ s, Kd s = 0) (hK1 : ∫ s, s * Kd s = -1)
    (hKbar : ∀ s s', |Kd s' - Kd s| ≤ Kbar s * |s' - s|) (hKbarm : Measurable Kbar)
    (hKbar2 : Integrable fun s => Kbar s ^ 2)
    {h r : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 3) atTop atTop)
    (hrh : Tendsto (fun n => r n * (h n ^ 2 * Real.sqrt (h n))) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ => P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ => μ) fun n ω => r n * ‖θhat n ω - θ0‖) :
    TendstoOuterProb μ (fun n ω => msKernelHess Kd (h n) (θhat n ω) fun i : Fin n => X i ω)
      atTop fun _ => -indexHess (P.map fun z : Bool × ℝ × E => z.2.2) κ' θ0 := by
  exact tendstoOuterProb_bilin_of_entries (stdOrthonormalBasis ℝ E) fun k l ε hε =>
    tendsto_measure_msKernelHess_apply P hd hB hfB hx4 hη hκ hκm hκ'm hκB hderiv hbound' hKd1
      hKdu hKd2 hK0 hK1 hKbar hKbarm hKbar2 hh0 hh hnh hrh hX hlawn hrate _ _ hε

end Consistency

end CubeRoot

end EmpiricalProcess
