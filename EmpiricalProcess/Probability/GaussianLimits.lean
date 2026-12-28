/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.GaussianArgmax

/-!
# Almost sure limits of Gaussian variables and continuity of the covariance

An almost surely convergent sequence of real Gaussian random variables converges in `L²`, with
converging means and variances. This is formalized in two cases: an almost sure limit `0` after
deterministic shifts `c_n` (only the marginal laws Gaussian), and jointly Gaussian pairs
`(Y_n, Y)`. For a Gaussian process with almost surely continuous sample paths this gives
continuity of the covariance function `t ↦ cov(X_t, X_s)`, the step that van der Vaart
and Wellner (2023), proof of **Proposition A.2.25** (p. 616, "The function `β` is continuous by
assumption"), asserts without proof. With it the hypothesis `hcov` of
`GaussianArgmax.ae_eq_of_isMax_add` is removed.

## Main declarations

* `sq_covariance_le_mul_variance`: the Cauchy–Schwarz inequality
  `cov(Y, Z)² ≤ var Y · var Z`.
* `norm_integral_cexp_add_mul_I`: for a real Gaussian `Z` and a constant `c`,
  `|E exp(i (Z + c))| = exp(−var Z / 2)`.
* `tendsto_of_hasGaussianLaw_of_tendsto_ae`: **the main lemma (shift-to-`0` case).** If `Z_n`
  are real Gaussian variables and `c_n` constants with `Z_n + c_n → 0` almost surely, then
  `var Z_n → 0`, `E Z_n + c_n → 0` and `Z_n + c_n → 0` in `L²`.
* `tendsto_of_hasGaussianLaw_prod_of_tendsto_ae`: if `Y_n → Y` almost surely and each pair
  `(Y_n, Y)` is jointly Gaussian, then `Y_n → Y` in `L²`, `E Y_n → E Y` and `var Y_n → var Y`.
* `continuous_covariance_of_ae_continuous_add`: for a Gaussian process `X` on a sequential space
  and a deterministic `q` with `t ↦ X_t + q(t)` almost surely continuous, `t ↦ cov(X_t, X_s)` is
  continuous for every `s`.
* `GaussianArgmax.ae_eq_of_isMax_add'`, `GaussianArgmax.ae_eq_of_isMax'`,
  `GaussianArgmax.ae_upperSemicontinuous_and_lt_of_isMax'`: Proposition A.2.25 without `hcov`.

## Generality and conventions (the library's own)

* Only the marginal laws `Z_n` are Gaussian in the main lemma; the constants `c_n` are
  arbitrary (they need not converge). The proof uses characteristic functions: by dominated
  convergence `E exp(i(Z_n + c_n)) → 1`, while its modulus is `exp(−var Z_n / 2)`; the means then
  follow from convergence in probability and Chebyshev's inequality. This is the library's own
  argument; the book contains none.
* The characteristic-function argument above needs the shift-to-`0` form. For a non-zero
  limit `Y` the joint Gaussianity of `(Y_n, Y)` is assumed (`..._prod_...`), so that `Y_n − Y`
  is Gaussian. The general case, an arbitrary almost sure limit of marginally Gaussian `Y_n`, is
  also true (e.g. through uniform integrability of the Gaussian moments) but is not formalized.
* The index space of the process is any sequential space (in particular any first-countable
  space); the book's separable metric space is a special case.
-/

namespace EmpiricalProcess

namespace GaussianLimits

open MeasureTheory ProbabilityTheory Filter Topology Set Complex

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Cauchy–Schwarz for the covariance**: `cov(Y, Z)² ≤ var Y · var Z` for square-integrable
real random variables. -/
theorem sq_covariance_le_mul_variance [IsProbabilityMeasure P] {Y Z : Ω → ℝ} (hY : MemLp Y 2 P)
    (hZ : MemLp Z 2 P) : cov[Y, Z; P] ^ 2 ≤ Var[Y; P] * Var[Z; P] := by
  have key : ∀ x : ℝ, 0 ≤ Var[Y; P] * (x * x) + (2 * cov[Y, Z; P]) * x + Var[Z; P] := by
    intro x
    have h := variance_nonneg (fun ω => x * Y ω + Z ω) P
    rw [variance_fun_add (hY.const_mul x) hZ, variance_const_mul,
      covariance_const_mul_left] at h
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith

/-- The covariance with a fixed square-integrable variable tends to `0` when the variance does
(`sq_covariance_le_mul_variance`). -/
theorem tendsto_covariance_of_tendsto_variance [IsProbabilityMeasure P] {ι : Type*}
    {l : Filter ι} {Z : ι → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 P) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (h : Tendsto (fun i => Var[Z i; P]) l (𝓝 0)) :
    Tendsto (fun i => cov[Z i, Y; P]) l (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt (Var[Z i; P] * Var[Y; P])) l (𝓝 0) := by
    rw [show (0 : ℝ) = Real.sqrt (0 * Var[Y; P]) by simp]
    exact (Real.continuous_sqrt.tendsto _).comp (h.mul_const Var[Y; P])
  refine squeeze_zero_norm (fun i => ?_) hs
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_covariance_le_mul_variance (hZ i) hY)

/-- The modulus of the characteristic function at `1` of a shifted real Gaussian variable:
`|E exp(i (Z + c))| = exp(−var Z / 2)`. -/
theorem norm_integral_cexp_add_mul_I {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (c : ℝ) :
    ‖∫ ω, cexp (((Z ω + c : ℝ) : ℂ) * I) ∂P‖ = Real.exp (-(Var[Z; P] / 2)) := by
  have hP := hZ.isProbabilityMeasure
  have h1 : ∫ ω, cexp (((Z ω + c : ℝ) : ℂ) * I) ∂P =
      (∫ ω, cexp ((Z ω : ℂ) * I) ∂P) * cexp ((c : ℂ) * I) := by
    rw [← integral_mul_const]
    congr 1
    funext ω
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : ∫ ω, cexp ((Z ω : ℂ) * I) ∂P = charFun (P.map Z) 1 := by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    simp
  rw [h1, h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hZ.map_eq_gaussianReal,
    charFun_gaussianReal, Complex.norm_exp]
  congr 1
  simp [Real.coe_toNNReal _ (variance_nonneg _ _)]

/-- **Variances of an almost surely null Gaussian sequence tend to zero.** If `Z_n` are real
Gaussian variables and `c_n` constants with `Z_n + c_n → 0` almost surely, then `var Z_n → 0`.
By dominated convergence `E exp(i(Z_n + c_n)) → 1`, and its modulus is `exp(−var Z_n / 2)`
(`norm_integral_cexp_add_mul_I`). -/
theorem tendsto_variance_of_tendsto_ae {Z : ℕ → Ω → ℝ} (hZ : ∀ n, HasGaussianLaw (Z n) P)
    (c : ℕ → ℝ) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω + c n) atTop (𝓝 0)) :
    Tendsto (fun n => Var[Z n; P]) atTop (𝓝 0) := by
  have hP := (hZ 0).isProbabilityMeasure
  have hint : Tendsto (fun n => ∫ ω, cexp (((Z n ω + c n : ℝ) : ℂ) * I) ∂P) atTop
      (𝓝 (∫ _ω, cexp (((0 : ℝ) : ℂ) * I) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
    · have hm : AEMeasurable (fun ω => Z n ω + c n) P := (hZ n).aemeasurable.add_const _
      exact (Complex.measurable_exp.comp_aemeasurable
        ((Complex.measurable_ofReal.comp_aemeasurable hm).mul_const I)).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I _).le
    · filter_upwards [hlim] with ω hω
      exact ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp hω
  have hnorm := (continuous_norm.tendsto _).comp hint
  simp only [Function.comp_def, norm_integral_cexp_add_mul_I (hZ _)] at hnorm
  have h1 : ‖∫ _ω : Ω, cexp (((0 : ℝ) : ℂ) * I) ∂P‖ = 1 := by simp
  rw [h1] at hnorm
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
  simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
  have := hlog.const_mul (-2)
  simp only [mul_zero] at this
  refine this.congr fun n => ?_
  ring

/-- **The general lemma: an almost surely convergent sequence of Gaussian variables converges in
`L²`, with means and variances (shift-to-`0` case).** If `Z_n` are real Gaussian variables
(only the marginal laws are used) and `c_n` real constants with `Z_n + c_n → 0` almost surely,
then `var Z_n → 0`, `E Z_n + c_n → 0`, and `Z_n + c_n → 0` in `L²(P)`. The library's own result
(used for the continuity of `β` in the proof of Proposition A.2.25, p. 616). A non-zero limit is
covered for jointly Gaussian pairs by `tendsto_of_hasGaussianLaw_prod_of_tendsto_ae`; an
arbitrary almost sure limit of marginally Gaussian variables is not formalized. -/
theorem tendsto_of_hasGaussianLaw_of_tendsto_ae {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, HasGaussianLaw (Z n) P) (c : ℕ → ℝ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω + c n) atTop (𝓝 0)) :
    Tendsto (fun n => Var[Z n; P]) atTop (𝓝 0) ∧
      Tendsto (fun n => P[Z n] + c n) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, (Z n ω + c n) ^ 2 ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun ω => Z n ω + c n) 2 P) atTop (𝓝 0) := by
  have hP := (hZ 0).isProbabilityMeasure
  have hvar := tendsto_variance_of_tendsto_ae hZ c hlim
  have hL2 : ∀ n, MemLp (Z n) 2 P := fun n => (hZ n).memLp_two
  have hW2 : ∀ n, MemLp (fun ω => Z n ω + c n) 2 P := fun n => (hL2 n).add (memLp_const _)
  -- the means, through convergence in probability
  have hmean : Tendsto (fun n => P[Z n] + c n) atTop (𝓝 0) := by
    have hW : TendstoInMeasure P (fun n ω => Z n ω + c n) atTop 0 :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hW2 n).aestronglyMeasurable) hlim
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hA : Tendsto (fun n => P {ω | ε / 2 ≤ |Z n ω + c n|}) atTop (𝓝 0) := by
      have := (tendstoInMeasure_iff_dist.1 hW) (ε / 2) (by positivity)
      simpa [Real.dist_eq] using this
    have hB : Tendsto (fun n => P {ω | ε / 2 ≤ |Z n ω - P[Z n]|}) atTop (𝓝 0) := by
      have hr : Tendsto (fun n => ENNReal.ofReal (Var[Z n; P] / (ε / 2) ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (hvar.div_const ((ε / 2) ^ 2))
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
        (fun n => bot_le) (fun n => meas_ge_le_variance_div_sq (hL2 n) (by positivity))
    have hsum := hA.add hB
    rw [add_zero] at hsum
    filter_upwards [Filter.Tendsto.eventually_lt_const (show (0 : ENNReal) < 1 from one_pos) hsum]
      with n hn
    rw [Real.dist_eq, sub_zero]
    by_contra hge
    rw [not_lt] at hge
    have hcover : (univ : Set Ω) ⊆
        {ω | ε / 2 ≤ |Z n ω + c n|} ∪ {ω | ε / 2 ≤ |Z n ω - P[Z n]|} := by
      intro ω _
      by_contra hω
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hω
      obtain ⟨h1, h2⟩ := hω
      rw [abs_lt] at h1 h2
      rcases le_abs'.1 hge with h | h <;> linarith
    have : (1 : ENNReal) ≤ P {ω | ε / 2 ≤ |Z n ω + c n|} + P {ω | ε / 2 ≤ |Z n ω - P[Z n]|} :=
      calc (1 : ENNReal) = P univ := measure_univ.symm
        _ ≤ _ := measure_mono hcover
        _ ≤ _ := measure_union_le _ _
    exact absurd hn (not_lt.2 this)
  -- the second moments
  have hsq : ∀ n, ∫ ω, (Z n ω + c n) ^ 2 ∂P = Var[Z n; P] + (P[Z n] + c n) ^ 2 := by
    intro n
    have h := variance_eq_sub (hW2 n)
    have hE : P[fun ω => Z n ω + c n] = P[Z n] + c n := by
      rw [integral_add ((hL2 n).integrable one_le_two) (integrable_const _)]
      simp
    rw [variance_add_const (hL2 n).aestronglyMeasurable, hE] at h
    have h2 : P[(fun ω => Z n ω + c n) ^ 2] = ∫ ω, (Z n ω + c n) ^ 2 ∂P := rfl
    linarith
  have hsqT : Tendsto (fun n => ∫ ω, (Z n ω + c n) ^ 2 ∂P) atTop (𝓝 0) := by
    simp_rw [hsq]
    simpa using hvar.add (hmean.pow 2)
  refine ⟨hvar, hmean, hsqT, ?_⟩
  have heq : ∀ n, eLpNorm (fun ω => Z n ω + c n) 2 P =
      ENNReal.ofReal ((∫ ω, (Z n ω + c n) ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
    intro n
    rw [(hW2 n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [heq]
  have := ENNReal.tendsto_ofReal
    (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)).tendsto 0).comp hsqT)
  simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using this

/-- **Almost sure convergence of jointly Gaussian pairs implies `L²` convergence.** If
`Y_n → Y` almost surely and each pair `(Y_n, Y)` is jointly Gaussian (e.g. `Y_n = X_{t_n}`,
`Y = X_t` for a Gaussian process `X`), then `Y_n → Y` in `L²(P)`, `E Y_n → E Y` and
`var Y_n → var Y`. The library's own result. -/
theorem tendsto_of_hasGaussianLaw_prod_of_tendsto_ae {Y : ℕ → Ω → ℝ} {Y' : Ω → ℝ}
    (hY : ∀ n, HasGaussianLaw (fun ω => (Y n ω, Y' ω)) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω))) :
    Tendsto (fun n => eLpNorm (fun ω => Y n ω - Y' ω) 2 P) atTop (𝓝 0) ∧
      Tendsto (fun n => P[Y n]) atTop (𝓝 P[Y']) ∧
      Tendsto (fun n => Var[Y n; P]) atTop (𝓝 Var[Y'; P]) := by
  have hP := (hY 0).isProbabilityMeasure
  have hZ : ∀ n, HasGaussianLaw (fun ω => Y n ω - Y' ω) P := fun n => (hY n).fun_sub
  have hY'2 : MemLp Y' 2 P := (hY 0).snd.memLp_two
  have hYn2 : ∀ n, MemLp (Y n) 2 P := fun n => (hY n).fst.memLp_two
  obtain ⟨hv, hm, -, hL⟩ := tendsto_of_hasGaussianLaw_of_tendsto_ae hZ (fun _ => 0) (by
    filter_upwards [hlim] with ω hω
    simpa using hω.sub_const (Y' ω))
  refine ⟨by simpa using hL, ?_, ?_⟩
  · have h : ∀ n, P[Y n] = (P[fun ω => Y n ω - Y' ω] + 0) + P[Y'] := by
      intro n
      rw [integral_sub ((hYn2 n).integrable one_le_two) (hY'2.integrable one_le_two)]
      ring
    simp_rw [h]
    simpa using hm.add_const P[Y']
  · have h : ∀ n, Var[Y n; P] = Var[fun ω => Y n ω - Y' ω; P] +
        2 * cov[fun ω => Y n ω - Y' ω, Y'; P] + Var[Y'; P] := by
      intro n
      rw [← variance_fun_add (hZ n).memLp_two hY'2]
      congr 1
      funext ω
      ring
    have hc := tendsto_covariance_of_tendsto_variance (fun n => (hZ n).memLp_two) hY'2 hv
    simp_rw [h]
    simpa using (hv.add (hc.const_mul 2)).add_const Var[Y'; P]

/-- **Continuity of the covariance of a Gaussian process with almost surely continuous paths.**
Let `X` be a Gaussian process (Mathlib's `IsGaussianProcess`, not necessarily centered) indexed by
a sequential space `T` (e.g. any first-countable space), and
`q : T → ℝ` deterministic with `t ↦ X_t + q(t)` almost surely continuous. Then
`t ↦ cov(X_t, X_s)` is continuous for every `s`. This is the continuity of `β` that the proof of
Proposition A.2.25 (p. 616) takes "by assumption". Along `t_n → t`, `Z_n = X_{t_n} − X_t` is
Gaussian with `Z_n + (q(t_n) − q(t)) → 0` almost surely, so `var Z_n → 0`
(`tendsto_of_hasGaussianLaw_of_tendsto_ae`) and `cov(Z_n, X_s) → 0` by Cauchy–Schwarz. -/
theorem continuous_covariance_of_ae_continuous_add {T : Type*} [TopologicalSpace T]
    [SequentialSpace T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (q : T → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω + q t) (s : T) :
    Continuous fun t => cov[X t, X s; P] := by
  have hP := hX.isProbabilityMeasure
  have hL2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.hasGaussianLaw_eval t).memLp_two
  rw [continuous_iff_seqContinuous]
  intro u t hu
  have hZ : ∀ n, HasGaussianLaw (fun ω => X (u n) ω - X t ω) P := fun n =>
    hX.hasGaussianLaw_fun_sub
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => (X (u n) ω - X t ω) + (q (u n) - q t)) atTop
      (𝓝 0) := by
    filter_upwards [hcont] with ω hω
    have h := ((hω.tendsto t).comp hu).sub_const (X t ω + q t)
    rw [sub_self] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    ring
  have hv := (tendsto_of_hasGaussianLaw_of_tendsto_ae hZ (fun n => q (u n) - q t) hlim).1
  have hc := tendsto_covariance_of_tendsto_variance (fun n => (hZ n).memLp_two) (hL2 s) hv
  have h := hc.add_const cov[X t, X s; P]
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [covariance_fun_sub_left (hL2 _) (hL2 t) (hL2 s), Function.comp_apply]
  ring

/-- `continuous_covariance_of_ae_continuous_add` with `q = 0`. -/
theorem continuous_covariance_of_ae_continuous {T : Type*} [TopologicalSpace T]
    [SequentialSpace T] {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω) (s : T) :
    Continuous fun t => cov[X t, X s; P] :=
  continuous_covariance_of_ae_continuous_add hX (fun _ => 0) (by simpa using hcont) s

end GaussianLimits

namespace GaussianArgmax

open MeasureTheory ProbabilityTheory

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Proposition A.2.25, general form** (p. 616), without the covariance hypothesis:
`ae_eq_of_isMax_add` with `hcov` derived from almost sure continuity of `X + q`
(`GaussianLimits.continuous_covariance_of_ae_continuous_add`). For a Gaussian process `X` on a
second-countable space and a deterministic `q` with `X + q` almost surely continuous and
`var(X_s − X_t) ≠ 0` for `s ≠ t`, almost surely any two points of maximum of `X + q`
coincide. -/
theorem ae_eq_of_isMax_add' [TopologicalSpace T] [SecondCountableTopology T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (q : T → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω + q t)
    (hvar : ∀ s t, s ≠ t → Var[X s - X t; P] ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t₀ t₁, (∀ t, X t ω + q t ≤ X t₀ ω + q t₀) →
      (∀ t, X t ω + q t ≤ X t₁ ω + q t₁) → t₀ = t₁ :=
  ae_eq_of_isMax_add hX q hcont
    (GaussianLimits.continuous_covariance_of_ae_continuous_add hX q hcont) hvar

/-- **Proposition A.2.25** (p. 616), the book's form without the covariance hypothesis: a
Gaussian process with almost surely continuous sample paths on a second-countable space (e.g. a
separable metric space) and `var(X_s − X_t) ≠ 0` for `s ≠ t` has almost every sample path
achieving its supremum at most at one point. -/
theorem ae_eq_of_isMax' [TopologicalSpace T] [SecondCountableTopology T] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hcont : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    (hvar : ∀ s t, s ≠ t → Var[X s - X t; P] ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t₀ t₁, (∀ t, X t ω ≤ X t₀ ω) → (∀ t, X t ω ≤ X t₁ ω) → t₀ = t₁ :=
  ae_eq_of_isMax hX hcont (GaussianLimits.continuous_covariance_of_ae_continuous hX hcont) hvar

/-- `ae_upperSemicontinuous_and_lt_of_isMax` without the covariance hypothesis (derived from
almost sure continuity of `G + q`): the uniqueness hypothesis `hpath` of
`Statistics/ArgmaxLimits.lean` for a Gaussian process plus a deterministic drift. -/
theorem ae_upperSemicontinuous_and_lt_of_isMax' [TopologicalSpace T]
    [SecondCountableTopology T] {G : Ω → T → ℝ} (hG : IsGaussianProcess (fun t ω => G ω t) P)
    (q : T → ℝ) (hcont : ∀ᵐ ω ∂P, Continuous fun t => G ω t + q t)
    (hvar : ∀ s t, s ≠ t → Var[fun ω => G ω s - G ω t; P] ≠ 0) {hl : Ω → T}
    (hmax : ∀ᵐ ω ∂P, ∀ t, G ω t + q t ≤ G ω (hl ω) + q (hl ω)) :
    ∀ᵐ ω ∂P, UpperSemicontinuous (fun t => G ω t + q t) ∧
      ∀ t, t ≠ hl ω → G ω t + q t < G ω (hl ω) + q (hl ω) :=
  ae_upperSemicontinuous_and_lt_of_isMax hG q hcont
    (GaussianLimits.continuous_covariance_of_ae_continuous_add hG q hcont) hvar hmax

end GaussianArgmax

end EmpiricalProcess
