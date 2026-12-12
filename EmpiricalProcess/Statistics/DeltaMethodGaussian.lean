/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.LInfty
import EmpiricalProcess.Statistics.DeltaMethodUniform
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Gaussian limits in `ℓ^∞(T)` (§3.10.2)

van der Vaart and Wellner, *Weak Convergence and Empirical Processes*, 2nd ed. (2023), §3.10.2,
Lemma 3.10.8 (p. 522, proof pp. 522–523): a tight Borel measurable map `X` into `ℓ^∞(T)` whose
finite-dimensional marginals are multivariate normal has a Gaussian law, i.e. `φ(X)` is normal
for every continuous linear map `φ` from `ℓ^∞(T)` into a normed space.

## Main declarations

* `hasGaussianLaw_map_of_isGaussianProcess` (**Lemma 3.10.8**), its real-valued core
  `hasGaussianLaw_comp_of_isGaussianProcess`, and the law form
  `isGaussian_map_of_isGaussianProcess` (the law of `X` is Gaussian in the sense of p. 522);
  the approximation step `exists_finRangeExtend_tendsto_ae` and its consequence
  `aemeasurable_of_isGaussianProcess`.
* `hasGaussianLaw_of_tendsto_ae`: almost sure limits of real normal variables are normal
  (possibly degenerate), through `exists_charFun_gaussianReal_eq_of_tendsto` (pointwise limits of
  normal characteristic functions that are continuous at `0` are normal characteristic
  functions).
* `exists_finiteRange_near_of_isCompact`: on a compact subset of `ℓ^∞(T)`, `z ↦ z ∘ σ` with a
  finite-range `σ : T → T` approximates the identity uniformly; `finRangeExtend` writes `z ∘ σ`
  as a continuous linear image of finitely many coordinates of `z`.
* A non-vacuity example: `X(ω) = ω z₀` under `N(0, 1)`.

## Conventions

* `ℓ^∞(T)` is `LInf T` with its Borel σ-field. Gaussian laws are Mathlib's: `IsGaussian` (every
  continuous linear functional has a law `gaussianReal m v`, the book's definition on p. 522;
  `v = 0`, the point mass, is allowed) and `HasGaussianLaw`. "Multivariately normally distributed
  marginals" is Mathlib's `IsGaussianProcess` for the coordinate process `t ↦ X(·)(t)`. Tightness
  is `∀ ε > 0, ∃` compact `C` with `P(X ∉ C) ≤ ε`.

## Deviations

* The book's proof goes through Lemma 1.5.9 (a semimetric making `T` totally bounded with almost
  all sample paths uniformly continuous), the completion of `T` and a Riesz representation of
  `φ` by a signed measure, followed by a discretization. Here none of these is used: for compacts
  `C_k` with `P(X ∉ C_k) ≤ 2^{-k}`, `exists_finiteRange_near_of_isCompact` gives finite-range
  maps `σ_k` with `‖z ∘ σ_k − z‖ ≤ 1/(k+1)` on `C_k`; then `φ(X ∘ σ_k)` is a linear function of
  finitely many coordinates of `X`, hence normal, and `φ(X ∘ σ_k) → φ(X)` almost surely by the
  Borel–Cantelli lemma.
* The book's last step ("Since `φ_m(X)` is normally distributed by assumption, so is `φ(X)`")
  uses without proof that almost sure limits of normal variables are normal; this is proved here
  (`hasGaussianLaw_of_tendsto_ae`).
* The target `E` is any real normed space (the book: a Banach space).
* Borel measurability of `X` is not assumed: `X` is an almost sure limit of continuous images of
  finitely many coordinates, so it is a.e. measurable (`aemeasurable_of_isGaussianProcess`).

## Not formalized

The mean and covariance formulas through Fubini's theorem after the lemma (p. 523).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Complex ProbabilityTheory
open scoped NNReal ENNReal

section CharFunLimit

/-- Pointwise limits of Gaussian characteristic functions: if the characteristic functions of
`N(m_k, v_k)` converge pointwise to a function `ψ` continuous at `0`, then `ψ` is the
characteristic function of some `N(M, V)`. -/
theorem exists_charFun_gaussianReal_eq_of_tendsto {m : ℕ → ℝ} {v : ℕ → ℝ≥0} {ψ : ℝ → ℂ}
    (hψ : ContinuousAt ψ 0)
    (hlim : ∀ t, Tendsto (fun k => charFun (gaussianReal (m k) (v k)) t) atTop (𝓝 (ψ t))) :
    ∃ (M : ℝ) (V : ℝ≥0), ∀ t, ψ t = charFun (gaussianReal M V) t := by
  have hψ0 : ψ 0 = 1 :=
    tendsto_nhds_unique (hlim 0) ((tendsto_const_nhds (x := (1 : ℂ))).congr fun k => by simp)
  simp only [charFun_gaussianReal] at hlim ⊢
  -- (a) the variances converge
  obtain ⟨t₀, ht₀, hψt₀⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ 1 / 2 < ‖ψ t₀‖ := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖ψ t - 1‖ < 1 / 2 := by
      have := hψ.eventually (Metric.ball_mem_nhds (ψ 0) (by norm_num : (0 : ℝ) < 1 / 2))
      simpa [hψ0, dist_eq_norm] using this
    obtain ⟨t₀, ht, ht₀⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ ∧ t ∈ Ioi 0).exists
    refine ⟨t₀, ht₀, ?_⟩
    have := norm_sub_norm_le (1 : ℂ) (ψ t₀)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hnorm : ∀ k, ‖cexp (t₀ * m k * I - (v k : ℂ) * t₀ ^ 2 / 2)‖ =
      Real.exp (-((v k : ℝ) * t₀ ^ 2 / 2)) := by
    intro k
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.sub_re, Complex.mul_re, pow_two]
  have hexp : Tendsto (fun k => Real.exp (-((v k : ℝ) * t₀ ^ 2 / 2))) atTop (𝓝 ‖ψ t₀‖) := by
    simpa [hnorm] using (hlim t₀).norm
  have hψpos : 0 < ‖ψ t₀‖ := by linarith
  have hlog := (Real.continuousAt_log hψpos.ne').tendsto.comp hexp
  simp only [Function.comp_def, Real.log_exp] at hlog
  set V₀ : ℝ := -2 * Real.log ‖ψ t₀‖ / t₀ ^ 2 with hV₀
  have hv : Tendsto (fun k => (v k : ℝ)) atTop (𝓝 V₀) := by
    have := hlog.const_mul (-2 / t₀ ^ 2)
    have ht2 : t₀ ^ 2 ≠ 0 := by positivity
    convert this using 2
    · field_simp
    · rw [hV₀]; ring
  have hV0 : 0 ≤ V₀ := ge_of_tendsto' hv fun k => (v k).2
  -- (b) the phases converge
  set χ : ℝ → ℂ := fun t => ψ t * cexp ((V₀ : ℂ) * t ^ 2 / 2) with hχ
  have he : ∀ t : ℝ, Tendsto (fun k => cexp (t * m k * I)) atTop (𝓝 (χ t)) := by
    intro t
    have h2 : Tendsto (fun k => cexp (((v k : ℝ) : ℂ) * t ^ 2 / 2)) atTop
        (𝓝 (cexp ((V₀ : ℂ) * t ^ 2 / 2))) := by
      refine (Complex.continuous_exp.tendsto _).comp ?_
      exact ((continuous_ofReal.tendsto _).comp hv).mul_const _ |>.div_const _
    refine ((hlim t).mul h2).congr fun k => ?_
    rw [← Complex.exp_add]
    congr 1
    ring
  have hχ0 : χ 0 = 1 := by simp [hχ, hψ0]
  have hχc : ContinuousAt χ 0 := by
    refine hψ.mul ?_
    exact (Complex.continuous_exp.comp (by fun_prop)).continuousAt
  -- (c) the means are eventually bounded
  obtain ⟨s, hs, hχs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ t ∈ Icc (0 : ℝ) s, ‖χ t - 1‖ ≤ 1 / 2 := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖χ t - 1‖ < 1 / 2 := by
      have := hχc.eventually (Metric.ball_mem_nhds (χ 0) (by norm_num : (0 : ℝ) < 1 / 2))
      simpa [hχ0, dist_eq_norm] using this
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, fun t ht => (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hint : Tendsto (fun k => ∫ t in (0 : ℝ)..s, (cexp (t * m k * I) - 1)) atTop
      (𝓝 (∫ t in (0 : ℝ)..s, (χ t - 1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
      (Eventually.of_forall fun k => (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun k => Eventually.of_forall fun t _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun t _ => (he t).sub_const 1)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    simp
    norm_num
  have hχint : ‖∫ t in (0 : ℝ)..s, (χ t - 1)‖ ≤ 1 / 2 * s := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (C := 1 / 2) (f := fun t => χ t - 1) fun t ht => hχs t (by
        rw [uIoc_of_le hs.le] at ht; exact Ioc_subset_Icc_self ht)
    rwa [sub_zero, abs_of_pos hs] at this
  have hbd : ∀ᶠ k in atTop, m k ∈ Icc (-(8 / s)) (8 / s) := by
    filter_upwards [(hint.norm).eventually (gt_mem_nhds (show
      ‖∫ t in (0 : ℝ)..s, (χ t - 1)‖ < 3 / 4 * s by linarith))] with k hk
    have hsplit : ∫ t in (0 : ℝ)..s, (cexp (t * m k * I) - 1) =
        (∫ t in (0 : ℝ)..s, cexp (t * m k * I)) - s := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const]
      simp
    rw [hsplit] at hk
    have hlow : s / 4 < ‖∫ t in (0 : ℝ)..s, cexp (t * m k * I)‖ := by
      have := norm_sub_norm_le (s : ℂ) ((s : ℂ) - ∫ t in (0 : ℝ)..s, cexp (t * m k * I))
      rw [sub_sub_cancel, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hs.le] at this
      linarith
    rw [mem_Icc, ← abs_le]
    by_cases hm0 : m k = 0
    · rw [hm0, abs_zero]; positivity
    have hc : (m k : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hm0) I_ne_zero
    have heq : ∫ t in (0 : ℝ)..s, cexp (t * m k * I) =
        (cexp ((m k : ℂ) * I * s) - cexp ((m k : ℂ) * I * (0 : ℝ))) / ((m k : ℂ) * I) := by
      rw [← integral_exp_mul_complex hc]
      congr 1; funext t; congr 1; ring
    have hup : ‖∫ t in (0 : ℝ)..s, cexp (t * m k * I)‖ ≤ 2 / |m k| := by
      rw [heq, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      rw [Complex.norm_exp, Complex.norm_exp]
      simp
      norm_num
    have hpos : 0 < |m k| := abs_pos.2 hm0
    have : s / 4 < 2 / |m k| := hlow.trans_le hup
    rw [lt_div_iff₀ hpos] at this
    rw [le_div_iff₀ hs]
    nlinarith
  -- (d) a convergent subsequence of the means
  obtain ⟨M, -, φ, hφ, hMφ⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_Icc (-(8 / s)) (8 / s))
    hbd.frequently
  refine ⟨M, ⟨V₀, hV0⟩, fun t => tendsto_nhds_unique ((hlim t).comp hφ.tendsto_atTop) ?_⟩
  refine (Complex.continuous_exp.tendsto _).comp ?_
  have h1 : Tendsto (fun j => ((m (φ j) : ℝ) : ℂ)) atTop (𝓝 (M : ℂ)) :=
    (continuous_ofReal.tendsto _).comp hMφ
  have h2 : Tendsto (fun j => (((v (φ j) : ℝ≥0) : ℝ) : ℂ)) atTop (𝓝 (V₀ : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (hv.comp hφ.tendsto_atTop)
  have := ((h1.const_mul (t : ℂ)).mul_const I).sub ((h2.mul_const ((t : ℂ) ^ 2)).div_const 2)
  exact this

/-- **Almost sure limits of real Gaussian variables are Gaussian.** If `Y_k` has a normal law
for every `k` and `Y_k → Y` almost surely, then `Y` has a normal law
(possibly degenerate). Proof: the characteristic functions converge by dominated convergence,
and `exists_charFun_gaussianReal_eq_of_tendsto` identifies the limit. -/
theorem hasGaussianLaw_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {Y₀ : Ω → ℝ} (hY : ∀ k, HasGaussianLaw (Y k) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 (Y₀ ω))) :
    HasGaussianLaw Y₀ P := by
  have hY₀ : AEMeasurable Y₀ P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun k => (hY k).aemeasurable) hlim
  have hcf : ∀ {X : Ω → ℝ}, AEMeasurable X P → ∀ t : ℝ,
      charFun (P.map X) t = ∫ ω, cexp (t * X ω * I) ∂P := by
    intro X hX t
    rw [charFun_apply_real, integral_map hX (Continuous.aestronglyMeasurable (by fun_prop))]
  have hlim' : ∀ t, Tendsto (fun k => charFun (gaussianReal P[Y k] Var[Y k; P].toNNReal) t)
      atTop (𝓝 (charFun (P.map Y₀) t)) := by
    intro t
    simp_rw [← (hY _).map_eq_gaussianReal, hcf (hY _).aemeasurable, hcf hY₀]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => ((Continuous.measurable (f := fun x : ℝ => cexp (t * x * I))
        (by fun_prop)).comp_aemeasurable (hY k).aemeasurable).aestronglyMeasurable)
      (integrable_const 1)
      (fun k => Eventually.of_forall fun ω => ?_) ?_
    · rw [Complex.norm_exp]; simp
    · filter_upwards [hlim] with ω hω
      exact (Complex.continuous_exp.tendsto _).comp
        ((((continuous_ofReal.tendsto _).comp hω).const_mul (t : ℂ)).mul_const I)
  have hψc : ContinuousAt (charFun (P.map Y₀)) 0 :=
    (continuous_charFun (μ := P.map Y₀)).continuousAt
  obtain ⟨M, V, hMV⟩ := exists_charFun_gaussianReal_eq_of_tendsto hψc hlim'
  have hmap : P.map Y₀ = gaussianReal M V := by
    exact Measure.ext_of_charFun (funext hMV)
  exact ⟨hY₀, by rw [hmap]; infer_instance⟩

end CharFunLimit

section Approx

variable {T : Type*}

/-- **Finite-range approximation on compacts of `ℓ^∞(T)`.** For a compact `C ⊆ ℓ^∞(T)` and
`ε > 0` there is a map `σ : T → T` with finite range such that `|z(σ t) − z(t)| ≤ ε` for every
`z ∈ C` and `t ∈ T`. (Points are grouped by the values of the finitely many elements of an
`ε/3`-net, rounded to the grid `(ε/3) ℤ`; `σ` picks a representative of each group.) -/
theorem exists_finiteRange_near_of_isCompact {C : Set (LInf T)} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) : ∃ σ : T → T, (range σ).Finite ∧ ∀ z ∈ C, ∀ t, |z (σ t) - z t| ≤ ε := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨id, Set.toFinite _, fun z _ t => (IsEmpty.false t).elim⟩
  set δ : ℝ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hNfin, hcov⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded δ hδ
  have : Finite N := hNfin.to_subtype
  let κ : T → N → ℤ := fun t y => ⌊(y : LInf T) t / δ⌋
  have hκ : (range κ).Finite := by
    refine (Set.Finite.pi (t := fun y : N => Icc ⌊-‖(y : LInf T)‖ / δ⌋ ⌊‖(y : LInf T)‖ / δ⌋)
      fun y => finite_Icc _ _).subset ?_
    rintro _ ⟨t, rfl⟩ y -
    have h := abs_apply_le_norm (y : LInf T) t
    rw [abs_le] at h
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right h.1 hδ.le),
      Int.floor_mono (div_le_div_of_nonneg_right h.2 hδ.le)⟩
  set σ : T → T := fun t => Function.invFun κ (κ t) with hσdef
  have hσκ : ∀ t, κ (σ t) = κ t := fun t => Function.invFun_eq (f := κ) ⟨t, rfl⟩
  refine ⟨σ, (hκ.image (Function.invFun κ)).subset ?_, fun z hz t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨κ t, ⟨t, rfl⟩, rfl⟩
  obtain ⟨y, hyN, hzy⟩ : ∃ y ∈ N, z ∈ Metric.ball y δ := by
    simpa only [mem_iUnion, exists_prop] using hcov hz
  have hfl : ⌊y (σ t) / δ⌋ = ⌊y t / δ⌋ := congrFun (hσκ t) ⟨y, hyN⟩
  have h1 : |y (σ t) - y t| < δ := by
    have := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    rwa [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
  have hzy' : ‖z - y‖ < δ := by rw [← dist_eq_norm]; exact hzy
  have h2 : |z (σ t) - y (σ t)| < δ := (abs_apply_sub_le z y _).trans_lt hzy'
  have h3 : |z t - y t| < δ := (abs_apply_sub_le z y _).trans_lt hzy'
  have e : z (σ t) - z t = (z (σ t) - y (σ t)) + (y (σ t) - y t) + -(z t - y t) := by ring
  have h4 := abs_add_le ((z (σ t) - y (σ t)) + (y (σ t) - y t)) (-(z t - y t))
  have h5 := abs_add_le (z (σ t) - y (σ t)) (y (σ t) - y t)
  rw [abs_neg, ← e] at h4
  linarith

/-- The element `t ↦ v(σ t)` of `ℓ^∞(T)` built from finitely many values `v : S → ℝ` and a map
`σ : T → S` (as a linear map in `v`). -/
noncomputable def finRangeExtend (S : Finset T) (σ : T → T) (hσ : ∀ t, σ t ∈ S) :
    (S → ℝ) →ₗ[ℝ] LInf T where
  toFun v := ⟨fun t => v ⟨σ t, hσ t⟩, memℓp_infty_iff.2 ⟨∑ i, ‖v i‖, by
    rintro _ ⟨t, rfl⟩
    exact Finset.single_le_sum (f := fun i => ‖v i‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ _)⟩⟩
  map_add' v w := rfl
  map_smul' c v := rfl

theorem finRangeExtend_apply (S : Finset T) (σ : T → T) (hσ : ∀ t, σ t ∈ S) (v : S → ℝ)
    (t : T) : finRangeExtend S σ hσ v t = v ⟨σ t, hσ t⟩ := rfl

end Approx

section Lemma3108

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → LInf T}

omit [IsProbabilityMeasure P] in
/-- **Finite-dimensional approximation of a tight process** (the approximation step of the proof
of Lemma 3.10.8): if `X : Ω → ℓ^∞(T)` is tight, there are finite sets `S_k ⊆ T` and continuous
linear maps `Λ_k : ℝ^{S_k} → ℓ^∞(T)` (of the form `v ↦ v ∘ σ_k`) with
`Λ_k((X_t)_{t ∈ S_k}) → X` almost surely. No measurability of `X` is needed. -/
theorem exists_finRangeExtend_tendsto_ae
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ ε) :
    ∃ (S : ℕ → Finset T) (Λ : ∀ k, (S k → ℝ) →L[ℝ] LInf T),
      ∀ᵐ ω ∂P, Tendsto (fun k => Λ k ((S k).restrict fun t => X ω t)) atTop (𝓝 (X ω)) := by
  classical
  have hC : ∀ k : ℕ, ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k => htight _ (ENNReal.pow_pos (by norm_num) k)
  choose C hCc hCP using hC
  have hσ : ∀ k : ℕ, ∃ σ : T → T, (range σ).Finite ∧
      ∀ z ∈ C k, ∀ t, |z (σ t) - z t| ≤ 1 / ((k : ℝ) + 1) :=
    fun k => exists_finiteRange_near_of_isCompact (hCc k) (by positivity)
  choose σ hσfin hσC using hσ
  set S : ℕ → Finset T := fun k => (hσfin k).toFinset with hSdef
  have hσS : ∀ k t, σ k t ∈ S k := fun k t => (hσfin k).mem_toFinset.2 ⟨t, rfl⟩
  set Λ : ∀ k, (S k → ℝ) →L[ℝ] LInf T := fun k =>
    LinearMap.toContinuousLinearMap (finRangeExtend (S k) (σ k) (hσS k)) with hΛdef
  have hsum : (∑' k, P (X ⁻¹' (C k)ᶜ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (ENNReal.tsum_le_tsum hCP)
  refine ⟨S, Λ, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hω] with k hk
  have hk' : X ω ∈ C k := by simpa using hk
  refine lp.norm_le_of_forall_le (by positivity) fun t => ?_
  rw [Real.norm_eq_abs]
  exact hσC k _ hk' t

omit [IsProbabilityMeasure P] in
/-- A tight map into `ℓ^∞(T)` whose coordinate process has Gaussian (in particular a.e.
measurable) finite-dimensional marginals is a.e. measurable for the Borel σ-field of `ℓ^∞(T)`:
it is an almost sure limit of continuous images of finitely many coordinates. -/
theorem aemeasurable_of_isGaussianProcess
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ ε)
    (hG : IsGaussianProcess (fun t ω => X ω t) P) : AEMeasurable X P := by
  obtain ⟨S, Λ, h⟩ := exists_finRangeExtend_tendsto_ae htight
  exact aemeasurable_of_tendsto_metrizable_ae'
    (fun k => (Λ k).continuous.measurable.comp_aemeasurable (hG.hasGaussianLaw (S k)).aemeasurable)
    h

/-- **Lemma 3.10.8** (p. 522), real-valued case: if `X : Ω → ℓ^∞(T)` is tight and its
coordinate process has multivariate normal marginals, then `ψ(X)` is normal for every continuous
linear functional `ψ`. Proof: finite-range approximation on compacts
(`exists_finRangeExtend_tendsto_ae`) and `hasGaussianLaw_of_tendsto_ae` (see the module
docstring; the book uses Lemma 1.5.9 and a Riesz representation instead). -/
theorem hasGaussianLaw_comp_of_isGaussianProcess
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ ε)
    (hG : IsGaussianProcess (fun t ω => X ω t) P) (ψ : LInf T →L[ℝ] ℝ) :
    HasGaussianLaw (fun ω => ψ (X ω)) P := by
  obtain ⟨S, Λ, h⟩ := exists_finRangeExtend_tendsto_ae htight
  refine hasGaussianLaw_of_tendsto_ae
    (Y := fun k ω => (ψ.comp (Λ k)) ((S k).restrict fun t => X ω t))
    (fun k => (hG.hasGaussianLaw (S k)).map_fun (ψ.comp (Λ k))) ?_
  filter_upwards [h] with ω hω
  exact (ψ.continuous.tendsto _).comp hω

/-- **Lemma 3.10.8** (p. 522): if `X : Ω → ℓ^∞(T)` is tight and the vectors
`(X_{t₁}, …, X_{t_k})` are multivariate normal, then `φ(X)` has a Gaussian law for every
continuous linear map `φ` into a real normed space `E` (the book: a Banach space). Borel
measurability of `X` (assumed by the book) is not needed (`aemeasurable_of_isGaussianProcess`). -/
theorem hasGaussianLaw_map_of_isGaussianProcess {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ ε)
    (hG : IsGaussianProcess (fun t ω => X ω t) P) (φ : LInf T →L[ℝ] E) :
    HasGaussianLaw (fun ω => φ (X ω)) P where
  aemeasurable :=
    φ.continuous.measurable.comp_aemeasurable (aemeasurable_of_isGaussianProcess htight hG)
  isGaussian_map := isGaussian_of_map_eq_gaussianReal fun L => by
    have h := (hasGaussianLaw_comp_of_isGaussianProcess htight hG
      (L.comp φ)).map_eq_gaussianReal
    rw [AEMeasurable.map_map_of_aemeasurable (f := fun ω => φ (X ω))
      L.continuous.measurable.aemeasurable
      (φ.continuous.measurable.comp_aemeasurable (aemeasurable_of_isGaussianProcess htight hG))]
    exact ⟨_, _, h⟩

/-- **Lemma 3.10.8** (p. 522), law form: the law of `X` on `ℓ^∞(T)` is Gaussian in the sense of
p. 522 (every continuous linear functional has a normal law). -/
theorem isGaussian_map_of_isGaussianProcess
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (LInf T), IsCompact C ∧ P (X ⁻¹' Cᶜ) ≤ ε)
    (hG : IsGaussianProcess (fun t ω => X ω t) P) : IsGaussian (P.map X) := by
  exact (hasGaussianLaw_map_of_isGaussianProcess (E := LInf T) htight hG
    (ContinuousLinearMap.id ℝ (LInf T))).isGaussian_map

omit [IsProbabilityMeasure P] in
/-- Non-vacuity of Lemma 3.10.8: for a fixed `z₀ ∈ ℓ^∞(T)` and a standard normal coordinate
`ω` on `(ℝ, N(0, 1))`, the process `X(ω) = ω z₀` is tight and has Gaussian
marginals, so its law is Gaussian on `ℓ^∞(T)`. -/
example (z₀ : LInf T) : IsGaussian ((gaussianReal 0 1).map fun ω : ℝ => ω • z₀) := by
  refine isGaussian_map_of_isGaussianProcess (fun ε hε => ?_) ⟨fun I => ?_⟩
  · rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨∅, isCompact_empty, le_top⟩
    obtain ⟨M, -, hM⟩ := exists_measure_compl_closedBall_le (gaussianReal 0 1)
      (ENNReal.toReal_pos hε.ne' hεt)
    rw [ENNReal.ofReal_toReal hεt] at hM
    refine ⟨(fun a : ℝ => a • z₀) '' Metric.closedBall 0 M,
      (isCompact_closedBall 0 M).image (continuous_id.smul continuous_const), le_trans ?_ hM⟩
    exact measure_mono fun ω hω hωM => hω ⟨ω, hωM, rfl⟩
  · have h := (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).map_fun
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (I.restrict fun t => z₀ t))
    convert h using 2 with ω
    ext i
    simp

end Lemma3108

end EmpiricalProcess
