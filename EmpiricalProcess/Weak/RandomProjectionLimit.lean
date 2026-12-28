/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.RandomProjection
import EmpiricalProcess.Weak.ConditionalHoeffdingConverse
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Weak.Portmanteau
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Uniform

/-!
# Random projections: Example 1.13.5 for `p = 1`

van der Vaart and Wellner (2023), Example 1.13.5 (random projection, p. 80), for `p = 1`. Let
`Zₙ` be a standard Gaussian vector in `ℝⁿ` (more generally in a finite-dimensional inner product
space `Eₙ` of dimension `dₙ → ∞`) independent of `Xₙ ∈ Eₙ` with law `μₙ`. The projection of
`Xₙ` on the direction `Zₙ` has the coordinate `Yₙ = ⟨Zₙ, Xₙ⟩ / ‖Zₙ‖`
(`(Zₙᵗ Zₙ)^{−1/2} Zₙᵗ Xₙ` for `p = 1`), whose conditional law given `Zₙ = z` is the law
`projLaw μ n z` of `⟨z, Xₙ⟩ / ‖z‖`. The example asserts that `Yₙ | Zₙ ⇝ L` in probability for
some `L` if and only if the laws of `‖Xₙ‖² / dₙ` converge weakly and `⟨Xₙ, X̃ₙ⟩ / dₙ → 0` in
probability for an independent copy `X̃ₙ`; then `L` is the law of `R W`, for `R²` the weak limit
of `‖Xₙ‖² / dₙ` and `W ∼ N(0, 1)` independent.

## The proof (the book's four steps)

1. Hoeffding's trick (Lemma 1.13.4): the conditional convergence is equivalent to the
   convergence `E[∫ f dκₙ ∫ g dκₙ] → ∫ f dL ∫ g dL` for bounded Lipschitz `f, g`, and this
   moment is `E f(Yₙ) g(Ỹₙ)` for the pair `(Yₙ, Ỹₙ) = (⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / ‖Zₙ‖`; with
   characteristic functions this is the weak convergence of `(Yₙ, Ỹₙ)` to `L × L`
   (`condWeakConvOuterProb_projLaw_iff`).
2. The law of large numbers gives `‖Zₙ‖² / dₙ → 1` in probability
   (`tendsto_measure_normSq_stdGaussian`, from the strong law for one i.i.d. Gaussian sequence),
   so by Slutsky's lemma (`WeakConv.smul_of_tendsto_one`) `(Yₙ, Ỹₙ)` and
   `(⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / √dₙ` have the same weak limits.
3. Given `(Xₙ, X̃ₙ)` the latter pair is centered Gaussian; by Fubini's theorem its characteristic
   function at `(s, t)` is the Gaussian-mixture functional `Φₙ(s, t)` of
   `Weak.RandomProjection` for the laws of `Xₙ / √dₙ` (`charFun_scaledProjPairLaw`).
4. `Φₙ(s, t) → φ(s) φ(t)` for a characteristic function `φ` if and only if the two conditions
   hold (`tendsto_gaussMix_mul_iff`), with `φ` the characteristic function of `R W`
   (`charFun_rootMix`); Lévy's continuity theorem closes the circle.

## Main declarations

* `projLaw μ n z`: the law of `⟨z, Xₙ⟩ / ‖z‖`, the conditional law of `Yₙ` given `Zₙ = z`.
* `rootMix ρ`: the law of `√R · W` for `R ∼ ρ` and `W ∼ N(0, 1)` independent.
* `tendsto_measure_normSq_stdGaussian`: `‖Zₙ‖² / dₙ → 1` in probability.
* `WeakConv.smul_of_tendsto_one`: Slutsky's lemma with a random scalar factor tending to `1`.
* `weakConv_iff_tendsto_charFun`: the library's weak convergence of measurable maps into a
  finite-dimensional inner product space is convergence of characteristic functions.
* `condWeakConvOuterProb_projLaw_iff`: Hoeffding's trick for the projections.
* `charFun_scaledProjPairLaw`: the characteristic function of `(⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / √dₙ`.
* `condWeakConv_projLaw_iff`: **Example 1.13.5** for `p = 1`: conditional weak convergence of
  the projections, in outer probability, to some `L`, if and only if the two conditions hold.
* `eq_rootMix_of_condWeakConv`: the limit is `L = rootMix ρ`, `ρ` the weak limit of the laws of
  `‖Xₙ‖² / dₙ`.

## Deviations

* This file: `p = 1` ("not much is lost by taking `p = 1`", p. 80); general `p ≥ 1` is in
  `Weak.RandomProjectionGeneral` (`condWeakConv_projCoordLaw_iff`,
  `eq_rootMixVec_of_condWeakConv`), with the matrix `(Zₙᵗ Zₙ)^{−1/2}` in
  `Weak.RandomProjectionMatrix` and the `p`-dimensional mixture criterion in
  `Weak.RandomProjectionMixture`.
* The vectors live in finite-dimensional inner product spaces `Eₙ` with
  `dₙ = dim Eₙ → ∞` (the book: `Eₙ = ℝⁿ`). The normalization `n⁻¹` of the conditions is
  `dₙ⁻¹`, expressed through the laws `scaledLaw μ n` of `Xₙ / √dₙ`.
* The Gaussian vectors are maps `Zₙ : Ω → Eₙ` on one probability space with standard Gaussian
  laws (their joint law is irrelevant), and the conditional law of `Yₙ` given `Zₙ` is the
  random law `projLaw μ n (Zₙ ω)`, the library's random-law form of §1.13 (independence of
  `Xₙ` and `Zₙ` is built into this conditional law).
* The book's "iff the triple converges, where the limit is a product law iff the second
  coordinates tend to zero (Problem 1.13.2)" is replaced by the direct argument of
  `tendsto_gaussMix_mul_iff`; only product limits are needed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set WithLp
open scoped RealInnerProductSpace BoundedContinuousFunction ENNReal

/-! ### The law of large numbers for `‖Z‖²` -/

section LLN

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

/-- **The law of large numbers for the squared norm of a standard Gaussian vector** (the step
"by the law of large numbers `n⁻¹ Zₙᵗ Zₙ → I_p` in probability" of Example 1.13.5, p. 80, for
`p = 1`): if `dₙ = dim Eₙ → ∞`, then `‖Zₙ‖² / dₙ → 1` in probability for `Zₙ` standard Gaussian
on `Eₙ`. The law of `‖Zₙ‖²` is that of `∑_{i < dₙ} ξᵢ²` for one i.i.d. standard normal sequence
`ξ`, so this follows from the strong law of large numbers. -/
theorem tendsto_measure_normSq_stdGaussian
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => stdGaussian (E n)
      {z | ε < |‖z‖ ^ 2 / Module.finrank ℝ (E n) - 1|}) atTop (𝓝 0) := by
  obtain ⟨Ω₀, m₀, P, ξ, hξ, hlaw, hind, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  set S : ℕ → Ω₀ → ℝ := fun k ω => (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ξ i ω ^ 2 with hSdef
  have hsq : P[fun ω => ξ 0 ω ^ 2] = 1 := by
    have h1 := (hlaw 0).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    have h2 : Var[id; gaussianReal 0 1] = ∫ x, id x ^ 2 ∂gaussianReal 0 1 :=
      variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])
    rw [variance_id_gaussianReal] at h2
    simp only [Function.comp_def, id] at h1 h2
    rw [h1, ← h2]
    simp
  have hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i =>
    ⟨(hξ i).aemeasurable, (hξ 0).aemeasurable, (hlaw i).map_eq.trans (hlaw 0).map_eq.symm⟩
  have hint : Integrable (fun ω => ξ 0 ω ^ 2) P :=
    ((hlaw 0).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable_sq
  have hslln := strong_law_ae (fun i ω => ξ i ω ^ 2) hint
    (fun i j hij => (hind.comp (fun _ x => x ^ 2) fun _ => by fun_prop).indepFun hij)
    fun i => (hident i).comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
  have hmeas : TendstoInMeasure P S atTop fun _ => 1 := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => by fun_prop) ?_
    filter_upwards [hslln] with ω hω
    simpa [hsq, smul_eq_mul, hSdef] using hω
  have hk := ((tendstoInMeasure_iff_dist.1 hmeas) ε hε).comp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk (fun n => zero_le)
    fun n => ?_
  simp only [Function.comp_apply]
  set d := Module.finrank ℝ (E n)
  -- the law of `‖z‖²` through an isometry to `ℝᵈ` and the coordinates of `ξ`
  set b := stdOrthonormalBasis ℝ (E n)
  have hiso : stdGaussian (E n) = (stdGaussian (EuclideanSpace ℝ (Fin d))).map b.repr.symm := by
    rw [stdGaussian_map]
  have hpi : P.map (fun ω (i : Fin d) => ξ i ω) =
      Measure.pi fun _ : Fin d => gaussianReal 0 1 := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin d => (hξ i).aemeasurable)).1
      (hind.precomp Fin.val_injective)]
    congr 1
    funext i
    exact (hlaw i).map_eq
  have hset : MeasurableSet {z : E n | ε < |‖z‖ ^ 2 / d - 1|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [hiso, Measure.map_apply b.repr.symm.continuous.measurable hset,
    ← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop)
      (b.repr.symm.continuous.measurable hset), ← hpi,
    Measure.map_apply (by fun_prop) ((b.repr.symm.continuous.measurable hset).preimage
      (by fun_prop))]
  refine measure_mono fun ω hω => ?_
  simp only [mem_preimage, mem_ofPred_eq, LinearIsometryEquiv.norm_map,
    EuclideanSpace.real_norm_sq_eq] at hω
  simp only [mem_ofPred_eq, Real.dist_eq, hSdef]
  rw [Fin.sum_univ_eq_sum_range (fun i => ξ i ω ^ 2), div_eq_inv_mul] at hω
  exact hω.le

end LLN

/-! ### Slutsky's lemma with a random scalar factor -/

section Slutsky

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **Slutsky's lemma with a random scalar factor tending to one**: if `Wα ⇝ M` and `cα → 1`
in outer probability, then `cα Wα ⇝ M`. -/
theorem WeakConv.smul_of_tendsto_one {W : ∀ i, Ω i → V} {M : Measure V}
    [IsProbabilityMeasure M] (h : WeakConv μ W l M) {c : ∀ i, Ω i → ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun i => μ i {ω | ε < |c i ω - 1|}) l (𝓝 0)) :
    WeakConv μ (fun i ω => c i ω • W i ω) l M := by
  refine h.of_distTendstoOuterProb fun ε hε => ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  -- a radius `R` with `M{‖w‖ ≥ R} < η / 2`
  have hR : ∃ R : ℕ, M {w : V | (R : ℝ) + 1 ≤ ‖w‖} < η / 2 := by
    have hlim : Tendsto (fun R : ℕ => M {w : V | (R : ℝ) + 1 ≤ ‖w‖}) atTop (𝓝 0) := by
      have hanti : Antitone fun R : ℕ => {w : V | (R : ℝ) + 1 ≤ ‖w‖} := fun a b hab w hw => by
        simp only [mem_ofPred_eq] at hw ⊢
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith
      have hempty : ⋂ R : ℕ, {w : V | (R : ℝ) + 1 ≤ ‖w‖} = ∅ := by
        ext w
        simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
          not_le]
        obtain ⟨R, hR⟩ := exists_nat_gt ‖w‖
        exact ⟨R, by linarith⟩
      have := tendsto_measure_iInter_atTop (μ := M)
        (fun R => (measurableSet_le measurable_const measurable_norm).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
      rwa [hempty, measure_empty] at this
    exact (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hη.ne'))).exists
  obtain ⟨R, hRη⟩ := hR
  set F : Set V := {w | (R : ℝ) + 1 ≤ ‖w‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hRpos : (0 : ℝ) < R + 1 := by positivity
  have h1 : ∀ᶠ i in l, μ i {ω | W i ω ∈ F} < η / 2 :=
    eventually_lt_of_limsup_lt ((h.limsup_measure_le_of_isClosed hF).trans_lt hRη)
  have h2 : ∀ᶠ i in l, μ i {ω | ε / (R + 1) < |c i ω - 1|} ≤ η / 2 :=
    (ENNReal.tendsto_nhds_zero.1 (hc _ (by positivity))) _ (ENNReal.half_pos hη.ne')
  filter_upwards [h1, h2] with i hi1 hi2
  calc μ i {ω | ε < dist (W i ω) (c i ω • W i ω)}
      ≤ μ i ({ω | W i ω ∈ F} ∪ {ω | ε / (R + 1) < |c i ω - 1|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hno
        push Not at hno
        obtain ⟨hW, hcW⟩ := hno
        have hd : dist (W i ω) (c i ω • W i ω) = |c i ω - 1| * ‖W i ω‖ := by
          rw [dist_eq_norm, show W i ω - c i ω • W i ω = (1 - c i ω) • W i ω by
            rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_sub_comm]
        rw [hd] at hω
        have : |c i ω - 1| * ‖W i ω‖ ≤ ε / (R + 1) * (R + 1) :=
          mul_le_mul hcW (not_le.1 hW).le (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ hRpos.ne'] at this
        linarith
    _ ≤ μ i {ω | W i ω ∈ F} + μ i {ω | ε / (R + 1) < |c i ω - 1|} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hi1.le hi2
    _ = η := ENNReal.add_halves η

end Slutsky

/-! ### The limit law `R W` -/

section RootMix

/-- The law of `√R · W` for `R ∼ ρ` and `W ∼ N(0, 1)` independent. -/
noncomputable def rootMix (ρ : Measure ℝ) : Measure ℝ :=
  (ρ.prod (gaussianReal 0 1)).map fun p => √p.1 * p.2

instance (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (rootMix ρ) := by
  unfold rootMix; infer_instance

/-- The characteristic function of `√R · W`: `s ↦ ∫ e^{−s² r / 2} dρ(r)` for `ρ` on `[0, ∞)`. -/
theorem charFun_rootMix {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ : ρ (Iio 0) = 0) (s : ℝ) :
    charFun (rootMix ρ) s = ((∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂ρ : ℝ) : ℂ) := by
  rw [charFun_apply_real, rootMix, integral_map (by fun_prop) (by fun_prop),
    integral_prod _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by
      rw [Complex.norm_exp]; simp))]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hρ).mono fun r hr => ?_)
  have hr0 : 0 ≤ r := not_lt.1 hr
  have := charFun_gaussianReal (μ := 0) (v := 1) (s * √r)
  rw [charFun_apply_real] at this
  simp only [mul_comm s, mul_assoc] at this ⊢
  simp only [Complex.ofReal_mul]
  convert this using 1
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Complex.ofReal_mul]
    ring_nf
  · rw [Complex.ofReal_exp]
    congr 1
    have h' : ((√r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr0]
    push_cast
    rw [mul_pow, h']
    ring

end RootMix

/-! ### Weak convergence on `ℝ²` and characteristic functions -/

section Plane

/-- Weak convergence (in the library's sense) of measurable maps into a finite-dimensional
inner product space is the convergence of the characteristic functions of their laws (Lévy's
continuity theorem). -/
theorem weakConv_iff_tendsto_charFun {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {W : ∀ n, Ω n → V} (hW : ∀ n, Measurable (W n)) {J : Measure V} [IsProbabilityMeasure J] :
    WeakConv Q W atTop J ↔
      ∀ t, Tendsto (fun n => charFun ((Q n).map (W n)) t) atTop (𝓝 (charFun J t)) := by
  have e := weakConv_iff_tendstoInDistribution (μ := Q) (l := atTop) hW (μ' := J) measurable_id
  rw [Measure.map_id] at e
  rw [e]
  constructor
  · intro h t
    have := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h.tendsto t
    simpa [Measure.map_id] using this
  · intro h
    refine ⟨fun n => (hW n).aemeasurable, aemeasurable_id, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simpa [Measure.map_id] using h t

/-- The product `f(a) g(b)` of two functions of the coordinates of `ℝ²`. -/
noncomputable def coordMul (f g : ℝ → ℝ) (v : WithLp 2 (ℝ × ℝ)) : ℝ := f (ofLp v).1 * g (ofLp v).2

/-- `e^{i(a t₁ + b t₂)}` in terms of products of `cos` and `sin` of the coordinates. -/
theorem charFun_eq_coordMul (J : Measure (WithLp 2 (ℝ × ℝ))) [IsProbabilityMeasure J]
    (t : WithLp 2 (ℝ × ℝ)) :
    charFun J t =
      ((∫ v, coordMul (fun a => Real.cos (a * (ofLp t).1)) (fun b => Real.cos (b * (ofLp t).2)) v
          ∂J - ∫ v, coordMul (fun a => Real.sin (a * (ofLp t).1))
            (fun b => Real.sin (b * (ofLp t).2)) v ∂J : ℝ) : ℂ) +
        ((∫ v, coordMul (fun a => Real.sin (a * (ofLp t).1)) (fun b => Real.cos (b * (ofLp t).2)) v
          ∂J + ∫ v, coordMul (fun a => Real.cos (a * (ofLp t).1))
            (fun b => Real.sin (b * (ofLp t).2)) v ∂J : ℝ) : ℂ) * Complex.I := by
  have hb : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g → (∀ x, |f x| ≤ 1) →
      (∀ x, |g x| ≤ 1) → Integrable (coordMul f g) J := fun f g hf hg hf1 hg1 =>
    Integrable.of_bound (by unfold coordMul; fun_prop) 1 (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, coordMul, abs_mul]
      calc |f (ofLp v).1| * |g (ofLp v).2| ≤ 1 * 1 :=
            mul_le_mul (hf1 _) (hg1 _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hc : ∀ s : ℝ, Continuous fun a : ℝ => Real.cos (a * s) := fun s => by fun_prop
  have hs : ∀ s : ℝ, Continuous fun a : ℝ => Real.sin (a * s) := fun s => by fun_prop
  have hc1 : ∀ s a : ℝ, |Real.cos (a * s)| ≤ 1 := fun s a => Real.abs_cos_le_one _
  have hs1 : ∀ s a : ℝ, |Real.sin (a * s)| ≤ 1 := fun s a => Real.abs_sin_le_one _
  set t1 := (ofLp t).1
  set t2 := (ofLp t).2
  rw [charFun_apply]
  rw [show ((∫ v, coordMul (fun a => Real.cos (a * t1)) (fun b => Real.cos (b * t2)) v ∂J -
      ∫ v, coordMul (fun a => Real.sin (a * t1)) (fun b => Real.sin (b * t2)) v ∂J : ℝ) : ℂ) =
      ∫ v, ((coordMul (fun a => Real.cos (a * t1)) (fun b => Real.cos (b * t2)) v -
        coordMul (fun a => Real.sin (a * t1)) (fun b => Real.sin (b * t2)) v : ℝ) : ℂ) ∂J by
    rw [integral_complex_ofReal, integral_sub (hb _ _ (hc t1) (hc t2) (hc1 t1) (hc1 t2))
      (hb _ _ (hs t1) (hs t2) (hs1 t1) (hs1 t2))]]
  rw [show ((∫ v, coordMul (fun a => Real.sin (a * t1)) (fun b => Real.cos (b * t2)) v ∂J +
      ∫ v, coordMul (fun a => Real.cos (a * t1)) (fun b => Real.sin (b * t2)) v ∂J : ℝ) : ℂ) =
      ∫ v, ((coordMul (fun a => Real.sin (a * t1)) (fun b => Real.cos (b * t2)) v +
        coordMul (fun a => Real.cos (a * t1)) (fun b => Real.sin (b * t2)) v : ℝ) : ℂ) ∂J by
    rw [integral_complex_ofReal, integral_add (hb _ _ (hs t1) (hc t2) (hs1 t1) (hc1 t2))
      (hb _ _ (hc t1) (hs t2) (hc1 t1) (hs1 t2))]]
  rw [← integral_mul_const, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hθ : ⟪v, t⟫ = (ofLp v).1 * t1 + (ofLp v).2 * t2 := by
      simp [WithLp.prod_inner_apply, t1, t2, mul_comm]
    simp only
    rw [hθ]
    apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, coordMul, Real.cos_add]
      ring
    · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, coordMul, Real.sin_add]
      ring
  · exact (hb _ _ (hc t1) (hc t2) (hc1 t1) (hc1 t2)).sub (hb _ _ (hs t1) (hs t2) (hs1 t1)
      (hs1 t2)) |>.ofReal
  · exact ((hb _ _ (hs t1) (hc t2) (hs1 t1) (hc1 t2)).add (hb _ _ (hc t1) (hs t2) (hc1 t1)
      (hs1 t2))).ofReal.mul_const _

end Plane

/-! ### The projections and their laws -/

section Projection

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]

/-- The law of `⟨z, X⟩ / ‖z‖` for `X ∼ μₙ`: the conditional law of the projection coordinate
`Yₙ = ⟨Zₙ, Xₙ⟩ / ‖Zₙ‖` given `Zₙ = z`. -/
noncomputable def projLaw (μ : ∀ n, Measure (E n)) (n : ℕ) (z : E n) : Measure ℝ :=
  (μ n).map fun x => ⟪z, x⟫ / ‖z‖

/-- The law of `Xₙ / √dₙ`, `dₙ = dim Eₙ`. -/
noncomputable def scaledLaw (μ : ∀ n, Measure (E n)) (n : ℕ) : Measure (E n) :=
  (μ n).map fun x => (√(Module.finrank ℝ (E n) : ℝ))⁻¹ • x

/-- The joint law of `(Zₙ, Xₙ, X̃ₙ)`: `Zₙ` standard Gaussian, `Xₙ, X̃ₙ ∼ μₙ`, independent. -/
noncomputable def projSample (μ : ∀ n, Measure (E n)) (n : ℕ) : Measure (E n × (E n × E n)) :=
  (stdGaussian (E n)).prod ((μ n).prod (μ n))

/-- The pair of projection coordinates `(⟨z, x⟩, ⟨z, y⟩) / ‖z‖` in `ℝ²`. -/
noncomputable def projPair (n : ℕ) (q : E n × (E n × E n)) : WithLp 2 (ℝ × ℝ) :=
  toLp 2 (⟪q.1, q.2.1⟫ / ‖q.1‖, ⟪q.1, q.2.2⟫ / ‖q.1‖)

/-- The pair `(⟨z, x⟩, ⟨z, y⟩) / √dₙ` in `ℝ²`, conditionally Gaussian given `(x, y)`. -/
noncomputable def scaledProjPair (n : ℕ) (q : E n × (E n × E n)) : WithLp 2 (ℝ × ℝ) :=
  toLp 2 (⟪q.1, q.2.1⟫ / √(Module.finrank ℝ (E n) : ℝ),
    ⟪q.1, q.2.2⟫ / √(Module.finrank ℝ (E n) : ℝ))

theorem measurable_projPair (n : ℕ) : Measurable (projPair (E := E) n) :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp (Measurable.prodMk (by fun_prop) (by fun_prop))

theorem measurable_scaledProjPair (n : ℕ) : Measurable (scaledProjPair (E := E) n) :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp (Measurable.prodMk (by fun_prop) (by fun_prop))

variable {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

instance (n : ℕ) : IsProbabilityMeasure (projSample μ n) := by unfold projSample; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (scaledLaw μ n) := by unfold scaledLaw; infer_instance

instance (n : ℕ) (z : E n) : IsProbabilityMeasure (projLaw μ n z) := by
  unfold projLaw; infer_instance

/-- **The characteristic function of the conditionally Gaussian pair** (Example 1.13.5,
p. 80, for `p = 1`, with Fubini's theorem): the characteristic function of the law of
`(⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / √dₙ` at `(s, t)` is the Gaussian-mixture functional
`Φₙ(s, t) = E exp(−‖s xₙ + t x̃ₙ‖² / 2)` for `xₙ = Xₙ / √dₙ`. -/
theorem charFun_scaledProjPairLaw (n : ℕ) (t : WithLp 2 (ℝ × ℝ)) :
    charFun ((projSample μ n).map (scaledProjPair n)) t =
      (gaussMix (scaledLaw μ) n (ofLp t).1 (ofLp t).2 : ℂ) := by
  set a : ℝ := √(Module.finrank ℝ (E n) : ℝ)
  set w : E n × E n → E n := fun p => a⁻¹ • ((ofLp t).1 • p.1 + (ofLp t).2 • p.2)
  have hinner : ∀ q : E n × (E n × E n), ⟪scaledProjPair n q, t⟫ = ⟪q.1, w q.2⟫ := by
    intro q
    simp only [scaledProjPair, WithLp.prod_inner_apply, w, inner_smul_right, inner_add_right, a]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [charFun_apply, integral_map (measurable_scaledProjPair n).aemeasurable (by fun_prop)]
  simp_rw [hinner]
  rw [projSample, integral_prod_symm _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _
    fun q => by rw [Complex.norm_exp_ofReal_mul_I])), gaussMix, scaledLaw,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h1 : ∫ z, Complex.exp (⟪z, w p⟫ * Complex.I) ∂stdGaussian (E n) =
      Complex.exp (-‖w p‖ ^ 2 / 2) := by
    rw [← charFun_apply, charFun_stdGaussian]
  simp only at h1 ⊢
  rw [h1, Complex.ofReal_exp]
  congr 1
  have h2 : (ofLp t).1 • (a⁻¹ • p.1) + (ofLp t).2 • (a⁻¹ • p.2) = w p := by
    simp only [w, smul_add, smul_comm a⁻¹]
  rw [Prod.map_fst, Prod.map_snd, h2]
  push_cast
  ring

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, IsProbabilityMeasure (μ n)] in
/-- Integrals against `projLaw` are integrals against `μₙ`. -/
theorem integral_projLaw {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (z : E n) :
    ∫ y, f y ∂projLaw μ n z = ∫ x, f (⟪z, x⟫ / ‖z‖) ∂μ n :=
  integral_map (by fun_prop) hf.aestronglyMeasurable

theorem aestronglyMeasurable_integral_projLaw {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ)
    (ν : Measure (E n)) :
    AEStronglyMeasurable (fun z => ∫ x, f (⟪z, x⟫ / ‖z‖) ∂μ n) ν := by
  have : ProperSpace (E n) := FiniteDimensional.proper_real (E n)
  exact (Measurable.aestronglyMeasurable (hf.measurable.comp
    ((continuous_fst.inner continuous_snd).measurable.div continuous_fst.norm.measurable)) :
    AEStronglyMeasurable (fun q : E n × E n => f (⟪q.1, q.2⟫ / ‖q.1‖)) (ν.prod (μ n))
    ).integral_prod_right'

/-- **The moment identity of Hoeffding's trick** (display (1.13.3) for the projections): for
bounded continuous `f, g` and `Zₙ` standard Gaussian,
`E[∫ f dκₙ · ∫ g dκₙ] = E f(Yₙ) g(Ỹₙ)` with `κₙ = projLaw μ n Zₙ` and
`(Yₙ, Ỹₙ) = (⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / ‖Zₙ‖`. -/
theorem integral_mul_projLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Ω → E n} (hZ : HasLaw Z (stdGaussian (E n)) P) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {Cf Cg : ℝ} (hfb : ∀ x, |f x| ≤ Cf) (hgb : ∀ x, |g x| ≤ Cg) :
    ∫ ω, (∫ y, f y ∂projLaw μ n (Z ω)) * ∫ y, g y ∂projLaw μ n (Z ω) ∂P =
      ∫ v, coordMul f g v ∂((projSample μ n).map (projPair n)) := by
  simp_rw [integral_projLaw hf, integral_projLaw hg]
  set G : E n → ℝ := fun z => (∫ x, f (⟪z, x⟫ / ‖z‖) ∂μ n) * ∫ y, g (⟪z, y⟫ / ‖z‖) ∂μ n
  have hG : AEStronglyMeasurable G (stdGaussian (E n)) :=
    (aestronglyMeasurable_integral_projLaw hf n _).mul
      (aestronglyMeasurable_integral_projLaw hg n _)
  have e1 := hZ.integral_comp hG
  simp only [Function.comp_def, G] at e1
  rw [e1, integral_map (measurable_projPair n).aemeasurable (by unfold coordMul; fun_prop),
    projSample, integral_prod (fun q => coordMul f g (projPair n q)) (Integrable.of_bound
      ((by unfold coordMul; fun_prop : Continuous (coordMul f g)).measurable.comp
        (measurable_projPair n)).aestronglyMeasurable (Cf * Cg) (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, coordMul, abs_mul]
        exact mul_le_mul (hfb _) (hgb _) (abs_nonneg _) ((abs_nonneg _).trans (hfb 0))))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [coordMul, projPair, ofLp_toLp]
  exact (integral_prod_mul (fun x => f (⟪z, x⟫ / ‖z‖)) fun y => g (⟪z, y⟫ / ‖z‖)).symm

end Projection

/-! ### Hoeffding's trick for the projections -/

section Hoeffding

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

theorem integral_coordMul_map_prod {L : Measure ℝ} [IsProbabilityMeasure L] {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ v, coordMul f g v ∂((L.prod L).map (toLp 2)) = (∫ x, f x ∂L) * ∫ y, g y ∂L := by
  have hm : Measurable (toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  rw [integral_map hm.aemeasurable (by unfold coordMul; fun_prop)]
  exact integral_prod_mul f g

theorem lipschitzWith_cos_mul (s : ℝ) : LipschitzWith ‖s‖₊ fun a : ℝ => Real.cos (a * s) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    calc |Real.cos (a * s) - Real.cos (b * s)| ≤ |a * s - b * s| := Real.abs_cos_sub_cos_le _ _
      _ = |s| * |a - b| := by rw [← sub_mul, abs_mul, mul_comm]

theorem lipschitzWith_sin_mul (s : ℝ) : LipschitzWith ‖s‖₊ fun a : ℝ => Real.sin (a * s) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    calc |Real.sin (a * s) - Real.sin (b * s)| ≤ |a * s - b * s| := Real.abs_sin_sub_sin_le _ _
      _ = |s| * |a - b| := by rw [← sub_mul, abs_mul, mul_comm]

/-- **Hoeffding's trick for the projections** (Lemma 1.13.4 in Example 1.13.5, p. 80, `p = 1`):
for standard Gaussian `Zₙ`, the conditional laws `projLaw μ n Zₙ` of
`Yₙ = ⟨Zₙ, Xₙ⟩ / ‖Zₙ‖` converge to `L` in outer probability if and only if the pairs
`(Yₙ, Ỹₙ) = (⟨Zₙ, Xₙ⟩, ⟨Zₙ, X̃ₙ⟩) / ‖Zₙ‖` (with `X̃ₙ` an independent copy of `Xₙ`) converge
weakly to `L × L`. The direction "⇒" goes through characteristic functions, whose real and
imaginary parts are sums of products `f(a) g(b)` of bounded Lipschitz functions. -/
theorem condWeakConvOuterProb_projLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ∀ n, Ω → E n} (hZ : ∀ n, HasLaw (Z n) (stdGaussian (E n)) P)
    {L : Measure ℝ} [IsProbabilityMeasure L] :
    CondWeakConvOuterProb P (fun n ω => projLaw μ n (Z n ω)) atTop L ↔
      WeakConv (projSample μ) (fun n => projPair n) atTop ((L.prod L).map (toLp 2)) := by
  have hm : ∀ n (f : ℝ → ℝ), (∃ C, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
      AEStronglyMeasurable (fun ω => ∫ x, f x ∂projLaw μ n (Z n ω)) P := by
    rintro n f - ⟨K, hK⟩
    simp_rw [integral_projLaw hK.continuous]
    have := aestronglyMeasurable_integral_projLaw (μ := μ) hK.continuous n (stdGaussian (E n))
    rw [← (hZ n).map_eq] at this
    exact this.comp_aemeasurable (hZ n).aemeasurable
  constructor
  · intro h
    rw [weakConv_iff_tendsto_charFun measurable_projPair]
    intro t
    have key : ∀ f g : ℝ → ℝ, (∀ x, |f x| ≤ 1) → (∃ K, LipschitzWith K f) →
        (∀ x, |g x| ≤ 1) → (∃ K, LipschitzWith K g) →
        Tendsto (fun n => ∫ v, coordMul f g v ∂((projSample μ n).map (projPair n))) atTop
          (𝓝 (∫ v, coordMul f g v ∂((L.prod L).map (toLp 2)))) := by
      rintro f g hf1 ⟨Kf, hKf⟩ hg1 ⟨Kg, hKg⟩
      rw [integral_coordMul_map_prod hKf.continuous hKg.continuous]
      refine (h.tendsto_integral_mul_integral h ⟨1, hf1⟩ ⟨Kf, hKf⟩ ⟨1, hg1⟩ ⟨Kg, hKg⟩
        fun n => (hm n f ⟨1, hf1⟩ ⟨Kf, hKf⟩).mul (hm n g ⟨1, hg1⟩ ⟨Kg, hKg⟩)).congr fun n => ?_
      exact integral_mul_projLaw (hZ n) hKf.continuous hKg.continuous hf1 hg1
    have hc := fun s => (⟨_, lipschitzWith_cos_mul s⟩ : ∃ K, LipschitzWith K
      fun a : ℝ => Real.cos (a * s))
    have hs := fun s => (⟨_, lipschitzWith_sin_mul s⟩ : ∃ K, LipschitzWith K
      fun a : ℝ => Real.sin (a * s))
    have hc1 : ∀ s a : ℝ, |Real.cos (a * s)| ≤ 1 := fun s a => Real.abs_cos_le_one _
    have hs1 : ∀ s a : ℝ, |Real.sin (a * s)| ≤ 1 := fun s a => Real.abs_sin_le_one _
    rw [charFun_eq_coordMul _ t]
    refine Tendsto.congr (fun n => (charFun_eq_coordMul _ t).symm) ?_
    exact (((key _ _ (hc1 _) (hc _) (hc1 _) (hc _)).sub
      (key _ _ (hs1 _) (hs _) (hs1 _) (hs _))).ofReal).add
      ((((key _ _ (hs1 _) (hs _) (hc1 _) (hc _)).add
        (key _ _ (hc1 _) (hc _) (hs1 _) (hs _))).ofReal).mul_const _)
  · intro hW
    have hL : IsTightMeasureSet {L} := isTightMeasureSet_singleton
    refine (condWeakConvOuterProb_of_tendsto_integral_mul_self (L₂ := L) hL hm
      fun f g hfb hfl hgb hgl => ?_).2
    obtain ⟨Cf, hCf⟩ := hfb
    obtain ⟨Cg, hCg⟩ := hgb
    obtain ⟨Kf, hKf⟩ := hfl
    obtain ⟨Kg, hKg⟩ := hgl
    have hcont : Continuous (coordMul f g) := by
      have := hKf.continuous; have := hKg.continuous; unfold coordMul; fun_prop
    set F : WithLp 2 (ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (coordMul f g) hcont (Cf * Cg) fun v => by
        rw [Real.norm_eq_abs, coordMul, abs_mul]
        exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0))
    have := hW F
    rw [← integral_coordMul_map_prod hKf.continuous hKg.continuous]
    refine this.congr fun n => ?_
    rw [outerExp_eq_integral (isBoundedMap_comp F _)
        (F.continuous.measurable.comp (measurable_projPair n)),
      integral_mul_projLaw (hZ n) hKf.continuous hKg.continuous hCf hCg,
      integral_map (measurable_projPair n).aemeasurable hcont.aestronglyMeasurable]
    rfl

end Hoeffding

/-! ### Example 1.13.5 for `p = 1` -/

section Example

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
  [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
  {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]

theorem abs_sub_one_le_abs_sq_sub_one {u : ℝ} (hu : 0 ≤ u) : |u - 1| ≤ |u ^ 2 - 1| := by
  rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < u + 1)]
  nlinarith [abs_nonneg (u - 1)]

theorem abs_inv_sub_one_le {u : ℝ} (hu : 0 ≤ u) (h : |u ^ 2 - 1| ≤ 1 / 2) :
    |u⁻¹ - 1| ≤ 2 * |u ^ 2 - 1| := by
  have hu2 : 1 / 2 ≤ u ^ 2 := by have := (abs_le.1 h).1; linarith
  have hhalf : 1 / 2 ≤ u := by nlinarith
  have hpos : 0 < u := by linarith
  have h1 := abs_sub_one_le_abs_sq_sub_one hu
  rw [show u⁻¹ - 1 = (1 - u) / u by field_simp, abs_div, abs_of_pos hpos, abs_sub_comm,
    div_le_iff₀ hpos]
  nlinarith [abs_nonneg (u - 1), abs_nonneg (u ^ 2 - 1)]

omit [∀ n, BorelSpace (E n)] in
theorem projSample_fst (n : ℕ) (S : Set (E n)) :
    projSample μ n {q | q.1 ∈ S} = stdGaussian (E n) S := by
  have : {q : E n × (E n × E n) | q.1 ∈ S} = S ×ˢ univ := by ext q; simp
  rw [this, projSample, Measure.prod_prod, measure_univ, mul_one]

/-- `‖Zₙ‖ / √dₙ → 1` in probability. -/
theorem tendsto_measure_norm_div_sqrt
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => projSample μ n
      {q | ε < |‖q.1‖ / √(Module.finrank ℝ (E n) : ℝ) - 1|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_normSq_stdGaussian hd hε) (fun n => zero_le) fun n => ?_
  refine (projSample_fst (μ := μ) n
    {z | ε < |‖z‖ / √(Module.finrank ℝ (E n) : ℝ) - 1|}).le.trans (measure_mono fun z hz => ?_)
  simp only [mem_ofPred_eq] at hz ⊢
  have e : (‖z‖ / √(Module.finrank ℝ (E n) : ℝ)) ^ 2 = ‖z‖ ^ 2 / Module.finrank ℝ (E n) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hz.trans_le (e ▸ abs_sub_one_le_abs_sq_sub_one (by positivity))

/-- `√dₙ / ‖Zₙ‖ → 1` in probability. -/
theorem tendsto_measure_sqrt_div_norm
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => projSample μ n
      {q | ε < |√(Module.finrank ℝ (E n) : ℝ) / ‖q.1‖ - 1|}) atTop (𝓝 0) := by
  set m : ℝ := min (ε / 2) (1 / 2)
  have hm : 0 < m := lt_min (by positivity) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_normSq_stdGaussian hd hm) (fun n => zero_le) fun n => ?_
  refine (projSample_fst (μ := μ) n
    {z | ε < |√(Module.finrank ℝ (E n) : ℝ) / ‖z‖ - 1|}).le.trans (measure_mono fun z hz => ?_)
  simp only [mem_ofPred_eq] at hz ⊢
  set u : ℝ := ‖z‖ / √(Module.finrank ℝ (E n) : ℝ)
  have e : u ^ 2 = ‖z‖ ^ 2 / Module.finrank ℝ (E n) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hinv : √(Module.finrank ℝ (E n) : ℝ) / ‖z‖ = u⁻¹ := (inv_div _ _).symm
  rw [hinv] at hz
  rw [← e]
  by_contra hno
  push Not at hno
  have h1 := abs_inv_sub_one_le (by positivity : 0 ≤ u) (hno.trans (min_le_right _ _))
  have h2 : 2 * |u ^ 2 - 1| ≤ ε := by linarith [hno.trans (min_le_left _ _)]
  linarith

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] in
theorem scaledProjPair_eq_smul (n : ℕ) (q : E n × (E n × E n)) :
    scaledProjPair n q = (‖q.1‖ / √(Module.finrank ℝ (E n) : ℝ)) • projPair n q := by
  by_cases hz : q.1 = 0
  · simp [scaledProjPair, projPair, hz]
  · have hz' : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hz
    simp only [scaledProjPair, projPair, ← toLp_smul, Prod.smul_mk, smul_eq_mul]
    congr 2 <;> field_simp

omit [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] in
theorem projPair_eq_smul (n : ℕ) (q : E n × (E n × E n)) :
    projPair n q = (√(Module.finrank ℝ (E n) : ℝ) / ‖q.1‖) • scaledProjPair n q := by
  by_cases hz : q.1 = 0
  · simp [scaledProjPair, projPair, hz]
  · have hz' : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hd : (Module.finrank ℝ (E n) : ℝ) ≠ 0 := by
      intro h0
      exact hz ((finrank_zero_iff_forall_zero (K := ℝ)).1 (by exact_mod_cast h0) _)
    have hs : √(Module.finrank ℝ (E n) : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hd))
    simp only [scaledProjPair, projPair, ← toLp_smul, Prod.smul_mk, smul_eq_mul]
    congr 2 <;> field_simp

/-- If the projections converge conditionally to `L`, the Gaussian-mixture functionals of the
laws of `Xₙ / √dₙ` converge to the characteristic function of `L × L`. -/
theorem tendsto_gaussMix_of_condWeakConv
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → E n}
    (hZ : ∀ n, HasLaw (Z n) (stdGaussian (E n)) P) {L : Measure ℝ} [IsProbabilityMeasure L]
    (h : CondWeakConvOuterProb P (fun n ω => projLaw μ n (Z n ω)) atTop L) (s t : ℝ) :
    Tendsto (fun n => (gaussMix (scaledLaw μ) n s t : ℂ)) atTop
      (𝓝 (charFun L s * charFun L t)) := by
  have hJ := (condWeakConvOuterProb_projLaw_iff hZ).1 h
  have hK : WeakConv (projSample μ) (fun n => scaledProjPair n) atTop
      ((L.prod L).map (toLp 2)) := by
    have := hJ.smul_of_tendsto_one
      (c := fun n q => ‖q.1‖ / √(Module.finrank ℝ (E n) : ℝ))
      fun ε hε => tendsto_measure_norm_div_sqrt hd hε
    have e : (fun n => scaledProjPair (E := E) n) =
        fun n q => (‖q.1‖ / √(Module.finrank ℝ (E n) : ℝ)) • projPair n q :=
      funext fun n => funext fun q => scaledProjPair_eq_smul n q
    rw [e]
    exact this
  have := (weakConv_iff_tendsto_charFun measurable_scaledProjPair).1 hK (toLp 2 (s, t))
  simp only [charFun_scaledProjPairLaw, charFun_prod] at this
  exact this

/-- **Example 1.13.5** (random projection, p. 80), for `p = 1`. Let `Eₙ` be finite-dimensional
real inner product spaces with `dₙ = dim Eₙ → ∞`, `μₙ` the law of `Xₙ ∈ Eₙ`, and `Zₙ : Ω → Eₙ`
standard Gaussian vectors. The conditional laws `projLaw μ n Zₙ` of the projection coordinate
`Yₙ = ⟨Zₙ, Xₙ⟩ / ‖Zₙ‖` given `Zₙ` converge to some `L` in outer probability if and only if
the laws of `‖Xₙ‖² / dₙ` converge weakly and `⟨Xₙ, X̃ₙ⟩ / dₙ → 0` in probability for an
independent copy `X̃ₙ` (both expressed through the laws `scaledLaw μ n` of `Xₙ / √dₙ`). The
limit is identified in `eq_rootMix_of_condWeakConv`. -/
theorem condWeakConv_projLaw_iff
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → E n}
    (hZ : ∀ n, HasLaw (Z n) (stdGaussian (E n)) P) :
    (∃ L : Measure ℝ, IsProbabilityMeasure L ∧
      CondWeakConvOuterProb P (fun n ω => projLaw μ n (Z n ω)) atTop L) ↔
    (∃ ρ : ProbabilityMeasure ℝ, Tendsto (normSqLaw (scaledLaw μ)) atTop (𝓝 ρ)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((scaledLaw μ n).prod (scaledLaw μ n))
        {p | ε < |⟪p.1, p.2⟫|}) atTop (𝓝 0) := by
  constructor
  · rintro ⟨L, hLp, h⟩
    have hΦc := tendsto_gaussMix_of_condWeakConv hd hZ h
    have h0 : charFun L 0 = 1 := by simp [charFun_zero]
    have hreal : ∀ s, charFun L s = ((charFun L s).re : ℂ) := by
      intro s
      have h1 := hΦc s 0
      rw [h0, mul_one] at h1
      have him : (charFun L s).im = 0 :=
        tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp h1)
          (tendsto_const_nhds.congr fun n => by simp)
      exact Complex.ext (by simp) (by simp [him])
    refine tendsto_gaussMix_mul_iff.1 ⟨fun s => (charFun L s).re, ?_, fun s t => ?_⟩
    · have := (Complex.continuous_re.comp (continuous_charFun (μ := L))).tendsto 0
      simpa [Function.comp_def, h0] using this
    · have := (Complex.continuous_re.tendsto _).comp (hΦc s t)
      rw [hreal s, hreal t, ← Complex.ofReal_mul, Complex.ofReal_re] at this
      simpa [Function.comp_def] using this
  · rintro ⟨⟨ρ, hρ⟩, hC⟩
    have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
    refine ⟨rootMix ρ, inferInstance, ?_⟩
    rw [condWeakConvOuterProb_projLaw_iff hZ]
    have hK : WeakConv (projSample μ) (fun n => scaledProjPair n) atTop
        (((rootMix ρ).prod (rootMix ρ)).map (toLp 2)) := by
      rw [weakConv_iff_tendsto_charFun measurable_scaledProjPair]
      intro t
      simp only [charFun_scaledProjPairLaw, charFun_prod, charFun_rootMix hρ0, ← Complex.ofReal_mul]
      exact (tendsto_gaussMix_of_tendsto_normSq hρ hC _ _).ofReal
    have := hK.smul_of_tendsto_one
      (c := fun n q => √(Module.finrank ℝ (E n) : ℝ) / ‖q.1‖)
      fun ε hε => tendsto_measure_sqrt_div_norm hd hε
    have e : (fun n => projPair (E := E) n) =
        fun n q => (√(Module.finrank ℝ (E n) : ℝ) / ‖q.1‖) • scaledProjPair n q :=
      funext fun n => funext fun q => projPair_eq_smul n q
    rw [e]
    exact this

/-- **Example 1.13.5**, the limit (p. 80, `p = 1`): if the projections converge conditionally to
`L` and the laws of `‖Xₙ‖² / dₙ` converge weakly to `ρ`, then `L` is the law of `R W` for
`R² ∼ ρ` and `W ∼ N(0, 1)` independent. -/
theorem eq_rootMix_of_condWeakConv
    (hd : Tendsto (fun n => Module.finrank ℝ (E n)) atTop atTop) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ∀ n, Ω → E n}
    (hZ : ∀ n, HasLaw (Z n) (stdGaussian (E n)) P) {L : Measure ℝ} [IsProbabilityMeasure L]
    (h : CondWeakConvOuterProb P (fun n ω => projLaw μ n (Z n ω)) atTop L)
    {ρ : ProbabilityMeasure ℝ} (hρ : Tendsto (normSqLaw (scaledLaw μ)) atTop (𝓝 ρ)) :
    L = rootMix ρ := by
  have hρ0 := measure_Iio_zero_of_tendsto_normSqLaw hρ
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have h1 := tendsto_gaussMix_of_condWeakConv hd hZ h s 0
  rw [show charFun L 0 = 1 by simp [charFun_zero], mul_one] at h1
  have hlim : Tendsto (fun n => gaussMix (scaledLaw μ) n s 0) atTop
      (𝓝 (∫ r, Real.exp (-(s ^ 2 * r) / 2) ∂(ρ : Measure ℝ))) := by
    rw [integral_exp_eq_integral_expNegHalfSqMulPos hρ0]
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ)
      (expNegHalfSqMulPos s)).congr fun n => by rw [gaussMix_zero_right, integral_normSqLaw]
  rw [charFun_rootMix hρ0]
  exact tendsto_nhds_unique h1 hlim.ofReal

end Example

/-! ### Non-vacuity -/

/-- Non-vacuity of `condWeakConv_projLaw_iff` and `eq_rootMix_of_condWeakConv` with a
nondegenerate limit: `Eₙ = ℝⁿ⁺¹`, `Zₙ` the coordinates of the product of the standard Gaussian
laws, and `Xₙ = √(n + 1) e_{Iₙ}` with `Iₙ` uniform on the coordinates. Then `‖Xₙ‖² / dₙ = 1`
and `⟨Xₙ, X̃ₙ⟩ / dₙ` vanishes unless `Iₙ = Ĩₙ`, an event of probability `1 / (n + 1)`; the
projections converge conditionally to `rootMix δ₁ = N(0, 1)`. -/
example : CondWeakConvOuterProb
    (Measure.infinitePi fun n => stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
    (fun n ω => projLaw (fun n => (Measure.uniformOfFinset (Finset.univ : Finset (Fin (n + 1)))).map
      fun i => √((n : ℝ) + 1) • EuclideanSpace.single i (1 : ℝ)) n (ω n)) atTop
    (gaussianReal 0 1) := by
  set U : ∀ n, Measure (Fin (n + 1)) := fun n => Measure.uniformOfFinset Finset.univ with hUdef
  have hU1 : ∀ n (i : Fin (n + 1)), U n {i} = ((n : ℝ≥0∞) + 1)⁻¹ := fun n i => by
    simp [hUdef, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i)]
  have hU : ∀ n, IsProbabilityMeasure (U n) := fun n => by
    refine ⟨?_⟩
    simp only [hUdef, Measure.uniformOfFinset, FunLike.coe_sum, Finset.sum_apply,
      _root_.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  set e : ∀ n, Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun n i => EuclideanSpace.single i (1 : ℝ)
  set μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + 1))) := fun n =>
    (U n).map fun i => √((n : ℝ) + 1) • EuclideanSpace.single i (1 : ℝ)
  have hd : Tendsto (fun n => Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) atTop atTop := by
    simp only [finrank_euclideanSpace_fin]
    exact tendsto_add_atTop_nat 1
  have hZ : ∀ n, HasLaw (fun ω : (∀ n, EuclideanSpace ℝ (Fin (n + 1))) => ω n)
      (stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))
      (Measure.infinitePi fun n => stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) := fun n =>
    (measurePreserving_eval_infinitePi
      (fun n => stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))) n).hasLaw
  have hsc : ∀ n, scaledLaw μ n = (U n).map (e n) := fun n => by
    rw [scaledLaw, Measure.map_map (by fun_prop) (measurable_of_finite _)]
    congr 1
    funext i
    have hpos : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    simp only [Function.comp_apply, finrank_euclideanSpace_fin, e, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hpos.ne', one_smul]
  have hns : ∀ n, normSqLaw (scaledLaw μ) n = ⟨Measure.dirac 1, inferInstance⟩ := fun n => by
    refine Subtype.ext ?_
    change (scaledLaw μ n).map (fun x => ‖x‖ ^ 2) = _
    rw [hsc, Measure.map_map (by fun_prop) (measurable_of_finite _)]
    have : (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ 2) ∘ e n = fun _ => (1 : ℝ) :=
      funext fun i => by simp [e, PiLp.norm_single]
    rw [this, Measure.map_const, measure_univ, one_smul]
  have hρ : Tendsto (normSqLaw (scaledLaw μ)) atTop
      (𝓝 (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    tendsto_const_nhds.congr fun n => (hns n).symm
  have hC : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((scaledLaw μ n).prod (scaledLaw μ n))
      {p | ε < |⟪p.1, p.2⟫|}) atTop (𝓝 0) := by
    intro ε hε
    have hbound : ∀ n, ((scaledLaw μ n).prod (scaledLaw μ n)) {p | ε < |⟪p.1, p.2⟫|} ≤
        ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) | ε < |⟪p.1, p.2⟫|} :=
        measurableSet_lt measurable_const ((continuous_fst.inner continuous_snd).abs.measurable)
      rw [hsc, Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
        Measure.map_apply (measurable_of_finite _) hS]
      calc ((U n).prod (U n)) (Prod.map (e n) (e n) ⁻¹' {p | ε < |⟪p.1, p.2⟫|})
          ≤ ((U n).prod (U n)) (⋃ i, ({i} : Set (Fin (n + 1))) ×ˢ {i}) := by
            refine measure_mono fun q hq => ?_
            simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, e,
              EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul] at hq
            simp only [mem_iUnion, mem_prod, mem_singleton_iff]
            by_cases hij : q.2 = q.1
            · exact ⟨q.1, rfl, hij⟩
            · simp [Ne.symm hij] at hq
              linarith
        _ ≤ ∑ i, ((U n).prod (U n)) (({i} : Set (Fin (n + 1))) ×ˢ {i}) :=
            measure_iUnion_fintype_le _ _
        _ = ((n : ℝ≥0∞) + 1)⁻¹ := by
            simp only [Measure.prod_prod, hU1, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      hbound
  obtain ⟨L, hLp, hL⟩ := (condWeakConv_projLaw_iff (μ := μ) hd hZ).2 ⟨⟨_, hρ⟩, hC⟩
  have hLeq := eq_rootMix_of_condWeakConv hd hZ hL hρ
  have hroot : rootMix (Measure.dirac 1) = gaussianReal 0 1 := by
    rw [rootMix, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    have : ((fun p : ℝ × ℝ => √p.1 * p.2) ∘ Prod.mk 1) = id := funext fun w => by simp
    rw [this, Measure.map_id]
  rw [hLeq] at hL
  simpa [hroot] using hL

end EmpiricalProcess
