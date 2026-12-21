/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.AndersonRisk

/-!
# The local asymptotic minimax theorem

van der Vaart and Wellner (2023), §3.12, Theorem 3.12.5 (p. 563) and its proof (pp. 563–565).
The set-up and the statement `MinimaxTheoremStatement` are those of
`EmpiricalProcess.Statistics.Convolution`.

## Main results

* `lintegral_le_minimaxRisk`: **Theorem 3.12.5** for a Hilbert space `H`, a separable normed
  space `B`, measurable `rₙ(Tₙ − κₙ(0))` and every subconvex loss `ℓ`:
  `E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))` (`minimaxRisk`), with no
  regularity of `Tₙ`. `minimax_of_measurable` is the same in the shape of
  `MinimaxTheoremStatement` (with `τ(B')`-subconvex `ℓ`), and
  `minimax_of_measurable_of_finiteDimensional` the case of finite-dimensional `H`.
* `lintegral_le_minimaxRisk_cylinder`: step (a) of the proof, for losses
  `∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`) with `βᵢ : B → E` continuous linear into a
  finite-dimensional `E` and `Kᵢ` compact, convex, symmetric, and one finite orthonormal family.
* `lintegral_le_minimaxRisk_of_cylinder`: step (b), the passage to general subconvex `ℓ`
  (dyadic approximation, Hahn–Banach and Lindelöf: `exists_seq_abs_le_iff`). With
  `B' = B*` this is the book's Example 3.12.6 (p. 565): for Borel measurable estimators in a
  separable space the theorem holds for every (norm-)subconvex loss.
* Ingredients: `weakConv_tilt_of_weakConv` (Le Cam's third lemma along `∑ⱼaⱼhⱼ` for a statistic
  with values in any metric space, without regularity); `exists_ultrafilter_liminf_le` (the
  subnet attaining the minimax value); `exists_weakConv_prodMk_of_ultrafilter` (Prohorov along
  an arbitrary ultrafilter); `normalPi_withDensity_tilt` (the Gaussian posterior);
  `gaussian_risk_le_of_tilted_risk_le` (the Bayes step with Anderson's lemma);
  `exists_orthonormal_norm_sq_eq` and `lintegral_cylinderLoss_eq` (identification of `β(G)`).

## Deviations from the book

* Subnets are ultrafilters on `ℕ`: `exists_ultrafilter_liminf_le` gives one finer than the
  book's subnet `{n_I}`, and Prohorov's theorem then needs no further subnet.
* The one-point compactification of `ℝ^{pᵢ}` is replaced by the closed unit ball of `Eᶥ`
  through `toBall y = y/(1 + ‖y‖)` (library's own); a limit point on the unit sphere plays the
  role of `∞`. The open sets of the portmanteau step are the escape sets `escapeSet`.
* The shift `rₙ(κₙ(h) − κₙ(0)) → κ̇(h)` is handled by replacing `Kᵢ` with its closed
  `η`-neighbourhood; `η ↓ 0` and the book's `λ ↓ 0` (here the prior variance `t = λ⁻¹ → ∞`) are
  taken together through Fatou's lemma.
* The average over `a ~ Nₖ(0, λ⁻¹I)` is computed explicitly: the tilted prior is a multiple of
  the posterior `Nₖ(sΔ, sI)`, `s = t/(1 + t)` (`normalPi_withDensity_tilt`), and Anderson's
  lemma is applied conditionally on the limit `(X, Δ)`, so no auxiliary `Wλ` is constructed.
* The book's last step "taking the limit along finite-dimensional subspaces of `H`" is replaced,
  for complete `H`, by choosing the finite-dimensional subspace spanned by the Riesz
  representatives of the finitely many functionals `b ∘ βᵢ ∘ κ̇`
  (`exists_orthonormal_sum_sq_eq`), which gives the law of `βᵢ(G)` exactly.
* In step (b) the countable intersection `C = ⋂ₙ {|bₙy| ≤ cₙ}` holds on all of `B` (separable)
  rather than on the support of `G`, with `B' = B*`; `ℓ_r → ℓ` and Fatou's lemma replace
  `ℓ_r ↑ ℓ`.
* Measurability: `rₙ(Tₙ − κₙ(0))` is assumed Borel measurable into a separable `B`, which
  replaces the book's asymptotic `B'`-measurability; with it the theorem holds for every
  subconvex (norm-closed sublevel sets) `ℓ`, so `τ(B')`-subconvexity is not needed, and `B'`
  need not separate points. Completeness of `B` and the tightness part of `IsKappaGaussian` are
  not used.

## Not formalized

* The general case (Theorem 3.12.5 as stated) is
  `minimaxTheoremStatement` in `EmpiricalProcess.Statistics.LocalMinimaxAsymptotic`. Incomplete
  inner product spaces `H` are covered by `lintegral_le_minimaxRisk_general` and
  `minimax_of_measurable_general` (`EmpiricalProcess.Statistics.LocalMinimaxIncomplete`).
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! Auxiliary notions and lemmas specific to this proof live in `EmpiricalProcess.Minimax`. -/
namespace Minimax
end Minimax

open Minimax

section GaussianPrior

/-- The standard normal law `Nₖ(0, I)` on `ℝᵏ`, as a product measure. -/
noncomputable abbrev Minimax.stdNormalPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 1

/-- Under `Nₖ(0, I)`, `∑ᵢ cᵢuᵢ ~ N(0, ∑ᵢ cᵢ²)`. -/
theorem Minimax.map_stdNormalPi_sum_mul {k : ℕ} (c : Fin k → ℝ) :
    (stdNormalPi k).map (fun u => ∑ i, c i * u i) =
      gaussianReal 0 (∑ i, c i ^ 2).toNNReal := by
  have hm : Measurable fun u : Fin k → ℝ => ∑ i, c i * u i :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal,
    Real.coe_toNNReal _ (by positivity)]
  have h1 : ∀ u : Fin k → ℝ, Complex.exp (t * ((∑ i, c i * u i : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((t * c i : ℝ) * (u i : ℂ) * Complex.I) := by
    intro u
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod
    (f := fun i (x : ℝ) => Complex.exp ((t * c i : ℝ) * (x : ℂ) * Complex.I))]
  have h2 : ∀ i, ∫ x, Complex.exp ((t * c i : ℝ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(((t * c i) ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    have := charFun_gaussianReal (μ := 0) (v := 1) (t * c i)
    rw [charFun_apply_real] at this
    rw [this]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [mul_pow, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- The posterior variance `t/(1 + t)` of the Gaussian shift model `δ ~ N(a, 1)` under the prior
`a ~ N(0, t)` (library notation). -/
noncomputable def Minimax.postVar (t : ℝ≥0) : ℝ≥0 := t / (1 + t)

/-- The normalizing constant of the one-dimensional posterior (library notation). -/
noncomputable def Minimax.tiltConst (t : ℝ≥0) (δ : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.sqrt (2 * Real.pi * postVar t) *
    Real.exp (postVar t * δ ^ 2 / 2)

theorem Minimax.tiltConst_nonneg (t : ℝ≥0) (δ : ℝ) : 0 ≤ tiltConst t δ := by
  unfold tiltConst; positivity

theorem Minimax.postVar_ne_zero {t : ℝ≥0} (ht : t ≠ 0) : postVar t ≠ 0 :=
  div_ne_zero ht (by positivity)

theorem Minimax.coe_postVar (t : ℝ≥0) : ((postVar t : ℝ≥0) : ℝ) = (t : ℝ) / (1 + t) := by
  simp [postVar]

/-- **One-dimensional Gaussian posterior.** The prior `N(0, t)` tilted by the likelihood ratio
`exp(aδ − a²/2)` of `N(a, 1)` against `N(0, 1)` at the observation `δ` is a multiple of the
posterior `N(sδ, s)`, `s = t/(1 + t)`. -/
theorem Minimax.gaussianReal_withDensity_tilt {t : ℝ≥0} (ht : t ≠ 0) (δ : ℝ) :
    (gaussianReal 0 t).withDensity (fun a => ENNReal.ofReal (Real.exp (a * δ - a ^ 2 / 2))) =
      ENNReal.ofReal (tiltConst t δ) • gaussianReal (postVar t * δ) (postVar t) := by
  have hs := postVar_ne_zero ht
  rw [gaussianReal_of_var_ne_zero _ ht, gaussianReal_of_var_ne_zero _ hs,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  funext a
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (tiltConst_nonneg _ _)]
  congr 1
  have hT : (0 : ℝ) < t := lt_of_le_of_ne t.2 (Ne.symm (by exact_mod_cast ht))
  have hS : 0 < Real.sqrt (2 * Real.pi * (postVar t : ℝ)) :=
    Real.sqrt_pos.2 (by rw [coe_postVar]; positivity)
  simp only [gaussianPDFReal, tiltConst]
  rw [show (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.sqrt (2 * Real.pi * postVar t) *
      Real.exp (postVar t * δ ^ 2 / 2) * ((Real.sqrt (2 * Real.pi * postVar t))⁻¹ *
        Real.exp (-(a - postVar t * δ) ^ 2 / (2 * postVar t))) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.exp (postVar t * δ ^ 2 / 2) *
        Real.exp (-(a - postVar t * δ) ^ 2 / (2 * postVar t))) by
    field_simp]
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [coe_postVar]
  field_simp
  ring

/-- The product prior `Nₖ(0, tI)` on `ℝᵏ` (library notation). -/
noncomputable abbrev Minimax.normalPi (k : ℕ) (t : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k => gaussianReal 0 t

/-- The likelihood ratio `exp(∑ᵢ aᵢδᵢ − ½∑ᵢ aᵢ²)` of `Nₖ(a, I)` against `Nₖ(0, I)` at `δ`,
as a function of the parameter `a`. -/
noncomputable def Minimax.tiltDensity {k : ℕ} (δ a : Fin k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, a i * δ i - (∑ i, a i ^ 2) / 2))

theorem Minimax.measurable_tiltDensity {k : ℕ} (δ : Fin k → ℝ) : Measurable (tiltDensity δ) := by
  unfold tiltDensity
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  exact (Finset.measurable_sum Finset.univ (f := fun i (a : Fin k → ℝ) => a i * δ i)
    fun i _ => (measurable_pi_apply (X := fun _ : Fin k => ℝ) i).mul_const (δ i)).sub
    ((Finset.measurable_sum Finset.univ (f := fun i (a : Fin k → ℝ) => a i ^ 2)
      fun i _ => (measurable_pi_apply (X := fun _ : Fin k => ℝ) i).pow_const 2).div_const 2)

/-- **Gaussian posterior** (the computation behind "the average of the right side" with
`a ~ Nₖ(0, λ⁻¹I)` in step (a) of the proof of Theorem 3.12.5, p. 564). The prior `Nₖ(0, tI)`
tilted by the likelihood ratio `tiltDensity δ` is a finite multiple of the posterior
`Nₖ(sδ, sI)`, `s = t/(1 + t)`, written as the image of `Nₖ(0, I)` under
`u ↦ sδ + √s u`. -/
theorem normalPi_withDensity_tilt {k : ℕ} {t : ℝ≥0} (ht : t ≠ 0) (δ : Fin k → ℝ) :
    ∃ C : ℝ≥0, (normalPi k t).withDensity (tiltDensity δ) =
      (C : ℝ≥0∞) • (stdNormalPi k).map
        (fun u i => postVar t * δ i + Real.sqrt (postVar t) * u i) := by
  set s := postVar t with hsdef
  have hs := postVar_ne_zero ht
  -- the posterior as a product measure
  have hmap : (stdNormalPi k).map (fun u i => s * δ i + Real.sqrt s * u i) =
      Measure.pi fun i => gaussianReal (s * δ i) s := by
    rw [Measure.pi_map_pi (f := fun i (x : ℝ) => s * δ i + Real.sqrt s * x)
      (fun i => by fun_prop)]
    congr 1
    funext i
    have : (fun x : ℝ => s * δ i + Real.sqrt s * x) =
        (· + s * δ i) ∘ (Real.sqrt s * ·) := by
      funext x; simp [add_comm]
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · simp
    · ext
      simp
  -- the tilted prior as a product measure
  have hbox : (normalPi k t).withDensity (tiltDensity δ) =
      Measure.pi fun i => (tiltConst t (δ i)).toNNReal • gaussianReal (s * δ i) s := by
    refine (Measure.pi_eq fun S hS => ?_).symm
    set g : Fin k → ℝ → ℝ := fun i => (S i).indicator fun x => Real.exp (x * δ i - x ^ 2 / 2)
      with hg
    have hgm : ∀ i, Measurable (g i) := fun i => (by fun_prop : Measurable fun x : ℝ =>
      Real.exp (x * δ i - x ^ 2 / 2)).indicator (hS i)
    have hg0 : ∀ i x, 0 ≤ g i x := fun i x => by
      simp only [hg]; exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
    have hgb : ∀ i x, g i x ≤ Real.exp (δ i ^ 2 / 2) := fun i x => by
      simp only [hg]
      by_cases hx : x ∈ S i
      · rw [Set.indicator_of_mem hx]
        exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x - δ i)])
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    have hind : (univ.pi S).indicator (tiltDensity δ) =
        fun a => ENNReal.ofReal (∏ i, g i (a i)) := by
      funext a
      by_cases ha : a ∈ univ.pi S
      · rw [Set.indicator_of_mem ha]
        have : ∀ i, g i (a i) = Real.exp (a i * δ i - a i ^ 2 / 2) := fun i =>
          Set.indicator_of_mem (ha i (mem_univ i)) _
        simp only [this, ← Real.exp_sum, tiltDensity]
        congr 2
        rw [Finset.sum_sub_distrib, Finset.sum_div]
      · rw [Set.indicator_of_notMem ha]
        obtain ⟨i, -, hi⟩ := not_forall₂.1 ha
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
          ENNReal.ofReal_zero]
    have hint : Integrable (fun a : Fin k → ℝ => ∏ i, g i (a i)) (normalPi k t) := by
      refine Integrable.of_bound (C := ∏ i, Real.exp (δ i ^ 2 / 2)) ?_
        (Eventually.of_forall fun a => ?_)
      · exact (Finset.measurable_prod _ fun i _ =>
          (hgm i).comp (measurable_pi_apply i)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Finset.abs_prod]
        gcongr with i
        rw [abs_of_nonneg (hg0 i _)]; exact hgb i _
    have hinti : ∀ i, Integrable (g i) (gaussianReal 0 t) := fun i =>
      Integrable.of_bound (hgm i).aestronglyMeasurable (Real.exp (δ i ^ 2 / 2))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg0 i x)]; exact hgb i x)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hS),
      ← lintegral_indicator (MeasurableSet.univ_pi hS), hind,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun a =>
        Finset.prod_nonneg fun i _ => hg0 i _),
      integral_fintype_prod_eq_prod (f := g),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hg0 i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hinti i) (Eventually.of_forall (hg0 i))]
    have h1 := congrArg (fun m : Measure ℝ => m (S i)) (gaussianReal_withDensity_tilt ht (δ i))
    simp only [withDensity_apply _ (hS i), _root_.smul_apply, smul_eq_mul] at h1
    have hl : ∫⁻ x, ENNReal.ofReal (g i x) ∂gaussianReal 0 t =
        ∫⁻ x in S i, ENNReal.ofReal (Real.exp (x * δ i - x ^ 2 / 2)) ∂gaussianReal 0 t := by
      rw [← lintegral_indicator (hS i)]
      congr 1
      funext x
      by_cases hx : x ∈ S i <;> simp [hg, hx]
    rw [hl, h1, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul]
    rfl
  refine ⟨∏ i, (tiltConst t (δ i)).toNNReal, ?_⟩
  rw [hbox, hmap]
  refine Measure.pi_eq fun S hS => ?_
  simp only [_root_.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib]

end GaussianPrior

section Tilt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- The map `(x, δ) ↦ (x, exp(∑ⱼ aⱼδⱼ − ½∑ⱼ aⱼ²))` that carries the joint limit of a statistic
and the log-likelihood processes to the input of Le Cam's third lemma (library notation). -/
noncomputable def Minimax.tiltMap {k : ℕ} (a : Fin k → ℝ) (p : D × (Fin k → ℝ)) : D × ℝ :=
  (p.1, Real.exp (∑ j, a j * p.2 j - (∑ j, a j ^ 2) / 2))

omit [MeasurableSpace D] [BorelSpace D] in
theorem Minimax.continuous_tiltMap {k : ℕ} (a : Fin k → ℝ) : Continuous (tiltMap (D := D) a) := by
  unfold tiltMap; fun_prop

/-- **Le Cam's third lemma along the local alternatives `h = ∑ⱼ aⱼhⱼ`** (the step "by the same
arguments as in the proof of the convolution theorem" in step (a) of the proof of
Theorem 3.12.5, p. 564). Let the experiments be asymptotically normal (in the components of
`AsymptoticallyNormal`) and `h₁, …, hₖ` orthonormal. If along a subnet of `{n}` (a nontrivial
filter `l ≤ atTop`) a statistic `Xₙ` with values in a metric space converges jointly with the
log-likelihood processes, `(Xₙ, Δₙ,h₁, …, Δₙ,hₖ) ⇝ M` under `Pₙ,₀`, then for every `a ∈ ℝᵏ`,
`Xₙ ⇝ L_a` under `Pₙ,∑aⱼhⱼ`, where `L_a(A) = E 1_A(X) exp(∑ⱼ aⱼΔⱼ − ½∑ⱼ aⱼ²)` for
`(X, Δ) ~ M` (`leCamLaw`). No regularity of `Xₙ` is assumed. The proof is the first five steps
of `tiltIdentity_of_weakConv`, with `rₙ(Tₙ − κₙ(0))` replaced by `Xₙ`. -/
theorem weakConv_tilt_of_weakConv {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ}
    (hLR : ∀ n h, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : ∀ h, Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop
      (𝓝 0))
    (hΔ : ∀ (k : ℕ) (hs : Fin k → H), ∃ ν : Measure (Fin k → ℝ), IsProbabilityMeasure ν ∧
      WeakConv (fun n => P n 0) (fun n x j => Δ n (hs j) x) atTop ν ∧
      ∀ a : Fin k → ℝ, ν.map (fun y => ∑ j, a j * y j) = gaussianReal 0 (‖∑ j, a j • hs j‖₊ ^ 2))
    {X : ∀ n, 𝒳 n → D} {k : ℕ} {hs : Fin k → H} (hhs : Orthonormal ℝ hs)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (D × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (X n x, fun j => Δ n (hs j) x)) l M)
    (a : Fin k → ℝ) :
    IsProbabilityMeasure (leCamLaw (M.map (tiltMap a))) ∧
      WeakConv (fun n => P n (∑ j, a j • hs j)) X l (leCamLaw (M.map (tiltMap a))) := by
  set h : H := ∑ j, a j • hs j with hh
  have hnorm : ‖h‖ ^ 2 = ∑ j, a j ^ 2 := norm_sum_smul_sq_of_orthonormal hhs a
  -- Step 1: `Δₙ,ₕ − ∑ aⱼΔₙ,hⱼ → 0` in outer probability under `Pₙ,₀`
  have hD : DistTendstoOuterProb (fun n => P n 0)
      (fun n x => Δ n h x - ∑ j, a j * Δ n (hs j) x) (fun _ _ => (0 : ℝ)) atTop := by
    obtain ⟨ν', -, hconv', hlaw'⟩ := hΔ (k + 1) (Fin.cons h hs)
    set a' : Fin (k + 1) → ℝ := Fin.cons 1 (-a) with ha'
    have hg : Continuous fun y : Fin (k + 1) → ℝ => ∑ j, a' j * y j := by fun_prop
    have h1 := hconv'.map hg
    have h0 : ‖∑ j, a' j • (Fin.cons h hs : Fin (k + 1) → H) j‖₊ ^ 2 = 0 := by
      simp [Fin.sum_univ_succ, ha', hh]
    rw [hlaw', h0, gaussianReal_zero_var] at h1
    refine (weakConv_dirac_iff (0 : ℝ)).1 ?_
    convert h1 using 1
    funext n x
    simp [Fin.sum_univ_succ, ha', sub_eq_add_neg]
  -- Step 2: Slutsky's lemma
  have h2 : WeakConv (fun n => P n 0)
      (fun n x => (X n x, Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))) l (M.map (tiltMap a)) := by
    have := weakConv_map_prod_const hM (fun ε hε => (hD ε hε).mono_left hl)
      (h := fun p : (D × (Fin k → ℝ)) × ℝ =>
        (p.1.1, Real.exp (∑ j, a j * p.1.2 j + p.2 - ‖h‖ ^ 2 / 2))) (by fun_prop)
    convert this using 1
    · funext n x
      simp
    · congr 1
      funext p
      simp only [tiltMap, add_zero, hnorm]
  -- Step 3: the likelihood ratio differs on a set of vanishing probability
  have h3 : WeakConv (fun n => P n 0)
      (fun n x => (X n x, likelihoodRatio (P n h) (P n 0) x)) l (M.map (tiltMap a)) := by
    refine h2.of_distTendstoOuterProb fun ε hε => ?_
    have hbound : ∀ n, P n 0 {x | ε < dist (X n x, Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
        (X n x, likelihoodRatio (P n h) (P n 0) x)} ≤
        P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0} := by
      intro n
      have hae := hLR n h
      rw [ae_iff] at hae
      calc _ ≤ P n 0 ({x | likelihoodRatio (P n h) (P n 0) x = 0} ∪
            {x | ¬(0 < likelihoodRatio (P n h) (P n 0) x →
              likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))}) := by
            refine measure_mono fun x hx => ?_
            by_contra hc
            simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
            obtain ⟨hne, himp⟩ := hc
            have hpos : 0 < likelihoodRatio (P n h) (P n 0) x :=
              lt_of_le_of_ne (likelihoodRatio_nonneg _ _ _) (Ne.symm hne)
            simp only [mem_ofPred_eq, himp hpos, dist_self] at hx
            exact lt_irrefl _ (hε.trans hx)
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hae, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hLR0 h).mono_left hl)
      (fun _ => bot_le) hbound
  -- Step 4: contiguity from log-normality (Example 3.11.6)
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ k hs
  have hsnd : M.map Prod.snd = ν :=
    WeakConv.unique (hM.map continuous_snd) fun f => (hνconv f).mono_left hl
  have hVlaw : (M.map (tiltMap a)).map Prod.snd =
      (gaussianReal (-((‖h‖₊ ^ 2 : ℝ≥0) : ℝ) / 2) (‖h‖₊ ^ 2)).map Real.exp := by
    rw [Measure.map_map measurable_snd (continuous_tiltMap a).measurable]
    have : (Prod.snd ∘ tiltMap (D := D) a) = Real.exp ∘ (fun t => t - ‖h‖ ^ 2 / 2) ∘
        (fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ Prod.snd := by
      funext p
      simp [tiltMap, hnorm]
    rw [this, ← Measure.map_map Real.measurable_exp (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
      measurable_snd, hsnd, hνlaw, gaussianReal_map_sub_const]
    congr 2
    simp only [NNReal.coe_pow, coe_nnNorm, zero_sub]
    ring
  have hcontig : Contiguous (fun n => P n h) (fun n => P n 0) l := by
    have h3' : WeakConv (fun n => P n 0) (fun n => likelihoodRatio (P n h) (P n 0)) l
        ((M.map (tiltMap a)).map Prod.snd) := by
      have := h3.map continuous_snd
      simpa only using this
    rw [hVlaw] at h3'
    have := contiguous_of_logNormal h3'
    exact (this.2.2 rfl).2
  -- Step 5: Le Cam's third lemma
  exact hcontig.leCam_third h3

end Tilt

section Compactify

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homeomorphism `y ↦ y/(1 + ‖y‖)` of `E` onto its open unit ball. Together with the unit
sphere it plays the role of the one-point compactification of `ℝᵖ` in step (a) of the proof of
Theorem 3.12.5 (p. 563): the closed unit ball is a compactification of `E` (library
notation). -/
noncomputable def Minimax.toBall (y : E) : E := (1 + ‖y‖)⁻¹ • y

/-- The inverse `x ↦ x/(1 − ‖x‖)` of `toBall` on the open unit ball (library notation). -/
noncomputable def Minimax.fromBall (x : E) : E := (1 - ‖x‖)⁻¹ • x

theorem Minimax.norm_toBall (y : E) : ‖toBall y‖ = ‖y‖ / (1 + ‖y‖) := by
  rw [toBall, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity), inv_mul_eq_div]

theorem Minimax.norm_toBall_lt_one (y : E) : ‖toBall y‖ < 1 := by
  rw [norm_toBall, div_lt_one (by positivity)]; linarith

theorem Minimax.fromBall_toBall (y : E) : fromBall (toBall y) = y := by
  have h1 : 1 - ‖toBall y‖ = (1 + ‖y‖)⁻¹ := by
    rw [norm_toBall]; field_simp; ring
  rw [fromBall, h1, inv_inv, toBall, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem Minimax.toBall_fromBall {x : E} (hx : ‖x‖ < 1) : toBall (fromBall x) = x := by
  have hpos : 0 < 1 - ‖x‖ := by linarith
  have h1 : 1 + ‖fromBall x‖ = (1 - ‖x‖)⁻¹ := by
    rw [fromBall, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    field_simp; ring
  rw [toBall, h1, inv_inv, fromBall, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

theorem Minimax.continuous_toBall : Continuous (toBall : E → E) := by
  unfold toBall
  exact ((continuous_const.add continuous_norm).inv₀ fun y =>
    (by positivity : (0 : ℝ) < 1 + ‖y‖).ne').smul continuous_id

theorem Minimax.measurable_fromBall [MeasurableSpace E] [BorelSpace E] :
    Measurable (fromBall : E → E) := by
  unfold fromBall
  exact ((measurable_const.sub measurable_norm).inv).smul measurable_id

/-- The event, in the compactified coordinates, that the shifted statistic leaves `K`: `x` lies
on or outside the unit sphere ("at infinity"), or `x = toBall y` with `y − v ∉ K`
(library notation). -/
def Minimax.escapeSet (K : Set E) (v : E) : Set E := {x | 1 ≤ ‖x‖ ∨ fromBall x - v ∉ K}

theorem Minimax.toBall_mem_escapeSet_iff {K : Set E} {v y : E} :
    toBall y ∈ escapeSet K v ↔ y - v ∉ K := by
  simp only [escapeSet, mem_ofPred_eq, fromBall_toBall, not_le.2 (norm_toBall_lt_one y),
    false_or]

theorem Minimax.compl_escapeSet (K : Set E) (v : E) :
    (escapeSet K v)ᶜ = toBall '' ((· + v) '' K) := by
  ext x
  simp only [escapeSet, mem_compl_iff, mem_ofPred_eq, not_or, not_le, not_not, mem_image]
  constructor
  · rintro ⟨hx, hK⟩
    exact ⟨fromBall x, ⟨_, hK, sub_add_cancel _ _⟩, toBall_fromBall hx⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨norm_toBall_lt_one _, ?_⟩
    rwa [fromBall_toBall, add_sub_cancel_right]

/-- For compact `K`, the escape set is open: its complement is the continuous image of the
compact set `K + v`. -/
theorem Minimax.isOpen_escapeSet {K : Set E} (hK : IsCompact K) (v : E) :
    IsOpen (escapeSet K v) := by
  rw [← isClosed_compl_iff, compl_escapeSet]
  exact ((hK.image (continuous_id.add continuous_const)).image continuous_toBall).isClosed

end Compactify

section AndersonIndicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
theorem Minimax.ofReal_indicator_one {K : Set E} (y : E) :
    ENNReal.ofReal (Kᶜ.indicator 1 y) = Kᶜ.indicator 1 y := by
  by_cases hy : y ∈ Kᶜ <;> simp [hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The indicator of the complement of a closed, convex, symmetric set is subconvex. -/
theorem Minimax.subconvex_indicator_compl {K : Set E} (hKc : IsClosed K) (hKv : Convex ℝ K)
    (hKs : ∀ y ∈ K, -y ∈ K) : Subconvex (Kᶜ.indicator (1 : E → ℝ)) := by
  refine ⟨fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y, fun c => ?_⟩
  have hset : {y | Kᶜ.indicator (1 : E → ℝ) y ≤ c} =
      if 1 ≤ c then univ else if 0 ≤ c then K else ∅ := by
    ext y
    by_cases hy : y ∈ K
    · have : Kᶜ.indicator (1 : E → ℝ) y = 0 := Set.indicator_of_notMem (by simpa) _
      split_ifs with h1 h0 <;> simp [hy] <;> linarith
    · have : Kᶜ.indicator (1 : E → ℝ) y = 1 := Set.indicator_of_mem hy _
      split_ifs with h1 h0 <;> simp [hy, h1]
  rw [hset]
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · split_ifs
    exacts [isClosed_univ, hKc, isClosed_empty]
  · split_ifs
    exacts [convex_univ, hKv, convex_empty]
  · have hneg : Kᶜ.indicator (1 : E → ℝ) (-y) = Kᶜ.indicator (1 : E → ℝ) y := by
      by_cases hyK : y ∈ K
      · rw [Set.indicator_of_notMem (by simpa using hKs y hyK),
          Set.indicator_of_notMem (by simpa using hyK)]
      · have : -y ∉ K := fun h => hyK (by simpa using hKs _ h)
        rw [Set.indicator_of_mem (by simpa using this), Set.indicator_of_mem (by simpa using hyK)]
        rfl
    rw [hneg]; exact hy

/-- **Anderson's lemma for `Nₖ(0, I)`-images and indicator losses** (Lemma 3.12.4, finite
dimensional case, as used in step (a) of the proof of Theorem 3.12.5, p. 564): for a closed,
convex, symmetric `K ⊆ E` and `G = ∑ⱼ uⱼVⱼ` with `u ~ Nₖ(0, I)`,
`P(G ∉ K) ≤ P(G + w ∉ K)` for every `w ∈ E`. -/
theorem Minimax.lintegral_indicator_compl_le_add {K : Set E} (hKc : IsClosed K) (hKv : Convex ℝ K)
    (hKs : ∀ y ∈ K, -y ∈ K) {k : ℕ} (V : Fin k → E) (w : E) :
    ∫⁻ u, Kᶜ.indicator 1 (∑ j, u j • V j) ∂stdNormalPi k ≤
      ∫⁻ u, Kᶜ.indicator 1 (∑ j, u j • V j + w) ∂stdNormalPi k := by
  have hℓ := subconvex_indicator_compl hKc hKv hKs
  have hGm : Measurable fun u : Fin k → ℝ => ∑ j, u j • V j :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).smul_const _
  have h := anderson_lintegral_le (μ := stdNormalPi k) (G := fun u => ∑ j, u j • V j)
    (W := fun _ => w) hℓ.1 hℓ.2 hGm isTightMeasureSet_singleton (fun b => ?_)
    measurable_const (indepFun_const_right _ _)
  · simpa only [ofReal_indicator_one] using h
  · refine ⟨(∑ j, b (V j) ^ 2).toNNReal, ?_⟩
    have : (fun u : Fin k → ℝ => b (∑ j, u j • V j)) = fun u => ∑ j, b (V j) * u j := by
      funext u
      simp [map_sum, map_smul, mul_comm]
    rw [this]
    exact map_stdNormalPi_sum_mul _

end AndersonIndicator

section Cthickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `y ∉ K` with `K` closed, then `cₘy ∉ K^{ηₘ}` (closed `ηₘ`-enlargement) eventually,
whenever `cₘ → 1` and `ηₘ → 0`. -/
theorem Minimax.eventually_smul_notMem_cthickening {K : Set E} (hK : IsClosed K) {y : E}
    (hy : y ∉ K)
    {ι : Type*} {l : Filter ι} {c η : ι → ℝ} (hc : Tendsto c l (𝓝 1))
    (hη : Tendsto η l (𝓝 0)) : ∀ᶠ i in l, c i • y ∉ Metric.cthickening (η i) K := by
  have : y ∉ ⋂ (δ : ℝ) (_ : 0 < δ), Metric.cthickening δ K := by
    rwa [← Metric.closure_eq_iInter_cthickening, hK.closure_eq]
  simp only [mem_iInter, not_forall] at this
  obtain ⟨δ, hδ, hyδ⟩ := this
  have h1 : Tendsto (fun i => c i • y) l (𝓝 y) := by
    simpa using hc.smul_const y
  filter_upwards [hη.eventually (gt_mem_nhds (half_pos hδ)),
    h1.eventually (Metric.ball_mem_nhds y (half_pos hδ))] with i hi1 hi2 hmem
  refine hyδ (Metric.mem_cthickening_iff.2 ?_)
  have h3 := Metric.mem_cthickening_iff.1 hmem
  calc Metric.infEDist y K ≤ Metric.infEDist (c i • y) K + edist y (c i • y) :=
        Metric.infEDist_le_infEDist_add_edist
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        · exact h3.trans (ENNReal.ofReal_le_ofReal hi1.le)
        · rw [edist_dist, dist_comm]
          exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hi2).le
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end Cthickening

section Subnet

/-- **The subnet of step (a)** (proof of Theorem 3.12.5, p. 564: "there exists a subnet
`{n_I}` such that the left side of the statement of the theorem equals
`lim_I sup_{h∈I} E_{h*} ℓ(r_{n_I}(T_{n_I} − κ_{n_I}(h)))`"). For risks `R n h ∈ [0, ∞]` with
finite minimax value `m = sup_I liminf_n sup_{h ∈ I} R n h` (the supremum over finite `I`),
there is an ultrafilter `U ≤ atTop` (a universal subnet of `{n}`) along which
`liminf_U R n h ≤ m` for every `h`. The book's subnet is replaced by an ultrafilter so that
the further subnet of the extraction step is the same one. -/
theorem exists_ultrafilter_liminf_le {H : Type*} (R : ℕ → H → ℝ≥0∞)
    (hm : (⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I, R n h) atTop) ≠ ∞) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∀ h, liminf (fun n => R n h) U ≤
      ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I, R n h) atTop := by
  classical
  set m := ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I, R n h) atTop with hmdef
  set A : Finset H × ℕ → Set ℕ :=
    fun q => {n | ⨆ h ∈ q.1, R n h < m + ((q.2 : ℝ≥0∞) + 1)⁻¹} with hA
  have hfreq : ∀ q, ∃ᶠ n in atTop, n ∈ A q := by
    intro q
    have hlt : liminf (fun n => ⨆ h ∈ q.1, R n h) atTop < m + ((q.2 : ℝ≥0∞) + 1)⁻¹ :=
      lt_of_le_of_lt (le_iSup (fun I : Finset H => liminf (fun n => ⨆ h ∈ I, R n h) atTop) q.1)
        (ENNReal.lt_add_right hm (by simp))
    exact frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hmono : ∀ q q' : Finset H × ℕ, q.1 ⊆ q'.1 → q.2 ≤ q'.2 → A q' ⊆ A q := by
    intro q q' h1 h2 n hn
    simp only [hA, mem_ofPred_eq] at hn ⊢
    refine lt_of_le_of_lt (biSup_mono fun h hh => h1 hh) (hn.trans_le ?_)
    gcongr
  set F : Filter ℕ := ⨅ q, atTop ⊓ 𝓟 (A q) with hFdef
  have hF : F.NeBot := by
    refine iInf_neBot_of_directed' (fun q q' => ⟨(q.1 ∪ q'.1, max q.2 q'.2), ?_, ?_⟩)
      fun q => frequently_iff_neBot.1 (hfreq q)
    · exact inf_le_inf_left _
        (principal_mono.2 (hmono _ _ Finset.subset_union_left (le_max_left _ _)))
    · exact inf_le_inf_left _
        (principal_mono.2 (hmono _ _ Finset.subset_union_right (le_max_right _ _)))
  let U : Ultrafilter ℕ := Ultrafilter.of F
  have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
  refine ⟨U, hUF.trans ((iInf_le _ (∅, 0)).trans inf_le_left), fun h => ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (by simpa using hε.ne' : (ε : ℝ≥0∞) ≠ 0)
  have hev : ∀ᶠ n in (U : Filter ℕ), R n h ≤ m + ((N : ℝ≥0∞) + 1)⁻¹ := by
    have hmem : A (({h} : Finset H), N) ∈ F :=
      mem_iInf_of_mem (({h} : Finset H), N) (mem_inf_of_right (mem_principal_self _))
    filter_upwards [hUF hmem] with n hn
    refine le_trans ?_ hn.le
    exact le_iSup₂ (f := fun h' (_ : h' ∈ ({h} : Finset H)) => R n h') h
      (Finset.mem_singleton_self h)
  refine (liminf_le_of_frequently_le' hev.frequently).trans ?_
  gcongr
  exact (ENNReal.inv_le_inv.2 le_self_add).trans hN.le

end Subnet

section Extraction

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- Laws of maps with values in a fixed compact set are uniformly tight. -/
theorem Minimax.isTightMeasureSet_range_of_mem_compact {X : ∀ n, Ω n → E}
    (hX : ∀ n, Measurable (X n))
    {K : Set E} (hK : IsCompact K) (hXK : ∀ n x, X n x ∈ K) :
    IsTightMeasureSet (range fun n => (μ n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  refine fun ε _ => ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.map_apply (hX n) hK.isClosed.measurableSet.compl]
  have : X n ⁻¹' Kᶜ = ∅ := by
    ext x
    simp [hXK n x]
  simp [this]

/-- **Prohorov's theorem along an arbitrary ultrafilter** (the extraction "there is a further
subnet" in step (a) of the proof of Theorem 3.12.5, p. 564), for measurable maps into Polish
spaces: if the laws of `Xₙ` are uniformly tight and `Yₙ ⇝ ν`, then `(Xₙ, Yₙ)` converges weakly
along every ultrafilter `U` on `ℕ`. -/
theorem exists_weakConv_prodMk_of_ultrafilter [SecondCountableTopology E] [CompleteSpace E]
    {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace F] {X : ∀ n, Ω n → E} {Y : ∀ n, Ω n → F} (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hXt : IsTightMeasureSet (range fun n => (μ n).map (X n)))
    {ν : Measure F} [IsProbabilityMeasure ν] (hYν : WeakConv μ Y atTop ν) (U : Ultrafilter ℕ) :
    ∃ M : Measure (E × F), IsProbabilityMeasure M ∧
      WeakConv μ (fun n x => (X n x, Y n x)) U M := by
  have hXY : ∀ n, Measurable fun x => (X n x, Y n x) := fun n => (hX n).prodMk (hY n)
  let law : ℕ → ProbabilityMeasure (E × F) := fun n =>
    ⟨(μ n).map fun x => (X n x, Y n x), inferInstance⟩
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (E × F)) : Measure (E × F)) | m ∈ range law} := by
    refine IsTightMeasureSet.prodMk (hXt.subset ?_)
      ((isTightMeasureSet_range_of_weakConv hY hYν).subset ?_)
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.fst_map_prodMk (hX n) (hY n)).symm⟩
    · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, (Measure.snd_map_prodMk (hX n) (hY n)).symm⟩
  have hc := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨M, -, hM⟩ := (isCompact_iff_ultrafilter_le_nhds.1 hc) (U.map law) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨M, inferInstance, fun f => ?_⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hM f
  refine this.congr fun n => ?_
  show ∫ x, f x ∂((μ n).map fun x => (X n x, Y n x)) = _
  rw [outerExp_eq_integral (isBoundedMap_comp f _) (f.continuous.measurable.comp (hXY n)),
    integral_map (hXY n).aemeasurable f.continuous.aestronglyMeasurable]

end Extraction

section Bayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
theorem Minimax.measurable_tiltDensity_comp {α : Type*} [MeasurableSpace α] {k : ℕ}
    {a δ : α → Fin k → ℝ} (ha : Measurable a) (hδ : Measurable δ) :
    Measurable fun q => tiltDensity (δ q) (a q) := by
  unfold tiltDensity
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  refine (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply i).comp hδ)).sub ?_
  exact (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp ha).pow_const _).div_const _

theorem Minimax.measurable_escapeSet_indicator {K : Set E} (hK : IsClosed K) {α : Type*}
    [MeasurableSpace α] {v : α → E} (hv : Measurable v) {x : α → E} (hx : Measurable x) :
    Measurable fun q => (escapeSet K (v q)).indicator (1 : E → ℝ≥0∞) (x q) := by
  have hS : MeasurableSet {q | x q ∈ escapeSet K (v q)} := by
    have : {q | x q ∈ escapeSet K (v q)} =
        {q | 1 ≤ ‖x q‖} ∪ (fun q => fromBall (x q) - v q) ⁻¹' Kᶜ := by
      ext q; simp [escapeSet]
    rw [this]
    exact (measurableSet_le measurable_const hx.norm).union
      (hK.isOpen_compl.measurableSet.preimage ((measurable_fromBall.comp hx).sub hv))
  have : (fun q => (escapeSet K (v q)).indicator (1 : E → ℝ≥0∞) (x q)) =
      {q | x q ∈ escapeSet K (v q)}.indicator 1 := by
    funext q
    by_cases h : x q ∈ escapeSet K (v q) <;> simp [h]
  rw [this]
  exact measurable_one.indicator hS

/-- The linear combination `∑ⱼ aⱼVⱼ` (library notation). -/
def Minimax.linComb {k : ℕ} (V : Fin k → E) (a : Fin k → ℝ) : E := ∑ j, a j • V j

theorem Minimax.measurable_linComb {k : ℕ} (V : Fin k → E) : Measurable (linComb V) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).smul_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Minimax.indicator_escapeSet_eq {K : Set E} (hKs : ∀ y ∈ K, -y ∈ K) {x v : E}
    (hx : ‖x‖ < 1) :
    (escapeSet K v).indicator (1 : E → ℝ≥0∞) x = Kᶜ.indicator 1 (v - fromBall x) := by
  have hiff : x ∈ escapeSet K v ↔ v - fromBall x ∈ Kᶜ := by
    show (1 ≤ ‖x‖ ∨ fromBall x - v ∉ K) ↔ v - fromBall x ∉ K
    rw [or_iff_right (not_le.2 hx)]
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have := hKs _ h; rwa [neg_sub] at this
    · have := hKs _ h; rwa [neg_sub] at this
  by_cases h : x ∈ escapeSet K v
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.2 h'))]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Minimax.linComb_affine {k : ℕ} (V : Fin k → E) (c d : ℝ) (δ u : Fin k → ℝ) (y : E) :
    linComb V (fun j => c * δ j + d * u j) - y =
      ∑ j, u j • (d • V j) + (linComb V (fun j => c * δ j) - y) := by
  have : linComb V (fun j => c * δ j + d * u j) =
      linComb V (fun j => c * δ j) + ∑ j, u j • (d • V j) := by
    simp only [linComb, add_smul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, smul_comm]
  rw [this]; abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Minimax.smul_linComb {k : ℕ} (c : ℝ) (V : Fin k → E) (u : Fin k → ℝ) :
    c • linComb V u = ∑ j, u j • (c • V j) := by
  simp only [linComb, Finset.smul_sum, smul_comm c]

/-- The loss `∑ᵢ wᵢ 1{xᵢ escapes K'ᵢ + ∑ⱼ aⱼVᵢⱼ}` in the compactified coordinates
(library notation). -/
noncomputable def Minimax.escapeLoss {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → ℝ≥0)
    (V : ι → Fin k → E)
    (K : ι → Set E) (a : Fin k → ℝ) (x : ι → E) : ℝ≥0∞ :=
  ∑ i, (w i : ℝ≥0∞) * (escapeSet (K i) (linComb (V i) a)).indicator 1 (x i)

theorem Minimax.measurable_escapeLoss_uncurry {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → ℝ≥0)
    (V : ι → Fin k → E) {K : ι → Set E} (hKc : ∀ i, IsClosed (K i)) :
    Measurable fun q : (Fin k → ℝ) × (ι → E) => escapeLoss w V K q.1 q.2 :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_escapeSet_indicator (hKc i) ((measurable_linComb _).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).const_mul _

/-- **The Bayes step of the proof of Theorem 3.12.5** (step (a), p. 564: "since this is true for
every `a`, the left side is also bounded below by the average of the right side. Combination
with Lemma 3.12.4 … yields …"). Let `M` be a law of `(X, Δ)` on `Eᶥ × ℝᵏ` such that every
tilted law `E 1_A(X) exp(∑ⱼ aⱼΔⱼ − ½∑ⱼaⱼ²)` has mass one, and suppose the tilted risks of the
escape events of the shifted sets `K'ᵢ + ∑ⱼ aⱼVᵢⱼ` are bounded by `m` for every `a`. Then for
every prior variance `t > 0`, with `s = t/(1 + t)`, the Gaussian risk
`∑ᵢ wᵢ P(√s ∑ⱼ uⱼVᵢⱼ ∉ K'ᵢ)`, `u ~ Nₖ(0, I)`, is bounded by `m`. The proof averages over
`a ~ Nₖ(0, tI)`, computes the Gaussian posterior (`normalPi_withDensity_tilt`) and applies
Anderson's lemma (`lintegral_indicator_compl_le_add`) conditionally on `(X, Δ)`; a value of
`X` on the unit sphere ("at infinity") escapes every set. -/
theorem gaussian_risk_le_of_tilted_risk_le {ι : Type*} [Fintype ι] {k : ℕ}
    {M : Measure ((ι → E) × (Fin k → ℝ))} [IsProbabilityMeasure M]
    (w : ι → ℝ≥0) (V : ι → Fin k → E) {K : ι → Set E} (hKc : ∀ i, IsClosed (K i))
    (hKv : ∀ i, Convex ℝ (K i)) (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    (h1 : ∀ a, ∫⁻ p, tiltDensity p.2 a ∂M = 1) {m : ℝ≥0∞}
    (hm : ∀ a, ∫⁻ p, escapeLoss w V K a p.1 * tiltDensity p.2 a ∂M ≤ m)
    {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1
      (Real.sqrt (postVar t) • linComb (V i) u) ∂stdNormalPi k ≤ m := by
  set s := postVar t with hsdef
  set q := ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1
      (Real.sqrt s • linComb (V i) u) ∂stdNormalPi k with hq
  -- pointwise posterior bound
  have hkey : ∀ x : ι → E, ∀ δ : Fin k → ℝ,
      q * ∫⁻ a, tiltDensity δ a ∂normalPi k t ≤
        ∫⁻ a, escapeLoss w V K a x * tiltDensity δ a ∂normalPi k t := by
    intro x δ
    obtain ⟨C, hC⟩ := normalPi_withDensity_tilt ht δ
    set aff : (Fin k → ℝ) → Fin k → ℝ := fun u i => s * δ i + Real.sqrt s * u i with haff
    have haffm : Measurable aff := measurable_pi_iff.2 fun i => by fun_prop
    have hfx : Measurable fun a => escapeLoss w V K a x := by
      unfold escapeLoss
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_escapeSet_indicator (hKc i) (measurable_linComb _) measurable_const).const_mul _
    have hL : ∫⁻ a, escapeLoss w V K a x * tiltDensity δ a ∂normalPi k t =
        C * ∫⁻ u, escapeLoss w V K (aff u) x ∂stdNormalPi k := by
      have h0 := lintegral_withDensity_eq_lintegral_mul (normalPi k t)
        (measurable_tiltDensity δ) hfx
      simp only [Pi.mul_apply] at h0
      simp_rw [mul_comm (escapeLoss w V K _ x)]
      rw [← h0, hC, lintegral_smul_measure, lintegral_map hfx haffm, smul_eq_mul]
    have hR : ∫⁻ a, tiltDensity δ a ∂normalPi k t = C := by
      have := congrArg (fun m : Measure (Fin k → ℝ) => m univ) hC
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        _root_.smul_apply, smul_eq_mul, measure_univ, mul_one] at this
      exact this
    rw [hL, hR, mul_comm]
    gcongr
    -- `q ≤ ∫ escapeLoss (aff u) x`, coordinatewise by Anderson's lemma
    simp only [escapeLoss]
    have hmK : ∀ i, Measurable fun u : Fin k → ℝ =>
        (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (Real.sqrt s • linComb (V i) u) := fun i => by
      exact (measurable_one.indicator (hKc i).isOpen_compl.measurableSet).comp
        ((measurable_linComb _).const_smul _)
    have hmE : ∀ i, Measurable fun u : Fin k → ℝ =>
        (escapeSet (K i) (linComb (V i) (aff u))).indicator (1 : E → ℝ≥0∞) (x i) := fun i =>
      measurable_escapeSet_indicator (hKc i) ((measurable_linComb _).comp haffm) measurable_const
    rw [hq, lintegral_finsetSum _ fun i _ => (hmK i).const_mul _,
      lintegral_finsetSum _ fun i _ => (hmE i).const_mul _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_const_mul _ (hmK i), lintegral_const_mul _ (hmE i)]
    gcongr (w i : ℝ≥0∞) * ?_
    by_cases hx : 1 ≤ ‖x i‖
    · calc ∫⁻ u, (K i)ᶜ.indicator 1 (Real.sqrt s • linComb (V i) u) ∂stdNormalPi k
          ≤ ∫⁻ _, 1 ∂stdNormalPi k := lintegral_mono fun u =>
            Set.indicator_le (fun _ _ => le_rfl) _
        _ = ∫⁻ u, (escapeSet (K i) (linComb (V i) (aff u))).indicator 1 (x i)
              ∂stdNormalPi k := by
            congr 1; funext u
            rw [Set.indicator_of_mem (show x i ∈ escapeSet _ _ from Or.inl hx), Pi.one_apply]
    · have hx' : ‖x i‖ < 1 := not_le.1 hx
      have hrw : ∀ u, (escapeSet (K i) (linComb (V i) (aff u))).indicator (1 : E → ℝ≥0∞) (x i) =
          (K i)ᶜ.indicator 1 (∑ j, u j • (Real.sqrt s • V i j) +
            (linComb (V i) (fun j => s * δ j) - fromBall (x i))) := by
        intro u
        rw [indicator_escapeSet_eq (hKs i) hx']
        simp only [haff]
        rw [linComb_affine]
      simp_rw [hrw, smul_linComb]
      exact lintegral_indicator_compl_le_add (hKc i) (hKv i) (hKs i) _ _
  -- integrate the pointwise bound against `M` and swap the order of integration
  have hE : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      escapeLoss w V K q.1 q.2.1 := by
    unfold escapeLoss
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_escapeSet_indicator (hKc i) ((measurable_linComb _).comp measurable_fst)
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).const_mul _
  have hT : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      tiltDensity q.2.2 q.1 :=
    measurable_tiltDensity_comp measurable_fst (measurable_snd.comp measurable_snd)
  have hF : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      escapeLoss w V K q.1 q.2.1 * tiltDensity q.2.2 q.1 := hE.mul hT
  calc q = q * ∫⁻ a, ∫⁻ p, tiltDensity p.2 a ∂M ∂normalPi k t := by
        simp [h1]
    _ = ∫⁻ p, q * ∫⁻ a, tiltDensity p.2 a ∂normalPi k t ∂M := by
        rw [lintegral_lintegral_swap hT.aemeasurable,
          lintegral_const_mul _ (hT.lintegral_prod_left' (μ := normalPi k t))]
    _ ≤ ∫⁻ p, ∫⁻ a, escapeLoss w V K a p.1 * tiltDensity p.2 a ∂normalPi k t ∂M :=
        lintegral_mono fun p => hkey p.1 p.2
    _ = ∫⁻ a, ∫⁻ p, escapeLoss w V K a p.1 * tiltDensity p.2 a ∂M ∂normalPi k t :=
        (lintegral_lintegral_swap hF.aemeasurable).symm
    _ ≤ ∫⁻ _, m ∂normalPi k t := lintegral_mono fun a => hm a
    _ = m := by simp

end Bayes

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem Minimax.neg_mem_cthickening {K : Set E} (hKs : ∀ y ∈ K, -y ∈ K) {η : ℝ} {y : E}
    (hy : y ∈ Metric.cthickening η K) : -y ∈ Metric.cthickening η K := by
  rw [Metric.mem_cthickening_iff] at hy ⊢
  refine le_trans ?_ hy
  refine le_iInf₂ fun z hz => ?_
  exact (Metric.infEDist_le_edist_of_mem (hKs z hz)).trans_eq (edist_neg_neg y z)

/-- The loss `∑ᵢ wᵢ 1{βᵢ y ∉ Kᵢ}` of the special form in step (a) of the proof of
Theorem 3.12.5 (p. 563), with `βᵢ : B → E` continuous linear (the book's
`(b'ᵢ,₁, …, b'ᵢ,ₚᵢ)`) and `Kᵢ ⊆ E` (library notation). -/
noncomputable def cylinderLoss {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E)
    (K : ι → Set E) (y : B) : ℝ≥0∞ :=
  ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (β i y)

end Cylinder

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- The local asymptotic minimax risk `sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`
of Theorem 3.12.5 (p. 563), the first supremum over finite `I ⊆ H`, for a loss
`ℓ : B → [0, ∞]` (library notation). The book's display uses the inner risk `E_{h*}`; here it
is the lower integral `∫⁻`. In the theorems below the integrand is measurable (by `hZ`,
`rₙ(Tₙ − κₙ(h)) = rₙ(Tₙ − κₙ(0)) − rₙ(κₙ(h) − κₙ(0))` is measurable, and a subconvex `ℓ` is
lower semicontinuous, hence Borel), so `∫⁻` is both the inner and the outer risk; the
outer-risk form also follows directly, as in `MinimaxTheoremStatement.outer`. -/
noncomputable def minimaxRisk (P : ∀ n, H → Measure (𝒳 n)) (κ : ∀ _ : ℕ, H → B)
    (r : ℕ → B →ₗ[ℝ] B) (T : ∀ n, 𝒳 n → B) (ℓ : B → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I, ∫⁻ x, ℓ (r n (T n x - κ n h)) ∂P n h) atTop

omit [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem minimaxRisk_mono {P : ∀ n, H → Measure (𝒳 n)} {κ : ∀ _ : ℕ, H → B}
    {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B} {ℓ₁ ℓ₂ : B → ℝ≥0∞} (h : ∀ y, ℓ₁ y ≤ ℓ₂ y) :
    minimaxRisk P κ r T ℓ₁ ≤ minimaxRisk P κ r T ℓ₂ :=
  iSup_mono fun _ => liminf_le_liminf (Eventually.of_forall fun _ =>
    iSup₂_mono fun _ _ => lintegral_mono fun _ => h _)

/-- **Theorem 3.12.5, step (a), for one finite orthonormal family** (pp. 563–564). Let the
experiments be asymptotically normal, the parameters regular, and `rₙ(Tₙ − κₙ(0))` measurable
into `B`. For a loss of the special form `ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`), with
`βᵢ : B → E` continuous linear into a finite-dimensional space and `Kᵢ` compact, convex and
symmetric, and for every finite orthonormal family `h₁, …, hₖ` in `H`,
`E ∑ᵢ wᵢ 1{βᵢ(Gₖ) ∉ Kᵢ} ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`, where
`Gₖ = ∑ⱼ Aⱼ κ̇(hⱼ)` for `A ~ Nₖ(0, I)` (so `βᵢ(Gₖ) = ∑ⱼ Aⱼ βᵢκ̇(hⱼ)`).

The proof follows the book: a subnet attaining the minimax value
(`exists_ultrafilter_liminf_le`), a further subnet along which the statistics converge jointly
with the log-likelihood processes, here in the compactification `toBall` of `Eᶥ`
(`exists_weakConv_prodMk_of_ultrafilter`), Le Cam's third lemma (`weakConv_tilt_of_weakConv`)
and the portmanteau theorem for every `a ∈ ℝᵏ`, then the average over `a ~ Nₖ(0, tI)` with
Anderson's lemma (`gaussian_risk_le_of_tilted_risk_le`), and finally `t → ∞` (the book's
`λ ↓ 0`). Deviations: the subnets are ultrafilters; the one-point compactification of `ℝ^{pᵢ}`
is replaced by the closed unit ball of `E` (`toBall`), which is compact for every
finite-dimensional `E`; the shift `rₙ(κₙ(h) − κₙ(0)) → κ̇(h)` is absorbed by enlarging `Kᵢ` to
its closed `η`-neighbourhood and letting `η ↓ 0` together with `t → ∞` (Fatou's lemma);
measurability of `rₙ(Tₙ − κₙ(0))` replaces asymptotic `B'`-measurability. -/
theorem lintegral_le_minimaxRisk_cylinder {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i)) (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    {k : ℕ} {hs : Fin k → H} (hhs : Orthonormal ℝ hs) :
    ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (linComb (fun j => β i (κdot (hs j))) u)
      ∂stdNormalPi k ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  set m := minimaxRisk P κ r T (cylinderLoss w β K) with hmdef
  by_cases hm : m = ∞
  · rw [hm]; exact le_top
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormal hAN
  set R : ℕ → H → ℝ≥0∞ :=
    fun n h => ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h with hR
  obtain ⟨U, hUle, hU⟩ := exists_ultrafilter_liminf_le R hm
  set X : ∀ n, 𝒳 n → (ι → E) := fun n x i => toBall (β i (r n (T n x - κ n 0))) with hX
  have hXm : ∀ n, Measurable (X n) := fun n => measurable_pi_iff.2 fun i =>
    continuous_toBall.measurable.comp ((β i).continuous.measurable.comp (hZ n))
  have hXK : ∀ n x, X n x ∈ Metric.closedBall (0 : ι → E) 1 := by
    intro n x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_toBall_lt_one _).le
  obtain ⟨ν, hν, hνconv, -⟩ := hΔ k hs
  obtain ⟨M, hMp, hMconv⟩ := exists_weakConv_prodMk_of_ultrafilter (μ := fun n => P n 0) hXm
    (fun n => measurable_pi_iff.2 fun j => hΔm n (hs j))
    (isTightMeasureSet_range_of_mem_compact hXm (isCompact_closedBall 0 1) hXK) hνconv U
  set V : ι → Fin k → E := fun i j => β i (κdot (hs j)) with hV
  have hlin : ∀ i a, β i (κdot (∑ j, a j • hs j)) = linComb (V i) a := by
    intro i a
    simp [linComb, hV, map_sum, map_smul]
  have htilt := fun a => weakConv_tilt_of_weakConv hLR hLR0 hΔ hhs hUle hMconv a
  -- every tilted law has mass one
  have h1 : ∀ a, ∫⁻ p, tiltDensity p.2 a ∂M = 1 := by
    intro a
    have := (htilt a).1.measure_univ
    rw [leCamLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ,
      lintegral_map (f := fun p : (ι → E) × ℝ => ENNReal.ofReal p.2)
        (ENNReal.measurable_ofReal.comp measurable_snd) (continuous_tiltMap a).measurable] at this
    simpa [tiltMap, tiltDensity] using this
  -- the tilted risks of the enlarged escape events are bounded by `m`
  have hmain : ∀ η : ℝ, 0 < η → ∀ a, ∫⁻ p, escapeLoss w V
      (fun i => Metric.cthickening η (K i)) a p.1 * tiltDensity p.2 a ∂M ≤ m := by
    intro η hη a
    set h : H := ∑ j, a j • hs j with hh
    have hK' : ∀ i, IsCompact (Metric.cthickening η (K i)) := fun i => (hKc i).cthickening
    have hopen : ∀ i, IsOpen {x : ι → E | x i ∈
        escapeSet (Metric.cthickening η (K i)) (linComb (V i) a)} := fun i =>
      (isOpen_escapeSet (hK' i) _).preimage (continuous_apply i)
    have hlsc : LowerSemicontinuous
        (escapeLoss w V (fun i => Metric.cthickening η (K i)) a) := by
      have : escapeLoss w V (fun i => Metric.cthickening η (K i)) a = fun x =>
          ∑ i, (w i : ℝ≥0∞) * {x : ι → E | x i ∈
            escapeSet (Metric.cthickening η (K i)) (linComb (V i) a)}.indicator 1 x := by
        funext x
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hx : x i ∈ escapeSet (Metric.cthickening η (K i)) (linComb (V i) a) <;>
          simp [hx]
      rw [this]
      refine lowerSemicontinuous_sum fun i _ => ?_
      exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
        ((hopen i).lowerSemicontinuous_indicator (by simp))
        fun _ _ hab => mul_le_mul_right hab _
    have heq : ∫⁻ p, escapeLoss w V (fun i => Metric.cthickening η (K i)) a p.1 *
        tiltDensity p.2 a ∂M = ∫⁻ x, escapeLoss w V (fun i => Metric.cthickening η (K i)) a x
          ∂leCamLaw (M.map (tiltMap a)) := by
      have hm1 : Measurable fun p : (ι → E) × ℝ => ENNReal.ofReal p.2 :=
        ENNReal.measurable_ofReal.comp measurable_snd
      have hm2 : Measurable fun p : (ι → E) × ℝ =>
          escapeLoss w V (fun i => Metric.cthickening η (K i)) a p.1 :=
        hlsc.measurable.comp measurable_fst
      rw [leCamLaw, lintegral_map (f := escapeLoss w V (fun i => Metric.cthickening η (K i)) a)
        hlsc.measurable measurable_fst,
        lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
      simp only [Pi.mul_apply]
      rw [lintegral_map (f := fun p : (ι → E) × ℝ => ENNReal.ofReal p.2 *
          escapeLoss w V (fun i => Metric.cthickening η (K i)) a p.1) (hm1.mul hm2)
        (continuous_tiltMap a).measurable]
      refine lintegral_congr fun p => ?_
      simp only [tiltMap, tiltDensity]
      rw [mul_comm]
    -- the portmanteau theorem needs the tilted law as a probability measure (instance)
    have : IsProbabilityMeasure (leCamLaw (M.map (tiltMap a))) := (htilt a).1
    rw [heq]
    refine ((htilt a).2.lintegral_le_liminf_of_lsc hlsc).trans ?_
    refine le_trans ?_ (hU h)
    refine liminf_le_liminf ?_
    -- for large `n`, the shift `βᵢ rₙ(κₙ(h) − κₙ(0))` is `η`-close to `βᵢ κ̇(h)`
    have hev : ∀ᶠ n in atTop, ∀ i,
        dist (β i (r n (κ n h - κ n 0))) (linComb (V i) a) ≤ η := by
      refine eventually_all.2 fun i => ?_
      have := (((β i).continuous.tendsto _).comp (hRP h)).eventually
        (Metric.closedBall_mem_nhds _ hη)
      filter_upwards [this] with n hn
      rw [← hlin i a]
      exact hn
    filter_upwards [hUle hev] with n hn
    refine lintegral_mono fun x => ?_
    simp only [escapeLoss, cylinderLoss]
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr (w i : ℝ≥0∞) * ?_
    by_cases hmem : X n x i ∈ escapeSet (Metric.cthickening η (K i)) (linComb (V i) a)
    · have hnot := toBall_mem_escapeSet_iff.1 hmem
      have hdecomp : r n (T n x - κ n h) =
          r n (T n x - κ n 0) - r n (κ n h - κ n 0) := by
        rw [← map_sub, sub_sub_sub_cancel_right]
      have hK : β i (r n (T n x - κ n h)) ∈ (K i)ᶜ := by
        intro hin
        refine hnot (Metric.mem_cthickening_of_dist_le _ _ η _ hin ?_)
        rw [hdecomp, (β i).map_sub, dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm]
        exact hn i
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hK]
      exact le_rfl
    · rw [Set.indicator_of_notMem hmem]
      simp
  -- the Bayes step for every prior variance and enlargement, then the limit
  have hbayes : ∀ n : ℕ, ∫⁻ u, ∑ i, (w i : ℝ≥0∞) *
      (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
        (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u) ∂stdNormalPi k ≤ m := by
    intro n
    exact gaussian_risk_le_of_tilted_risk_le w V (fun i => Metric.isClosed_cthickening)
      (fun i => (hKv i).cthickening _) (fun i y hy => neg_mem_cthickening (hKs i) hy) h1
      (hmain _ (by positivity)) (by positivity)
  have hs1 : Tendsto (fun n : ℕ => Real.sqrt (postVar ((n : ℝ≥0) + 1))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun n : ℕ => ((postVar ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)) atTop (𝓝 1) := by
      have : (fun n : ℕ => ((postVar ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)) =
          fun n : ℕ => 1 - 1 / ((n : ℝ) + 2) := by
        funext n
        rw [coe_postVar]
        push_cast
        field_simp
        ring
      rw [this]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h3
  have hη : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgm : ∀ n : ℕ, Measurable fun u : Fin k → ℝ => ∑ i, (w i : ℝ≥0∞) *
      (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
        (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u) := fun n =>
    Finset.measurable_sum _ fun i _ => Measurable.const_mul (by
      exact (measurable_one.indicator Metric.isClosed_cthickening.isOpen_compl.measurableSet).comp
        ((measurable_linComb _).const_smul _)) _
  calc ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (linComb (V i) u) ∂stdNormalPi k
      ≤ ∫⁻ u, liminf (fun n : ℕ => ∑ i, (w i : ℝ≥0∞) *
          (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
            (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u)) atTop ∂stdNormalPi k := by
        refine lintegral_mono fun u => ?_
        refine le_liminf_of_le (by isBoundedDefault) ?_
        have hev : ∀ i, ∀ᶠ n : ℕ in atTop, (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (linComb (V i) u) ≤
            (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
              (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u) := by
          intro i
          by_cases hin : linComb (V i) u ∈ K i
          · exact Eventually.of_forall fun n => by
              rw [Set.indicator_of_notMem (by simpa using hin)]; simp
          · filter_upwards [eventually_smul_notMem_cthickening (hKc i).isClosed hin hs1 hη]
              with n hn
            rw [Set.indicator_of_mem (show linComb (V i) u ∈ (K i)ᶜ from hin),
              Set.indicator_of_mem (show _ ∈ (Metric.cthickening _ (K i))ᶜ from hn)]
            exact le_rfl
        filter_upwards [eventually_all.2 hev] with n hn
        exact Finset.sum_le_sum fun i _ => by gcongr; exact hn i
    _ ≤ liminf (fun n : ℕ => ∫⁻ u, ∑ i, (w i : ℝ≥0∞) *
          (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
            (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u) ∂stdNormalPi k) atTop :=
        lintegral_liminf_le hgm
    _ ≤ m := liminf_le_of_frequently_le' (Frequently.of_forall hbayes)

end Core

section GaussianIdentification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measure with a Gaussian (hence probability) image under the zero functional is a
probability measure. -/
theorem Minimax.isProbabilityMeasure_of_map_eq_gaussianReal {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G) {v : StrongDual ℝ B → ℝ≥0}
    (hGlaw : ∀ b : StrongDual ℝ B, μ.map (fun ω => b (G ω)) = gaussianReal 0 (v b)) :
    IsProbabilityMeasure μ := by
  have h := congrArg (fun m : Measure ℝ => m univ) (hGlaw 0)
  have hm : Measurable fun ω => (0 : StrongDual ℝ B) (G ω) :=
    (0 : StrongDual ℝ B).continuous.measurable.comp hGm
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at h
  exact ⟨h.trans measure_univ⟩

/-- **The finite-dimensional Gaussian `Gₖ = ∑ⱼ Aⱼκ̇(hⱼ)` seen through `β`.** If `h₁, …, hₖ`
capture the norm of every `b ∘ β ∘ κ̇`, `b ∈ E*` (`‖b β κ̇‖² = ∑ⱼ (b β κ̇ hⱼ)²`), then
`β(∑ⱼ Aⱼκ̇(hⱼ))`, `A ~ Nₖ(0, I)`, has the law of `β(G)` for any measurable `G` with
`b(G) ~ N(0, ‖b ∘ κ̇‖²)` for every `b ∈ B*` (the Gaussian of the convolution theorem,
`IsKappaGaussian`, without its tightness). Both laws are identified through characteristic
functions. -/
theorem Minimax.map_linComb_eq_map {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} {κdot : H →L[ℝ] B} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B, μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    (β : B →L[ℝ] E) {k : ℕ} (hs : Fin k → H)
    (hnorm : ∀ b : StrongDual ℝ E, ‖(b.comp β).comp κdot‖ ^ 2 = ∑ j, (b (β (κdot (hs j)))) ^ 2) :
    (stdNormalPi k).map (linComb fun j => β (κdot (hs j))) = μ.map fun ω => β (G ω) := by
  have := isProbabilityMeasure_of_map_eq_gaussianReal hGm hGlaw
  have hβG : Measurable fun ω => β (G ω) := β.continuous.measurable.comp hGm
  refine Measure.ext_of_charFunDual (funext fun b => ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map b.continuous.measurable (measurable_linComb _),
    Measure.map_map b.continuous.measurable hβG]
  have e1 : (b ∘ linComb fun j => β (κdot (hs j))) =
      fun u => ∑ j, b (β (κdot (hs j))) * u j := by
    funext u
    simp [linComb, map_sum, map_smul, mul_comm]
  have e2 : (b ∘ fun ω => β (G ω)) = fun ω => (b.comp β) (G ω) := rfl
  rw [e1, e2, map_stdNormalPi_sum_mul, hGlaw (b.comp β)]
  congr 2
  ext
  rw [Real.coe_toNNReal _ (by positivity), ← hnorm]
  simp

/-- The Gaussian risk of a `cylinderLoss` computed through `Gₖ` (see
`map_linComb_eq_map`). -/
theorem Minimax.lintegral_cylinderLoss_eq {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {κdot : H →L[ℝ] B} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B, μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hK : ∀ i, MeasurableSet (K i)) {k : ℕ} (hs : Fin k → H)
    (hnorm : ∀ i (b : StrongDual ℝ E),
      ‖(b.comp (β i)).comp κdot‖ ^ 2 = ∑ j, (b (β i (κdot (hs j)))) ^ 2) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ = ∫⁻ u, ∑ i, (w i : ℝ≥0∞) *
      (K i)ᶜ.indicator 1 (linComb (fun j => β i (κdot (hs j))) u) ∂stdNormalPi k := by
  have hind : ∀ i, Measurable ((K i)ᶜ.indicator (1 : E → ℝ≥0∞)) := fun i =>
    measurable_one.indicator (hK i).compl
  have hm1 : ∀ i, Measurable fun ω => (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (β i (G ω)) := fun i =>
    by exact (hind i).comp ((β i).continuous.measurable.comp hGm)
  have hm2 : ∀ i, Measurable fun u : Fin k → ℝ =>
      (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (linComb (fun j => β i (κdot (hs j))) u) := fun i =>
    by exact (hind i).comp (measurable_linComb _)
  simp only [cylinderLoss]
  rw [lintegral_finsetSum _ fun i _ => (hm1 i).const_mul _,
    lintegral_finsetSum _ fun i _ => (hm2 i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (hm1 i), lintegral_const_mul _ (hm2 i)]
  congr 1
  rw [← lintegral_map (f := (K i)ᶜ.indicator (1 : E → ℝ≥0∞)) (g := fun ω => β i (G ω)) (hind i)
      ((β i).continuous.measurable.comp hGm),
    ← lintegral_map (f := (K i)ᶜ.indicator (1 : E → ℝ≥0∞)) (hind i) (measurable_linComb _),
    map_linComb_eq_map hGm hGlaw (β i) hs (hnorm i)]

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- In a finite-dimensional `H`, an orthonormal basis captures the norm of every functional
(`OrthonormalBasis.norm_dual`). -/
theorem Minimax.exists_orthonormal_norm_sq_eq_of_finiteDimensional [FiniteDimensional ℝ H]
    {κdot : H →L[ℝ] B} {ι : Type*} (β : ι → B →L[ℝ] E) :
    ∃ (k : ℕ) (hs : Fin k → H), Orthonormal ℝ hs ∧ ∀ i (b : StrongDual ℝ E),
      ‖(b.comp (β i)).comp κdot‖ ^ 2 = ∑ j, (b (β i (κdot (hs j)))) ^ 2 := by
  set e := stdOrthonormalBasis ℝ H
  exact ⟨_, e, e.orthonormal, fun i b => e.norm_dual _⟩

omit [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- In a Hilbert space `H`, finitely many functionals have their Riesz representatives in a
finite-dimensional subspace, whose orthonormal basis captures the norm of every functional in
their span. -/
theorem Minimax.exists_orthonormal_sum_sq_eq [CompleteSpace H] {q : Type*} [Fintype q]
    (g : q → StrongDual ℝ H) :
    ∃ (k : ℕ) (hs : Fin k → H), Orthonormal ℝ hs ∧
      ∀ f ∈ Submodule.span ℝ (range g), ‖f‖ ^ 2 = ∑ j, (f (hs j)) ^ 2 := by
  set W := Submodule.span ℝ (range fun i => (InnerProductSpace.toDual ℝ H).symm (g i))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  set e := stdOrthonormalBasis ℝ W
  refine ⟨_, fun j => (e j : H), e.orthonormal.comp_linearIsometry W.subtypeₗᵢ, fun f hf => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  set u := (InnerProductSpace.toDual ℝ H).symm (∑ i, c i • g i) with hudef
  have hu : u ∈ W := by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, ?_⟩
    simp [u, map_sum]
  have h1 : ‖∑ i, c i • g i‖ = ‖u‖ := by rw [hudef, LinearIsometryEquiv.norm_map]
  have h2 : ∀ j, (∑ i, c i • g i) (e j : H) = inner ℝ u (e j : H) := by
    intro j
    rw [hudef, InnerProductSpace.toDual_symm_apply]
  rw [h1]
  simp_rw [h2]
  have := e.sum_sq_inner_left ⟨u, hu⟩
  simpa [Submodule.coe_inner] using this.symm

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace E] in
/-- The orthonormal family needed for `lintegral_cylinderLoss_eq` exists in every Hilbert
space `H` (in particular in every finite-dimensional `H`). -/
theorem exists_orthonormal_norm_sq_eq [CompleteSpace H] {κdot : H →L[ℝ] B} {ι : Type*}
    [Fintype ι] (β : ι → B →L[ℝ] E) :
    ∃ (k : ℕ) (hs : Fin k → H), Orthonormal ℝ hs ∧ ∀ i (b : StrongDual ℝ E),
      ‖(b.comp (β i)).comp κdot‖ ^ 2 = ∑ j, (b (β i (κdot (hs j)))) ^ 2 := by
  let bE := Module.finBasis ℝ (StrongDual ℝ E)
  obtain ⟨k, hs, hon, hnorm⟩ := exists_orthonormal_sum_sq_eq
    (fun q : ι × Fin (Module.finrank ℝ (StrongDual ℝ E)) => ((bE q.2).comp (β q.1)).comp κdot)
  refine ⟨k, hs, hon, fun i b => hnorm _ ?_⟩
  rw [← bE.sum_repr b]
  simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.smul_comp]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(i, l), rfl⟩)

end GaussianIdentification

section Boxes

/-- The box `{x ∈ ℝᵐ : |xₗ| ≤ cₗ}` (library notation). -/
def Minimax.boxSet (c : ℕ → ℝ) (m : ℕ) : Set (Fin m → ℝ) := {x | ∀ l : Fin m, |x l| ≤ c l}

theorem Minimax.isCompact_boxSet (c : ℕ → ℝ) (m : ℕ) : IsCompact (boxSet c m) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : boxSet c m = ⋂ l : Fin m, {x | |x l| ≤ c l} := by ext x; simp [boxSet]
    rw [this]
    exact isClosed_iInter fun l =>
      isClosed_le (continuous_abs.comp (continuous_apply l)) continuous_const
  · refine isBounded_iff_forall_norm_le.2 ⟨∑ l : Fin m, |c l|, fun x hx => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun l => ?_
    rw [Real.norm_eq_abs]
    exact (hx l).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l : Fin m => |c l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)))

theorem Minimax.convex_boxSet (c : ℕ → ℝ) (m : ℕ) : Convex ℝ (boxSet c m) := by
  intro x hx y hy a b ha hb hab l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x l + b * y l| ≤ |a * x l| + |b * y l| := abs_add_le _ _
    _ = a * |x l| + b * |y l| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * c l + b * c l := by gcongr; exacts [hx l, hy l]
    _ = c l := by rw [← add_mul, hab, one_mul]

theorem Minimax.neg_mem_boxSet {c : ℕ → ℝ} {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ boxSet c m) :
    -x ∈ boxSet c m := fun l => by simpa using hx l

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- `y ↦ (b₀y, …, b_{m−1}y)` (library notation). -/
noncomputable def Minimax.boxMap (b : ℕ → StrongDual ℝ B) (m : ℕ) : B →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun l : Fin m => b l

theorem Minimax.boxMap_mem_boxSet_iff {b : ℕ → StrongDual ℝ B} {c : ℕ → ℝ} {m : ℕ} {y : B} :
    boxMap b m y ∈ boxSet c m ↔ ∀ l : Fin m, |b l y| ≤ c l := by
  simp [boxMap, boxSet]

/-- **Hahn–Banach and Lindelöf** (proof of Theorem 3.12.5, step (b), p. 565): in a separable
normed space, a closed, convex, symmetric set is `⋂ₙ {y : |bₙy| ≤ cₙ}` for a sequence of
functionals `bₙ` and reals `cₙ`. The book intersects over all of `B'` and passes to a countable
subfamily on the (separable) support of `G`; here `B` itself is separable and `B' = B*`. -/
theorem exists_seq_abs_le_iff [SecondCountableTopology B] {C : Set B} (hCc : IsClosed C)
    (hCv : Convex ℝ C) (hCs : ∀ y ∈ C, -y ∈ C) :
    ∃ (b : ℕ → StrongDual ℝ B) (c : ℕ → ℝ), ∀ y, y ∈ C ↔ ∀ n, |b n y| ≤ c n := by
  classical
  have hsep : ∀ x : {x // x ∉ C}, ∃ (f : StrongDual ℝ B) (u : ℝ),
      (∀ y ∈ C, |f y| ≤ u) ∧ u < f x := by
    intro x
    obtain ⟨f, u, hfC, hfx⟩ := geometric_hahn_banach_closed_point hCv hCc x.2
    refine ⟨f, u, fun y hy => abs_le.2 ⟨?_, (hfC y hy).le⟩, hfx⟩
    have := hfC (-y) (hCs y hy)
    rw [map_neg] at this
    linarith
  choose f u hfu hfx using hsep
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : {x // x ∉ C} => {y | u x < |f x y|})
    fun x => isOpen_lt continuous_const (continuous_abs.comp (f x).continuous)
  have hcover : ∀ y, y ∉ C ↔ ∃ x ∈ T, u x < |f x y| := by
    intro y
    constructor
    · intro hy
      have : y ∈ ⋃ x, {y | u x < |f x y|} :=
        mem_iUnion.2 ⟨⟨y, hy⟩, lt_of_lt_of_le (hfx _) (le_abs_self _)⟩
      rw [← hTU] at this
      simpa using this
    · rintro ⟨x, -, hx⟩ hy
      exact absurd (hfu x y hy) (not_le.2 hx)
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨fun _ => 0, fun _ => 0, fun y => ?_⟩
    have : y ∈ C := by
      by_contra hy
      obtain ⟨x, hx, -⟩ := (hcover y).1 hy
      simp [hT] at hx
    simp [this]
  · obtain ⟨φ, hφ⟩ := hTc.exists_eq_range hT
    refine ⟨fun n => f (φ n), fun n => u (φ n), fun y => ?_⟩
    rw [← not_iff_not, hcover y, hφ]
    simp [not_forall, not_le]

end Boxes

section StepB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

theorem Minimax.dyadicStep_mono (r : ℕ) : Monotone (dyadicStep r) := by
  intro x x' hxx'
  unfold dyadicStep
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun i hi => ?_))
    (by positivity)
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (by gcongr)⟩

/-- `ℓ_r = 2⁻ʳ ∑_{i=1}^{2^{2r}} 1{ℓ > i2⁻ʳ}` (p. 564) as a finite sum in `[0, ∞]`. -/
theorem Minimax.ofReal_dyadicStep (r : ℕ) (x : ℝ) :
    ENNReal.ofReal (dyadicStep r x) = ∑ i ∈ Finset.Icc (1 : ℕ) (4 ^ r),
      ENNReal.ofReal ((2 ^ r : ℝ)⁻¹) * (if (i : ℝ) < 2 ^ r * x then 1 else 0) := by
  unfold dyadicStep
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.card_filter,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- **Theorem 3.12.5, step (b)** (pp. 564–565): the minimax bound for every subconvex loss
from the bound for losses of the special form of step (a). The losses of step (a) enter as the
hypothesis `hcyl` (for `E = ℝᵐ` and the box sets `boxSet`); it is discharged by
`lintegral_le_minimaxRisk_cylinder` in `lintegral_le_minimaxRisk`. The book approximates `ℓ`
from below by the dyadic `ℓ_r` and each `1{ℓ > c}` by `sup_m 1_{K_mᶜ}(b'₁y, …, b'_my)`
(Hahn–Banach and Lindelöf); here the second approximation holds everywhere on the separable
space `B` (`exists_seq_abs_le_iff`), and `ℓ_r → ℓ` with Fatou's lemma replaces the
monotonicity `ℓ_r ↑ ℓ`. -/
theorem lintegral_le_minimaxRisk_of_cylinder [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} {κ : ∀ _ : ℕ, H → B} {r : ℕ → B →ₗ[ℝ] B}
    {T : ∀ n, 𝒳 n → B} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : Measurable G)
    (hcyl : ∀ (ι : Type) [Fintype ι] (w : ι → ℝ≥0) (m : ℕ) (β : ι → B →L[ℝ] (Fin m → ℝ))
      (K : ι → Set (Fin m → ℝ)), (∀ i, IsCompact (K i)) → (∀ i, Convex ℝ (K i)) →
      (∀ i, ∀ y ∈ K i, -y ∈ K i) →
      ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) := by
  classical
  set mm := minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) with hmm
  have hℓm : Measurable ℓ := hℓ.lowerSemicontinuous.measurable
  -- step 1: the dyadic approximations
  have hstep : ∀ q : ℕ, ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ ≤ mm := by
    intro q
    set S := Finset.Icc (1 : ℕ) (4 ^ q)
    have hC : ∀ i : ℕ, ∃ (b : ℕ → StrongDual ℝ B) (c : ℕ → ℝ), ∀ y,
        ℓ y ≤ (i : ℝ) / 2 ^ q ↔ ∀ n, |b n y| ≤ c n := fun i =>
      exists_seq_abs_le_iff (hℓ.2 _).1 (hℓ.2 _).2.1 (hℓ.2 _).2.2
    choose b c hbc using hC
    set w : S → ℝ≥0 := fun _ => ((2 ^ q : ℝ)⁻¹).toNNReal
    set L : ℕ → B → ℝ≥0∞ := fun M => cylinderLoss w (fun i : S => boxMap (b i) M)
      (fun i : S => boxSet (c i) M) with hL
    have hiff : ∀ (i : ℕ) (y : B), (i : ℝ) < 2 ^ q * ℓ y ↔ ∃ n, c i n < |b i n y| := by
      intro i y
      have h2 : (0 : ℝ) < 2 ^ q := by positivity
      rw [← not_iff_not, not_lt, not_exists]
      simp only [not_lt]
      rw [← hbc i y, le_div_iff₀ h2, mul_comm]
    have hdy : ∀ y, ENNReal.ofReal (dyadicStep q (ℓ y)) =
        ∑ i : S, (w i : ℝ≥0∞) * (if ∃ n, c i n < |b i n y| then 1 else 0) := by
      intro y
      rw [ofReal_dyadicStep, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, hiff]
      rfl
    have hLle : ∀ M y, L M y ≤ ENNReal.ofReal (dyadicStep q (ℓ y)) := by
      intro M y
      rw [hdy]
      simp only [hL, cylinderLoss]
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr (w i : ℝ≥0∞) * ?_
      by_cases hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ
      · have : ∃ n, c i n < |b i n y| := by
          rw [mem_compl_iff, boxMap_mem_boxSet_iff] at hy
          push Not at hy
          obtain ⟨l, hl⟩ := hy
          exact ⟨l, hl⟩
        rw [Set.indicator_of_mem hy]
        simp [this]
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hmono : Monotone L := by
      intro M M' hMM' y
      simp only [hL, cylinderLoss]
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr (w i : ℝ≥0∞) * ?_
      by_cases hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ
      · have hy' : boxMap (b i) M' y ∈ (boxSet (c i) M')ᶜ := by
          rw [mem_compl_iff, boxMap_mem_boxSet_iff] at hy ⊢
          push Not at hy ⊢
          obtain ⟨l, hl⟩ := hy
          exact ⟨Fin.castLE hMM' l, by simpa using hl⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        exact le_rfl
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hsup : ∀ y, ENNReal.ofReal (dyadicStep q (ℓ y)) ≤ ⨆ M, L M y := by
      intro y
      have hev : ∀ i : S, ∀ᶠ M in atTop,
          (if ∃ n, c i n < |b i n y| then (1 : ℝ≥0∞) else 0) ≤
            (boxSet (c i) M)ᶜ.indicator 1 (boxMap (b i) M y) := by
        intro i
        by_cases h : ∃ n, c i n < |b i n y|
        · obtain ⟨n, hn⟩ := h
          filter_upwards [eventually_gt_atTop n] with M hM
          have hy : boxMap (b i) M y ∈ (boxSet (c i) M)ᶜ := by
            rw [mem_compl_iff, boxMap_mem_boxSet_iff]
            push Not
            exact ⟨⟨n, hM⟩, hn⟩
          have hex : ∃ n, c i n < |b i n y| := ⟨n, hn⟩
          rw [Set.indicator_of_mem hy]
          simp [hex]
        · exact Eventually.of_forall fun M => by simp [h]
      obtain ⟨M, hM⟩ := (eventually_all.2 hev).exists
      rw [hdy]
      refine le_iSup_of_le M ?_
      simp only [hL, cylinderLoss]
      exact Finset.sum_le_sum fun i _ => by gcongr; exact hM i
    have hLm : ∀ M, Measurable fun ω => L M (G ω) := by
      intro M
      simp only [hL, cylinderLoss]
      exact Finset.measurable_sum _ fun i _ => Measurable.const_mul (by
        exact (measurable_one.indicator
          (isCompact_boxSet (c i) M).isClosed.measurableSet.compl).comp
            ((boxMap (b i) M).continuous.measurable.comp hGm)) _
    calc ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ
        ≤ ∫⁻ ω, ⨆ M, L M (G ω) ∂μ := lintegral_mono fun ω => hsup _
      _ = ⨆ M, ∫⁻ ω, L M (G ω) ∂μ := lintegral_iSup hLm fun M M' h ω => hmono h _
      _ ≤ mm := by
        refine iSup_le fun M => ?_
        refine (hcyl S w M _ _ (fun i => isCompact_boxSet _ _) (fun i => convex_boxSet _ _)
          (fun i y hy => neg_mem_boxSet hy)).trans ?_
        refine minimaxRisk_mono fun y => (hLle M y).trans ?_
        exact ENNReal.ofReal_le_ofReal (dyadicStep_le q (hℓ.1 y))
  -- step 2: `ℓ_r → ℓ` and Fatou's lemma
  have hmeas : ∀ q, Measurable fun ω => ENNReal.ofReal (dyadicStep q (ℓ (G ω))) := fun q =>
    ENNReal.measurable_ofReal.comp ((dyadicStep_mono q).measurable.comp (hℓm.comp hGm))
  calc ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ
      = ∫⁻ ω, liminf (fun q => ENNReal.ofReal (dyadicStep q (ℓ (G ω)))) atTop ∂μ := by
        refine lintegral_congr fun ω => ?_
        exact ((ENNReal.tendsto_ofReal (tendsto_dyadicStep (hℓ.1 _))).liminf_eq).symm
    _ ≤ liminf (fun q => ∫⁻ ω, ENNReal.ofReal (dyadicStep q (ℓ (G ω))) ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ mm := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

end StepB

section Theorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5 (local asymptotic minimax theorem)** (p. 563) for a Hilbert space `H`, a
separable normed space `B` and measurable `rₙ(Tₙ − κₙ(0))`. Let the experiments
`(𝒳ₙ, Pₙ,ₕ : h ∈ H)` be asymptotically normal, the parameters `κₙ(h)` regular, and `G` a
measurable map with `b(G) ~ N(0, ‖b ∘ κ̇‖²)` for every `b ∈ B*` (the Gaussian element of the
convolution theorem, `IsKappaGaussian`, whose tightness is not used; that `μ` is a probability
measure follows, `isProbabilityMeasure_of_map_eq_gaussianReal`). Then for
every subconvex `ℓ` and every estimator sequence `Tₙ` with `rₙ(Tₙ − κₙ(0))` measurable,
`sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h))) ≥ E ℓ(G)`, the first supremum over finite
`I ⊆ H` (`minimaxRisk`). No regularity of `Tₙ` is assumed.

Compared with the book: `H` is complete (the book allows any inner product space;
`exists_orthonormal_norm_sq_eq` is where completeness is used); `B` is separable and
`rₙ(Tₙ − κₙ(0))` measurable, in place of asymptotic `B'`-measurability; then every subconvex
`ℓ` is allowed, which contains the book's `τ(B')`-subconvex losses
(`WeakSubconvex.subconvex`); this is the book's Example 3.12.6 (p. 565: for Borel measurable
estimators in a separable Banach space the theorem holds for every subconvex loss), here
without completeness of `B`. The hypothesis `hZ` refers to the possibly discontinuous linear
maps `rₙ`: measurable `Tₙ` do not imply it in general, but they do for continuous `rₙ`.
Completeness of `B` and tightness of `G` are not used. The proof is
`lintegral_le_minimaxRisk_of_cylinder` (step (b)) with step (a) from
`lintegral_le_minimaxRisk_cylinder` and `lintegral_cylinderLoss_eq`; for arbitrary `H` see
`lintegral_le_minimaxRisk_general`. -/
theorem lintegral_le_minimaxRisk [CompleteSpace H] [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)]
    (hAN : AsymptoticallyNormal P)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameter κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B, μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ℓ : B → ℝ} (hℓ : Subconvex ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P κ r T (fun y => ENNReal.ofReal (ℓ y)) := by
  refine lintegral_le_minimaxRisk_of_cylinder hGm (fun ι _ w m β K hKc hKv hKs => ?_) hℓ
  obtain ⟨k, hs, hhs, hnorm⟩ := exists_orthonormal_norm_sq_eq (κdot := κdot) β
  rw [lintegral_cylinderLoss_eq hGm hGlaw w β (fun i => (hKc i).isClosed.measurableSet) hs hnorm]
  exact lintegral_le_minimaxRisk_cylinder hAN hRP hZ w β hKc hKv hKs hhs

/-- **Theorem 3.12.5** in the form of `MinimaxTheoremStatement` (p. 563), restricted to a
Hilbert space `H`, a separable `B` and measurable `rₙ(Tₙ − κₙ(0))`: for every `τ(B')`-subconvex
`ℓ`, `E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`. Measurability of
`rₙ(Tₙ − κₙ(0))` replaces the hypothesis that `Tₙ` is asymptotically `B'`-measurable, and
`B'` need not separate points. The hypothesis `_hμ` is kept for the shape of
`MinimaxTheoremStatement`; it follows from `hG` (`isProbabilityMeasure_of_map_eq_gaussianReal`).
-/
theorem minimax_of_measurable [CompleteSpace H] [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (_hμ : IsProbabilityMeasure μ) (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  have := hP
  exact lintegral_le_minimaxRisk hAN hRP hZ hG.1 hG.2.2 hℓ.subconvex

/-- **Theorem 3.12.5 for finite-dimensional `H`**: `minimax_of_measurable` with
`FiniteDimensional ℝ H` in place of `CompleteSpace H`. -/
theorem minimax_of_measurable_of_finiteDimensional [FiniteDimensional ℝ H]
    [SecondCountableTopology B]
    {P : ∀ n, H → Measure (𝒳 n)} (hP : ∀ n h, IsProbabilityMeasure (P n h))
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B} {T : ∀ n, 𝒳 n → B}
    {B' : Submodule ℝ (B →L[ℝ] ℝ)} {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {G : Ω' → B} {ℓ : B → ℝ} (hAN : AsymptoticallyNormal P) (hRP : RegularParameter κ κdot r)
    (_hμ : IsProbabilityMeasure μ) (hG : IsKappaGaussian κdot G μ)
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0)) (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset H, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop :=
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  minimax_of_measurable hP hAN hRP _hμ hG hZ hℓ

end Theorem

end EmpiricalProcess
