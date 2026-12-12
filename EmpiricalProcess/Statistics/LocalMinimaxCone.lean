/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.LocalMinimaxAsymptotic
import EmpiricalProcess.Statistics.ConvolutionCone

/-!
# The minimax theorem for experiments indexed by a convex cone (Problem 3.12.1)

van der Vaart and Wellner (2023), §3.12, Problems and Complements 1 (p. 568): the minimax
theorem (Theorem 3.12.5, p. 563) remains valid if the index set of the experiments is not a
linear space but contains a convex cone with the same closed linear span. The convolution half
of the problem is `EmpiricalProcess.Statistics.ConvolutionCone`, whose set-up is used here.

## Set-up

`H` is a real inner product space and the experiments `Pₙ,ₕ` are indexed by a set `S ⊆ H` with
`0 ∈ S` that contains a convex cone `C` whose linear span is dense in `H` (completeness of `H`
is not needed). Asymptotic normality and regularity of the parameters are required only on `S`
(`AsymptoticallyNormalOn`, `RegularParameterOn`); the measures `Pₙ,ₕ` and parameters `κₙ(h)`
for `h ∉ S` play no role. `B` is any real normed space with its Borel σ-field, the estimators
are asymptotically `B'`-measurable (`AsymptoticallyMeasurableFor`) and the loss is
`τ(B')`-subconvex (`WeakSubconvex`), as in Theorem 3.12.5. The minimax risk is the supremum over
finite subsets `I ⊆ S` of `liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`.

## Main results

* `lintegral_le_iSup_liminf_of_convexCone` (**Problem 3.12.1, minimax theorem**): under the
  hypotheses above and with `G` as in `IsKappaGaussian`, `E ℓ(G)` is at most the minimax risk
  over finite subsets of `S`.
* Step (a) of the proof of Theorem 3.12.5 for cones, in four layers:
  `lintegral_le_minimaxRisk_cylinder_on` (one orthonormal family spanned by finitely many cone
  directions), `lintegral_cylinderLoss_le_minimaxRisk_on` (all families, the limit over the
  spans of finite subsets of `C`), `lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp_on`
  (weakly measurable statistics in any normed `B`) and
  `lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor_on` (asymptotically
  `B'`-measurable statistics).
* Ingredients: `weakConv_tilt_of_distTendsto` (Le Cam's third lemma for a direction whose
  log-likelihood is asymptotically a linear combination of others),
  `gaussian_risk_le_of_tilted_risk_le_on` (the Bayes step with a prior `N(c, tI)` and risks
  controlled only on a set `U` of shifts), `exists_closedBall_subset_coeff_of_convexCone`
  (arbitrarily large balls of coefficients inside the cone),
  `exists_orthonormal_span_cone_tendsto_sum_sq` (orthonormal families with the same spans as
  finite subsets of `C`, exhausting `‖b ∘ κ̇‖²`).
* Non-vacuity: the half Gaussian shift indexed by `[0, ∞)` with `Tₙ(x) = x` and `ℓ = |·|`, for
  which the bound is `E|N(0, 1)| > 0`.

## Route

The book's hint refers to van der Vaart (1988). The argument here is the library's own. In the
linear case the Bayes step averages over the prior `N(0, tI)` on the coefficients of an
orthonormal family `e₁, …, e_k`. Here `e_j = ∑_l A_jl g_l` for finitely many cone directions
`g_l`, the set of coefficients `a` with `∑ⱼ aⱼeⱼ ∈ S` contains closed balls of every radius, and
the prior `N(c, tI)` is centred at the centre `c` of a ball of radius `R`; its mass outside the
ball tends to `0` as `R → ∞` for fixed `t`. Inside the ball the local parameters lie in `S`, so
Le Cam's third lemma applies to the log-likelihoods `∑_l A_jl Δₙ,g_l`. The remaining steps
(limit over families, weakly measurable and asymptotically measurable statistics, the step from
cylinder losses to subconvex losses) are those of the linear case. Finally the experiments and
parameters are extended to all of `H` by `h ↦ h` on `S` and `h ↦ 0` off `S`; the extension has
the same risks on `S`, is contiguous to `Pₙ,₀` at every `h`, and its parameters are bounded
after norming at every `h`, which is what the asymptotically measurable layer uses.

## Deviations from the book

* `H` is any real inner product space containing `S` in which `span C` is dense, rather than the
  closed linear span of the index set; the two readings agree.
* As for `lintegral_le_minimaxRisk_of_asymptoticallyMeasurableFor`, `B'` need not separate
  points and `μ` need not be assumed a probability measure.
* The minimax risk is the supremum over finite subsets `I` of the index set `S` (not of `H`),
  the risks at parameters outside `S` being undefined in the book's set-up.
* The risks are lower Lebesgue integrals `∫⁻`, i.e. inner expectations `E_{h*}`; since these
  are at most the outer expectations `E*_h`, the bound also holds with `E*_h`.
-/

universe u

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

open Minimax

section ConeTilt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]
  {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

/-- Under a law `M` of `(X, δ)` whose second marginal has `∑ⱼ aⱼδⱼ ~ N(0, ∑ⱼ aⱼ²)`, the image
of `M` under `tiltMap a` has second marginal `exp N(−½∑ⱼaⱼ², ∑ⱼaⱼ²)`. -/
private theorem map_snd_map_tiltMap {k : ℕ} {M : Measure (D × (Fin k → ℝ))} (a : Fin k → ℝ)
    (hsnd : (M.map Prod.snd).map (fun y => ∑ j, a j * y j) =
      gaussianReal 0 (∑ j, a j ^ 2).toNNReal) :
    (M.map (tiltMap a)).map Prod.snd =
      (gaussianReal (-(((∑ j, a j ^ 2).toNNReal : ℝ≥0) : ℝ) / 2)
        (∑ j, a j ^ 2).toNNReal).map Real.exp := by
  rw [Measure.map_map measurable_snd (continuous_tiltMap a).measurable]
  have : (Prod.snd ∘ tiltMap (D := D) a) = Real.exp ∘ (fun t => t - (∑ j, a j ^ 2) / 2) ∘
      (fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ Prod.snd := by
    funext p
    simp [tiltMap]
  rw [this, ← Measure.map_map Real.measurable_exp (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
    measurable_snd, hsnd, gaussianReal_map_sub_const]
  congr 2
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  ring

/-- The tilted laws have mass one: `E exp(∑ⱼ aⱼδⱼ − ½∑ⱼaⱼ²) = 1` when `∑ⱼ aⱼδⱼ ~ N(0, ∑ⱼ aⱼ²)`
under `M`. -/
theorem lintegral_tiltDensity_eq_one {k : ℕ} {M : Measure (D × (Fin k → ℝ))} (a : Fin k → ℝ)
    (hsnd : (M.map Prod.snd).map (fun y => ∑ j, a j * y j) =
      gaussianReal 0 (∑ j, a j ^ 2).toNNReal) :
    ∫⁻ p, tiltDensity p.2 a ∂M = 1 := by
  have h := map_snd_map_tiltMap a hsnd
  have h2 := congrArg (fun ν : Measure ℝ => ∫⁻ x, ENNReal.ofReal x ∂ν) h
  simp only [lintegral_ofReal_map_exp_gaussianReal] at h2
  rw [lintegral_map ENNReal.measurable_ofReal measurable_snd,
    lintegral_map (f := fun p : D × ℝ => ENNReal.ofReal p.2)
    (ENNReal.measurable_ofReal.comp measurable_snd) (continuous_tiltMap a).measurable] at h2
  rw [show (-(((∑ j, a j ^ 2).toNNReal : ℝ≥0) : ℝ) / 2 +
      (((∑ j, a j ^ 2).toNNReal : ℝ≥0) : ℝ) / 2) = 0 by ring, Real.exp_zero,
      ENNReal.ofReal_one] at h2
  rw [← h2]
  refine lintegral_congr fun p => ?_
  simp [tiltMap, tiltDensity]

omit [InnerProductSpace ℝ H] in
/-- **Le Cam's third lemma along a direction `h`, from a statistic `δₙ` approximating
`Δₙ,ₕ`.** Let `dPₙ,ₕ/dPₙ,₀ = exp(Δₙ,ₕ − ½‖h‖²)` on `{dPₙ,ₕ/dPₙ,₀ > 0}` with
`Pₙ,₀(dPₙ,ₕ/dPₙ,₀ = 0) → 0`, and let `δₙ : 𝒳ₙ → ℝᵏ` satisfy `Δₙ,ₕ − ∑ⱼ aⱼδₙ,ⱼ → 0` in
`Pₙ,₀`-outer probability, where `‖h‖² = ∑ⱼ aⱼ²`. If along a subnet `l ≤ atTop`,
`(Xₙ, δₙ) ⇝ M` under `Pₙ,₀`, and `∑ⱼ aⱼδⱼ ~ N(0, ∑ⱼ aⱼ²)` under `M`, then `Xₙ ⇝ L_a` under
`Pₙ,ₕ` with `L_a(A) = E 1_A(X) exp(∑ⱼ aⱼδⱼ − ½∑ⱼ aⱼ²)` (`leCamLaw`). This is steps 2–5 of
`weakConv_tilt_of_weakConv` with its step 1 as a hypothesis, so that `h` need not be a linear
combination of directions along which the experiments are defined. -/
theorem weakConv_tilt_of_distTendsto {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {Δ : ∀ n, H → 𝒳 n → ℝ} {h : H}
    (hLR : ∀ n, ∀ᵐ x ∂P n 0, 0 < likelihoodRatio (P n h) (P n 0) x →
      likelihoodRatio (P n h) (P n 0) x = Real.exp (Δ n h x - ‖h‖ ^ 2 / 2))
    (hLR0 : Tendsto (fun n => P n 0 {x | likelihoodRatio (P n h) (P n 0) x = 0}) atTop (𝓝 0))
    {X : ∀ n, 𝒳 n → D} {k : ℕ} {δ : ∀ n, 𝒳 n → Fin k → ℝ}
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : Measure (D × (Fin k → ℝ))}
    [IsProbabilityMeasure M]
    (hM : WeakConv (fun n => P n 0) (fun n x => (X n x, δ n x)) l M) (a : Fin k → ℝ)
    (hnorm : ‖h‖ ^ 2 = ∑ j, a j ^ 2)
    (hD : DistTendstoOuterProb (fun n => P n 0) (fun n x => Δ n h x - ∑ j, a j * δ n x j)
      (fun _ _ => (0 : ℝ)) atTop)
    (hsnd : (M.map Prod.snd).map (fun y => ∑ j, a j * y j) =
      gaussianReal 0 (∑ j, a j ^ 2).toNNReal) :
    IsProbabilityMeasure (leCamLaw (M.map (tiltMap a))) ∧
      WeakConv (fun n => P n h) X l (leCamLaw (M.map (tiltMap a))) := by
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
      have hae := hLR n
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
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLR0.mono_left hl)
      (fun _ => bot_le) hbound
  -- Step 4: contiguity from log-normality (Example 3.11.6)
  have hVlaw := map_snd_map_tiltMap a hsnd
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

end ConeTilt

section ConeBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The likelihood ratio at a shifted parameter factors:
`tilt(δ, a + c) = tilt(δ, c) tilt(δ − c, a)`. -/
private theorem tiltDensity_add {k : ℕ} (δ a c : Fin k → ℝ) :
    tiltDensity δ (a + c) = tiltDensity δ c * tiltDensity (δ - c) a := by
  simp only [tiltDensity]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.sub_apply]
  have h1 : ∑ i, (a i + c i) * δ i = ∑ i, a i * (δ i - c i) + ∑ i, c i * δ i +
      ∑ i, a i * c i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (a i + c i) ^ 2 = ∑ i, a i ^ 2 + ∑ i, c i ^ 2 + 2 * ∑ i, a i * c i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem linComb_add_sub {k : ℕ} (V : Fin k → E) (a c : Fin k → ℝ) (y : E) :
    linComb V (a + c) - y = linComb V a - (y - linComb V c) := by
  simp only [linComb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem escapeLoss_le {ι : Type*} [Fintype ι] {k : ℕ} (w : ι → ℝ≥0)
    (V : ι → Fin k → E) (K : ι → Set E) (a : Fin k → ℝ) (x : ι → E) :
    escapeLoss w V K a x ≤ ∑ i, (w i : ℝ≥0∞) := by
  unfold escapeLoss
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right zero_le ?_
  exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)

/-- **The Bayes step with a prior centred at `c`** (step (a) of the proof of Theorem 3.12.5,
p. 564, for experiments indexed by a cone). As `gaussian_risk_le_of_tilted_risk_le`, but the
tilted risks are bounded by `m` only for `a` in a measurable set `U`, and the average is over the
prior `Nₖ(c, tI)`: with `s = t/(1 + t)`, the Gaussian risk `∑ᵢ wᵢ P(√s ∑ⱼ uⱼVᵢⱼ ∉ K'ᵢ)`,
`u ~ Nₖ(0, I)`, is at most `m + (∑ᵢ wᵢ) Nₖ(c, tI)(Uᶜ)`. The posterior under the centred prior is
again Gaussian with covariance `sI` (only its mean moves), so Anderson's lemma applies as
before. -/
theorem gaussian_risk_le_of_tilted_risk_le_on {ι : Type*} [Fintype ι] {k : ℕ}
    {M : Measure ((ι → E) × (Fin k → ℝ))} [IsProbabilityMeasure M]
    (w : ι → ℝ≥0) (V : ι → Fin k → E) {K : ι → Set E} (hKc : ∀ i, IsClosed (K i))
    (hKv : ∀ i, Convex ℝ (K i)) (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    (h1 : ∀ a, ∫⁻ p, tiltDensity p.2 a ∂M = 1) {U : Set (Fin k → ℝ)} (hU : MeasurableSet U)
    {m : ℝ≥0∞} (hm : ∀ a ∈ U, ∫⁻ p, escapeLoss w V K a p.1 * tiltDensity p.2 a ∂M ≤ m)
    {t : ℝ≥0} (ht : t ≠ 0) (c : Fin k → ℝ) :
    ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1
      (Real.sqrt (postVar t) • linComb (V i) u) ∂stdNormalPi k ≤
      m + (∑ i, (w i : ℝ≥0∞)) * normalPi k t ((fun a => a + c) ⁻¹' Uᶜ) := by
  set s := postVar t with hsdef
  set W : ℝ≥0∞ := ∑ i, (w i : ℝ≥0∞) with hW
  set q := ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1
      (Real.sqrt s • linComb (V i) u) ∂stdNormalPi k with hq
  have hfx : ∀ x : ι → E, Measurable fun a => escapeLoss w V K a x := fun x => by
    unfold escapeLoss
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_escapeSet_indicator (hKc i) (measurable_linComb _) measurable_const).const_mul _
  -- pointwise posterior bound, at the centred parameter `a + c`
  have hkey0 : ∀ x : ι → E, ∀ δ : Fin k → ℝ,
      q * ∫⁻ a, tiltDensity δ a ∂normalPi k t ≤
        ∫⁻ a, escapeLoss w V K (a + c) x * tiltDensity δ a ∂normalPi k t := by
    intro x δ
    obtain ⟨C, hC⟩ := normalPi_withDensity_tilt ht δ
    set aff : (Fin k → ℝ) → Fin k → ℝ := fun u i => s * δ i + Real.sqrt s * u i with haff
    have haffm : Measurable aff := measurable_pi_iff.2 fun i => by fun_prop
    have hfx' : Measurable fun a => escapeLoss w V K (a + c) x :=
      (hfx x).comp (measurable_id.add_const c)
    have hL : ∫⁻ a, escapeLoss w V K (a + c) x * tiltDensity δ a ∂normalPi k t =
        C * ∫⁻ u, escapeLoss w V K (aff u + c) x ∂stdNormalPi k := by
      have h0 := lintegral_withDensity_eq_lintegral_mul (normalPi k t)
        (measurable_tiltDensity δ) hfx'
      simp only [Pi.mul_apply] at h0
      simp_rw [mul_comm (escapeLoss w V K _ x)]
      rw [← h0, hC, lintegral_smul_measure, lintegral_map hfx' haffm, smul_eq_mul]
    have hR : ∫⁻ a, tiltDensity δ a ∂normalPi k t = C := by
      have := congrArg (fun m : Measure (Fin k → ℝ) => m univ) hC
      simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at this
      exact this
    rw [hL, hR, mul_comm]
    gcongr
    simp only [escapeLoss]
    have hmK : ∀ i, Measurable fun u : Fin k → ℝ =>
        (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (Real.sqrt s • linComb (V i) u) := fun i => by
      exact (measurable_one.indicator (hKc i).isOpen_compl.measurableSet).comp
        ((measurable_linComb _).const_smul _)
    have hmE : ∀ i, Measurable fun u : Fin k → ℝ =>
        (escapeSet (K i) (linComb (V i) (aff u + c))).indicator (1 : E → ℝ≥0∞) (x i) := fun i =>
      measurable_escapeSet_indicator (hKc i)
        ((measurable_linComb _).comp (haffm.add_const c)) measurable_const
    rw [hq, lintegral_finsetSum _ fun i _ => (hmK i).const_mul _,
      lintegral_finsetSum _ fun i _ => (hmE i).const_mul _]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_const_mul _ (hmK i), lintegral_const_mul _ (hmE i)]
    gcongr (w i : ℝ≥0∞) * ?_
    by_cases hx : 1 ≤ ‖x i‖
    · calc ∫⁻ u, (K i)ᶜ.indicator 1 (Real.sqrt s • linComb (V i) u) ∂stdNormalPi k
          ≤ ∫⁻ _, 1 ∂stdNormalPi k := lintegral_mono fun u =>
            Set.indicator_le (fun _ _ => le_rfl) _
        _ = ∫⁻ u, (escapeSet (K i) (linComb (V i) (aff u + c))).indicator 1 (x i)
              ∂stdNormalPi k := by
            congr 1; funext u
            rw [Set.indicator_of_mem (show x i ∈ escapeSet _ _ from Or.inl hx), Pi.one_apply]
    · have hx' : ‖x i‖ < 1 := not_le.1 hx
      have hrw : ∀ u, (escapeSet (K i) (linComb (V i) (aff u + c))).indicator
          (1 : E → ℝ≥0∞) (x i) = (K i)ᶜ.indicator 1 (∑ j, u j • (Real.sqrt s • V i j) +
            (linComb (V i) (fun j => s * δ j) - (fromBall (x i) - linComb (V i) c))) := by
        intro u
        rw [indicator_escapeSet_eq (hKs i) hx', linComb_add_sub]
        simp only [haff]
        rw [linComb_affine]
      simp_rw [hrw, smul_linComb]
      exact lintegral_indicator_compl_le_add (hKc i) (hKv i) (hKs i) _ _
  -- the factorization `tilt(δ, a + c) = tilt(δ, c) tilt(δ − c, a)`
  have hkey : ∀ x : ι → E, ∀ δ : Fin k → ℝ,
      q * ∫⁻ a, tiltDensity δ (a + c) ∂normalPi k t ≤
        ∫⁻ a, escapeLoss w V K (a + c) x * tiltDensity δ (a + c) ∂normalPi k t := by
    intro x δ
    simp_rw [tiltDensity_add δ _ c]
    have hm1 : Measurable fun a => tiltDensity (δ - c) a := measurable_tiltDensity _
    rw [lintegral_const_mul _ hm1]
    have : ∀ a, escapeLoss w V K (a + c) x * (tiltDensity δ c * tiltDensity (δ - c) a) =
        tiltDensity δ c * (escapeLoss w V K (a + c) x * tiltDensity (δ - c) a) := fun a => by
      ring
    simp_rw [this]
    rw [lintegral_const_mul' _ _ (by simp [tiltDensity]), mul_left_comm]
    gcongr
    exact hkey0 x (δ - c)
  -- integrate against `M` and swap the order of integration
  have hE : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      escapeLoss w V K (q.1 + c) q.2.1 := by
    unfold escapeLoss
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_escapeSet_indicator (hKc i)
        ((measurable_linComb _).comp (measurable_fst.add_const c))
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).const_mul _
  have hT : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      tiltDensity q.2.2 (q.1 + c) :=
    measurable_tiltDensity_comp (measurable_fst.add_const c) (measurable_snd.comp measurable_snd)
  have hF : Measurable fun q : (Fin k → ℝ) × ((ι → E) × (Fin k → ℝ)) =>
      escapeLoss w V K (q.1 + c) q.2.1 * tiltDensity q.2.2 (q.1 + c) := hE.mul hT
  -- the tilted risk at every parameter
  have hbound : ∀ b : Fin k → ℝ,
      ∫⁻ p, escapeLoss w V K b p.1 * tiltDensity p.2 b ∂M ≤ m + W * Uᶜ.indicator 1 b := by
    intro b
    by_cases hb : b ∈ U
    · exact (hm b hb).trans le_self_add
    · calc ∫⁻ p, escapeLoss w V K b p.1 * tiltDensity p.2 b ∂M
          ≤ ∫⁻ p, W * tiltDensity p.2 b ∂M :=
            lintegral_mono fun p => mul_le_mul_left (escapeLoss_le w V K b p.1) _
        _ = W := by
            rw [lintegral_const_mul' _ _ (ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top),
              h1, mul_one]
        _ ≤ m + W * Uᶜ.indicator 1 b := by
            rw [Set.indicator_of_mem (show b ∈ Uᶜ from hb), Pi.one_apply, mul_one]
            exact le_add_self
  have hUm : Measurable fun a : Fin k → ℝ => Uᶜ.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (a + c) :=
    (measurable_one.indicator hU.compl).comp (measurable_id.add_const c)
  calc q = q * ∫⁻ a, ∫⁻ p, tiltDensity p.2 (a + c) ∂M ∂normalPi k t := by
        simp [h1]
    _ = ∫⁻ p, q * ∫⁻ a, tiltDensity p.2 (a + c) ∂normalPi k t ∂M := by
        rw [lintegral_lintegral_swap hT.aemeasurable,
          lintegral_const_mul _ (hT.lintegral_prod_left' (μ := normalPi k t))]
    _ ≤ ∫⁻ p, ∫⁻ a, escapeLoss w V K (a + c) p.1 * tiltDensity p.2 (a + c) ∂normalPi k t ∂M :=
        lintegral_mono fun p => hkey p.1 p.2
    _ = ∫⁻ a, ∫⁻ p, escapeLoss w V K (a + c) p.1 * tiltDensity p.2 (a + c) ∂M ∂normalPi k t :=
        (lintegral_lintegral_swap hF.aemeasurable).symm
    _ ≤ ∫⁻ a, (m + W * Uᶜ.indicator 1 (a + c)) ∂normalPi k t :=
        lintegral_mono fun a => hbound (a + c)
    _ = m + W * normalPi k t ((fun a => a + c) ⁻¹' Uᶜ) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hUm]
        congr 2
        have hpre : MeasurableSet ((fun a : Fin k → ℝ => a + c) ⁻¹' Uᶜ) :=
          (measurable_add_const c) hU.compl
        rw [← lintegral_indicator_one hpre]
        rfl

end ConeBayes

section ConeBall

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Directions in the span of finitely many cone elements have arbitrarily large balls of
coefficients inside the cone.** Let `g₁, …, gₘ ∈ C` for a convex cone `C ⊆ S`, `0 ∈ S`, and let
`e₁, …, eₖ` be orthonormal with the same span as the `gₗ`. Then for every `R` there is a centre
`c ∈ ℝᵏ` with `∑ⱼ aⱼeⱼ ∈ S` whenever `‖a − c‖ ≤ R`. The coefficient map
`b ↦ (⟨eⱼ, ∑ₗ bₗgₗ⟩)ⱼ` is linear and onto, hence open, so the image of the open positive orthant
is an open cone in `ℝᵏ`; scaling a ball inside it gives balls of any radius. -/
theorem exists_closedBall_subset_coeff_of_convexCone (C : ConvexCone ℝ H) {S : Set H}
    (hS0 : (0 : H) ∈ S) (hCS : (C : Set H) ⊆ S) {m : ℕ} {g : Fin m → H}
    (hg : ∀ l, g l ∈ C) {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (hspan : Submodule.span ℝ (range e) = Submodule.span ℝ (range g)) (R : ℝ) :
    ∃ c : Fin k → ℝ, ∀ a, dist a c ≤ R → ∑ j, a j • e j ∈ S := by
  -- the coefficient map
  set Ψ : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun b j => inner ℝ (e j) (∑ l, b l • g l)
      map_add' := fun b b' => by
        funext j
        simp [add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun c b => by
        funext j
        simp [mul_smul, ← Finset.smul_sum, inner_smul_right] } with hΨ
  have hexp : ∀ v ∈ Submodule.span ℝ (range e), ∑ j, inner ℝ (e j) v • e j = v := by
    intro v hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    simp_rw [he.inner_right_fintype]
  have hΨe : ∀ b, ∑ j, Ψ b j • e j = ∑ l, b l • g l := fun b =>
    hexp _ (hspan ▸ Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  have hsurj : Function.Surjective Ψ := by
    intro a
    have hv : ∑ j, a j • e j ∈ Submodule.span ℝ (range g) :=
      hspan ▸ Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    refine ⟨b, funext fun j => ?_⟩
    simp only [hΨ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hb, he.inner_right_fintype]
  -- the image of the open orthant is open
  set O : Set (Fin m → ℝ) := Set.pi univ fun _ => Ioi 0 with hO
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
  have hΨO : IsOpen (Ψ '' O) := LinearMap.isOpenMap_of_finiteDimensional Ψ hsurj O hOo
  have h1O : (fun _ => (1 : ℝ)) ∈ O := fun _ _ => show (0 : ℝ) < 1 from zero_lt_one
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΨO _ (mem_image_of_mem Ψ h1O)
  set a₀ := Ψ fun _ => (1 : ℝ)
  set τ : ℝ := (|R| + 1) / ε with hτ
  have hτp : 0 < τ := by positivity
  refine ⟨τ • a₀, fun a ha => ?_⟩
  have hin : τ⁻¹ • a ∈ Metric.ball a₀ ε := by
    rw [Metric.mem_ball]
    have : dist (τ⁻¹ • a) a₀ = τ⁻¹ * dist a (τ • a₀) := by
      conv_lhs => rw [show a₀ = τ⁻¹ • (τ • a₀) by
        rw [smul_smul, inv_mul_cancel₀ hτp.ne', one_smul]]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hτp)]
    rw [this]
    have hd : dist a (τ • a₀) ≤ |R| := ha.trans (le_abs_self R)
    have hτi : 0 < τ⁻¹ := inv_pos.2 hτp
    calc τ⁻¹ * dist a (τ • a₀) ≤ τ⁻¹ * |R| := by gcongr
      _ < τ⁻¹ * (|R| + 1) := by gcongr; linarith
      _ = ε := by rw [hτ, inv_div, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨b, hbO, hb⟩ := hball hin
  have hpos : ∀ l, 0 < τ * b l := fun l => mul_pos hτp (hbO l trivial)
  have ha : a = Ψ (τ • b) := by
    rw [map_smul, hb, smul_smul, mul_inv_cancel₀ hτp.ne', one_smul]
  rw [ha, hΨe]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases sum_smul_mem_convexCone_or_eq_zero C g hg (fun l => τ * b l) hpos with h | h
  · exact hCS h
  · rw [h]; exact hS0

end ConeBall

section ConeCore

/-- The Gaussian prior puts little mass far out: for every `t` and `ε > 0` there is `R` with
`Nₖ(0, tI)(‖a‖ > R) ≤ ε`. -/
private theorem exists_normalPi_norm_gt_le (k : ℕ) (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, normalPi k t {a | R < ‖a‖} ≤ ε := by
  set s : ℕ → Set (Fin k → ℝ) := fun R => {a | (R : ℝ) < ‖a‖} with hs
  have hsm : ∀ R, MeasurableSet (s R) := fun R => measurableSet_lt measurable_const
    continuous_norm.measurable
  have hanti : Antitone s := fun R R' hRR' a (ha : (R' : ℝ) < ‖a‖) =>
    show (R : ℝ) < ‖a‖ from lt_of_le_of_lt (by exact_mod_cast hRR') ha
  have hinter : (⋂ R, s R) = ∅ := by
    ext a
    simp only [mem_iInter, hs, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨R, hR⟩ := exists_nat_ge ‖a‖
    exact ⟨R, hR⟩
  have hlim := tendsto_measure_iInter_atTop (μ := normalPi k t)
    (fun R => (hsm R).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨R, hR⟩ := (hlim.eventually (ge_mem_nhds hε)).exists
  exact ⟨R, hR⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5, step (a), for experiments indexed by a set `S` and one orthonormal family
of directions whose coefficient set contains arbitrarily large balls** (pp. 563–564, in the
setting of Problem 3.12.1, p. 568). Let the experiments be asymptotically normal on `S ∋ 0`,
the parameters regular on `S` and `rₙ(Tₙ − κₙ(0))` measurable. Let `e₁, …, eₖ` be orthonormal,
each a linear combination of `g₁, …, gₘ ∈ S`, and suppose that for every `R` some closed ball of
radius `R` in `ℝᵏ` consists of coefficients `a` with `∑ⱼ aⱼeⱼ ∈ S` (as when the `gₗ` lie in a
convex cone `C ⊆ S` spanning the same space as the `eⱼ`,
`exists_closedBall_subset_coeff_of_convexCone`). Then for a loss of the special form
`ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}` (`cylinderLoss`) with `Kᵢ` compact, convex and symmetric,
`E ∑ᵢ wᵢ 1{βᵢ(Gₖ) ∉ Kᵢ} ≤ minimaxRisk P κ r T ℓ` for `Gₖ = ∑ⱼ Aⱼκ̇(eⱼ)`, `A ~ Nₖ(0, I)`.

The proof is that of `lintegral_le_minimaxRisk_cylinder` with three changes. The
log-likelihood statistics in the directions `eⱼ` (which need not lie in `S`) are the linear
combinations `δₙ,ⱼ = ∑ₗ Aⱼₗ Δₙ,gₗ`, and Le Cam's third lemma is applied only along
`h = ∑ⱼ aⱼeⱼ ∈ S` (`weakConv_tilt_of_distTendsto`). The prior `Nₖ(c, tI)` is centred at the
centre `c` of a ball of coefficients in `S` of radius `R` with `Nₖ(0, tI)(‖a‖ > R)` small
(`gaussian_risk_le_of_tilted_risk_le_on`); as `t → ∞` the mass outside the ball vanishes. -/
theorem lintegral_le_minimaxRisk_cylinder_on {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hAN : AsymptoticallyNormalOn P S)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i)) (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) {m₀ : ℕ} {g : Fin m₀ → H}
    (hgS : ∀ l, g l ∈ S) (hge : ∀ j, e j ∈ Submodule.span ℝ (range g))
    (hball : ∀ R : ℝ, ∃ c : Fin k → ℝ, ∀ a, dist a c ≤ R → ∑ j, a j • e j ∈ S) :
    ∫⁻ u, ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (linComb (fun j => β i (κdot (e j))) u)
      ∂stdNormalPi k ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  set m := minimaxRisk P κ r T (cylinderLoss w β K) with hmdef
  by_cases hm : m = ∞
  · rw [hm]; exact le_top
  obtain ⟨Δ, hΔm, hLR, hLR0, hΔ⟩ := exists_measurable_of_asymptoticallyNormalOn hAN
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
  -- the log-likelihood statistics in the directions `eⱼ`
  have hA : ∀ j, ∃ A : Fin m₀ → ℝ, ∑ l, A l • g l = e j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hge j)
  choose A hA using hA
  set Amap : (Fin m₀ → ℝ) → Fin k → ℝ := fun y j => ∑ l, A j l * y l with hAmap
  have hAc : Continuous Amap := by fun_prop
  set δ : ∀ n, 𝒳 n → Fin k → ℝ := fun n x => Amap fun l => Δ n (g l) x with hδ
  have hδm : ∀ n, Measurable (δ n) := fun n =>
    hAc.measurable.comp (measurable_pi_iff.2 fun l => hΔm n (g l))
  obtain ⟨ν, hν, hνconv, hνlaw⟩ := hΔ m₀ g hgS
  have hν' : IsProbabilityMeasure (ν.map Amap) := inferInstance
  have hδconv : WeakConv (fun n => P n 0) δ atTop (ν.map Amap) := hνconv.map hAc
  obtain ⟨M, hMp, hMconv⟩ := exists_weakConv_prodMk_of_ultrafilter (μ := fun n => P n 0) hXm
    hδm (isTightMeasureSet_range_of_mem_compact hXm (isCompact_closedBall 0 1) hXK) hδconv U
  have hsnd : M.map Prod.snd = ν.map Amap :=
    WeakConv.unique (hMconv.map continuous_snd) fun f => (hδconv f).mono_left hUle
  -- the linear combinations of the limit are Gaussian with variance `∑ⱼ aⱼ²`
  have hcoef : ∀ a : Fin k → ℝ, ∑ l, (∑ j, a j * A j l) • g l = ∑ j, a j • e j := by
    intro a
    simp_rw [← hA, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hsnda : ∀ a : Fin k → ℝ, (M.map Prod.snd).map (fun y => ∑ j, a j * y j) =
      gaussianReal 0 (∑ j, a j ^ 2).toNNReal := by
    intro a
    rw [hsnd, Measure.map_map (by fun_prop) hAc.measurable]
    have hfun : ((fun y : Fin k → ℝ => ∑ j, a j * y j) ∘ Amap) =
        fun y => ∑ l, (∑ j, a j * A j l) * y l := by
      funext y
      simp only [Function.comp_apply, hAmap, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, hνlaw, hcoef]
    congr 1
    ext
    rw [NNReal.coe_pow, coe_nnnorm, norm_sum_smul_sq_of_orthonormal he,
      Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have h1 : ∀ a, ∫⁻ p, tiltDensity p.2 a ∂M = 1 := fun a =>
    lintegral_tiltDensity_eq_one a (hsnda a)
  -- Le Cam's third lemma along the directions in `S`
  have htilt : ∀ a, ∑ j, a j • e j ∈ S →
      IsProbabilityMeasure (leCamLaw (M.map (tiltMap a))) ∧
        WeakConv (fun n => P n (∑ j, a j • e j)) X U (leCamLaw (M.map (tiltMap a))) := by
    intro a ha
    set h : H := ∑ j, a j • e j with hh
    set b : Fin m₀ → ℝ := fun l => ∑ j, a j * A j l with hb
    have hD : DistTendstoOuterProb (fun n => P n 0)
        (fun n x => Δ n h x - ∑ j, a j * δ n x j) (fun _ _ => (0 : ℝ)) atTop := by
      obtain ⟨ν', -, hconv', hlaw'⟩ := hΔ (m₀ + 1) (Fin.cons h g)
        (fun l => Fin.cases ha hgS l)
      set a' : Fin (m₀ + 1) → ℝ := Fin.cons 1 (-b) with ha'
      have hg' : Continuous fun y : Fin (m₀ + 1) → ℝ => ∑ j, a' j * y j := by fun_prop
      have h1' := hconv'.map hg'
      have h0 : ‖∑ j, a' j • (Fin.cons h g : Fin (m₀ + 1) → H) j‖₊ ^ 2 = 0 := by
        have : ∑ j, a' j • (Fin.cons h g : Fin (m₀ + 1) → H) j = 0 := by
          simp only [Fin.sum_univ_succ, ha', Fin.cons_zero, Fin.cons_succ, one_smul,
            Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hb]
          rw [hcoef, hh, add_neg_cancel]
        simp [this]
      rw [hlaw', h0, gaussianReal_zero_var] at h1'
      refine (weakConv_dirac_iff (0 : ℝ)).1 ?_
      convert h1' using 1
      funext n x
      simp only [Fin.sum_univ_succ, ha', Fin.cons_zero, Fin.cons_succ, one_mul, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib, hδ, hAmap, hb, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, sub_eq_add_neg]
      congr 2
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    have hnorm : ‖h‖ ^ 2 = ∑ j, a j ^ 2 := norm_sum_smul_sq_of_orthonormal he a
    exact weakConv_tilt_of_distTendsto (hLR · h ha) (hLR0 h ha) hUle hMconv a hnorm hD
      (hsnda a)
  set V : ι → Fin k → E := fun i j => β i (κdot (e j)) with hV
  have hlin : ∀ i a, β i (κdot (∑ j, a j • e j)) = linComb (V i) a := by
    intro i a
    simp [linComb, hV, map_sum, map_smul]
  -- the tilted risks of the enlarged escape events are bounded by `m` for directions in `S`
  have hmain : ∀ η : ℝ, 0 < η → ∀ a, ∑ j, a j • e j ∈ S → ∫⁻ p, escapeLoss w V
      (fun i => Metric.cthickening η (K i)) a p.1 * tiltDensity p.2 a ∂M ≤ m := by
    intro η hη a ha
    set h : H := ∑ j, a j • e j with hh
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
    have : IsProbabilityMeasure (leCamLaw (M.map (tiltMap a))) := (htilt a ha).1
    rw [heq]
    refine ((htilt a ha).2.lintegral_le_liminf_of_lsc hlsc).trans ?_
    refine le_trans ?_ (hU h)
    refine liminf_le_liminf ?_
    have hev : ∀ᶠ n in atTop, ∀ i,
        dist (β i (r n (κ n h - κ n 0))) (linComb (V i) a) ≤ η := by
      refine eventually_all.2 fun i => ?_
      have := (((β i).continuous.tendsto _).comp (hRP h ha)).eventually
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
  -- the Bayes step with centred priors, then the limit
  set W : ℝ≥0∞ := ∑ i, (w i : ℝ≥0∞) with hW
  have hWtop : W ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top
  have hbayes : ∀ n : ℕ, ∫⁻ u, ∑ i, (w i : ℝ≥0∞) *
      (Metric.cthickening (1 / ((n : ℝ) + 1)) (K i))ᶜ.indicator 1
        (Real.sqrt (postVar ((n : ℝ≥0) + 1)) • linComb (V i) u) ∂stdNormalPi k ≤
        m + W * ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    obtain ⟨Rn, hRn⟩ := exists_normalPi_norm_gt_le k ((n : ℝ≥0) + 1)
      (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
    obtain ⟨c, hc⟩ := hball Rn
    have h := gaussian_risk_le_of_tilted_risk_le_on w V (fun i => Metric.isClosed_cthickening)
      (fun i => (hKv i).cthickening _) (fun i y hy => neg_mem_cthickening (hKs i) hy) h1
      (Metric.isClosed_closedBall (x := c) (ε := Rn)).measurableSet
      (fun a ha => hmain (1 / ((n : ℝ) + 1)) (by positivity) a (hc a ha))
      (t := (n : ℝ≥0) + 1) (by positivity) c
    refine h.trans (add_le_add le_rfl (mul_le_mul' le_rfl ((measure_mono ?_).trans hRn)))
    intro a ha
    simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_add_self_left,
      not_le] at ha
    exact ha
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
  have herr : Tendsto (fun n : ℕ => W * ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    simpa using ENNReal.Tendsto.const_mul this (Or.inr hWtop)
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
    _ ≤ liminf (fun n : ℕ => m + W * ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hbayes)
    _ = m := by
        show liminf ((fun _ => m) + fun n : ℕ => W * ((n : ℝ≥0∞) + 1)⁻¹) atTop = m
        rw [ENNReal.liminf_add_of_right_tendsto_zero herr]
        exact liminf_const m

end ConeCore

section ConeFamilies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Restricting a functional to a larger subspace does not decrease its norm. -/
private theorem norm_comp_subtypeL_mono (f : StrongDual ℝ H) {V W : Submodule ℝ H} (hVW : V ≤ W) :
    ‖f.comp V.subtypeL‖ ≤ ‖f.comp W.subtypeL‖ :=
  (f.comp V.subtypeL).opNorm_le_bound (norm_nonneg _) fun x =>
    ((f.comp W.subtypeL).le_opNorm ⟨x, hVW x.2⟩).trans_eq (by rfl)

/-- The norm of a functional is attained on the span of a set `C` whose span is dense. -/
theorem norm_comp_span_subtypeL_eq (f : StrongDual ℝ H) {C : Set H}
    (hC : Dense (Submodule.span ℝ C : Set H)) :
    ‖f.comp (Submodule.span ℝ C).subtypeL‖ = ‖f‖ := by
  refine le_antisymm ((f.comp _).opNorm_le_bound (norm_nonneg _) fun x => by
    simpa using f.le_opNorm (x : H)) ?_
  classical
  have : Nonempty {s : Finset H // (s : Set H) ⊆ C} := ⟨⟨∅, by simp⟩⟩
  have : IsDirected {s : Finset H // (s : Set H) ⊆ C} (· ≤ ·) := ⟨fun a b =>
    ⟨⟨a.1 ∪ b.1, by rw [Finset.coe_union]; exact union_subset a.2 b.2⟩,
      show a.1 ⊆ a.1 ∪ b.1 from Finset.subset_union_left,
      show b.1 ⊆ a.1 ∪ b.1 from Finset.subset_union_right⟩⟩
  refine le_of_tendsto' (tendsto_norm_comp_span_finset f hC) fun s => ?_
  exact norm_comp_subtypeL_mono f (Submodule.span_mono s.2)

/-- Bessel's inequality for a functional: `∑ⱼ f(vⱼ)² ≤ ‖f|_W‖²` for orthonormal `vⱼ ∈ W`. -/
private theorem sum_sq_le_norm_comp_subtypeL_sq (f : StrongDual ℝ H) {W : Submodule ℝ H}
    {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℝ v) (hvW : ∀ j, v j ∈ W) :
    ∑ j, (f (v j)) ^ 2 ≤ ‖f.comp W.subtypeL‖ ^ 2 := by
  set σ := ∑ j, (f (v j)) ^ 2 with hσ
  set N := ‖f.comp W.subtypeL‖ with hN
  set x : H := ∑ j, f (v j) • v j with hx
  have hxW : x ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvW j)
  have hnx : ‖x‖ ^ 2 = σ := norm_sum_smul_sq_of_orthonormal hv _
  have hfx : f x = σ := by
    simp [hx, map_sum, map_smul, hσ, sq]
  have hle : |f x| ≤ N * ‖x‖ := by
    have := (f.comp W.subtypeL).le_opNorm ⟨x, hxW⟩
    simpa [Real.norm_eq_abs] using this
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hN0 : 0 ≤ N := norm_nonneg _
  have h2 : σ ^ 2 ≤ N ^ 2 * σ := by
    have := mul_self_le_mul_self (abs_nonneg _) hle
    rw [abs_mul_abs_self, hfx] at this
    nlinarith [hnx]
  rcases hσ0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **Finite-dimensional stages spanned by cone elements exhaust the limit covariance.** Let
`C ⊆ H` have dense linear span and `A : H → F` be continuous linear into a finite-dimensional
space. There are finite families `gₙ` in `C` and orthonormal bases `eₙ` of `span gₙ` with
`∑ⱼ (b A eₙ,ⱼ)² → ‖b ∘ A‖²` for every `b ∈ F*`. This is `exists_orthonormal_tendsto_sum_sq`
for the inner product space `span C`, followed by the enlargement of each stage to the span of
finitely many elements of `C` (the sums increase, by Bessel's inequality, and stay below
`‖b ∘ A‖²`). -/
theorem exists_orthonormal_span_cone_tendsto_sum_sq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {C : Set H}
    (hC : Dense (Submodule.span ℝ C : Set H)) (A : H →L[ℝ] F) :
    ∃ (k : ℕ → ℕ) (e : ∀ n, Fin (k n) → H) (m : ℕ → ℕ) (g : ∀ n, Fin (m n) → H),
      (∀ n, Orthonormal ℝ (e n)) ∧ (∀ n l, g n l ∈ C) ∧
      (∀ n, Submodule.span ℝ (range (e n)) = Submodule.span ℝ (range (g n))) ∧
      ∀ b : StrongDual ℝ F, Tendsto (fun n => ∑ j, (b (A (e n j))) ^ 2) atTop
        (𝓝 (‖b.comp A‖ ^ 2)) := by
  classical
  set H₀ := Submodule.span ℝ C with hH₀
  obtain ⟨k₀, hs, hon, hconv⟩ := exists_orthonormal_tendsto_sum_sq (A.comp H₀.subtypeL)
  -- finitely many cone elements spanning each stage
  have hfin : ∀ n j, ∃ t : Finset H, (t : Set H) ⊆ C ∧
      (hs n j : H) ∈ Submodule.span ℝ (t : Set H) := fun n j =>
    Submodule.mem_span_finite_of_mem_span (hs n j).2
  choose t htC hts using hfin
  set Tn : ℕ → Finset H := fun n => Finset.univ.biUnion (t n) with hTn
  have hTC : ∀ n, (Tn n : Set H) ⊆ C := fun n x hx => by
    simp only [hTn, Finset.coe_biUnion, Finset.coe_univ, mem_univ, iUnion_true,
      mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact htC n j hj
  set W : ℕ → Submodule ℝ H := fun n => Submodule.span ℝ (Tn n : Set H) with hW
  have hWfd : ∀ n, FiniteDimensional ℝ (W n) := fun n =>
    FiniteDimensional.span_of_finite ℝ (Tn n).finite_toSet
  have hsW : ∀ n j, (hs n j : H) ∈ W n := fun n j =>
    Submodule.span_mono (fun x hx => by
      simp only [hTn, Finset.coe_biUnion, Finset.coe_univ, mem_univ, iUnion_true, mem_iUnion]
      exact ⟨j, hx⟩) (hts n j)
  refine ⟨fun n => Module.finrank ℝ (W n), fun n j => ((stdOrthonormalBasis ℝ (W n)) j : H),
    fun n => (Tn n).card, fun n l => ((Tn n).equivFin.symm l : H),
    fun n => (stdOrthonormalBasis ℝ (W n)).orthonormal.comp_linearIsometry (W n).subtypeₗᵢ,
    fun n l => hTC n ((Tn n).equivFin.symm l).2, fun n => ?_, fun b => ?_⟩
  · -- both families span `W n`
    have h1 : range (fun j => ((stdOrthonormalBasis ℝ (W n)) j : H)) =
        (W n).subtype '' range (stdOrthonormalBasis ℝ (W n)) := by
      rw [← range_comp]; rfl
    have h2 : range (fun l => ((Tn n).equivFin.symm l : H)) = (Tn n : Set H) := by
      ext x
      constructor
      · rintro ⟨l, rfl⟩
        exact ((Tn n).equivFin.symm l).2
      · intro hx
        exact ⟨(Tn n).equivFin ⟨x, hx⟩, by simp⟩
    rw [h1, h2, Submodule.span_image]
    have h3 : Submodule.span ℝ (range (stdOrthonormalBasis ℝ (W n))) = ⊤ := by
      have := (stdOrthonormalBasis ℝ (W n)).toBasis.span_eq
      simpa using this
    rw [h3, Submodule.map_subtype_top]
  · -- the sums are sandwiched
    set f := b.comp A
    have hsum : ∀ n, ∑ j, (b (A ((stdOrthonormalBasis ℝ (W n)) j : H))) ^ 2 =
        ‖f.comp (W n).subtypeL‖ ^ 2 := fun n => by
      rw [(stdOrthonormalBasis ℝ (W n)).norm_dual]
      rfl
    simp_rw [hsum]
    have hlim0 := hconv b
    have hnorm : ‖b.comp (A.comp H₀.subtypeL)‖ = ‖f‖ := by
      rw [← norm_comp_span_subtypeL_eq f hC]
      rfl
    rw [hnorm] at hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim0 tendsto_const_nhds (fun n => ?_)
      fun n => ?_
    · have hon' : Orthonormal ℝ fun j => (hs n j : H) :=
        (hon n).comp_linearIsometry H₀.subtypeₗᵢ
      exact sum_sq_le_norm_comp_subtypeL_sq f hon' (hsW n)
    · have := (f.comp (W n).subtypeL).opNorm_le_bound (norm_nonneg f) fun x => by
        simpa using f.le_opNorm (x : H)
      exact pow_le_pow_left₀ (norm_nonneg _) this 2

end ConeFamilies

section ConeCylinder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5, step (a), for experiments indexed by a set containing a convex cone**
(pp. 563–564 with Problem 3.12.1, p. 568). Let `S ∋ 0` contain a convex cone `C` whose linear
span is dense in `H`, the experiments be asymptotically normal on `S`, the parameters regular
on `S` and `rₙ(Tₙ − κₙ(0))` measurable. For a loss `ℓ(y) = ∑ᵢ wᵢ 1{βᵢy ∉ Kᵢ}`
(`cylinderLoss`) with `Kᵢ` compact, convex and symmetric, `E ℓ(G) ≤ minimaxRisk P κ r T ℓ`
for every measurable `G` with `b(G) ~ N(0, ‖b ∘ κ̇‖²)`, `b ∈ B*`. The stages are the spans of
finitely many elements of `C` (`exists_orthonormal_span_cone_tendsto_sum_sq`), each handled by
`lintegral_le_minimaxRisk_cylinder_on`; the limit is taken in law as in
`lintegral_cylinderLoss_le_minimaxRisk`. -/
theorem lintegral_cylinderLoss_le_minimaxRisk_on {P : ∀ n, H → Measure (𝒳 n)}
    [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H} (hS0 : (0 : H) ∈ S)
    (C : ConvexCone ℝ H) (hCS : (C : Set H) ⊆ S)
    (hCd : Dense (Submodule.span ℝ (C : Set H) : Set H)) (hAN : AsymptoticallyNormalOn P S)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hZ : ∀ n, Measurable fun x => r n (T n x - κ n 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hGm : Measurable G)
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  have hμ := isProbabilityMeasure_of_map_eq_gaussianReal hGm hGlaw
  set βp : B →L[ℝ] (ι → E) := ContinuousLinearMap.pi β with hβp
  obtain ⟨k, e, m₀, g, hon, hgC, hspan, hconv⟩ :=
    exists_orthonormal_span_cone_tendsto_sum_sq hCd (βp.comp κdot)
  set f : (ι → E) → ℝ≥0∞ := fun x => ∑ i, (w i : ℝ≥0∞) * (K i)ᶜ.indicator 1 (x i) with hf
  have hlsc : LowerSemicontinuous f := by
    refine lowerSemicontinuous_sum fun i _ => ?_
    have hopen : IsOpen {x : ι → E | x i ∈ (K i)ᶜ} :=
      (hKc i).isClosed.isOpen_compl.preimage (continuous_apply i)
    have : (fun x : ι → E => (w i : ℝ≥0∞) * (K i)ᶜ.indicator (1 : E → ℝ≥0∞) (x i)) =
        fun x => (w i : ℝ≥0∞) * {x : ι → E | x i ∈ (K i)ᶜ}.indicator 1 x := by
      funext x
      by_cases hx : x i ∈ K i <;> simp [hx]
    rw [this]
    exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      (hopen.lowerSemicontinuous_indicator (by simp)) fun _ _ hab => mul_le_mul_right hab _
  have hY : Measurable fun ω => βp (G ω) := βp.continuous.measurable.comp hGm
  have hW := weakConv_linComb_of_tendsto_sum_sq (fun n j => (βp.comp κdot) (e n j)) hY
    (fun b => ‖b.comp (βp.comp κdot)‖₊ ^ 2) (fun b => hGlaw (b.comp βp))
    (fun b => by simpa using hconv b)
  have h1 := hW.lintegral_le_liminf_of_lsc hlsc
  rw [lintegral_map hlsc.measurable hY] at h1
  refine h1.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_))
  have hge : ∀ j, e n j ∈ Submodule.span ℝ (range (g n)) := fun j =>
    hspan n ▸ Submodule.subset_span ⟨j, rfl⟩
  have h2 := lintegral_le_minimaxRisk_cylinder_on hAN hRP hZ w β hKc hKv hKs (hon n)
    (fun l => hCS (hgC n l)) hge
    (exists_closedBall_subset_coeff_of_convexCone C hS0 hCS (hgC n) (hon n) (hspan n))
  refine le_trans (le_of_eq ?_) h2
  refine lintegral_congr fun u => ?_
  simp only [hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← linComb_pi_apply β (fun j => κdot (e n j)) u i]
  rfl

omit [MeasurableSpace B] [BorelSpace B] in
/-- **Theorem 3.12.5, step (a), for weakly measurable statistics, experiments indexed by a set
containing a convex cone.** The analogue of
`lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp`: only the finite-dimensional
statistics `βᵢ(rₙ(Tₙ − κₙ(0)))` and `βᵢ(G)` are assumed measurable. -/
theorem lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp_on
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H}
    (hS0 : (0 : H) ∈ S) (C : ConvexCone ℝ H) (hCS : (C : Set H) ⊆ S)
    (hCd : Dense (Submodule.span ℝ (C : Set H) : Set H)) (hAN : AsymptoticallyNormalOn P S)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (β : ι → B →L[ℝ] E) {K : ι → Set E}
    (hZ : ∀ n i, Measurable fun x => β i (r n (T n x - κ n 0)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : ∀ i, Measurable fun ω => β i (G ω))
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2))
    (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  set βp : B →L[ℝ] (ι → E) := ContinuousLinearMap.pi β with hβp
  have hloss : ∀ y : B, cylinderLoss w (fun i => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => E) i) K (βp y) = cylinderLoss w β K y := fun y => by
    simp [cylinderLoss, hβp]
  have hβm : Measurable fun ω => βp (G ω) := measurable_pi_iff.2 hGm
  have key := lintegral_cylinderLoss_le_minimaxRisk_on (B := ι → E) (E := E) hS0 C hCS hCd hAN
    (κ := fun n h => βp (r n (κ n h))) (κdot := βp.comp κdot) (r := fun _ => LinearMap.id)
    (fun h hh => by
      refine ((βp.continuous.tendsto _).comp (hRP h hh)).congr fun n => ?_
      simp [map_sub])
    (T := fun n x => βp (r n (T n x)))
    (fun n => by
      have hm : Measurable fun x => βp (r n (T n x - κ n 0)) :=
        measurable_pi_iff.2 fun i => hZ n i
      convert hm using 2 with x
      simp [map_sub])
    (G := fun ω => βp (G ω)) hβm
    (fun b => by
      have := hGlaw (b.comp βp)
      simpa [ContinuousLinearMap.comp_assoc] using this)
    w (fun i => ContinuousLinearMap.proj i) hKc hKv hKs
  simp only [hloss] at key
  refine key.trans (le_of_eq ?_)
  unfold minimaxRisk
  congr 1
  funext I
  congr 1
  funext n
  congr 1
  funext h
  congr 1
  funext _
  congr 1
  funext x
  rw [LinearMap.id_apply, ← map_sub, ← map_sub, hloss]

end ConeCylinder

section ConeAsymptotic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Theorem 3.12.5, step (a), for asymptotically `B'`-measurable estimators and experiments
indexed by a set containing a convex cone** (pp. 563–564 with Problem 3.12.1, p. 568). The
analogue of `lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor`, with the
same proof (measurable truncations chosen diagonally, then the measurable case
`lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp_on`). Besides asymptotic normality
and regularity on `S`, the proof uses `Pₙ,ₕ ◁ Pₙ,₀` for every `h` at which a risk is taken
(`hcont`); for the risks of `S`-indexed experiments this follows from asymptotic normality on
`S` (`AsymptoticallyNormalOn.contiguous`). -/
theorem lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor_on
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H}
    (hS0 : (0 : H) ∈ S) (C : ConvexCone ℝ H) (hCS : (C : Set H) ⊆ S)
    (hCd : Dense (Submodule.span ℝ (C : Set H) : Set H)) (hAN : AsymptoticallyNormalOn P S)
    (hcont : ∀ h, Contiguous (fun n => P n h) (fun n => P n 0) atTop)
    {κ : ∀ _ : ℕ, H → B} {r : ℕ → B →ₗ[ℝ] B}
    (hbdd : ∀ h, ∃ M : ℝ, ∀ᶠ n in atTop, ‖r n (κ n h - κ n 0)‖ ≤ M)
    {κdot : H →L[ℝ] B} (hRP : RegularParameterOn S κ κdot r)
    {T : ∀ n, 𝒳 n → B} {B' : Submodule ℝ (B →L[ℝ] ℝ)}
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) {m : ℕ} (β : ι → B →L[ℝ] (Fin m → ℝ))
    (hβ : ∀ i (l : Fin m), (ContinuousLinearMap.proj l).comp (β i) ∈ B')
    {K : ι → Set (Fin m → ℝ)} (hKc : ∀ i, IsCompact (K i)) (hKv : ∀ i, Convex ℝ (K i))
    (hKs : ∀ i, ∀ y ∈ K i, -y ∈ K i)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B}
    (hGm : ∀ i, Measurable fun ω => β i (G ω))
    (hGlaw : ∀ b : StrongDual ℝ B,
      μ.map (fun ω => b (G ω)) = gaussianReal 0 (‖b.comp κdot‖₊ ^ 2)) :
    ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ ≤ minimaxRisk P κ r T (cylinderLoss w β K) := by
  classical
  -- coordinates `b'ⱼ = proj_l ∘ βᵢ`, `j = (i, l)`
  set c : ι × Fin m → B →L[ℝ] ℝ := fun j => (ContinuousLinearMap.proj j.2).comp (β j.1)
    with hc
  set Φ : B →L[ℝ] (ι × Fin m → ℝ) := ContinuousLinearMap.pi c with hΦ
  set πi : ι → (ι × Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun i =>
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (i, l) with hπ
  have hπΦ : ∀ i y, πi i (Φ y) = β i y := fun i y => by
    ext l
    simp [hπ, hΦ, hc]
  set Z : ∀ n, 𝒳 n → B := fun n x => r n (T n x - κ n 0) with hZ
  -- measurable sandwiches of the truncated coordinates, for every level `M`
  have hsand : ∀ (M : ℕ) (j : ι × Fin m), ∃ L U : ∀ n, 𝒳 n → ℝ, (∀ n, Measurable (L n)) ∧
      (∀ n, Measurable (U n)) ∧ (∀ n, Integrable (L n) (P n 0)) ∧
      (∀ n, Integrable (U n) (P n 0)) ∧
      (∀ n x, L n x ≤ clipBCF M (fun _ => c j (Z n x))) ∧
      (∀ n x, clipBCF M (fun _ => c j (Z n x)) ≤ U n x) ∧
      Tendsto (fun n => ∫ x, (U n x - L n x) ∂P n 0) atTop (𝓝 0) := fun M j =>
    exists_measurable_sandwich_of_tendsto_outerExp_sub_innerExp
      (fun n => isBoundedMap_comp (clipBCF M) _)
      (hAM 1 (fun _ => c j) (fun _ => hβ j.1 j.2) (clipBCF M))
  choose L U hLm hUm hLi hUi hLle hUge hgap using hsand
  -- the bad sets
  set A : ℕ → ∀ n, Set (𝒳 n) := fun M n =>
    ⋃ j : ι × Fin m, {x | ((M : ℝ) + 1)⁻¹ < U M j n x - L M j n x} with hA
  have hAm : ∀ M n, MeasurableSet (A M n) := fun M n =>
    MeasurableSet.iUnion fun j => measurableSet_lt measurable_const ((hUm M j n).sub (hLm M j n))
  have hA0 : ∀ M, Tendsto (fun n => P n 0 (A M n)) atTop (𝓝 0) := by
    intro M
    have hj : ∀ j, Tendsto (fun n => P n 0 {x | ((M : ℝ) + 1)⁻¹ < U M j n x - L M j n x})
        atTop (𝓝 0) := fun j =>
      tendsto_measure_lt_of_tendsto_integral (fun n => (hUm M j n).sub (hLm M j n))
        (fun n => (hUi M j n).sub (hLi M j n))
        (fun n x => sub_nonneg.2 ((hLle M j n x).trans (hUge M j n x))) (hgap M j)
        (by positivity)
    have hsum := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
      fun n => measure_iUnion_fintype_le _ _
  obtain ⟨φ, hφ, hφA⟩ := exists_tendsto_atTop_tendsto_diag (fun M n => P n 0 (A M n)) hA0
  set V : ∀ n, 𝒳 n → (ι × Fin m → ℝ) := fun n x j => L (φ n) j n x with hV
  have hVm : ∀ n, Measurable (V n) := fun n => measurable_pi_iff.2 fun j => hLm (φ n) j n
  have hAh : ∀ h, Tendsto (fun n => P n h (A (φ n) n)) atTop (𝓝 0) := fun h =>
    hcont h atTop le_rfl (fun n => A (φ n) n) (fun n => hAm _ n) hφA
  -- closeness off the bad sets
  have hclose : ∀ n x, x ∉ A (φ n) n → ∀ j, |c j (Z n x)| ≤ φ n →
      |c j (Z n x) - V n x j| ≤ ((φ n : ℝ) + 1)⁻¹ := by
    intro n x hx j hj
    have hxj : ¬ (((φ n : ℝ) + 1)⁻¹ < U (φ n) j n x - L (φ n) j n x) := fun h =>
      hx (mem_iUnion.2 ⟨j, h⟩)
    have h1 := hLle (φ n) j n x
    have h2 := hUge (φ n) j n x
    rw [clipBCF_apply_of_abs_le hj] at h1 h2
    rw [abs_of_nonneg (by simp only [hV]; linarith)]
    simp only [hV]
    linarith [not_lt.1 hxj]
  -- the thickened losses
  have hK0 : ∀ i, ∃ R : ℝ, ∀ y ∈ K i, ‖y‖ ≤ R := fun i => (hKc i).isBounded.exists_norm_le
  choose R hR using hK0
  set d : ℕ → H → (ι × Fin m → ℝ) := fun n h => Φ (r n (κ n h - κ n 0)) with hd
  have hdb : ∀ h, ∃ M : ℝ, ∀ᶠ n in atTop, ‖d n h‖ ≤ M := fun h => by
    obtain ⟨M, hM⟩ := hbdd h
    exact ⟨‖Φ‖ * M, hM.mono fun n hn =>
      (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))⟩
  have hinv : Tendsto (fun n => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hφ))
  set W : ℝ≥0∞ := ∑ i, (w i : ℝ≥0∞) with hW
  have hWtop : W ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top
  have hthick : ∀ δ : ℝ, 0 < δ →
      ∫⁻ ω, cylinderLoss w β (fun i => Metric.cthickening δ (K i)) (G ω) ∂μ ≤
        minimaxRisk P κ r T (cylinderLoss w β K) := by
    intro δ hδ
    set K' : ι → Set (Fin m → ℝ) := fun i => Metric.cthickening δ (K i) with hK'
    have key := lintegral_cylinderLoss_le_minimaxRisk_of_measurable_comp_on
      (B := ι × Fin m → ℝ) (E := Fin m → ℝ) hS0 C hCS hCd hAN
      (κ := fun n h => Φ (r n (κ n h))) (κdot := Φ.comp κdot) (r := fun _ => LinearMap.id)
      (fun h hh => ((Φ.continuous.tendsto _).comp (hRP h hh)).congr fun n => by
        simp [map_sub])
      (T := fun n x => V n x + Φ (r n (κ n 0))) w πi (K := K')
      (fun n i => by
        have : (fun x => πi i ((LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
            (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n 0))))) = fun x => πi i (V n x) := by
          funext x
          simp
        rw [this]
        exact (πi i).continuous.measurable.comp (hVm n))
      (G := fun ω => Φ (G ω)) (fun i => by simpa only [hπΦ] using hGm i)
      (fun b => by simpa [ContinuousLinearMap.comp_assoc] using hGlaw (b.comp Φ))
      (fun i => (hKc i).cthickening) (fun i => (hKv i).cthickening δ)
      (fun i y hy => neg_mem_cthickening (hKs i) hy)
    have hlhs : ∀ ω, cylinderLoss w πi K' (Φ (G ω)) = cylinderLoss w β K' (G ω) := fun ω => by
      simp only [cylinderLoss, hπΦ]
    simp only [hlhs] at key
    refine key.trans ?_
    unfold minimaxRisk
    refine iSup_mono fun I => ?_
    set a : ℕ → ℝ≥0∞ := fun n =>
      ⨆ h ∈ I, ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h with ha
    set b : ℕ → ℝ≥0∞ := fun n => ∑ h ∈ I, W * P n h (A (φ n) n) with hb
    have hb0 : Tendsto b atTop (𝓝 0) := by
      have := tendsto_finsetSum I fun h (_ : h ∈ I) =>
        ENNReal.Tendsto.const_mul (hAh h) (Or.inr hWtop)
      simpa using this
    -- the eventual pointwise comparison
    have hev : ∀ᶠ n in atTop, ∀ h ∈ I, ∀ x,
        cylinderLoss w πi K' ((LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
          (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n h)))) ≤
          cylinderLoss w β K (r n (T n x - κ n h)) + (A (φ n) n).indicator (fun _ => W) x := by
      have h1 : ∀ᶠ n in atTop, ((φ n : ℝ) + 1)⁻¹ ≤ δ := hinv.eventually (ge_mem_nhds hδ)
      have h2 : ∀ h ∈ I, ∀ᶠ n in atTop, ∀ i, R i + ‖d n h‖ ≤ φ n := by
        intro h _
        obtain ⟨M, hd1⟩ := hdb h
        have hφ1 : ∀ᶠ n in atTop, (∑ i, |R i|) + M ≤ (φ n : ℝ) :=
          (tendsto_natCast_atTop_atTop.comp hφ).eventually_ge_atTop _
        filter_upwards [hd1, hφ1] with n hn1 hn2 i
        have : R i ≤ ∑ i, |R i| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i))
        linarith
      filter_upwards [h1, (eventually_all_finset I).2 h2] with n hn1 hn2 h hh x
      by_cases hx : x ∈ A (φ n) n
      · rw [indicator_of_mem hx]
        refine le_trans ?_ le_add_self
        refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right zero_le ?_
        exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
      · rw [indicator_of_notMem hx, add_zero]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
        set y : ι × Fin m → ℝ := Φ (Z n x) with hy
        have hE1 : (LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)
            (V n x + Φ (r n (κ n 0)) - Φ (r n (κ n h))) = V n x - d n h := by
          simp only [LinearMap.id_apply, hd, map_sub]
          abel
        have hE2 : β i (r n (T n x - κ n h)) = πi i (y - d n h) := by
          rw [← hπΦ, hy, hd, hZ, ← map_sub, ← map_sub]
          congr 2
          abel_nf
        rw [hE1, hE2]
        by_cases hyK : πi i (y - d n h) ∈ K i
        · have hmem : πi i (V n x - d n h) ∈ K' i := by
            refine Metric.mem_cthickening_of_dist_le _ _ δ _ hyK ?_
            refine (dist_pi_le_iff hδ.le).2 fun l => ?_
            have hcoord : ∀ z : ι × Fin m → ℝ, πi i z l = z (i, l) := fun z => by simp [hπ]
            rw [hcoord, hcoord, Real.dist_eq]
            have hyj : y (i, l) = c (i, l) (Z n x) := by simp [hy, hΦ]
            have hVj : |c (i, l) (Z n x)| ≤ φ n := by
              have hb1 : |y (i, l) - d n h (i, l)| ≤ R i := by
                have := norm_le_pi_norm (πi i (y - d n h)) l
                rw [hcoord, Pi.sub_apply, Real.norm_eq_abs] at this
                exact this.trans (hR i _ hyK)
              have hb2 : |d n h (i, l)| ≤ ‖d n h‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (d n h) (i, l)
              rw [← hyj]
              calc |y (i, l)| = |(y (i, l) - d n h (i, l)) + d n h (i, l)| := by ring_nf
                _ ≤ |y (i, l) - d n h (i, l)| + |d n h (i, l)| := abs_add_le _ _
                _ ≤ R i + ‖d n h‖ := add_le_add hb1 hb2
                _ ≤ φ n := hn2 h hh i
            calc |(V n x - d n h) (i, l) - (y - d n h) (i, l)| =
                  |c (i, l) (Z n x) - V n x (i, l)| := by
                  rw [Pi.sub_apply, Pi.sub_apply, ← hyj, abs_sub_comm]
                  ring_nf
              _ ≤ ((φ n : ℝ) + 1)⁻¹ := hclose n x hx (i, l) hVj
              _ ≤ δ := hn1
          rw [indicator_of_notMem (notMem_compl_iff.2 hmem)]
          exact zero_le
        · rw [indicator_of_mem (show πi i (y - d n h) ∈ (K i)ᶜ from hyK)]
          exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    calc liminf (fun n => ⨆ h ∈ I, ∫⁻ x, cylinderLoss w πi K'
          ((fun _ => (LinearMap.id : (ι × Fin m → ℝ) →ₗ[ℝ] _)) n
            ((fun n x => V n x + Φ (r n (κ n 0))) n x - (fun n h => Φ (r n (κ n h))) n h))
          ∂P n h) atTop ≤ liminf (a + b) atTop := by
          refine liminf_le_liminf (hev.mono fun n hn => ?_)
          refine iSup₂_le fun h hh => ?_
          calc _ ≤ ∫⁻ x, (cylinderLoss w β K (r n (T n x - κ n h)) +
                (A (φ n) n).indicator (fun _ => W) x) ∂P n h := lintegral_mono (hn h hh)
            _ = ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h +
                W * P n h (A (φ n) n) := by
                rw [lintegral_add_right _ (measurable_const.indicator (hAm _ n)),
                  lintegral_indicator_const (hAm _ n)]
            _ ≤ a n + b n := add_le_add
                (le_iSup₂ (f := fun h (_ : h ∈ I) =>
                  ∫⁻ x, cylinderLoss w β K (r n (T n x - κ n h)) ∂P n h) h hh)
                (Finset.single_le_sum (f := fun h => W * P n h (A (φ n) n))
                  (fun _ _ => zero_le) hh)
      _ = liminf a atTop := ENNReal.liminf_add_of_right_tendsto_zero hb0 a
  -- `δ ↓ 0` by Fatou's lemma
  set f : ℕ → Ω' → ℝ≥0∞ := fun k ω =>
    cylinderLoss w β (fun i => Metric.cthickening (1 / ((k : ℝ) + 1)) (K i)) (G ω) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_one.indicator Metric.isClosed_cthickening.measurableSet.compl).comp (hGm i))
  have hpt : ∀ ω, Tendsto (fun k => f k ω) atTop (𝓝 (cylinderLoss w β K (G ω))) := by
    intro ω
    have hi : ∀ i, ∀ᶠ k : ℕ in atTop,
        (K i)ᶜ.indicator (1 : (Fin m → ℝ) → ℝ≥0∞) (β i (G ω)) =
          (Metric.cthickening (1 / ((k : ℝ) + 1)) (K i))ᶜ.indicator 1 (β i (G ω)) := by
      intro i
      by_cases hyK : β i (G ω) ∈ K i
      · refine Eventually.of_forall fun k => ?_
        rw [indicator_of_notMem (notMem_compl_iff.2 hyK),
          indicator_of_notMem (notMem_compl_iff.2 (Metric.self_subset_cthickening _ hyK))]
      · have hcl : β i (G ω) ∉ closure (K i) := by rwa [(hKc i).isClosed.closure_eq]
        rw [Metric.closure_eq_iInter_cthickening] at hcl
        simp only [mem_iInter, not_forall] at hcl
        obtain ⟨δ, hδ, hδK⟩ := hcl
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (ge_mem_nhds hδ)] with k hk
        rw [indicator_of_mem (show β i (G ω) ∈ (K i)ᶜ from hyK),
          indicator_of_mem (show β i (G ω) ∈ (Metric.cthickening (1 / ((k : ℝ) + 1)) (K i))ᶜ
            from fun h => hδK (Metric.cthickening_mono hk _ h))]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.2 hi] with k hk
    simp only [hf, cylinderLoss]
    exact Finset.sum_congr rfl fun i _ => by rw [hk i]
  calc ∫⁻ ω, cylinderLoss w β K (G ω) ∂μ = ∫⁻ ω, liminf (fun k => f k ω) atTop ∂μ :=
        lintegral_congr fun ω => ((hpt ω).liminf_eq).symm
    _ ≤ liminf (fun k => ∫⁻ ω, f k ω ∂μ) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun k =>
        hthick _ (by positivity))

end ConeAsymptotic

section ConeTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  {𝒳 : ℕ → Type*} [∀ n, MeasurableSpace (𝒳 n)]

/-- **Problem 3.12.1, minimax half** (p. 568, with Theorem 3.12.5, p. 563): let the experiments
`(Pₙ,ₕ : h ∈ S)` be indexed by a set `S ∋ 0` of a real inner product space `H` that contains a
convex cone `C` whose linear span is dense in `H`, be asymptotically normal on `S`, and let
`κₙ` be regular on `S` with derivative `κ̇`. Let `G` be a Borel measurable `B`-valued map with
a tight law and `b(G) ~ N(0, ‖b ∘ κ̇‖²)` for `b ∈ B*`, let `rₙ(Tₙ − κₙ(0))` be asymptotically
`B'`-measurable under `Pₙ,₀`, and let `ℓ` be `τ(B')`-subconvex. Then
`E ℓ(G) ≤ sup_I liminf_n sup_{h ∈ I} E_{h*} ℓ(rₙ(Tₙ − κₙ(h)))`, the supremum over finite subsets
`I` of `S`. The risks are lower integrals `∫⁻` (inner expectations `E_{h*}`); since
`E_{h*} ≤ E*_h`, the bound also holds with outer expectations. Nothing is assumed about `Pₙ,ₕ`
or `κₙ(h)` for `h ∉ S`; `H` need not be complete, `B` is any normed space and `B'` need not
separate points. -/
theorem lintegral_le_iSup_liminf_of_convexCone (B' : Submodule ℝ (B →L[ℝ] ℝ))
    {P : ∀ n, H → Measure (𝒳 n)} [∀ n h, IsProbabilityMeasure (P n h)] {S : Set H}
    (hS0 : (0 : H) ∈ S) (C : ConvexCone ℝ H) (hCS : (C : Set H) ⊆ S)
    (hCd : Dense (Submodule.span ℝ (C : Set H) : Set H)) (hAN : AsymptoticallyNormalOn P S)
    {κ : ∀ _ : ℕ, H → B} {κdot : H →L[ℝ] B} {r : ℕ → B →ₗ[ℝ] B}
    (hRP : RegularParameterOn S κ κdot r) {T : ∀ n, 𝒳 n → B}
    (hAM : AsymptoticallyMeasurableFor B' (fun n => P n 0) (fun n x => r n (T n x - κ n 0)))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {G : Ω' → B} (hG : IsKappaGaussian κdot G μ)
    {ℓ : B → ℝ} (hℓ : WeakSubconvex B' ℓ) :
    ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤ ⨆ I : Finset S, liminf (fun n => ⨆ h ∈ I,
      ∫⁻ x, ENNReal.ofReal (ℓ (r n (T n x - κ n h))) ∂P n h) atTop := by
  classical
  -- extend the experiments and the parameters to `H` through `h ↦ h` on `S`, `h ↦ 0` off `S`
  set pr : H → H := fun h => if h ∈ S then h else 0 with hpr
  have hprS : ∀ h, pr h ∈ S := fun h => by
    by_cases hh : h ∈ S
    · simp only [hpr, hh, ↓reduceIte]
    · simp only [hpr, hh, ↓reduceIte]; exact hS0
  have hpr_of : ∀ h ∈ S, pr h = h := fun h hh => by simp only [hpr, hh, ↓reduceIte]
  have hpr0 : pr 0 = 0 := by simp only [hpr, ite_self]
  set P' : ∀ n, H → Measure (𝒳 n) := fun n h => P n (pr h) with hP'
  set κ' : ∀ _ : ℕ, H → B := fun n h => κ n (pr h) with hκ'
  have : ∀ n h, IsProbabilityMeasure (P' n h) := fun n h => by simp only [hP']; infer_instance
  have hAN' : AsymptoticallyNormalOn P' S :=
    hAN.congr hS0 fun n g hg => by simp only [hP', hpr_of g hg]
  have hcont : ∀ h, Contiguous (fun n => P' n h) (fun n => P' n 0) atTop := fun h => by
    simp only [hP', hpr0]
    exact hAN.contiguous (hprS h)
  have hRP' : RegularParameterOn S κ' κdot r := fun h hh => by
    simpa only [hκ', hpr_of h hh, hpr0] using hRP h hh
  have hbdd : ∀ h, ∃ M : ℝ, ∀ᶠ n in atTop, ‖r n (κ' n h - κ' n 0)‖ ≤ M := fun h => by
    have := (hRP (pr h) (hprS h)).norm
    refine ⟨‖κdot (pr h)‖ + 1, ?_⟩
    filter_upwards [this.eventually (ge_mem_nhds (lt_add_one _))] with n hn
    simpa only [hκ', hpr0] using hn
  have hAM' : AsymptoticallyMeasurableFor B' (fun n => P' n 0)
      (fun n x => r n (T n x - κ' n 0)) := by
    simpa only [hP', hκ', hpr0] using hAM
  obtain ⟨Sb, hSb, hGS⟩ := exists_isSeparable_ae_mem_of_isTight hG.1 hG.2.1
  have key : ∫⁻ ω, ENNReal.ofReal (ℓ (G ω)) ∂μ ≤
      minimaxRisk P' κ' r T (fun y => ENNReal.ofReal (ℓ y)) := by
    refine lintegral_le_minimaxRisk_of_cylinder_of_isSeparable B' hG.1 hSb hGS
      (fun ι _ w m β K hβ hKc hKv hKs => ?_) hℓ
    exact lintegral_cylinderLoss_le_minimaxRisk_of_asymptoticallyMeasurableFor_on hS0 C hCS hCd
      hAN' hcont hbdd hRP' hAM' w β hβ hKc hKv hKs
      (fun i => (β i).continuous.measurable.comp hG.1) hG.2.2
  refine key.trans (iSup_le fun I => ?_)
  -- the finite set `{pr h : h ∈ I}` of `S`
  refine le_iSup_of_le ((I.image pr).subtype (· ∈ S)) ?_
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  refine iSup₂_le fun h hh => ?_
  refine le_iSup₂_of_le (⟨pr h, hprS h⟩ : S) ?_ le_rfl
  rw [Finset.mem_subtype]
  exact Finset.mem_image_of_mem pr hh

/-- Non-vacuity of `lintegral_le_iSup_liminf_of_convexCone`: for the half Gaussian shift
(`Pₙ,ₕ = N(h, 1)` for `h ≥ 0`, an unrelated law for `h < 0`), indexed by the half line
`S = [0, ∞)` (the convex cone of nonnegative reals, whose span is `ℝ`), with `κₙ(h) = h`,
`rₙ = id`, `Tₙ(x) = x` and `ℓ = |·|`, the local minimax risk over finite subsets of `[0, ∞)` is
at least `E|N(0, 1)| > 0`. -/
example : 0 < ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ∧
    ∫⁻ ω, ENNReal.ofReal |ω| ∂gaussianReal 0 1 ≤ ⨆ I : Finset (Ici (0 : ℝ)),
      liminf (fun n : ℕ => ⨆ h ∈ I, ∫⁻ x, ENNReal.ofReal
        |(LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x - h)| ∂halfGaussianShift n h) atTop := by
  refine ⟨?_, ?_⟩
  · have hm : Measurable fun ω : ℝ => ENNReal.ofReal |ω| :=
      ENNReal.measurable_ofReal.comp continuous_abs.measurable
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun ω : ℝ => ENNReal.ofReal |ω|) = {0}ᶜ := by
      ext ω
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos,
        mem_compl_iff, mem_singleton_iff]
    rw [hsupp]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
    rw [measure_compl (measurableSet_singleton 0) (by simp), Real.volume_singleton,
      Real.volume_univ] at this
    simp at this
  · have hspan : Dense (Submodule.span ℝ ((ConvexCone.positive ℝ ℝ : ConvexCone ℝ ℝ) : Set ℝ) :
        Set ℝ) := by
      have h1 : (1 : ℝ) ∈ Submodule.span ℝ ((ConvexCone.positive ℝ ℝ : ConvexCone ℝ ℝ) :
          Set ℝ) := Submodule.subset_span (show (0 : ℝ) ≤ 1 from zero_le_one)
      have htop : Submodule.span ℝ ((ConvexCone.positive ℝ ℝ : ConvexCone ℝ ℝ) : Set ℝ) = ⊤ := by
        refine eq_top_iff.2 fun x _ => ?_
        have := Submodule.smul_mem _ x h1
        simpa using this
      rw [htop, Submodule.top_coe]
      exact dense_univ
    exact lintegral_le_iSup_liminf_of_convexCone (B := ℝ) ⊤ (S := Ici 0) (mem_Ici.2 le_rfl)
      (ConvexCone.positive ℝ ℝ) (fun x hx => hx) hspan asymptoticallyNormalOn_halfGaussianShift
      (κ := fun _ h => h) (r := fun _ => LinearMap.id) (T := fun _ x => x) (fun h _ => by simp)
      (asymptoticallyMeasurableFor_of_measurable_comp fun n b _ => by
        simpa using b.continuous.measurable)
      isKappaGaussian_id_gaussianReal (weakSubconvex_top_iff_subconvex.2 subconvex_abs)

end ConeTheorem

end EmpiricalProcess
