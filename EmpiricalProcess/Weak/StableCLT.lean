/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.StableArbitraryMaps
import EmpiricalProcess.Weak.FiniteDimCLT
import Mathlib.Probability.HasLawExists

/-!
# The stable central limit theorem: Example 1.15.8

van der Vaart and Wellner (2023), Example 1.15.8 (pp. 118–119): for i.i.d. real random variables
`X₀, X₁, …` with mean zero and finite second moment, `n^{−1/2} ∑_{i<n} Xᵢ` converges stably
relative to `𝒜₀ = σ(X₀, X₁, …)`, with the product limit `N(0, σ²) × P` (mixing convergence).

## The book's proof

For a set `A` in the algebra `⋃ₘ σ(X₀, …, X_{m−1})`, the tail sum `n^{−1/2} ∑_{m ≤ i < n} Xᵢ` is
independent of `1_A` and differs from the full normalized sum by `n^{−1/2} ∑_{i<m} Xᵢ → 0`, so
`E f(Sₙ) 1_A → E f(N) P(A)` by the central limit theorem and Slutsky's lemma. This is statement
(iii) of Theorem 1.15.5 for the π-system `⋃ₘ σ(X₀, …, X_{m−1})`, which generates `𝒜₀`.

Theorem 1.15.5, (iii) ⇒ (i), gives a stable limit `L`. To identify it with `N(0, σ²) × P` the
book's proof of that theorem notes that the limit is determined by its values on the generator;
here this is `ext_of_integral_mul_indicator`: two finite measures on `(D × Ω, ℬ ⊗ 𝒜₀)` agree if
`∫ f(x) 1_A(ω)` agree for all `f ∈ C_b(D)` and all `A` in a π-system generating `𝒜₀` that
contains `Ω`.

## Main declarations

* `closedApprox F k`: the bounded continuous function `x ↦ max(0, 1 − (k + 1) d(x, F))`, which
  decreases to `1_F` for closed nonempty `F`.
* `ext_of_integral_mul_indicator`: the uniqueness statement above.
* `cltSum μ X n`: the normalized sum `n^{−1/2} (∑_{i<n} Xᵢ − n E X₀)`.
* `stableConv_cltSum`: **Example 1.15.8**.

## Deviations

* The variables need not be centered: the sums are centered at `n E X₀`, and the limit is
  `N(0, σ²) × P|_{𝒜₀}` with `σ² = Var X₀` (the book's `N(0, 1)` presumes `σ² = 1`).
* The variables are indexed from `0`, so `𝒜₀ = ⨆ᵢ σ(Xᵢ)` and the generator is
  `⋃ₘ σ(X₀, …, X_{m−1})`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory Metric
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Uniqueness of a measure on `D × Ω` from integrals on a generator -/

section Ext

variable {Ω D : Type*} [PseudoMetricSpace D]

/-- The bounded continuous function `x ↦ max(0, 1 − (k + 1) d(x, F))`, with values in `[0, 1]`,
equal to `1` on `F`. -/
noncomputable def closedApprox (F : Set D) (k : ℕ) : D →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (1 - (k + 1) * infDist x F),
      continuous_const.max (continuous_const.sub (continuous_const.mul
        (continuous_infDist_pt F)))⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hx : 0 ≤ ((k : ℝ) + 1) * infDist x F := mul_nonneg (by positivity) infDist_nonneg
      have hy : 0 ≤ ((k : ℝ) + 1) * infDist y F := mul_nonneg (by positivity) infDist_nonneg
      have h1 := le_max_left (0 : ℝ) (1 - (k + 1) * infDist x F)
      have h2 := le_max_left (0 : ℝ) (1 - (k + 1) * infDist y F)
      have h3 : max 0 (1 - ((k : ℝ) + 1) * infDist x F) ≤ 1 :=
        max_le zero_le_one (by linarith)
      have h4 : max 0 (1 - ((k : ℝ) + 1) * infDist y F) ≤ 1 :=
        max_le zero_le_one (by linarith)
      rw [abs_le]; constructor <;> linarith

theorem closedApprox_apply (F : Set D) (k : ℕ) (x : D) :
    closedApprox F k x = max 0 (1 - (k + 1) * infDist x F) := rfl

theorem abs_closedApprox_le_one (F : Set D) (k : ℕ) (x : D) : |closedApprox F k x| ≤ 1 := by
  rw [closedApprox_apply, abs_of_nonneg (le_max_left _ _)]
  have : 0 ≤ ((k : ℝ) + 1) * infDist x F := mul_nonneg (by positivity) infDist_nonneg
  exact max_le zero_le_one (by linarith)

/-- `closedApprox F k → 1_F` pointwise for a closed nonempty `F`. -/
theorem tendsto_closedApprox {F : Set D} (hF : IsClosed F) (hne : F.Nonempty) (x : D) :
    Tendsto (fun k => closedApprox F k x) atTop (𝓝 (F.indicator 1 x)) := by
  by_cases hx : x ∈ F
  · simp only [closedApprox_apply, infDist_zero_of_mem hx, mul_zero, sub_zero,
      indicator_of_mem hx, Pi.one_apply, max_eq_right zero_le_one]
    exact tendsto_const_nhds
  · have hd : 0 < infDist x F := (hF.notMem_iff_infDist_pos hne).1 hx
    rw [indicator_of_notMem hx]
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / infDist x F)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [closedApprox_apply]
    refine (max_eq_left ?_).symm
    have : 1 / infDist x F < (k : ℝ) + 1 := hk₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
    rw [div_lt_iff₀ hd] at this
    linarith

variable [MeasurableSpace D] [BorelSpace D] {m₀ : MeasurableSpace Ω}

/-- **A measure on `D × Ω` is determined by integrals over a generator** (the uniqueness step in
the proof of Theorem 1.15.5, (iii) ⇒ (i), p. 117): let `𝒢` be a π-system with `Ω ∈ 𝒢` that
generates `m₀`. Two finite measures `L, L'` on `(D × Ω, ℬ ⊗ m₀)` with
`∫ f(x) 1_A(ω) dL = ∫ f(x) 1_A(ω) dL'` for every `f ∈ C_b(D)` and every `A ∈ 𝒢` are equal.
The rectangles `F × A` with `F` closed and `A ∈ 𝒢` form a generating π-system, and
`L(F × A) = lim ∫ fₖ(x) 1_A(ω) dL` for `fₖ = closedApprox F k`. -/
theorem ext_of_integral_mul_indicator {𝒢 : Set (Set Ω)} (hgen : m₀ = MeasurableSpace.generateFrom 𝒢)
    (hpi : IsPiSystem 𝒢) (huniv : univ ∈ 𝒢)
    {L L' : Measure[@Prod.instMeasurableSpace D Ω _ m₀] (D × Ω)} [IsFiniteMeasure L]
    [IsFiniteMeasure L']
    (h : ∀ (f : D →ᵇ ℝ), ∀ A ∈ 𝒢,
      ∫ p, f p.1 * A.indicator 1 p.2 ∂L = ∫ p, f p.1 * A.indicator 1 p.2 ∂L') :
    L = L' := by
  let _ : MeasurableSpace Ω := m₀
  set C : Set (Set (D × Ω)) := image2 (· ×ˢ ·) {F : Set D | IsClosed F} 𝒢 with hCdef
  have hspanF : IsCountablySpanning {F : Set D | IsClosed F} :=
    ⟨fun _ => univ, fun _ => isClosed_univ, iUnion_const _⟩
  have hspanG : IsCountablySpanning 𝒢 := ⟨fun _ => univ, fun _ => huniv, iUnion_const _⟩
  have hD : ‹MeasurableSpace D› = MeasurableSpace.generateFrom {F : Set D | IsClosed F} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  have hgenC : (inferInstance : MeasurableSpace (D × Ω)) = MeasurableSpace.generateFrom C := by
    rw [hCdef, ← generateFrom_prod_eq hspanF hspanG, ← hD, ← hgen]
  have hpiC : IsPiSystem C := isPiSystem_isClosed.prod hpi
  -- the values on closed rectangles
  have hrect : ∀ F : Set D, IsClosed F → ∀ A ∈ 𝒢, L (F ×ˢ A) = L' (F ×ˢ A) := by
    intro F hF A hA
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    have hAm : MeasurableSet[m₀] A := by
      rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hA
    have hFA : MeasurableSet (F ×ˢ A) := hF.measurableSet.prod hAm
    have hlim : ∀ (ρ : Measure (D × Ω)) [IsFiniteMeasure ρ],
        Tendsto (fun k => ∫ p, closedApprox F k p.1 * A.indicator 1 p.2 ∂ρ) atTop
          (𝓝 (ρ.real (F ×ˢ A))) := by
      intro ρ _
      rw [← integral_indicator_one hFA]
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (((closedApprox F k).continuous.measurable.comp measurable_fst).mul
          ((measurable_one.indicator hAm).comp measurable_snd)).aestronglyMeasurable)
        (integrable_const 1) (fun k => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 := abs_closedApprox_le_one F k p.1
        have h2 : |A.indicator (1 : Ω → ℝ) p.2| ≤ 1 := by
          by_cases hp : p.2 ∈ A <;> simp [hp]
        calc |closedApprox F k p.1| * |A.indicator (1 : Ω → ℝ) p.2| ≤ 1 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · have := (tendsto_closedApprox hF hne p.1).mul_const (A.indicator (1 : Ω → ℝ) p.2)
        rwa [← Set.indicator_prod_one] at this
    have e := tendsto_nhds_unique ((hlim L).congr fun k => h _ A hA) (hlim L')
    rw [measureReal_def, measureReal_def] at e
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e
  refine ext_of_generate_finite C hgenC hpiC ?_ ?_
  · rintro _ ⟨F, hF, A, hA, rfl⟩
    exact hrect F hF A hA
  · rw [← univ_prod_univ]
    exact hrect univ isClosed_univ univ huniv

end Ext

/-! ### Example 1.15.8 -/

section CLT

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ}

/-- The normalized sum `n^{−1/2} (∑_{i<n} Xᵢ − n E X₀)`. -/
noncomputable def cltSum (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * μ[X 0])

omit [IsProbabilityMeasure μ] in
theorem measurable_cltSum (hX : ∀ k, Measurable (X k)) (n : ℕ) : Measurable (cltSum μ X n) :=
  ((Finset.measurable_fun_sum _ fun k _ => hX k).sub_const _).const_mul _

/-- The σ-field `σ(X₀, X₁, …)` generated by a sequence of real maps. -/
@[instance_reducible] def seqSigma (X : ℕ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ k, MeasurableSpace.comap (X k) inferInstance

omit [IsProbabilityMeasure μ] in
theorem seqSigma_le (hX : ∀ k, Measurable (X k)) : seqSigma X ≤ mΩ :=
  iSup_le fun k => (hX k).comap_le

/-- **Example 1.15.8** (the stable central limit theorem, pp. 118–119): let `X₀, X₁, …` be
i.i.d. real random variables with finite second moment and `𝒜₀ = ⨆ᵢ σ(Xᵢ)`. Then the normalized
sums `n^{−1/2} (∑_{i<n} Xᵢ − n E X₀)` converge `𝒜₀`-stably to the product measure
`N(0, Var X₀) × P|_{𝒜₀}` on `ℝ × Ω` (mixing convergence). The book states the centered case with
limit `N(0, 1)`. -/
theorem stableConv_cltSum (hX : ∀ k, Measurable (X k)) (h2 : MemLp (X 0) 2 μ)
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    StableConv μ (seqSigma X) (cltSum μ X) atTop
      (@Measure.prod ℝ Ω _ (seqSigma X) (gaussianReal 0 Var[X 0; μ].toNNReal)
        (μ.trim (seqSigma_le hX))) := by
  have hm : seqSigma X ≤ mΩ := seqSigma_le hX
  set N : Measure ℝ := gaussianReal 0 Var[X 0; μ].toNNReal
  -- the σ-fields `σ(X₀, …, X_{m−1})` and their union `𝒢`
  set F : ℕ → MeasurableSpace Ω := fun m => ⨆ k ∈ Iio m, MeasurableSpace.comap (X k) inferInstance
  set 𝒢 : Set (Set Ω) := {A | ∃ m, MeasurableSet[F m] A}
  have hFmono : Monotone F := fun a b hab =>
    iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k ∈ Iio b) =>
      MeasurableSpace.comap (X k) inferInstance) k (lt_of_lt_of_le hk hab) le_rfl
  have hFle : ∀ m, F m ≤ seqSigma X := fun m =>
    iSup₂_le fun k _ => le_iSup (fun k => MeasurableSpace.comap (X k) inferInstance) k
  have hgen : seqSigma X = MeasurableSpace.generateFrom 𝒢 := by
    refine le_antisymm (iSup_le fun j => ?_)
      (MeasurableSpace.generateFrom_le fun A ⟨m, hA⟩ => hFle m A hA)
    have hle : MeasurableSpace.comap (X j) inferInstance ≤ F (j + 1) :=
      le_iSup₂_of_le (f := fun k (_ : k ∈ Iio (j + 1)) =>
        MeasurableSpace.comap (X k) inferInstance) j (by simp) le_rfl
    intro s hs
    exact MeasurableSpace.measurableSet_generateFrom ⟨j + 1, hle s hs⟩
  have hpi : IsPiSystem 𝒢 := fun A ⟨a, hA⟩ B ⟨b, hB⟩ _ =>
    ⟨max a b, (hFmono (le_max_left a b) A hA).inter (hFmono (le_max_right a b) B hB)⟩
  have huniv : univ ∈ 𝒢 := ⟨0, MeasurableSet.univ⟩
  -- the central limit theorem
  have hSm := measurable_cltSum (μ := μ) hX
  have hW : WeakConv (fun _ : ℕ => μ) (cltSum μ X) atTop N := by
    have := (weakConv_iff_tendstoInDistribution (μ := fun _ : ℕ => μ) hSm measurable_id
      (μ' := N)).2 (tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id h2 hind hident)
    rwa [Measure.map_id] at this
  have hiIndep := (iIndepFun_iff_iIndep (fun _ => inferInstance) X μ).1 hind
  -- statement (iii): convergence of `E f(Sₙ) 1_A` on the generator
  have hlimA : ∀ (f : ℝ →ᵇ ℝ), ∀ A ∈ 𝒢, Tendsto
      (fun n => outerExp μ fun ω => f (cltSum μ X n ω) * A.indicator 1 ω) atTop
      (𝓝 ((∫ x, f x ∂N) * μ.real A)) := by
    rintro f A ⟨m, hA⟩
    set T : ℕ → Ω → ℝ := fun n ω => (√n)⁻¹ * ∑ k ∈ Finset.Ico m n, (X k ω - μ[X 0])
    have hdiff : ∀ n, m ≤ n → ∀ ω,
        cltSum μ X n ω - T n ω = (√n)⁻¹ * ∑ k ∈ Finset.range m, (X k ω - μ[X 0]) := by
      intro n hn ω
      simp only [cltSum, T, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        Nat.card_Ico, nsmul_eq_mul]
      rw [← Finset.sum_range_add_sum_Ico _ hn, Nat.cast_sub hn]
      ring
    have hTm : ∀ n, Measurable (T n) := fun n =>
      (Finset.measurable_fun_sum _ fun k _ => (hX k).sub_const _).const_mul _
    have hdist : DistTendstoOuterProb (fun _ : ℕ => μ) (cltSum μ X) T atTop := by
      have hmeas : TendstoInMeasure μ (fun n ω => cltSum μ X n ω - T n ω) atTop fun _ => 0 := by
        refine tendstoInMeasure_of_tendsto_ae
          (fun n => ((hSm n).sub (hTm n)).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
        have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have := hinv.mul_const (∑ k ∈ Finset.range m, (X k ω - μ[X 0]))
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop m] with n hn
        exact (hdiff n hn ω).symm
      intro ε hε
      have h1 := (tendstoInMeasure_iff_dist.1 hmeas) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
        fun n => measure_mono fun ω hω => ?_
      simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      exact hω.le
    have hWT : WeakConv (fun _ : ℕ => μ) T atTop N := hW.of_distTendstoOuterProb hdist
    -- independence of `T n` and `1_A`
    have hAF : MeasurableSet[F m] A := hA
    have hAm : MeasurableSet A := hFle m A hA |> fun h => hm A h
    have hind' : ∀ n, ∫ ω, f (T n ω) * A.indicator 1 ω ∂μ =
        (∫ ω, f (T n ω) ∂μ) * μ.real A := by
      intro n
      set Mhi : ℕ → MeasurableSpace Ω :=
        fun m => ⨆ k ∈ Ici m, MeasurableSpace.comap (X k) inferInstance
      have hI : Indep (Mhi m) (F m) μ :=
        (indep_iSup_of_disjoint (m := fun k => MeasurableSpace.comap (X k) inferInstance)
          (fun k => (hX k).comap_le) hiIndep (Iio_disjoint_Ici le_rfl)).symm
      have hTmeas : Measurable[Mhi m] (T n) := by
        refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k hk => ?_) _
        refine Measurable.sub_const ?_ _
        exact (comap_measurable (X k)).mono (le_iSup₂ (f := fun k (_ : k ∈ Ici m) =>
          MeasurableSpace.comap (X k) inferInstance) k (Finset.mem_Ico.1 hk).1) le_rfl
      have hfT : Measurable[Mhi m] fun ω => f (T n ω) := f.continuous.measurable.comp hTmeas
      have hIA : Measurable[F m] (A.indicator (1 : Ω → ℝ)) := by
        let _ : MeasurableSpace Ω := F m
        exact measurable_one.indicator hAF
      have hIF : IndepFun (fun ω => f (T n ω)) (A.indicator (1 : Ω → ℝ)) μ := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hfT.comap_le)
          hIA.comap_le
      rw [hIF.integral_fun_mul_eq_mul_integral
        (f.continuous.measurable.comp (hTm n)).aestronglyMeasurable
        (measurable_one.indicator hAm).aestronglyMeasurable, integral_indicator_one hAm]
    have hb : IsBoundedMap (A.indicator (1 : Ω → ℝ)) := ⟨1, fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω]⟩
    have hTlim : Tendsto (fun n => outerExp μ fun ω => f (T n ω) * A.indicator 1 ω) atTop
        (𝓝 ((∫ x, f x ∂N) * μ.real A)) := by
      have := (hWT f).mul_const (μ.real A)
      refine this.congr fun n => ?_
      rw [outerExp_eq_integral ((isBoundedMap_comp f (T n)).mul hb)
          ((f.continuous.measurable.comp (hTm n)).mul (measurable_one.indicator hAm)), hind' n,
        outerExp_eq_integral (isBoundedMap_comp f (T n)) (f.continuous.measurable.comp (hTm n))]
    exact hTlim.congr_dist (tendsto_dist_outerExp_mul
      (tendsto_outerExp_abs_sub_of_distTendstoOuterProb hW hdist f) hb)
  -- the stable limit and its identification
  obtain ⟨L, hLp, -, hS⟩ := exists_stableConv_of_asymptoticallyTight hm hSm
    hW.asymptoticallyTight_of_polishSpace hgen hpi huniv fun f A hA => ⟨_, hlimA f A hA⟩
  have hLeq : L = @Measure.prod ℝ Ω _ (seqSigma X) N (μ.trim hm) := by
    refine ext_of_integral_mul_indicator hgen hpi huniv fun f A hA => ?_
    have hAm₀ : MeasurableSet[seqSigma X] A := by
      rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hA
    have hZ : Measurable[seqSigma X] (A.indicator (1 : Ω → ℝ)) := by
      let _ : MeasurableSpace Ω := seqSigma X
      exact measurable_one.indicator hAm₀
    have hb : IsBoundedMap (A.indicator (1 : Ω → ℝ)) := ⟨1, fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω]⟩
    rw [tendsto_nhds_unique (hS f _ hZ hb) (hlimA f A hA)]
    let _ : MeasurableSpace Ω := seqSigma X
    rw [integral_prod_mul (fun x => f x) (A.indicator (1 : Ω → ℝ)), integral_indicator_one hAm₀,
      measureReal_def, measureReal_def, trim_measurableSet_eq hm hAm₀]
  rw [hLeq] at hS
  exact hS

end CLT

/-- Non-vacuity of `stableConv_cltSum`: an i.i.d. sequence of standard Gaussian variables
satisfies all hypotheses, with `Var X₀ = 1`, so the stable limit is `N(0, 1) × P|_{𝒜₀}`. -/
example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℕ → Ω → ℝ), (∀ k, Measurable (X k)) ∧ MemLp (X 0) 2 P ∧ iIndepFun X P ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧ Var[X 0; P] = 1 := by
  obtain ⟨Ω, mΩ, P, X, hX, hlaw, hind, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  refine ⟨Ω, mΩ, P, hP, X, hX, (hlaw 0).memLp (memLp_id_gaussianReal' 2 (by simp)), hind,
    fun k => ⟨(hX k).aemeasurable, (hX 0).aemeasurable, (hlaw k).map_eq.trans (hlaw 0).map_eq.symm⟩,
    ?_⟩
  rw [(hlaw 0).variance_eq, variance_id_gaussianReal]
  simp

end EmpiricalProcess
