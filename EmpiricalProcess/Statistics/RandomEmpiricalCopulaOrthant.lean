/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomEmpiricalCopula
import EmpiricalProcess.Statistics.CopulaMapPi
import EmpiricalProcess.Statistics.CopulaSklar
import EmpiricalProcess.Statistics.KendallProcessGaussian
import EmpiricalProcess.Donsker.VCDonsker
import EmpiricalProcess.Donsker.VCHullDonsker
import EmpiricalProcess.Donsker.Unions
import EmpiricalProcess.Donsker.WeakEnvelopeDonsker

/-!
# The copula process indexed by orthants

van der Vaart and Wellner (2023), §3.13.4.3 and Problem 3.13.2 (p. 583). Let `X₁, X₂, …` be
i.i.d. on `ℝ^ι` (`ι` finite, `d = #ι`) with law `P`, marginal distribution functions
`η₀ = (η₀₁, …, η₀d)` (`margCdf P`) and marginal empirical distribution functions `η̂ₙ`
(`margEmpCdf`). The empirical copula `Ĉₙ(θ) = n⁻¹ ∑ₖ 1{η̂ₙ(Xₖ) ≤ θ}` estimates
`C₀(θ) = P(η₀(X) ≤ θ)`, `θ ∈ [0, 1]^ι`. If `C₀` is continuously differentiable on `[0, 1]^ι`,
then `√n(Ĉₙ − C₀)` converges in `ℓ^∞([0, 1]^ι)` to the Gaussian process `(𝔾_P(f_θ ∘ η₀))_θ`,
`f_θ(u) = 1{u ≤ θ} − ∑ⱼ ∂ⱼC₀(θ) 1{uⱼ ≤ θⱼ}` (`orthantCopulaInfluence`).

## Main results

* `tendsto_measure_sup_copulaOrthant_sub_empProc`: **asymptotic linearity**,
  `sup_{θ ∈ [0,1]^ι} |√n(Ĉₙ(θ) − C₀(θ)) − 𝔾ₙ(f_θ ∘ η₀)| → 0` in outer probability, for an i.i.d.
  sequence on any probability space.
* `exists_weakConv_copulaOrthant_gaussian`: **weak convergence** of the copula process, on the
  canonical i.i.d. sample, to a tight Borel law `ν` on `ℓ^∞([0, 1]^ι)` under which the coordinate
  process is centered Gaussian with covariance `cov_P(f_s ∘ η₀, f_t ∘ η₀)`; `ν` is a Gaussian
  measure and the only tight law with these marginals.
* `exists_weakConv_copulaOrthant_gaussian_unifSquare`: **non-vacuity** for the uniform law on
  `[0, 1]²` (independence copula `C₀(θ) = θ₀θ₁`), with a limit whose variance at `(1/2, 1/2)` is
  not zero (`covariance_indepCopula_ne_zero`).

Supporting results: `tendsto_measure_sup_copulaOrthant_sub_empProc_of_uniform` (the expansion on
the copula scale, for uniform marginals); `continuous_marginal_of_continuousOn` (continuity of
`C₀` on the cube forces continuous marginals); `isDonsker_extOrthantClass`,
`isDonsker_extOrthantCompClass`, `isDonsker_copulaOrthantInfluenceClass` (Donsker classes for
every law); `exists_eventually_measure_exists_lt_abs_empProc_le` (the supremum of `|𝔾ₙ|` over an
asymptotically equicontinuous, totally bounded class is bounded in probability);
`abs_copulaOrthant_remainder_le` (the deterministic expansion at a sample).

## Method

The proof is direct; it does not go through Lemmas 3.13.17 and 3.13.18. On the copula scale
(uniform marginals, sample in `(0, 1]^ι` without ties in any coordinate),
`1{η̂ₙ(Yₖ) ≤ θ} = 1{Yₖ ≤ cₙ(θ)}` for the threshold `cₙ(θ)` of `copulaThreshold`, and
`|η̂ₙⱼ(cₙⱼ(θ)) − θⱼ| ≤ 1/n`. Hence `√n(Ĉₙ(θ) − C₀(θ)) − 𝔾ₙ f_θ` is bounded by
`|𝔾ₙ(1{· ≤ cₙ} − 1{· ≤ θ})| + √n |C₀(cₙ) − C₀(θ) − DC(θ)(cₙ − θ)|
+ ∑ⱼ |∂ⱼC₀(θ)| (|𝔾ₙ(1{uⱼ ≤ θⱼ} − 1{uⱼ ≤ cₙⱼ})| + n^{-1/2})`. The empirical-process terms are
controlled by the asymptotic `L₂`-equicontinuity of the VC class of orthant indicators with
thresholds in `ℝ ∪ {∞}` (`extOrthantClass`, containing the half-spaces `{uⱼ ≤ t}`), together
with `√n‖cₙ − θ‖ = O_P(1)` uniformly in `θ`; the drift by a first-order expansion of `C₀`,
uniform on the compact cube. The original scale reduces to the copula scale through
`Y = η₀(X)`: its coordinates are uniform (probability integral transform), the pseudo-observations
computed from `X` and from `Y` coincide off ties of `Y` (a null event), and
`𝔾ₙ^P(f ∘ η₀)(X) = 𝔾ₙ^Q f(Y)` with `Q = P ∘ η₀⁻¹`.

## Reading of the problem and deviations from the book

* **Misprint.** The book's `f_θ(u) = 1_{u ≤ θ} − ∇C₀(θ)ᵗ(1_{u₁ ≤ s₁}, …, 1_{u_d ≤ s_d})` has
  `sⱼ` where `θⱼ` is meant; `orthantCopulaInfluence` uses `θⱼ`.
* **The limit.** `f_θ` is a function on `[0, 1]^d`, while the book writes the limit as
  `𝔾_{η₀} f_θ`. It is read here as `𝔾_P(f_θ ∘ η₀)`, the `P`-Brownian bridge at `f_θ ∘ η₀`; since
  `η₀(X)` has law `Q = P ∘ η₀⁻¹`, this has the law of `𝔾_Q f_θ`, the `C₀`-Brownian bridge at
  `f_θ` of Corollary 3.13.21. The limit is given by its covariance kernel
  `cov_P(f_s ∘ η₀, f_t ∘ η₀)`, which determines a tight law on `ℓ^∞([0, 1]^ι)`.
* **`C₀`.** `C₀` is the distribution function `θ ↦ P(η₀(X) ≤ θ)` of `η₀(X)` on the cube. Under
  continuous marginals this is the copula function `C(u) = P(X ≤ η₀⁻¹(u))` of §3.13.4.3; that
  identity is standard and not formalized. "Continuously differentiable on `[0, 1]^d`" is read
  as differentiable within the cube at each of its points, with derivative `DC` continuous on
  the cube. Continuity of the marginals is not assumed: it follows from the continuity of `C₀`
  (`continuous_marginal_of_continuousOn`).
* **Measurability.** No measurability hypothesis is needed: the classes are pointwise separable.
  Probabilities of non-measurable events are outer probabilities (`μ s` for arbitrary `s`).
* **Sample space.** The expansion holds for any i.i.d. sequence on any probability space; the
  weak convergence is stated for the canonical i.i.d. sample on `((ℝ^ι)^∞, P^∞)`, as is the
  library's Donsker predicate. Weak convergence is in the sense of Hoffmann-Jørgensen
  (`WeakConv`).

## Not formalized

The identity between `P(η₀(X) ≤ u)` and the book's copula function `P(X ≤ η₀⁻¹(u))` under
continuous marginals; weak convergence for samples on other probability spaces.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal

/-! ### Lower orthants with thresholds in `ℝ ∪ {∞}` -/

section ExtOrthant

variable {ι : Type*}

/-- The lower orthant `{u ∈ ℝ^ι : u ≤ s}` with thresholds `s ∈ (ℝ ∪ {∞})^ι`. It contains the
closed lower orthants (`extOrthant_coe`) and the half-spaces `{u : uⱼ ≤ t}`
(`extOrthant_update_top`). -/
def extOrthant (s : ι → WithTop ℝ) : Set (ι → ℝ) := {u | ∀ j, (u j : WithTop ℝ) ≤ s j}

/-- The indicators of the orthants `extOrthant s`, `s ∈ (ℝ ∪ {∞})^ι`. -/
noncomputable def extOrthantClass (ι : Type*) : Set ((ι → ℝ) → ℝ) :=
  range fun s : ι → WithTop ℝ => (extOrthant s).indicator 1

theorem extOrthant_coe (θ : ι → ℝ) : extOrthant (fun j => (θ j : WithTop ℝ)) = Iic θ := by
  ext u
  simp [extOrthant, Pi.le_def]

theorem extOrthant_update_top [DecidableEq ι] (j : ι) (t : ℝ) :
    extOrthant (update (fun _ => (⊤ : WithTop ℝ)) j (t : WithTop ℝ)) = {u | u j ≤ t} := by
  ext u
  simp only [extOrthant, mem_ofPred_eq]
  constructor
  · intro h
    simpa using h j
  · intro h k
    by_cases hk : k = j
    · subst hk
      simpa using h
    · simp [hk]

private theorem measurableSet_coe_le_withTop (a : WithTop ℝ) :
    MeasurableSet {t : ℝ | (t : WithTop ℝ) ≤ a} := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe r =>
    simp only [WithTop.coe_le_coe]
    exact measurableSet_Iic

theorem measurableSet_extOrthant [Countable ι] (s : ι → WithTop ℝ) :
    MeasurableSet (extOrthant s) := by
  have : extOrthant s = ⋂ j, (fun u : ι → ℝ => u j) ⁻¹' {t : ℝ | (t : WithTop ℝ) ≤ s j} := by
    ext u
    simp [extOrthant]
  rw [this]
  exact MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_coe_le_withTop _)

private theorem abs_indicator_one_le_one' {α : Type*} (s : Set α) (u : α) :
    |s.indicator (1 : α → ℝ) u| ≤ 1 := by
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]; simp
  · rw [indicator_of_notMem hu]; simp

theorem measurable_and_abs_le_one_of_mem_extOrthantClass [Countable ι] {f : (ι → ℝ) → ℝ}
    (hf : f ∈ extOrthantClass ι) : Measurable f ∧ ∀ u, |f u| ≤ 1 := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨measurable_one.indicator (measurableSet_extOrthant s),
    fun u => abs_indicator_one_le_one' _ u⟩

variable [Fintype ι]

/-- The orthants `extOrthant s` form a VC-class: they are the preimages of the lower orthants of
`(ℝ ∪ {∞})^ι` under the coordinatewise embedding. -/
theorem isVCClass_range_extOrthant :
    IsVCClass (range (extOrthant : (ι → WithTop ℝ) → Set (ι → ℝ))) := by
  have hvc : IsVCClass (range (lowerOrthant : (ι → WithTop ℝ) → Set (ι → WithTop ℝ))) :=
    ⟨Fintype.card ι, fun s hs => card_le_of_shatters_lowerOrthant hs⟩
  have h := hvc.preimage (fun (u : ι → ℝ) j => (u j : WithTop ℝ))
  convert h using 1
  ext A
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨lowerOrthant s, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩

/-- The indicators of the orthants `extOrthant s` form a VC-subgraph class. -/
theorem isVCSubgraph_extOrthantClass : IsVCSubgraph (extOrthantClass ι) :=
  (isVCSubgraph_indicatorClass isVCClass_range_extOrthant).mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨extOrthant s, ⟨s, rfl⟩, rfl⟩)

/-- The countable subclass with thresholds in `(ℚ ∪ {∞})^ι`. -/
noncomputable def extOrthantRatClass (ι : Type*) : Set ((ι → ℝ) → ℝ) :=
  range fun q : ι → WithTop ℚ =>
    (extOrthant fun j => (q j).map (fun r : ℚ => (r : ℝ))).indicator 1

private theorem exists_seq_withTop_rat (a : WithTop ℝ) : ∃ q : ℕ → WithTop ℚ,
    ∀ t : ℝ, ∀ᶠ m in atTop,
      ((t : WithTop ℝ) ≤ (q m).map (fun r : ℚ => (r : ℝ)) ↔ (t : WithTop ℝ) ≤ a) := by
  induction a using WithTop.recTopCoe with
  | top => exact ⟨fun _ => ⊤, fun t => Eventually.of_forall fun m => by simp⟩
  | coe r =>
    obtain ⟨q, hq, hlim⟩ := exists_seq_rat_gt_tendsto r
    refine ⟨fun m => ((q m : ℚ) : WithTop ℚ), fun t => ?_⟩
    by_cases ht : t ≤ r
    · exact Eventually.of_forall fun m => by
        simp only [WithTop.map_coe, WithTop.coe_le_coe]
        exact ⟨fun _ => ht, fun _ => ht.trans (hq m).le⟩
    · filter_upwards [hlim.eventually (gt_mem_nhds (not_le.1 ht))] with m hm
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact ⟨fun h => absurd (h.trans_lt hm) (lt_irrefl _), fun h => absurd h ht⟩

/-- Every orthant indicator is the pointwise limit of indicators with rational thresholds,
which are eventually equal to it at every point. -/
private theorem exists_seq_extOrthantRat_tendsto (s : ι → WithTop ℝ) :
    ∃ g : ℕ → (ι → ℝ) → ℝ, (∀ m, g m ∈ extOrthantRatClass ι) ∧
      ∀ u, Tendsto (fun m => g m u) atTop (𝓝 ((extOrthant s).indicator 1 u)) := by
  choose q hq using fun j => exists_seq_withTop_rat (s j)
  refine ⟨fun m => (extOrthant fun j => (q j m).map (fun r : ℚ => (r : ℝ))).indicator 1,
    fun m => ⟨fun j => q j m, rfl⟩, fun u => tendsto_const_nhds.congr' ?_⟩
  have hall : ∀ᶠ m in atTop, ∀ j,
      ((u j : WithTop ℝ) ≤ (q j m).map (fun r : ℚ => (r : ℝ)) ↔ (u j : WithTop ℝ) ≤ s j) :=
    eventually_all.2 fun j => hq j (u j)
  filter_upwards [hall] with m hm
  have hmem : u ∈ extOrthant (fun j => (q j m).map (fun r : ℚ => (r : ℝ))) ↔
      u ∈ extOrthant s := forall_congr' hm
  by_cases hu : u ∈ extOrthant s
  · rw [indicator_of_mem hu, indicator_of_mem (hmem.2 hu)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hmem.1 h))]

/-- The orthant indicators are pointwise separable (with empty null sets) by the rational
thresholds. -/
theorem isPointwiseSeparable_extOrthantClass (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q] :
    IsPointwiseSeparable Q (extOrthantClass ι) (extOrthantRatClass ι) := by
  refine isPointwiseSeparable_of_forall ?_ (countable_range _) ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  rintro f ⟨s, rfl⟩
  obtain ⟨g, hg, hpt⟩ := exists_seq_extOrthantRat_tendsto s
  have hgf : ∀ m, g m ∈ extOrthantClass ι := fun m => by
    obtain ⟨q, hq⟩ := hg m
    exact ⟨_, hq⟩
  refine ⟨g, hg, ?_, hpt⟩
  refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => 2) (memLp_const 2)
    (fun m => (measurable_and_abs_le_one_of_mem_extOrthantClass (hgf m)).1)
    (measurable_one.indicator (measurableSet_extOrthant s)) (fun m u => ?_) hpt
  have h1 := (measurable_and_abs_le_one_of_mem_extOrthantClass (hgf m)).2 u
  have h2 := abs_indicator_one_le_one' (extOrthant s) u
  exact (abs_sub _ _).trans (by linarith)

/-- **The orthant indicators form a universal Donsker class**: `extOrthantClass ι` is
`P`-Donsker for every law `P` on `ℝ^ι` (indicators of a VC-class, pointwise separable). -/
theorem isDonsker_extOrthantClass (Q : Measure (ι → ℝ)) [IsProbabilityMeasure Q] :
    IsDonsker Q (extOrthantClass ι) := by
  have hne : Nonempty ↥(extOrthantClass ι) := ⟨⟨_, ⟨fun _ => ⊤, rfl⟩⟩⟩
  refine isDonsker_of_tendsto_sconv_indicator isVCClass_range_extOrthant ?_ ?_
    (isPointwiseSeparable_extOrthantClass Q)
  · rintro _ ⟨s, rfl⟩
    exact measurableSet_extOrthant s
  · rintro f ⟨s, rfl⟩
    exact ⟨fun _ => (extOrthant s).indicator 1, fun _ => subset_sconv _ ⟨_, ⟨s, rfl⟩, rfl⟩,
      fun _ => tendsto_const_nhds⟩

end ExtOrthant

/-! ### Boundedness in probability of the supremum of the empirical process -/

section Bounded

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → 𝒳}

/-- **`sup_{f ∈ 𝓕} |𝔾ₙ f| = O_P(1)`** for an i.i.d. sample and a class of measurable functions
bounded by one that is asymptotically `L₂(P)`-equicontinuous and totally bounded in `L₂(P)`
(the two conditions of the `L₂(P)` form of the Donsker property): a finite `δ`-net reduces the
supremum to finitely many variables, each bounded in probability by Chebyshev's inequality. -/
theorem exists_eventually_measure_exists_lt_abs_empProc_le [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {𝓕 : Set (𝒳 → ℝ)}
    (haec : RandomEmpirical.AsympL2Equicont μ X (μ.map (X 0)) 𝓕)
    (hnet : ∀ δ : ℝ, 0 < δ → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ)
    (hm : ∀ f ∈ 𝓕, Measurable f) (hb : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, M < |empProc (μ.map (X 0)) f (fun i : Fin n => X i ω)|} ≤ η := by
  set P := μ.map (X 0) with hP
  have : IsProbabilityMeasure P := inferInstance
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη2
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  obtain ⟨δ, hδ, hev⟩ := haec 1 one_pos (η / 2) hη2
  obtain ⟨S, hSF, hS⟩ := hnet δ hδ
  set K : ℝ := (S.card : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  set M' : ℝ := Real.sqrt (K / r) with hM'
  have hM'0 : 0 < M' := Real.sqrt_pos.2 (div_pos hK0 hr)
  have hM'sq : M' ^ 2 = K / r := Real.sq_sqrt (div_pos hK0 hr).le
  refine ⟨M' + 1, by linarith, ?_⟩
  filter_upwards [hev] with n hn
  have hint : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    Integrable.of_bound (hm f hf).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb f hf z)
  -- Chebyshev for each net point
  have hcheb : ∀ g ∈ S, μ {ω | M' ≤ |empProc P g (fun i : Fin n => X i ω)|} ≤
      ENNReal.ofReal (r / K) := by
    intro g hg
    have hgF := hSF hg
    have hg2 : MemLp g 2 P := MemLp.of_bound (hm g hgF).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb g hgF z)
    calc μ {ω | M' ≤ |empProc P g (fun i : Fin n => X i ω)|}
        ≤ (Measure.pi fun _ : Fin n => P) {y | M' ≤ |empProc P g y|} :=
          measure_sample_preimage_le μ X hX hind hid n {y | M' ≤ |empProc P g y|}
      _ ≤ ENNReal.ofReal (∫ z, g z ^ 2 ∂P) / ENNReal.ofReal (M' ^ 2) :=
          measure_le_abs_empProc_le (hm g hgF) hg2 hM'0 n
      _ ≤ ENNReal.ofReal 1 / ENNReal.ofReal (M' ^ 2) := by
          gcongr
          refine (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun z => ?_)).trans (by simp)
          have := hb g hgF z
          have h0 := abs_nonneg (g z)
          rw [← sq_abs]
          nlinarith
      _ = ENNReal.ofReal (r / K) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity), hM'sq]
          congr 1
          field_simp
  calc μ {ω | ∃ f ∈ 𝓕, M' + 1 < |empProc P f (fun i : Fin n => X i ω)|}
      ≤ μ ({ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
            1 < |empProc P (f - g) (fun i : Fin n => X i ω)|} ∪
          ⋃ g ∈ S, {ω | M' ≤ |empProc P g (fun i : Fin n => X i ω)|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨f, hf, hfM⟩ := hω
        obtain ⟨g, hgS, hfg⟩ := hS f hf
        have hgF := hSF hgS
        have hsplit := empProc_sub (hint f hf) (hint g hgF) (fun i : Fin n => X i ω)
        by_cases h1 : 1 < |empProc P (f - g) (fun i : Fin n => X i ω)|
        · exact Or.inl ⟨f, hf, g, hgF, hfg, h1⟩
        · refine Or.inr (mem_iUnion₂.2 ⟨g, hgS, ?_⟩)
          show M' ≤ |empProc P g (fun i : Fin n => X i ω)|
          have h2 := abs_sub_abs_le_abs_sub (empProc P f (fun i : Fin n => X i ω))
            (empProc P g (fun i : Fin n => X i ω))
          rw [← hsplit] at h2
          linarith [not_lt.1 h1]
    _ ≤ η / 2 + ∑ g ∈ S, ENNReal.ofReal (r / K) :=
        (measure_union_le _ _).trans (add_le_add hn
          ((measure_biUnion_finset_le S _).trans (Finset.sum_le_sum hcheb)))
    _ ≤ η / 2 + η / 2 := by
        gcongr
        rw [Finset.sum_const, nsmul_eq_mul]
        refine le_trans ?_ hr2.le
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hK0]
        nlinarith
    _ = η := ENNReal.add_halves η

end Bounded

/-! ### The threshold of the copula estimator -/

section Threshold

open RandomEmpirical

variable {ι : Type*} {n : ℕ}

private theorem margEmpCdf_mono {y : Fin n → ι → ℝ} {z z' : ι → ℝ} {j : ι}
    (h : z j ≤ z' j) : margEmpCdf y z j ≤ margEmpCdf y z' j := by
  unfold margEmpCdf
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  by_cases hk : y k j ≤ z j
  · rw [indicator_of_mem (show y k j ∈ Iic (z j) from hk),
      indicator_of_mem (show y k j ∈ Iic (z' j) from hk.trans h)]
  · rw [indicator_of_notMem (show y k j ∉ Iic (z j) from hk)]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem margEmpCdf_eq_card (y : Fin n → ι → ℝ) (z : ι → ℝ) (j : ι) :
    margEmpCdf y z j = ((Finset.univ.filter fun k => y k j ≤ z j).card : ℝ) / n := by
  unfold margEmpCdf
  simp only [indicator_apply, mem_Iic, Pi.one_apply, Finset.sum_boole]
  rw [inv_mul_eq_div]

/-- **The threshold of the copula estimator** in coordinate `j`: the largest coordinate `yₖⱼ`
whose marginal empirical distribution function value `η̂ₙ,ⱼ(yₖⱼ)` is at most `θⱼ`, or `0` if
there is none. For a sample in `(0, 1]^ι`, `η̂ₙ(yₖ) ≤ θ` if and only if `yₖ ≤ c` with
`c = copulaThreshold y θ` (`margEmpCdf_le_iff_le_copulaThreshold`), so the copula estimator is the
empirical distribution function at the random point `c`. -/
noncomputable def copulaThreshold (y : Fin n → ι → ℝ) (θ : ι → ℝ) (j : ι) : ℝ :=
  sSup (insert 0 ((fun k => y k j) '' {k | margEmpCdf y (y k) j ≤ θ j}))

private theorem finite_copulaThresholdSet (y : Fin n → ι → ℝ) (θ : ι → ℝ) (j : ι) :
    (insert (0 : ℝ) ((fun k => y k j) '' {k | margEmpCdf y (y k) j ≤ θ j})).Finite :=
  ((Set.toFinite _).image _).insert 0

private theorem le_copulaThreshold {y : Fin n → ι → ℝ} {θ : ι → ℝ} {j : ι} {s : ℝ}
    (hs : s ∈ insert (0 : ℝ) ((fun k => y k j) '' {k | margEmpCdf y (y k) j ≤ θ j})) :
    s ≤ copulaThreshold y θ j :=
  le_csSup (finite_copulaThresholdSet y θ j).bddAbove hs

private theorem copulaThreshold_mem (y : Fin n → ι → ℝ) (θ : ι → ℝ) (j : ι) :
    copulaThreshold y θ j ∈
      insert (0 : ℝ) ((fun k => y k j) '' {k | margEmpCdf y (y k) j ≤ θ j}) :=
  (insert_nonempty _ _).csSup_mem (finite_copulaThresholdSet y θ j)

/-- The threshold lies in `[0, 1]` for a sample in `(0, 1]^ι`. -/
theorem copulaThreshold_mem_Icc {y : Fin n → ι → ℝ} (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1)
    (θ : ι → ℝ) (j : ι) : copulaThreshold y θ j ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_copulaThreshold (mem_insert _ _), ?_⟩
  rcases copulaThreshold_mem y θ j with h | ⟨k, -, hk⟩
  · rw [h]; exact zero_le_one
  · rw [← hk]; exact (hy k j).2

/-- **The pseudo-observation orthant is a sample orthant**: for a sample in `(0, 1]^ι`,
`η̂ₙ(yₖ) ≤ θ` if and only if `yₖ ≤ c`, `c = copulaThreshold y θ`. -/
theorem margEmpCdf_le_iff_le_copulaThreshold {y : Fin n → ι → ℝ}
    (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1) (θ : ι → ℝ) (k : Fin n) :
    margEmpCdf y (y k) ≤ θ ↔ y k ≤ copulaThreshold y θ := by
  constructor
  · intro h j
    exact le_copulaThreshold (mem_insert_of_mem _ ⟨k, h j, rfl⟩)
  · intro h j
    rcases copulaThreshold_mem y θ j with h0 | ⟨i, hi, hik⟩
    · exact absurd ((h j).trans_eq h0) (not_le.2 (hy k j).1)
    · have hle : y k j ≤ y i j := (h j).trans_eq hik.symm
      exact (margEmpCdf_mono (z := y k) (z' := y i) hle).trans hi

/-- The marginal empirical distribution function at the threshold is at most `θⱼ`. -/
theorem margEmpCdf_copulaThreshold_le {y : Fin n → ι → ℝ} (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1)
    {θ : ι → ℝ} {j : ι} (hθ : 0 ≤ θ j) : margEmpCdf y (copulaThreshold y θ) j ≤ θ j := by
  rcases copulaThreshold_mem y θ j with h0 | ⟨i, hi, hik⟩
  · rw [margEmpCdf_eq_card y (copulaThreshold y θ) j, h0]
    have : (Finset.univ.filter fun k => y k j ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k _ => not_le.2 (hy k j).1
    rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hθ
  · rw [margEmpCdf_eq_card y (copulaThreshold y θ) j, ← hik, ← margEmpCdf_eq_card y (y i) j]
    exact hi

/-- **Without ties, the marginal empirical distribution function at the threshold is at least
`θⱼ − 1/n`.** -/
theorem sub_inv_le_margEmpCdf_copulaThreshold (hn : 0 < n) {y : Fin n → ι → ℝ} {j : ι}
    (hties : ∀ k k', y k j = y k' j → k = k') {θ : ι → ℝ} (hθ : θ j ≤ 1) :
    θ j - (n : ℝ)⁻¹ ≤ margEmpCdf y (copulaThreshold y θ) j := by
  classical
  set c := copulaThreshold y θ with hc
  set A := Finset.univ.filter fun k => y k j ≤ c j with hA
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_contra hlt
  push Not at hlt
  rw [margEmpCdf_eq_card y c j, ← hA] at hlt
  have hA1 : (A.card : ℝ) + 1 < n * θ j := by
    have h := (div_lt_iff₀ hnpos).1 (by linarith : (A.card : ℝ) / n < θ j - (n : ℝ)⁻¹)
    have : (θ j - (n : ℝ)⁻¹) * n = n * θ j - 1 := by field_simp
    linarith
  have hAn : A.card < n := by
    have : (A.card : ℝ) < n := by nlinarith
    exact_mod_cast this
  obtain ⟨k0, hk0⟩ : ∃ k, k ∉ A := by
    by_contra hall
    push Not at hall
    have : A = Finset.univ := Finset.eq_univ_of_forall hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hAn
    exact lt_irrefl _ hAn
  set B := Finset.univ.filter fun k => k ∉ A with hB
  obtain ⟨ks, hksB, hmin⟩ := B.exists_min_image (fun k => y k j)
    ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩⟩
  have hksA : ks ∉ A := (Finset.mem_filter.1 hksB).2
  have hks_gt : c j < y ks j := by
    by_contra h
    exact hksA (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩)
  have hset : (Finset.univ.filter fun k => y k j ≤ y ks j) = insert ks A := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hkA : k ∈ A
      · exact Or.inr hkA
      · have h2 := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkA⟩)
        exact Or.inl (hties k ks (le_antisymm h h2))
    · rintro (rfl | hkA)
      · exact le_rfl
      · exact ((Finset.mem_filter.1 hkA).2.trans hks_gt.le)
  have hval : margEmpCdf y (y ks) j ≤ θ j := by
    rw [margEmpCdf_eq_card y (y ks) j, hset, Finset.card_insert_of_notMem hksA, Nat.cast_add,
      Nat.cast_one, div_le_iff₀ hnpos]
    linarith
  have : y ks j ≤ c j := le_copulaThreshold (mem_insert_of_mem _ ⟨ks, hval, rfl⟩)
  exact absurd this (not_le.2 hks_gt)

end Threshold

/-! ### The copula process for uniform marginals -/

section Uniform

open RandomEmpirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The influence function of the copula process indexed by orthants** (van der Vaart and
Wellner (2023), Problem 3.13.2, p. 583), on the copula scale:
`f_θ(u) = 1{u ≤ θ} − ∑ⱼ ∂ⱼC₀(θ) 1{uⱼ ≤ θⱼ}`, with `∂ⱼC₀(θ) = DC(θ)eⱼ`. -/
noncomputable def orthantCopulaInfluence (DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (θ u : ι → ℝ) :
    ℝ :=
  (Iic θ).indicator 1 u - ∑ j, DC θ (Pi.single j 1) * (Iic (θ j)).indicator 1 (u j)

omit [Fintype ι] [DecidableEq ι] in
private theorem orthantIndicator_mem_extOrthantClass (θ : ι → ℝ) :
    (Iic θ).indicator (1 : (ι → ℝ) → ℝ) ∈ extOrthantClass ι :=
  ⟨fun j => (θ j : WithTop ℝ), by
    show (extOrthant _).indicator 1 = _
    rw [extOrthant_coe]⟩

omit [Fintype ι] in
private theorem coordIndicator_mem_extOrthantClass (j : ι) (t : ℝ) :
    (fun u : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (u j)) ∈ extOrthantClass ι := by
  refine ⟨update (fun _ => ⊤) j (t : WithTop ℝ), ?_⟩
  show (extOrthant _).indicator 1 = _
  rw [extOrthant_update_top]
  funext u
  by_cases h : u j ≤ t
  · rw [indicator_of_mem (show u ∈ {u : ι → ℝ | u j ≤ t} from h),
      indicator_of_mem (show u j ∈ Iic t from h)]
    rfl
  · rw [indicator_of_notMem (show u ∉ {u : ι → ℝ | u j ≤ t} from h),
      indicator_of_notMem (show u j ∉ Iic t from h)]

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_coordIndicator (j : ι) (t : ℝ) :
    Measurable fun u : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (u j) :=
  (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply j)

omit [Fintype ι] [DecidableEq ι] in
private theorem integrable_coordIndicator (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q] (j : ι)
    (t : ℝ) : Integrable (fun u : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (u j)) Q :=
  Integrable.of_bound (measurable_coordIndicator j t).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one' _ _)

omit [DecidableEq ι] in
private theorem integrable_orthantIndicator (Q : Measure (ι → ℝ)) [IsFiniteMeasure Q]
    (θ : ι → ℝ) : Integrable ((Iic θ).indicator (1 : (ι → ℝ) → ℝ)) Q :=
  Integrable.of_bound (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one' _ _)

omit [Fintype ι] [DecidableEq ι] in
private theorem integral_coordIndicator (Q : Measure (ι → ℝ)) (j : ι) (t : ℝ) :
    ∫ u, (Iic t).indicator (1 : ℝ → ℝ) (u j) ∂Q = Q.real {u | u j ≤ t} := by
  have : (fun u : ι → ℝ => (Iic t).indicator (1 : ℝ → ℝ) (u j)) =
      {u : ι → ℝ | u j ≤ t}.indicator 1 := by
    funext u
    by_cases h : u j ≤ t
    · rw [indicator_of_mem (show u ∈ {u : ι → ℝ | u j ≤ t} from h),
        indicator_of_mem (show u j ∈ Iic t from h)]
      rfl
    · rw [indicator_of_notMem (show u ∉ {u : ι → ℝ | u j ≤ t} from h),
        indicator_of_notMem (show u j ∉ Iic t from h)]
  rw [this]
  exact integral_indicator_one (measurableSet_le (measurable_pi_apply j) measurable_const)

private theorem clm_apply_eq_sum_single' (A : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    A v = ∑ j, v j * A (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (Pi.single j (v j) : ι → ℝ) = v j • Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [this, map_smul, smul_eq_mul]

private theorem abs_clm_single_le (A : (ι → ℝ) →L[ℝ] ℝ) (j : ι) :
    |A (Pi.single j 1)| ≤ ‖A‖ := by
  have h1 : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  rw [← Real.norm_eq_abs]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) h1)

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_indicator_Iic_sub_le_Ioc (a b t : ℝ) :
    |(Iic a).indicator (1 : ℝ → ℝ) t - (Iic b).indicator 1 t| ≤
      (Ioc (min a b) (max a b)).indicator 1 t := by
  have h0 : (0 : ℝ) ≤ (Ioc (min a b) (max a b)).indicator 1 t :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases ha : t ≤ a <;> by_cases hb : t ≤ b
  · rw [indicator_of_mem (show t ∈ Iic a from ha), indicator_of_mem (show t ∈ Iic b from hb)]
    simpa using h0
  · rw [indicator_of_mem (show t ∈ Iic a from ha), indicator_of_notMem (show t ∉ Iic b from hb),
      indicator_of_mem (show t ∈ Ioc (min a b) (max a b) from
        ⟨(min_le_right _ _).trans_lt (not_le.1 hb), ha.trans (le_max_left _ _)⟩)]
    simp
  · rw [indicator_of_notMem (show t ∉ Iic a from ha), indicator_of_mem (show t ∈ Iic b from hb),
      indicator_of_mem (show t ∈ Ioc (min a b) (max a b) from
        ⟨(min_le_left _ _).trans_lt (not_le.1 ha), hb.trans (le_max_right _ _)⟩)]
    simp
  · rw [indicator_of_notMem (show t ∉ Iic a from ha),
      indicator_of_notMem (show t ∉ Iic b from hb)]
    simpa using h0

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_indicator_Iic_pi_sub_le_slab (a b u : ι → ℝ) :
    |(Iic a).indicator (1 : (ι → ℝ) → ℝ) u - (Iic b).indicator 1 u| ≤
      (⋃ j, {v : ι → ℝ | v j ∈ Ioc (min (a j) (b j)) (max (a j) (b j))}).indicator 1 u := by
  set S := ⋃ j, {v : ι → ℝ | v j ∈ Ioc (min (a j) (b j)) (max (a j) (b j))}
  have h0 : (0 : ℝ) ≤ S.indicator (1 : (ι → ℝ) → ℝ) u :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hS : ∀ j, u j ∈ Ioc (min (a j) (b j)) (max (a j) (b j)) →
      S.indicator (1 : (ι → ℝ) → ℝ) u = 1 :=
    fun j hj => indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩) _
  have hex : ∀ w : ι → ℝ, ¬ u ≤ w → ∃ j, w j < u j := fun w hw => by
    by_contra hcon
    push Not at hcon
    exact hw hcon
  by_cases ha : u ≤ a <;> by_cases hb : u ≤ b
  · rw [indicator_of_mem (show u ∈ Iic a from ha), indicator_of_mem (show u ∈ Iic b from hb)]
    simpa using h0
  · obtain ⟨j, hj⟩ := hex b hb
    rw [indicator_of_mem (show u ∈ Iic a from ha), indicator_of_notMem (show u ∉ Iic b from hb)]
    simp only [Pi.one_apply, sub_zero, abs_one]
    exact le_of_eq (hS j ⟨(min_le_right _ _).trans_lt hj, (ha j).trans (le_max_left _ _)⟩).symm
  · obtain ⟨j, hj⟩ := hex a ha
    rw [indicator_of_notMem (show u ∉ Iic a from ha), indicator_of_mem (show u ∈ Iic b from hb)]
    simp only [Pi.one_apply, zero_sub, abs_neg, abs_one]
    exact le_of_eq (hS j ⟨(min_le_left _ _).trans_lt hj, (hb j).trans (le_max_right _ _)⟩).symm
  · rw [indicator_of_notMem (show u ∉ Iic a from ha),
      indicator_of_notMem (show u ∉ Iic b from hb)]
    simpa using h0

omit [Fintype ι] [DecidableEq ι] in
/-- Under uniform marginals, the coordinate slab `{u : uⱼ ∈ (a ∧ b, a ∨ b]}` has mass `|a − b|`
for `a, b ∈ [0, 1]`. -/
private theorem measure_coord_Ioc {Q : Measure (ι → ℝ)} [IsFiniteMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    Q {u | u j ∈ Ioc (min a b) (max a b)} = ENNReal.ofReal |a - b| := by
  have hsub : {u : ι → ℝ | u j ∈ Ioc (min a b) (max a b)} =
      {u | u j ≤ max a b} \ {u | u j ≤ min a b} := by
    ext u
    simp only [mem_Ioc, Set.mem_sdiff, mem_ofPred_eq, not_le]
    exact and_comm
  have hmeas : MeasurableSet {u : ι → ℝ | u j ≤ min a b} :=
    measurable_pi_apply j measurableSet_Iic
  have hle : {u : ι → ℝ | u j ≤ min a b} ⊆ {u | u j ≤ max a b} :=
    fun u (hu : u j ≤ min a b) => show u j ≤ max a b from hu.trans min_le_max
  have hmin : min a b ∈ Icc (0 : ℝ) 1 := ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩
  have hmax : max a b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
  rw [← ofReal_measureReal, hsub, measureReal_sdiff hle hmeas, hunif j _ hmax, hunif j _ hmin,
    max_sub_min_eq_abs, abs_sub_comm]

omit [DecidableEq ι] in
/-- `L₂` distance of two orthant indicators at points of the cube, under uniform marginals. -/
private theorem eLpNorm_indicator_Iic_sub_lt {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) {a b : ι → ℝ}
    (ha : a ∈ piUnitCube ι) (hb : b ∈ piUnitCube ι) {δ : ℝ} (hδ : 0 < δ)
    (hsum : ∑ j, |a j - b j| < δ ^ 2) :
    eLpNorm ((Iic a).indicator (1 : (ι → ℝ) → ℝ) - (Iic b).indicator 1) 2 Q <
      ENNReal.ofReal δ := by
  rw [mem_piUnitCube] at ha hb
  refine eLpNorm_lt_of_abs_le_indicator
    ((integrable_orthantIndicator Q a).sub (integrable_orthantIndicator Q b)).1
    (MeasurableSet.iUnion fun j => measurable_pi_apply j measurableSet_Ioc)
    (Eventually.of_forall fun u => abs_indicator_Iic_pi_sub_le_slab a b u) hδ ?_
  refine (measure_iUnion_fintype_le Q _).trans_lt ?_
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => measure_coord_Ioc hunif j (ha j) (hb j)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hsum

omit [Fintype ι] [DecidableEq ι] in
private theorem eLpNorm_coordIndicator_sub_lt {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hab : |a - b| < δ ^ 2) :
    eLpNorm ((fun u : ι → ℝ => (Iic a).indicator (1 : ℝ → ℝ) (u j)) -
      fun u => (Iic b).indicator (1 : ℝ → ℝ) (u j)) 2 Q < ENNReal.ofReal δ := by
  refine eLpNorm_lt_of_abs_le_indicator
    ((integrable_coordIndicator Q j a).sub (integrable_coordIndicator Q j b)).1
    (s := {v : ι → ℝ | v j ∈ Ioc (min a b) (max a b)})
    (measurable_pi_apply j measurableSet_Ioc)
    (Eventually.of_forall fun u => ?_) hδ ?_
  · have h := abs_indicator_Iic_sub_le_Ioc a b (u j)
    by_cases hu : u j ∈ Ioc (min a b) (max a b)
    · rw [indicator_of_mem hu] at h
      rw [indicator_of_mem (show u ∈ {v : ι → ℝ | v j ∈ Ioc (min a b) (max a b)} from hu)]
      exact h
    · rw [indicator_of_notMem hu] at h
      rw [indicator_of_notMem (show u ∉ {v : ι → ℝ | v j ∈ Ioc (min a b) (max a b)} from hu)]
      exact h
  · rw [measure_coord_Ioc hunif j ha hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hab

omit [DecidableEq ι] in
/-- **First-order expansion on the cube** under a continuous derivative within the cube:
for every `ε > 0` there is `ρ > 0` with `|C₀(c) − C₀(θ) − DC(θ)(c − θ)| ≤ ε‖c − θ‖` for
`c, θ ∈ [0, 1]^ι`, `‖c − θ‖ < ρ`. -/
theorem exists_abs_sub_sub_fderiv_le_piUnitCube {C₀ : (ι → ℝ) → ℝ}
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ piUnitCube ι, HasFDerivWithinAt C₀ (DC θ) (piUnitCube ι) θ)
    (hDC : ContinuousOn DC (piUnitCube ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ ∈ piUnitCube ι, ∀ c ∈ piUnitCube ι, ‖c - θ‖ < ρ →
      |C₀ c - C₀ θ - DC θ (c - θ)| ≤ ε * ‖c - θ‖ := by
  have huc := isCompact_piUnitCube.uniformContinuousOn_of_continuous hDC
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ, hρc⟩ := huc ε hε
  refine ⟨ρ, hρ, fun θ hθ c hc hcθ => ?_⟩
  have hconv : Convex ℝ (piUnitCube ι ∩ Metric.ball θ ρ) :=
    (convex_pi fun _ _ => convex_Icc (0 : ℝ) 1).inter (convex_ball θ ρ)
  have hθs : θ ∈ piUnitCube ι ∩ Metric.ball θ ρ := ⟨hθ, Metric.mem_ball_self hρ⟩
  have hcs : c ∈ piUnitCube ι ∩ Metric.ball θ ρ := ⟨hc, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := C₀) (f' := DC)
    (φ := DC θ) (C := ε) (fun z hz => (hd z (show z ∈ piUnitCube ι ∩ Metric.ball θ ρ from hz).1).mono
      inter_subset_left)
    (fun z hz => by
      have h := hρc z hz.1 θ hθ (by simpa [Metric.mem_ball] using hz.2)
      rw [dist_eq_norm] at h
      exact h.le) hθs hcs
  rwa [Real.norm_eq_abs] at this

private theorem sqrt_mul_inv_eq {n : ℕ} (hn : 0 < n) :
    Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  rw [show ((n : ℝ))⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ by rw [← mul_inv, hss],
    ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinate empirical process at the threshold:
`𝔾ₙ 1{uⱼ ≤ cⱼ} = √n (η̂ₙ,ⱼ(cⱼ) − cⱼ)` under uniform marginals. -/
private theorem empProc_coordIndicator_copulaThreshold {Q : Measure (ι → ℝ)}
    [IsProbabilityMeasure Q] (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t)
    {n : ℕ} {y : Fin n → ι → ℝ} (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1) (θ : ι → ℝ) (j : ι) :
    empProc Q (fun u => (Iic (copulaThreshold y θ j)).indicator (1 : ℝ → ℝ) (u j)) y =
      Real.sqrt n * (margEmpCdf y (copulaThreshold y θ) j - copulaThreshold y θ j) := by
  rw [empProc_eq_sqrt_mul, integral_coordIndicator,
    hunif j _ (copulaThreshold_mem_Icc hy θ j)]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **The threshold is `√n`-close to `θ`**:
`√n |cⱼ − θⱼ| ≤ |𝔾ₙ 1{uⱼ ≤ cⱼ}| + n^{-1/2}` for a sample in `(0, 1]^ι` without ties. -/
theorem sqrt_mul_abs_copulaThreshold_sub_le {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) {n : ℕ} (hn : 0 < n)
    {y : Fin n → ι → ℝ} (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1)
    (hties : ∀ j k k', y k j = y k' j → k = k') {θ : ι → ℝ} (hθ : θ ∈ piUnitCube ι) (j : ι) :
    Real.sqrt n * |copulaThreshold y θ j - θ j| ≤
      |empProc Q (fun u => (Iic (copulaThreshold y θ j)).indicator (1 : ℝ → ℝ) (u j)) y| +
        (Real.sqrt n)⁻¹ := by
  rw [empProc_coordIndicator_copulaThreshold hunif hy θ j]
  have hθj := (mem_piUnitCube.1 hθ) j
  have h1 := margEmpCdf_copulaThreshold_le hy hθj.1 (θ := θ) (j := j)
  have h2 := sub_inv_le_margEmpCdf_copulaThreshold hn (hties j) hθj.2
  set G := margEmpCdf y (copulaThreshold y θ) j
  set c := copulaThreshold y θ j
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hGθ : |G - θ j| ≤ (n : ℝ)⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  have htri : |c - θ j| ≤ |G - c| + |G - θ j| := by
    have := abs_sub_le c G (θ j)
    rwa [abs_sub_comm c G] at this
  calc Real.sqrt n * |c - θ j| ≤ Real.sqrt n * (|G - c| + |G - θ j|) :=
        mul_le_mul_of_nonneg_left htri hs
    _ ≤ Real.sqrt n * |G - c| + Real.sqrt n * (n : ℝ)⁻¹ := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hGθ hs)
    _ = |Real.sqrt n * (G - c)| + (Real.sqrt n)⁻¹ := by
        rw [abs_mul, abs_of_nonneg hs, sqrt_mul_inv_eq hn]

/-- **The deterministic expansion of the copula process at a sample** (the decomposition (3.13.2)
of van der Vaart and Wellner (2023), p. 569, with the drift expanded to first order): for a sample
`y` in `(0, 1]^ι` without ties and `θ ∈ [0, 1]^ι`, with `c = copulaThreshold y θ`,
`|√n(Ĉₙ(θ) − C₀(θ)) − 𝔾ₙ f_θ| ≤ |𝔾ₙ(1{· ≤ c} − 1{· ≤ θ})| + √n |C₀(c) − C₀(θ) − DC(θ)(c − θ)|
+ ∑ⱼ |∂ⱼC₀(θ)| |𝔾ₙ(1{uⱼ ≤ θⱼ} − 1{uⱼ ≤ cⱼ})| + ∑ⱼ |∂ⱼC₀(θ)| n^{-1/2}`. -/
theorem abs_copulaOrthant_remainder_le {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) {C₀ : (ι → ℝ) → ℝ}
    (hC₀ : ∀ θ ∈ piUnitCube ι, C₀ θ = Q.real (Iic θ))
    (DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) {n : ℕ} (hn : 0 < n) {y : Fin n → ι → ℝ}
    (hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1) (hties : ∀ j k k', y k j = y k' j → k = k')
    {θ : ι → ℝ} (hθ : θ ∈ piUnitCube ι) :
    |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf y (y k)) - C₀ θ) - empProc Q (orthantCopulaInfluence DC θ) y| ≤
      |empProc Q ((Iic (copulaThreshold y θ)).indicator 1 - (Iic θ).indicator 1) y| +
      Real.sqrt n * |C₀ (copulaThreshold y θ) - C₀ θ - DC θ (copulaThreshold y θ - θ)| +
      ∑ j, |DC θ (Pi.single j 1)| *
        |empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (copulaThreshold y θ j)).indicator (1 : ℝ → ℝ) (u j)) y| +
      ∑ j, |DC θ (Pi.single j 1)| * (Real.sqrt n)⁻¹ := by
  set c := copulaThreshold y θ with hcdef
  have hc : c ∈ piUnitCube ι := mem_piUnitCube.2 (copulaThreshold_mem_Icc hy θ)
  set a : ι → ℝ := fun j => DC θ (Pi.single j 1) with hadef
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  -- the estimator is the empirical distribution function at `c`
  have hĈ : (n : ℝ)⁻¹ * ∑ k, (Iic θ).indicator (1 : (ι → ℝ) → ℝ) (margEmpCdf y (y k)) =
      (n : ℝ)⁻¹ * ∑ k, (Iic c).indicator (1 : (ι → ℝ) → ℝ) (y k) := by
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff := margEmpCdf_le_iff_le_copulaThreshold hy θ k
    by_cases h : margEmpCdf y (y k) ≤ θ
    · rw [indicator_of_mem (show margEmpCdf y (y k) ∈ Iic θ from h),
        indicator_of_mem (show y k ∈ Iic c from hiff.1 h)]
      rfl
    · rw [indicator_of_notMem (show margEmpCdf y (y k) ∉ Iic θ from h),
        indicator_of_notMem (show y k ∉ Iic c from fun h' => h (hiff.2 h'))]
  have hg1 : empProc Q ((Iic c).indicator (1 : (ι → ℝ) → ℝ)) y =
      Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k, (Iic c).indicator (1 : (ι → ℝ) → ℝ) (y k) - C₀ c) := by
    rw [empProc_eq_sqrt_mul, integral_indicator_one measurableSet_Iic, hC₀ c hc]
  have hsub1 := empProc_sub (integrable_orthantIndicator Q c) (integrable_orthantIndicator Q θ) y
  have hsub2 : ∀ j, empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
      fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y =
      empProc Q (fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) y -
        empProc Q (fun u : ι → ℝ => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y := fun j =>
    empProc_sub (integrable_coordIndicator Q j _) (integrable_coordIndicator Q j _) y
  have hk : ∀ j, empProc Q (fun u : ι → ℝ => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y =
      Real.sqrt n * (margEmpCdf y c j - c j) := fun j =>
    empProc_coordIndicator_copulaThreshold hunif hy θ j
  have hF : empProc Q (orthantCopulaInfluence DC θ) y =
      empProc Q ((Iic θ).indicator (1 : (ι → ℝ) → ℝ)) y -
        ∑ j, a j * empProc Q (fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) y := by
    have hfun : orthantCopulaInfluence DC θ = (Iic θ).indicator (1 : (ι → ℝ) → ℝ) -
        ∑ j, fun u : ι → ℝ => a j * (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j) := by
      funext u
      simp [orthantCopulaInfluence, hadef, Finset.sum_apply]
    rw [hfun, empProc_sub (integrable_orthantIndicator Q θ)
      (integrable_finsetSum' _ fun j _ => (integrable_coordIndicator Q j _).const_mul (a j)),
      empProc_finset_sum Q _ fun j _ => (integrable_coordIndicator Q j _).const_mul (a j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => empProc_const_mul _ _ _
  have hDCs : DC θ (c - θ) = ∑ j, (c j - θ j) * a j := by
    rw [clm_apply_eq_sum_single' (DC θ) (c - θ)]
    rfl
  -- the identity
  have hsumeq : ∑ j, a j * (empProc Q (fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ)
        (u j)) y - Real.sqrt n * (margEmpCdf y c j - c j)) +
      ∑ j, a j * (Real.sqrt n * (margEmpCdf y c j - θ j)) =
      ∑ j, a j * empProc Q (fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) y +
        Real.sqrt n * ∑ j, (c j - θ j) * a j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf y (y k)) - C₀ θ) - empProc Q (orthantCopulaInfluence DC θ) y =
      empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y +
      Real.sqrt n * (C₀ c - C₀ θ - DC θ (c - θ)) +
      ∑ j, a j * empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y +
      ∑ j, a j * (Real.sqrt n * (margEmpCdf y c j - θ j)) := by
    simp_rw [hsub2, hk]
    rw [hsub1, hg1, hF, hĈ, hDCs]
    linear_combination -hsumeq
  rw [key]
  have hG : ∀ j, |a j * (Real.sqrt n * (margEmpCdf y c j - θ j))| ≤
      |a j| * (Real.sqrt n)⁻¹ := by
    intro j
    have hθj := (mem_piUnitCube.1 hθ) j
    have h1 := margEmpCdf_copulaThreshold_le hy hθj.1 (θ := θ) (j := j)
    have h2 := sub_inv_le_margEmpCdf_copulaThreshold hn (hties j) hθj.2
    rw [abs_mul, abs_mul, abs_of_nonneg hs, ← sqrt_mul_inv_eq hn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hs) (abs_nonneg _)
  have h1 := abs_add_le (empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y +
      Real.sqrt n * (C₀ c - C₀ θ - DC θ (c - θ)) +
      ∑ j, a j * empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y)
    (∑ j, a j * (Real.sqrt n * (margEmpCdf y c j - θ j)))
  have h2 := abs_add_le (empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y +
      Real.sqrt n * (C₀ c - C₀ θ - DC θ (c - θ)))
    (∑ j, a j * empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y)
  have h3 := abs_add_le (empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y)
    (Real.sqrt n * (C₀ c - C₀ θ - DC θ (c - θ)))
  have h4 : |Real.sqrt n * (C₀ c - C₀ θ - DC θ (c - θ))| =
      Real.sqrt n * |C₀ c - C₀ θ - DC θ (c - θ)| := by rw [abs_mul, abs_of_nonneg hs]
  have h5 : |∑ j, a j * empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y| ≤
      ∑ j, |a j| * |empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _))
  have h6 : |∑ j, a j * (Real.sqrt n * (margEmpCdf y c j - θ j))| ≤
      ∑ j, |a j| * (Real.sqrt n)⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hG j)
  linarith

end Uniform


/-! ### Asymptotic expansion for an i.i.d. sample with uniform marginals -/

section UniformSample

open RandomEmpirical ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform marginals have no atoms. -/
private theorem measure_coord_eq_zero {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) (t : ℝ) :
    Q {u | u j = t} = 0 := by
  have h0 : Q {u : ι → ℝ | u j ≤ 0} = 0 := by
    rw [← ofReal_measureReal, hunif j 0 ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
  by_cases ht0 : t ≤ 0
  · exact measure_mono_null (fun u (hu : u j = t) => show u j ≤ 0 by rw [hu]; exact ht0) h0
  by_cases ht1 : 1 < t
  · have h1 : Q {u : ι → ℝ | u j ≤ 1}ᶜ = 0 := by
      rw [measure_compl (measurableSet_le (measurable_pi_apply j) measurable_const)
        (measure_ne_top _ _),
        measure_univ, ← ofReal_measureReal, hunif j 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one,
        tsub_self]
    exact measure_mono_null (fun u (hu : u j = t) => show ¬ u j ≤ 1 by rw [hu]; exact not_le.2 ht1)
      h1
  push Not at ht0 ht1
  have hle : ∀ ε, 0 < ε → ε < t → Q.real {u : ι → ℝ | u j = t} ≤ ε := fun ε hε hεt => by
    have hsub : {u : ι → ℝ | u j = t} ⊆ {u | u j ∈ Ioc (min (t - ε) t) (max (t - ε) t)} := by
      intro u (hu : u j = t)
      show u j ∈ Ioc _ _
      rw [hu, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith, le_rfl⟩
    refine (measureReal_mono hsub).trans (le_of_eq ?_)
    rw [measureReal_def, measure_coord_Ioc hunif j ⟨by linarith, by linarith⟩ ⟨ht0.le, ht1⟩,
      ENNReal.toReal_ofReal (abs_nonneg _), show t - ε - t = -ε by ring, abs_neg,
      abs_of_pos hε]
  have hr : Q.real {u : ι → ℝ | u j = t} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    by_contra hpos
    push Not at hpos
    have := hle (min (Q.real {u : ι → ℝ | u j = t} / 2) (t / 2))
      (lt_min (by linarith) (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith [min_le_left (Q.real {u : ι → ℝ | u j = t} / 2) (t / 2)]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hr

omit [Fintype ι] [DecidableEq ι] in
/-- Uniform marginals put no mass outside `(0, 1]` in any coordinate. -/
private theorem measure_coord_notMem_Ioc {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Q.real {u | u j ≤ t} = t) (j : ι) :
    Q {u | u j ∉ Ioc (0 : ℝ) 1} = 0 := by
  have h0 : Q {u : ι → ℝ | u j ≤ 0} = 0 := by
    rw [← ofReal_measureReal, hunif j 0 ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
  have h1 : Q {u : ι → ℝ | u j ≤ 1}ᶜ = 0 := by
    rw [measure_compl (measurableSet_le (measurable_pi_apply j) measurable_const)
        (measure_ne_top _ _),
      measure_univ, ← ofReal_measureReal, hunif j 1 ⟨zero_le_one, le_rfl⟩, ENNReal.ofReal_one,
      tsub_self]
  refine measure_mono_null (fun u (hu : u j ∉ Ioc (0 : ℝ) 1) => ?_) (measure_union_null h0 h1)
  by_cases h : u j ≤ 0
  · exact Or.inl h
  · exact Or.inr fun h' => hu ⟨not_le.1 h, h'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Independent coordinates with uniform (hence atomless) marginals have no ties. -/
private theorem measure_coord_eq_coord_eq_zero [IsProbabilityMeasure μ] {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t) {i i' : ℕ}
    (hii : i ≠ i') (j : ι) : μ {ω | Y i ω j = Y i' ω j} = 0 := by
  have hf : Measurable fun ω => Y i ω j := (measurable_pi_apply j).comp (hY i)
  have hg : Measurable fun ω => Y i' ω j := (measurable_pi_apply j).comp (hY i')
  have hpair : IndepFun (fun ω => Y i ω j) (fun ω => Y i' ω j) μ :=
    (hind.indepFun hii).comp (measurable_pi_apply j) (measurable_pi_apply j)
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hpair
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst
    measurable_snd
  have hset : {ω | Y i ω j = Y i' ω j} = (fun ω => (Y i ω j, Y i' ω j)) ⁻¹' {p | p.1 = p.2} :=
    rfl
  rw [hset, ← Measure.map_apply (hf.prodMk hg) hD, hpair, Measure.prod_apply hD]
  have hzero : ∀ s : ℝ, (μ.map fun ω => Y i' ω j) (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
    fun s => by
      rw [Measure.map_apply hg (measurable_prodMk_left hD)]
      have : (fun ω => Y i' ω j) ⁻¹' (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) =
          Y i' ⁻¹' {u | u j = s} := by
        ext ω
        simp only [mem_preimage, mem_ofPred_eq]
        exact eq_comm
      rw [this, ← Measure.map_apply (hY i')
        (measurableSet_eq_fun (measurable_pi_apply j) measurable_const),
        (hid i').map_eq]
      exact measure_coord_eq_zero hunif j s
  simp only [hzero, lintegral_zero]

omit [DecidableEq ι] in
/-- **Asymptotic equicontinuity of the orthant indicators** for an i.i.d. sample. -/
theorem asympL2Equicont_extOrthantClass [IsProbabilityMeasure μ] {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    AsympL2Equicont μ Y (μ.map (Y 0)) (extOrthantClass ι) := fun _ hx _ hη =>
  eventually_measure_empProc_le_of_vc μ Y hY hind hid isVCSubgraph_extOrthantClass
    (fun _ hf => (measurable_and_abs_le_one_of_mem_extOrthantClass hf).1)
    (F := fun _ => (1 : ℝ)) measurable_const
    (fun _ hf z => (measurable_and_abs_le_one_of_mem_extOrthantClass hf).2 z) (memLp_const 1)
    (isPointwiseSeparable_extOrthantClass _) hx hη

omit [DecidableEq ι] in
/-- The null set off which a sample has coordinates in `(0, 1]` and no ties. -/
private theorem measure_copulaBad_eq_zero [IsProbabilityMeasure μ] {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t) :
    μ ((⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j}) ∪
      ⋃ i, ⋃ j, {ω | Y i ω j ∉ Ioc (0 : ℝ) 1}) = 0 := by
  refine measure_union_null ?_ ?_
  · refine measure_iUnion_null fun i => measure_iUnion_null fun i' =>
      measure_iUnion_null fun hii => measure_iUnion_null fun j =>
        measure_coord_eq_coord_eq_zero hY hind hid hunif hii j
  · refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    have : {ω | Y i ω j ∉ Ioc (0 : ℝ) 1} = Y i ⁻¹' {u | u j ∉ Ioc (0 : ℝ) 1} := rfl
    rw [this, ← Measure.map_apply (hY i)
      (show MeasurableSet {u : ι → ℝ | u j ∉ Ioc (0 : ℝ) 1} from
        (measurable_pi_apply j measurableSet_Ioc).compl),
      (hid i).map_eq]
    exact measure_coord_notMem_Ioc hunif j

/-- **The copula process indexed by orthants, uniform marginals** (van der Vaart and Wellner
(2023), Problem 3.13.2, p. 583, on the copula scale). Let `Y₁, Y₂, …` be i.i.d. on `ℝ^ι` with law
`Q` whose marginals are uniform on `[0, 1]`, let `C₀(θ) = Q(Y ≤ θ)` be differentiable within
`[0, 1]^ι` with derivative `DC` continuous on `[0, 1]^ι`, and let `Ĉₙ(θ) = ℙₙ 1{η̂ₙ(Y) ≤ θ}` be the
empirical copula built from the marginal empirical distribution functions `η̂ₙ`. Then
`sup_{θ ∈ [0,1]^ι} |√n(Ĉₙ(θ) − C₀(θ)) − 𝔾ₙ f_θ| → 0` in outer probability, with
`f_θ = orthantCopulaInfluence DC θ`. -/
theorem tendsto_measure_sup_copulaOrthant_sub_empProc_of_uniform [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ι → ℝ} (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t)
    {C₀ : (ι → ℝ) → ℝ} (hC₀ : ∀ θ ∈ piUnitCube ι, C₀ θ = (μ.map (Y 0)).real (Iic θ))
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ piUnitCube ι, HasFDerivWithinAt C₀ (DC θ) (piUnitCube ι) θ)
    (hDC : ContinuousOn DC (piUnitCube ι)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ piUnitCube ι, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf (fun i : Fin n => Y i ω) (Y k ω)) - C₀ θ) -
      empProc (μ.map (Y 0)) (orthantCopulaInfluence DC θ) (fun i : Fin n => Y i ω)|})
      atTop (𝓝 0) := by
  set Q := μ.map (Y 0) with hQ
  have hm : ∀ f ∈ extOrthantClass ι, Measurable f := fun _ hf =>
    (measurable_and_abs_le_one_of_mem_extOrthantClass hf).1
  have hb : ∀ f ∈ extOrthantClass ι, ∀ z, |f z| ≤ 1 := fun _ hf =>
    (measurable_and_abs_le_one_of_mem_extOrthantClass hf).2
  have haec := asympL2Equicont_extOrthantClass hY hind hid
  have hnet : ∀ δ : ℝ, 0 < δ → ∃ S : Finset ((ι → ℝ) → ℝ),
      (S : Set ((ι → ℝ) → ℝ)) ⊆ extOrthantClass ι ∧
      ∀ f ∈ extOrthantClass ι, ∃ g ∈ S, eLpNorm (f - g) 2 Q < ENNReal.ofReal δ := fun _ hδ =>
    exists_finite_net_of_vc isVCSubgraph_extOrthantClass hm (F := fun _ => (1 : ℝ))
      measurable_const hb (memLp_const 1) hδ
  -- a bound for the derivative on the cube
  obtain ⟨K, hK⟩ := isCompact_piUnitCube.exists_bound_of_continuousOn hDC
  set A : ℝ := Fintype.card ι * max K 0 + 1 with hAdef
  have hA1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ Fintype.card ι * max K 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    linarith
  have hA0 : 0 < A := by linarith
  have hsumA : ∀ θ ∈ piUnitCube ι, ∑ j, |DC θ (Pi.single j 1)| ≤ A := fun θ hθ => by
    calc ∑ j, |DC θ (Pi.single j 1)| ≤ ∑ _j : ι, max K 0 :=
          Finset.sum_le_sum fun j _ =>
            (abs_clm_single_le _ j).trans ((hK θ hθ).trans (le_max_left _ _))
      _ = Fintype.card ι * max K 0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ A := by linarith
  -- the null set of bad samples
  set B := (⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j}) ∪
      ⋃ i, ⋃ j, {ω | Y i ω j ∉ Ioc (0 : ℝ) 1} with hBdef
  have hB : μ B = 0 := measure_copulaBad_eq_zero hY hind hid hunif
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨M, hM, hMev⟩ :=
    exists_eventually_measure_exists_lt_abs_empProc_le hY hind hid haec hnet hm hb hη2
  set x' := x / (4 * A) with hx'def
  have hx' : 0 < x' := by positivity
  obtain ⟨δ, hδ, hδev⟩ := haec x' hx' (η / 2) hη2
  obtain ⟨ρ, hρ, hTay⟩ := exists_abs_sub_sub_fderiv_le_piUnitCube hd hDC
    (ε := x / (8 * (M + 1))) (by positivity)
  set D : ℝ := (Fintype.card ι : ℝ) with hDdef
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hD1 : D + 1 ≠ 0 := by positivity
  have hM1 : M + 1 ≠ 0 := by positivity
  have hA0' : A ≠ 0 := hA0.ne'
  set κ : ℝ := min (min (δ ^ 2) ρ / ((D + 1) * (M + 1))) (x / (8 * A)) with hκdef
  have hκ : 0 < κ := lt_min (div_pos (lt_min (by positivity) hρ) (by positivity)) (by positivity)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hMev, hδev, hinv.eventually (gt_mem_nhds hκ), eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hn0
  set E1 := {ω | ∃ f ∈ extOrthantClass ι, M < |empProc Q f (fun i : Fin n => Y i ω)|}
  set E2 := {ω | ∃ f ∈ extOrthantClass ι, ∃ g ∈ extOrthantClass ι,
    eLpNorm (f - g) 2 Q < ENNReal.ofReal δ ∧ x' < |empProc Q (f - g) (fun i : Fin n => Y i ω)|}
  have hsub : {ω | ∃ θ ∈ piUnitCube ι, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf (fun i : Fin n => Y i ω) (Y k ω)) - C₀ θ) -
      empProc Q (orthantCopulaInfluence DC θ) (fun i : Fin n => Y i ω)|} ⊆ B ∪ E1 ∪ E2 := by
    rintro ω ⟨θ, hθ, hxθ⟩
    by_contra hω
    simp only [mem_union, not_or] at hω
    obtain ⟨⟨hωB, hωE1⟩, hωE2⟩ := hω
    set y : Fin n → ι → ℝ := fun i => Y i ω with hydef
    have hy : ∀ k j, y k j ∈ Ioc (0 : ℝ) 1 := fun k j => by
      by_contra h
      exact hωB (Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨j, h⟩⟩))
    have hties : ∀ j k k', y k j = y k' j → k = k' := fun j k k' h => by
      by_contra hne
      have hne' : (k : ℕ) ≠ k' := fun h' => hne (Fin.ext h')
      exact hωB (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', mem_iUnion.2 ⟨hne',
        mem_iUnion.2 ⟨j, h⟩⟩⟩⟩))
    have hE1 : ∀ f ∈ extOrthantClass ι, |empProc Q f y| ≤ M := fun f hf => by
      by_contra h
      exact hωE1 ⟨f, hf, not_le.1 h⟩
    have hE2 : ∀ f ∈ extOrthantClass ι, ∀ g ∈ extOrthantClass ι,
        eLpNorm (f - g) 2 Q < ENNReal.ofReal δ → |empProc Q (f - g) y| ≤ x' :=
      fun f hf g hg hfg => by
        by_contra h
        exact hωE2 ⟨f, hf, g, hg, hfg, not_le.1 h⟩
    set c := copulaThreshold y θ with hcdef
    have hc : c ∈ piUnitCube ι := mem_piUnitCube.2 (copulaThreshold_mem_Icc hy θ)
    have hθ' := mem_piUnitCube.1 hθ
    have hc' := mem_piUnitCube.1 hc
    set s := Real.sqrt n with hsdef
    have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by exact_mod_cast hn0)
    have hs0 : 0 < s := by linarith
    have hs0' : s ≠ 0 := hs0.ne'
    have hsinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    set w := (M + 1) * s⁻¹ with hwdef
    have hw0 : 0 ≤ w := by positivity
    have hwκ : w < (M + 1) * κ := mul_lt_mul_of_pos_left hn3 (by linarith)
    have hκ1 : (M + 1) * κ ≤ min (δ ^ 2) ρ / (D + 1) := by
      calc (M + 1) * κ ≤ (M + 1) * (min (δ ^ 2) ρ / ((D + 1) * (M + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
        _ = min (δ ^ 2) ρ / (D + 1) := by field_simp
    have hmin0 : 0 ≤ min (δ ^ 2) ρ := le_min (by positivity) hρ.le
    have hDw : (D + 1) * w < min (δ ^ 2) ρ := by
      have := mul_lt_mul_of_pos_left (hwκ.trans_le hκ1) (show (0 : ℝ) < D + 1 by linarith)
      rwa [mul_div_cancel₀ _ (show (D + 1 : ℝ) ≠ 0 by linarith)] at this
    have hwδ : w < δ ^ 2 := by
      have : w ≤ (D + 1) * w := le_mul_of_one_le_left hw0 (by linarith)
      linarith [min_le_left (δ ^ 2) ρ]
    have hwρ : w < ρ := by
      have : w ≤ (D + 1) * w := le_mul_of_one_le_left hw0 (by linarith)
      linarith [min_le_right (δ ^ 2) ρ]
    -- the threshold is close to `θ`
    have hcj : ∀ j, |c j - θ j| ≤ w := fun j => by
      have h1 := sqrt_mul_abs_copulaThreshold_sub_le hunif hn0 hy hties hθ j
      have h2 := hE1 _ (coordIndicator_mem_extOrthantClass j (c j))
      rw [hwdef, ← div_eq_mul_inv, le_div_iff₀ hs0]
      nlinarith [abs_nonneg (c j - θ j)]
    have hsum : ∑ j, |c j - θ j| < δ ^ 2 := by
      calc ∑ j, |c j - θ j| ≤ ∑ _j : ι, w := Finset.sum_le_sum fun j _ => hcj j
        _ = D * w := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (D + 1) * w := by nlinarith
        _ < δ ^ 2 := lt_of_lt_of_le hDw (min_le_left _ _)
    have hnorm : ‖c - θ‖ ≤ w := (pi_norm_le_iff_of_nonneg hw0).2 fun j => by
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact hcj j
    -- the four terms
    have hT1 : |empProc Q ((Iic c).indicator 1 - (Iic θ).indicator 1) y| ≤ x' :=
      hE2 _ (orthantIndicator_mem_extOrthantClass c) _ (orthantIndicator_mem_extOrthantClass θ)
        (eLpNorm_indicator_Iic_sub_lt hunif hc hθ hδ hsum)
    have hT2 : s * |C₀ c - C₀ θ - DC θ (c - θ)| ≤ x / 8 := by
      have h := hTay θ hθ c hc (lt_of_le_of_lt hnorm hwρ)
      have hε0 : 0 ≤ x / (8 * (M + 1)) := by positivity
      calc s * |C₀ c - C₀ θ - DC θ (c - θ)| ≤ s * (x / (8 * (M + 1)) * w) :=
            mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hnorm hε0)) hs0.le
        _ = x / 8 := by rw [hwdef]; field_simp
    have hT3 : ∑ j, |DC θ (Pi.single j 1)| *
        |empProc Q ((fun u : ι → ℝ => (Iic (θ j)).indicator (1 : ℝ → ℝ) (u j)) -
          fun u => (Iic (c j)).indicator (1 : ℝ → ℝ) (u j)) y| ≤ A * x' := by
      calc _ ≤ ∑ j, |DC θ (Pi.single j 1)| * x' := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hE2 _ (coordIndicator_mem_extOrthantClass j (θ j)) _
              (coordIndicator_mem_extOrthantClass j (c j))
              (eLpNorm_coordIndicator_sub_lt hunif j (hθ' j) (hc' j) hδ
                (by rw [abs_sub_comm]; exact (hcj j).trans_lt hwδ))) (abs_nonneg _)
        _ = (∑ j, |DC θ (Pi.single j 1)|) * x' := by rw [Finset.sum_mul]
        _ ≤ A * x' := mul_le_mul_of_nonneg_right (hsumA θ hθ) hx'.le
    have hT4 : ∑ j, |DC θ (Pi.single j 1)| * s⁻¹ ≤ x / 8 := by
      have hκA : A * κ ≤ x / 8 := by
        calc A * κ ≤ A * (x / (8 * A)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA0.le
          _ = x / 8 := by field_simp
      calc ∑ j, |DC θ (Pi.single j 1)| * s⁻¹ = (∑ j, |DC θ (Pi.single j 1)|) * s⁻¹ := by
            rw [Finset.sum_mul]
        _ ≤ A * κ := mul_le_mul (hsumA θ hθ) hn3.le (by positivity) hA0.le
        _ ≤ x / 8 := hκA
    have hR := abs_copulaOrthant_remainder_le hunif hC₀ DC hn0 hy hties hθ
    have hAx' : A * x' = x / 4 := by rw [hx'def]; field_simp
    have hx'le : x' ≤ A * x' := le_mul_of_one_le_left hx'.le hA1
    have hfin : |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf y (y k)) - C₀ θ) - empProc Q (orthantCopulaInfluence DC θ) y| < x := by
      refine lt_of_le_of_lt hR ?_
      linarith
    exact absurd hxθ (not_lt.2 hfin.le)
  calc μ _ ≤ μ (B ∪ E1 ∪ E2) := measure_mono hsub
    _ ≤ μ B + μ E1 + μ E2 := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ 0 + η / 2 + η / 2 := by
        rw [hB]
        exact add_le_add (add_le_add le_rfl hn1) hn2
    _ = η := by rw [zero_add, ENNReal.add_halves]

end UniformSample


/-! ### The copula process on the original scale -/

section Marginals

open RandomEmpirical ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

omit [Fintype ι] [DecidableEq ι] in
private theorem monotone_marginal (P : Measure (ι → ℝ)) [IsFiniteMeasure P] (j : ι) :
    Monotone fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t} := fun _ _ hst =>
  measureReal_mono (fun x (hx : x j ≤ _) => show x j ≤ _ from hx.trans hst)

omit [Fintype ι] [DecidableEq ι] in
private theorem margCdf_le_one (P : Measure (ι → ℝ)) [IsProbabilityMeasure P] (z : ι → ℝ)
    (j : ι) : margCdf P z j ≤ 1 :=
  measureReal_le_one

omit [Fintype ι] [DecidableEq ι] in
/-- **Continuous marginals from a continuous copula**: if `C₀(θ) = P(η₀(X) ≤ θ)` is continuous
on `[0, 1]^ι`, every marginal distribution function of `P` is continuous. (A jump of `η₀ⱼ` from
`p` to `q` at `a` makes `s ↦ C₀(1, …, s, …, 1)` at most `p` on `(p, q)` and at least `q` at `q`.)
-/
theorem continuous_marginal_of_continuousOn {P : Measure (ι → ℝ)} [IsProbabilityMeasure P]
    {C₀ : (ι → ℝ) → ℝ} (hC₀ : ∀ θ ∈ piUnitCube ι, C₀ θ = P.real {x | margCdf P x ≤ θ})
    (hc : ContinuousOn C₀ (piUnitCube ι)) (j : ι) :
    Continuous fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t} := by
  classical
  -- no atoms
  have hatom : ∀ a : ℝ, P {x : ι → ℝ | x j = a} = 0 := by
    intro a
    set p := P.real {x : ι → ℝ | x j < a} with hpdef
    set q := P.real {x : ι → ℝ | x j ≤ a} with hqdef
    have hmlt : MeasurableSet {x : ι → ℝ | x j < a} :=
      measurableSet_lt (measurable_pi_apply j) measurable_const
    have hsplit : {x : ι → ℝ | x j = a} = {x | x j ≤ a} \ {x | x j < a} := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, not_lt]
      constructor
      · intro h; exact ⟨h.le, h.ge⟩
      · intro h; exact le_antisymm h.1 h.2
    have hsubpq : {x : ι → ℝ | x j < a} ⊆ {x | x j ≤ a} := fun x (hx : x j < a) =>
      show x j ≤ a from hx.le
    have hreal : P.real {x : ι → ℝ | x j = a} = q - p := by
      rw [hsplit, measureReal_sdiff hsubpq hmlt]
    have hpq : p ≤ q := measureReal_mono hsubpq
    suffices h : ¬ p < q by
      have hq : q - p = 0 := by linarith [not_lt.1 h]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (hreal.trans hq)
    intro hpq'
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hq1 : q ≤ 1 := measureReal_le_one
    set θ : ℝ → ι → ℝ := fun s => update (fun _ => (1 : ℝ)) j s with hθdef
    have hθmem : ∀ s ∈ Icc (0 : ℝ) 1, θ s ∈ piUnitCube ι := fun s hs => by
      refine mem_piUnitCube.2 fun k => ?_
      by_cases hk : k = j
      · subst hk; simpa [hθdef] using hs
      · simp [hθdef, hk]
    have hθc : Continuous θ := continuous_const.update j continuous_id
    have hθle : ∀ s x, margCdf P x ≤ θ s ↔ margCdf P x j ≤ s := fun s x => by
      constructor
      · intro h; simpa [hθdef] using h j
      · intro h k
        by_cases hk : k = j
        · subst hk; simpa [hθdef] using h
        · simp only [hθdef, update_of_ne hk]; exact margCdf_le_one P x k
    -- below `q` the copula section is at most `p`
    have hlow : ∀ s ∈ Ioo p q, C₀ (θ s) ≤ p := fun s hs => by
      rw [hC₀ _ (hθmem s ⟨hp0.trans hs.1.le, hs.2.le.trans hq1⟩)]
      refine measureReal_mono fun x (hx : margCdf P x ≤ θ s) => ?_
      show x j < a
      by_contra hxa
      have h1 : q ≤ margCdf P x j := monotone_marginal P j (not_lt.1 hxa)
      have h2 := (hθle s x).1 hx
      linarith [hs.2]
    -- at `q` it is at least `q`
    have hhigh : q ≤ C₀ (θ q) := by
      rw [hC₀ _ (hθmem q ⟨hp0.trans hpq, hq1⟩)]
      refine measureReal_mono fun x (hx : x j ≤ a) => ?_
      show margCdf P x ≤ θ q
      exact (hθle q x).2 (monotone_marginal P j hx)
    have hcw : ContinuousWithinAt (fun s => C₀ (θ s)) (Ioo p q) q :=
      (hc (θ q) (hθmem q ⟨hp0.trans hpq, hq1⟩)).comp hθc.continuousWithinAt
        fun s hs => hθmem s ⟨hp0.trans hs.1.le, hs.2.le.trans hq1⟩
    have htend : Tendsto (fun s => C₀ (θ s)) (𝓝[<] q) (𝓝 (C₀ (θ q))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hpq']
      exact hcw.tendsto
    have hle : C₀ (θ q) ≤ p := by
      refine le_of_tendsto htend ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT hpq']
      exact eventually_nhdsWithin_of_forall hlow
    linarith
  -- continuity of the distribution function
  set ν := P.map fun x : ι → ℝ => x j with hνdef
  have hmj : Measurable fun x : ι → ℝ => x j := measurable_pi_apply j
  have hF : (fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t}) = cdf ν := by
    funext t
    rw [cdf_eq_real, map_measureReal_apply hmj measurableSet_Iic]
    rfl
  rw [hF, continuous_iff_continuousAt]
  intro a
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have hν : ν {a} = 0 := by
    rw [Measure.map_apply hmj (measurableSet_singleton a)]
    exact hatom a
  have h1 := StieltjesFunction.measure_singleton (cdf ν) a
  rw [measure_cdf, hν, eq_comm, ENNReal.ofReal_eq_zero] at h1
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (by linarith)

omit [Fintype ι] [DecidableEq ι] in
/-- **Probability integral transform, vector form**: if the marginals of the law of `Z` are
continuous, the coordinates of `η₀(Z)` are uniform on `[0, 1]`. -/
theorem measureReal_margCdf_coord_le [IsProbabilityMeasure μ] {Z : Ω → ι → ℝ}
    (hZ : Measurable Z)
    (hcont : ∀ j, Continuous fun t : ℝ => (μ.map Z).real {x : ι → ℝ | x j ≤ t}) (j : ι)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (μ.map fun ω => margCdf (μ.map Z) (Z ω)).real {u | u j ≤ t} = t := by
  set P := μ.map Z with hPdef
  have hmeasY : Measurable fun ω => margCdf P (Z ω) := (measurable_margCdf P).comp hZ
  rw [map_measureReal_apply hmeasY (measurableSet_le (measurable_pi_apply j) measurable_const)]
  set Xj : Ω → ℝ := fun ω => Z ω j with hXjdef
  have hXj : Measurable Xj := (measurable_pi_apply j).comp hZ
  have hF : ∀ s, cdf (μ.map Xj) s = P.real {x : ι → ℝ | x j ≤ s} := fun s => by
    rw [cdf_eq_real, map_measureReal_apply hXj measurableSet_Iic,
      map_measureReal_apply hZ (measurableSet_le (measurable_pi_apply j) measurable_const)]
    rfl
  have hFc : Continuous (cdf (μ.map Xj)) := by
    have : (cdf (μ.map Xj) : ℝ → ℝ) = fun s => P.real {x : ι → ℝ | x j ≤ s} := funext hF
    rw [this]
    exact hcont j
  have hset : ∀ u, (fun ω => margCdf P (Z ω)) ⁻¹' {v : ι → ℝ | v j ≤ u} =
      {ω | cdf (μ.map Xj) (Xj ω) ≤ u} := fun u => by
    ext ω
    show margCdf P (Z ω) j ≤ u ↔ cdf (μ.map Xj) (Xj ω) ≤ u
    rw [hF]
    rfl
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1,
      μ.real ((fun ω => margCdf P (Z ω)) ⁻¹' {v : ι → ℝ | v j ≤ u}) = u := fun u hu => by
    rw [hset]
    exact measureReal_cdf_le_of_continuous hXj hFc hu
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    set r := μ.real ((fun ω => margCdf P (Z ω)) ⁻¹' {v : ι → ℝ | v j ≤ 0}) with hrdef
    have hle : ∀ u ∈ Ioo (0 : ℝ) 1, r ≤ u := fun u hu => by
      rw [← hmid u hu]
      exact measureReal_mono fun ω (h : margCdf P (Z ω) j ≤ 0) =>
        show margCdf P (Z ω) j ≤ u from h.trans hu.1.le
    refine le_antisymm ?_ measureReal_nonneg
    by_contra hpos
    push Not at hpos
    have := hle (min (r / 2) (1 / 2)) ⟨lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    linarith [min_le_left (r / 2) (1 / 2)]
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    have : (fun ω => margCdf P (Z ω)) ⁻¹' {v : ι → ℝ | v j ≤ 1} = univ :=
      eq_univ_of_forall fun ω => show margCdf P (Z ω) j ≤ 1 from margCdf_le_one P _ j
    rw [this, probReal_univ]
  exact hmid t ⟨h0, h1⟩

/-- `𝔾ₙ` under an image law: `𝔾ₙ^{P ∘ g⁻¹} f (g(x₁), …, g(xₙ)) = 𝔾ₙ^P (f ∘ g)(x₁, …, xₙ)`. -/
private theorem empProc_map_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {g : α → β} (hg : Measurable g) {f : β → ℝ} (hf : Measurable f) {n : ℕ}
    (x : Fin n → α) : empProc (P.map g) f (fun i => g (x i)) = empProc P (fun z => f (g z)) x := by
  unfold empProc
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable]

theorem measurable_orthantCopulaInfluence (DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) (θ : ι → ℝ) :
    Measurable (orthantCopulaInfluence DC θ) :=
  (measurable_one.indicator measurableSet_Iic).sub
    (Finset.measurable_sum _ fun j _ => (measurable_coordIndicator j (θ j)).const_mul _)

omit [Fintype ι] [DecidableEq ι] in
/-- Off ties of the transformed sample, the pseudo-observations computed from `X` and from
`η₀(X)` coincide: `η̂ₙ(Xₖ) = η̂ₙ^{η₀(X)}(η₀(Xₖ))`. -/
private theorem margEmpCdf_margCdf_eq (P : Measure (ι → ℝ)) [IsFiniteMeasure P] {n : ℕ}
    (x : Fin n → ι → ℝ)
    (hties : ∀ j (k k' : Fin n), margCdf P (x k) j = margCdf P (x k') j → k = k')
    (k : Fin n) :
    margEmpCdf (fun i => margCdf P (x i)) (margCdf P (x k)) = margEmpCdf x (x k) := by
  funext j
  simp only [margEmpCdf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : margCdf P (x i) j ≤ margCdf P (x k) j ↔ x i j ≤ x k j := by
    constructor
    · intro h
      by_cases hik : i = k
      · subst hik; exact le_rfl
      · have hne : margCdf P (x i) j ≠ margCdf P (x k) j := fun h' => hik (hties j i k h')
        exact ((monotone_marginal P j).reflect_lt (a := x i j) (b := x k j)
          (lt_of_le_of_ne h hne)).le
    · intro h
      exact monotone_marginal P j h
  by_cases h : x i j ≤ x k j
  · rw [indicator_of_mem (show margCdf P (x i) j ∈ Iic (margCdf P (x k) j) from hiff.2 h),
      indicator_of_mem (show x i j ∈ Iic (x k j) from h)]
    rfl
  · rw [indicator_of_notMem
      (show margCdf P (x i) j ∉ Iic (margCdf P (x k) j) from fun h' => h (hiff.1 h')),
      indicator_of_notMem (show x i j ∉ Iic (x k j) from h)]

/-- **Problem 3.13.2 of van der Vaart and Wellner (2023), p. 583: asymptotic linearity of the
copula process indexed by orthants.** Let `X₁, X₂, …` be i.i.d. on `ℝ^ι` with law `P`, with
marginal distribution functions `η₀ = (η₀₁, …, η₀d)` (`margCdf P`), let
`C₀(θ) = P(η₀(X) ≤ θ)` be differentiable within `[0, 1]^ι` with derivative `DC` continuous on
`[0, 1]^ι`, and let `Ĉₙ(θ) = n⁻¹ ∑ₖ 1{η̂ₙ(Xₖ) ≤ θ}` with the marginal empirical distribution
functions `η̂ₙ`. Then, in outer probability,
`sup_{θ ∈ [0,1]^ι} |√n(Ĉₙ(θ) − C₀(θ)) − 𝔾ₙ(f_θ ∘ η₀)| → 0`, where
`f_θ(u) = 1{u ≤ θ} − ∑ⱼ ∂ⱼC₀(θ) 1{uⱼ ≤ θⱼ}`. Continuity of the marginals is not assumed: it
follows from the continuity of `C₀` (`continuous_marginal_of_continuousOn`). -/
theorem tendsto_measure_sup_copulaOrthant_sub_empProc [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ι → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {C₀ : (ι → ℝ) → ℝ}
    (hC₀ : ∀ θ ∈ piUnitCube ι,
      C₀ θ = (μ.map (X 0)).real {x | margCdf (μ.map (X 0)) x ≤ θ})
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ piUnitCube ι, HasFDerivWithinAt C₀ (DC θ) (piUnitCube ι) θ)
    (hDC : ContinuousOn DC (piUnitCube ι)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => μ {ω | ∃ θ ∈ piUnitCube ι, x < |Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ k : Fin n, (Iic θ).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf (fun i : Fin n => X i ω) (X k ω)) - C₀ θ) -
      empProc (μ.map (X 0)) (fun z => orthantCopulaInfluence DC θ (margCdf (μ.map (X 0)) z))
        (fun i : Fin n => X i ω)|}) atTop (𝓝 0) := by
  set P := μ.map (X 0) with hP
  have hcont : ∀ j, Continuous fun t : ℝ => P.real {x : ι → ℝ | x j ≤ t} :=
    continuous_marginal_of_continuousOn hC₀ fun θ hθ => (hd θ hθ).continuousWithinAt
  set Y : ℕ → Ω → ι → ℝ := fun i ω => margCdf P (X i ω) with hYdef
  have hF := measurable_margCdf P
  have hY : ∀ i, Measurable (Y i) := fun i => hF.comp (hX i)
  have hindY : iIndepFun Y μ := hind.comp (fun _ => margCdf P) fun _ => hF
  have hidY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid i).comp hF
  have hunif : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (μ.map (Y 0)).real {u | u j ≤ t} = t :=
    fun j _ ht => measureReal_margCdf_coord_le (hX 0) hcont j ht
  have hQ : μ.map (Y 0) = P.map (margCdf P) := by
    show μ.map (Y 0) = (μ.map (X 0)).map (margCdf P)
    rw [Measure.map_map hF (hX 0)]
    rfl
  have hC₀' : ∀ θ ∈ piUnitCube ι, C₀ θ = (μ.map (Y 0)).real (Iic θ) := fun θ hθ => by
    rw [hC₀ θ hθ, hQ, map_measureReal_apply hF measurableSet_Iic]
    rfl
  have hmain := tendsto_measure_sup_copulaOrthant_sub_empProc_of_uniform hY hindY hidY hunif
    hC₀' hd hDC hx
  set N := ⋃ i, ⋃ i', ⋃ (_ : i ≠ i'), ⋃ j, {ω | Y i ω j = Y i' ω j} with hNdef
  have hN : μ N = 0 := measure_iUnion_null fun i => measure_iUnion_null fun i' =>
    measure_iUnion_null fun hii => measure_iUnion_null fun j =>
      measure_coord_eq_coord_eq_zero hY hindY hidY hunif hii j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun _ => bot_le) fun n => ?_
  refine measure_mono_ae ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun ω hω => ?_)
  intro hmem
  obtain ⟨θ, hθ, hxθ⟩ := hmem
  refine ⟨θ, hθ, ?_⟩
  have hties : ∀ j (k k' : Fin n), margCdf P (X k ω) j = margCdf P (X k' ω) j → k = k' :=
    fun j k k' h => by
      by_contra hne
      exact hω (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', mem_iUnion.2 ⟨fun h' => hne (Fin.ext h'),
        mem_iUnion.2 ⟨j, h⟩⟩⟩⟩)
  have hest : ∀ k : Fin n, margEmpCdf (fun i : Fin n => Y i ω) (Y k ω) =
      margEmpCdf (fun i : Fin n => X i ω) (X k ω) := fun k =>
    margEmpCdf_margCdf_eq P (fun i : Fin n => X i ω) hties k
  have hemp : empProc (μ.map (Y 0)) (orthantCopulaInfluence DC θ) (fun i : Fin n => Y i ω) =
      empProc P (fun z => orthantCopulaInfluence DC θ (margCdf P z))
        (fun i : Fin n => X i ω) := by
    rw [hQ]
    exact empProc_map_comp hF (measurable_orthantCopulaInfluence DC θ) _
  simp only [hest, hemp]
  exact hxθ

end Marginals


/-! ### The Gaussian limit of the copula process -/

section Limit

open RandomEmpirical ProbabilityTheory

section Comp

variable {ι : Type*} [Fintype ι] {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The orthant indicators composed with a map `g : 𝒳 → ℝ^ι`: `{1{g(x) ∈ extOrthant s}}`. -/
noncomputable def extOrthantCompClass (g : 𝒳 → ι → ℝ) : Set (𝒳 → ℝ) :=
  range fun s : ι → WithTop ℝ => (g ⁻¹' extOrthant s).indicator 1

/-- The countable subclass of `extOrthantCompClass g` with thresholds in `(ℚ ∪ {∞})^ι`. -/
noncomputable def extOrthantRatCompClass (g : 𝒳 → ι → ℝ) : Set (𝒳 → ℝ) :=
  range fun q : ι → WithTop ℚ =>
    (g ⁻¹' extOrthant fun j => (q j).map (fun r : ℚ => (r : ℝ))).indicator 1

/-- **The composed orthant indicators are Donsker**: for a measurable `g : 𝒳 → ℝ^ι`, the class
`{1{g ∈ extOrthant s}}` is `P`-Donsker for every law `P` on `𝒳` (the sets are preimages of a
VC-class; pointwise separability by rational thresholds). -/
theorem isDonsker_extOrthantCompClass (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → ι → ℝ} (hg : Measurable g) : IsDonsker P (extOrthantCompClass g) := by
  have hne : Nonempty ↥(extOrthantCompClass g) := ⟨⟨_, ⟨fun _ => ⊤, rfl⟩⟩⟩
  have hvc : IsVCClass (range fun s : ι → WithTop ℝ => g ⁻¹' extOrthant s) := by
    have h := isVCClass_range_extOrthant.preimage g
    convert h using 1
    ext A
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨extOrthant s, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  have hmem : ∀ f ∈ extOrthantCompClass g, Measurable f ∧ ∀ z, |f z| ≤ 1 := by
    rintro _ ⟨s, rfl⟩
    exact ⟨measurable_one.indicator ((measurableSet_extOrthant s).preimage hg),
      fun z => abs_indicator_one_le_one' _ z⟩
  have hsep : IsPointwiseSeparable P (extOrthantCompClass g) (extOrthantRatCompClass g) := by
    refine isPointwiseSeparable_of_forall ?_ (countable_range _) ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, rfl⟩
    rintro f ⟨s, rfl⟩
    obtain ⟨a, ha, hpt⟩ := exists_seq_extOrthantRat_tendsto s
    have ha' : ∀ m, (fun z => a m (g z)) ∈ extOrthantRatCompClass g := fun m => by
      obtain ⟨q, hq⟩ := ha m
      refine ⟨q, ?_⟩
      rw [← hq]
      rfl
    have hagf : ∀ m, (fun z => a m (g z)) ∈ extOrthantCompClass g := fun m => by
      obtain ⟨q, hq⟩ := ha' m
      exact ⟨_, hq⟩
    refine ⟨fun m z => a m (g z), ha', ?_, fun z => hpt (g z)⟩
    refine tendsto_eLpNorm_two_sub_of_abs_le (H := fun _ => 2) (memLp_const 2)
      (fun m => (hmem _ (hagf m)).1) (hmem _ ⟨s, rfl⟩).1 (fun m z => ?_) fun z => hpt (g z)
    have h1 := (hmem _ (hagf m)).2 z
    have h2 := (hmem _ ⟨s, rfl⟩).2 z
    exact (abs_sub _ _).trans (by linarith)
  refine isDonsker_of_tendsto_sconv_indicator hvc ?_ ?_ hsep
  · rintro _ ⟨s, rfl⟩
    exact (measurableSet_extOrthant s).preimage hg
  · rintro f ⟨s, rfl⟩
    exact ⟨fun _ => (g ⁻¹' extOrthant s).indicator 1, fun _ => subset_sconv _ ⟨_, ⟨s, rfl⟩, rfl⟩,
      fun _ => tendsto_const_nhds⟩

omit [Fintype ι] [MeasurableSpace 𝒳] in
theorem indicator_preimage_extOrthant_coe (g : 𝒳 → ι → ℝ) (θ : ι → ℝ) (x : 𝒳) :
    (g ⁻¹' extOrthant fun j => (θ j : WithTop ℝ)).indicator (1 : 𝒳 → ℝ) x =
      (Iic θ).indicator (1 : (ι → ℝ) → ℝ) (g x) := by
  rw [extOrthant_coe]
  rfl

omit [Fintype ι] [MeasurableSpace 𝒳] in
theorem indicator_preimage_extOrthant_update [DecidableEq ι] (g : 𝒳 → ι → ℝ) (j : ι) (t : ℝ)
    (x : 𝒳) :
    (g ⁻¹' extOrthant (update (fun _ => (⊤ : WithTop ℝ)) j (t : WithTop ℝ))).indicator
      (1 : 𝒳 → ℝ) x = (Iic t).indicator (1 : ℝ → ℝ) (g x j) := by
  rw [extOrthant_update_top]
  by_cases h : g x j ≤ t
  · rw [indicator_of_mem (show x ∈ g ⁻¹' {u : ι → ℝ | u j ≤ t} from h),
      indicator_of_mem (show g x j ∈ Iic t from h)]
    rfl
  · rw [indicator_of_notMem (show x ∉ g ⁻¹' {u : ι → ℝ | u j ≤ t} from h),
      indicator_of_notMem (show g x j ∉ Iic t from h)]

end Comp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The influence functions `{f_θ ∘ η₀ : θ ∈ [0, 1]^ι}` of the copula process on the original
scale, `η₀ = margCdf P`. -/
noncomputable def copulaOrthantInfluenceClass (P : Measure (ι → ℝ)) (DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ) :
    Set ((ι → ℝ) → ℝ) :=
  range fun θ : piUnitCube ι => fun z => orthantCopulaInfluence DC θ (margCdf P z)

/-- **The influence class of the copula process is Donsker** (for every law `P` and every
derivative `DC` bounded on `[0, 1]^ι`): each `f_θ ∘ η₀` is a linear combination of
`1 + #ι` composed orthant indicators with coefficients bounded by `max 1 K`. -/
theorem isDonsker_copulaOrthantInfluenceClass (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {K : ℝ} (hK : ∀ θ ∈ piUnitCube ι, ‖DC θ‖ ≤ K) :
    IsDonsker P (copulaOrthantInfluenceClass P DC) := by
  have hD := isDonsker_extOrthantCompClass P (measurable_margCdf P)
  set e := Fintype.equivFin ι
  set 𝓒 := copulaOrthantInfluenceClass P DC
  have hint : ∀ f ∈ extOrthantCompClass (margCdf P), Integrable f P := by
    rintro _ ⟨s, rfl⟩
    exact Integrable.of_bound
      (measurable_one.indicator ((measurableSet_extOrthant s).preimage
        (measurable_margCdf P))).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact abs_indicator_one_le_one' _ _)
  refine hD.linearImage (k := Fintype.card ι + 1)
    (fun c => Fin.cons 1 fun m => -DC (c.2.choose : ι → ℝ) (Pi.single (e.symm m) 1))
    (fun c => Fin.cons ⟨_, ⟨fun j => ((c.2.choose : ι → ℝ) j : WithTop ℝ), rfl⟩⟩ fun m =>
      ⟨_, ⟨update (fun _ => ⊤) (e.symm m) ((c.2.choose : ι → ℝ) (e.symm m) : WithTop ℝ), rfl⟩⟩)
    (fun _ => 0) (M := max 1 K) ?_ ?_ ?_
  · intro c j
    refine Fin.cases ?_ (fun m => ?_) j
    · simp only [Fin.cons_zero, abs_one]
      exact le_max_left _ _
    · simp only [Fin.cons_succ, abs_neg]
      exact (abs_clm_single_le _ _).trans ((hK _ c.2.choose.2).trans (le_max_right _ _))
  · intro c j
    exact hint _ (Subtype.property _)
  · intro c x
    have hc := c.2.choose_spec
    set θ : piUnitCube ι := c.2.choose
    have hcx : (c : (ι → ℝ) → ℝ) x = orthantCopulaInfluence DC θ (margCdf P x) :=
      (congrFun hc x).symm
    rw [hcx, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_mul, zero_add]
    rw [indicator_preimage_extOrthant_coe]
    simp only [indicator_preimage_extOrthant_update]
    rw [Equiv.sum_comp e.symm (fun j => -DC θ (Pi.single j 1) *
      (Iic ((θ : ι → ℝ) j)).indicator (1 : ℝ → ℝ) (margCdf P x j))]
    simp only [orthantCopulaInfluence, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- An empirical mean of indicators lies in `[0, 1]`. -/
private theorem abs_mean_indicator_le_one {α : Type*} (s : Set α) {n : ℕ} (z : Fin n → α) :
    |(n : ℝ)⁻¹ * ∑ k, s.indicator (1 : α → ℝ) (z k)| ≤ 1 := by
  have hS0 : 0 ≤ ∑ k, s.indicator (1 : α → ℝ) (z k) :=
    Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hSn : ∑ k, s.indicator (1 : α → ℝ) (z k) ≤ n := by
    calc ∑ k, s.indicator (1 : α → ℝ) (z k) ≤ ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => (le_abs_self _).trans (abs_indicator_one_le_one' _ _)
      _ = n := by simp
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hS0)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [inv_mul_le_iff₀ (Nat.cast_pos.2 hn), mul_one]
    exact hSn

/-- **Problem 3.13.2 of van der Vaart and Wellner (2023), p. 583: weak convergence of the copula
process indexed by orthants.** Let `P` be a law on `ℝ^ι` with marginal distribution functions
`η₀ = margCdf P`, and let `C₀(θ) = P(η₀(X) ≤ θ)` be differentiable within `[0, 1]^ι` with
derivative `DC` continuous on `[0, 1]^ι`. For the canonical i.i.d. sample from `P` there is a
tight Borel probability measure `ν` on `ℓ^∞([0, 1]^ι)` such that

* under `ν` the coordinate process is a centered Gaussian process with covariance
  `cov_P(f_s ∘ η₀, f_t ∘ η₀)`, `f_θ = orthantCopulaInfluence DC θ`, i.e. `ν` is the law of
  `(𝔾_P(f_θ ∘ η₀))_θ` with `𝔾_P` the `P`-Brownian bridge; `ν` is a Gaussian measure, and the only
  tight Borel probability measure with these marginals;
* the copula process `θ ↦ √n(Ĉₙ(θ) − C₀(θ))`, `Ĉₙ(θ) = n⁻¹ ∑ₖ 1{η̂ₙ(Xₖ) ≤ θ}`, is a bounded
  function on `[0, 1]^ι` and converges weakly to `ν` in `ℓ^∞([0, 1]^ι)`.

Since `η₀(X)` has law `Q = P ∘ η₀⁻¹`, `𝔾_P(f_θ ∘ η₀)` has the law of `𝔾_Q f_θ`: this is the book's
`𝔾_{η₀} f_θ`, read on the copula scale. -/
theorem exists_weakConv_copulaOrthant_gaussian (P : Measure (ι → ℝ)) [IsProbabilityMeasure P]
    {C₀ : (ι → ℝ) → ℝ} (hC₀ : ∀ θ ∈ piUnitCube ι, C₀ θ = P.real {x | margCdf P x ≤ θ})
    {DC : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hd : ∀ θ ∈ piUnitCube ι, HasFDerivWithinAt C₀ (DC θ) (piUnitCube ι) θ)
    (hDC : ContinuousOn DC (piUnitCube ι)) :
    ∃ ν : Measure (LInf (piUnitCube ι)), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (piUnitCube ι)), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (piUnitCube ι)) => z θ)
        (fun s t => cov[fun x => orthantCopulaInfluence DC s (margCdf P x),
          fun x => orthantCopulaInfluence DC t (margCdf P x); P]) ν ∧
      (∀ k (c : Fin k → piUnitCube ι), ν.map (coordVec c) = multivariateGaussian 0
        (Matrix.of fun j l => cov[fun x => orthantCopulaInfluence DC (c j) (margCdf P x),
          fun x => orthantCopulaInfluence DC (c l) (margCdf P x); P])) ∧
      IsGaussian ν ∧
      (∀ ν₂ : Measure (LInf (piUnitCube ι)), IsProbabilityMeasure ν₂ →
        (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (piUnitCube ι)), IsCompact K ∧
          ENNReal.ofReal (1 - ε) ≤ ν₂ K) →
        (∀ k (c : Fin k → piUnitCube ι), ν₂.map (coordVec c) = ν.map (coordVec c)) → ν₂ = ν) ∧
      (∃ G : ℕ → (ℕ → ι → ℝ) → LInf (piUnitCube ι), ∀ n ω (θ : piUnitCube ι),
        G n ω θ = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n, (Iic (θ : ι → ℝ)).indicator
          (1 : (ι → ℝ) → ℝ) (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)) -
            C₀ θ)) ∧
      (∀ G : ℕ → (ℕ → ι → ℝ) → LInf (piUnitCube ι),
        (∀ n ω (θ : piUnitCube ι), G n ω θ = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          (Iic (θ : ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ)
            (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)) - C₀ θ)) →
        WeakConv (fun _ : ℕ => canonLaw P) G atTop ν) := by
  obtain ⟨K, hK⟩ := isCompact_piUnitCube.exists_bound_of_continuousOn hDC
  obtain ⟨hB, ν', hν', htν', hw'⟩ := isDonsker_copulaOrthantInfluenceClass P hK
  let φ : piUnitCube ι → ↥(copulaOrthantInfluenceClass P DC) := fun θ => ⟨_, θ, rfl⟩
  have hcont := continuous_lInfPrecomp φ
  have hw := hw'.map hcont
  set ν := ν'.map (lInfPrecomp φ) with hνdef
  have hνt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (piUnitCube ι)), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K := isTight_map_of_continuous htν' hcont
  have hmθ : ∀ θ : ι → ℝ, Measurable fun x => orthantCopulaInfluence DC θ (margCdf P x) :=
    fun θ => (measurable_orthantCopulaInfluence DC θ).comp (measurable_margCdf P)
  have hbθ : ∀ θ : ι → ℝ, ∀ x, |orthantCopulaInfluence DC θ (margCdf P x)| ≤
      1 + ∑ j, |DC θ (Pi.single j 1)| := fun θ x => by
    unfold orthantCopulaInfluence
    refine (abs_sub _ _).trans (add_le_add (abs_indicator_one_le_one' _ _) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le_one' _ _)
  have hL2θ : ∀ θ : ι → ℝ, MemLp (fun x => orthantCopulaInfluence DC θ (margCdf P x)) 2 P :=
    fun θ => MemLp.of_bound (hmθ θ).aestronglyMeasurable _
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbθ θ x)
  have hFm : ∀ f ∈ copulaOrthantInfluenceClass P DC, Measurable f := by
    rintro _ ⟨θ, rfl⟩
    exact hmθ θ
  have hf2 : ∀ f ∈ copulaOrthantInfluenceClass P DC, MemLp f 2 P := by
    rintro _ ⟨θ, rfl⟩
    exact hL2θ θ
  have hmarg : ∀ k (c : Fin k → piUnitCube ι), ν.map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[fun x => orthantCopulaInfluence DC (c j) (margCdf P x),
        fun x => orthantCopulaInfluence DC (c l) (margCdf P x); P]) := by
    intro k c
    have hcomp : coordVec c ∘ lInfPrecomp φ = coordVec (φ ∘ c) := rfl
    rw [hνdef, Measure.map_map (continuous_coordVec c).measurable hcont.measurable, hcomp,
      (hw'.map (continuous_coordVec (φ ∘ c))).unique
        (weakConv_coordVec_empProcLInfOf hB hFm hf2 (φ ∘ c))]
    congr 1
    ext j l
    simp only [empiricalCovMatrix, Matrix.of_apply]
    exact covariance_comp_canonSample P (hmθ (c j)) (hmθ (c l))
  have hGP : IsCenteredGaussianProcess (fun θ (z : LInf (piUnitCube ι)) => z θ)
      (fun s t => cov[fun x => orthantCopulaInfluence DC s (margCdf P x),
        fun x => orthantCopulaInfluence DC t (margCdf P x); P]) ν :=
    isCenteredGaussianProcess_coord_of_map_coordVec_eq
      (fun k c => posSemidef_of_covariance
        (f := fun θ : piUnitCube ι => fun x => orthantCopulaInfluence DC θ (margCdf P x))
        (fun θ => hL2θ θ) c) hmarg
  -- the copula process as a bounded function
  have hC₀b : ∀ θ ∈ piUnitCube ι, |C₀ θ| ≤ 1 := fun θ hθ => by
    rw [hC₀ θ hθ, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hbdd : ∀ (n : ℕ) (ω : ℕ → ι → ℝ), Memℓp (fun θ : piUnitCube ι => Real.sqrt n * ((n : ℝ)⁻¹ *
      ∑ k : Fin n, (Iic (θ : ι → ℝ)).indicator (1 : (ι → ℝ) → ℝ)
        (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)) - C₀ θ)) ∞ :=
    fun n ω => memℓp_infty_iff.2 ⟨Real.sqrt n * 2, by
      rintro _ ⟨θ, rfl⟩
      simp only [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (Real.sqrt_nonneg _)
      linarith [abs_mean_indicator_le_one (Iic (θ : ι → ℝ))
        (fun k : Fin n => margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)),
        hC₀b θ θ.2]⟩
  refine ⟨ν, inferInstance, hνt, hGP, hmarg, isGaussian_of_isGaussianProcess_coord
    hGP.isGaussianProcess hνt, fun ν₂ hν₂ ht₂ hm₂ =>
      measure_eq_of_map_coordVec_eq_of_isTight ht₂ hνt hm₂,
    ⟨fun n ω => ⟨_, hbdd n ω⟩, fun n ω θ => rfl⟩, fun G hG => ?_⟩
  -- asymptotic equivalence with the linear term
  refine hw.of_distTendstoOuterProb fun ε hε => ?_
  have hX := tendsto_measure_sup_copulaOrthant_sub_empProc (μ := canonLaw P) (X := canonSample)
    measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
    (by rw [map_canonSample]; exact hC₀) hd hDC hε
  rw [map_canonSample] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hX (fun _ => bot_le)
    fun n => measure_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  refine absurd hω (not_lt.2 ?_)
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hε.le fun θ => ?_
  have h := hcon θ θ.2
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_sub_comm, hG]
  exact h

end Limit


/-! ### Non-vacuity: the independence copula on the unit square -/

section Example

open RandomEmpirical ProbabilityTheory

/-- The uniform law on `[0, 1]²`: two independent uniform coordinates. -/
noncomputable def copulaUnifSquare : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Icc 0 1)

private theorem isProbabilityMeasure_restrict_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

instance isProbabilityMeasure_copulaUnifSquare : IsProbabilityMeasure copulaUnifSquare := by
  have := isProbabilityMeasure_restrict_unitInterval
  unfold copulaUnifSquare
  infer_instance

/-- The derivative `DC(θ) = θ₀ e₁* + θ₁ e₀*` of the independence copula `C₀(θ) = θ₀θ₁`. -/
noncomputable def indepCopulaFDeriv (θ : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  θ 0 • ContinuousLinearMap.proj 1 + θ 1 • ContinuousLinearMap.proj 0

private theorem restrict_unitInterval_apply {S : Set ℝ} (hS : S ⊆ Icc 0 1) :
    (volume : Measure ℝ).restrict (Icc 0 1) S = volume S := by
  rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.2 hS]

private theorem restrict_unitInterval_real_Iic {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((volume : Measure ℝ).restrict (Icc 0 1)).real (Iic t) = t := by
  have h : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · intro h; exact ⟨h.2.1, h.1⟩
    · intro h; exact ⟨h.2, h.1, h.2.trans ht.2⟩
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, h, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal ht.1]

/-- The marginal distribution functions of `copulaUnifSquare`. -/
private theorem unifSquare_real_coord_le (j : Fin 2) (c : ℝ) :
    copulaUnifSquare.real {y | y j ≤ c} =
      ((volume : Measure ℝ).restrict (Icc 0 1)).real (Iic c) := by
  have := isProbabilityMeasure_restrict_unitInterval
  have hset : {y : Fin 2 → ℝ | y j ≤ c} = Set.univ.pi (update (fun _ => univ) j (Iic c)) := by
    ext y
    simp only [mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [update_of_ne hi]
    · intro h
      simpa using h j
  rw [measureReal_def, measureReal_def, hset, copulaUnifSquare, Measure.pi_pi]
  fin_cases j <;> simp [Fin.prod_univ_two, update]

private theorem margCdf_unifSquare {x : Fin 2 → ℝ} (j : Fin 2) (hx : x j ∈ Icc (0 : ℝ) 1) :
    margCdf copulaUnifSquare x j = x j := by
  show copulaUnifSquare.real {y | y j ≤ x j} = x j
  rw [unifSquare_real_coord_le, restrict_unitInterval_real_Iic hx]

/-- The copula of `copulaUnifSquare` is the independence copula: `C₀(θ) = P(η₀(X) ≤ θ) = θ₀θ₁`. -/
theorem copulaUnifSquare_copula {θ : Fin 2 → ℝ} (hθ : θ ∈ piUnitCube (Fin 2)) :
    θ 0 * θ 1 = copulaUnifSquare.real {x | margCdf copulaUnifSquare x ≤ θ} := by
  have := isProbabilityMeasure_restrict_unitInterval
  have hθ' := mem_piUnitCube.1 hθ
  set F : ℝ → ℝ := fun t => ((volume : Measure ℝ).restrict (Icc 0 1)).real (Iic t) with hFdef
  have hF1 : ∀ t ∈ Icc (0 : ℝ) 1, F t = t := fun t ht => restrict_unitInterval_real_Iic ht
  have hlev : ∀ s ∈ Icc (0 : ℝ) 1,
      (volume : Measure ℝ).restrict (Icc 0 1) {t | F t ≤ s} = ENNReal.ofReal s := by
    intro s hs
    have h : {t | F t ≤ s} ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨h, h0, h1⟩
        rw [hF1 t ⟨h0, h1⟩] at h
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        have h1 : t ≤ 1 := h.trans hs.2
        exact ⟨by rw [hF1 t ⟨h0, h1⟩]; exact h, h0, h1⟩
    rw [Measure.restrict_apply' measurableSet_Icc, h, Real.volume_Icc, sub_zero]
  have hset : {x : Fin 2 → ℝ | margCdf copulaUnifSquare x ≤ θ} =
      Set.univ.pi fun j => {t | F t ≤ θ j} := by
    ext x
    simp only [mem_ofPred_eq, Set.mem_univ_pi, Pi.le_def]
    refine forall_congr' fun j => ?_
    show copulaUnifSquare.real {y | y j ≤ x j} ≤ θ j ↔ F (x j) ≤ θ j
    rw [unifSquare_real_coord_le]
  rw [hset, measureReal_def, copulaUnifSquare, Measure.pi_pi, Fin.prod_univ_two, hlev _ (hθ' 0),
    hlev _ (hθ' 1), ENNReal.toReal_mul, ENNReal.toReal_ofReal (hθ' 0).1,
    ENNReal.toReal_ofReal (hθ' 1).1]

theorem hasFDerivAt_indepCopula (θ : Fin 2 → ℝ) :
    HasFDerivAt (fun θ : Fin 2 → ℝ => θ 0 * θ 1) (indepCopulaFDeriv θ) θ :=
  (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) θ).mul (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) θ)

theorem continuous_indepCopulaFDeriv : Continuous indepCopulaFDeriv :=
  ((continuous_apply 0).smul continuous_const).add ((continuous_apply 1).smul continuous_const)

/-- The midpoint `(1/2, 1/2)` of the unit square. -/
noncomputable def copulaSquareMid : piUnitCube (Fin 2) :=
  ⟨fun _ => 1 / 2, mem_piUnitCube.2 fun _ => ⟨by norm_num, by norm_num⟩⟩

private theorem restrict_unitInterval_ne_zero {a b : ℝ} (hab : a < b) (h0 : 0 ≤ a)
    (h1 : b ≤ 1) : (volume : Measure ℝ).restrict (Icc 0 1) (Ioc a b) ≠ 0 := by
  rw [restrict_unitInterval_apply (show Ioc a b ⊆ Icc 0 1 from
    fun t ht => ⟨h0.trans ht.1.le, ht.2.trans h1⟩),
    Real.volume_Ioc]
  exact (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- **The limit is not degenerate**: for the independence copula, the variance
`cov_P(f_θ ∘ η₀, f_θ ∘ η₀)` of the limit at `θ = (1/2, 1/2)` is not zero. (`f_θ ∘ η₀` is `0` on
`(0, 1/2]²` and `−1/2` on `(0, 1/2] × (1/2, 1]`, both of probability `1/4`.) -/
theorem covariance_indepCopula_ne_zero :
    cov[fun x => orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid
        (margCdf copulaUnifSquare x),
      fun x => orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid
        (margCdf copulaUnifSquare x);
      copulaUnifSquare] ≠ 0 := by
  have := isProbabilityMeasure_restrict_unitInterval
  set f : (Fin 2 → ℝ) → ℝ :=
    fun x => orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid (margCdf copulaUnifSquare x)
    with hfdef
  have hfm : Measurable f :=
    (measurable_orthantCopulaInfluence indepCopulaFDeriv _).comp (measurable_margCdf _)
  have hf2 : MemLp f 2 copulaUnifSquare := by
    refine MemLp.of_bound hfm.aestronglyMeasurable
      (1 + ∑ j, |indepCopulaFDeriv copulaSquareMid (Pi.single j 1)|)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    show |orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid (margCdf copulaUnifSquare x)| ≤ _
    unfold orthantCopulaInfluence
    refine (abs_sub _ _).trans (add_le_add (abs_indicator_one_le_one' _ _) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le_one' _ _)
  -- the two rectangles
  set A : Set (Fin 2 → ℝ) := Set.univ.pi fun j => if j = 0 then Ioc 0 (1 / 2) else Ioc (1 / 2) 1
  set B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Ioc 0 (1 / 2)
  have hA : copulaUnifSquare A ≠ 0 := by
    have e0 : (if (0 : Fin 2) = 0 then Ioc (0 : ℝ) (1 / 2) else Ioc (1 / 2) 1) =
        Ioc 0 (1 / 2) := by simp
    have e1 : (if (1 : Fin 2) = 0 then Ioc (0 : ℝ) (1 / 2) else Ioc (1 / 2) 1) =
        Ioc (1 / 2) 1 := by simp
    rw [copulaUnifSquare, Measure.pi_pi, Fin.prod_univ_two, e0, e1]
    exact mul_ne_zero (restrict_unitInterval_ne_zero (by norm_num) le_rfl (by norm_num))
      (restrict_unitInterval_ne_zero (by norm_num) (by norm_num) le_rfl)
  have hB : copulaUnifSquare B ≠ 0 := by
    rw [copulaUnifSquare, Measure.pi_pi, Fin.prod_univ_two]
    exact mul_ne_zero (restrict_unitInterval_ne_zero (by norm_num) le_rfl (by norm_num))
      (restrict_unitInterval_ne_zero (by norm_num) le_rfl (by norm_num))
  have hmarg : ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Icc (0 : ℝ) 1) → margCdf copulaUnifSquare x = x :=
    fun x hx => funext fun j => margCdf_unifSquare j (hx j)
  have hfA : ∀ x ∈ A, f x = -(1 / 2) := by
    intro x hx
    rw [Set.mem_univ_pi] at hx
    have h0 : x 0 ∈ Ioc (0 : ℝ) (1 / 2) := by simpa using hx 0
    have h1 : x 1 ∈ Ioc (1 / 2 : ℝ) 1 := by simpa using hx 1
    have hx' : ∀ j, x j ∈ Icc (0 : ℝ) 1 := Fin.forall_fin_two.2
      ⟨⟨h0.1.le, h0.2.trans (by norm_num)⟩, ⟨by linarith [h1.1], h1.2⟩⟩
    simp only [hfdef, hmarg x hx', orthantCopulaInfluence, Fin.sum_univ_two, indepCopulaFDeriv,
      copulaSquareMid]
    have hnot : x ∉ Iic fun _ : Fin 2 => (1 / 2 : ℝ) := fun h => by
      have := h 1
      linarith [h1.1]
    rw [indicator_of_notMem hnot, indicator_of_mem (show x 0 ∈ Iic (1 / 2 : ℝ) from h0.2),
      indicator_of_notMem (show x 1 ∉ Iic (1 / 2 : ℝ) from not_le.2 h1.1)]
    norm_num [Pi.single_apply]
  have hfB : ∀ x ∈ B, f x = 0 := by
    intro x hx
    rw [Set.mem_univ_pi] at hx
    have h0 := hx 0
    have h1 := hx 1
    have hx' : ∀ j, x j ∈ Icc (0 : ℝ) 1 := fun j =>
      ⟨(hx j).1.le, (hx j).2.trans (by norm_num)⟩
    simp only [hfdef, hmarg x hx', orthantCopulaInfluence, Fin.sum_univ_two, indepCopulaFDeriv,
      copulaSquareMid]
    have hin : x ∈ Iic fun _ : Fin 2 => (1 / 2 : ℝ) := fun j => (hx j).2
    rw [indicator_of_mem hin, indicator_of_mem (show x 0 ∈ Iic (1 / 2 : ℝ) from h0.2),
      indicator_of_mem (show x 1 ∈ Iic (1 / 2 : ℝ) from h1.2)]
    norm_num [Pi.single_apply]
  intro hcov
  rw [covariance_self hfm.aemeasurable] at hcov
  have hae := ae_eq_integral_of_variance_eq_zero hf2 hcov
  have hnull := ae_iff.1 hae
  have hexA : ∃ x ∈ A, f x = copulaUnifSquare[f] := by
    by_contra h
    push Not at h
    exact hA (measure_mono_null (fun x hx => h x hx) hnull)
  have hexB : ∃ x ∈ B, f x = copulaUnifSquare[f] := by
    by_contra h
    push Not at h
    exact hB (measure_mono_null (fun x hx => h x hx) hnull)
  obtain ⟨a, ha, hfa⟩ := hexA
  obtain ⟨b, hb, hfb⟩ := hexB
  rw [hfA a ha] at hfa
  rw [hfB b hb] at hfb
  linarith

/-- **Non-vacuity of `exists_weakConv_copulaOrthant_gaussian`** with a non-degenerate limit: for
the uniform law on `[0, 1]²` (the independence copula `C₀(θ) = θ₀θ₁`, `DC(θ) = θ₀e₁* + θ₁e₀*`),
the copula process `√n(Ĉₙ − C₀)` converges weakly in `ℓ^∞([0, 1]²)` to a tight centered Gaussian
law `ν` with covariance `cov_P(f_s ∘ η₀, f_t ∘ η₀)`, and the variance at `(1/2, 1/2)` is not
zero. -/
theorem exists_weakConv_copulaOrthant_gaussian_unifSquare :
    ∃ ν : Measure (LInf (piUnitCube (Fin 2))), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (piUnitCube (Fin 2))), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      IsCenteredGaussianProcess (fun θ (z : LInf (piUnitCube (Fin 2))) => z θ)
        (fun s t => cov[fun x => orthantCopulaInfluence indepCopulaFDeriv s
            (margCdf copulaUnifSquare x),
          fun x => orthantCopulaInfluence indepCopulaFDeriv t (margCdf copulaUnifSquare x);
          copulaUnifSquare]) ν ∧
      (∃ G : ℕ → (ℕ → Fin 2 → ℝ) → LInf (piUnitCube (Fin 2)), ∀ n ω (θ : piUnitCube (Fin 2)),
        G n ω θ = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n, (Iic (θ : Fin 2 → ℝ)).indicator
          (1 : (Fin 2 → ℝ) → ℝ) (margEmpCdf (fun i : Fin n => canonSample i ω)
            (canonSample k ω)) - (θ : Fin 2 → ℝ) 0 * (θ : Fin 2 → ℝ) 1)) ∧
      (∀ G : ℕ → (ℕ → Fin 2 → ℝ) → LInf (piUnitCube (Fin 2)),
        (∀ n ω (θ : piUnitCube (Fin 2)), G n ω θ = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          (Iic (θ : Fin 2 → ℝ)).indicator (1 : (Fin 2 → ℝ) → ℝ)
            (margEmpCdf (fun i : Fin n => canonSample i ω) (canonSample k ω)) -
              (θ : Fin 2 → ℝ) 0 * (θ : Fin 2 → ℝ) 1)) →
        WeakConv (fun _ : ℕ => canonLaw copulaUnifSquare) G atTop ν) ∧
      cov[fun x => orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid
          (margCdf copulaUnifSquare x),
        fun x => orthantCopulaInfluence indepCopulaFDeriv copulaSquareMid
          (margCdf copulaUnifSquare x);
        copulaUnifSquare] ≠ 0 := by
  obtain ⟨ν, hν, hνt, hGP, -, -, -, hG, hw⟩ :=
    exists_weakConv_copulaOrthant_gaussian copulaUnifSquare (C₀ := fun θ => θ 0 * θ 1)
      (fun θ hθ => copulaUnifSquare_copula hθ)
      (fun θ _ => (hasFDerivAt_indepCopula θ).hasFDerivWithinAt)
      continuous_indepCopulaFDeriv.continuousOn
  exact ⟨ν, hν, hνt, hGP, hG, hw, covariance_indepCopula_ne_zero⟩

end Example

end EmpiricalProcess
