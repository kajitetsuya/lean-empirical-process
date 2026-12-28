/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.BernoulliProcess.Estimates
import EmpiricalProcess.Maximal.GenericChainingPartitions
import EmpiricalProcess.Maximal.SubGaussian
import EmpiricalProcess.Maximal.RademacherChainingLp

/-!
# Bernoulli processes and the `γ₂` functional

The Fernique–Talagrand estimate (display (1) of [BL14], p. 1168) and its use in the easy
direction of the Bernoulli conjecture (p. 1169), in the setting of
`EmpiricalProcess.BernoulliProcess.Basic`.

* [BL14] W. Bednorz and R. Latała (2014), On the boundedness of Bernoulli processes,
  *Ann. of Math.* 180(3), 1167–1203.

For `T ⊆ ℝⁿ` with the `ℓ²` distance, display (1) of [BL14] reads
`γ₂(T, d₂)/L ≤ g(T) ≤ L γ₂(T, d₂)`. The upper half is the generic chaining bound (Fernique,
Talagrand); the lower half is Talagrand's majorizing measure theorem, which [BL14] cites
without proof.

## The functional `γ₂`

`gammaTwo T` is the library's generic chaining functional `γ_p` with `p = 2`
(`EmpiricalProcess.gammaFunctional`, after van der Vaart and Wellner (2023), *Weak Convergence
and Empirical Processes*, 2nd ed., p. 160) for the set `T` with the `ℓ²` distance. It is the
infimum over nested partitions with at most `e^{2ʲ} − 1` sets at level `j` of
`sup_{t ∈ T} ∑ⱼ 2^{j/2} Δ₂(Aⱼ(t))`. [BL14] (p. 1168) uses admissible partitions with
`A₀ = {T}` and `|Aⱼ| ≤ 2^{2ʲ}`; since `2^{2ʲ} ≤ e^{2ʲ} − 1` for `j ≥ 1` and both force one set
at level `0`, every admissible sequence of [BL14] is admissible here, so `gammaTwo T` is at
most the `γ₂(T, d₂)` of [BL14]. The two are equivalent up to universal constants.

## Main declarations

* `gammaFunctional_mono`: `γ_p` is monotone under inclusion of sets;
  `gammaFunctional_lt_top_of_finite`, `gammaTwo_lt_top`: it is finite on finite sets.
* `hasSubgaussianMGF_gaussProc`, `isSubGaussianProcess_eucGaussProc`: the canonical Gaussian
  process `G_t = ∑ᵢ tᵢ gᵢ` is sub-Gaussian for the `ℓ²` distance.
* `gaussianG_le_gammaTwo`: the upper half of display **(1)** of [BL14] (p. 1168),
  `g(T) ≤ 2160 γ₂(T)`, proved from the library's generic chaining bound (van der Vaart and
  Wellner (2023), Theorem 2.2.14, in its `γ_p` form `genericChaining_psiExp_gammaFunctional`)
  and the `ψ₂`-to-`L¹` moment bound; `gaussianG_lt_top`: hence `g(T) < ∞` for finite `T`.
* `bernoulliB_le_lOneSup_add_gammaTwo`: the easy direction of the characterization in the
  `γ₂` form of [BL14], p. 1169: `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) · 2160 · γ₂(T₂)` whenever
  `T ⊆ T₁ + T₂`.
* `MajorizingMeasureLowerBound L`: the lower half of display (1) (Talagrand's majorizing
  measure theorem), for finite sets, as a `Prop`. It is proved with `L = 21000` in
  `EmpiricalProcess.BernoulliProcess.GaussianGammaTwo` (`majorizingMeasureLowerBound`).
* `exists_decomposition_gammaTwo_le`: Theorem 1.1 of [BL14] in its `γ₂` form
  (`T ⊆ T₁ + T₂`, `sup_{T₁} ‖t‖₁ ≤ L b(T)`, `γ₂(T₂) ≤ L' L b(T)`) for finite `T`, with
  finite `T₁, T₂`, conditional on `BernoulliConjecture L` and
  `MajorizingMeasureLowerBound L'`; `exists_decomposition_gammaTwo_le_of_bernoulliConjecture`
  in `EmpiricalProcess.BernoulliProcess.GaussianGammaTwo` removes the second hypothesis.

## Deviations from [BL14]

* `γ₂` is the library's functional (see above), which is at most that of [BL14]; the upper
  bound proved here is therefore the stronger form, and the hypothesis
  `MajorizingMeasureLowerBound` is implied by Talagrand's theorem with the functional of [BL14].
* The constant `2160` is explicit; [BL14] writes a universal `L`.
* The lower half of (1) is stated only for finite sets, the case needed for finite `T`.
-/

namespace EmpiricalProcess

open scoped ENNReal

/-! ### Monotonicity and finiteness of `γ_p` -/

/-- `γ_p(A, d) ≤ γ_p(B, d)` for `A ⊆ B`: restrict the partitions of `B` to `A`. -/
theorem gammaFunctional_mono {E : Type*} [PseudoEMetricSpace E] {A B : Set E} (hAB : A ⊆ B)
    (p : ℝ) : gammaFunctional A p ≤ gammaFunctional B p := by
  unfold gammaFunctional
  refine le_iInf fun c ↦ le_iInf fun hnest ↦ le_iInf fun hcard ↦ ?_
  let c' : ℕ → A → ℕ := fun j a ↦ c j (Set.inclusion hAB a)
  refine iInf_le_of_le c' (iInf_le_of_le (fun j s t h ↦ hnest j _ _ h)
    (iInf_le_of_le (fun j ↦ le_trans ?_ (hcard j)) ?_))
  · have hr : Set.range (c' j) ⊆ Set.range (c j) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    exact_mod_cast Set.encard_le_encard hr
  · refine iSup_le fun a ↦ le_iSup_of_le (Set.inclusion hAB a)
      (tsum_le_tsum fun j ↦ ?_)
    gcongr
    have hiso : Isometry (Set.inclusion hAB) := fun x y ↦ rfl
    rw [← hiso.ediam_image]
    exact Metric.ediam_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs)

/-- `γ_p(T, d) < ∞` for a finite pseudo-metric space: use the trivial partition up to level
`k = |T|` and the partition into points from then on. -/
theorem gammaFunctional_lt_top_of_finite {E : Type*} [PseudoMetricSpace E] [Finite E]
    (p : ℝ) : gammaFunctional E p < ⊤ := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  set f : E → ℕ := fun t ↦ (e t : ℕ) with hf
  have hfinj : Function.Injective f := fun s t h ↦ e.injective (Fin.ext h)
  set c : ℕ → E → ℕ := fun j t ↦ if j < k then 0 else f t with hc
  have hexp : ∀ j : ℕ, (2 : ℝ) ^ j ≤ Real.exp (2 ^ j) - 1 := fun j ↦ by
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ j)]
  have hnest : ∀ j s t, c (j + 1) s = c (j + 1) t → c j s = c j t := by
    intro j s t h
    by_cases hj : j + 1 < k
    · simp [hc, show j < k by omega]
    · have hst : s = t := by
        simp only [hc, hj, ↓reduceIte] at h
        exact hfinj h
      rw [hst]
  have hcard : ∀ j, ((Set.range (c j)).encard : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 ^ j) - 1) := by
    intro j
    by_cases hj : j < k
    · have hsub : Set.range (c j) ⊆ {0} := by
        rintro _ ⟨t, rfl⟩; simp [hc, hj]
      have h1 : (Set.range (c j)).encard ≤ 1 :=
        (Set.encard_le_encard hsub).trans (by simp)
      calc ((Set.range (c j)).encard : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal ((one_le_pow₀ (by norm_num)).trans (hexp j))
    · have h1 : (Set.range (c j)).encard ≤ k := by
        rw [← Set.image_univ]
        refine (Set.encard_image_le _ _).trans ?_
        rw [Set.encard_univ, ENat.card_congr e]
        simp
      have hk0 : k < 2 ^ k := by
        exact Nat.lt_two_pow_self
      have hk : k ≤ 2 ^ j := hk0.le.trans (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hj))
      have h2 : (k : ℝ) ≤ 2 ^ j := by exact_mod_cast hk
      calc ((Set.range (c j)).encard : ℝ≥0∞) ≤ ((k : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
        _ = ENNReal.ofReal k := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal (h2.trans (hexp j))
  have hdiam : Metric.ediam (Set.univ : Set E) ≠ ⊤ :=
    Metric.isBounded_iff_ediam_ne_top.1 Set.finite_univ.isBounded
  unfold gammaFunctional
  refine lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le hnest (iInf_le_of_le hcard le_rfl))) ?_
  refine lt_of_le_of_lt (iSup_le fun t ↦ ?_ :
    _ ≤ ∑ j ∈ Finset.range k, Metric.ediam (Set.univ : Set E) *
      ENNReal.ofReal (2 ^ ((j : ℝ) / p))) ?_
  · rw [tsum_eq_sum (s := Finset.range k)]
    · exact Finset.sum_le_sum fun j _ ↦ by gcongr; exact Set.subset_univ _
    · intro j hj
      have hj' : ¬ j < k := by simpa using hj
      have hsing : {s | c j s = c j t} = {t} := by
        ext s
        simp only [hc, hj', ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ hfinj h, fun h ↦ h ▸ rfl⟩
      rw [hsing, Metric.ediam_singleton, zero_mul]
  · exact ENNReal.sum_lt_top.2 fun j _ ↦
      ENNReal.mul_lt_top hdiam.lt_top ENNReal.ofReal_lt_top

end EmpiricalProcess

namespace EmpiricalProcess.BernoulliProcess

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Pointwise

/-! ### The canonical Gaussian process is sub-Gaussian -/

variable {n : ℕ}

theorem hasSubgaussianMGF_coord (i : Fin n) :
    HasSubgaussianMGF (fun g : Fin n → ℝ ↦ g i) 1 (stdGaussianPi n) := by
  have hid : HasSubgaussianMGF id 1 (gaussianReal 0 1) :=
    ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ by simp [mgf_id_gaussianReal]⟩
  have hmap : (stdGaussianPi n).map (fun g ↦ g i) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
  rw [← hmap] at hid
  exact HasSubgaussianMGF.of_map (μ := stdGaussianPi n) (Y := fun g : Fin n → ℝ ↦ g i)
    (measurable_pi_apply i).aemeasurable hid

/-- `G_c = ∑ᵢ cᵢ gᵢ` has a sub-Gaussian moment generating function with variance proxy
`∑ᵢ cᵢ²`. -/
theorem hasSubgaussianMGF_gaussProc (c : Fin n → ℝ) :
    HasSubgaussianMGF (fun g ↦ gaussProc c g) (∑ i, (c i ^ 2).toNNReal)
      (stdGaussianPi n) := by
  have hind : iIndepFun (fun i (g : Fin n → ℝ) ↦ c i * g i) (stdGaussianPi n) :=
    iIndepFun_pi (μ := fun _ ↦ gaussianReal 0 1) (X := fun i x ↦ c i * x) fun i ↦ by fun_prop
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind (s := univ) fun i _ ↦
    (hasSubgaussianMGF_coord i).const_mul (c i)
  have hv : ∑ i ∈ univ, ((⟨c i ^ 2, sq_nonneg (c i)⟩ : ℝ≥0) * 1) = ∑ i, (c i ^ 2).toNNReal :=
    Finset.sum_congr rfl fun i _ ↦ by ext; simp [sq_nonneg]
  convert h using 1 <;> first | exact hv.symm | rfl

/-- Gaussian tail bound: `P(|∑ᵢ cᵢ gᵢ| > x) ≤ 2 exp(−x² / (2 ∑ᵢ cᵢ²))`. -/
theorem measure_lt_abs_gaussProc_le (c : Fin n → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    stdGaussianPi n {g | x < |gaussProc c g|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ∑ i, c i ^ 2))) := by
  set h := hasSubgaussianMGF_gaussProc c
  have hcc : ((∑ i, (c i ^ 2).toNNReal : ℝ≥0) : ℝ) = ∑ i, c i ^ 2 := by
    simp [NNReal.coe_sum, sq_nonneg]
  have h1 := h.measure_ge_le hx
  have h2 := h.neg.measure_ge_le hx
  rw [hcc] at h1 h2
  have hsub : {g | x < |gaussProc c g|} ⊆
      {g | x ≤ gaussProc c g} ∪ {g | x ≤ (-(fun g ↦ gaussProc c g)) g} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Set.mem_union] at hg ⊢
    rcases le_total 0 (gaussProc c g) with h0 | h0
    · left; rw [abs_of_nonneg h0] at hg; exact hg.le
    · right; rw [abs_of_nonpos h0] at hg; exact hg.le
  calc stdGaussianPi n {g | x < |gaussProc c g|}
      ≤ stdGaussianPi n {g | x ≤ gaussProc c g} +
          stdGaussianPi n {g | x ≤ (-(fun g ↦ gaussProc c g)) g} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal ((stdGaussianPi n).real {g | x ≤ gaussProc c g}) +
          ENNReal.ofReal ((stdGaussianPi n).real {g | x ≤ (-(fun g ↦ gaussProc c g)) g}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * ∑ i, c i ^ 2))) +
          ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * ∑ i, c i ^ 2))) := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        ring_nf

/-- The canonical Gaussian process indexed by a set `A` of Euclidean vectors:
`G_u = ∑ᵢ uᵢ gᵢ`. -/
noncomputable def eucGaussProc (A : Set (EuclideanSpace ℝ (Fin n))) (u : A)
    (g : Fin n → ℝ) : ℝ :=
  ∑ i, (u : EuclideanSpace ℝ (Fin n)) i * g i

theorem eucGaussProc_sub (A : Set (EuclideanSpace ℝ (Fin n))) (s t : A) (g : Fin n → ℝ) :
    eucGaussProc A s g - eucGaussProc A t g =
      gaussProc (fun i ↦ (s : EuclideanSpace ℝ (Fin n)) i - (t : EuclideanSpace ℝ (Fin n)) i)
        g := by
  simp [eucGaussProc, gaussProc, sub_mul, Finset.sum_sub_distrib]

theorem measurable_eucGaussProc (A : Set (EuclideanSpace ℝ (Fin n))) (u : A) :
    Measurable (eucGaussProc A u) := by
  unfold eucGaussProc
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _

/-- The canonical Gaussian process is sub-Gaussian for the `ℓ²` distance, in the sense of
van der Vaart and Wellner (2023), p. 151. -/
theorem isSubGaussianProcess_eucGaussProc (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsSubGaussianProcess (eucGaussProc A) (stdGaussianPi n) := by
  intro s t x hx
  set c : Fin n → ℝ :=
    fun i ↦ (s : EuclideanSpace ℝ (Fin n)) i - (t : EuclideanSpace ℝ (Fin n)) i with hc
  have hset : {g | x < |eucGaussProc A s g - eucGaussProc A t g|} =
      {g | x < |gaussProc c g|} := by
    ext g; simp only [Set.mem_ofPred_eq, eucGaussProc_sub, hc]
  rw [hset]
  have hdist : edist s t = ENNReal.ofReal √(∑ i, c i ^ 2) := by
    show edist (s : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin n)) = _
    rw [edist_dist, EuclideanSpace.dist_eq]
    simp [hc, Real.dist_eq, sq_abs]
  set q := ∑ i, c i ^ 2 with hq
  rcases (sum_nonneg fun i _ ↦ sq_nonneg (c i) : 0 ≤ q).eq_or_lt with hq0 | hqpos
  · have hc0 : ∀ i, c i = 0 := fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).1 hq0.symm i
        (mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hempty : {g | x < |gaussProc c g|} = ∅ := by
      ext g
      simp [gaussProc, hc0, not_lt.2 hx.le]
    rw [hempty, measure_empty]
    exact zero_le
  · have hd0 : edist s t ≠ 0 := by
      rw [hdist]; exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hqpos)).ne'
    simp only [subGaussianTail, hd0, ↓reduceIte]
    rw [hdist, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt hqpos.le]
    exact measure_lt_abs_gaussProc_le c x hx.le

/-! ### The upper half of display (1) -/

/-- `γ₂(T, d₂)` for `T ⊆ ℝⁿ`: the library's generic chaining functional `γ_p` with `p = 2`
(van der Vaart and Wellner 2023, p. 160) for `T` with the `ℓ²` distance. It is at most the
`γ₂(T, d₂)` of [BL14], p. 1168 (see the module docstring). -/
noncomputable def gammaTwo (T : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  gammaFunctional (WithLp.toLp 2 '' T : Set (EuclideanSpace ℝ (Fin n))) 2

theorem gammaTwo_mono {S T : Set (Fin n → ℝ)} (h : S ⊆ T) : gammaTwo S ≤ gammaTwo T :=
  gammaFunctional_mono (Set.image_mono h) 2

theorem gammaTwo_lt_top {T : Set (Fin n → ℝ)} (hT : T.Finite) : gammaTwo T < ⊤ := by
  have : Finite (WithLp.toLp 2 '' T : Set (EuclideanSpace ℝ (Fin n))) :=
    (hT.image _).to_subtype
  exact gammaFunctional_lt_top_of_finite 2

theorem integrable_gaussProc (t : Fin n → ℝ) :
    Integrable (fun g ↦ gaussProc t g) (stdGaussianPi n) :=
  integrable_finsetSum _ fun i _ ↦ (integrable_coord i).const_mul (t i)

theorem integral_gaussProc (t : Fin n → ℝ) : ∫ g, gaussProc t g ∂(stdGaussianPi n) = 0 := by
  simp only [gaussProc]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_coord i).const_mul (t i)]
  simp [integral_const_mul, integral_coord]

/-- The upper half of display **(1)** of [BL14] (p. 1168), for finite sets:
`E max_{t ∈ F} G_t ≤ 2160 γ₂(F)`. Proof: the library's generic chaining bound in `γ_p` form
(van der Vaart and Wellner (2023), Theorem 2.2.14, as `genericChaining_psiExp_gammaFunctional`)
gives `‖sup_{s,t} |G_s − G_t|‖_{ψ₂} ≤ 360 √6 γ₂(F)` for the sub-Gaussian process `G`, and
`E Y ≤ 2 (2e)^{−1/2} ‖Y‖_{ψ₂}`. -/
theorem ofReal_finSupMean_gauss_le (F : Finset (Fin n → ℝ)) :
    ENNReal.ofReal (finSupMean (stdGaussianPi n) gaussProc F) ≤
      2160 * gammaTwo (F : Set (Fin n → ℝ)) := by
  by_cases hF : F.Nonempty
  swap
  · simp [finSupMean, hF]
  set A : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' (F : Set (Fin n → ℝ)) with hA
  obtain ⟨t₀, ht₀⟩ := hF
  have hu₀ : WithLp.toLp 2 t₀ ∈ A := Set.mem_image_of_mem _ ht₀
  have : Nonempty A := ⟨⟨_, hu₀⟩⟩
  have : Finite A := (F.finite_toSet.image _).to_subtype
  set μ := stdGaussianPi n
  set X := eucGaussProc A
  have hX : ∀ u, AEMeasurable (X u) μ := fun u ↦ (measurable_eucGaussProc A u).aemeasurable
  have hinc : ∀ s t : A, orliczNorm (psiExp 2) (fun ω ↦ X s ω - X t ω) μ ≤
      ((NNReal.sqrt 6 : ℝ≥0) : ℝ≥0∞) * edist s t :=
    fun s t ↦ (isSubGaussianProcess_eucGaussProc A).orliczNorm_sub_le hX s t
  have hsep : (fun ω ↦ ⨆ s : A, ⨆ t : A, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
      fun ω ↦ ⨆ s ∈ (Set.univ : Set A), ⨆ t ∈ (Set.univ : Set A), ‖X s ω - X t ω‖ₑ :=
    Filter.Eventually.of_forall fun ω ↦ le_of_eq (by simp)
  have hO := genericChaining_psiExp_gammaFunctional one_le_two μ X hX (NNReal.sqrt 6) hinc
    Set.univ (Set.to_countable _) hsep
  have hL := lintegral_rpow_le_of_orliczNormENN_psiExp_le two_pos hO one_pos
  simp only [ENNReal.rpow_one] at hL
  -- the pointwise bound `max_F G − G_{t₀} ≤ sup_{s,t} |G_s − G_t|`
  have hint : Integrable (fun g ↦ supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) μ :=
    (integrable_supLin integrable_coord ⟨t₀, ht₀⟩).sub (integrable_gaussProc t₀)
  have hnn : 0 ≤ᵐ[μ] fun g ↦ supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g :=
    Filter.Eventually.of_forall fun g ↦ sub_nonneg.2 (by
      unfold supLin gaussProc
      exact Finset.le_sup' (fun t : Fin n → ℝ ↦ ∑ i, t i * g i) ht₀)
  have hpt : ∀ g, ENNReal.ofReal (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ≤
      ⨆ s : A, ⨆ t : A, ‖X s g - X t g‖ₑ := by
    intro g
    obtain ⟨t₁, ht₁, hmax⟩ := Finset.exists_mem_eq_sup' ⟨t₀, ht₀⟩ (fun t ↦ ∑ i, t i * g i)
    have hu₁ : WithLp.toLp 2 t₁ ∈ A := Set.mem_image_of_mem _ ht₁
    refine le_trans ?_ (le_iSup_of_le ⟨_, hu₁⟩ (le_iSup_of_le ⟨_, hu₀⟩ le_rfl))
    have hXe : ∀ t (ht : WithLp.toLp 2 t ∈ A), X ⟨_, ht⟩ g = gaussProc t g := fun t ht ↦ by
      simp [X, eucGaussProc, gaussProc]
    rw [hXe, hXe, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_abs_self _))
    show F.sup' _ (fun t ↦ ∑ i, t i * g i) - gaussProc t₀ g = gaussProc t₁ g - gaussProc t₀ g
    rw [hmax]
    rfl
  have hmean : finSupMean μ gaussProc F =
      ∫ g, (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ∂μ := by
    rw [integral_sub (integrable_supLin integrable_coord ⟨t₀, ht₀⟩) (integrable_gaussProc t₀),
      integral_gaussProc, sub_zero]
    simp only [finSupMean, show F.Nonempty from ⟨t₀, ht₀⟩, ↓reduceDIte]
    rfl
  calc ENNReal.ofReal (finSupMean μ gaussProc F)
      = ∫⁻ g, ENNReal.ofReal (supLin F ⟨t₀, ht₀⟩ g - gaussProc t₀ g) ∂μ := by
        rw [hmean, ofReal_integral_eq_lintegral_ofReal hint hnn]
    _ ≤ ∫⁻ g, ⨆ s : A, ⨆ t : A, ‖X s g - X t g‖ₑ ∂μ := lintegral_mono hpt
    _ ≤ 2 * ENNReal.ofReal ((1 / 2 / Real.exp 1) ^ (1 / 2 : ℝ)) *
          (360 * ((NNReal.sqrt 6 : ℝ≥0) : ℝ≥0∞) * gammaFunctional A 2) := hL
    _ ≤ 2 * 1 * (360 * 3 * gammaFunctional A 2) := by
        gcongr
        · rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by positivity) ?_ (by norm_num))
          rw [div_le_one (Real.exp_pos 1)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        · have : NNReal.sqrt 6 ≤ 3 := by
            rw [NNReal.sqrt_le_iff_le_sq]; norm_num
          exact_mod_cast this
    _ = 2160 * gammaTwo (F : Set (Fin n → ℝ)) := by
        rw [gammaTwo, ← hA]; ring

/-- The upper half of display **(1)** of [BL14] (p. 1168): `g(T) ≤ 2160 γ₂(T)` for every
`T ⊆ ℝⁿ`, with `g(T)` by the finite-subset convention of p. 1167. -/
theorem gaussianG_le_gammaTwo (T : Set (Fin n → ℝ)) : gaussianG T ≤ 2160 * gammaTwo T :=
  iSup₂_le fun F hF ↦ (ofReal_finSupMean_gauss_le F).trans (by gcongr; exact gammaTwo_mono hF)

/-- Non-vacuity of `gaussianG_le_gammaTwo`: for finite `T` the right side is finite
(`gammaTwo_lt_top`), so the bound gives `g(T) < ∞`. -/
theorem gaussianG_lt_top {T : Set (Fin n → ℝ)} (hT : T.Finite) : gaussianG T < ⊤ :=
  (gaussianG_le_gammaTwo T).trans_lt (ENNReal.mul_lt_top (by norm_num) (gammaTwo_lt_top hT))

/-- The easy direction of the characterization of [BL14], p. 1169, in its `γ₂` form: if
`T ⊆ T₁ + T₂` then `b(T) ≤ sup_{t ∈ T₁} ‖t‖₁ + √(π/2) · 2160 · γ₂(T₂)` (the paper:
`b(T) ≤ inf {sup_{t ∈ T₁} ‖t‖₁ + L γ₂(T₂) : T ⊆ T₁ + T₂}`). -/
theorem bernoulliB_le_lOneSup_add_gammaTwo {T T₁ T₂ : Set (Fin n → ℝ)} (h : T ⊆ T₁ + T₂) :
    bernoulliB T ≤ lOneSup T₁ + ENNReal.ofReal √(Real.pi / 2) * (2160 * gammaTwo T₂) :=
  (bernoulliB_le_of_subset_add h).trans (by gcongr; exact gaussianG_le_gammaTwo T₂)

/-! ### The lower half of display (1) and the `γ₂` form of Theorem 1.1 -/

/-- The lower half of display **(1)** of [BL14] (p. 1168), `γ₂(T, d₂) ≤ L g(T)`, for finite
`T ⊆ ℝⁿ` and a constant `L` independent of `n`: Talagrand's majorizing measure theorem
(M. Talagrand (1987), Regularity of Gaussian processes, *Acta Math.* 159, 99–149; reference
[14] of [BL14]), cited without proof in [BL14]. It is true for the `γ₂` of [BL14], hence for the
smaller `gammaTwo` used here. Proved with `L = 21000` as
`BernoulliProcess.majorizingMeasureLowerBound` in
`EmpiricalProcess.BernoulliProcess.GaussianGammaTwo`.
-/
def MajorizingMeasureLowerBound (L : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Fin n → ℝ)),
    gammaTwo (F : Set (Fin n → ℝ)) ≤ ENNReal.ofReal L * gaussianG (F : Set (Fin n → ℝ))

/-- Theorem 1.1 of [BL14] (p. 1169) in the `γ₂` form of p. 1169, for finite `T`: from the
Bernoulli conjecture with constant `L` and the majorizing measure lower bound with constant
`L'` (both hypotheses), every finite `T ⊆ ℝⁿ` has a decomposition `T ⊆ T₁ + T₂` into finite
sets with `‖t‖₁ ≤ L b(T)` on `T₁` and `γ₂(T₂) ≤ L' L b(T)`. The second hypothesis holds with
`L' = 21000` (`majorizingMeasureLowerBound`, giving
`exists_decomposition_gammaTwo_le_of_bernoulliConjecture` in
`EmpiricalProcess.BernoulliProcess.GaussianGammaTwo`). The first hypothesis holds by
`bernoulliConjecture` (`EmpiricalProcess.BernoulliProcess.Conjecture`), which gives
the unconditional form `exists_finset_decomposition_gammaTwo_le`; so the theorem is not
vacuous. -/
theorem exists_decomposition_gammaTwo_le {L L' : ℝ} (hBL : BernoulliConjecture L)
    (hMM : MajorizingMeasureLowerBound L') (F : Finset (Fin n → ℝ)) :
    ∃ F₁ F₂ : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ (F₁ : Set _) + (F₂ : Set _) ∧
      (∀ t ∈ F₁, ENNReal.ofReal (lOne t) ≤
        ENNReal.ofReal L * bernoulliB (F : Set (Fin n → ℝ))) ∧
      gammaTwo (F₂ : Set (Fin n → ℝ)) ≤
        ENNReal.ofReal L' * (ENNReal.ofReal L * bernoulliB (F : Set (Fin n → ℝ))) := by
  classical
  have hfin : bernoulliB (F : Set (Fin n → ℝ)) < ∞ := by
    rw [bernoulliB_coe_finset]; exact ENNReal.ofReal_lt_top
  obtain ⟨T₁, T₂, hsub, h₁, h₂⟩ := hBL n F hfin
  have hdec : ∀ t ∈ (F : Set (Fin n → ℝ)), ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
      p.1 ∈ T₁ ∧ p.2 ∈ T₂ ∧ p.1 + p.2 = t := by
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hsub ht)
    exact ⟨(a, b), ha, hb, hab⟩
  choose! p hp1 hp2 hp3 using hdec
  refine ⟨F.image fun t ↦ (p t).1, F.image fun t ↦ (p t).2, ?_, ?_, ?_⟩
  · intro t ht
    refine Set.mem_add.mpr ⟨(p t).1, ?_, (p t).2, ?_, hp3 t ht⟩
    · simpa using ⟨t, ht, rfl⟩
    · simpa using ⟨t, ht, rfl⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    exact h₁ _ (hp1 t ht)
  · have hT₂ : ((F.image fun t ↦ (p t).2 : Finset _) : Set (Fin n → ℝ)) ⊆ T₂ := by
      intro x hx
      rw [coe_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hp2 t ht
    calc gammaTwo ((F.image fun t ↦ (p t).2 : Finset _) : Set (Fin n → ℝ))
        ≤ ENNReal.ofReal L' *
            gaussianG ((F.image fun t ↦ (p t).2 : Finset _) : Set (Fin n → ℝ)) :=
          hMM n (F.image fun t ↦ (p t).2)
      _ ≤ ENNReal.ofReal L' * gaussianG T₂ := by
          gcongr; exact expSup_mono _ _ hT₂
      _ ≤ _ := by gcongr

end EmpiricalProcess.BernoulliProcess
