/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.Exchangeable
import EmpiricalProcess.Statistics.CombinatorialCLT
import EmpiricalProcess.Donsker.CharacterizationMean
import EmpiricalProcess.Donsker.ULLN

/-!
# The exchangeable bootstrap

van der Vaart and Wellner (2023), §3.7.2 (pp. 500–503): the conditions (3.7.8) on the weights
(p. 500), Lemma 3.7.15 (p. 503), Theorem 3.7.13 (p. 501, first assertion) and Example 3.7.14
(p. 502). Page numbers are printed pages.

## Setting

For each `n` the weight vector `(Wₙ₁, …, Wₙₙ)` has a law `Q n` on `ℝⁿ`, independent of the
i.i.d. data `X₀, X₁, …` with law `P`; `Q n` is exchangeable (`IsExchangeableLaw`) when it is
invariant under permutations of the coordinates. The weighted bootstrap process is
`Ĝₙ = n^{-1/2} ∑ᵢ (Wₙᵢ − W̄ₙ) δ_{Xᵢ}` (p. 500), here `exchProc hG x w ∈ ℓ^∞(𝓕)`; it depends on the
weights only through the centered weights `ξₙᵢ = Wₙᵢ − W̄ₙ` (`centeredWeights`). Its conditional
law given the data is the image law `exchCondLaw hG (Q n) x` of `Q n`, and the book's
`sup_{h ∈ BL₁} |E_W h(Ĝₙ) − E h(c 𝔾)|` is `dBL (exchCondLaw hG (Q n) x) ν`. The wild bootstrap
`wildCondLaw` is the case of product laws (`wildCondLaw_eq_exchCondLaw`).

## Main results

* `weightedMean_le`, `lintegral_weightedMean_le`: a multiplier inequality without Rademacher
  signs, `E‖∑ ξᵢ Zᵢ‖_𝓗 ≤ 2((n₀ − 1) E‖Z₁‖_𝓗 E maxᵢ |ξᵢ| +
  E(∫₀^∞ √#{i : |ξᵢ| > t} dt) max_{n₀ ≤ k ≤ n} k^{-1/2} E‖∑_{i ≤ k} Zᵢ‖_𝓗)` for an i.i.d.
  sample `Zᵢ = δ_{Xᵢ}` and weights with any law independent of it (the layer-cake argument of
  Lemmas 2.9.1 and 3.7.7, pp. 267–268 and 499–500).
* `exists_eventually_measure_lintegral_osc_exchCondLaw_le`: conditional asymptotic
  equicontinuity of `Ĝₙ` in outer probability.
* `RankCLT`: the rank central limit theorem (Proposition A.5.3, p. 627, which the book cites
  from Hájek (1961) without proof), as a hypothesis of the theorems here; it is proved as
  `rankCLT`, and the unconditional versions of the theorems below carry the suffix
  `_unconditional` (e.g. `tendsto_measure_dBL_exchCondLaw_unconditional`).
* `tendsto_rankCharFun`, `tendsto_integral_exp_exchangeable`: **Lemma 3.7.15**, in
  characteristic-function form, given `RankCLT`.
* `ae_tendsto_dBL_exchMeanLaw`, `tendsto_measure_dBL_map_coordVec_exchCondLaw`: the conditional
  convergence of the marginals.
* `tendsto_measure_dBL_exchCondLaw`: **Theorem 3.7.13, first assertion**, given `RankCLT`;
  `exists_weakConv_and_tendsto_measure_dBL_exchCondLaw` and
  `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw` construct the limit for Donsker classes.
* The conditions (3.7.8): `lintegral_layerWeight_centeredWeights_le` (the first condition gives
  the layer condition `hlay` used here) and `tendsto_measure_exists_sq_gt` (the second gives
  `n⁻¹ maxᵢ ξₙᵢ² → 0` in probability).
* Permuted fixed weights `permWeightLaw b` (the law of `b ∘ R` for a uniform permutation `R`):
  `isExchangeableLaw_permWeightLaw`, `permWeightLaw_conditions`; the bootstrap without
  replacement and, with `k n = n − h n`, `h n → ∞`, the delete-`hₙ` jackknife
  (**Example 3.7.14**): `withoutReplacementWeights`,
  `centeredWeights_indicator_lt_eq_withoutReplacementWeights`,
  `withoutReplacementWeights_conditions`, and the non-vacuity example
  `exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine`.

## Proof route and deviations from the book

* **Equicontinuity.** The book applies the exchangeable multiplier inequality (Lemma 3.7.7)
  given the data, then Hoeffding's comparison of sampling without and with replacement
  (Proposition A.1.10) and the Efron bootstrap bound of the proof of Theorem 3.7.3. Here the
  weights are fixed first and the expectation is taken over the data: since `∑ ξᵢ = 0`,
  `∑ ξᵢ h(Xᵢ) = ∑ ξᵢ (h(Xᵢ) − Ph)` is a weighted sum of i.i.d. centered processes, and the
  layer-cake bound reduces it to the empirical processes of sizes `k ≥ n₀`, controlled by
  symmetrization (Lemma 2.3.1) and the Rademacher condition `hrad`. Exchangeability is not used
  for this half. Lemma 3.7.7 in the book's form (expectations given fixed processes `Zᵢ`, sums
  from `n₀` to `k`, measurable covers) is `outerLIntegral_exchMultiplier_fixed_le` and
  `outerLIntegral_exchMultiplier_le` (`Bootstrap/ExchangeableMultiplier.lean`); it is not used
  here.
* **Weight conditions.** The first condition of (3.7.8), `supₙ ‖Wₙ₁ − W̄ₙ‖_{2,1} < ∞`, enters
  only through `E ∫₀^∞ √#{i : |ξₙᵢ| > t} dt ≤ √n L` (`hlay`), which it implies for exchangeable
  weights (`lintegral_layerWeight_centeredWeights_le`) and which needs no exchangeability. The
  second and third conditions are assumed as stated (`hmax`, `hW2`). Nonnegativity of the
  weights and `c² > 0` are not assumed; `c² = τ² = 0` gives the degenerate limit.
* **Lemma 3.7.15.** The book assumes `āₙ = 0`, `W̄ₙ = 0`, `σ², τ² > 0`, and proves the lemma by
  almost surely convergent subsequences and Hájek's rank CLT applied given the weights. Here
  the centring is built in, the degenerate cases follow from the variance bound
  `E_R |∑ aᵢ b_{Rᵢ}| ≤ (∑ a² ∑ b²/(N − 1))^{1/2}` (`avg_abs_rankSum_le`), and the subsequence
  argument is replaced by a uniformity statement over weight vectors obtained by contradiction.
* **Class hypotheses.** As in the library's other bootstrap theorems: pointwise measurability,
  an envelope in `L₂(P)`, finite `L₂(P)`-nets and `hrad` (derived from the Donsker property in
  `exists_weakConv_and_tendsto_measure_dBL_exchCondLaw`), in place of "Donsker with `𝓕_δ` and
  `𝓕²_∞` measurable".
* **Examples.** Example 3.7.11 uses `√(n/k)` times a multinomial `(k; 1/n, …, 1/n)` vector,
  for which (3.7.8) holds with `c = 1` when `k → ∞` (`subsampleWeightLaw_conditions`, in
  `Statistics/ExchangeableBootstrapWeightLaws.lean`). Example 3.7.9 says the
  Bayesian bootstrap weights are Dirichlet `(1/n, …, 1/n)`; `Yᵢ/Ȳ` is `n` times a Dirichlet
  `(1, …, 1)` vector.

## Not formalized

* Proposition A.5.3 is not proved in this file: `RankCLT` is a hypothesis here. It is proved
  as `rankCLT`, and the theorems of this file without it carry the suffix `_unconditional`
  (e.g. `tendsto_measure_dBL_exchCondLaw_unconditional`).
* The measurability clause and the almost sure assertion of Theorem 3.7.13 are not in this
  file; they are proved in `Statistics/ExchangeableBootstrapAS.lean`
  (`ae_tendsto_dBL_exchCondLaw`, `condAsymptoticallyMeasurableAS_exchProc`,
  `condAsymptoticallyMeasurableOuterProb_exchProc`). Lemma 3.7.16
  is proved in probability (not almost surely) in
  `Statistics/ExchangeableBootstrapWeightLaws.lean`
  (`tendsto_measure_measure_wSup_centeredClass_gt`).
* The examples are not in this file. The i.i.d. weights (Example 3.7.12) and the multinomial
  weights (Example 3.7.10) are verified to satisfy the library's form of (3.7.8) (the layer
  condition in place of the first condition) in `Statistics/ExchangeableBootstrapExamples.lean`
  (`pi_exchangeableWeightConditions`, `efronWeightLaw_conditions`); the renormalized i.i.d.
  weights (Example 3.7.9) and the multinomial subsampling weights (Example 3.7.11) in
  `Statistics/ExchangeableBootstrapWeightLaws.lean` (`bayesWeightLaw_conditions`,
  `subsampleWeightLaw_conditions`). Example 3.7.9 is also covered by
  `tendsto_measure_dBL_bayesCondLaw`, by a separate argument.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Centred weights and exchangeable laws -/

section Weights

variable {n : ℕ}

/-- The centered weights `wᵢ − w̄`, `w̄ = n⁻¹ ∑ⱼ wⱼ`. -/
noncomputable def centeredWeights (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i - (n : ℝ)⁻¹ * ∑ j, w j

/-- The centered weights sum to zero. -/
theorem sum_centeredWeights (w : Fin n → ℝ) : ∑ i, centeredWeights w i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [centeredWeights, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]

/-- Centring is continuous (it is linear). -/
theorem continuous_centeredWeights : Continuous (centeredWeights (n := n)) := by
  unfold centeredWeights
  fun_prop

/-- Centring is measurable. -/
theorem measurable_centeredWeights : Measurable (centeredWeights (n := n)) :=
  continuous_centeredWeights.measurable

/-- Centring commutes with permutations of the coordinates. -/
theorem centeredWeights_comp_perm (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    centeredWeights (w ∘ σ) = centeredWeights w ∘ σ := by
  funext i
  simp only [centeredWeights, Function.comp_apply]
  congr 2
  exact Equiv.sum_comp σ w

/-- A law on `ℝⁿ` is **exchangeable** if it is invariant under every permutation of the
coordinates (§3.7.2, p. 500). -/
def IsExchangeableLaw (Q : Measure (Fin n → ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), Q.map (fun w => w ∘ σ) = Q

/-- Product laws are exchangeable. -/
theorem isExchangeableLaw_pi (R : Measure ℝ) [IsProbabilityMeasure R] :
    IsExchangeableLaw (Measure.pi fun _ : Fin n => R) := fun σ => by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => R) σ.symm
  convert h.map_eq using 2
  funext w i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Under an exchangeable law all coordinates have the same law. -/
theorem IsExchangeableLaw.map_eval {Q : Measure (Fin n → ℝ)} (hQ : IsExchangeableLaw Q)
    (i j : Fin n) : Q.map (fun w => w i) = Q.map (fun w => w j) := by
  have h := hQ (Equiv.swap j i)
  conv_rhs => rw [← h]
  rw [Measure.map_map (measurable_pi_apply j) (by fun_prop)]
  congr 1
  funext w
  simp

end Weights

/-! ### The fixed-weight multiplier inequality without signs -/

section FixedWeights

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓗 : Set (𝒳 → ℝ)}

/-- `E‖∑_{i ≤ k} Zᵢ‖_𝓗`, `Zᵢ(h) = h(Xᵢ)`, for `X₁, …, Xₖ` i.i.d. `P`. -/
noncomputable def sumMean (P : Measure 𝒳) (𝓗 : Set (𝒳 → ℝ)) (k : ℕ) : ℝ≥0∞ :=
  weightedMean P 𝓗 (fun _ : Fin k => 1)

/-- Exchangeability of an i.i.d. sample: `E‖∑_{i ∈ S} Zᵢ‖_𝓗 = E‖∑_{i ≤ #S} Zᵢ‖_𝓗`. -/
theorem lintegral_wSup_indicator (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (S : Finset (Fin n)) :
    ∫⁻ x, wSup 𝓗 (fun i => if i ∈ S then 1 else 0) x ∂Measure.pi (fun _ : Fin n => P) =
      sumMean P 𝓗 S.card := by
  have := lintegral_biSup_sum_finset (μ := P) hc hm (c := fun _ => (1 : ℝ)) (y := id)
    measurable_const measurable_id S
  rw [sumMean, weightedMean]
  refine (lintegral_congr fun x => ?_).trans this
  simp only [wSup, id]
  refine iSup_congr fun h => iSup_congr fun _ => ?_
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun i => i ∉ S) Finset.univ) fun i hi => by
    simp [(Finset.mem_filter.1 hi).2], add_zero]
  exact Finset.sum_congr rfl fun i hi => by simp [hi]

/-- `E‖∑_{i ≤ k} Zᵢ‖_𝓗 ≤ k E‖Z₁‖_𝓗`. -/
theorem sumMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) (k : ℕ) :
    sumMean P 𝓗 k ≤ k * envMean P 𝓗 := by
  have hφ : Measurable fun x : 𝒳 => ⨆ h ∈ 𝓗, ‖h x‖ₑ := measurable_biSup_enorm hc hm
  calc sumMean P 𝓗 k ≤ ∫⁻ x, ∑ j, (fun z : 𝒳 => ⨆ h ∈ 𝓗, ‖h z‖ₑ) (x j)
        ∂Measure.pi (fun _ : Fin k => P) := by
        refine lintegral_mono fun x => iSup₂_le fun h hh => ?_
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [one_mul]
        exact le_iSup₂_of_le (f := fun h _ => ‖h (x j)‖ₑ) h hh le_rfl
    _ = ∑ j : Fin k, envMean P 𝓗 := by
        rw [lintegral_finsetSum (f := fun j (x : Fin k → 𝒳) =>
          (fun z : 𝒳 => ⨆ h ∈ 𝓗, ‖h z‖ₑ) (x j)) _ fun j _ => hφ.comp (measurable_pi_apply j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (measurePreserving_eval (fun _ : Fin k => P) j).lintegral_comp hφ
    _ = k * envMean P 𝓗 := by simp

/-- **The multiplier inequality for fixed nonnegative weights, without signs** (the layer-cake
argument of the proof of Lemma 2.9.1, p. 268, for an i.i.d. sample without Rademacher signs):
`E‖∑ᵢ wᵢ Zᵢ‖_𝓗 ≤ (n₀ − 1) E‖Z₁‖_𝓗 maxᵢ |wᵢ| +
  (∫₀^∞ √#{i : |wᵢ| > t} dt) max_{n₀ ≤ k ≤ n} k^{-1/2} E‖∑_{i ≤ k} Zᵢ‖_𝓗`. -/
theorem weightedMean_le_of_nonneg (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (n₀ : ℕ) :
    weightedMean P 𝓗 w ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 * (⨆ i, ‖w i‖ₑ) +
      layerWeight w * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
        (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
    (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k with hR
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 with hC
  set M : ℝ≥0 := Finset.univ.sup fun i => ‖w i‖₊ with hM
  set N := levelCount w with hN
  have hNm : Measurable N := measurable_levelCount w
  -- the bound for each sample size
  have key : ∀ k, k ≤ n → sumMean P 𝓗 k ≤ (if 1 ≤ k then C else 0) +
      ENNReal.ofReal √(k : ℝ) * R := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [sumMean, weightedMean, wSup]
    rw [ite_eq_left_iff.2 fun h => absurd (show 1 ≤ k from hk1) h]
    by_cases hkn : n₀ ≤ k
    · have hs0 : ENNReal.ofReal √(k : ℝ) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact Real.sqrt_pos.2 (by exact_mod_cast hk1)
      refine le_add_left ?_
      calc sumMean P 𝓗 k = ENNReal.ofReal √(k : ℝ) *
            ((ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right (le_iSup₂_of_le (f := fun (k : ℕ) _ =>
            (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k) k
            (Finset.mem_Icc.2 ⟨hkn, hk⟩) le_rfl) _
    · refine le_add_right ?_
      refine (sumMean_le hc hm k).trans (mul_le_mul_left ?_ _)
      exact_mod_cast (by omega : k ≤ n₀ - 1)
  -- the joint integrand
  set F : (Fin n → 𝒳) → ℝ → ℝ≥0∞ := fun x t =>
    wSup 𝓗 (fun i => if t < w i then 1 else 0) x with hF
  have hFm : Measurable (Function.uncurry F) :=
    measurable_wSup hc hm (fun i => Measurable.ite
      (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const)
      (fun i => (measurable_pi_apply i).comp measurable_fst)
  have hFt : ∀ t, ∫⁻ x, F x t ∂Measure.pi (fun _ : Fin n => P) = sumMean P 𝓗 (N t) := by
    intro t
    rw [show N t = (Finset.univ.filter fun i => t < |w i|).card from rfl,
      ← lintegral_wSup_indicator hc hm (Finset.univ.filter fun i => t < |w i|)]
    refine lintegral_congr fun x => ?_
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and, abs_of_nonneg (hw _)]
  have hw' : w = fun i => w i * 1 := funext fun i => (mul_one _).symm
  calc weightedMean P 𝓗 w
      ≤ ∫⁻ x, (∫⁻ t in Ioi 0, F x t) ∂Measure.pi (fun _ : Fin n => P) := by
        refine lintegral_mono fun x => ?_
        have := wSup_mul_le_lintegral 𝓗 w (fun _ => 1) hw x
        rwa [← hw'] at this
    _ = ∫⁻ t in Ioi 0, sumMean P 𝓗 (N t) := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
        exact lintegral_congr fun t => hFt t
    _ ≤ ∫⁻ t in Ioi 0, ((if 1 ≤ N t then C else 0) + ENNReal.ofReal √(N t : ℝ) * R) :=
        lintegral_mono fun t => key _ (levelCount_le w t |>.trans (by simp))
    _ = (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0)) + layerWeight w * R := by
        have hs : Measurable fun t => ENNReal.ofReal √(N t : ℝ) :=
          (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp hNm
        rw [lintegral_add_right _ (hs.mul_const R), lintegral_mul_const _ hs]
        rfl
    _ ≤ C * M + layerWeight w * R := by
        refine add_le_add ?_ le_rfl
        calc (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0))
            ≤ ∫⁻ t in Ioi 0, (Iio (M : ℝ)).indicator (fun _ => C) t := by
              refine lintegral_mono fun t => ?_
              split_ifs with h1
              · obtain ⟨i, hi⟩ : ∃ i, t < |w i| := by
                  by_contra hcon
                  push Not at hcon
                  have : N t = 0 := by
                    simp only [hN, levelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    exact fun i _ => not_lt.2 (hcon i)
                  omega
                have hiM : |w i| ≤ (M : ℝ) := by
                  have := Finset.le_sup (f := fun i => ‖w i‖₊) (Finset.mem_univ i)
                  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at this
                  exact this
                rw [Set.indicator_of_mem (show t ∈ Iio (M : ℝ) from hi.trans_le hiM)]
              · exact bot_le
          _ = C * M := by
              rw [lintegral_indicator_const measurableSet_Iio,
                Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
                Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ = _ := by rw [hM, coe_finset_sup_nnnorm]

/-- `∫₀^∞ √#{i : |wᵢ| > t} dt` is monotone in `|w|`. -/
theorem layerWeight_mono {ι : Type*} [Fintype ι] {v w : ι → ℝ} (h : ∀ i, |v i| ≤ |w i|) :
    layerWeight v ≤ layerWeight w := by
  refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  exact_mod_cast Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans_le (h i)

/-- **The multiplier inequality for fixed weights, without signs**: for arbitrary real weights,
splitting `w = w⁺ − w⁻`,
`E‖∑ᵢ wᵢ Zᵢ‖_𝓗 ≤ 2 ((n₀ − 1) E‖Z₁‖_𝓗 maxᵢ |wᵢ| +
  (∫₀^∞ √#{i : |wᵢ| > t} dt) max_{n₀ ≤ k ≤ n} k^{-1/2} E‖∑_{i ≤ k} Zᵢ‖_𝓗)`
(the form of Lemma 3.7.7, p. 499, for fixed weights and an i.i.d. sample). -/
theorem weightedMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (w : Fin n → ℝ) (n₀ : ℕ) :
    weightedMean P 𝓗 w ≤ 2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 * (⨆ i, ‖w i‖ₑ) +
      layerWeight w * ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
        (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k) := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
    (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗
  obtain ⟨wp, hwp⟩ : ∃ v : Fin n → ℝ, v = fun i => max (w i) 0 := ⟨_, rfl⟩
  obtain ⟨wn, hwn⟩ : ∃ v : Fin n → ℝ, v = fun i => max (-w i) 0 := ⟨_, rfl⟩
  have hp0 : ∀ i, 0 ≤ wp i := fun i => by rw [hwp]; exact le_max_right _ _
  have hn0 : ∀ i, 0 ≤ wn i := fun i => by rw [hwn]; exact le_max_right _ _
  have hsplit : ∀ i, w i = wp i - wn i := fun i => by
    rw [hwp, hwn]; dsimp only
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hpa : ∀ i, |wp i| ≤ |w i| := fun i => by
    rw [abs_of_nonneg (hp0 i), hwp]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hna : ∀ i, |wn i| ≤ |w i| := fun i => by
    rw [abs_of_nonneg (hn0 i), hwn]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hmax : ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ |w i|) → (⨆ i, ‖v i‖ₑ) ≤ ⨆ i, ‖w i‖ₑ :=
    fun v hv => iSup_mono fun i => by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hv i)
  have hpt : ∀ x : Fin n → 𝒳, wSup 𝓗 w x ≤ wSup 𝓗 wp x + wSup 𝓗 wn x := by
    intro x
    refine iSup₂_le fun h hh => ?_
    have heq : ∑ i, w i * h (x i) = ∑ i, wp i * h (x i) + -∑ i, wn i * h (x i) := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hsplit i]; ring
    have key : ‖∑ i, w i * h (x i)‖ₑ ≤
        ‖∑ i, wp i * h (x i)‖ₑ + ‖∑ i, wn i * h (x i)‖ₑ := by
      rw [heq, ← eNorm_neg (∑ i, wn i * h (x i))]
      exact eNorm_add_le _ _
    have h1 : ‖∑ i, wp i * h (x i)‖ₑ ≤ wSup 𝓗 wp x :=
      le_iSup₂_of_le (f := fun (g : 𝒳 → ℝ) (_ : g ∈ 𝓗) => ‖∑ i, wp i * g (x i)‖ₑ) h hh le_rfl
    have h2 : ‖∑ i, wn i * h (x i)‖ₑ ≤ wSup 𝓗 wn x :=
      le_iSup₂_of_le (f := fun (g : 𝒳 → ℝ) (_ : g ∈ 𝓗) => ‖∑ i, wn i * g (x i)‖ₑ) h hh le_rfl
    exact key.trans (add_le_add h1 h2)
  have hmeas : Measurable fun x : Fin n → 𝒳 => wSup 𝓗 wp x :=
    measurable_wSup (c := fun _ => wp) hc hm (fun i => measurable_const)
      (fun i => measurable_pi_apply i)
  have hb : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → (∀ i, |v i| ≤ |w i|) →
      weightedMean P 𝓗 v ≤ C * (⨆ i, ‖w i‖ₑ) + layerWeight w * R := fun v hv0 hv =>
    (weightedMean_le_of_nonneg hc hm v hv0 n₀).trans
      (add_le_add (mul_le_mul_right (hmax v hv) _) (mul_le_mul_left (layerWeight_mono hv) _))
  calc weightedMean P 𝓗 w ≤ ∫⁻ x, (wSup 𝓗 wp x + wSup 𝓗 wn x)
        ∂Measure.pi (fun _ : Fin n => P) := lintegral_mono hpt
    _ = weightedMean P 𝓗 wp + weightedMean P 𝓗 wn := lintegral_add_left hmeas _
    _ ≤ (C * (⨆ i, ‖w i‖ₑ) + layerWeight w * R) + (C * (⨆ i, ‖w i‖ₑ) + layerWeight w * R) :=
        add_le_add (hb wp hp0 hpa) (hb wn hn0 hna)
    _ = _ := (two_mul _).symm

/-- **The multiplier inequality integrated over random weights** with an arbitrary law `Q` on
`ℝⁿ`, independent of the data: for a measurable map `ξ` of the weights,
`E‖∑ᵢ ξᵢ Zᵢ‖_𝓗 ≤ 2 ((n₀ − 1) E‖Z₁‖_𝓗 E maxᵢ |ξᵢ| +
  E(∫₀^∞ √#{i : |ξᵢ| > t} dt) max_{n₀ ≤ k ≤ n} k^{-1/2} E‖∑_{i ≤ k} Zᵢ‖_𝓗)`. -/
theorem lintegral_weightedMean_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h) {n : ℕ}
    (Q : Measure (Fin n → ℝ)) {ξ : (Fin n → ℝ) → Fin n → ℝ} (hξ : Measurable ξ) (n₀ : ℕ) :
    ∫⁻ w, weightedMean P 𝓗 (ξ w) ∂Q ≤ 2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗 *
        ∫⁻ w, ⨆ i, ‖ξ w i‖ₑ ∂Q + (∫⁻ w, layerWeight (ξ w) ∂Q) *
        ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n), (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k) := by
  set R := ⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
    (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗 k
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗
  have hmax : Measurable fun w => ⨆ i, ‖ξ w i‖ₑ :=
    Measurable.iSup fun i => ((measurable_pi_apply i).comp hξ).eNorm
  have hlay : Measurable fun w => layerWeight (ξ w) := measurable_layerWeight.comp hξ
  calc ∫⁻ w, weightedMean P 𝓗 (ξ w) ∂Q
      ≤ ∫⁻ w, 2 * (C * (⨆ i, ‖ξ w i‖ₑ) + layerWeight (ξ w) * R) ∂Q :=
        lintegral_mono fun w => weightedMean_le hc hm (ξ w) n₀
    _ = _ := by
        rw [lintegral_const_mul 2 (f := fun w => C * (⨆ i, ‖ξ w i‖ₑ) + layerWeight (ξ w) * R)
            ((hmax.const_mul C).add (hlay.mul_const R)),
          lintegral_add_left (hmax.const_mul C), lintegral_const_mul _ hmax,
          lintegral_mul_const _ hlay]

/-! ### The centered class -/

omit [IsProbabilityMeasure P] in
/-- For weights summing to zero the centring is invisible:
`‖∑ ξᵢ (δ_{xᵢ} − P)‖_𝓗 = ‖∑ ξᵢ δ_{xᵢ}‖_𝓗`. -/
theorem wSup_centeredClass_of_sum_eq_zero {n : ℕ} {ξ : Fin n → ℝ} (hξ : ∑ i, ξ i = 0)
    (x : Fin n → 𝒳) : wSup (centeredClass P 𝓗) ξ x = wSup 𝓗 ξ x := by
  simp only [wSup, centeredClass, iSup_image]
  refine iSup_congr fun h => iSup_congr fun _ => ?_
  simp only [centeredFun, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ, zero_mul,
    sub_zero]

omit [IsProbabilityMeasure P] in
/-- The centered class of a countable class is countable. -/
theorem countable_centeredClass (hc : 𝓗.Countable) : (centeredClass P 𝓗).Countable :=
  hc.image _

omit [IsProbabilityMeasure P] in
/-- The centered class of a class of measurable functions consists of measurable functions. -/
theorem measurable_of_mem_centeredClass (hm : ∀ h ∈ 𝓗, Measurable h) :
    ∀ h ∈ centeredClass P 𝓗, Measurable h := by
  rintro _ ⟨h, hh, rfl⟩
  exact (hm h hh).sub_const _

/-- **Symmetrization** (Lemma 2.3.1, p. 172): `k^{-1/2} E‖∑_{i ≤ k} (δ_{Xᵢ} − P)‖_𝓗` is at most
twice the Rademacher average `E E_ε ‖k^{-1/2} ∑_{i ≤ k} εᵢ δ_{Xᵢ}‖_𝓗`. -/
theorem inv_sqrt_mul_sumMean_centeredClass_le (hc : 𝓗.Countable) (hm : ∀ h ∈ 𝓗, Measurable h)
    (hi : ∀ h ∈ 𝓗, Integrable h P) (k : ℕ) :
    (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P (centeredClass P 𝓗) k ≤
      2 * ∫⁻ y, radSupMean 𝓗 y ∂Measure.pi (fun _ : Fin k => P) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sumMean, weightedMean, wSup]
  set Pk := Measure.pi fun _ : Fin k => P
  set ρ := rademacherMeasure k
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 hkR
  have hsym := outerLIntegral_empiricalSup_le P hm hi k
  have hsymm : Measurable (symmetrizedSup 𝓗 k) := measurable_symmetrizedSup hc hm k
  have hE : ∀ x : Fin k → 𝒳, wSup (centeredClass P 𝓗) (fun _ => 1) x =
      ENNReal.ofReal k * empiricalSup P 𝓗 k x := by
    intro x
    simp only [wSup, centeredClass, iSup_image, empiricalSup, ENNReal.mul_iSup]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 hkR.le), ← mul_assoc,
      ← ENNReal.ofReal_mul hkR.le, mul_inv_cancel₀ hkR.ne', ENNReal.ofReal_one, one_mul]
    simp [centeredFun]
  have hS : ∀ y, ENNReal.ofReal k * ∫⁻ e, symmetrizedSup 𝓗 k (y, e) ∂ρ =
      ENNReal.ofReal √(k : ℝ) * radSupMean 𝓗 y := by
    intro y
    rw [lintegral_rademacherMeasure_eq_unifAvg, radSupMean, unifAvg, unifAvg]
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal √(k : ℝ))]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [symmetrizedSup, ENNReal.mul_iSup]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    rw [eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 hkR.le), ← mul_assoc,
      ← ENNReal.ofReal_mul hkR.le, mul_inv_cancel₀ hkR.ne', ENNReal.ofReal_one, one_mul,
      abs_mul, abs_of_pos (inv_pos.2 hs), ENNReal.ofReal_mul (inv_pos.2 hs).le, ← mul_assoc,
      ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul,
      Real.eNorm_eq_ofReal_abs]
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hkR).ne'
  have hEm : Measurable (empiricalSup P 𝓗 k) := by
    have := measurable_wSup (c := fun (_ : Fin k → 𝒳) (_ : Fin k) => (1 : ℝ))
      (countable_centeredClass (P := P) hc) (measurable_of_mem_centeredClass hm)
      (fun i => measurable_const) (fun i => measurable_pi_apply i)
    have h2 : empiricalSup P 𝓗 k = fun x =>
        (ENNReal.ofReal k)⁻¹ * wSup (centeredClass P 𝓗) (fun _ => 1) x := by
      funext x
      rw [hE, ← mul_assoc, ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top, one_mul]
    rw [h2]
    exact this.const_mul _
  have hs0 : ENNReal.ofReal √(k : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hsk : (ENNReal.ofReal √(k : ℝ))⁻¹ * ENNReal.ofReal √(k : ℝ) = 1 :=
    ENNReal.inv_mul_cancel hs0 ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P (centeredClass P 𝓗) k
      = (ENNReal.ofReal √(k : ℝ))⁻¹ * (ENNReal.ofReal k * ∫⁻ x, empiricalSup P 𝓗 k x ∂Pk) := by
        rw [sumMean, weightedMean, lintegral_congr hE, lintegral_const_mul _ hEm]
    _ ≤ (ENNReal.ofReal √(k : ℝ))⁻¹ * (ENNReal.ofReal k *
          (2 * ∫⁻ y, ∫⁻ e, symmetrizedSup 𝓗 k (y, e) ∂ρ ∂Pk)) := by
        gcongr
        have := (lintegral_le_outerLIntegral _ _).trans hsym
        rwa [outerLIntegral_of_measurable hsymm, lintegral_prod _ hsymm.aemeasurable] at this
    _ = (ENNReal.ofReal √(k : ℝ))⁻¹ * (2 * ∫⁻ y, ENNReal.ofReal k *
          ∫⁻ e, symmetrizedSup 𝓗 k (y, e) ∂ρ ∂Pk) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ = (ENNReal.ofReal √(k : ℝ))⁻¹ * (2 * (ENNReal.ofReal √(k : ℝ) *
          ∫⁻ y, radSupMean 𝓗 y ∂Pk)) := by
        rw [lintegral_congr hS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = 2 * (((ENNReal.ofReal √(k : ℝ))⁻¹ * ENNReal.ofReal √(k : ℝ)) *
          ∫⁻ y, radSupMean 𝓗 y ∂Pk) := by ring
    _ = 2 * ∫⁻ y, radSupMean 𝓗 y ∂Pk := by rw [hsk, one_mul]

end FixedWeights

/-! ### The weighted bootstrap process -/

section Process

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **The weighted bootstrap process** `Ĝₙ = n^{-1/2} ∑ᵢ (wᵢ − w̄) δ_{xᵢ} ∈ ℓ^∞(𝓕)` at data `x`
and weights `w` (§3.7.2, p. 500). -/
noncomputable def exchProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (w : Fin n → ℝ) : LInf 𝓕 :=
  multProcLInf hG (fun i => (centeredWeights w i, x i))

/-- `Ĝₙ f = n^{-1/2} ∑ᵢ (wᵢ − w̄) f(xᵢ)`. -/
@[simp]
theorem exchProc_apply (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳)
    (w : Fin n → ℝ) (f : 𝓕) :
    exchProc hG x w f = (√(n : ℝ))⁻¹ * ∑ i, centeredWeights w i * (f : 𝒳 → ℝ) (x i) := rfl

/-- `Ĝₙ` depends on the weights only through the centered weights. -/
theorem exchProc_congr_centeredWeights (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (x : Fin n → 𝒳) {w w' : Fin n → ℝ} (h : centeredWeights w = centeredWeights w') :
    exchProc hG x w = exchProc hG x w' := by
  simp only [exchProc, h]

/-- For fixed data, `Ĝₙ` is linear, hence continuous, in the weights. -/
theorem continuous_exchProc (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (x : Fin n → 𝒳) :
    Continuous (exchProc hG x) :=
  continuous_wildProc hG x

/-- **The conditional law of the weighted bootstrap process given the data** `x`, for weights
with law `Q` on `ℝⁿ` independent of the data: the image of `Q` under `w ↦ Ĝₙ`. -/
noncomputable def exchCondLaw (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ}
    (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) : Measure (LInf 𝓕) :=
  Q.map (exchProc hG x)

/-- The conditional law of `Ĝₙ` is a probability measure. -/
instance (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {n : ℕ} (Q : Measure (Fin n → ℝ))
    [IsProbabilityMeasure Q] (x : Fin n → 𝒳) : IsProbabilityMeasure (exchCondLaw hG Q x) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_exchProc hG x).measurable.aemeasurable).2
    inferInstance

/-- The wild bootstrap of `wildCondLaw` is the case of product weights. -/
theorem wildCondLaw_eq_exchCondLaw [MeasurableSpace 𝒳] (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (R : Measure ℝ) {n : ℕ} (x : Fin n → 𝒳) :
    wildCondLaw hG R x = exchCondLaw hG (Measure.pi fun _ : Fin n => R) x := rfl

variable [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-- **The oscillation of the weighted bootstrap process**: for `‖s − t‖_{P,2} < δ`,
`Ĝₙ s − Ĝₙ t = n^{-1/2} ∑ (wᵢ − w̄) (s − t)(xᵢ)`, so
`osc_δ(Ĝₙ) ≤ ‖n^{-1/2} ∑ (wᵢ − w̄) δ_{xᵢ}‖_{𝓕_δ}`. -/
theorem ofReal_oscSup_exchProc_le (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (δ : ℝ) {n : ℕ} (x : Fin n → 𝒳) (w : Fin n → ℝ) :
    ENNReal.ofReal (oscSup (l2Dist P 𝓕) δ (exchProc hG x w)) ≤
      supAbs (pairDiff 𝓕 P δ) (fun h => (√(n : ℝ))⁻¹ * ∑ i, centeredWeights w i * h (x i)) := by
  refine ofReal_oscSup_le fun s t hst => ?_
  have hδ : 0 < δ := ENNReal.toReal_nonneg.trans_lt hst
  have hst2 : MemLp ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P := (hf2 s s.2).sub (hf2 t t.2)
  have hlt : eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hst2.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hst
  have hmem : ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) ∈ pairDiff 𝓕 P δ := ⟨s, s.2, t, t.2, hlt, rfl⟩
  have heq : exchProc hG x w s - exchProc hG x w t =
      (√(n : ℝ))⁻¹ * ∑ i, centeredWeights w i * ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) (x i) := by
    simp only [exchProc_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  unfold supAbs
  exact le_iSup₂_of_le (f := fun (h : 𝒳 → ℝ) (_ : h ∈ pairDiff 𝓕 P δ) => ENNReal.ofReal
    |(√(n : ℝ))⁻¹ * ∑ i, centeredWeights w i * h (x i)|) _ hmem le_rfl

end Process

/-! ### Conditional asymptotic equicontinuity -/

section Equicontinuity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- An envelope of `𝓕` gives the envelope `2G + 2PG` of the centered pair differences. -/
theorem envMean_centeredClass_pairDiff_ne_top {P : Measure 𝒳} [IsProbabilityMeasure P]
    {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} (hGi : Integrable G P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (δ : ℝ) : envMean P (centeredClass P (pairDiff 𝓕 P δ)) ≠ ∞ := by
  have h2G : ∀ h ∈ pairDiff 𝓕 P δ, ∀ z, |h z| ≤ 2 * G z := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩ z
    simp only [Pi.sub_apply]
    have h1 := hG f hf z
    have h2 := hG g hg z
    calc |f z - g z| ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  have hc := abs_centeredFun_le (P := P) (hGi.const_mul 2) h2G
  refine ne_top_of_le_ne_top
    (((hGi.const_mul 2).add (integrable_const (∫ y, 2 * G y ∂P))).lintegral_lt_top.ne) ?_
  refine lintegral_mono fun z => iSup₂_le fun h hh => ?_
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hc h hh z)

/-- **Conditional asymptotic equicontinuity of the weighted bootstrap in probability** (proof
of Theorem 3.7.13, p. 502, second display): for every `ε, r > 0` there is `δ > 0` such that,
for all large `n`, `P*(∫_* min(2, osc_δ) dL(Ĝₙ | X) > ε) ≤ r`.

The weights may have any laws `Q n` on `ℝⁿ` (exchangeability is not used here) such that, for
the centered weights `ξₙᵢ = Wₙᵢ − W̄ₙ`, `n^{-1/2} E maxᵢ |ξₙᵢ| → 0` (`hmax`, the second condition
of (3.7.8)) and `E ∫₀^∞ √#{i : |ξₙᵢ| > t} dt ≤ √n L` (`hlay`), which follows from the first
condition of (3.7.8) for exchangeable weights (`lintegral_layerWeight_centeredWeights_le`).

The proof differs from the book's, which applies the exchangeable multiplier inequality
(Lemma 3.7.7) given the data, Hoeffding's comparison of sampling without and with replacement
(Proposition A.1.10) and the Efron bootstrap bound of Theorem 3.7.3. Here the weights are
fixed first and the expectation over the data is taken first: since `∑ ξᵢ = 0`,
`∑ ξᵢ h(Xᵢ) = ∑ ξᵢ (h(Xᵢ) − Ph)`, a sum of independent centered processes with fixed
coefficients, and the layer-cake bound (`lintegral_weightedMean_le`) reduces it to the
empirical processes `k^{-1/2} ∑_{i ≤ k} (δ_{Xᵢ} − P)` on `𝓕_δ`, `k ≥ n₀`, which are
controlled by symmetrization (`inv_sqrt_mul_sumMean_centeredClass_le`) and `hrad`; Markov's
inequality concludes. -/
theorem exists_eventually_measure_lintegral_osc_exchCondLaw_le (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0))
    {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, μ {ω | ENNReal.ofReal ε <
      ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
        ∂(exchCondLaw hG (Q n) (fun i : Fin n => X i ω))} ≤ ENNReal.ofReal r := by
  have hGi := hG2.integrable one_le_two
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  obtain ⟨h𝓕m, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ f ∈ 𝓖, Measurable f := fun f hf => h𝓕m f (h𝓖𝓕 hf)
  set c := ENNReal.ofReal r * ENNReal.ofReal ε with hc
  have hc0 : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.2 hr).ne'
    (ENNReal.ofReal_pos.2 hε).ne'
  have hcT : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hc2 : 0 < c / 2 := ENNReal.half_pos hc0.ne'
  have hten : Tendsto (fun ε' : ℝ => 4 * L * ENNReal.ofReal ε') (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε' : ℝ => ENNReal.ofReal ε') (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.mul_ne_top (by norm_num) hL))
  obtain ⟨ε', hε'c, hε'⟩ :=
    ((hten.eventually (gt_mem_nhds hc2)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, K₀, hK₀⟩ := hrad ε' hε'
  refine ⟨δ, hδ, ?_⟩
  set 𝓗 := pairDiff 𝓖 P δ with h𝓗
  set 𝓗c := centeredClass P 𝓗 with h𝓗c
  have hc𝓗 : 𝓗.Countable := countable_pairDiff h𝓖c δ
  have hm𝓗 : ∀ h ∈ 𝓗, Measurable h := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact (h𝓖m f hf).sub (h𝓖m g hg)
  have hi𝓗 : ∀ h ∈ 𝓗, Integrable h P := by
    rintro _ ⟨f, hf, g, hg, -, rfl⟩
    exact ((hf2 f (h𝓖𝓕 hf)).integrable one_le_two).sub
      ((hf2 g (h𝓖𝓕 hg)).integrable one_le_two)
  have hcc : 𝓗c.Countable := countable_centeredClass hc𝓗
  have hmc : ∀ h ∈ 𝓗c, Measurable h := measurable_of_mem_centeredClass hm𝓗
  set n₀ := max K₀ 1 with hn₀
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * envMean P 𝓗c with hC
  have hCT : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (envMean_centeredClass_pairDiff_ne_top hGi (fun f hf z => hG f (h𝓖𝓕 hf) z) δ)
  -- the Rademacher term
  have hR : ∀ n : ℕ, (⨆ (k : ℕ) (_ : k ∈ Finset.Icc n₀ n),
      (ENNReal.ofReal √(k : ℝ))⁻¹ * sumMean P 𝓗c k) ≤ 2 * ENNReal.ofReal ε' := by
    intro n
    refine iSup₂_le fun k hk => ?_
    have hkK : K₀ ≤ k := (le_max_left _ _).trans (Finset.mem_Icc.1 hk).1
    refine (inv_sqrt_mul_sumMean_centeredClass_le hc𝓗 hm𝓗 hi𝓗 k).trans
      (mul_le_mul_right ((lintegral_mono fun y => radSupMean_mono_class ?_ y).trans
        (hK₀ k hkK)) 2)
    rintro _ ⟨f, hf, g, hg, hfg, rfl⟩
    exact ⟨f, h𝓖𝓕 hf, g, h𝓖𝓕 hg, hfg, rfl⟩
  -- the maximum term
  have hmax' : Tendsto (fun n : ℕ => 2 * C * ((ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hmax (Or.inr (ENNReal.mul_ne_top (by norm_num) hCT))
  filter_upwards [hmax'.eventually (gt_mem_nhds hc2)] with n hn
  -- the joint integrand
  set F : (Fin n → 𝒳) × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal √(n : ℝ))⁻¹ * wSup 𝓗c (centeredWeights p.2) p.1 with hF
  have hFm : Measurable F :=
    (measurable_wSup (Ω := (Fin n → 𝒳) × (Fin n → ℝ)) hcc hmc
      (fun i => (measurable_pi_apply i).comp (measurable_centeredWeights.comp measurable_snd))
      (fun i => (measurable_pi_apply i).comp measurable_fst)).const_mul _
  set Φ : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ∫⁻ w, F (y, w) ∂Q n with hΦ
  have hΦm : Measurable Φ := hFm.lintegral_prod_right'
  have hXv : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => hX i
  have hsub : {ω | ENNReal.ofReal ε < ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
      ∂(exchCondLaw hG (Q n) (fun i : Fin n => X i ω))} ⊆
      {ω | ENNReal.ofReal ε ≤ Φ (fun i => X i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine hω.le.trans ((lintegral_map_le _
      (continuous_exchProc hG _).measurable.aemeasurable).trans (lintegral_mono fun w => ?_))
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
      ((ofReal_oscSup_exchProc_le hG hf2 δ _ w).trans (le_of_eq ?_))
    rw [supAbs_pairDiff_eq_of_net h𝓕m hf2 hnet h𝓖𝓕 happrox δ
      (fun i => (√(n : ℝ))⁻¹ * centeredWeights w i) (fun i : Fin n => X i ω) (fun h => by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)]
    simp only [hF, h𝓗c]
    rw [wSup_centeredClass_of_sum_eq_zero (sum_centeredWeights w)]
    simp only [supAbs, wSup, ENNReal.mul_iSup]
    refine iSup_congr fun h => iSup_congr fun _ => ?_
    exact ofReal_abs_inv_sqrt_mul n _ fun h0 => by subst h0; simp
  have hint : ∫⁻ ω, Φ (fun i => X i ω) ∂μ = (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, weightedMean P 𝓗c (centeredWeights w) ∂Q n := by
    have hlaw : μ.map (fun ω (i : Fin n) => X i ω) = Measure.pi fun _ : Fin n => P := by
      rw [← hP]
      exact map_fun_eq_pi hX hind hid (g := fun i : Fin n => (i : ℕ)) Fin.val_injective
    rw [← lintegral_map hΦm hXv, hlaw, hΦ,
      lintegral_lintegral_swap (f := fun y w => F (y, w)) hFm.aemeasurable,
      ← lintegral_const_mul _ (f := fun w => weightedMean P 𝓗c (centeredWeights w))
        ((measurable_weightedMean hcc hmc).comp measurable_centeredWeights)]
    refine lintegral_congr fun w => ?_
    simp only [hF, weightedMean]
    exact lintegral_const_mul _ (measurable_wSup hcc hmc (fun _ => measurable_const)
      (fun i => measurable_pi_apply i))
  have hbound : ∫⁻ ω, Φ (fun i => X i ω) ∂μ < c := by
    rw [hint]
    have hW := lintegral_weightedMean_le (P := P) hcc hmc (Q n) measurable_centeredWeights n₀
    have hs0 : (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ L := by
      calc _ ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * (ENNReal.ofReal √(n : ℝ) * L) :=
            mul_le_mul_right (hlay n) _
        _ ≤ L := by
            rw [← mul_assoc]
            exact mul_le_of_le_one_left zero_le (inv_mul_self_le_one _)
    calc (ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, weightedMean P 𝓗c (centeredWeights w) ∂Q n
        ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * (2 * (C * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n +
          (∫⁻ w, layerWeight (centeredWeights w) ∂Q n) * (2 * ENNReal.ofReal ε'))) := by
          gcongr
          exact hW.trans (by gcongr; exact hR n)
      _ = 2 * C * ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) +
          4 * ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, layerWeight (centeredWeights w) ∂Q n) *
            ENNReal.ofReal ε' := by ring
      _ ≤ 2 * C * ((ENNReal.ofReal √(n : ℝ))⁻¹ * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) +
          4 * L * ENNReal.ofReal ε' := by gcongr
      _ < c / 2 + c / 2 := ENNReal.add_lt_add hn hε'c
      _ = c := ENNReal.add_halves c
  calc _ ≤ μ {ω | ENNReal.ofReal ε ≤ Φ (fun i => X i ω)} := measure_mono hsub
    _ ≤ (∫⁻ ω, Φ (fun i => X i ω) ∂μ) / ENNReal.ofReal ε :=
        meas_ge_le_lintegral_div (hΦm.comp hXv).aemeasurable
          (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal r := ENNReal.div_le_of_le_mul hbound.le

end Equicontinuity

/-! ### Linear rank statistics -/

section Rank

open Complex

variable {N : ℕ}

/-- The characteristic function `E exp(i t ∑ᵢ aᵢ b_{Rᵢ})` of the linear rank statistic
`∑ᵢ aᵢ b_{Rᵢ}` for a uniformly distributed permutation `R` (p. 627). -/
noncomputable def rankCharFun (a b : Fin N → ℝ) (t : ℝ) : ℂ :=
  (N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), exp (((t * ∑ i, a i * b (σ i) : ℝ) : ℂ) * I)

/-- The characteristic function of the rank statistic at `0` is `1`. -/
theorem rankCharFun_zero (a b : Fin N → ℝ) : rankCharFun a b 0 = 1 := by
  simp only [rankCharFun, zero_mul, ofReal_zero, Complex.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos N).ne')

/-- If `∑ b = 0`, shifting `a` by a constant does not change the rank statistic. -/
theorem rankCharFun_sub_const {b : Fin N → ℝ} (hb : ∑ i, b i = 0) (a : Fin N → ℝ) (c t : ℝ) :
    rankCharFun (fun i => a i - c) b t = rankCharFun a b t := by
  have heq : ∀ σ : Equiv.Perm (Fin N), ∑ i, (a i - c) * b (σ i) = ∑ i, a i * b (σ i) := by
    intro σ
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ b, hb, mul_zero, sub_zero]
  simp only [rankCharFun, heq]

/-- `E_R |∑ᵢ aᵢ b_{Rᵢ}| ≤ √(∑ a² ∑ b² / (N − 1))` for `∑ b = 0` (the variance formula before
Proposition A.5.3, p. 627, and the Cauchy–Schwarz inequality). -/
theorem avg_abs_rankSum_le (hN : 2 ≤ N) (a : Fin N → ℝ) {b : Fin N → ℝ} (hb : ∑ i, b i = 0) :
    ∑ σ : Equiv.Perm (Fin N), (N.factorial : ℝ)⁻¹ * |∑ i, a i * b (σ i)| ≤
      √((∑ i, a i ^ 2) * (∑ i, b i ^ 2) / (N - 1)) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h1 : ∑ _σ : Equiv.Perm (Fin N), (N.factorial : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hf.ne']
  refine (sum_mul_abs_le_sqrt_sum_mul_sq (fun _ => inv_nonneg.2 hf.le) h1).trans
    (Real.sqrt_le_sqrt ?_)
  rw [← Finset.mul_sum]
  have h2 := sum_perm_sq_sum_mul_le hN b a hb
  have h3 : ∀ σ : Equiv.Perm (Fin N), (∑ i, a i * b (σ i)) ^ 2 = (∑ i, b (σ i) * a i) ^ 2 :=
    fun σ => by simp only [mul_comm]
  simp only [h3]
  calc (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), (∑ i, b (σ i) * a i) ^ 2
      ≤ (N.factorial : ℝ)⁻¹ * (N.factorial * (∑ i, b i ^ 2) * (∑ i, a i ^ 2) / (N - 1)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hf.le)
    _ = _ := by field_simp

/-- `t ↦ E_R exp(i t ∑ᵢ aᵢ b_{Rᵢ})` is Lipschitz with constant `√(∑ a² ∑ b²/(N − 1))`. -/
theorem norm_rankCharFun_sub_le (hN : 2 ≤ N) (a : Fin N → ℝ) {b : Fin N → ℝ}
    (hb : ∑ i, b i = 0) (t s : ℝ) :
    ‖rankCharFun a b t - rankCharFun a b s‖ ≤
      |t - s| * √((∑ i, a i ^ 2) * (∑ i, b i ^ 2) / (N - 1)) := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  unfold rankCharFun
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin N),
        (exp (((t * ∑ i, a i * b (σ i) : ℝ) : ℂ) * I) -
          exp (((s * ∑ i, a i * b (σ i) : ℝ) : ℂ) * I))‖
      ≤ (N.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), |t - s| * |∑ i, a i * b (σ i)| := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ => ?_)) (inv_nonneg.2 hf.le)
        refine (norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans (le_of_eq ?_)
        rw [← sub_mul, abs_mul]
    _ = |t - s| * ∑ σ : Equiv.Perm (Fin N), (N.factorial : ℝ)⁻¹ * |∑ i, a i * b (σ i)| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (avg_abs_rankSum_le hN a hb) (abs_nonneg _)

/-- **The rank central limit theorem** (Hájek (1961); van der Vaart and Wellner (2023),
Proposition A.5.3, p. 627, the "if" direction, for centered scores): let `N k → ∞` and let
`a k, b k ∈ ℝ^{N k}` have `∑ᵢ aₖᵢ = ∑ᵢ bₖᵢ = 0`, `A² = ∑ a² > 0`, `B² = ∑ b² > 0` eventually,
`maxᵢ aₖᵢ²/A² → 0`, `maxᵢ bₖᵢ²/B² → 0` and the Lindeberg-type condition
`∑_{(i,j) : √N |aᵢ bⱼ| > ε A B} aᵢ² bⱼ² / (A² B²) → 0` for every `ε > 0`. Then the rank
statistic `Sₖ = ∑ᵢ aₖᵢ b_{k, Rᵢ}`, standardized by its standard deviation `A B/√(N − 1)`, is
asymptotically standard normal: its characteristic function converges to `exp(−t²/2)`.

The book does not prove this result (it refers to Hájek (1961)); it enters here as a
hypothesis, and is proved as `rankCLT` (under the Lindeberg condition alone, without the
Noether conditions, which are implied by the Lindeberg condition); the theorems of this file
without the hypothesis carry the suffix `_unconditional` (e.g.
`tendsto_measure_dBL_exchCondLaw_unconditional`).
The book's statement is for general scores, standardized by `(Sₙ − E Sₙ)/σ(Sₙ)`, and indexed by
the sample size `n`; centring the scores loses no generality, since `Sₙ − E Sₙ` is the rank
statistic of the centered scores, and the arrays may be indexed by any sequence of sizes
`N k → ∞`: if the convergence failed, some subsequence would have `N k` strictly increasing and
characteristic functions bounded away from the limit, and embedding it in a triangular array
indexed by the sample size (with arrays satisfying the hypotheses at the other sizes) would
contradict the book's statement. The library
proves the case of indicator scores `b` (sampling without replacement) as
`tendsto_permCharSum`. -/
def RankCLT : Prop :=
  ∀ (N : ℕ → ℕ) (a b : ∀ k, Fin (N k) → ℝ), Tendsto N atTop atTop →
    (∀ k, ∑ i, a k i = 0) → (∀ k, ∑ i, b k i = 0) →
    (∀ᶠ k in atTop, 0 < ∑ i, a k i ^ 2) → (∀ᶠ k in atTop, 0 < ∑ i, b k i ^ 2) →
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ i, a k i ^ 2 ≤ ε * ∑ j, a k j ^ 2) →
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ i, b k i ^ 2 ≤ ε * ∑ j, b k j ^ 2) →
    (∀ ε > 0, Tendsto (fun k => (∑ i, ∑ j,
        if ε * √((∑ l, a k l ^ 2) * ∑ l, b k l ^ 2) < √(N k : ℝ) * |a k i * b k j|
        then a k i ^ 2 * b k j ^ 2 else 0) / ((∑ l, a k l ^ 2) * ∑ l, b k l ^ 2))
      atTop (𝓝 0)) →
    ∀ t : ℝ, Tendsto (fun k => rankCharFun (a k) (b k)
        (t * √((N k : ℝ) - 1) / √((∑ l, a k l ^ 2) * ∑ l, b k l ^ 2))) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2)) : ℂ))

/-! #### Uniform integrability of score arrays -/

/-- `∑_{i : |aᵢ| > M} aᵢ²`. -/
noncomputable def tailSqSum (a : Fin N → ℝ) (M : ℝ) : ℝ :=
  ∑ i, if M < |a i| then a i ^ 2 else 0

/-- `∑_{i : |aᵢ| > M} aᵢ² ≥ 0`. -/
theorem tailSqSum_nonneg (a : Fin N → ℝ) (M : ℝ) : 0 ≤ tailSqSum a M :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- `∑_{i : |aᵢ| > M} aᵢ²` is antitone in `M`. -/
theorem tailSqSum_anti (a : Fin N → ℝ) {M M' : ℝ} (h : M ≤ M') :
    tailSqSum a M' ≤ tailSqSum a M :=
  Finset.sum_le_sum fun i _ => by
    by_cases h1 : M' < |a i|
    · have h2 : M < |a i| := h.trans_lt h1
      simp only [h1, h2, ite_true, le_refl]
    · simp only [h1, ite_false]
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl

/-- Every `aᵢ²` is at most `M² + ∑_{j : |aⱼ| > M} aⱼ²`. -/
theorem sq_le_add_tailSqSum (a : Fin N → ℝ) (M : ℝ) (i : Fin N) :
    a i ^ 2 ≤ M ^ 2 + tailSqSum a M := by
  by_cases h : M < |a i|
  · refine le_add_of_nonneg_left (sq_nonneg M) |>.trans' ?_
    have := Finset.single_le_sum (f := fun j => if M < |a j| then a j ^ 2 else 0)
      (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
    simpa [h, tailSqSum] using this
  · refine (le_add_of_nonneg_right (tailSqSum_nonneg a M)).trans' ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h) 2

/-- Uniform square integrability of a triangular array of scores:
`lim_{M → ∞} limsup_n n⁻¹ ∑_{i : |aₙᵢ| > M} aₙᵢ² = 0` (the condition of Lemma 3.7.15,
p. 503). -/
def UnifSqIntegrable (a : ∀ n : ℕ, Fin n → ℝ) : Prop :=
  ∀ η > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * tailSqSum (a n) M ≤ η

/-- Uniform square integrability survives centring by bounded means. -/
theorem UnifSqIntegrable.centered {a : ∀ n : ℕ, Fin n → ℝ} (ha : UnifSqIntegrable a) {α : ℝ}
    (hα : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 α)) :
    UnifSqIntegrable fun n i => a n i - (n : ℝ)⁻¹ * ∑ j, a n j := by
  intro η hη
  obtain ⟨M, hM⟩ := ha (η / 4) (by positivity)
  set K := |α| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hbd : ∀ᶠ n : ℕ in atTop, |(n : ℝ)⁻¹ * ∑ i, a n i| ≤ K := by
    have := (continuous_abs.tendsto α).comp hα
    filter_upwards [this.eventually (gt_mem_nhds (show |α| < K by rw [hK]; linarith))]
      with n hn
    exact hn.le
  set M' := max M K with hM'
  have hM'K : K ≤ M' := le_max_right _ _
  have hM'0 : 0 < M' := hK0.trans_le hM'K
  refine ⟨M' + K, ?_⟩
  filter_upwards [hM, hbd] with n hn hb
  set m := (n : ℝ)⁻¹ * ∑ i, a n i
  have hpt : ∀ i, (if M' + K < |a n i - m| then (a n i - m) ^ 2 else 0) ≤
      4 * (if M' < |a n i| then a n i ^ 2 else 0) := by
    intro i
    split_ifs with h1 h2
    · have hm' : m ^ 2 ≤ a n i ^ 2 := by
        rw [← sq_abs m, ← sq_abs (a n i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (hM'K.trans h2.le)) 2
      nlinarith [sq_nonneg (a n i + m)]
    · exfalso
      have : |a n i - m| ≤ |a n i| + |m| := abs_sub _ _
      linarith [not_lt.1 h2]
    · positivity
    · positivity
  calc (n : ℝ)⁻¹ * tailSqSum (fun i => a n i - m) (M' + K)
      ≤ (n : ℝ)⁻¹ * (4 * tailSqSum (a n) M') := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
        rw [tailSqSum, tailSqSum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hpt i
    _ ≤ (n : ℝ)⁻¹ * (4 * tailSqSum (a n) M) := by
        gcongr
        exact tailSqSum_anti _ (le_max_left _ _)
    _ = 4 * ((n : ℝ)⁻¹ * tailSqSum (a n) M) := by ring
    _ ≤ 4 * (η / 4) := by gcongr
    _ = η := by ring

end Rank

/-! ### The conditional central limit theorem for exchangeable weights (Lemma 3.7.15) -/

section RankLimit

open Complex

/-- `m/(m − 1) → 1` as `m → ∞`. -/
theorem tendsto_natCast_div_natCast_sub_one {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (m k : ℝ) / ((m k : ℝ) - 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => ((m k : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop.comp hm)
    refine (tendsto_inv_atTop_zero.comp this).congr fun k => ?_
    simp [sub_eq_add_neg]
  have h2 : Tendsto (fun k => 1 + ((m k : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h1
  refine h2.congr' ?_
  filter_upwards [hm.eventually_ge_atTop 2] with k hk
  have : (1 : ℝ) < m k := by exact_mod_cast hk
  field_simp
  ring

/-- If `m⁻¹ f → v > 0` with `m → ∞`, then eventually `f ≥ m v/2`. -/
theorem eventually_le_of_tendsto_inv_mul {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {f : ℕ → ℝ}
    {v : ℝ} (h : Tendsto (fun k => (m k : ℝ)⁻¹ * f k) atTop (𝓝 v)) (hv : 0 < v) :
    ∀ᶠ k in atTop, (m k : ℝ) * (v / 2) ≤ f k := by
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hv)), hm.eventually_gt_atTop 0]
    with k hk hk0
  have hm0 : (0 : ℝ) < m k := by exact_mod_cast hk0
  rw [inv_mul_eq_div, lt_div_iff₀ hm0] at hk
  linarith

/-- **Lemma 3.7.15, for fixed weights along a sequence** (proof of Lemma 3.7.15, p. 503):
let the scores `aₙ ∈ ℝⁿ` satisfy `n⁻¹ ∑ aₙᵢ → α`, `n⁻¹ ∑ aₙᵢ² → β` and uniform square
integrability, and let `m k → ∞` and `bₖ ∈ ℝ^{m k}` satisfy `∑ bₖᵢ = 0`,
`(m k)⁻¹ ∑ bₖᵢ² → τ²` and `maxᵢ bₖᵢ² = o(m k)`. Given the rank central limit theorem
(`RankCLT`), the rank statistic `(m k)^{-1/2} ∑ᵢ a_{m k, i} b_{k, Rᵢ}` is asymptotically
`N(0, (β − α²) τ²)`. The degenerate case `(β − α²) τ² = 0` follows from the variance bound
alone. -/
theorem tendsto_rankCharFun (hR : RankCLT) {a : ∀ n : ℕ, Fin n → ℝ} {α β : ℝ}
    (ha1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 α))
    (ha2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i ^ 2) atTop (𝓝 β))
    (haUI : UnifSqIntegrable a) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (b : ∀ k, Fin (m k) → ℝ) (hb0 : ∀ k, ∑ i, b k i = 0) {τ2 : ℝ}
    (hb2 : Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i, b k i ^ 2) atTop (𝓝 τ2))
    (hbmax : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, b k i ^ 2 ≤ ε * m k) :
    Tendsto (fun k => rankCharFun (a (m k)) (b k) (√(m k : ℝ))⁻¹) atTop
      (𝓝 (Real.exp (-((β - α ^ 2) * τ2 / 2)) : ℂ)) := by
  set c : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∑ i, a n i with hc
  set a' : ∀ n : ℕ, Fin n → ℝ := fun n i => a n i - c n with ha'
  set v := β - α ^ 2 with hv_def
  have hrw : ∀ k, rankCharFun (a (m k)) (b k) (√(m k : ℝ))⁻¹ =
      rankCharFun (a' (m k)) (b k) (√(m k : ℝ))⁻¹ := fun k =>
    (rankCharFun_sub_const (hb0 k) _ _ _).symm
  simp_rw [hrw]
  have hsum0 : ∀ n, ∑ i, a' n i = 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [ha', hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]
  have hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a' n i ^ 2) atTop (𝓝 v) := by
    have h := ha2.sub (ha1.pow 2)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [ha', hc, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hUI' : UnifSqIntegrable a' := haUI.centered ha1
  set A : ℕ → ℝ := fun k => ∑ i, a' (m k) i ^ 2 with hA
  set B : ℕ → ℝ := fun k => ∑ i, b k i ^ 2 with hB
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0 : ∀ k, 0 ≤ B k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvk : Tendsto (fun k => (m k : ℝ)⁻¹ * A k) atTop (𝓝 v) := hv.comp hm
  have hv0 : 0 ≤ v := ge_of_tendsto' hvk fun k =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hA0 k)
  have hτ0 : 0 ≤ τ2 := ge_of_tendsto' hb2 fun k =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hB0 k)
  have hm2 : ∀ᶠ k in atTop, 2 ≤ m k := hm.eventually_ge_atTop 2
  have hmm := tendsto_natCast_div_natCast_sub_one hm
  -- the product `(A/m)(B/m)(m/(m − 1)) = AB/(m(m − 1))`
  have hprod : Tendsto (fun k => A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1))) atTop
      (𝓝 (v * τ2)) := by
    have h := (hvk.mul hb2).mul hmm
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hm2] with k hk
    have h1 : (1 : ℝ) < m k := by exact_mod_cast hk
    have h0 : (m k : ℝ) ≠ 0 := by positivity
    have h1' : (m k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    rfl
  -- the Lipschitz bound in `t`
  have hlip : ∀ᶠ k in atTop, ∀ t s : ℝ,
      ‖rankCharFun (a' (m k)) (b k) t - rankCharFun (a' (m k)) (b k) s‖ ≤
        |t - s| * √(A k * B k / ((m k : ℝ) - 1)) := by
    filter_upwards [hm2] with k hk t s
    exact norm_rankCharFun_sub_le hk _ (hb0 k) t s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hdeg : v * τ2 = 0
  · -- degenerate limit: the variance bound
    have htarget : (Real.exp (-(v * τ2 / 2)) : ℂ) = 1 := by simp [hdeg]
    rw [htarget]
    have hup : Tendsto (fun k => √(A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1)))) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero, ← hdeg]
      exact (Real.continuous_sqrt.tendsto _).comp hprod
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hup
    filter_upwards [hlip, hm2] with k hk hk2
    have h1 : (1 : ℝ) < m k := by exact_mod_cast hk2
    rw [← rankCharFun_zero (a' (m k)) (b k)]
    refine (hk _ 0).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.sqrt_inv,
      ← Real.sqrt_mul (inv_nonneg.2 (Nat.cast_nonneg _))]
    congr 1
    field_simp
  -- nondegenerate limit: the rank central limit theorem
  have hvp : 0 < v := lt_of_le_of_ne hv0 fun h => hdeg (by rw [← h, zero_mul])
  have hτp : 0 < τ2 := lt_of_le_of_ne hτ0 fun h => hdeg (by rw [← h, mul_zero])
  have hAlow := eventually_le_of_tendsto_inv_mul hm hvk hvp
  have hBlow := eventually_le_of_tendsto_inv_mul hm hb2 hτp
  have hApos : ∀ᶠ k in atTop, 0 < A k := by
    filter_upwards [hAlow, hm.eventually_gt_atTop 0] with k hk hk0
    have : (0 : ℝ) < m k := by exact_mod_cast hk0
    nlinarith
  have hBpos : ∀ᶠ k in atTop, 0 < B k := by
    filter_upwards [hBlow, hm.eventually_gt_atTop 0] with k hk hk0
    have : (0 : ℝ) < m k := by exact_mod_cast hk0
    nlinarith
  set sl := √(v * τ2) with hsl
  have hmt : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  -- the hypotheses of the rank central limit theorem
  have hmaxA : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, a' (m k) i ^ 2 ≤ ε * A k := by
    intro ε hε
    obtain ⟨M, hM⟩ := hUI' (ε * v / 4) (by positivity)
    have hM2 : ∀ᶠ k in atTop, M ^ 2 ≤ (m k : ℝ) * (ε * v / 4) :=
      (hmt.atTop_mul_const (by positivity)).eventually_ge_atTop _
    filter_upwards [hm.eventually hM, hM2, hAlow, hm.eventually_gt_atTop 0]
      with k hk hk2 hkA hk0 i
    have hm0 : (0 : ℝ) < m k := by exact_mod_cast hk0
    have htail : tailSqSum (a' (m k)) M ≤ (m k : ℝ) * (ε * v / 4) := by
      rw [inv_mul_le_iff₀ hm0] at hk
      exact hk
    calc a' (m k) i ^ 2 ≤ M ^ 2 + tailSqSum (a' (m k)) M := sq_le_add_tailSqSum _ M i
      _ ≤ (m k : ℝ) * (ε * v / 4) + (m k : ℝ) * (ε * v / 4) := add_le_add hk2 htail
      _ = ε * ((m k : ℝ) * (v / 2)) := by ring
      _ ≤ ε * A k := mul_le_mul_of_nonneg_left hkA hε.le
  have hmaxB : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, b k i ^ 2 ≤ ε * B k := by
    intro ε hε
    filter_upwards [hbmax (ε * τ2 / 2) (by positivity), hBlow] with k hk hkB i
    calc b k i ^ 2 ≤ ε * τ2 / 2 * m k := hk i
      _ = ε * ((m k : ℝ) * (τ2 / 2)) := by ring
      _ ≤ ε * B k := mul_le_mul_of_nonneg_left hkB hε.le
  have hlind : ∀ ε > 0, Tendsto (fun k => (∑ i, ∑ j,
      if ε * √(A k * B k) < √(m k : ℝ) * |a' (m k) i * b k j|
      then a' (m k) i ^ 2 * b k j ^ 2 else 0) / (A k * B k)) atTop (𝓝 0) := by
    intro ε hε
    set Lk := fun k => (∑ i, ∑ j,
      if ε * √(A k * B k) < √(m k : ℝ) * |a' (m k) i * b k j|
      then a' (m k) i ^ 2 * b k j ^ 2 else 0) / (A k * B k) with hLk
    have hL0 : ∀ k, 0 ≤ Lk k := fun k => div_nonneg (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
      (mul_nonneg (hA0 k) (hB0 k))
    refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun k => he.trans_le (hL0 k),
      fun e he => ?_⟩
    obtain ⟨M, hM⟩ := hUI' (e * v / 4) (by positivity)
    set δ := ε ^ 2 * v * τ2 / (4 * (M ^ 2 + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    filter_upwards [hm.eventually hM, hbmax δ hδ0, hAlow, hBlow, hm.eventually_gt_atTop 0]
      with k hk hkb hkA hkB hk0
    have hm0 : (0 : ℝ) < m k := by exact_mod_cast hk0
    have hAp : 0 < A k := by nlinarith
    have hBp : 0 < B k := by nlinarith
    have htail : tailSqSum (a' (m k)) M ≤ (m k : ℝ) * (e * v / 4) := by
      rw [inv_mul_le_iff₀ hm0] at hk
      exact hk
    have hpt : ∀ i j, (if ε * √(A k * B k) < √(m k : ℝ) * |a' (m k) i * b k j|
        then a' (m k) i ^ 2 * b k j ^ 2 else 0) ≤
        (if M < |a' (m k) i| then a' (m k) i ^ 2 else 0) * b k j ^ 2 := by
      intro i j
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have h2' : a' (m k) i ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (a' (m k) i)]
          rcases le_or_gt 0 M with hM0 | hM0
          · exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h2) 2
          · linarith [abs_nonneg (a' (m k) i)]
        have hsq : ε ^ 2 * (A k * B k) < (m k : ℝ) * (a' (m k) i ^ 2 * b k j ^ 2) := by
          have h0 : 0 ≤ ε * √(A k * B k) := by positivity
          have := pow_lt_pow_left₀ h1 h0 (two_ne_zero)
          rwa [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hm0.le, sq_abs,
            mul_pow] at this
        have hAB : (m k : ℝ) * (v / 2) * ((m k : ℝ) * (τ2 / 2)) ≤ A k * B k :=
          mul_le_mul hkA hkB (by positivity) (hA0 k)
        have hb : b k j ^ 2 ≤ δ * m k := hkb j
        have hkey : (m k : ℝ) * (a' (m k) i ^ 2 * b k j ^ 2) ≤
            (m k : ℝ) * (M ^ 2 * (δ * m k)) := by
          gcongr
        have hδM : M ^ 2 * δ < ε ^ 2 * v * τ2 / 4 := by
          rw [hδ, mul_div_assoc']
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg M, mul_pos (mul_pos (pow_pos hε 2) hvp) hτp]
        nlinarith [mul_pos hm0 hm0]
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · simp
    calc Lk k ≤ (∑ i, ∑ j, (if M < |a' (m k) i| then a' (m k) i ^ 2 else 0) * b k j ^ 2) /
          (A k * B k) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpt i j) (by positivity)
      _ = tailSqSum (a' (m k)) M / A k := by
          rw [← Finset.sum_mul_sum, tailSqSum]
          field_simp
          rfl
      _ ≤ ((m k : ℝ) * (e * v / 4)) / ((m k : ℝ) * (v / 2)) :=
          div_le_div₀ (by positivity) htail (by positivity) hkA
      _ = e / 2 := by field_simp; ring
      _ < e := half_lt_self he
  have hR' := hR m (fun k => a' (m k)) b hm (fun k => hsum0 (m k)) hb0 hApos hBpos hmaxA
    hmaxB hlind sl
  -- comparison of the arguments
  have hsk : Tendsto (fun k => √(A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1)))) atTop (𝓝 sl) :=
    (Real.continuous_sqrt.tendsto _).comp hprod
  have htgt : (Real.exp (-(v * τ2 / 2)) : ℂ) = Real.exp (-(sl ^ 2 / 2)) := by
    rw [hsl, Real.sq_sqrt (mul_nonneg hv0 hτ0)]
  rw [htgt]
  have hdiff : Tendsto (fun k => ‖rankCharFun (a' (m k)) (b k) (√(m k : ℝ))⁻¹ -
      rankCharFun (a' (m k)) (b k) (sl * √((m k : ℝ) - 1) / √(A k * B k))‖) atTop (𝓝 0) := by
    have hz : Tendsto (fun k => |√(A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1))) - sl|) atTop
        (𝓝 0) := by
      simpa using (hsk.sub_const sl).abs
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hz
    filter_upwards [hlip, hm2, hApos, hBpos] with k hk hk2 hAp hBp
    have h1 : (1 : ℝ) < m k := by exact_mod_cast hk2
    have hm0 : (0 : ℝ) < m k := by linarith
    have hm1 : (0 : ℝ) < m k - 1 := by linarith
    have hAB : 0 < A k * B k := mul_pos hAp hBp
    have hsq : √(A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1))) =
        √(A k * B k) / (√(m k : ℝ) * √((m k : ℝ) - 1)) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hm0.le]
    have harg : (√(m k : ℝ))⁻¹ = √(A k * B k / ((m k : ℝ) * ((m k : ℝ) - 1))) *
        √((m k : ℝ) - 1) / √(A k * B k) := by
      rw [hsq]
      have : 0 < √(A k * B k) := Real.sqrt_pos.2 hAB
      have : 0 < √((m k : ℝ) - 1) := Real.sqrt_pos.2 hm1
      have : 0 < √(m k : ℝ) := Real.sqrt_pos.2 hm0
      field_simp
    rw [harg]
    refine (hk _ _).trans (le_of_eq ?_)
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.2 hm1),
      abs_of_pos (Real.sqrt_pos.2 hAB), Real.sqrt_div' _ hm1.le]
    have : 0 < √(A k * B k) := Real.sqrt_pos.2 hAB
    have : 0 < √((m k : ℝ) - 1) := Real.sqrt_pos.2 hm1
    field_simp
  have hR'' : Tendsto (fun k => ‖rankCharFun (a' (m k)) (b k)
      (sl * √((m k : ℝ) - 1) / √(A k * B k)) - (Real.exp (-(sl ^ 2 / 2)) : ℂ)‖) atTop
      (𝓝 0) := (tendsto_iff_norm_sub_tendsto_zero).1 hR'
  have hsum := hdiff.add hR''
  rw [zero_add] at hsum
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsum
  rw [← sub_add_sub_cancel _ (rankCharFun (a' (m k)) (b k)
    (sl * √((m k : ℝ) - 1) / √(A k * B k)))]
  exact norm_add_le _ _

end RankLimit

section ExchangeableCLT

open Complex

/-- The rank characteristic function is continuous in the scores `b`. -/
theorem continuous_rankCharFun_right {N : ℕ} (a : Fin N → ℝ) (t : ℝ) :
    Continuous fun b : Fin N → ℝ => rankCharFun a b t := by
  unfold rankCharFun
  fun_prop

/-- The rank characteristic function has modulus at most `1`. -/
theorem norm_rankCharFun_le {N : ℕ} (a b : Fin N → ℝ) (t : ℝ) : ‖rankCharFun a b t‖ ≤ 1 := by
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  unfold rankCharFun
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (N.factorial : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin N),
        exp (((t * ∑ i, a i * b (σ i) : ℝ) : ℂ) * I)‖
      ≤ (N.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin N), (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun σ _ => ?_)) (inv_nonneg.2 hf.le)
        rw [Complex.norm_exp_ofReal_mul_I]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_one, inv_mul_cancel₀ hf.ne']

/-- **Averaging over permutations under an exchangeable law**: for an exchangeable law `Q` on
`ℝⁿ`, `E_Q exp(i t ∑ᵢ aᵢ ξᵢ(W)) = E_Q E_R exp(i t ∑ᵢ aᵢ ξ_{Rᵢ}(W))` for the centered weights
`ξ = W − W̄` and an independent uniform permutation `R`. -/
theorem integral_exp_eq_integral_rankCharFun {n : ℕ} {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsExchangeableLaw Q) (a : Fin n → ℝ) (t : ℝ) :
    ∫ w, exp (((t * ∑ i, a i * centeredWeights w i : ℝ) : ℂ) * I) ∂Q =
      ∫ w, rankCharFun a (centeredWeights w) t ∂Q := by
  set g : (Fin n → ℝ) → ℂ := fun w => exp (((t * ∑ i, a i * centeredWeights w i : ℝ) : ℂ) * I)
    with hg
  have hgc : Continuous g := by
    simp only [hg]
    have := continuous_centeredWeights (n := n)
    fun_prop
  have hgi : ∀ σ : Equiv.Perm (Fin n), Integrable (fun w => g (w ∘ σ)) Q := fun σ =>
    Integrable.of_bound (C := 1) ((hgc.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun w => (Complex.norm_exp_ofReal_mul_I _).le)
  have hσ : ∀ σ : Equiv.Perm (Fin n), ∫ w, g w ∂Q = ∫ w, g (w ∘ σ) ∂Q := by
    intro σ
    conv_lhs => rw [← hQ σ]
    exact integral_map (measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)).aemeasurable
      hgc.aestronglyMeasurable
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc ∫ w, g w ∂Q = (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∫ w, g (w ∘ σ) ∂Q := by
        rw [← Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, hcard, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
    _ = ∫ w, (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g (w ∘ σ) ∂Q := by
        rw [integral_const_mul, integral_finsetSum _ fun σ _ => hgi σ]
    _ = ∫ w, rankCharFun a (centeredWeights w) t ∂Q := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hg, rankCharFun, centeredWeights_comp_perm, Function.comp_apply]

/-- **Lemma 3.7.15** (p. 503), in characteristic-function form, given the rank central
limit theorem (`RankCLT`, Proposition A.5.3). Let the scores `aₙ ∈ ℝⁿ` satisfy `n⁻¹ ∑ᵢ aₙᵢ → α`,
`n⁻¹ ∑ᵢ aₙᵢ² → β` and `lim_M limsup_n n⁻¹ ∑ᵢ aₙᵢ² 1{|aₙᵢ| > M} = 0`, and let the weight vectors
have exchangeable laws `Q n` whose centered weights `ξₙᵢ = Wₙᵢ − W̄ₙ` satisfy
`n⁻¹ ∑ᵢ ξₙᵢ² → τ²` and `n⁻¹ maxᵢ ξₙᵢ² → 0` in probability. Then
`n^{-1/2} ∑ᵢ aₙᵢ ξₙᵢ ⇝ N(0, (β − α²) τ²)`.

Compared with the book: the book assumes `āₙ = 0`, `W̄ₙ = 0` and `σ², τ² > 0`; here the
centring is built in (`n^{-1/2} ∑ aₙᵢ ξₙᵢ` only depends on `aₙ − āₙ`), and `σ² = β − α² = 0`
or `τ² = 0` is allowed (degenerate limit). The proof is the book's in another order: by
exchangeability the characteristic function is the `Q n`-average of the rank-statistic
characteristic function (`integral_exp_eq_integral_rankCharFun`); the sequential form
`tendsto_rankCharFun` is made uniform over weight vectors in shrinking neighbourhoods of the
conditions by contradiction, which replaces the book's almost surely convergent subsequences. -/
theorem tendsto_integral_exp_exchangeable (hR : RankCLT) {a : ∀ n : ℕ, Fin n → ℝ} {α β : ℝ}
    (ha1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 α))
    (ha2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i ^ 2) atTop (𝓝 β))
    (haUI : UnifSqIntegrable a) (Q : ∀ n : ℕ, Measure (Fin n → ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ w, exp ((((√(n : ℝ))⁻¹ * ∑ i, a n i * centeredWeights w i : ℝ) : ℂ)
      * I) ∂Q n) atTop (𝓝 (Real.exp (-((β - α ^ 2) * τ2 / 2)) : ℂ)) := by
  set T : ℂ := ((Real.exp (-((β - α ^ 2) * τ2 / 2)) : ℝ) : ℂ) with hT
  have hv : 0 ≤ β - α ^ 2 := by
    have h := ha2.sub (ha1.pow 2)
    refine ge_of_tendsto h (Eventually.of_forall fun n => ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcs : (∑ i, a n i) ^ 2 ≤ n * ∑ i, a n i ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a n)
    rw [sub_nonneg, mul_pow, inv_pow]
    calc ((n : ℝ) ^ 2)⁻¹ * (∑ i, a n i) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n * ∑ i, a n i ^ 2) := by
          gcongr
      _ = (n : ℝ)⁻¹ * ∑ i, a n i ^ 2 := by field_simp
  have hτ : 0 ≤ τ2 := by
    by_contra hτ
    push Not at hτ
    have h1 := hW2 (-τ2 / 2) (by linarith)
    have hev : ∀ n : ℕ, Q n {w | -τ2 / 2 < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}
        = 1 := by
      intro n
      convert measure_univ (μ := Q n) using 2
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have : 0 ≤ (n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
      rw [abs_of_pos (by linarith)]
      linarith
    simp only [hev] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  have hT1 : ‖T‖ ≤ 1 := by
    rw [hT, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  -- uniformity over weight vectors close to the conditions
  have hunif : ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ b : Fin n → ℝ, ∑ i, b i = 0 →
      |(n : ℝ)⁻¹ * ∑ i, b i ^ 2 - τ2| ≤ δ → (∀ i, b i ^ 2 ≤ δ * n) →
      ‖rankCharFun (a n) b (√(n : ℝ))⁻¹ - T‖ ≤ η := by
    by_contra hcon
    push Not at hcon
    obtain ⟨η, hη, hbad⟩ := hcon
    have hk : ∀ k : ℕ, ∃ n ≥ k, ∃ b : Fin n → ℝ, ∑ i, b i = 0 ∧
        |(n : ℝ)⁻¹ * ∑ i, b i ^ 2 - τ2| ≤ 1 / ((k : ℝ) + 1) ∧
        (∀ i, b i ^ 2 ≤ 1 / ((k : ℝ) + 1) * n) ∧
        η < ‖rankCharFun (a n) b (√(n : ℝ))⁻¹ - T‖ := fun k => hbad _ (by positivity) k
    choose m hmk b hb0 hb2 hbmax hlt using hk
    have hm : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
    have hb2' : Tendsto (fun k => (m k : ℝ)⁻¹ * ∑ i, b k i ^ 2) atTop (𝓝 τ2) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
        rw [Real.norm_eq_abs]; exact hb2 k) h0
    have hbmax' : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, b k i ^ 2 ≤ ε * m k := by
      intro ε hε
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds hε)]
        with k hk i
      exact (hbmax k i).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
    have hlim := tendsto_rankCharFun hR ha1 ha2 haUI hm b hb0 hb2' hbmax'
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
    exact absurd (hlt k) (not_lt.2 hk.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun n => he.trans_le
    (norm_nonneg _), fun e he => ?_⟩
  obtain ⟨δ, hδ, N, hN⟩ := hunif (e / 4) (by positivity)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Q n {w | δ < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|} < ENNReal.ofReal (e / 8) ∧
      Q n {w | ∃ i, δ * n < centeredWeights w i ^ 2} < ENNReal.ofReal (e / 8) :=
    ((hW2 δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity)))).and
      ((hWmax δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity))))
  filter_upwards [hsmall, eventually_ge_atTop N] with n ⟨h1, h2⟩ hn
  set B1 := {w : Fin n → ℝ | δ < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}
  set B2 := {w : Fin n → ℝ | ∃ i, δ * n < centeredWeights w i ^ 2}
  have hB1m : MeasurableSet B1 :=
    measurableSet_lt measurable_const (by have := measurable_centeredWeights (n := n); fun_prop)
  have hB2m : MeasurableSet B2 := by
    have : B2 = ⋃ i, {w | δ * n < centeredWeights w i ^ 2} := by ext w; simp [B2]
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (by have := measurable_centeredWeights (n := n); fun_prop)
  set f : (Fin n → ℝ) → ℂ := fun w => rankCharFun (a n) (centeredWeights w) (√(n : ℝ))⁻¹
  have hfc : Continuous f := (continuous_rankCharFun_right _ _).comp continuous_centeredWeights
  have hpt : ∀ w, ‖f w - T‖ ≤ e / 4 + 2 * ((B1 ∪ B2).indicator 1 w : ℝ) := by
    intro w
    by_cases hw : w ∈ B1 ∪ B2
    · rw [Set.indicator_of_mem hw, Pi.one_apply]
      calc ‖f w - T‖ ≤ ‖f w‖ + ‖T‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_rankCharFun_le _ _ _) hT1
        _ ≤ e / 4 + 2 * 1 := by linarith
    · rw [Set.indicator_of_notMem hw]
      simp only [Set.mem_union, not_or, B1, B2, Set.mem_ofPred_eq, not_lt, not_exists] at hw
      have := hN n hn (centeredWeights w) (sum_centeredWeights w) hw.1 hw.2
      linarith
  have hfi : Integrable f (Q n) :=
    Integrable.of_bound (C := 1) hfc.aestronglyMeasurable
      (Eventually.of_forall fun w => norm_rankCharFun_le _ _ _)
  have hind : Integrable (fun w => e / 4 + 2 * ((B1 ∪ B2).indicator 1 w : ℝ)) (Q n) :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator (hB1m.union hB2m)
      |>.const_mul 2)
  have hQB : (Q n (B1 ∪ B2)).toReal ≤ e / 4 := by
    have : Q n (B1 ∪ B2) ≤ ENNReal.ofReal (e / 4) :=
      (measure_union_le _ _).trans ((ENNReal.add_lt_add h1 h2).le.trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  calc ‖∫ w, exp ((((√(n : ℝ))⁻¹ * ∑ i, a n i * centeredWeights w i : ℝ) : ℂ) * I) ∂Q n - T‖
      = ‖∫ w, (f w - T) ∂Q n‖ := by
        rw [integral_exp_eq_integral_rankCharFun (hQ n), integral_sub hfi (integrable_const _),
          integral_const]
        simp [f]
    _ ≤ ∫ w, ‖f w - T‖ ∂Q n := norm_integral_le_integral_norm _
    _ ≤ ∫ w, (e / 4 + 2 * ((B1 ∪ B2).indicator 1 w : ℝ)) ∂Q n :=
        integral_mono (hfi.sub (integrable_const _)).norm hind hpt
    _ = e / 4 + 2 * (Q n (B1 ∪ B2)).toReal := by
        rw [integral_add (f := fun _ => e / 4)
          (g := fun w => 2 * ((B1 ∪ B2).indicator 1 w : ℝ)) (integrable_const _)
          ((integrable_const (1 : ℝ)).indicator
          (hB1m.union hB2m) |>.const_mul 2), integral_const_mul,
          integral_indicator_one (hB1m.union hB2m)]
        simp [Measure.real]
    _ ≤ e / 4 + 2 * (e / 4) := by gcongr
    _ < e := by linarith

end ExchangeableCLT

/-! ### The finite-dimensional marginals -/

section Marginal

open Complex
open scoped RealInnerProductSpace

variable {m : ℕ}

/-- The law of `n^{-1/2} ∑ᵢ (Wᵢ − W̄) yᵢ` for fixed vectors `yᵢ ∈ ℝᵐ` and weights with law `Q`. -/
noncomputable def exchMeanLaw {n : ℕ} (Q : Measure (Fin n → ℝ))
    (y : Fin n → EuclideanSpace ℝ (Fin m)) : Measure (EuclideanSpace ℝ (Fin m)) :=
  Q.map fun w => (√(n : ℝ))⁻¹ • ∑ i, centeredWeights w i • y i

/-- `w ↦ n^{-1/2} ∑ (wᵢ − w̄) yᵢ` is continuous. -/
theorem continuous_exchMeanSum {n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin m)) :
    Continuous fun w : Fin n → ℝ => (√(n : ℝ))⁻¹ • ∑ i, centeredWeights w i • y i := by
  have := continuous_centeredWeights (n := n)
  fun_prop

/-- `y ↦ n^{-1/2} ∑ (wᵢ − w̄) yᵢ` is continuous. -/
theorem continuous_exchMeanSum_vec {n : ℕ} (w : Fin n → ℝ) :
    Continuous fun y : Fin n → EuclideanSpace ℝ (Fin m) =>
      (√(n : ℝ))⁻¹ • ∑ i, centeredWeights w i • y i := by
  fun_prop

/-- `exchMeanLaw` is a probability measure. -/
instance {n : ℕ} (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (y : Fin n → EuclideanSpace ℝ (Fin m)) : IsProbabilityMeasure (exchMeanLaw Q y) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_exchMeanSum y).measurable.aemeasurable).2
    inferInstance

/-- The characteristic function of `n^{-1/2} ∑ (Wᵢ − W̄) yᵢ` at `t` is
`E exp(i n^{-1/2} ∑ ⟪yᵢ, t⟫ (Wᵢ − W̄))`. -/
theorem charFun_exchMeanLaw {n : ℕ} (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (y : Fin n → EuclideanSpace ℝ (Fin m)) (t : EuclideanSpace ℝ (Fin m)) :
    charFun (exchMeanLaw Q y) t = ∫ w, exp ((((√(n : ℝ))⁻¹ *
      ∑ i, ⟪y i, t⟫ * centeredWeights w i : ℝ) : ℂ) * I) ∂Q := by
  rw [charFun_apply, exchMeanLaw, integral_map (continuous_exchMeanSum y).measurable.aemeasurable
    (by fun_prop)]
  congr 1
  funext w
  congr 3
  rw [inner_smul_left, sum_inner]
  simp only [inner_smul_left, conj_trivial, mul_comm]

/-- `w ↦ d_BL(L(n^{-1/2} ∑ ξᵢ yᵢ), N)` is lower semicontinuous, hence measurable, in the
vectors `y`: it is a supremum of continuous functions (dominated convergence). -/
theorem measurable_dBL_exchMeanLaw {n : ℕ} (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (N : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure N] :
    Measurable fun y : Fin n → EuclideanSpace ℝ (Fin m) => dBL (exchMeanLaw Q y) N := by
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_ciSup (fun y => ⟨2, ?_⟩) fun f => ?_
  · rintro _ ⟨f, rfl⟩
    exact abs_integral_sub_BL1_le_two f.2
  · refine Continuous.lowerSemicontinuous ?_
    refine (Continuous.sub ?_ continuous_const).abs
    have hfc : Continuous (f : EuclideanSpace ℝ (Fin m) → ℝ) := f.2.2.continuous
    have : (fun y : Fin n → EuclideanSpace ℝ (Fin m) =>
        ∫ x, (f : EuclideanSpace ℝ (Fin m) → ℝ) x ∂(exchMeanLaw Q y)) = fun y =>
        ∫ w, (f : EuclideanSpace ℝ (Fin m) → ℝ)
          ((√(n : ℝ))⁻¹ • ∑ i, centeredWeights w i • y i) ∂Q := by
      funext y
      exact integral_map (continuous_exchMeanSum y).measurable.aemeasurable
        hfc.aestronglyMeasurable
    change Continuous (fun y : Fin n → EuclideanSpace ℝ (Fin m) =>
      ∫ x, (f : EuclideanSpace ℝ (Fin m) → ℝ) x ∂(exchMeanLaw Q y))
    rw [this]
    refine continuous_of_dominated (bound := fun _ => 1)
      (fun y => (hfc.comp (continuous_exchMeanSum y)).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact f.2.1 _)
      (integrable_const _) (Eventually.of_forall fun w => hfc.comp
        (continuous_exchMeanSum_vec w))

/-- Uniform square integrability of the scores `⟪yᵢ, t⟫` from that of `‖yᵢ‖`. -/
theorem unifSqIntegrable_inner {y : ℕ → EuclideanSpace ℝ (Fin m)} {g : ℕ → ℝ}
    (hg : ∀ M : ℕ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if (M : ℝ) < ‖y i‖ then ‖y i‖ ^ 2 else 0)) atTop (𝓝 (g M)))
    (hg0 : Tendsto g atTop (𝓝 0)) (t : EuclideanSpace ℝ (Fin m)) :
    UnifSqIntegrable fun n (i : Fin n) => ⟪y i, t⟫ := by
  intro η hη
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨0, Eventually.of_forall fun n => ?_⟩
    simp [tailSqSum, hη.le]
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  set c := η / (2 * ‖t‖ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨M, hM⟩ := (hg0.eventually (gt_mem_nhds hc0)).exists
  refine ⟨M * ‖t‖, ?_⟩
  filter_upwards [(hg M).eventually (gt_mem_nhds (show g M < 2 * c by linarith))] with n hn
  have hpt : ∀ i : Fin n, (if M * ‖t‖ < |⟪y i, t⟫| then ⟪y i, t⟫ ^ 2 else 0) ≤
      ‖t‖ ^ 2 * (if (M : ℝ) < ‖y i‖ then ‖y i‖ ^ 2 else 0) := by
    intro i
    have hcs : |⟪y i, t⟫| ≤ ‖y i‖ * ‖t‖ := abs_real_inner_le_norm _ _
    split_ifs with h1 h2
    · rw [← sq_abs]
      calc |⟪y i, t⟫| ^ 2 ≤ (‖y i‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ‖t‖ ^ 2 * ‖y i‖ ^ 2 := by ring
    · exfalso
      have : (M : ℝ) * ‖t‖ < ‖y i‖ * ‖t‖ := h1.trans_le hcs
      exact h2 (lt_of_mul_lt_mul_right this ht0.le)
    · positivity
    · simp
  calc (n : ℝ)⁻¹ * tailSqSum (fun i : Fin n => ⟪y i, t⟫) (M * ‖t‖)
      ≤ (n : ℝ)⁻¹ * (‖t‖ ^ 2 * ∑ i : Fin n,
          (if (M : ℝ) < ‖y i‖ then ‖y i‖ ^ 2 else 0)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
        rw [tailSqSum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hpt i
    _ = ‖t‖ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (if (M : ℝ) < ‖y i‖ then ‖y i‖ ^ 2 else 0)) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => if (M : ℝ) < ‖y i‖ then ‖y i‖ ^ 2 else 0) n]
        ring
    _ ≤ ‖t‖ ^ 2 * (2 * c) := by gcongr
    _ = η := by rw [hc]; field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The conditional central limit theorem for exchangeable weights, almost surely in the
data** (proof of Theorem 3.7.13, p. 502, first paragraph): for i.i.d. square-integrable
vectors `Yᵢ ∈ ℝᵐ` and exchangeable weights satisfying the in-probability conditions of
`tendsto_integral_exp_exchangeable`, for almost every `ω` the law of
`n^{-1/2} ∑_{i<n} (Wₙᵢ − W̄ₙ) Yᵢ(ω)` converges to `N(0, τ² cov Y₀)` in the bounded Lipschitz
distance. The scores `aₙᵢ = ⟪Yᵢ(ω), t⟫` satisfy the conditions of Lemma 3.7.15 almost surely
by the strong law of large numbers. -/
theorem ae_tendsto_dBL_exchMeanLaw (hR : RankCLT) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ) (hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (h2 : MemLp (Y 0) 2 μ) (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0)) (hτ : 0 ≤ τ2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => dBL (exchMeanLaw (Q n) (fun i : Fin n => Y i ω))
      (multivariateGaussian 0 (τ2 • covMatrix μ (Y 0)))) atTop (𝓝 0) := by
  have hS := (posSemidef_covMatrix h2).smul hτ
  set g : ℕ → Ω → ℝ := fun M ω => if (M : ℝ) < ‖Y 0 ω‖ then ‖Y 0 ω‖ ^ 2 else 0 with hg
  have hn2 : Integrable (fun ω => ‖Y 0 ω‖ ^ 2) μ := h2.integrable_norm_pow two_ne_zero
  have hgm : ∀ M : ℕ, Measurable fun z : EuclideanSpace ℝ (Fin m) =>
      if (M : ℝ) < ‖z‖ then ‖z‖ ^ 2 else 0 := fun M =>
    Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      (measurable_norm.pow_const 2) measurable_const
  have hgi : ∀ M : ℕ, Integrable (g M) μ := fun M =>
    hn2.mono ((hgm M).comp (hY 0)).aestronglyMeasurable (Eventually.of_forall fun ω => by
      simp only [hg]
      split_ifs <;> simp)
  have hgSLLN : ∀ M : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (if (M : ℝ) < ‖Y i ω‖ then ‖Y i ω‖ ^ 2 else 0)) atTop (𝓝 (∫ ω, g M ω ∂μ)) := by
    intro M
    have := strong_law_ae (fun i ω => if (M : ℝ) < ‖Y i ω‖ then ‖Y i ω‖ ^ 2 else 0) (hgi M)
      (fun i j hij => (hind.indepFun hij).comp (hgm M) (hgm M)) (fun i => (hid i).comp (hgm M))
    simpa [smul_eq_mul] using this
  have hg0 : Tendsto (fun M : ℕ => ∫ ω, g M ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun ω => ‖Y 0 ω‖ ^ 2)
      (F := fun (M : ℕ) ω => g M ω) (f := fun _ => 0)
      (fun M => (hgi M).aestronglyMeasurable) hn2
      (fun M => Eventually.of_forall fun ω => by
        simp only [hg, Real.norm_eq_abs]
        split_ifs <;> simp)
      (Eventually.of_forall fun ω => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖Y 0 ω‖⌉₊] with M hM
        have : ‖Y 0 ω‖ ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        simp [hg, not_lt.2 this])
    simpa using h
  filter_upwards [ae_tendsto_mean_and_moments Y hind hid h2, ae_all_iff.2 hgSLLN]
    with ω ⟨hmean, hmom⟩ hgω
  refine tendsto_dBL_of_tendsto_charFun (Eventually.of_forall fun n => inferInstance)
    fun t => ?_
  simp_rw [charFun_exchMeanLaw]
  rw [charFun_multivariateGaussian hS, inner_zero_right, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_covMatrix_mulVec h2 t]
  -- the scores
  set a : ∀ n : ℕ, Fin n → ℝ := fun n i => ⟪Y i ω, t⟫ with ha
  have ha1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i) atTop (𝓝 ⟪μ[Y 0], t⟫) := by
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin m) => ⟪x, t⟫ := by fun_prop
    have h := (hc.tendsto _).comp hmean
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, ha, inner_smul_left, conj_trivial, sum_inner]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ⟪Y i ω, t⟫) n]
  have ha2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, a n i ^ 2) atTop
      (𝓝 (∑ j, ∑ l, t j * t l * μ[fun ω => Y 0 ω j * Y 0 ω l])) := by
    have h : Tendsto (fun n : ℕ => ∑ j, ∑ l, t j * t l *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω j * Y i ω l)) atTop
        (𝓝 (∑ j, ∑ l, t j * t l * μ[fun ω => Y 0 ω j * Y 0 ω l])) :=
      tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => (hmom j l).const_mul _
    refine h.congr fun n => ?_
    simp only [ha]
    rw [Fin.sum_univ_eq_sum_range (fun i => ⟪Y i ω, t⟫ ^ 2) n]
    simp only [inner_sq_eq_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have haUI : UnifSqIntegrable a := unifSqIntegrable_inner (y := fun i => Y i ω) hgω hg0 t
  have h := tendsto_integral_exp_exchangeable hR ha1 ha2 haUI Q hQ hW2 hWmax
  convert h using 2
  rw [Complex.ofReal_exp]
  congr 1
  push_cast [smul_eq_mul]
  ring

end Marginal

/-! ### The weight conditions (3.7.8) -/

section WeightConditions

variable {n : ℕ}

/-- **The weight factor for identically distributed weights** (proof of Lemma 3.7.7, p. 500):
if every coordinate of `ξ(W)` has law `R` under `Q`, then
`E ∫₀^∞ √#{i : |ξᵢ| > t} dt ≤ √n ‖ξ₁‖_{2,1}`, by Jensen's inequality. Independence is not
needed. -/
theorem lintegral_layerWeight_le_of_map_eq (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    {ξ : (Fin n → ℝ) → Fin n → ℝ} (hξ : Measurable ξ) (R : Measure ℝ)
    (hR : ∀ i, Q.map (fun w => ξ w i) = R) :
    ∫⁻ w, layerWeight (ξ w) ∂Q ≤ ENNReal.ofReal √(n : ℝ) * lorentzNorm R 2 := by
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal √(levelCount (ξ p.1) p.2 : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp
      (measurable_levelCount_uncurry.comp ((hξ.comp measurable_fst).prodMk measurable_snd))
  simp only [layerWeight]
  rw [lintegral_lintegral_swap (f := fun w t => ENNReal.ofReal √(levelCount (ξ w) t : ℝ))
    hm.aemeasurable, lorentzNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  have hs : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hcount : ∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ∂Q = n * R {x | t < |x|} := by
    have hc : ∀ w, (levelCount (ξ w) t : ℝ≥0∞) =
        ∑ i, {x : ℝ | t < |x|}.indicator 1 (ξ w i) := by
      intro w
      rw [levelCount, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : t < |ξ w i| <;> simp [h, Set.indicator]
    simp_rw [hc]
    rw [lintegral_finsetSum (f := fun i w => {x : ℝ | t < |x|}.indicator 1 (ξ w i))
      Finset.univ fun i _ => (measurable_one.indicator hs).comp
        ((measurable_pi_apply i).comp hξ)]
    have : ∀ i : Fin n, ∫⁻ w, {x : ℝ | t < |x|}.indicator 1 (ξ w i) ∂Q = R {x | t < |x|} := by
      intro i
      rw [← hR i, ← lintegral_indicator_one hs,
        lintegral_map (measurable_one.indicator hs)
          (show Measurable fun w => ξ w i from (measurable_pi_apply i).comp hξ)]
    simp [this]
  calc ∫⁻ w, ENNReal.ofReal √(levelCount (ξ w) t : ℝ) ∂Q
      = ∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ^ (2⁻¹ : ℝ) ∂Q := by simp_rw [ofReal_sqrt_natCast]
    _ ≤ (∫⁻ w, (levelCount (ξ w) t : ℝ≥0∞) ∂Q) ^ (2⁻¹ : ℝ) :=
        lintegral_rpow_inv_two_le Q ((measurable_from_nat.comp
          (measurable_levelCount_uncurry.comp (hξ.prodMk measurable_const))).aemeasurable)
    _ = ENNReal.ofReal √(n : ℝ) * R {x | t < |x|} ^ (2⁻¹ : ℝ) := by
        rw [hcount, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ofReal_sqrt_natCast]

/-- Under an exchangeable law the centered weights are identically distributed. -/
theorem IsExchangeableLaw.map_centeredWeights {Q : Measure (Fin n → ℝ)}
    (hQ : IsExchangeableLaw Q) (i j : Fin n) :
    Q.map (fun w => centeredWeights w i) = Q.map (fun w => centeredWeights w j) := by
  have hσ := hQ (Equiv.swap j i)
  have hm : Measurable fun w : Fin n → ℝ => w ∘ Equiv.swap j i :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  conv_rhs => rw [← hσ]
  rw [Measure.map_map (show Measurable fun w : Fin n → ℝ => centeredWeights w j from
    (measurable_pi_apply j).comp measurable_centeredWeights) hm]
  congr 1
  funext w
  simp [centeredWeights_comp_perm]

/-- **The first condition of (3.7.8) gives the layer condition** of
`tendsto_measure_dBL_exchCondLaw`: for an exchangeable law,
`E ∫₀^∞ √#{i : |Wᵢ − W̄| > t} dt ≤ √n ‖W₁ − W̄‖_{2,1}`. -/
theorem lintegral_layerWeight_centeredWeights_le {Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsExchangeableLaw Q) (i : Fin n) :
    ∫⁻ w, layerWeight (centeredWeights w) ∂Q ≤
      ENNReal.ofReal √(n : ℝ) * lorentzNorm (Q.map fun w => centeredWeights w i) 2 :=
  lintegral_layerWeight_le_of_map_eq Q measurable_centeredWeights _
    fun j => hQ.map_centeredWeights j i

/-- **The second condition of (3.7.8) implies `n⁻¹ maxᵢ ξₙᵢ² → 0` in probability** (Markov's
inequality). -/
theorem tendsto_measure_exists_sq_gt {Q : ∀ n : ℕ, Measure (Fin n → ℝ)}
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0) := by
  intro ε hε
  have hε' : ENNReal.ofReal √ε ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hε)).ne'
  have h := ENNReal.Tendsto.const_mul hmax (Or.inr (ENNReal.inv_ne_top.2 hε'))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c := ENNReal.ofReal √(ε * n) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'
  have hcm : c = ENNReal.ofReal √ε * ENNReal.ofReal √(n : ℝ) := by
    rw [hc, Real.sqrt_mul hε.le, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hM : Measurable fun w : Fin n → ℝ => ⨆ i, ‖centeredWeights w i‖ₑ :=
    Measurable.iSup fun i => ((measurable_pi_apply i).comp measurable_centeredWeights).eNorm
  calc Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}
      ≤ Q n {w | c ≤ ⨆ i, ‖centeredWeights w i‖ₑ} := by
        refine measure_mono fun w hw => ?_
        obtain ⟨i, hi⟩ := hw
        show c ≤ ⨆ i, ‖centeredWeights w i‖ₑ
        refine le_iSup_of_le i ?_
        rw [Real.eNorm_eq_ofReal_abs, hc]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hi.le
    _ ≤ (∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) / c :=
        meas_ge_le_lintegral_div hM.aemeasurable hc0 ENNReal.ofReal_ne_top
    _ = (ENNReal.ofReal √ε)⁻¹ * ((ENNReal.ofReal √(n : ℝ))⁻¹ *
          ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) := by
        rw [div_eq_mul_inv, hcm, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
          (Or.inl ENNReal.ofReal_ne_top)]
        ring

end WeightConditions

/-! ### Permuted fixed weights: sampling without replacement (Example 3.7.14) -/

section PermutationWeights

variable {n : ℕ}

/-- The law of `b ∘ R` for a fixed vector `b ∈ ℝⁿ` and a uniform random permutation `R`:
`(n!)⁻¹ ∑_σ δ_{b ∘ σ}`. Every exchangeable law is a mixture of such laws. -/
noncomputable def permWeightLaw (b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  ((n.factorial : ℝ≥0∞))⁻¹ • ∑ σ : Equiv.Perm (Fin n), Measure.dirac (b ∘ σ)

/-- Integrals against `permWeightLaw b` are averages over permutations. -/
theorem lintegral_permWeightLaw (b : Fin n → ℝ) (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ w, g w ∂permWeightLaw b = ((n.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      g (b ∘ σ) := by
  rw [permWeightLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp only [lintegral_dirac]

/-- Probabilities under `permWeightLaw b` are averages over permutations. -/
theorem permWeightLaw_apply (b : Fin n → ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    permWeightLaw b S = ((n.factorial : ℝ≥0∞))⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      S.indicator 1 (b ∘ σ) := by
  rw [← lintegral_indicator_one hS, lintegral_permWeightLaw]

/-- `permWeightLaw b` is a probability measure. -/
instance (b : Fin n → ℝ) : IsProbabilityMeasure (permWeightLaw b) := by
  constructor
  rw [permWeightLaw_apply b MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos n).ne')
    (ENNReal.natCast_ne_top _)

/-- `permWeightLaw b` is exchangeable. -/
theorem isExchangeableLaw_permWeightLaw (b : Fin n → ℝ) :
    IsExchangeableLaw (permWeightLaw b) := by
  intro τ
  have hm : Measurable fun w : Fin n → ℝ => w ∘ τ :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  ext S hS
  rw [Measure.map_apply hm hS, permWeightLaw_apply b (hm hS), permWeightLaw_apply b hS]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Set.indicator, Set.mem_preimage]
    rfl

/-- A permutation does not change `∫₀^∞ √#{i : |wᵢ| > t} dt`. -/
theorem layerWeight_comp_perm (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    layerWeight (w ∘ σ) = layerWeight w := by
  refine lintegral_congr fun t => ?_
  congr 3
  simp only [levelCount, Function.comp_apply]
  exact Finset.card_bij (fun i _ => σ i) (by simp) (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, by simpa using hj, by simp⟩)

/-- **Permuted fixed weights satisfy (3.7.8)** when the fixed vectors do: for
`Q n = permWeightLaw (b n)`, the layer, maximum and variance conditions of
`tendsto_measure_dBL_exchCondLaw` reduce to the same conditions on the centered vectors
`b n − b̄ n`, which are deterministic. -/
theorem permWeightLaw_conditions (b : ∀ n : ℕ, Fin n → ℝ) {L : ℝ≥0∞}
    (hlay : ∀ n : ℕ, layerWeight (centeredWeights (b n)) ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ⨆ i, ‖centeredWeights (b n) i‖ₑ) atTop (𝓝 0)) {τ2 : ℝ}
    (hvar : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, centeredWeights (b n) i ^ 2) atTop (𝓝 τ2)) :
    (∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂permWeightLaw (b n) ≤
      ENNReal.ofReal √(n : ℝ) * L) ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂permWeightLaw (b n)) atTop (𝓝 0) ∧
    ∀ ε > 0, Tendsto (fun n : ℕ => permWeightLaw (b n)
      {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0) := by
  have hconst : ∀ n : ℕ, ∀ g : (Fin n → ℝ) → ℝ≥0∞, (∀ σ : Equiv.Perm (Fin n),
      g (b n ∘ σ) = g (b n)) → ∫⁻ w, g w ∂permWeightLaw (b n) = g (b n) := by
    intro n g hg
    rw [lintegral_permWeightLaw, Finset.sum_congr rfl fun σ _ => hg σ, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos n).ne')
        (ENNReal.natCast_ne_top _), one_mul]
  refine ⟨fun n => ?_, ?_, fun ε hε => ?_⟩
  · rw [hconst n _ fun σ => by rw [centeredWeights_comp_perm, layerWeight_comp_perm]]
    exact hlay n
  · refine hmax.congr fun n => ?_
    rw [hconst n (fun w => ⨆ i, ‖centeredWeights w i‖ₑ) fun σ => ?_]
    simp only [centeredWeights_comp_perm, Function.comp_apply]
    exact (Equiv.iSup_comp (g := fun i => ‖centeredWeights (b n) i‖ₑ) σ)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hvar.sub_const τ2).abs.eventually (gt_mem_nhds (by simpa using hε))]
      with n hn
    have hSm : MeasurableSet {w : Fin n → ℝ |
        ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|} :=
      measurableSet_lt measurable_const
        (by have := measurable_centeredWeights (n := n); fun_prop)
    rw [permWeightLaw_apply _ hSm, Finset.sum_eq_zero fun σ _ => ?_, mul_zero]
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_lt, centeredWeights_comp_perm, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => centeredWeights (b n) i ^ 2)]
    exact hn.le

/-- `√(x + y) ≤ √x + √y` for `x, y ≥ 0`. -/
theorem sqrt_add_le_sqrt_add_sqrt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x + y) ≤ √x + √y :=
  calc √(x + y) ≤ √((√x + √y) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
          mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)])
    _ = √x + √y := Real.sqrt_sq (by positivity)

/-- The layer weight of a vector bounded by `a` on `S` and by `c` off `S`:
`∫₀^∞ √#{i : |wᵢ| > t} dt ≤ √#S a + √#Sᶜ c`. -/
theorem layerWeight_le_of_two_level {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ)
    (S : Finset ι) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hS : ∀ i ∈ S, |w i| ≤ a)
    (hSc : ∀ i ∉ S, |w i| ≤ c) :
    layerWeight w ≤ ENNReal.ofReal (√(S.card : ℝ) * a + √(Sᶜ.card : ℝ) * c) := by
  have hpt : ∀ t, ENNReal.ofReal √(levelCount w t : ℝ) ≤
      (Iio a).indicator (fun _ => ENNReal.ofReal √(S.card : ℝ)) t +
        (Iio c).indicator (fun _ => ENNReal.ofReal √(Sᶜ.card : ℝ)) t := by
    intro t
    have hcount : (levelCount w t : ℝ) ≤ (if t < a then (S.card : ℝ) else 0) +
        (if t < c then (Sᶜ.card : ℝ) else 0) := by
      have hsub : Finset.univ.filter (fun i => t < |w i|) ⊆
          (if t < a then S else ∅) ∪ (if t < c then Sᶜ else ∅) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hiS : i ∈ S
        · have : t < a := hi.trans_le (hS i hiS)
          simp [this, hiS]
        · have : t < c := hi.trans_le (hSc i hiS)
          simp [this, hiS]
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h' : (levelCount w t : ℝ) ≤ ((if t < a then S else ∅).card : ℝ) +
          ((if t < c then Sᶜ else ∅).card : ℝ) := by exact_mod_cast this
      refine h'.trans (le_of_eq ?_)
      split_ifs <;> simp
    have hsq : √(levelCount w t : ℝ) ≤ (if t < a then √(S.card : ℝ) else 0) +
        (if t < c then √(Sᶜ.card : ℝ) else 0) := by
      refine (Real.sqrt_le_sqrt hcount).trans ?_
      split_ifs
      · exact sqrt_add_le_sqrt_add_sqrt_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · simp
      · simp
      · simp
    refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
    rw [ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity)]
    refine add_le_add ?_ ?_ <;> simp only [Set.indicator, Set.mem_Iio] <;> split_ifs <;> simp
  calc layerWeight w ≤ ∫⁻ t in Ioi 0, ((Iio a).indicator (fun _ => ENNReal.ofReal √(S.card : ℝ))
        t + (Iio c).indicator (fun _ => ENNReal.ofReal √(Sᶜ.card : ℝ)) t) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal √(S.card : ℝ) * ENNReal.ofReal a +
        ENNReal.ofReal √(Sᶜ.card : ℝ) * ENNReal.ofReal c := by
        rw [lintegral_add_left ((measurable_const.indicator measurableSet_Iio)),
          lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const measurableSet_Iio,
          Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.inter_comm, Set.Ioi_inter_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
          Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- `p √(q/p) = √(p q)` for `p ≥ 0`. -/
theorem mul_sqrt_div_self {p : ℝ} (hp : 0 ≤ p) (q : ℝ) : p * √(q / p) = √(p * q) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  rw [show p * √(q / p) = √(p ^ 2) * √(q / p) by rw [Real.sqrt_sq hp],
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- **The weights of the bootstrap without replacement** (Example 3.7.14, p. 502), centered:
`√((n − k)/k)` on the first `k` coordinates and `−√(k/(n − k))` on the others. The book's
weights `n (k (n − k))^{-1/2} 1{i ≤ k}` (a row of `k` copies of `n (k (n − k))^{-1/2}` and
`n − k` zeros, ordered at random) differ from these by the constant `√(k/(n − k))`
(`centeredWeights_withoutReplacement`), which does not change the bootstrap process. With
`k n = n − h n`, `h n → ∞`, these are the weights of the delete-`hₙ` jackknife. -/
noncomputable def withoutReplacementWeights (n k : ℕ) : Fin n → ℝ := fun i =>
  if (i : ℕ) < k then √(((n : ℝ) - k) / k) else -√((k : ℝ) / ((n : ℝ) - k))

/-- The without-replacement weights sum to zero. -/
theorem sum_withoutReplacementWeights {n k : ℕ} (hk : k ≤ n) :
    ∑ i, withoutReplacementWeights n k i = 0 := by
  have hcard : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hk
  have hcard' : (Finset.univ.filter fun i : Fin n => ¬ (i : ℕ) < k).card = n - k := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard,
      Finset.card_univ, Fintype.card_fin]
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by push_cast [hk]; ring
  simp only [withoutReplacementWeights]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, hcard', nsmul_eq_mul,
    nsmul_eq_mul, hnk, mul_neg, mul_sqrt_div_self (Nat.cast_nonneg _),
    mul_sqrt_div_self (sub_nonneg.2 (by exact_mod_cast hk)), mul_comm,
    add_neg_cancel]

/-- The without-replacement weights are centered. -/
theorem centeredWeights_withoutReplacement {n k : ℕ} (hk : k ≤ n) :
    centeredWeights (withoutReplacementWeights n k) = withoutReplacementWeights n k := by
  funext i
  simp [centeredWeights, sum_withoutReplacementWeights hk]

/-- The book's weights `n (k (n − k))^{-1/2} 1{i < k}` have the centered weights
`withoutReplacementWeights n k`, for `0 < k < n`. -/
theorem centeredWeights_indicator_lt_eq_withoutReplacementWeights {n k : ℕ} (hk0 : 0 < k)
    (hkn : k < n) :
    centeredWeights (fun i : Fin n => if (i : ℕ) < k then (n : ℝ) / √((k : ℝ) * (n - k)) else 0) =
      withoutReplacementWeights n k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  set c := √((k : ℝ) / ((n : ℝ) - k)) with hc
  have hsplit : (fun i : Fin n => if (i : ℕ) < k then (n : ℝ) / √((k : ℝ) * (n - k)) else 0) =
      fun i => withoutReplacementWeights n k i + c := by
    funext i
    simp only [withoutReplacementWeights]
    split_ifs
    · have h1 : √(((n : ℝ) - k) / k) = ((n : ℝ) - k) / √((k : ℝ) * (n - k)) := by
        rw [Real.sqrt_div' _ hk'.le, Real.sqrt_mul hk'.le]
        have : 0 < √((n : ℝ) - k) := Real.sqrt_pos.2 hnk
        have : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
        field_simp
        rw [Real.sq_sqrt hnk.le]
      have h2 : c = (k : ℝ) / √((k : ℝ) * (n - k)) := by
        rw [hc, Real.sqrt_div' _ hnk.le, Real.sqrt_mul hk'.le]
        have : 0 < √((n : ℝ) - k) := Real.sqrt_pos.2 hnk
        have : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
        field_simp
        rw [Real.sq_sqrt hk'.le]
      rw [h1, h2, ← add_div]
      ring_nf
    · ring
  rw [hsplit]
  funext i
  have h := congrFun (centeredWeights_withoutReplacement hkn.le) i
  simp only [centeredWeights, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h ⊢
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  linarith

/-- **The without-replacement weights satisfy the conditions of Theorem 3.7.13** (Example
3.7.14, p. 502) with `τ² = 1`, provided `k → ∞` and `n − k → ∞`: the layer condition holds
with `L = 2` for all `k ≤ n` (`∫₀^∞ √#{i : |ξᵢ| > t} dt ≤ √k √((n − k)/k) + √(n − k) √(k/(n − k))
≤ 2 √n`), `n^{-1/2} maxᵢ |ξᵢ| ≤ k^{-1/2} + (n − k)^{-1/2}` and `n⁻¹ ∑ ξᵢ² = 1` once
`0 < k < n`. The book verifies (3.7.8) in place of the layer condition. -/
theorem withoutReplacementWeights_conditions {k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hk : Tendsto k atTop atTop) (hnk : Tendsto (fun n => n - k n) atTop atTop) :
    (∀ n : ℕ, layerWeight (centeredWeights (withoutReplacementWeights n (k n))) ≤
      ENNReal.ofReal √(n : ℝ) * 2) ∧
    Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ⨆ i, ‖centeredWeights (withoutReplacementWeights n (k n)) i‖ₑ) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ i, centeredWeights (withoutReplacementWeights n (k n)) i ^ 2) atTop (𝓝 1) := by
  have hcw : ∀ n, centeredWeights (withoutReplacementWeights n (k n)) =
      withoutReplacementWeights n (k n) := fun n => centeredWeights_withoutReplacement (hkn n)
  simp_rw [hcw]
  have hcast : ∀ n, ((n - k n : ℕ) : ℝ) = (n : ℝ) - k n := fun n => by
    push_cast [hkn n]; ring
  set a : ℕ → ℝ := fun n => √(((n : ℝ) - k n) / k n) with ha
  set c : ℕ → ℝ := fun n => √((k n : ℝ) / ((n : ℝ) - k n)) with hc
  have habs : ∀ n (i : Fin n), |withoutReplacementWeights n (k n) i| ≤ a n + c n := by
    intro n i
    simp only [withoutReplacementWeights]
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  refine ⟨fun n => ?_, ?_, ?_⟩
  · classical
    have hS := layerWeight_le_of_two_level (withoutReplacementWeights n (k n))
      (Finset.univ.filter fun i : Fin n => (i : ℕ) < k n) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (a := a n) (c := c n)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [withoutReplacementWeights, hi, ↓reduceIte, a]
        rw [abs_of_nonneg (Real.sqrt_nonneg _)])
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [withoutReplacementWeights, hi, ↓reduceIte, c]
        rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])
    refine hS.trans ?_
    have hcard : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k n).card = k n := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right (hkn n)
    have hcard' : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k n)ᶜ.card = n - k n := by
      rw [Finset.card_compl, hcard, Fintype.card_fin]
    rw [hcard, hcard', hcast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnk0 : (0 : ℝ) ≤ (n : ℝ) - k n := sub_nonneg.2 (by exact_mod_cast hkn n)
    have h1 : √(k n : ℝ) * a n ≤ √(n : ℝ) := by
      rw [ha, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rcases (Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [mul_div_cancel₀ _ h0.ne']; linarith
    have h2 : √((n : ℝ) - k n) * c n ≤ √(n : ℝ) := by
      rw [hc, ← Real.sqrt_mul hnk0]
      refine Real.sqrt_le_sqrt ?_
      rcases hnk0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [mul_div_cancel₀ _ h0.ne']; exact_mod_cast hkn n
    linarith
  · -- the maximum
    have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    have hnkR : Tendsto (fun n : ℕ => (n : ℝ) - k n) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hnk).congr fun n => hcast n
    have hup : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (√(1 / (k n : ℝ)) + √(1 / ((n : ℝ) - k n))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n => √(1 / (k n : ℝ))) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp (by
          simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hkR)
      have h2 : Tendsto (fun n : ℕ => √(1 / ((n : ℝ) - k n))) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact (Real.continuous_sqrt.tendsto 0).comp (by
          simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hnkR)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hnk0 : (0 : ℝ) ≤ (n : ℝ) - k n := sub_nonneg.2 (by exact_mod_cast hkn n)
    have hM : (⨆ i, ‖withoutReplacementWeights n (k n) i‖ₑ) ≤ ENNReal.ofReal (a n + c n) :=
      iSup_le fun i => by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (habs n i)
    calc (ENNReal.ofReal √(n : ℝ))⁻¹ * ⨆ i, ‖withoutReplacementWeights n (k n) i‖ₑ
        ≤ (ENNReal.ofReal √(n : ℝ))⁻¹ * ENNReal.ofReal (a n + c n) := mul_le_mul_right hM _
      _ = ENNReal.ofReal ((a n + c n) / √(n : ℝ)) := by
          rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le),
            div_eq_inv_mul]
      _ ≤ ENNReal.ofReal (√(1 / (k n : ℝ)) + √(1 / ((n : ℝ) - k n))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [add_div]
          refine add_le_add ?_ ?_
          · rw [ha, ← Real.sqrt_div' _ hn'.le]
            refine Real.sqrt_le_sqrt ?_
            rw [div_div, one_div]
            rcases (Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n).eq_or_lt with h0 | h0
            · rw [← h0]; simp
            · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h0]
              nlinarith
          · rw [hc, ← Real.sqrt_div' _ hn'.le]
            refine Real.sqrt_le_sqrt ?_
            rw [div_div, one_div]
            rcases hnk0.eq_or_lt with h0 | h0
            · rw [← h0]; simp
            · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h0]
              have : (k n : ℝ) ≤ n := by exact_mod_cast hkn n
              nlinarith
  · -- the variance
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0, hnk.eventually_gt_atTop 0] with n hk0 hnk0
    have hk' : (0 : ℝ) < k n := by exact_mod_cast hk0
    have hnk' : (0 : ℝ) < (n : ℝ) - k n := by rw [← hcast]; exact_mod_cast hnk0
    have hcard : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k n).card = k n := by
      rw [Fin.card_filter_val_lt]; exact min_eq_right (hkn n)
    have hcard' : (Finset.univ.filter fun i : Fin n => ¬ (i : ℕ) < k n).card = n - k n := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard,
        Finset.card_univ, Fintype.card_fin]
    have hsq : ∀ i : Fin n, withoutReplacementWeights n (k n) i ^ 2 =
        if (i : ℕ) < k n then ((n : ℝ) - k n) / k n else (k n : ℝ) / ((n : ℝ) - k n) := by
      intro i
      simp only [withoutReplacementWeights]
      split_ifs
      · exact Real.sq_sqrt (by positivity)
      · rw [neg_sq]; exact Real.sq_sqrt (by positivity)
    simp_rw [hsq]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard, hcard', nsmul_eq_mul,
      nsmul_eq_mul, hcast]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hkn n; omega)
    field_simp
    ring

end PermutationWeights

/-! ### Theorem 3.7.13 -/

section Main

open scoped RealInnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The limit `τ²` of `n⁻¹ ∑ᵢ ξₙᵢ²` in probability is nonnegative. -/
theorem nonneg_of_tendsto_measure_centeredWeights {Q : ∀ n : ℕ, Measure (Fin n → ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    0 ≤ τ2 := by
  by_contra hτ
  push Not at hτ
  have h1 := hW2 (-τ2 / 2) (by linarith)
  have hev : ∀ n : ℕ, Q n {w | -τ2 / 2 < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}
      = 1 := by
    intro n
    convert measure_univ (μ := Q n) using 2
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have : 0 ≤ (n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [abs_of_pos (by linarith)]
    linarith
  simp only [hev] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

omit [MeasurableSpace 𝒳] in
/-- The marginal `(Ĝₙ φⱼ)ⱼ` of the conditional law is `exchMeanLaw` of the vectors
`(φⱼ(xᵢ))ⱼ`. -/
theorem map_coordVec_exchCondLaw {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕) {n : ℕ}
    (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) :
    (exchCondLaw hG Q x).map (coordVec φ) =
      exchMeanLaw Q (fun i => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) (x i)) := by
  rw [exchCondLaw, Measure.map_map (continuous_coordVec φ).measurable
    (continuous_exchProc hG x).measurable, exchMeanLaw]
  congr 1
  funext w
  ext j
  simp [coordVec, Finset.mul_sum]

/-- **Marginal convergence of the conditional exchangeable bootstrap in probability** (proof of
Theorem 3.7.13, p. 502, first paragraph): for finitely many members `φ₁, …, φₘ` of `𝓕`, the
bounded Lipschitz distance between the conditional law of `(Ĝₙ φⱼ)ⱼ` and the limit marginal
`N(0, τ² cov(φ(X₀)))` tends to zero in outer probability (indeed almost surely). -/
theorem tendsto_measure_dBL_map_coordVec_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ 𝓕, Measurable f) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {m : ℕ} (φ : Fin m → 𝓕)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    (hWmax : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ∃ i, ε * n < centeredWeights w i ^ 2}) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ν.map (coordVec φ) = multivariateGaussian 0
      (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))}) atTop (𝓝 0) := by
  have hτ := nonneg_of_tendsto_measure_centeredWeights hW2
  have hG2' : MemLp G 2 (μ.map (X 0)) := by rw [hP]; exact hG2
  set ψ : 𝒳 → EuclideanSpace ℝ (Fin m) := fun z => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) z
    with hψ
  have hψm : Measurable ψ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hFm _ (φ j).2)
  set Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω => ψ (X i ω) with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => hψm.comp (hX i)
  have hYind : iIndepFun Y μ := hind.comp (fun _ => ψ) fun _ => hψm
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i => (hid i).comp hψm
  have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
    (memLp_comp_of_envelope (hX 0) hG2' (hFm _ (φ j).2) (hG _ (φ j).2)).2
  have hY2 : MemLp (Y 0) 2 μ := MemLp.of_eval_piLp fun j => hφ2 j
  have hcov : covMatrix μ (Y 0) = empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ) := by
    ext j l
    rfl
  set N := multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) (τ2 • covMatrix μ (Y 0))
    with hN
  have hset : ∀ n, {ω | ε < dBL ((exchCondLaw hG (Q n) (fun i : Fin n => X i ω)).map
      (coordVec φ)) (ν.map (coordVec φ))} =
      {ω | ε < dBL (exchMeanLaw (Q n) (fun i : Fin n => Y i ω)) N} := by
    intro n
    ext ω
    simp only [Set.mem_ofPred_eq, hνm, ← hcov, hN, map_coordVec_exchCondLaw]
    rfl
  simp_rw [hset]
  have hae := ae_tendsto_dBL_exchMeanLaw hR Y hYm hYind hYid hY2 Q hQ hW2 hWmax hτ
  have hmeas : ∀ n, Measurable fun ω => dBL (exchMeanLaw (Q n) (fun i : Fin n => Y i ω)) N :=
    fun n => (measurable_dBL_exchMeanLaw (Q n) N).comp
      (measurable_pi_iff.2 fun i : Fin n => hYm i)
  have hTIM := tendstoInMeasure_of_tendsto_ae (fun n => (hmeas n).aestronglyMeasurable) hae
  have h := hTIM (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [edist_dist, Real.dist_eq, sub_zero]
  exact ENNReal.ofReal_le_ofReal (hω.le.trans (le_abs_self _))

/-- **Theorem 3.7.13** (p. 501), **first assertion**, for exchangeable bootstrap weights:
let `X₀, X₁, …` be i.i.d. with law `P`, and let `𝓕` be pointwise measurable with an envelope
`G ∈ L₂(P)`, finite `L₂(P)`-nets at every radius and the Rademacher asymptotic equicontinuity
in mean `hrad` (implied by the Donsker property). For each `n` let the weights
`(Wₙ₁, …, Wₙₙ)` have an exchangeable law `Q n`, independent of the data, whose centered weights
`ξₙᵢ = Wₙᵢ − W̄ₙ` satisfy

* `E ∫₀^∞ √#{i : |ξₙᵢ| > t} dt ≤ √n L` (`hlay`; implied by `supₙ ‖Wₙ₁ − W̄ₙ‖_{2,1} < ∞`, the
  first condition of (3.7.8), see `lintegral_layerWeight_centeredWeights_le`),
* `n^{-1/2} E maxᵢ |ξₙᵢ| → 0` (`hmax`, the second condition of (3.7.8)),
* `n⁻¹ ∑ᵢ ξₙᵢ² → τ²` in probability (`hW2`, the third condition of (3.7.8)); the condition
  `n⁻¹ maxᵢ ξₙᵢ² → 0` in probability of Lemma 3.7.15 follows from `hmax`
  (`tendsto_measure_exists_sq_gt`).

Let `ν` be a Borel probability measure on `ℓ^∞(𝓕)` with centered Gaussian marginals of
covariance `τ² cov(f(X₀), g(X₀))` and almost all paths uniformly `L₂(P)`-continuous (the law
of `τ 𝔾` for the `P`-Brownian bridge `𝔾`). Then, given the rank central limit theorem
(`RankCLT`, Proposition A.5.3, which the book cites from Hájek (1961) without proof), the
conditional law `exchCondLaw` of `Ĝₙ = n^{-1/2} ∑ᵢ (Wₙᵢ − W̄ₙ) δ_{Xᵢ}` given
`X₀, …, X_{n−1}` converges to `ν` in the bounded Lipschitz distance in outer probability:
`P*(sup_{h ∈ BL₁} |E_W h(Ĝₙ) − ∫ h dν| > ε) → 0`.

Deviations from the book: the weights need not be nonnegative and `τ² = 0` is allowed (the
book assumes `Wₙᵢ ≥ 0` and `c² > 0`); the class hypotheses are those of the library's
bootstrap theorems in place of "Donsker with `𝓕_δ` and `𝓕²_∞` measurable"; the measurability
clause and the almost sure assertion are proved as
`condAsymptoticallyMeasurableOuterProb_exchProc` and
`ae_tendsto_dBL_exchCondLaw` (`Statistics/ExchangeableBootstrapAS.lean`). The equicontinuity half
(`exists_eventually_measure_lintegral_osc_exchCondLaw_le`) does not use exchangeability. -/
theorem tendsto_measure_dBL_exchCondLaw (hR : RankCLT) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)}
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 P δ) y ∂(Measure.pi fun _ : Fin k => P) ≤
        ENNReal.ofReal ε)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0))
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (hνm : ∀ k (φ : Fin k → 𝓕), ν.map (coordVec φ) = multivariateGaussian 0
      (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)))
    (hνc : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 P < ENNReal.ofReal δ → |z s - z t| ≤ ε) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (exchCondLaw hG (Q n)
      (fun i : Fin n => X i ω)) ν}) atTop (𝓝 0) := by
  intro ε hε
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf =>
    hG2.of_le (hpm.1 f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hG f hf z).trans (le_abs_self _))
  have hε₃ : 0 < ε / 3 := by positivity
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  -- the oscillation term
  obtain ⟨δ, hδ, hev1⟩ := exists_eventually_measure_lintegral_osc_exchCondLaw_le hX hind hid hP
    hpm hG2 hG hnet hrad Q hmax hL hlay hε₃ (half_pos hr)
  -- the approximation error of the limit along nets of radius below `δ`
  have hνc' : ∀ᵐ z ∂ν, ∀ ε > 0, ∃ δ > 0, ∀ s t, l2Dist P 𝓕 s t < δ →
      |z s - z t| ≤ ε := by
    filter_upwards [hνc] with z hz ε' hε'
    obtain ⟨δ', hδ', hzδ⟩ := hz ε' hε'
    refine ⟨δ', hδ', fun s t hst => hzδ s t ?_⟩
    rw [← ENNReal.ofReal_toReal ((hf2 s s.2).sub (hf2 t t.2)).eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
  have hr0' : ∀ N : ℕ, 0 < min δ (1 / ((N : ℝ) + 1)) := fun N => lt_min hδ (by positivity)
  choose k φ jf hjf using fun N : ℕ => exists_fin_net hnet (hr0' N)
  have hrad0 : Tendsto (fun N : ℕ => min δ (1 / ((N : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun N => (hr0' N).le) (fun N => min_le_right _ _)
  obtain ⟨N, hN⟩ := ((tendsto_integral_min_norm_sub_proj ν hνc' φ jf hrad0 hjf).eventually
    (gt_mem_nhds hε₃)).exists
  have hjfN : ∀ t, l2Dist P 𝓕 t (φ N (jf N t)) < δ := fun t =>
    (hjf N t).trans_le (min_le_left _ _)
  -- the marginal term
  have hev2 := (tendsto_measure_dBL_map_coordVec_exchCondLaw hR hX hind hid hP hpm.1 hG2 hG
    (φ N) Q hQ hW2 (tendsto_measure_exists_sq_gt hmax) (hνm _ _) hε₃).eventually
      (Iic_mem_nhds (ENNReal.ofReal_pos.2 (half_pos hr)))
  filter_upwards [hev1, hev2] with n h1 h2
  set L : Ω → Measure (LInf 𝓕) := fun ω => exchCondLaw hG (Q n) (fun i : Fin n => X i ω)
    with hL_def
  have hsub : {ω | ε < dBL (L ω) ν} ⊆
      {ω | ENNReal.ofReal (ε / 3) <
        ∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(L ω)} ∪
      {ω | ε / 3 < dBL ((L ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))} := by
    intro ω hω
    have hω' : ε < dBL (L ω) ν := hω
    have hd := dBL_le_osc_add_marginal (L ω) ν (φ N) (jf N) hjfN
    by_cases hA : ε / 3 < (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z))
        ∂(L ω)).toReal
    · left
      have hne : (∫⁻ z, ENNReal.ofReal (min 2 (oscSup (l2Dist P 𝓕) δ z)) ∂(L ω)) ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.toReal_top] at hA
        linarith
      exact (ENNReal.ofReal_lt_iff_lt_toReal hε₃.le hne).2 hA
    · right
      change ε / 3 < dBL ((L ω).map (coordVec (φ N))) (ν.map (coordVec (φ N)))
      have hA' := not_lt.1 hA
      linarith
  calc μ {ω | ε < dBL (L ω) ν} ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves]
    _ ≤ η := hrη.le

/-- **Theorem 3.7.13 for Donsker classes with the limit constructed**: under the hypotheses of
`tendsto_measure_dBL_exchCondLaw`, with the Rademacher condition `hrad` replaced by the
asymptotic equicontinuity of the empirical process (`haec`, which with `hnet` is the Donsker
property), the empirical process converges weakly to a tight law `ν` (the `P`-Brownian bridge)
and the conditional law of `Ĝₙ` converges to the law of `τ 𝔾`, `ν ∘ (τ ·)⁻¹`, in the bounded
Lipschitz distance in outer probability. -/
theorem exists_weakConv_and_tendsto_measure_dBL_exchCondLaw (hR : RankCLT)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : μ.map (X 0) = P) {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε)
    (haec : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) (fun i : Fin n => X i ω)|} ≤ η)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => μ) (fun n ω => empProcLInf P (hG2.integrable one_le_two) hG
        (fun i : Fin n => X i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => μ {ω | ε < dBL (exchCondLaw hG (Q n)
        (fun i : Fin n => X i ω)) (ν.map fun z => √τ2 • z)}) atTop (𝓝 0) := by
  subst hP
  have hτ := nonneg_of_tendsto_measure_centeredWeights hW2
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 (μ.map (X 0)) := fun f hf =>
    (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 f hf) (hG f hf)).1
  obtain ⟨ν, hνp, htight, hw, hmarg⟩ := exists_weakConv_empProcLInf hX hind hid hpm.1
    (hG2.integrable one_le_two) hG hf2 hnet haec
  have : IsProbabilityMeasure ν := hνp
  have hradΩ := exists_lintegral_radSupMean_pairDiff_le_of_donsker hX hind hid hpm hG2 hG haec
  have hrad : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∫⁻ y, radSupMean (pairDiff 𝓕 (μ.map (X 0)) δ) y
        ∂(Measure.pi fun _ : Fin k => μ.map (X 0)) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, K₀, hK⟩ := hradΩ ε hε
    refine ⟨δ, hδ, K₀, fun k hk => le_trans ?_ (hK k hk)⟩
    rw [← map_fun_eq_pi hX hind hid (g := fun i : Fin k => (i : ℕ)) Fin.val_injective]
    exact lintegral_map_le _ (measurable_pi_iff.2 fun i : Fin k => hX i).aemeasurable
  set σ := √τ2 with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = τ2 := Real.sq_sqrt hτ
  have hsm : Continuous fun z : LInf 𝓕 => σ • z := continuous_const_smul σ
  have : IsProbabilityMeasure (ν.map fun z => σ • z) :=
    (Measure.isProbabilityMeasure_map_iff hsm.measurable.aemeasurable).2 inferInstance
  have hνm : ∀ k (φ : Fin k → 𝓕), (ν.map fun z => σ • z).map (coordVec φ) =
      multivariateGaussian 0 (τ2 • empiricalCovMatrix μ X fun j => (φ j : 𝒳 → ℝ)) := by
    intro k φ
    have hφ2 : ∀ j, MemLp ((φ j : 𝒳 → ℝ) ∘ X 0) 2 μ := fun j =>
      (memLp_comp_of_envelope (hX 0) hG2 (hpm.1 _ (φ j).2) (hG _ (φ j).2)).2
    have hcomp : coordVec φ ∘ (fun z : LInf 𝓕 => σ • z) =
        (fun v : EuclideanSpace ℝ (Fin k) => σ • v) ∘ coordVec φ := by
      funext z
      ext j
      simp [coordVec]
    rw [Measure.map_map (continuous_coordVec φ).measurable hsm.measurable, hcomp,
      ← Measure.map_map (continuous_const_smul σ).measurable (continuous_coordVec φ).measurable,
      map_coordVec_eq (hmarg k φ),
      multivariateGaussian_map_const_smul (posSemidef_empiricalCovMatrix hφ2) σ, hσ2]
  have hνc0 := ae_uniformContinuous_empProcLInf_limit (hG2.integrable one_le_two) hG hf2 haec hw
  have hνc : ∀ᵐ z ∂(ν.map fun z => σ • z), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : 𝓕,
      eLpNorm ((s : 𝒳 → ℝ) - (t : 𝒳 → ℝ)) 2 (μ.map (X 0)) < ENNReal.ofReal δ →
        |z s - z t| ≤ ε := by
    rcases hσ0.eq_or_lt with h0 | hpos
    · have hfun : (fun z : LInf 𝓕 => σ • z) = fun _ => 0 := by
        funext z; rw [← h0, zero_smul]
      rw [hfun, Measure.map_const, measure_univ, one_smul, ae_dirac_eq]
      exact fun ε hε => ⟨1, one_pos, fun s t _ => by simpa using hε.le⟩
    · have hme : MeasurableEmbedding fun z : LInf 𝓕 => σ • z :=
        (Homeomorph.smulOfNeZero σ hpos.ne').isClosedEmbedding.measurableEmbedding
      refine hme.ae_map_iff.2 ?_
      filter_upwards [hνc0] with z hz ε hε
      obtain ⟨δ, hδ, hzδ⟩ := hz (ε / σ) (div_pos hε hpos)
      refine ⟨δ, hδ, fun s t hst => ?_⟩
      have h1 := hzδ s t hst
      have h2 : (σ • z) s - (σ • z) t = σ * (z s - z t) := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h2, abs_mul, abs_of_pos hpos]
      calc σ * |z s - z t| ≤ σ * (ε / σ) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ε := by field_simp
  exact ⟨ν, hνp, htight, hw, tendsto_measure_dBL_exchCondLaw hR hX hind hid rfl hpm hG2 hG hnet
    hrad Q hQ hL hlay hmax hW2 hνm hνc⟩

end Main

/-! ### `L₂`-Donsker classes and non-vacuity -/

section Donsker

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]

/-- **Theorem 3.7.13 for `L₂`-Donsker classes** on the canonical space `(𝒳^∞, P^∞)`: for `𝓕`
with `IsDonskerL2 P 𝓕`, pointwise measurable with an envelope in `L₂(P)`, and exchangeable
weights satisfying the conditions of `tendsto_measure_dBL_exchCondLaw`, the empirical process
converges weakly to a tight law `ν` and, given the rank central limit theorem, the conditional
law of the weighted bootstrap process converges to the law of `τ 𝔾` in the bounded Lipschitz
distance in outer probability. -/
theorem IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw (hR : RankCLT)
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hD : IsDonskerL2 P 𝓕) (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG2 : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (Q : ∀ n : ℕ, Measure (Fin n → ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (hQ : ∀ n, IsExchangeableLaw (Q n)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hlay : ∀ n : ℕ, ∫⁻ w, layerWeight (centeredWeights w) ∂Q n ≤ ENNReal.ofReal √(n : ℝ) * L)
    (hmax : Tendsto (fun n : ℕ => (ENNReal.ofReal √(n : ℝ))⁻¹ *
      ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q n) atTop (𝓝 0)) {τ2 : ℝ}
    (hW2 : ∀ ε > 0, Tendsto (fun n : ℕ =>
      Q n {w | ε < |(n : ℝ)⁻¹ * ∑ i, centeredWeights w i ^ 2 - τ2|}) atTop (𝓝 0)) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P) (fun n ω => empProcLInf P (hG2.integrable one_le_two)
        hG (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw hG (Q n)
        (fun i : Fin n => canonSample i ω)) (ν.map fun z => √τ2 • z)}) atTop (𝓝 0) :=
  exists_weakConv_and_tendsto_measure_dBL_exchCondLaw hR measurable_canonSample
    (iIndepFun_canonSample P) (identDistrib_canonSample P) (map_canonSample P 0) hpm hG2 hG
    hD.2.1 hD.2.2 Q hQ hL hlay hmax hW2

/-- **Non-vacuity of Theorem 3.7.13 for the bootstrap without replacement** (Example 3.7.14,
p. 502): for every law `P` on `ℝ`, the rational half-line indicators and the
without-replacement weights with subsample sizes `k n ≤ n`, `k n → ∞`, `n − k n → ∞`
(for instance `k n = ⌊n/2⌋`, or `k n = n − h n` for the delete-`h` jackknife with `h n → ∞`,
`n − h n → ∞`) satisfy all hypotheses of `IsDonskerL2.exists_tendsto_measure_dBL_exchCondLaw`
except `RankCLT`, which is proved as `rankCLT` (the unconditional version is
`exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine_unconditional`);
the limit is the law of the `P`-Brownian bridge (`τ² = 1`). Since `Ĝₙ` depends on the
weights only through `centeredWeights` (`exchProc_congr_centeredWeights`), by
`centeredWeights_indicator_lt_eq_withoutReplacementWeights` the process is the same as for the
book's weights `n (k (n − k))^{-1/2} 1{i ≤ k}`. -/
theorem exists_tendsto_measure_dBL_withoutReplacement_ratHalfLine (hR : RankCLT)
    (P : Measure ℝ) [IsProbabilityMeasure P] {k : ℕ → ℕ} (hkn : ∀ n, k n ≤ n)
    (hk : Tendsto k atTop atTop) (hnk : Tendsto (fun n => n - k n) atTop atTop) :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P ((memLp_const (1 : ℝ)).integrable one_le_two)
          ratHalfLineClass_le_one (fun i : Fin n => canonSample i ω)) atTop ν ∧
      ∀ ε > 0, Tendsto (fun n => canonLaw P {ω | ε < dBL (exchCondLaw ratHalfLineClass_le_one
        (permWeightLaw (withoutReplacementWeights n (k n))) (fun i : Fin n => canonSample i ω))
        ν}) atTop (𝓝 0) := by
  have hm : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  have hpm : IsPointwiseMeasurable ratHalfLineClass :=
    ⟨hm, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩
  have hJ : l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ :=
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hlay, hmax, hvar⟩ := withoutReplacementWeights_conditions hkn hk hnk
  obtain ⟨hlay', hmax', hW2⟩ := permWeightLaw_conditions
    (fun n => withoutReplacementWeights n (k n)) hlay hmax hvar
  have h := (isDonskerL2_of_l2Bracketing hm hJ).exists_tendsto_measure_dBL_exchCondLaw hR hpm
    (memLp_const 1) ratHalfLineClass_le_one
    (fun n => permWeightLaw (withoutReplacementWeights n (k n)))
    (fun n => isExchangeableLaw_permWeightLaw _) (by norm_num) hlay' hmax' hW2
  simp only [Real.sqrt_one, one_smul, Measure.map_id'] at h
  exact h

end Donsker

end EmpiricalProcess
