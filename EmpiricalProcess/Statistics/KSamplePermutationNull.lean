/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSamplePermutation
import EmpiricalProcess.Statistics.KSampleBootstrapNull
import EmpiricalProcess.Statistics.PermutationProcessNull

/-!
# The permutation `k`-sample test under the null hypothesis

van der Vaart and Wellner (2023), Problem 3.8.2 (p. 512), last sentence, with the permutation
empirical process of §3.8.1 (pp. 507–510). This file discharges the hypotheses of
`EmpiricalProcess.Statistics.KSamplePermutation` under the null hypothesis: `k + 1`
independent i.i.d. samples from `P` on the product `((𝒳^∞)^{k+1}, (P^∞)^{⊗(k+1)})` of canonical
spaces, pooled by `kSamplePool`.

## Main results

* `kSampleBlockLaw_eq_permLawLInf`: each permutation block is a sample without replacement: the
  law of `G̃ⱼ` is the one-sample permutation law `permLawLInf` with subsample size `nⱼ`.
* `tendsto_measure_kSamplePool_moments`: the envelope conditions in outer probability, from
  the strong law of large numbers and the Lindeberg condition for each sample.
* `exists_condWeakConvOuterProb_kSampleBlockLaw`: **Theorem 3.8.1 for every block of the pooled
  sample of `k + 1` samples**, by transfer to the library's two-sample model
  (`exists_measurableEquiv_kSamplePool`) and the library's Theorem 3.8.1
  (`exists_permLawLInf_limit_of_donsker`).
* `kSamplePermTest_of_l2Bracketing`: **the permutation `k`-sample test**: `‖K‖_𝓕 ⇝ L`, the
  conditional law of `‖K̃‖_𝓕` given the pooled sample converges to the same `L` in outer
  probability, and whenever `L` crosses `α` strictly at `c` without an atom there, the
  permutation critical value converges to `c` in outer probability and
  `P*(‖K‖_𝓕 > c̃_α) → α`.
* `kSamplePermTest_two_of_l2Bracketing`: for two samples (`k = 1`) the strict crossing and the
  absence of an atom are discharged by Corollary A.2.10 (the null limit of `‖K‖_𝓕` is the law
  of `‖𝔾_P‖²_𝓕`), so the test has asymptotic level exactly `α`.
* Non-vacuity: `condWeakConvOuterProb_kSamplePermLaw_ratHalfLine` (three samples of sizes
  `(j + 1)(i + 1)` from any law on `ℝ`, the Kolmogorov–Smirnov class) and
  `kSamplePermTest_two_ratHalfLine` (two samples, the level `α` attained, for every law with a
  half-line of positive variance).

## Relation to the book

* Conditions: pointwise measurability, a measurable envelope `G ∈ L₂(P)`, a finite `L₂(P)`
  bracketing integral, a countably generated filter, and block proportions
  `nⱼ/N → rⱼ > 0`, with at least two samples (`k ≠ 0`; the proportions are needed by the
  library's Theorem 3.8.1 for the blocks, `nⱼ/N → κ`); the book states no condition on the
  sample sizes. Measurability of the envelope is used for the strong law of large numbers of
  the envelope conditions.
* Only the in-probability statement is transferred: the identification of the two models
  depends on the sizes, so almost sure statements along a sequence of sizes do not transfer.
* For `k ≥ 2` the theorems here keep the strict crossing of the law of `‖∑_{j<k} 𝔾ⱼ²‖_𝓕` and
  the absence of an atom as hypotheses; both are discharged for every `k ≥ 1` (the absence of an
  atom when some member of `𝓕` has positive variance) in
  `EmpiricalProcess.Statistics.KSampleExactLevel`.
* The finite-sample level of the permutation test (at most `α` for every `N`) is not
  formalized for `kSamplePermCritVal`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction RealInnerProductSpace Matrix

namespace EmpiricalProcess

attribute [local instance] isProbabilityMeasure_unifLaw

/-! ### The block laws are permutation laws -/

section Symmetry

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- **Each permutation block is a sample without replacement**: the law of the `j`th block
process `G̃ⱼ` is the permutation law `permLawLInf` of the first `nⱼ` positions. -/
theorem kSampleBlockLaw_eq_permLawLInf (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {k : ℕ}
    (n : Fin k → ℕ) (z : Fin (∑ l, n l) → 𝒳) (j : Fin k) (hk : n j ≤ ∑ l, n l) :
    kSampleBlockLaw hG n z j = permLawLInf hG z hk := by
  classical
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin (∑ l, n l)),
      ∀ s, τ (Fin.castLE hk s) = kSampleBlock n j s := by
    let e : {x // x ∈ Set.range (Fin.castLE hk)} ≃ {x // x ∈ Set.range (kSampleBlock n j)} :=
      (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm.trans
        (Equiv.ofInjective _ (kSampleBlock_injective n j))
    refine ⟨e.extendSubtype, fun s => ?_⟩
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨s, rfl⟩]
    simp [e, Equiv.ofInjective_symm_apply]
  rw [kSampleBlockLaw, permLawLInf]
  conv_rhs => rw [← unifLaw_comp_equiv (fun σ : Equiv.Perm (Fin (∑ l, n l)) =>
    resampleProcLInf hG z fun s : Fin (n j) => σ (Fin.castLE hk s)) (Equiv.mulRight τ)]
  congr 1
  funext σ
  simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply, hτ]

/-- The permutation law depends on the pooled sample only up to relabelling. -/
theorem permLawLInf_comp_finCongr (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N N' : ℕ} (h : N = N')
    (z : Fin N' → 𝒳) {k : ℕ} (hk : k ≤ N) (hk' : k ≤ N') :
    permLawLInf hG (z ∘ finCongr h) hk = permLawLInf hG z hk' := by
  subst h
  rfl

end Symmetry

/-! ### The data conditions under the null hypothesis -/

section Data

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The strong law of large numbers for `F²` along one canonical i.i.d. sequence. -/
private theorem ae_tendsto_canon_mean_sq (P : Measure 𝒳) [IsProbabilityMeasure P] {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 P) :
    ∀ᵐ x ∂canonLaw P, Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ s : Fin m, F (x s) ^ 2) atTop
      (𝓝 (∫ y, F y ^ 2 ∂P)) := by
  let Z : ℕ → (ℕ → 𝒳) → 𝒳 × 𝒳 := fun i x => (x i, x i)
  have hd : Measurable fun y : 𝒳 => (y, y) := measurable_id.prodMk measurable_id
  have hZ : ∀ i, Measurable (Z i) := fun i => hd.comp (measurable_canonSample i)
  have hind : Pairwise fun i j => IndepFun (Z i) (Z j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).indepFun hij).comp hd hd
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hd
  have hmap : (canonLaw P).map (Z 0) = P.map fun y => (y, y) := by
    rw [show Z 0 = (fun y => (y, y)) ∘ canonSample 0 from rfl,
      ← Measure.map_map hd (measurable_canonSample 0), map_canonSample]
  have hint : Integrable (fun w : 𝒳 × 𝒳 => F w.1 ^ 2) ((canonLaw P).map (Z 0)) := by
    rw [hmap]
    exact (integrable_map_measure ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable
      hd.aemeasurable).2 hF2.integrable_sq
  have h := ae_tendsto_mean_comp hZ hind hid ((hFm.comp measurable_fst).pow_const 2) hint
  rw [hmap, integral_map hd.aemeasurable
    ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable] at h
  exact h

/-- The Lindeberg condition for `F²` along one canonical i.i.d. sequence, for every `ε > 0`. -/
private theorem ae_tendsto_canon_lindeberg (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF0 : ∀ y, 0 ≤ F y) :
    ∀ᵐ x ∂canonLaw P, ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ => (m : ℝ)⁻¹ *
      ∑ s : Fin m, (if ε * √(m : ℝ) < F (x s) then F (x s) ^ 2 else 0)) atTop (𝓝 0) := by
  let Z : ℕ → (ℕ → 𝒳) → 𝒳 × 𝒳 := fun i x => (x i, x i)
  have hd : Measurable fun y : 𝒳 => (y, y) := measurable_id.prodMk measurable_id
  have hZ : ∀ i, Measurable (Z i) := fun i => hd.comp (measurable_canonSample i)
  have hind : Pairwise fun i j => IndepFun (Z i) (Z j) (canonLaw P) := fun i j hij =>
    ((iIndepFun_canonSample P).indepFun hij).comp hd hd
  have hid : ∀ i, IdentDistrib (Z i) (Z 0) (canonLaw P) (canonLaw P) := fun i =>
    (identDistrib_canonSample P i).comp hd
  have hmap : (canonLaw P).map (Z 0) = P.map fun y => (y, y) := by
    rw [show Z 0 = (fun y => (y, y)) ∘ canonSample 0 from rfl,
      ← Measure.map_map hd (measurable_canonSample 0), map_canonSample]
  have hF2' : Integrable (fun w : 𝒳 × 𝒳 => F w.1 ^ 2) ((canonLaw P).map (Z 0)) := by
    rw [hmap]
    exact (integrable_map_measure ((hFm.comp measurable_fst).pow_const 2).aestronglyMeasurable
      hd.aemeasurable).2 hF2.integrable_sq
  have hG2' : Integrable (fun w : 𝒳 × 𝒳 => (fun _ : 𝒳 => (1 : ℝ)) w.2 ^ 2)
      ((canonLaw P).map (Z 0)) := by
    simp only [one_pow]
    exact integrable_const 1
  filter_upwards [ae_tendsto_lindeberg_prodEmp hZ hind hid hFm measurable_const hF2' hG2']
    with x hx ε hε
  refine (hx ε hε).congr fun m => ?_
  simp only [mul_one, one_pow, abs_of_nonneg (hF0 _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Finset.mul_sum]
  field_simp
  rfl

/-- Almost sure convergence of measurable maps along `ℕ`, composed with sizes `m_α → ∞`, gives
convergence in probability along any filter. -/
private theorem tendsto_measure_le_abs_sub_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) {y : ℝ}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun m => Y m ω) atTop (𝓝 y)) {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} (hm : Tendsto m l atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => μ {ω | η ≤ |Y (m i) ω - y|}) l (𝓝 0) := by
  have h1 := tendstoInMeasure_of_tendsto_ae (g := fun _ => y)
    (fun m => (hY m).aestronglyMeasurable) h
  have h2 := (h1 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).comp hm
  refine h2.congr fun i => ?_
  simp only [Function.comp_apply, edist_dist, Real.dist_eq]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

variable {k : ℕ}

omit [MeasurableSpace 𝒳] in
/-- The pooled mean of `F²` is the weighted average of the sample means. -/
private theorem pooled_mean_sq_eq (F : 𝒳 → ℝ) (n : Fin k → ℕ) (ω : Fin k → ℕ → 𝒳) :
    ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, F (kSamplePool n ω i) ^ 2 =
      ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ j, (n j : ℝ) * ((n j : ℝ)⁻¹ * ∑ s : Fin (n j), F (ω j s) ^ 2) := by
  congr 1
  rw [sum_eq_sum_kSampleBlock n (fun i => F (kSamplePool n ω i) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_mul_inv_mul_sum_fin]
  simp only [kSampleBlock, kSamplePool_finSigmaFinEquiv]

omit [MeasurableSpace 𝒳] in
/-- The pooled Lindeberg sum is dominated by the sum of the sample Lindeberg sums. -/
private theorem pooled_lindeberg_le {F : 𝒳 → ℝ} (n : Fin k → ℕ)
    (ω : Fin k → ℕ → 𝒳) {ε : ℝ} (hε : 0 ≤ ε) :
    ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ i, (if ε * √((∑ l, n l : ℕ) : ℝ) < F (kSamplePool n ω i) then
      F (kSamplePool n ω i) ^ 2 else 0) ≤
    ∑ j, (n j : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
      F (ω j s) ^ 2 else 0) := by
  rw [sum_eq_sum_kSampleBlock n, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kSampleBlock, kSamplePool_finSigmaFinEquiv]
  have hle : (n j : ℝ) ≤ ((∑ l, n l : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (fun l _ => Nat.zero_le (n l)) (Finset.mem_univ j)
  have hX : ∀ s : Fin (n j), (if ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s) then F (ω j s) ^ 2
      else 0) ≤ (if ε * √(n j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) := by
    intro s
    by_cases h : ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s)
    · have h' : ε * √(n j : ℝ) < F (ω j s) := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hε) h
      simp only [h, h', ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]
      split_ifs <;> positivity
  have hX0 : 0 ≤ ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) :=
    Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  rcases Nat.eq_zero_or_pos (n j) with h0 | hpos
  · have : ∀ s : Fin (n j), False := fun s => absurd s.2 (by omega)
    simp [Finset.univ_eq_empty_iff.2 ⟨this⟩]
  calc ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √((∑ l, n l : ℕ) : ℝ) < F (ω j s)
        then F (ω j s) ^ 2 else 0)
      ≤ ((∑ l, n l : ℕ) : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hX s) (by positivity)
    _ ≤ (n j : ℝ)⁻¹ * ∑ s : Fin (n j), (if ε * √(n j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by exact_mod_cast hpos) hle) hX0

/-- **The data conditions of `condWeakConvOuterProb_kSamplePermLaw` under the null
hypothesis**: for `k + 1` independent i.i.d. samples from `P` and a measurable `F ≥ 0` with
`F ∈ L₂(P)`, the pooled mean of `F²` exceeds `PF² + 1` and the pooled Lindeberg sums exceed `η`
with probability tending to `0`, along any filter with `nⱼ → ∞`. -/
theorem tendsto_measure_kSamplePool_moments (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF2 : MemLp F 2 P) (hF0 : ∀ y, 0 ≤ F y) {ι : Type*}
    {l : Filter ι} {n : ι → Fin (k + 1) → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop) :
    Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P) {ω | ∫ y, F y ^ 2 ∂P + 1 <
      ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ p, F (kSamplePool (n i) ω p) ^ 2}) l (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → Tendsto (fun i =>
      (Measure.pi fun _ : Fin (k + 1) => canonLaw P) {ω | η ≤ ((∑ q, n i q : ℕ) : ℝ)⁻¹ *
        ∑ p, (if ε * √((∑ q, n i q : ℕ) : ℝ) < F (kSamplePool (n i) ω p) then
          F (kSamplePool (n i) ω p) ^ 2 else 0)}) l (𝓝 0) := by
  set μ := Measure.pi fun _ : Fin (k + 1) => canonLaw P with hμ
  set M := ∫ y, F y ^ 2 ∂P with hM
  have hev : ∀ j, ∀ {p : (ℕ → 𝒳) → Prop}, (∀ᵐ x ∂canonLaw P, p x) → ∀ᵐ ω ∂μ, p (ω j) := by
    intro j p hp
    refine ae_of_ae_map (measurable_pi_apply j).aemeasurable ?_
    rw [(measurePreserving_eval (fun _ : Fin (k + 1) => canonLaw P) j).map_eq]
    exact hp
  have hA : ∀ m : ℕ, Measurable fun x : ℕ → 𝒳 => (m : ℝ)⁻¹ * ∑ s : Fin m, F (x s) ^ 2 := by
    intro m
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun s _ => ?_) _
    exact (hFm.comp (measurable_pi_apply (s : ℕ))).pow_const 2
  have hW : ∀ ε : ℝ, ∀ m : ℕ, Measurable fun x : ℕ → 𝒳 => (m : ℝ)⁻¹ *
      ∑ s : Fin m, (if ε * √(m : ℝ) < F (x s) then F (x s) ^ 2 else 0) := by
    intro ε m
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun s _ => ?_) _
    exact Measurable.ite
      (measurableSet_lt measurable_const (hFm.comp (measurable_pi_apply (s : ℕ))))
      ((hFm.comp (measurable_pi_apply (s : ℕ))).pow_const 2) measurable_const
  have hpos : ∀ᶠ i in l, 0 < ∑ q, n i q := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q))
      (Finset.mem_univ 0))
  constructor
  · have hj : ∀ j, Tendsto (fun i => μ {ω | 1 ≤ |(n i j : ℝ)⁻¹ *
        ∑ s : Fin (n i j), F (ω j s) ^ 2 - M|}) l (𝓝 0) := fun j =>
      tendsto_measure_le_abs_sub_of_ae (μ := μ)
        (Y := fun m ω => (m : ℝ)⁻¹ * ∑ s : Fin m, F (ω j s) ^ 2)
        (fun m => (hA m).comp (measurable_pi_apply j))
        (hev j (ae_tendsto_canon_mean_sq P hFm hF2)) (hn j) one_pos
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun j _ => hj j
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hpos] with i hi
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    have hN0 : (0 : ℝ) < ((∑ q, n i q : ℕ) : ℝ) := by exact_mod_cast hi
    rw [pooled_mean_sq_eq F (n i) ω] at hω
    have hle : ((∑ q, n i q : ℕ) : ℝ)⁻¹ * ∑ j, (n i j : ℝ) *
        ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2) ≤ M + 1 := by
      rw [inv_mul_le_iff₀ hN0]
      calc ∑ j, (n i j : ℝ) * ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2)
          ≤ ∑ j, (n i j : ℝ) * (M + 1) := Finset.sum_le_sum fun j _ => by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have := hc j
            have := le_abs_self ((n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), F (ω j s) ^ 2 - M)
            linarith
        _ = ((∑ q, n i q : ℕ) : ℝ) * (M + 1) := by rw [← Finset.sum_mul, Nat.cast_sum]
    linarith
  · intro ε hε η hη
    have hη' : 0 < η / (k + 1) := by positivity
    have hj : ∀ j, Tendsto (fun i => μ {ω | η / (k + 1) ≤ |(n i j : ℝ)⁻¹ *
        ∑ s : Fin (n i j), (if ε * √(n i j : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0) - 0|})
        l (𝓝 0) := fun j =>
      tendsto_measure_le_abs_sub_of_ae (μ := μ)
        (Y := fun m ω => (m : ℝ)⁻¹ *
          ∑ s : Fin m, (if ε * √(m : ℝ) < F (ω j s) then F (ω j s) ^ 2 else 0))
        (fun m => (hW ε m).comp (measurable_pi_apply j))
        (by filter_upwards [hev j (ae_tendsto_canon_lindeberg P hFm hF2 hF0)] with ω hω
            exact hω ε hε) (hn j) hη'
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun j _ => hj j
    simp only [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun i => ?_)
    refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le μ _)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    have h1 := pooled_lindeberg_le (F := F) (n i) ω hε.le
    have h2 : ∑ j, (n i j : ℝ)⁻¹ * ∑ s : Fin (n i j), (if ε * √(n i j : ℝ) < F (ω j s) then
        F (ω j s) ^ 2 else 0) < ∑ _j : Fin (k + 1), η / (k + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => by
        have := hc j
        rw [sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ((k + 1 : ℕ) : ℝ) * (η / (k + 1)) = η := by
      push_cast
      field_simp
    linarith

end Data

/-! ### The permutation test under the null hypothesis -/

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- `⌈N/2⌉ / N → 1/2`. -/
private theorem tendsto_ceil_half_div' {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) :
    Tendsto (fun i => (((N i + 1) / 2 : ℕ) : ℝ) / (((N i + 1) / 2 : ℕ) + ((N i / 2 : ℕ) : ℝ)))
      l (𝓝 (1 / 2)) := by
  have hs : ∀ i, (((N i + 1) / 2 : ℕ) : ℝ) + ((N i / 2 : ℕ) : ℝ) = N i := fun i => by
    rw [← Nat.cast_add]
    congr 1
    omega
  simp only [hs]
  have hup : Tendsto (fun i => (1 + ((N i : ℝ))⁻¹) / 2) l (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).div_const 2
    rwa [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hpos : (0 : ℝ) < N i := by exact_mod_cast hi
    rw [le_div_iff₀ hpos]
    have : (N i : ℝ) ≤ 2 * (((N i + 1) / 2 : ℕ) : ℝ) := by
      have h2 : N i ≤ 2 * ((N i + 1) / 2) := by omega
      exact_mod_cast h2
    linarith
  · filter_upwards [hN.eventually_gt_atTop 0] with i hi
    have hpos : (0 : ℝ) < N i := by exact_mod_cast hi
    rw [div_le_iff₀ hpos]
    have : 2 * (((N i + 1) / 2 : ℕ) : ℝ) ≤ N i + 1 := by
      have h2 : 2 * ((N i + 1) / 2) ≤ N i + 1 := by omega
      exact_mod_cast h2
    have e : (1 + ((N i : ℝ))⁻¹) / 2 * N i = (N i + 1) / 2 := by
      field_simp
    rw [e]
    linarith

/-- **Theorem 3.8.1 for the permutation blocks of `k + 1` samples under the null
hypothesis.** Let `𝓕` be pointwise measurable with an envelope `G ∈ L₂(P)` and a finite `L₂(P)`
bracketing integral, and let `k + 1` independent i.i.d. samples from `P` have sizes `nⱼ → ∞` with
`nⱼ/N → rⱼ > 0`, along a countably generated filter. Then for every block `j` there is a tight
law `νBⱼ` (the law of `√(1 − rⱼ) 𝔾_P`, marginals `N(0, (1 − rⱼ) Cov_P)`) such that the
conditional law of the permutation block process `G̃ⱼ` given the pooled sample converges to
`νBⱼ` in outer probability. Proof: each block is a sample without replacement
(`kSampleBlockLaw_eq_permLawLInf`); transfer, size by size, to the two-sample model by
`exists_measurableEquiv_kSamplePool` and apply the library's Theorem 3.8.1
(`exists_permLawLInf_limit_of_donsker`) with the split `N = ⌈N/2⌉ + ⌊N/2⌋` and subsample size
`nⱼ`. -/
theorem exists_condWeakConvOuterProb_kSampleBlockLaw [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {r : Fin (k + 1) → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) (j : Fin (k + 1)) :
    ∃ νB : Measure (LInf 𝓕), IsProbabilityMeasure νB ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νB K) ∧
      (∀ d (φ : Fin d → 𝓕), νB.map (coordVec φ) = multivariateGaussian 0
        ((1 - r j) • covMatrix P fun x => WithLp.toLp 2 fun a => (φ a : 𝒳 → ℝ) x)) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleBlockLaw hG (n i) (kSamplePool (n i) ω) j) l νB := by
  set μ := (canonLaw P).prod (canonLaw P) with hμ
  let X : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.1 j
  let Y : ℕ → (ℕ → 𝒳) × (ℕ → 𝒳) → 𝒳 := fun j ω => ω.2 j
  have hX : ∀ i, Measurable (X i) := fun i => (measurable_pi_apply i).comp measurable_fst
  have hY : ∀ i, Measurable (Y i) := fun i => (measurable_pi_apply i).comp measurable_snd
  have hXind : iIndepFun X μ := iIndepFun_fst_canonLaw_prod (canonLaw P)
  have hYind : iIndepFun Y μ := iIndepFun_snd_prod_canonLaw P (canonLaw P)
  have hPX : ∀ i, μ.map (X i) = P := map_fst_canonLaw_prod (canonLaw P)
  have hPY : ∀ i, μ.map (Y i) = P := map_snd_prod_canonLaw P (canonLaw P)
  have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hPX, hPX]⟩
  have hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [hPY, hPY]⟩
  have hGP' : MemLp G 2 (μ.map (X 0)) := by rw [hPX]; exact hGP
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  have hD := isDonskerL2_of_l2Bracketing hFm hJ
  have hJX : l2BracketingIntegral (μ.map (X 0)) 1 𝓕 ≠ ⊤ := by rw [hPX]; exact hJ
  have hJY : l2BracketingIntegral (μ.map (Y 0)) 1 𝓕 ≠ ⊤ := by rw [hPY]; exact hJ
  have hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal ε := by
    rw [hPX]; exact hD.2.1
  have haecP := fun x (hx : (0 : ℝ) < x) η (hη : (0 : ℝ≥0∞) < η) =>
    eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hXind hXid hFm hJX hx hη
  have haecQ := fun x (hx : (0 : ℝ) < x) η (hη : (0 : ℝ≥0∞) < η) =>
    eventually_measure_empProc_le_of_l2Bracketing_sample μ Y hY hYind hYid hFm hJY hx hη
  have hYX : μ.map (Y 0) = μ.map (X 0) := (hPY 0).trans (hPX 0).symm
  -- the split `N = ⌈N/2⌉ + ⌊N/2⌋`
  have hNt : Tendsto (fun i => ∑ q, n i q) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0)) (hn 0)
  have hmm : ∀ i, ∑ q, n i q = (∑ q, n i q + 1) / 2 + (∑ q, n i q) / 2 := fun i => by omega
  have hd1 : Tendsto (fun x : ℕ => (x + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun x hx => by omega⟩
  have hd2 : Tendsto (fun x : ℕ => x / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun x hx => by omega⟩
  have hk : ∀ i, n i j ≤ (∑ q, n i q + 1) / 2 + (∑ q, n i q) / 2 := fun i => by
    rw [← hmm i]
    exact Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)
  have hcast : ∀ i, ((((∑ q, n i q + 1) / 2 : ℕ) : ℝ) + (((∑ q, n i q) / 2 : ℕ) : ℝ)) =
      ∑ q, (n i q : ℝ) := fun i => by
    rw [← Nat.cast_add, ← hmm i, Nat.cast_sum]
  have hκ : Tendsto (fun i => (n i j : ℝ) / ((((∑ q, n i q + 1) / 2 : ℕ) : ℝ) +
      (((∑ q, n i q) / 2 : ℕ) : ℝ))) l (𝓝 (r j)) := by
    simp only [hcast]
    exact hr j
  have hkc : ∀ᶠ i in l, r j / 2 * ((((∑ q, n i q + 1) / 2 : ℕ) : ℝ) +
      (((∑ q, n i q) / 2 : ℕ) : ℝ)) ≤ n i j := by
    filter_upwards [(hr j).eventually (lt_mem_nhds (half_lt_self (hr0 j))),
      hNt.eventually_gt_atTop 0] with i hi hNi
    rw [hcast]
    have hpos : (0 : ℝ) < ∑ q, (n i q : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hNi
    rw [lt_div_iff₀ hpos] at hi
    linarith
  obtain ⟨νB, hνB, htB, hmB, -, hcB, -⟩ := exists_permLawLInf_limit_of_donsker hX hXind hXid hY
    hYind hYid hYX hpm hGP' hG hnet haecP haecQ (hd1.comp hNt) (hd2.comp hNt) hk
    (c := r j / 2) (half_pos (hr0 j)) hkc (tendsto_ceil_half_div' hNt) hκ
  refine ⟨νB, hνB, htB, fun d φ => by rw [hmB, hPX], ?_⟩
  rw [condWeakConvOuterProb_iff] at hcB ⊢
  intro ε hε
  refine (hcB ε hε).congr fun i => ?_
  obtain ⟨E, hE, hEz⟩ := exists_measurableEquiv_kSamplePool P (n i) (hmm i)
  rw [← hE.measure_preimage_equiv]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hEz ω,
    kSampleBlockLaw_eq_permLawLInf hG (n i) _ j
      (Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ j)),
    permLawLInf_comp_finCongr hG (hmm i) _ _ (hk i)]
  exact Iff.rfl

/-- **The permutation `k`-sample test under the null hypothesis** (Problem 3.8.2, last
sentence, with §3.8.1). Let `𝓕` be pointwise measurable with a measurable envelope `G ∈ L₂(P)`
and a finite `L₂(P)` bracketing integral, and let `k + 1` independent i.i.d. samples from `P`
have sizes `nⱼ → ∞` with `nⱼ/N → rⱼ > 0` (`k ≠ 0`), along a countably generated filter. Then
there is a tight law `ν` on `ℓ^∞(𝓕)` with the marginals of `∑_{j<k} 𝔾ⱼ²` (i.i.d.
`P`-Brownian bridges) such that `‖K‖_𝓕 ⇝ L = ν ∘ ‖·‖⁻¹`,
the conditional law of the permutation statistic `‖K̃‖_𝓕` given the pooled sample converges to the
same `L` in outer probability, and, whenever `L`
crosses `α` strictly at `c` without an atom there, the permutation critical value converges to
`c` in outer probability and `P*(‖K‖_𝓕 > c̃_α) → α`. -/
theorem kSamplePermTest_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) (hk : k ≠ 0) {r : Fin (k + 1) → ℝ}
    (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j))) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSamplePermLaw hG (n i) (kSamplePool (n i) ω)) l (ν.map (‖·‖)) ∧
      ∀ α c' : ℝ, IsStrictUpperQuantile (ν.map (‖·‖)) α c' → ν.map (‖·‖) {c'} = 0 →
        TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          (fun i ω => kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α) l (fun _ => c') ∧
        Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          {ω | kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α < ‖kSampleProc hB (n i) ω‖})
          l (𝓝 (ENNReal.ofReal α)) := by
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  set S : ∀ d : ℕ, (Fin d → 𝓕) → Matrix (Fin d) (Fin d) ℝ := fun d φ =>
    covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x with hSdef
  have hS : ∀ d (φ : Fin d → 𝓕), (S d φ).PosSemidef := fun d φ => by
    have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
    rwa [map_canonSample] at h
  -- the null limit of `K`
  obtain ⟨ν₀, hν₀, ht₀, hw₀, hint₀⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  have : IsProbabilityMeasure ν₀ := hν₀
  have hm₀ : ∀ d (φ : Fin d → 𝓕), ν₀.map (coordVec φ) = multivariateGaussian 0 (S d φ) :=
    fun d φ => by
      rw [map_coordVec_eq (hint₀ d φ), empiricalCovMatrix_eq_covMatrix_map
        (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]
  obtain ⟨ν, hν, htν, -, hmν, hwN⟩ := weakConv_kSampleProc hFm hB ht₀ (by exact hw₀) hS hm₀ hn
  have : IsProbabilityMeasure ν := hν
  -- the block limits
  choose νB hνB htB hmB hcB using fun j =>
    exists_condWeakConvOuterProb_kSampleBlockLaw hpm hGP hG hJ hn hr0 hr j
  have : ∀ j, IsProbabilityMeasure (νB j) := hνB
  -- the envelope `F = G + 1`
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    obtain ⟨⟨f, hf⟩⟩ := (inferInstance : Nonempty 𝓕)
    exact le_trans (abs_nonneg _) (hG f hf x)
  have hF2 : MemLp (fun x => G x + 1) 2 P := hGP.add (memLp_const 1)
  obtain ⟨hBd, hLd⟩ := tendsto_measure_kSamplePool_moments P (hGm.add_const 1) hF2
    (fun y => by linarith [hG0 y]) hn
  have hNt : Tendsto (fun i => ∑ q, n i q) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun q _ => Nat.zero_le (n i q)) (Finset.mem_univ 0)) (hn 0)
  have hcond := condWeakConvOuterProb_kSamplePermLaw hG hS hk hr0 htB
    (fun j d φ => hmB j d φ) htν hmν (F := fun x => G x + 1) (fun x => by linarith [hG0 x])
    (fun f hf x => by linarith [hG f hf x]) hNt hr hBd hLd hcB
  refine ⟨ν, hν, htν, hmν, hwN, hcond, fun α c' hc' hatom => ?_⟩
  have hνn : IsProbabilityMeasure (ν.map (‖·‖)) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.measurable.aemeasurable).2
      inferInstance
  have hĉ : TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      (fun i ω => kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α) l (fun _ => c') :=
    CondWeakConvOuterProb.tendstoOuterProb_upperQuantile hc' hcond
  refine ⟨hĉ, ?_⟩
  have h := tendsto_measure_lt_of_weakConv hwN hĉ hatom
  rwa [hc'.measure_Ioi_eq hatom] at h

end Null

/-! ### Two samples and non-vacuity -/

section Two

/-- **The two-sample permutation test with the strict crossing discharged.** For two
independent i.i.d. samples (`k = 1`) under the null hypothesis, with the conditions of
`kSamplePermTest_of_l2Bracketing` and a function `f ∈ 𝓕` of positive variance under `P`, for
every `α ∈ (0, 1)`, with `c_P` the upper `α`-quantile of `‖𝔾_P‖_𝓕`: `c_P > 0`, the permutation
critical value `c̃_α` for `‖K‖_𝓕 = ‖n₀(ℙ_{0,n₀} − ℍ_N)² + n₁(ℙ_{1,n₁} − ℍ_N)²‖_𝓕` converges to
`c_P²` in outer probability, and `P*(‖K‖_𝓕 > c̃_α) → α`. -/
theorem kSamplePermTest_two_of_l2Bracketing {𝒳 : Type*} [MeasurableSpace 𝒳]
    {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGm : Measurable G) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin 2 → ℕ} (hn : ∀ j, Tendsto (fun i => n i j) l atTop)
    {r : Fin 2 → ℝ} (hr0 : ∀ j, 0 < r j)
    (hr : ∀ j, Tendsto (fun i => (n i j : ℝ) / ∑ q, (n i q : ℝ)) l (𝓝 (r j)))
    {f : 𝒳 → ℝ} (hf : f ∈ 𝓕) (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ νP : Measure (LInf 𝓕), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      0 < upperQuantile (νP.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 2 => canonLaw P)
        (fun i ω => kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α) l
        (fun _ => upperQuantile (νP.map (‖·‖)) α ^ 2) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 2 => canonLaw P)
        {ω | kSamplePermCritVal hG (n i) (kSamplePool (n i) ω) α < ‖kSampleProc hB (n i) ω‖})
        l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨ν, hν, htν, hmν, -, -, hall⟩ :=
    kSamplePermTest_of_l2Bracketing (k := 1) hpm hGm hGP hG hJ hB hn one_ne_zero hr0 hr
  have : IsProbabilityMeasure ν := hν
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  obtain ⟨νP, hνP, htP, -, hint⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  have : IsProbabilityMeasure νP := hνP
  have hmP : ∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
      (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x) := fun d φ => by
    rw [map_coordVec_eq (hint d φ), empiricalCovMatrix_eq_covMatrix_map
      (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]
  have hL := map_norm_eq_map_sq_of_kSample_one htP hmP htν hmν
  have hmarg : ∀ d (φ : Fin d → 𝓕), ∃ S : Matrix (Fin d) (Fin d) ℝ,
      νP.map (coordVec φ) = multivariateGaussian 0 S := fun d φ => ⟨_, hmP d φ⟩
  have hS1 : (covMatrix P fun x => WithLp.toLp 2 fun _ : Fin 1 => f x).PosSemidef := by
    have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG
      (fun _ : Fin 1 => (⟨f, hf⟩ : 𝓕))
    rwa [map_canonSample] at h
  have hne : νP ≠ Measure.dirac 0 :=
    ne_dirac_zero_of_variance_pos hmP hf (hpm.1 f hf).aemeasurable hS1 hv
  have hcG := isStrictUpperQuantile_upperQuantile_map_norm_of_isTight htP hmarg hα0 hα1
  have hpos := upperQuantile_map_norm_pos_of_isTight htP hmarg hne hα0 hα1
  have hatom := measure_singleton_map_norm_eq_zero_of_isTight htP hmarg hne
    (upperQuantile (νP.map (‖·‖)) α)
  have hneg : νP.map (‖·‖) (Iio 0) = 0 := by
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
    convert measure_empty (μ := νP)
    ext g
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact norm_nonneg g
  have hc' : IsStrictUpperQuantile (ν.map (‖·‖)) α (upperQuantile (νP.map (‖·‖)) α ^ 2) := by
    rw [hL]
    exact hcG.map_sq hneg hpos
  have hatom' : ν.map (‖·‖) {upperQuantile (νP.map (‖·‖)) α ^ 2} = 0 := by
    rw [hL]
    exact measure_singleton_map_sq_eq_zero hneg hpos hatom
  exact ⟨νP, hνP, htP, hmP, hpos, hall α _ hc' hatom'⟩

end Two

section Examples

/-- The rational half-line indicators: pointwise measurable, with a finite `L₂(P)` bracketing
integral. -/
private theorem ratHalfLineClass_facts' (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧ l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  exact ⟨⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset)⟩

/-- The block proportions of the sizes `nⱼ = (j + 1)(i + 1)` are constant. -/
private theorem tendsto_kSampleSizes_ratio {k : ℕ} (j : Fin (k + 1)) :
    Tendsto (fun i : ℕ => (((((j : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) /
      ∑ q : Fin (k + 1), ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ)) atTop
      (𝓝 (((j : ℝ) + 1) / ∑ q : Fin (k + 1), ((q : ℝ) + 1))) := by
  refine tendsto_const_nhds.congr fun i => ?_
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hi]

private theorem tendsto_kSampleSizes {k : ℕ} (j : Fin (k + 1)) :
    Tendsto (fun i : ℕ => ((j : ℕ) + 1) * (i + 1)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    (tendsto_add_atTop_nat 1)

/-- **Non-vacuity of the permutation test for `k ≥ 2`**: three samples from any law `P` on `ℝ`,
the Kolmogorov–Smirnov class of rational half-line indicators, sizes `nⱼ = (j + 1)(i + 1)`
(proportions `1/6, 1/3, 1/2`): `‖K‖_𝓕` converges weakly to the law `L` of the norm of the null
limit `ν` (marginals of `𝔾₁² + 𝔾₂²`), and the conditional law of the permutation statistic
`‖K̃‖_𝓕` given the pooled sample converges to the same `L` in outer probability. -/
theorem condWeakConvOuterProb_kSamplePermLaw_ratHalfLine (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ ν : Measure (LInf ratHalfLineClass), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), ν.map (coordVec φ) = (Measure.pi fun _ : Fin 2 =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ℕ => Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass P)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω‖) atTop (ν.map (‖·‖)) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin 3 => canonLaw P)
        (fun i ω => kSamplePermLaw ratHalfLineClass_le_one
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)) atTop (ν.map (‖·‖)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts' P
  have hr0 : ∀ j : Fin 3, 0 < ((j : ℝ) + 1) / ∑ q : Fin 3, ((q : ℝ) + 1) := fun j => by
    positivity
  obtain ⟨ν, hν, htν, hmν, hwN, hcond, -⟩ := kSamplePermTest_of_l2Bracketing (k := 2) hpm
    measurable_const (memLp_const 1) ratHalfLineClass_le_one hJ
    (isPointwiseCenteredBounded_ratHalfLineClass P) tendsto_kSampleSizes two_ne_zero hr0
    tendsto_kSampleSizes_ratio
  exact ⟨ν, hν, htν, hmν, hwN, hcond⟩

/-- **Non-vacuity of the permutation test with every hypothesis discharged**: two samples of
sizes `i + 1` and `2(i + 1)` from a law `P` on `ℝ` under which some half-line indicator
`1{x ≥ q}` has positive variance (e.g. `variance_indicator_Ici_one_twoPoint_pos`), the class of
rational half-line indicators, and `α ∈ (0, 1)`: the permutation critical value converges in
outer probability to `c_P² > 0` and the test has asymptotic level exactly `α`. -/
theorem kSamplePermTest_two_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ νP : Measure (LInf ratHalfLineClass), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)) ∧
      0 < upperQuantile (νP.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 2 => canonLaw P)
        (fun i ω => kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω) α) atTop
        (fun _ => upperQuantile (νP.map (‖·‖)) α ^ 2) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 2 => canonLaw P)
        {ω | kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω) α <
            ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass P)
              (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ⟩ := ratHalfLineClass_facts' P
  have hr0 : ∀ j : Fin 2, 0 < ((j : ℝ) + 1) / ∑ q : Fin 2, ((q : ℝ) + 1) := fun j => by
    positivity
  exact kSamplePermTest_two_of_l2Bracketing hpm measurable_const (memLp_const 1)
    ratHalfLineClass_le_one hJ (isPointwiseCenteredBounded_ratHalfLineClass P)
    tendsto_kSampleSizes hr0 tendsto_kSampleSizes_ratio (mem_range_self q) hq hα0 hα1

/-- The two-point law `½(δ₀ + δ₁)` on `ℝ` is a probability measure. -/
instance isProbabilityMeasure_half_dirac_zero_add_dirac_one :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)) := by
  constructor
  simp only [_root_.smul_apply, _root_.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **A fully concrete instance of the permutation test**: two samples of sizes `i + 1` and
`2(i + 1)` from the two-point law `½(δ₀ + δ₁)`, the Kolmogorov–Smirnov class of rational
half-line indicators, and `α ∈ (0, 1)`: the permutation critical value converges in outer
probability to `c_P² > 0` and the test has asymptotic level exactly `α` (the indicator of
`[1, ∞)` has positive variance, `variance_indicator_Ici_one_twoPoint_pos`). -/
theorem kSamplePermTest_two_twoPoint {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ νP : Measure (LInf ratHalfLineClass), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1))
          fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)) ∧
      0 < upperQuantile (νP.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 2 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        (fun i ω => kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω) α) atTop
        (fun _ => upperQuantile (νP.map (‖·‖)) α ^ 2) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 2 =>
          canonLaw ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
        {ω | kSamplePermCritVal ratHalfLineClass_le_one
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1))
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω) α <
            ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass
              ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac 1)))
              (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) :=
  kSamplePermTest_two_ratHalfLine _ variance_indicator_Ici_one_twoPoint_pos hα0 hα1

end Examples

end EmpiricalProcess
