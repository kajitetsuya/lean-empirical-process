/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.DonskerBookPoissonization
import EmpiricalProcess.Symmetrization.WeakSecondMoment

/-!
# Theorem 3.7.1, (iii) ⇒ Glivenko–Cantelli under a finite envelope: the Lévy-type inequality

van der Vaart and Wellner (2023), proof of Theorem 3.7.1 (pp. 494–496), the last paragraph
(p. 496): under statement (iii) the envelope satisfies `P*Fᵖ < ∞` for every `p < 2`, through a
Lévy-type inequality for the bootstrap values (Proposition A.1.2, p. 596, adapted) and
Problems and Complements 2.3.2 (p. 183). With it, statement (iii) implies that `𝓕` is
Glivenko–Cantelli under the book's finite envelope, and the Poissonized process converges
weakly.

## Setting

The data are the coordinates of `(𝒳^∞, P^∞)`; the bootstrap process
`Ĝₙ = n^{-1/2} ∑ⱼ (δ_{X_{I j}} − ℙₙ)` lives on `(𝒳^∞ × (Fin n → Fin n), P^∞ × unif)`. Given the
data, the bootstrap values `X̂ⱼ = X_{I j}` and an independent copy `Ŷⱼ = X_{J j}` are encoded by
two independent uniform index vectors `I, J`; for the Lévy inequality the pairs `(I j, J j)` are
read off an i.i.d. uniform sequence on `Fin n × Fin n` (`map_infinitePi_resamplePairs`). For a
countable class `𝓖`, `F = envSup 𝓖 = sup_{g ∈ 𝓖} |g|` (values in `[0, ∞]`); for a pointwise
measurable `𝓕` (Example 2.3.4, p. 174) with countable dense subclass `𝓖`, this is the envelope
of `𝓕` and the measurable cover of the book.

## Main results

* `measure_lt_sup_resample_le`: **the Lévy-type inequality of p. 496**,
  `P(maxᵢ ‖v(I i) − v(J i)‖ > c) ≤ 2 P(‖∑ᵢ (v(I i) − v(J i))‖ > c)` given the data, for any
  `IsSupNormLike` norm and threshold.
* `nat_mul_unifMeasure_lt_le`: **Problem 2.3.2 for the bootstrap values**,
  `n P(‖v(a) − v(b)‖ > c) ≤ 4 P(‖∑ᵢ (v(I i) − v(J i))‖ > c)` when the right side is at most `1`
  (through the library's `sum_measure_lt_le_two_mul`, Problem 2.3.2 as the book states it);
  `forall_le_two_mul_of_measure_lt_sum_resample`: the resulting count of large values.
* `measure_exists_two_mul_lt_envSup_le`: unconditionally,
  `Pⁿ(maxₐ F(Xₐ) > 2c) ≤ 16 P(√n ‖Ĝₙ‖_𝓖 > c/2) + 2 P(F > c)`.
* `exists_eventually_nat_mul_measure_lt_envSup_le_one`: under (iii), `n P(F > K√n) ≤ 1`
  eventually (the book's `n P(F > 2mₙ√n) = O(1)`); `exists_sq_mul_measure_lt_envSup_le`: the
  weak second moment `s² P(F > s) ≤ η`.
* `lintegral_envSup_rpow_ne_top_of_weakConv_bootProcLInf`: **`P Fᵖ < ∞` for every
  `0 < p < 2`** under (iii) (the book's claim), through `lintegral_rpow_ne_top_of_tail`;
  `lintegral_envSup_ne_top_of_weakConv_bootProcLInf`: the case `p = 1`.
* `exists_integrable_envelope_of_weakConv_bootProcLInf`: a pointwise measurable class with a
  finite envelope satisfying (iii) has a measurable envelope in `L₁(P)`.
* `tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf_of_integrable`: (iii) gives the
  Glivenko–Cantelli property in mean with an integrable envelope (`L₁` uniform integrability,
  `tendsto_lintegral_of_forall_le_add`, in place of the book's `p > 1` Hölder bound).
* `isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope`,
  `isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`:
  **Theorem 3.7.1, (iii) ⇒ `𝓕` is Glivenko–Cantelli, under the book's finite envelope**.
* `exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf`: under (iii) and a finite envelope,
  the Poisson multiplier process `Ŷₙ` converges weakly (unconditionally) to the same limit.
* Non-vacuity: `isGlivenkoCantelli_ratHalfLineClass_of_bootstrap`.

## Deviations from the book

* Pointwise measurability (Example 2.3.4, p. 174) in place of measurable members; the
  outer probabilities of the book are ordinary probabilities of the countable dense subclass.
* The hypothesis is unconditional weak convergence on the product, which (iii) implies
  (`ProdCondWeakConvOuterProb.weakConv_prod`); the limit is any Borel probability measure.
* The book shows `P_M(‖Ĝₙ‖*_𝓕 > mₙ) → 0` in probability for every `mₙ → ∞` and concludes
  `n P(F > 2mₙ√n) = O(1)`; here a fixed level is used (`P(‖Ĝₙ‖_𝓖 > M) ≤ η` eventually), the
  conditional statements are integrated by Markov's inequality, and the count of large values is
  shown to be `0` (not only bounded) given the data, which gives `n P(F > K√n) ≤ 1`.
* The Glivenko–Cantelli step uses an integrable envelope instead of the book's `P*Fᵖ < ∞`,
  `p > 1`.
* No error was found in the book's argument.

## See also

* Theorem 3.7.1, (iii) ⇒ (i) under a finite envelope, which combines
  `exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf` with the converse of Theorem 2.9.2
  under an integrable envelope (`isDonskerL2_of_weakConv_multProcCentredLInf_of_integrable`),
  is in `EmpiricalProcess.Bootstrap.DonskerBookFinite`
  (`isDonskerL2_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`).

## Not covered

* Classes that are not pointwise measurable.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Two independent resamples as an i.i.d. sequence of index pairs -/

section Pairs

variable {n : ℕ}

/-- The two resampling index vectors `(I, J)` read off the coordinates `1, …, n` of a sequence
of index pairs: `I j = (ω (j + 1)).1`, `J j = (ω (j + 1)).2`. -/
def resamplePairs (n : ℕ) (ω : ℕ → Fin n × Fin n) : (Fin n → Fin n) × (Fin n → Fin n) :=
  (fun j => (ω (j + 1)).1, fun j => (ω (j + 1)).2)

theorem measurable_resamplePairs (n : ℕ) : Measurable (resamplePairs n) :=
  (Measurable.of_eval fun j : Fin n => (measurable_pi_apply ((j : ℕ) + 1)).fst).prodMk
    (Measurable.of_eval fun j : Fin n => (measurable_pi_apply ((j : ℕ) + 1)).snd)

theorem unifLaw_id_singleton {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (w : W) :
    unifLaw (id : W → W) {w} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  classical
  simp only [unifLaw, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply' _ (measurableSet_singleton w), id, smul_eq_mul]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  simp

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

/-- Under i.i.d. uniform index pairs, the two resampling vectors read off the coordinates
`1, …, n` are independent and uniform on `Fin n → Fin n`. -/
theorem map_infinitePi_resamplePairs [NeZero n] :
    (Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n)).map (resamplePairs n) =
      (unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)) := by
  classical
  refine Measure.ext_iff_singleton.2 fun ⟨I, J⟩ => ?_
  rw [Measure.map_apply (measurable_resamplePairs n) (measurableSet_singleton _)]
  set e : Fin n ↪ ℕ := ⟨fun j => (j : ℕ) + 1, fun a b h => Fin.ext (by simpa using h)⟩
  set t : ℕ → Set (Fin n × Fin n) := fun i => {p | ∀ j : Fin n, (j : ℕ) + 1 = i → p = (I j, J j)}
  have ht : ∀ j : Fin n, t (e j) = {(I j, J j)} := fun j => by
    ext p
    simp only [t, e, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h => h j rfl, fun h j' hj' => ?_⟩
    have hj'' : (j' : ℕ) + 1 = (j : ℕ) + 1 := hj'
    have : j' = j := Fin.ext (by omega)
    rw [this, h]
  have hpre : resamplePairs n ⁻¹' {(I, J)} =
      Set.pi ↑(Finset.univ.map e) t := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, resamplePairs, Prod.mk.injEq, Set.mem_pi,
      Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, t, e, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ j j' hj'
      have hj'' : (j' : ℕ) + 1 = (j : ℕ) + 1 := hj'
      have : j' = j := Fin.ext (by omega)
      subst this
      exact Prod.ext (congrFun h1 j') (congrFun h2 j')
    · intro h
      exact ⟨funext fun j => congrArg Prod.fst (h j j rfl),
        funext fun j => congrArg Prod.snd (h j j rfl)⟩
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => unifMeasure (Fin n × Fin n))
    (s := Finset.univ.map e) (t := t) (fun i _ => (Set.to_countable _).measurableSet)
  rw [hpre, hpi, Finset.prod_map, ← Set.singleton_prod_singleton, Measure.prod_prod,
    unifLaw_id_singleton, unifLaw_id_singleton]
  simp only [ht, unifMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_fun]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by simp [NeZero.ne n])) (Or.inl (by simp)), mul_pow,
    ENNReal.inv_pow]

/-- The uniform law on a product of two finite sets is invariant under the swap. -/
theorem map_swap_unifMeasure {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] : (unifMeasure (W × W)).map Prod.swap = unifMeasure (W × W) := by
  refine Measure.ext_iff_singleton.2 fun p => ?_
  rw [Measure.map_apply measurable_swap (measurableSet_singleton _),
    show Prod.swap ⁻¹' {p} = {p.swap} by ext q; simp [Prod.swap_eq_iff_eq_swap],
    unifMeasure_singleton, unifMeasure_singleton]

theorem sum_fin_add_one_eq_seqSum {E : Type*} [AddCommGroup E] (g : ℕ → E) (n : ℕ) :
    ∑ j : Fin n, g ((j : ℕ) + 1) = seqSum g n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j + 1)) n, Finset.range_eq_Ico,
    Finset.sum_Ico_add' g 0 n 1, seqSum]
  rfl

theorem sup_fin_add_one_eq_sup_Icc (g : ℕ → ℝ≥0∞) (n : ℕ) :
    (Finset.univ.sup fun j : Fin n => g ((j : ℕ) + 1)) = (Finset.Icc 1 n).sup g := by
  refine le_antisymm (Finset.sup_le fun j _ => Finset.le_sup (f := g)
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (Finset.sup_le fun k hk => ?_)
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
  have := Finset.le_sup (f := fun j : Fin n => g ((j : ℕ) + 1))
    (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin n))
  simpa [show k - 1 + 1 = k by omega] using this

end Pairs

/-! ### The Lévy-type inequality for bootstrap values and Problem 2.3.2 -/

section LevyBootstrap

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] {N : E → ℝ≥0∞} {n : ℕ}

/-- The differences `Zᵢ(ω) = v((ωᵢ).1) − v((ωᵢ).2)` of the values at a sequence of index
pairs. -/
def pairDiffSeq (v : Fin n → E) (i : ℕ) (ω : ℕ → Fin n × Fin n) : E :=
  v (ω i).1 - v (ω i).2

theorem measurable_pairDiffSeq (v : Fin n → E) (i : ℕ) : Measurable (pairDiffSeq v i) :=
  (measurable_of_countable (fun p : Fin n × Fin n => v p.1 - v p.2)).comp (measurable_pi_apply i)

variable [NeZero n]

theorem iIndepFun_pairDiffSeq (v : Fin n → E) :
    iIndepFun (pairDiffSeq v) (Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n)) :=
  iIndepFun_infinitePi (X := fun _ (p : Fin n × Fin n) => v p.1 - v p.2)
    fun _ => measurable_of_countable _

theorem map_pairDiffSeq (v : Fin n → E) (i : ℕ) :
    (Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n)).map (pairDiffSeq v i) =
      (unifMeasure (Fin n × Fin n)).map fun p => v p.1 - v p.2 := by
  rw [show pairDiffSeq v i = (fun p : Fin n × Fin n => v p.1 - v p.2) ∘ fun ω => ω i from rfl,
    ← Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n))
      (measurable_of_countable _) (measurable_pi_apply i),
    Measure.infinitePi_map_eval]

theorem identDistrib_pairDiffSeq_neg [MeasurableNeg E] (v : Fin n → E) (i : ℕ) :
    IdentDistrib (pairDiffSeq v i) (fun ω => -pairDiffSeq v i ω)
      (Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n))
      (Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n)) where
  aemeasurable_fst := (measurable_pairDiffSeq v i).aemeasurable
  aemeasurable_snd := (measurable_pairDiffSeq v i).neg.aemeasurable
  map_eq := by
    have h : (fun ω => -pairDiffSeq v i ω) =
        (fun p : Fin n × Fin n => v p.1 - v p.2) ∘ Prod.swap ∘ fun ω => ω i := by
      funext ω; simp [pairDiffSeq]
    rw [map_pairDiffSeq, h, ← Measure.map_map
      (μ := Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n))
      (measurable_of_countable _) (measurable_swap.comp (measurable_pi_apply i)),
      ← Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n))
      measurable_swap (measurable_pi_apply i), Measure.infinitePi_map_eval, map_swap_unifMeasure]

variable [MeasurableAdd₂ E] [MeasurableNeg E]

/-- **The Lévy-type inequality for the bootstrap values** (van der Vaart and Wellner (2023),
proof of Theorem 3.7.1, p. 496, "Adapt the proof of the Lévy inequality given by
Proposition A.1.2"): for values `v : Fin n → E` (the book: `f ↦ f(Xⱼ)` at the original
observations) and two independent resamples `I, J` (uniform on `Fin n → Fin n`; the book's
`X̂ᵢ = X_{I i}` and `Ŷᵢ = X_{J i}`),
`P(maxᵢ ‖v(I i) − v(J i)‖ > c) ≤ 2 P(‖∑ᵢ (v(I i) − v(J i))‖ > c)`.
The norm is any `IsSupNormLike` function (for a countable class, `supNorm`); `c` is any
threshold in `[0, ∞]`. The summands are independent and symmetric given the data, so this is
Proposition A.1.2 (`levy_maxTerm`) for the i.i.d. index pairs `(I i, J i)`. -/
theorem measure_lt_sup_resample_le (hN : IsSupNormLike N) (v : Fin n → E) (c : ℝ≥0∞) :
    ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c < Finset.univ.sup fun j => N (v (p.1 j) - v (p.2 j))} ≤
      2 * ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))} := by
  rw [← map_infinitePi_resamplePairs, Measure.map_apply (measurable_resamplePairs n)
    (Set.to_countable _).measurableSet, Measure.map_apply (measurable_resamplePairs n)
    (Set.to_countable _).measurableSet]
  have h := levy_maxTerm hN (measurable_pairDiffSeq v) (iIndepFun_pairDiffSeq v)
    (identDistrib_pairDiffSeq_neg v) n c
  convert h using 3
  · ext ω
    simp only [mem_preimage, mem_ofPred_eq, resamplePairs, maxTerm, pairDiffSeq]
    rw [← sup_fin_add_one_eq_sup_Icc (fun k => N (v (ω k).1 - v (ω k).2))] <;> rfl
  · ext ω
    simp only [mem_preimage, mem_ofPred_eq, resamplePairs, partialSum, pairDiffSeq]
    rw [← sum_fin_add_one_eq_seqSum (fun k => v (ω k).1 - v (ω k).2)]

/-- **Problems and Complements 2.3.2 for the bootstrap values** (proof of Theorem 3.7.1, p. 496,
"In view of Problem 2.3.2"): if `4 P(‖∑ᵢ (v(I i) − v(J i))‖ > c) ≤ 1`, then
`n P(‖v(a) − v(b)‖ > c) ≤ 4 P(‖∑ᵢ (v(I i) − v(J i))‖ > c)` for a uniform pair `(a, b)`. -/
theorem nat_mul_unifMeasure_lt_le (hN : IsSupNormLike N) (v : Fin n → E) (c : ℝ≥0∞)
    (hq : 4 * ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))} ≤ 1) :
    (n : ℝ≥0∞) * unifMeasure (Fin n × Fin n) {p | c < N (v p.1 - v p.2)} ≤
      4 * ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))} := by
  set q := ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
    {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))}
  set μ' := Measure.infinitePi fun _ : ℕ => unifMeasure (Fin n × Fin n)
  have hV : ∀ i, Measurable fun ω => N (pairDiffSeq v i ω) := fun i =>
    hN.measurable.comp (measurable_pairDiffSeq v i)
  have hind : iIndepFun (fun i ω => N (pairDiffSeq v i ω)) μ' :=
    (iIndepFun_pairDiffSeq v).comp (fun _ => N) fun _ => hN.measurable
  have hmax : μ' {ω | c < (Finset.Icc 1 n).sup fun i => N (pairDiffSeq v i ω)} ≤ 2 * q := by
    have h := measure_lt_sup_resample_le hN v c
    rw [← map_infinitePi_resamplePairs (n := n), Measure.map_apply (measurable_resamplePairs n)
      (Set.to_countable _).measurableSet, map_infinitePi_resamplePairs] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, resamplePairs, pairDiffSeq]
    rw [← sup_fin_add_one_eq_sup_Icc (fun k => N (v (ω k).1 - v (ω k).2))] <;> rfl
  have hhalf : 2 * μ' {ω | c < (Finset.Icc 1 n).sup fun i => N (pairDiffSeq v i ω)} ≤ 1 :=
    calc 2 * μ' {ω | c < (Finset.Icc 1 n).sup fun i => N (pairDiffSeq v i ω)} ≤ 2 * (2 * q) := by
          gcongr
      _ = 4 * q := by rw [← mul_assoc]; norm_num
      _ ≤ 1 := hq
  have h2 := sum_measure_lt_le_two_mul hV hind (Finset.Icc 1 n) c hhalf
  have hterm : ∀ i, μ' {ω | c < N (pairDiffSeq v i ω)} =
      unifMeasure (Fin n × Fin n) {p | c < N (v p.1 - v p.2)} := fun i => by
    show μ' (pairDiffSeq v i ⁻¹' {a | c < N a}) =
      unifMeasure (Fin n × Fin n) ((fun p : Fin n × Fin n => v p.1 - v p.2) ⁻¹' {a | c < N a})
    rw [← Measure.map_apply (measurable_pairDiffSeq v i)
      (measurableSet_lt measurable_const hN.measurable), map_pairDiffSeq,
      Measure.map_apply (measurable_of_countable _)
      (measurableSet_lt measurable_const hN.measurable)]
  simp only [hterm, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at h2
  calc (n : ℝ≥0∞) * unifMeasure (Fin n × Fin n) {p | c < N (v p.1 - v p.2)}
      ≤ 2 * μ' {ω | c < (Finset.Icc 1 n).sup fun i => N (pairDiffSeq v i ω)} := h2
    _ ≤ 2 * (2 * q) := by gcongr
    _ = 4 * q := by rw [← mul_assoc]; norm_num

/-- **No large bootstrap value when the symmetrized bootstrap sum is small** (proof of
Theorem 3.7.1, p. 496, the step from Problem 2.3.2 to the count of large observations): if
`8 P(‖∑ᵢ (v(I i) − v(J i))‖ > c) < 1` and at most half of the values have `‖v(b)‖ > c`, then
every value has `‖v(a)‖ ≤ 2c`. The book bounds
`n P(‖v(X̂₁)‖ > 2c) P(‖v(Ŷ₁)‖ ≤ c) ≤ n P(‖v(X̂₁) − v(Ŷ₁)‖ > c)`; here a single large value
already gives `n P(‖v(a) − v(b)‖ > c) ≥ 1/2`, which `nat_mul_unifMeasure_lt_le` excludes. -/
theorem forall_le_two_mul_of_measure_lt_sum_resample (hN : IsSupNormLike N) (v : Fin n → E)
    (c : ℝ≥0∞)
    (hq : 8 * ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))} < 1)
    (hB : 2 * (Finset.univ.filter fun b => c < N (v b)).card ≤ n) :
    ∀ a, N (v a) ≤ 2 * c := by
  classical
  set q := ((unifLaw (id : (Fin n → Fin n) → _)).prod (unifLaw (id : (Fin n → Fin n) → _)))
    {p | c < N (∑ j, (v (p.1 j) - v (p.2 j)))}
  by_contra! hcon
  obtain ⟨a0, ha0⟩ := hcon
  set Bf := Finset.univ.filter fun b => ¬ c < N (v b)
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun b : Fin n => c < N (v b))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hm : n ≤ 2 * Bf.card := by
    show n ≤ 2 * (Finset.univ.filter fun b => ¬ c < N (v b)).card
    omega
  have hsub : (↑(({a0} : Finset (Fin n)) ×ˢ Bf) : Set (Fin n × Fin n)) ⊆
      {p | c < N (v p.1 - v p.2)} := by
    rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Finset.coe_singleton, Set.mem_prod, mem_singleton_iff,
      Finset.mem_coe, Bf, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hab
    obtain ⟨rfl, hb⟩ := hab
    show c < N (v a - v b)
    by_contra! hle
    have h1 : N (v a) ≤ N (v a - v b) + N (v b) := by
      simpa using hN.add_le (v a - v b) (v b)
    exact absurd (h1.trans ((add_le_add hle hb).trans (two_mul c).symm.le)) (not_le.2 ha0)
  have hρ : unifMeasure (Fin n × Fin n) (↑(({a0} : Finset (Fin n)) ×ˢ Bf)) =
      ((n : ℝ≥0∞) * n)⁻¹ * Bf.card := by
    rw [unifMeasure, Measure.smul_apply, Measure.count_apply_finset, Finset.card_product,
      Finset.card_singleton, one_mul, smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    push_cast; rfl
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne n]
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hlow : 1 ≤ 2 * ((n : ℝ≥0∞) * unifMeasure (Fin n × Fin n) {p | c < N (v p.1 - v p.2)}) := by
    calc (1 : ℝ≥0∞) = (n : ℝ≥0∞)⁻¹ * n := (ENNReal.inv_mul_cancel hn0 hnt).symm
      _ ≤ (n : ℝ≥0∞)⁻¹ * ((2 * Bf.card : ℕ) : ℝ≥0∞) := by gcongr
      _ = 2 * ((n : ℝ≥0∞) * (((n : ℝ≥0∞) * n)⁻¹ * Bf.card)) := by
          rw [ENNReal.mul_inv (Or.inl hn0) (Or.inl hnt)]
          push_cast
          rw [show (n : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ * Bf.card) =
              (n * (n : ℝ≥0∞)⁻¹) * ((n : ℝ≥0∞)⁻¹ * Bf.card) by ring,
            ENNReal.mul_inv_cancel hn0 hnt]
          ring
      _ ≤ _ := by rw [← hρ]; gcongr
  have hq4 : 4 * q ≤ 1 := by
    refine le_trans ?_ hq.le
    calc 4 * q ≤ 4 * q + 4 * q := le_add_self
      _ = 8 * q := by rw [← add_mul]; norm_num
  have hup := nat_mul_unifMeasure_lt_le hN v c hq4
  have : 2 * ((n : ℝ≥0∞) * unifMeasure (Fin n × Fin n) {p | c < N (v p.1 - v p.2)}) < 1 :=
    calc _ ≤ 2 * (4 * q) := by gcongr
      _ = 8 * q := by rw [← mul_assoc]; norm_num
      _ < 1 := hq
  exact absurd (hlow.trans_lt this) (lt_irrefl _)

end LevyBootstrap

/-! ### Product measures with a probability factor -/

section ProdFactor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Adding an independent probability factor does not change the measure of an event that
depends on the other two factors only (second factor kept). -/
theorem prod_prod_apply_fst_snd_fst (μ : Measure α) [SFinite μ] (ν ν' : Measure β) [SFinite ν]
    [IsProbabilityMeasure ν'] {T : Set (α × β)} (hT : MeasurableSet T) :
    (μ.prod (ν.prod ν')) {z | (z.1, z.2.1) ∈ T} = (μ.prod ν) T := by
  have hm : MeasurableSet {z : α × β × β | (z.1, z.2.1) ∈ T} :=
    hT.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [Measure.prod_apply hm, Measure.prod_apply hT]
  refine lintegral_congr fun x => ?_
  rw [show Prod.mk x ⁻¹' {z : α × β × β | (z.1, z.2.1) ∈ T} = (Prod.mk x ⁻¹' T) ×ˢ univ by
    ext; simp, Measure.prod_prod, measure_univ, mul_one]

/-- Adding an independent probability factor does not change the measure of an event that
depends on the other two factors only (third factor kept). -/
theorem prod_prod_apply_fst_snd_snd (μ : Measure α) [SFinite μ] (ν ν' : Measure β)
    [IsProbabilityMeasure ν] [SFinite ν'] {T : Set (α × β)} (hT : MeasurableSet T) :
    (μ.prod (ν.prod ν')) {z | (z.1, z.2.2) ∈ T} = (μ.prod ν') T := by
  have hm : MeasurableSet {z : α × β × β | (z.1, z.2.2) ∈ T} :=
    hT.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [Measure.prod_apply hm, Measure.prod_apply hT]
  refine lintegral_congr fun x => ?_
  rw [show Prod.mk x ⁻¹' {z : α × β × β | (z.1, z.2.2) ∈ T} = univ ×ˢ (Prod.mk x ⁻¹' T) by
    ext; simp, Measure.prod_prod, measure_univ, one_mul]

end ProdFactor

/-! ### The envelope of a countable class from the bootstrap -/

section Envelope

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓖 : Set (𝒳 → ℝ)}

/-- The pointwise envelope `z ↦ sup_{g ∈ 𝓖} |g(z)|` of a class, in `[0, ∞]` (the book's `F`, for
a countable class, or the measurable envelope of a pointwise measurable class). -/
noncomputable def envSup (𝓖 : Set (𝒳 → ℝ)) (z : 𝒳) : ℝ≥0∞ := ⨆ g ∈ 𝓖, ‖g z‖ₑ

omit [MeasurableSpace 𝒳] in
theorem envSup_le_ofReal {𝓕 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕) {G : 𝒳 → ℝ}
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (z : 𝒳) : envSup 𝓖 z ≤ ENNReal.ofReal (G z) :=
  iSup₂_le fun g hg => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hG g (h𝓖𝓕 hg) z)

theorem measurable_envSup (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) :
    Measurable (envSup 𝓖) :=
  Measurable.biSup _ h𝓖c fun g hg => (h𝓖m g hg).eNorm

/-- The values `(g(x_k))_{g ∈ 𝓖}` of the class at the `k`-th observation. -/
def classVals (𝓖 : Set (𝒳 → ℝ)) {n : ℕ} (x : Fin n → 𝒳) (k : Fin n) : 𝓖 → ℝ :=
  fun g => (g : 𝒳 → ℝ) (x k)

omit [MeasurableSpace 𝒳] in
theorem supNorm_classVals {n : ℕ} (x : Fin n → 𝒳) (k : Fin n) :
    supNorm (classVals 𝓖 x k) = envSup 𝓖 (x k) := by
  rw [envSup, iSup_subtype']
  rfl

omit [MeasurableSpace 𝒳] in
/-- `‖∑ⱼ (δ_{x_{I j}} − δ_{x_{J j}})‖_𝓖 ≤ √n ‖Ĝₙ(I)‖_𝓖 + √n ‖Ĝₙ(J)‖_𝓖`. -/
theorem supNorm_sum_classVals_sub_le {n : ℕ} (x : Fin n → 𝒳) (I J : Fin n → Fin n) :
    supNorm (∑ j, (classVals 𝓖 x (I j) - classVals 𝓖 x (J j))) ≤
      bootSupSum 𝓖 x I + bootSupSum 𝓖 x J := by
  refine iSup_le fun g => ?_
  set m := (n : ℝ)⁻¹ * ∑ i, (g : 𝒳 → ℝ) (x i)
  have h : (∑ j, (classVals 𝓖 x (I j) - classVals 𝓖 x (J j))) g =
      (∑ j, ((g : 𝒳 → ℝ) (x (I j)) - m)) - ∑ j, ((g : 𝒳 → ℝ) (x (J j)) - m) := by
    simp only [Finset.sum_apply, Pi.sub_apply, classVals, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  refine eNorm_sub_le.trans (add_le_add ?_ ?_)
  · exact le_iSup₂_of_le (f := fun (g : 𝒳 → ℝ) (_ : g ∈ 𝓖) =>
      ‖∑ j, (g (x (I j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))‖ₑ) (g : 𝒳 → ℝ) g.2 le_rfl
  · exact le_iSup₂_of_le (f := fun (g : 𝒳 → ℝ) (_ : g ∈ 𝓖) =>
      ‖∑ j, (g (x (J j)) - (n : ℝ)⁻¹ * ∑ i, g (x i))‖ₑ) (g : 𝒳 → ℝ) g.2 le_rfl

/-- **Large observations are rare when the bootstrap process is small** (proof of
Theorem 3.7.1, p. 496, unconditional form): for a countable class `𝓖` of measurable functions,
every `c ∈ [0, ∞]` and `n ≥ 1`,
`Pⁿ(maxₐ F(Xₐ) > 2c) ≤ 16 P(√n ‖Ĝₙ‖_𝓖 > c/2) + 2 P(F > c)` with `F = envSup 𝓖`, the first
probability under `Pⁿ` times the uniform law of the resampling indices. Given the data, the
Lévy-type inequality and Problem 2.3.2 (`forall_le_two_mul_of_measure_lt_sum_resample`) exclude
a value `F(xₐ) > 2c` unless the symmetrized bootstrap sum exceeds `c` with conditional
probability at least `1/8`, or more than half of the `F(x_b)` exceed `c`; Markov's inequality
bounds the data-probability of both. -/
theorem measure_exists_two_mul_lt_envSup_le (P : Measure 𝒳) [IsProbabilityMeasure P]
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (n : ℕ) [NeZero n] (c : ℝ≥0∞) :
    (Measure.pi fun _ : Fin n => P) {x | ∃ a, 2 * c < envSup 𝓖 (x a)} ≤
      16 * ((Measure.pi fun _ : Fin n => P).prod (unifLaw (id : (Fin n → Fin n) → _)))
        {p | c / 2 < bootSupSum 𝓖 p.1 p.2} + 2 * P {z | c < envSup 𝓖 z} := by
  classical
  have := h𝓖c.to_subtype
  set Pn := Measure.pi fun _ : Fin n => P
  set U := unifLaw (id : (Fin n → Fin n) → _)
  have hcv : ∀ I J : Fin n → Fin n, Measurable fun x : Fin n → 𝒳 =>
      ∑ j, (classVals 𝓖 x (I j) - classVals 𝓖 x (J j)) := fun I J =>
    Measurable.of_eval fun g => by
      simp only [Finset.sum_apply, Pi.sub_apply, classVals]
      exact Finset.measurable_sum _ fun j _ =>
        ((h𝓖m g g.2).comp (measurable_pi_apply _)).sub ((h𝓖m g g.2).comp (measurable_pi_apply _))
  set S : Set ((Fin n → 𝒳) × ((Fin n → Fin n) × (Fin n → Fin n))) :=
    {z | c < supNorm (∑ j, (classVals 𝓖 z.1 (z.2.1 j) - classVals 𝓖 z.1 (z.2.2 j)))}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_from_prod_countable_left fun p => isSupNormLike_supNorm.measurable.comp
      (hcv p.1 p.2))
  set q : (Fin n → 𝒳) → ℝ≥0∞ := fun x => (U.prod U) (Prod.mk x ⁻¹' S)
  have hqm : Measurable q := measurable_measure_prodMk_left hSm
  set A : Set 𝒳 := {z | c < envSup 𝓖 z}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (measurable_envSup h𝓖c h𝓖m)
  set k : (Fin n → 𝒳) → ℝ≥0∞ := fun x => ∑ b, A.indicator 1 (x b)
  have hkm : Measurable k := Finset.measurable_sum _ fun b _ =>
    (measurable_one.indicator hAm).comp (measurable_pi_apply b)
  have hk : ∀ x, ((Finset.univ.filter fun b => c < envSup 𝓖 (x b)).card : ℝ≥0∞) = k x := by
    intro x
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : c < envSup 𝓖 (x b)
    · simp [h, A]
    · simp [h, A]
  -- the event is covered by the two Markov events
  have hcover : {x : Fin n → 𝒳 | ∃ a, 2 * c < envSup 𝓖 (x a)} ⊆
      {x | 1 ≤ 8 * q x} ∪ {x | (n : ℝ≥0∞) ≤ 2 * k x} := by
    intro x ⟨a, ha⟩
    by_contra hx
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hx
    have hB : 2 * (Finset.univ.filter fun b => c < supNorm (classVals 𝓖 x b)).card ≤ n := by
      have h2 : ((2 * (Finset.univ.filter fun b => c < envSup 𝓖 (x b)).card : ℕ) : ℝ≥0∞) <
          (n : ℝ≥0∞) := by
        push_cast; rw [hk]; exact hx.2
      simp only [supNorm_classVals]
      exact_mod_cast h2.le
    have := forall_le_two_mul_of_measure_lt_sum_resample isSupNormLike_supNorm
      (classVals 𝓖 x) c hx.1 hB a
    rw [supNorm_classVals] at this
    exact absurd ha (not_lt.2 this)
  -- Markov for the conditional probability
  have h1 : Pn {x | 1 ≤ 8 * q x} ≤ 8 * (Pn.prod (U.prod U)) S := by
    have h := mul_meas_ge_le_lintegral₀ (μ := Pn) (hqm.const_mul 8).aemeasurable 1
    rw [one_mul, lintegral_const_mul _ hqm, ← Measure.prod_apply hSm] at h
    exact h
  -- Markov for the count
  have h2 : Pn {x | (n : ℝ≥0∞) ≤ 2 * k x} ≤ 2 * P A := by
    have h := mul_meas_ge_le_lintegral₀ (μ := Pn) (hkm.const_mul 2).aemeasurable (n : ℝ≥0∞)
    have hint : ∫⁻ x, k x ∂Pn = n * P A := by
      show ∫⁻ x, ∑ b, A.indicator 1 (x b) ∂Pn = _
      rw [lintegral_finsetSum (f := fun b (x : Fin n → 𝒳) => A.indicator 1 (x b)) _
        fun b _ => (measurable_one.indicator hAm).comp (measurable_pi_apply b)]
      have hb : ∀ b : Fin n, ∫⁻ x, A.indicator 1 (x b) ∂Pn = P A := fun b => by
        rw [(measurePreserving_eval (fun _ : Fin n => P) b).lintegral_comp
          (measurable_one.indicator hAm), lintegral_indicator_one hAm]
      simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [lintegral_const_mul _ hkm, hint] at h
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by simp [NeZero.ne n]
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [show 2 * ((n : ℝ≥0∞) * P A) = n * (2 * P A) by ring] at h
    exact (ENNReal.mul_le_mul_iff_right hn0 hnt).1 h
  -- the symmetrized sum is bounded by two bootstrap sums
  have h3 : (Pn.prod (U.prod U)) S ≤ 2 * (Pn.prod U) {p | c / 2 < bootSupSum 𝓖 p.1 p.2} := by
    set T : Set ((Fin n → 𝒳) × (Fin n → Fin n)) := {p | c / 2 < bootSupSum 𝓖 p.1 p.2}
    have hTm : MeasurableSet T :=
      measurableSet_lt measurable_const (measurable_bootSupSum h𝓖c h𝓖m n)
    have hsub : S ⊆ {z | (z.1, z.2.1) ∈ T} ∪ {z | (z.1, z.2.2) ∈ T} := by
      intro z hz
      by_contra hz'
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt, T] at hz'
      have := (supNorm_sum_classVals_sub_le z.1 z.2.1 z.2.2).trans (add_le_add hz'.1 hz'.2)
      rw [ENNReal.add_halves] at this
      exact absurd hz (not_lt.2 this)
    calc (Pn.prod (U.prod U)) S
        ≤ (Pn.prod (U.prod U)) {z | (z.1, z.2.1) ∈ T} +
            (Pn.prod (U.prod U)) {z | (z.1, z.2.2) ∈ T} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = 2 * (Pn.prod U) T := by
          rw [prod_prod_apply_fst_snd_fst Pn U U hTm, prod_prod_apply_fst_snd_snd Pn U U hTm,
            two_mul]
  calc Pn {x | ∃ a, 2 * c < envSup 𝓖 (x a)}
      ≤ Pn {x | 1 ≤ 8 * q x} + Pn {x | (n : ℝ≥0∞) ≤ 2 * k x} :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ 8 * (2 * (Pn.prod U) {p | c / 2 < bootSupSum 𝓖 p.1 p.2}) + 2 * P A := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by ring

end Envelope

/-! ### Moments of order `p < 2` from a weak second moment -/

section TailMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A dyadic bracket: if `0 < c < v < ∞`, then `2^j c < v ≤ 2^{j+1} c` for some `j`. -/
theorem exists_dyadic_bracket {c v : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hcv : c < v)
    (hvt : v ≠ ⊤) : ∃ j : ℕ, 2 ^ j * c < v ∧ v ≤ 2 ^ (j + 1) * c := by
  classical
  have hex : ∃ j : ℕ, v ≤ 2 ^ (j + 1) * c := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hvt hc0)
    refine ⟨n, (ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hct)).1 (hn.le.trans ?_)⟩
    have : n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos n.le_succ)
    exact_mod_cast this
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, one_mul]; exact hcv
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [not_le, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact this

/-- **Moments of order `p < 2` from a weak second moment**: if `s² μ(V > s) ≤ η < ∞` for every
finite `s ≥ c` (with `0 < c < ∞`) and `μ` is finite, then `∫ Vᵖ dμ < ∞` for every
`0 < p < 2`. Proof: `Vᵖ ≤ cᵖ + ∑ⱼ (2^{j+1}c)ᵖ 1{V > 2ʲc}` and
`(2^{j+1}c)ᵖ μ(V > 2ʲc) ≤ 2ᵖ η c^{p−2} (2^{p−2})ʲ`, a convergent geometric series. -/
theorem lintegral_rpow_ne_top_of_tail [IsFiniteMeasure μ] {V : Ω → ℝ≥0∞} (hV : Measurable V)
    {c η : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hηt : η ≠ ⊤)
    (htail : ∀ s : ℝ≥0∞, c ≤ s → s ≠ ⊤ → s ^ 2 * μ {ω | s < V ω} ≤ η) {p : ℝ} (hp0 : 0 < p)
    (hp2 : p < 2) : ∫⁻ ω, V ω ^ p ∂μ ≠ ⊤ := by
  set u : ℕ → ℝ≥0∞ := fun j => 2 ^ j * c with hu
  have hu0 : ∀ j, u j ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ two_ne_zero) hc0
  have hut : ∀ j, u j ≠ ⊤ := fun j =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hct
  have hcu : ∀ j, c ≤ u j := fun j => le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  have hsucc : ∀ j : ℕ, (2 : ℝ≥0∞) ^ (j + 1) * c = 2 * u j := fun j => by rw [hu]; ring
  -- pointwise dyadic bound
  have hpt : ∀ ω, V ω ^ p ≤ c ^ p +
      ∑' j : ℕ, (2 * u j) ^ p * {x | u j < x}.indicator 1 (V ω) := by
    intro ω
    by_cases hv : V ω ≤ c
    · exact le_add_right (ENNReal.rpow_le_rpow hv hp0.le)
    push Not at hv
    refine le_add_left ?_
    rcases eq_or_ne (V ω) ⊤ with hvt | hvt
    · have hcp : c ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc0) hct).ne'
      calc V ω ^ p ≤ ⊤ := le_top
        _ = ∑' _ : ℕ, c ^ p := (ENNReal.tsum_const_eq_top_of_ne_zero hcp).symm
        _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
            rw [Set.indicator_of_mem (show V ω ∈ {x | u j < x} from by
              rw [hvt]; exact lt_top_iff_ne_top.2 (hut j)), Pi.one_apply, mul_one]
            exact ENNReal.rpow_le_rpow ((hcu j).trans (le_mul_of_one_le_left' one_le_two))
              hp0.le
    · obtain ⟨j, hj1, hj2⟩ := exists_dyadic_bracket hc0 hct hv hvt
      calc V ω ^ p ≤ (2 * u j) ^ p := by
            rw [← hsucc]; exact ENNReal.rpow_le_rpow hj2 hp0.le
        _ = (2 * u j) ^ p * {x | u j < x}.indicator 1 (V ω) := by
            rw [Set.indicator_of_mem (show V ω ∈ {x | u j < x} from hj1), Pi.one_apply, mul_one]
        _ ≤ _ := ENNReal.le_tsum (f := fun j => (2 * u j) ^ p * {x | u j < x}.indicator 1 (V ω)) j
  -- the terms of the geometric series
  set r : ℝ≥0∞ := 2 ^ (p - 2) with hr
  have hr1 : r < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hterm : ∀ j : ℕ, (2 * u j) ^ p * μ {ω | u j < V ω} ≤
      (2 ^ p * η * c ^ (p - 2)) * r ^ j := fun j => by
    have hP : μ {ω | u j < V ω} ≤ η * (u j ^ 2)⁻¹ := by
      have h := htail (u j) (hcu j) (hut j)
      have h2 : u j ^ 2 ≠ 0 := pow_ne_zero _ (hu0 j)
      have h2t : u j ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (hut j)
      calc μ {ω | u j < V ω} = (u j ^ 2 * (u j ^ 2)⁻¹) * μ {ω | u j < V ω} := by
            rw [ENNReal.mul_inv_cancel h2 h2t, one_mul]
        _ = u j ^ 2 * μ {ω | u j < V ω} * (u j ^ 2)⁻¹ := by ring
        _ ≤ η * (u j ^ 2)⁻¹ := by gcongr
    have hpow : u j ^ p * (u j ^ 2)⁻¹ = u j ^ (p - 2) := by
      rw [← ENNReal.rpow_two, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (hu0 j) (hut j)]
      ring_nf
    have hgeo : u j ^ (p - 2) = c ^ (p - 2) * r ^ j := by
      rw [hu, ENNReal.mul_rpow_of_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hct,
        hr, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, mul_comm (j : ℝ)]
      ring
    calc (2 * u j) ^ p * μ {ω | u j < V ω} ≤ (2 * u j) ^ p * (η * (u j ^ 2)⁻¹) := by gcongr
      _ = 2 ^ p * η * (u j ^ p * (u j ^ 2)⁻¹) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]; ring
      _ = (2 ^ p * η * c ^ (p - 2)) * r ^ j := by rw [hpow, hgeo]; ring
  have hind : ∀ j, Measurable fun ω => {x | u j < x}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V ω) :=
    fun j => (measurable_one.indicator (measurableSet_lt measurable_const measurable_id)).comp hV
  have hset : ∀ j, ∫⁻ ω, {x | u j < x}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V ω) ∂μ =
      μ {ω | u j < V ω} := fun j => by
    rw [show (fun ω => {x | u j < x}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (V ω)) =
        {ω | u j < V ω}.indicator 1 by
      funext ω
      by_cases h : u j < V ω
      · rw [Set.indicator_of_mem (show V ω ∈ {x | u j < x} from h),
          Set.indicator_of_mem (show ω ∈ {ω | u j < V ω} from h)]
        rfl
      · rw [Set.indicator_of_notMem (show V ω ∉ {x | u j < x} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | u j < V ω} from h)],
      lintegral_indicator_one (measurableSet_lt measurable_const hV)]
  have hle : ∫⁻ ω, V ω ^ p ∂μ ≤
      c ^ p * μ Set.univ + (2 ^ p * η * c ^ (p - 2)) * (1 - r)⁻¹ := by
    calc ∫⁻ ω, V ω ^ p ∂μ
        ≤ ∫⁻ ω, (c ^ p + ∑' j : ℕ, (2 * u j) ^ p * {x | u j < x}.indicator 1 (V ω)) ∂μ :=
          lintegral_mono hpt
      _ = c ^ p * μ Set.univ + ∑' j : ℕ, (2 * u j) ^ p * μ {ω | u j < V ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            lintegral_tsum fun j => ((hind j).const_mul _).aemeasurable]
          congr 1
          refine tsum_congr fun j => ?_
          rw [lintegral_const_mul _ (hind j), hset]
      _ ≤ c ^ p * μ Set.univ + ∑' j : ℕ, (2 ^ p * η * c ^ (p - 2)) * r ^ j := by
          exact add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hct) (measure_ne_top _ _), ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
      ENNReal.ofNat_ne_top) hηt) (ENNReal.rpow_ne_top_of_ne_zero hc0 hct))
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne')⟩) hle

end TailMoments

/-! ### Statement (iii) forces a weak second moment of the envelope -/

section Tail

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 𝓖 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]

/-- **`‖Ĝₙ‖_𝓖` is bounded in probability** when the bootstrap process converges weakly
(unconditionally) to a Borel probability measure (proof of Theorem 3.7.1, p. 496, "Under
assumption (iii), the sequence `P_M(‖Ĝₙ‖*_𝓕 > mₙ)` converges in probability to zero for every
`mₙ → ∞`", in unconditional form): for every `η > 0` there is `M > 0` with
`P(√n ‖Ĝₙ‖_𝓖 > M √n) ≤ η` eventually, for a countable class `𝓖 ⊆ 𝓕` of measurable functions.
The limit need not be tight. -/
theorem exists_eventually_measure_lt_bootSupSum_le (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop, ((Measure.pi fun _ : Fin n => P).prod
      (unifLaw (id : (Fin n → Fin n) → _))) {p | ENNReal.ofReal (M * √(n : ℝ)) <
        bootSupSum 𝓖 p.1 p.2} ≤ η := by
  set F : ℕ → Set (LInf 𝓕) := fun M => {z | (M : ℝ) ≤ ‖z‖} with hFdef
  have hFc : ∀ M, IsClosed (F M) := fun M => isClosed_le continuous_const continuous_norm
  have hFν : Tendsto (fun M => ν (F M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := F)
      (fun M => (hFc M).measurableSet.nullMeasurableSet)
      (fun M M' hMM' z hz => (show (M : ℝ) ≤ ‖z‖ from le_trans (by exact_mod_cast hMM') hz))
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ M, F M) = ∅ := by
      ext z
      simp only [mem_iInter, hFdef, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt _
    rwa [hempty, measure_empty] at h
  obtain ⟨M, hM, hM1⟩ := ((hFν.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop 1)).exists
  have hlim := hw.limsup_measure_le_of_isClosed (hFc M)
  have h1 := eventually_lt_of_limsup_lt (hlim.trans_lt hM)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  refine ⟨M, hM0, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1] with n hn1 hn3
  set A := {p : (Fin n → 𝒳) × (Fin n → Fin n) | ENNReal.ofReal (M * √(n : ℝ)) <
    bootSupSum 𝓖 p.1 p.2}
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_bootSupSum h𝓖c h𝓖m n)
  set φ : (ℕ → 𝒳) × (Fin n → Fin n) → (Fin n → 𝒳) × (Fin n → Fin n) :=
    Prod.map (seqTake n) id
  have hseqm : Measurable (seqTake (𝒳 := 𝒳) n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hφ : Measurable φ := hseqm.prodMap measurable_id
  have hmap : ((canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _))).map φ =
      (Measure.pi fun _ : Fin n => P).prod (unifLaw (id : (Fin n → Fin n) → _)) := by
    have h := Measure.map_prod_map (canonLaw P) (unifLaw (id : (Fin n → Fin n) → _)) hseqm
      measurable_id
    rw [map_canonLaw_seqTake, Measure.map_id] at h
    exact h.symm
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn3)
  rw [← hmap, Measure.map_apply hφ hAm]
  refine le_trans (measure_mono fun p hp => ?_) hn1.le
  simp only [A, φ, mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id] at hp ⊢
  have hb := bootSupSum_le_ofReal_sqrt_mul_enorm h𝓖𝓕 hG (seqTake n p.1) p.2
  have hlt : ENNReal.ofReal (M * √(n : ℝ)) <
      ENNReal.ofReal (√(n : ℝ) * ‖bootProcLInf hG (seqTake n p.1) p.2‖) := by
    refine hp.trans_le (hb.trans_eq ?_)
    rw [ENNReal.ofReal_mul hs.le, ofReal_norm]
  rw [ENNReal.ofReal_lt_ofReal_iff'] at hlt
  show (M : ℝ) ≤ ‖bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2‖
  have := hlt.1
  rw [mul_comm] at this
  exact (lt_of_mul_lt_mul_left this hs.le).le

/-- **The envelope tail under statement (iii)** (van der Vaart and Wellner (2023), proof of
Theorem 3.7.1, p. 496: "`n P(F > 2mₙ√n) = O(1)`"): if the bootstrap process converges weakly
(unconditionally) to a Borel probability measure, then for a countable class `𝓖 ⊆ 𝓕` of
measurable functions there is `K > 0` with `n P(F > K √n) ≤ 1` for all large `n`, where
`F = envSup 𝓖`. Proof: by `measure_exists_two_mul_lt_envSup_le` (the Lévy-type inequality and
Problem 2.3.2 given the data) and the boundedness in probability of `‖Ĝₙ‖_𝓖`
(`exists_eventually_measure_lt_bootSupSum_le`), `P(maxₐ F(Xₐ) > K√n) ≤ 1/2` eventually, and
Problem 2.3.2 for the i.i.d. `F(Xₐ)` (`sum_measure_lt_le_two_mul`) gives the bound. The book
proves `n P(F > 2mₙ√n) → 0` for every `mₙ → ∞` (and writes `O(1)`); the fixed-`K` form here is
what the moment bound needs, and it implies the book's `O(1)`, and through
`exists_sq_mul_measure_lt_envSup_le` (`n P(F > 2mₙ√n) ≤ η/(4mₙ²)`) also `→ 0`. -/
theorem exists_eventually_nat_mul_measure_lt_envSup_le_one (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞) * P {z | ENNReal.ofReal (K * √(n : ℝ)) < envSup 𝓖 z} ≤ 1 := by
  set a : ℝ≥0∞ := 2⁻¹ / 2 with ha
  have ha0 : 0 < a := ENNReal.div_pos (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    ENNReal.ofNat_ne_top
  obtain ⟨M, hM0, hM⟩ := exists_eventually_measure_lt_bootSupSum_le h𝓖𝓕 h𝓖c h𝓖m hG hw
    (η := a / 16) (ENNReal.div_pos ha0.ne' ENNReal.ofNat_ne_top)
  -- `P(F > m) → 0`, since `F` is finite
  have hB : Tendsto (fun m : ℕ => P {z | (m : ℝ≥0∞) < envSup 𝓖 z}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := fun m : ℕ => {z | (m : ℝ≥0∞) <
      envSup 𝓖 z}) (fun m => (measurableSet_lt measurable_const
        (measurable_envSup h𝓖c h𝓖m)).nullMeasurableSet)
      (fun m m' hmm' z hz => (show (m : ℝ≥0∞) < envSup 𝓖 z from
        lt_of_le_of_lt (by exact_mod_cast hmm') hz)) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, {z | (m : ℝ≥0∞) < envSup 𝓖 z}) = ∅ := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      have hfin : envSup 𝓖 z ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (envSup_le_ofReal h𝓖𝓕 hG z)
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hfin
      exact ⟨m, hm.le⟩
    rwa [hempty, measure_empty] at h
  obtain ⟨m0, hm0⟩ := eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 hB) (a / 2) (ENNReal.div_pos ha0.ne' ENNReal.ofNat_ne_top))
  have hlarge : ∀ᶠ n : ℕ in atTop, (m0 : ℝ) ≤ 2 * M * √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈((m0 : ℝ) / (2 * M)) ^ 2⌉₊] with n hn
    have h2M : 0 < 2 * M := by positivity
    rw [← div_le_iff₀' h2M, Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  refine ⟨4 * M, by positivity, ?_⟩
  filter_upwards [hM, hlarge, eventually_ge_atTop 1] with n hn1 hn2 hn3
  have : NeZero n := ⟨by omega⟩
  set c : ℝ≥0∞ := 2 * ENNReal.ofReal (M * √(n : ℝ)) with hc
  have hc2 : c / 2 = ENNReal.ofReal (M * √(n : ℝ)) := by
    rw [hc, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  have h2c : 2 * c = ENNReal.ofReal (4 * M * √(n : ℝ)) := by
    rw [hc, ← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hcm : P {z | c < envSup 𝓖 z} ≤ a / 2 := by
    refine le_trans (measure_mono fun z hz => ?_) (hm0 m0 le_rfl)
    refine lt_of_le_of_lt ?_ (show c < envSup 𝓖 z from hz)
    rw [hc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn2
  have hmax := measure_exists_two_mul_lt_envSup_le P h𝓖c h𝓖m n c
  rw [hc2, h2c] at hmax
  have hhalf : (Measure.pi fun _ : Fin n => P)
      {x | ∃ i, ENNReal.ofReal (4 * M * √(n : ℝ)) < envSup 𝓖 (x i)} ≤ 2⁻¹ := by
    refine hmax.trans ?_
    calc 16 * ((Measure.pi fun _ : Fin n => P).prod (unifLaw (id : (Fin n → Fin n) → _)))
          {p | ENNReal.ofReal (M * √(n : ℝ)) < bootSupSum 𝓖 p.1 p.2} +
          2 * P {z | c < envSup 𝓖 z} ≤ 16 * (a / 16) + 2 * (a / 2) := by gcongr
      _ = a + a := by
          rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num),
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      _ = 2⁻¹ := by rw [ha, ENNReal.add_halves]
  -- Problem 2.3.2 for the i.i.d. variables `F(Xₐ)`
  set t := ENNReal.ofReal (4 * M * √(n : ℝ))
  set V : ℕ → (ℕ → 𝒳) → ℝ≥0∞ := fun i ω => envSup 𝓖 (ω i)
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (measurable_envSup h𝓖c h𝓖m).comp (measurable_pi_apply i)
  have hVind : iIndepFun V (canonLaw P) :=
    (iIndepFun_canonSample P).comp (fun _ => envSup 𝓖) fun _ => measurable_envSup h𝓖c h𝓖m
  have hseqm : Measurable (seqTake (𝒳 := 𝒳) n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hEm : MeasurableSet {x : Fin n → 𝒳 | ∃ i, t < envSup 𝓖 (x i)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      ((measurable_envSup h𝓖c h𝓖m).comp (measurable_pi_apply i))
  have hmaxeq : canonLaw P {ω | t < (Finset.range n).sup fun i => V i ω} =
      (Measure.pi fun _ : Fin n => P) {x | ∃ i, t < envSup 𝓖 (x i)} := by
    rw [← map_canonLaw_seqTake, Measure.map_apply hseqm hEm]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, Finset.lt_sup_iff, Finset.mem_range, mem_preimage, seqTake, V]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  have h2 : 2 * canonLaw P {ω | t < (Finset.range n).sup fun i => V i ω} ≤ 1 := by
    rw [hmaxeq]
    calc 2 * _ ≤ 2 * 2⁻¹ := by gcongr
      _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hsum := sum_measure_lt_le_two_mul hVm hVind (Finset.range n) t h2
  have hterm : ∀ i, canonLaw P {ω | t < V i ω} = P {z | t < envSup 𝓖 z} := fun i => by
    have h := Measure.map_apply (μ := canonLaw P) (measurable_canonSample i)
      (measurableSet_lt measurable_const (measurable_envSup h𝓖c h𝓖m) :
        MeasurableSet {z | t < envSup 𝓖 z})
    rw [map_canonSample] at h
    rw [h]
    rfl
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc (n : ℝ≥0∞) * P {z | t < envSup 𝓖 z}
      ≤ 2 * canonLaw P {ω | t < (Finset.range n).sup fun i => V i ω} := hsum
    _ ≤ 1 := h2

/-- **A weak second moment of the envelope under statement (iii)** (van der Vaart and Wellner
(2023), proof of Theorem 3.7.1, p. 496): if the bootstrap process converges weakly
(unconditionally) to a Borel probability measure, then for every countable class `𝓖 ⊆ 𝓕` of
measurable functions there are `0 < c < ∞` and `η < ∞` with `s² P(F > s) ≤ η` for all finite
`s ≥ c`, where `F = envSup 𝓖`. This is the consequence of
`exists_eventually_nat_mul_measure_lt_envSup_le_one` that the book uses ("Since the sums are
binomially distributed, it follows that `n P(F > 2mₙ√n) = O(1)`"). -/
theorem exists_sq_mul_measure_lt_envSup_le (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    ∃ c η : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ η ≠ ⊤ ∧
      ∀ s : ℝ≥0∞, c ≤ s → s ≠ ⊤ → s ^ 2 * P {z | s < envSup 𝓖 z} ≤ η := by
  obtain ⟨K, hK0, hK⟩ := exists_eventually_nat_mul_measure_lt_envSup_le_one h𝓖𝓕 h𝓖c h𝓖m hG hw
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hK.and (eventually_ge_atTop 1))
  have hn1' := (hn1 n1 le_rfl).2
  set c0 := ENNReal.ofReal (K * √(n1 : ℝ))
  have hpos : 0 < K * √(n1 : ℝ) := mul_pos hK0 (Real.sqrt_pos.2 (by exact_mod_cast hn1'))
  have hc0 : c0 ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have htail : ∀ s : ℝ≥0∞, c0 ≤ s → s ≠ ⊤ →
      s ^ 2 * P {z | s < envSup 𝓖 z} ≤ ENNReal.ofReal (2 * K ^ 2) := by
    intro s hs hst
    set r := s.toReal
    have hsr : s = ENNReal.ofReal r := (ENNReal.ofReal_toReal hst).symm
    have hr : K * √(n1 : ℝ) ≤ r := by
      rw [hsr] at hs
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hs
    have hr0 : 0 < r := hpos.trans_le hr
    set m := ⌊(r / K) ^ 2⌋₊
    have hrK : √(n1 : ℝ) ≤ r / K := by rw [le_div_iff₀ hK0, mul_comm]; exact hr
    have hm1 : n1 ≤ m := by
      refine Nat.le_floor ?_
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrK 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
    have hm0 : 1 ≤ m := hn1'.trans hm1
    have hmr : K * √(m : ℝ) ≤ r := by
      have h1 : √(m : ℝ) ≤ r / K := by
        rw [Real.sqrt_le_left (by positivity)]
        exact Nat.floor_le (by positivity)
      rw [le_div_iff₀ hK0] at h1
      linarith
    have hle : ENNReal.ofReal (K * √(m : ℝ)) ≤ s := by
      rw [hsr]; exact ENNReal.ofReal_le_ofReal hmr
    have hsub : {z | s < envSup 𝓖 z} ⊆ {z | ENNReal.ofReal (K * √(m : ℝ)) < envSup 𝓖 z} :=
      fun z hz => lt_of_le_of_lt hle hz
    have hP : (m : ℝ≥0∞) * P {z | s < envSup 𝓖 z} ≤ 1 :=
      le_trans (mul_le_mul' le_rfl (measure_mono hsub)) (hn1 m hm1).1
    have hm0' : (m : ℝ≥0∞) ≠ 0 := by simp; omega
    have hPm : P {z | s < envSup 𝓖 z} ≤ (m : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hP
    have hr2 : r ^ 2 ≤ 2 * K ^ 2 * m := by
      have hlt : (r / K) ^ 2 < m + 1 := Nat.lt_floor_add_one _
      have hmr' : (m : ℝ) + 1 ≤ 2 * m := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        linarith
      have : r ^ 2 = K ^ 2 * (r / K) ^ 2 := by field_simp
      rw [this]
      nlinarith [sq_nonneg K, pow_pos hK0 2]
    calc s ^ 2 * P {z | s < envSup 𝓖 z} ≤ ENNReal.ofReal (r ^ 2) * (m : ℝ≥0∞)⁻¹ := by
          rw [hsr, ← ENNReal.ofReal_pow hr0.le]
          gcongr
          rw [← hsr]; exact hPm
      _ ≤ ENNReal.ofReal (2 * K ^ 2 * m) * (m : ℝ≥0∞)⁻¹ := by
          gcongr
      _ = ENNReal.ofReal (2 * K ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc,
            ENNReal.mul_inv_cancel hm0' (ENNReal.natCast_ne_top m), mul_one]
  exact ⟨c0, _, hc0, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, htail⟩

/-- **The envelope is integrable under statement (iii)** (van der Vaart and Wellner (2023),
proof of Theorem 3.7.1, p. 496, the case `p = 1` of "`P*Fᵖ < ∞`, for every `p < 2`"): if the
bootstrap process converges weakly (unconditionally) to a Borel probability measure, then
`P F < ∞` for `F = envSup 𝓖` and every countable class `𝓖 ⊆ 𝓕` of measurable functions. From
the weak second moment (`exists_sq_mul_measure_lt_envSup_le`) through
`lintegral_indicator_le_of_tail` (the dyadic bound of Problem 2.3.3); every `p < 2` is
`lintegral_envSup_rpow_ne_top_of_weakConv_bootProcLInf`. -/
theorem lintegral_envSup_ne_top_of_weakConv_bootProcLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕) (h𝓖c : 𝓖.Countable)
    (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    ∫⁻ z, envSup 𝓖 z ∂P ≠ ⊤ := by
  obtain ⟨c0, η, hc0, hct, hηt, htail⟩ := exists_sq_mul_measure_lt_envSup_le h𝓖𝓕 h𝓖c h𝓖m hG hw
  have hind := lintegral_indicator_le_of_tail (μ := P) (measurable_envSup h𝓖c h𝓖m) hc0 hct htail
  have hle : ∫⁻ z, envSup 𝓖 z ∂P ≤ c0 + 4 * η * c0⁻¹ := by
    calc ∫⁻ z, envSup 𝓖 z ∂P ≤ ∫⁻ z, (c0 + {x | c0 < x}.indicator id (envSup 𝓖 z)) ∂P :=
          lintegral_mono fun z => le_add_indicator_id c0 _
      _ = c0 + ∫⁻ z, {x | c0 < x}.indicator id (envSup 𝓖 z) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by gcongr
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.add_ne_top.2 ⟨hct, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (by norm_num) hηt) (ENNReal.inv_ne_top.2 hc0)⟩

/-- **`P Fᵖ < ∞` for every `p < 2` under statement (iii)** (van der Vaart and Wellner (2023),
proof of Theorem 3.7.1, p. 496: "it is shown that `F` satisfies `P*Fᵖ < ∞`, for every `p < 2`,
under (iii) of the first theorem"): if the bootstrap process converges weakly (unconditionally)
to a Borel probability measure, then `∫ Fᵖ dP < ∞` for `F = envSup 𝓖`, every countable class
`𝓖 ⊆ 𝓕` of measurable functions and every `0 < p < 2`. The book's outer integral of the
envelope of `𝓕` is the integral of `F` for a pointwise measurable `𝓕` with countable dense
subclass `𝓖`. -/
theorem lintegral_envSup_rpow_ne_top_of_weakConv_bootProcLInf (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν)
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) : ∫⁻ z, envSup 𝓖 z ^ p ∂P ≠ ⊤ := by
  obtain ⟨c0, η, hc0, hct, hηt, htail⟩ := exists_sq_mul_measure_lt_envSup_le h𝓖𝓕 h𝓖c h𝓖m hG hw
  exact lintegral_rpow_ne_top_of_tail (measurable_envSup h𝓖c h𝓖m) hc0 hct hηt htail hp0 hp2

end Tail

/-! ### Glivenko–Cantelli in mean with an integrable envelope -/

section Mean

theorem ofReal_sum_le_sum_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- **Convergence in mean from convergence in probability and an `L₁`-small excess**: if
`Yᵢ → 0` in probability and for every `η > 0` there are a finite `K` and `Wᵢ` with
`Yᵢ ≤ K + Wᵢ` and `∫ Wᵢ ≤ η` for all `i`, then `∫ Yᵢ → 0` (from
`Y ≤ a + K 1{Y > a} + W`). This is the uniform integrability step used in place of the moment
bound `sup_n E(n^{-1/2}‖Ĝₙ‖)ᵖ < ∞` of the proof of Theorem 3.7.1 (p. 495). -/
theorem tendsto_lintegral_of_forall_le_add {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Y : ∀ i, Ω i → ℝ≥0∞} (hY : ∀ i, Measurable (Y i))
    (hp : ∀ e : ℝ, 0 < e → Tendsto (fun i => μ i {ω | ENNReal.ofReal e < Y i ω}) l (𝓝 0))
    (hdom : ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∃ W : ∀ i, Ω i → ℝ≥0∞,
      (∀ i ω, Y i ω ≤ K + W i ω) ∧ ∀ i, ∫⁻ ω, W i ω ∂μ i ≤ η) :
    Tendsto (fun i => ∫⁻ ω, Y i ω ∂μ i) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, -, hr0, hrη⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
  set a := ENNReal.ofReal (r / 3) with ha
  have ha0 : 0 < a := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨K, hKt, W, hYW, hW⟩ := hdom a ha0
  set K' := K + 1 with hK'
  have hK'0 : K' ≠ 0 := by rw [hK']; exact (zero_lt_one.trans_le le_add_self).ne'
  have hK't : K' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hKt, ENNReal.one_ne_top⟩
  have hpt : ∀ i ω, Y i ω ≤ (a + K' * {ω | a < Y i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) +
      W i ω := by
    intro i ω
    by_cases h1 : Y i ω ≤ a
    · exact le_add_right (le_add_right h1)
    · push Not at h1
      rw [indicator_of_mem (show ω ∈ {ω | a < Y i ω} from h1), mul_one]
      calc Y i ω ≤ K + W i ω := hYW i ω
        _ ≤ (a + K') + W i ω := by
            gcongr
            exact le_add_left (le_add_right le_rfl)
  have hev := (ENNReal.tendsto_nhds_zero.1 (hp (r / 3) (by positivity))) (a / K')
    (ENNReal.div_pos ha0.ne' hK't)
  filter_upwards [hev] with i hi
  have hAm : MeasurableSet {ω | a < Y i ω} := measurableSet_lt measurable_const (hY i)
  calc ∫⁻ ω, Y i ω ∂μ i
      ≤ ∫⁻ ω, ((a + K' * {ω | a < Y i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω) + W i ω) ∂μ i :=
        lintegral_mono (hpt i)
    _ = (a + K' * μ i {ω | a < Y i ω}) + ∫⁻ ω, W i ω ∂μ i := by
        have hf : Measurable fun ω =>
            a + K' * {ω | a < Y i ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω :=
          measurable_const.add ((measurable_const.indicator hAm).const_mul K')
        rw [lintegral_add_left hf,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul K' (measurable_const.indicator hAm), lintegral_indicator_const hAm,
          one_mul]
    _ ≤ (a + K' * (a / K')) + a := by gcongr; exact hW i
    _ = a + a + a := by rw [ENNReal.mul_div_cancel hK'0 hK't]
    _ = ENNReal.ofReal r := by
        rw [ha, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ η := hrη.le

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Statement (iii) of Theorem 3.7.1 gives the Glivenko–Cantelli property in mean, with an
integrable envelope** (proof of Theorem 3.7.1, pp. 495–496): if the bootstrap process converges
weakly (unconditionally) on the product to a Borel probability measure, then
`n⁻¹ E‖∑_{i ≤ n} (δ_{Xᵢ} − P)‖_𝓖 → 0` for every countable `𝓖 ⊆ 𝓕` of measurable integrable
functions with a measurable envelope `H ∈ L₁(P)`. The book assumes `P*Fᵖ < ∞` for some `p > 1`
here and uses the Hölder bound `E(n^{-1/2}‖Ĝₙ‖)ᵖ ≤ E(Mₙ₁ + 1)ᵖ P Fᵖ`; an integrable envelope
suffices, since `n^{-1/2}‖Ĝₙ‖ ≤ 2K + n⁻¹ ∑ᵢ (Mₙᵢ + 1)(H − K)⁺(Xᵢ)` with mean `2K + 2P(H − K)⁺`
(`tendsto_lintegral_of_forall_le_add`). Compare
`tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf` (envelope in `L₂(P)`). -/
theorem tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf_of_integrable
    (P : Measure 𝒳) [IsProbabilityMeasure P] {𝓕 𝓖 : Set (𝒳 → ℝ)} (h𝓖𝓕 : 𝓖 ⊆ 𝓕)
    (h𝓖c : 𝓖.Countable) (h𝓖m : ∀ g ∈ 𝓖, Measurable g) (h𝓖i : ∀ g ∈ 𝓖, Integrable g P)
    {H : 𝒳 → ℝ} (hHm : Measurable H) (hHi : Integrable H P) (hH : ∀ g ∈ 𝓖, ∀ z, |g z| ≤ H z)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    Tendsto (fun L : ℕ => ENNReal.ofReal (L : ℝ)⁻¹ *
      ∫⁻ y, centredSumSup P 𝓖 Finset.univ y ∂(Measure.pi fun _ : Fin L => P)) atTop
        (𝓝 0) := by
  set Y : ∀ n : ℕ, (Fin n → 𝒳) × (Fin n → Fin n) → ℝ≥0∞ := fun n p =>
    ENNReal.ofReal (n : ℝ)⁻¹ * bootSupSum 𝓖 p.1 p.2 with hYdef
  -- the excess over a level `K` is small in `L₁`
  set R : ℕ → 𝒳 → ℝ≥0∞ := fun K z => ENNReal.ofReal (H z - K) with hRdef
  have hRm : ∀ K, Measurable (R K) := fun K => (hHm.sub_const _).ennreal_ofReal
  have hRlim : Tendsto (fun K : ℕ => ∫⁻ z, R K z ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := P) (F := R) (f := fun _ => 0)
      (fun z => ENNReal.ofReal (H z)) hRm
      (fun K => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal
        (by have := K.cast_nonneg (α := ℝ); linarith))
      hHi.lintegral_lt_top.ne
      (Eventually.of_forall fun z => (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' (by
        filter_upwards [eventually_ge_atTop ⌈H z⌉₊] with K hK
        refine (ENNReal.ofReal_of_nonpos ?_).symm
        have := (Nat.le_ceil (H z)).trans (Nat.cast_le.2 hK)
        linarith))
    simpa using h
  have hdom : ∀ η : ℝ≥0∞, 0 < η → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∃ W : ∀ n : ℕ, (Fin n → 𝒳) × (Fin n → Fin n) → ℝ≥0∞,
      (∀ n p, Y n p ≤ K + W n p) ∧ ∀ n, ∫⁻ p, W n p ∂((Measure.pi fun _ : Fin n => P).prod
        (unifLaw (id : (Fin n → Fin n) → _))) ≤ η := by
    intro η hη
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((ENNReal.tendsto_nhds_zero.1 hRlim) (η / 2) (ENNReal.half_pos hη.ne'))
    have hRK := hK K le_rfl
    refine ⟨ENNReal.ofReal (2 * K), ENNReal.ofReal_ne_top,
      fun n p => ENNReal.ofReal (n : ℝ)⁻¹ * (∑ j, R K (p.1 (p.2 j)) + ∑ i, R K (p.1 i)),
      fun n p => ?_, fun n => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hYdef]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hsplit : ∀ z, ENNReal.ofReal (H z) ≤ ENNReal.ofReal K + R K z := fun z => by
        rw [hRdef]
        calc ENNReal.ofReal (H z) = ENNReal.ofReal (K + (H z - K)) := by ring_nf
          _ ≤ _ := ENNReal.ofReal_add_le
      have hb : bootSupSum 𝓖 p.1 p.2 ≤ (n : ℝ≥0∞) * ENNReal.ofReal K + ∑ j, R K (p.1 (p.2 j)) +
          ((n : ℝ≥0∞) * ENNReal.ofReal K + ∑ i, R K (p.1 i)) := by
        refine (bootSupSum_le hH p.1 p.2).trans (ENNReal.ofReal_add_le.trans
          (add_le_add ((ofReal_sum_le_sum_ofReal _ _).trans ?_)
            ((ofReal_sum_le_sum_ofReal _ _).trans ?_)))
        · refine (Finset.sum_le_sum fun j _ => hsplit _).trans_eq ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        · refine (Finset.sum_le_sum fun i _ => hsplit _).trans_eq ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      have hcn : ENNReal.ofReal (n : ℝ)⁻¹ * (n : ℝ≥0∞) = 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le),
          inv_mul_cancel₀ hn0.ne', ENNReal.ofReal_one]
      calc Y n p ≤ ENNReal.ofReal (n : ℝ)⁻¹ * ((n : ℝ≥0∞) * ENNReal.ofReal K +
            ∑ j, R K (p.1 (p.2 j)) + ((n : ℝ≥0∞) * ENNReal.ofReal K + ∑ i, R K (p.1 i))) := by
            exact mul_le_mul' le_rfl hb
        _ = ENNReal.ofReal (n : ℝ)⁻¹ * (n : ℝ≥0∞) * (2 * ENNReal.ofReal K) +
            ENNReal.ofReal (n : ℝ)⁻¹ * (∑ j, R K (p.1 (p.2 j)) + ∑ i, R K (p.1 i)) := by ring
        _ = ENNReal.ofReal (2 * K) +
            ENNReal.ofReal (n : ℝ)⁻¹ * (∑ j, R K (p.1 (p.2 j)) + ∑ i, R K (p.1 i)) := by
            rw [hcn, one_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    · set Pn := Measure.pi fun _ : Fin n => P
      set U := unifLaw (id : (Fin n → Fin n) → _)
      set m := ∫⁻ z, R K z ∂P
      have hev : ∀ k : Fin n, ∫⁻ x, R K (x k) ∂Pn = m := fun k =>
        (measurePreserving_eval (fun _ : Fin n => P) k).lintegral_comp (hRm K)
      have hmj : ∀ j, Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => R K (p.1 (p.2 j)) :=
        fun j => measurable_from_prod_countable_left fun I => (hRm K).comp (measurable_pi_apply _)
      have hmi : ∀ i, Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => R K (p.1 i) :=
        fun i => (hRm K).comp ((measurable_pi_apply i).comp measurable_fst)
      have hj : ∀ j, ∫⁻ p, R K (p.1 (p.2 j)) ∂(Pn.prod U) = m := fun j => by
        rw [lintegral_prod_symm _ (hmj j).aemeasurable]
        simp only [hev, lintegral_const, measure_univ, mul_one]
      have hi : ∀ i, ∫⁻ p, R K (p.1 i) ∂(Pn.prod U) = m := fun i => by
        rw [lintegral_prod_symm _ (hmi i).aemeasurable]
        simp only [hev, lintegral_const, measure_univ, mul_one]
      have hs1 : Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => ∑ j, R K (p.1 (p.2 j)) :=
        Finset.measurable_sum _ fun j _ => hmj j
      have hs2 : Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) => ∑ i, R K (p.1 i) :=
        Finset.measurable_sum _ fun i _ => hmi i
      show ∫⁻ p, ENNReal.ofReal (n : ℝ)⁻¹ * (∑ j, R K (p.1 (p.2 j)) + ∑ i, R K (p.1 i))
        ∂(Pn.prod U) ≤ η
      have hs12 : Measurable fun p : (Fin n → 𝒳) × (Fin n → Fin n) =>
          ∑ j, R K (p.1 (p.2 j)) + ∑ i, R K (p.1 i) := hs1.add hs2
      rw [lintegral_const_mul _ hs12, lintegral_add_left hs1,
        lintegral_finsetSum _ fun j _ => hmj j, lintegral_finsetSum _ fun i _ => hmi i]
      simp only [hj, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hcn : ENNReal.ofReal (n : ℝ)⁻¹ * (n : ℝ≥0∞) = 1 := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le),
          inv_mul_cancel₀ hn0.ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal (n : ℝ)⁻¹ * ((n : ℝ≥0∞) * m + (n : ℝ≥0∞) * m)
          = ENNReal.ofReal (n : ℝ)⁻¹ * (n : ℝ≥0∞) * (2 * m) := by ring
        _ = 2 * m := by rw [hcn, one_mul]
        _ ≤ 2 * (η / 2) := by gcongr
        _ = η := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hY : Tendsto (fun n => ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
      (unifLaw (id : (Fin n → Fin n) → _)))) atTop (𝓝 0) :=
    tendsto_lintegral_of_forall_le_add
      (fun n => (measurable_bootSupSum h𝓖c h𝓖m n).const_mul _)
      (fun e he => tendsto_measure_lt_ofReal_inv_mul_bootSupSum P h𝓖𝓕 h𝓖c h𝓖m hG hw he) hdom
  -- the comparison gives `E ‖ℙₙ − P‖_𝓖 → 0`
  set D : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (n : ℝ)⁻¹ *
    ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P) with hDdef
  have hDle : ∀ n, 2 ≤ n → D n ≤ ENNReal.ofReal (Real.exp 2) *
      ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
        (unifLaw (id : (Fin n → Fin n) → _))) := by
    intro n hn
    have hK := ofReal_one_sub_inv_pow_mul_lintegral_le P h𝓖c h𝓖m h𝓖i n
    have hprod : ∫⁻ p, Y n p ∂((Measure.pi fun _ : Fin n => P).prod
        (unifLaw (id : (Fin n → Fin n) → _))) = ENNReal.ofReal (n : ℝ)⁻¹ *
        ∫⁻ x, ∫⁻ I, bootSupSum 𝓖 x I ∂(unifLaw (id : (Fin n → Fin n) → _))
          ∂(Measure.pi fun _ : Fin n => P) := by
      rw [lintegral_const_mul _ (measurable_bootSupSum h𝓖c h𝓖m n),
        lintegral_prod _ (measurable_bootSupSum h𝓖c h𝓖m n).aemeasurable]
    have hq := ENNReal.ofReal_le_ofReal (exp_neg_two_le_one_sub_inv_pow hn)
    have he : ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-2)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp
    calc D n = ENNReal.ofReal (Real.exp 2) * ENNReal.ofReal (Real.exp (-2)) * D n := by
          rw [he, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) * D n) := by
          rw [mul_assoc]
          gcongr
      _ = ENNReal.ofReal (Real.exp 2) * (ENNReal.ofReal (n : ℝ)⁻¹ *
            (ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) * ∫⁻ x, ⨆ g ∈ 𝓖,
              ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P))) := by
          rw [hDdef]
          ring
      _ ≤ _ := by
          rw [hprod]
          gcongr
          exact hK
  have hD : Tendsto D atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul hY (Or.inr (ENNReal.ofReal_ne_top
      (r := Real.exp 2)))
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hDle n hn
  exact hD

end Mean

/-! ### Theorem 3.7.1 (iii) under a finite envelope -/

section FiniteEnvelope

attribute [local instance] isProbabilityMeasure_unifLaw_indexMap

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Statement (iii) gives an integrable envelope** (van der Vaart and Wellner (2023), proof of
Theorem 3.7.1, p. 496, last paragraph, with `p = 1`): if `𝓕` is pointwise measurable
(Example 2.3.4, p. 174) with a finite envelope `G` (no measurability or integrability of `G`)
and the Efron bootstrap process converges weakly (unconditionally) on the product of
`(𝒳^∞, P^∞)` and the uniform law of the resampling indices to a Borel probability measure,
then `𝓕` has a measurable envelope `H ∈ L₁(P)`, `H ≤ |G|`: the envelope
`H = sup_{g ∈ 𝓖} |g|` of a countable pointwise dense subclass
(`lintegral_envSup_ne_top_of_weakConv_bootProcLInf`). -/
theorem exists_integrable_envelope_of_weakConv_bootProcLInf (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    ∃ H : 𝒳 → ℝ, Measurable H ∧ Integrable H P ∧ (∀ z, H z ≤ |G z|) ∧
      ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z := by
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have hfin : ∀ z, envSup 𝓖 z ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (envSup_le_ofReal h𝓖𝓕 hG z)
  refine ⟨fun z => (envSup 𝓖 z).toReal, (measurable_envSup h𝓖c h𝓖m).ennreal_toReal,
    integrable_toReal_of_lintegral_ne_top (measurable_envSup h𝓖c h𝓖m).aemeasurable
      (lintegral_envSup_ne_top_of_weakConv_bootProcLInf h𝓖𝓕 h𝓖c h𝓖m hG hw), fun z => ?_,
    fun f hf z => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (envSup_le_ofReal h𝓖𝓕 hG z)).trans
      (by rw [ENNReal.toReal_ofReal']; exact max_le (le_abs_self _) (abs_nonneg _))
  · have hg : ∀ g ∈ 𝓖, |g z| ≤ (envSup 𝓖 z).toReal := fun g hg => by
      rw [← Real.norm_eq_abs, ← toReal_enorm]
      exact ENNReal.toReal_mono (hfin z)
        (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓖) => ‖g z‖ₑ) g hg le_rfl)
    obtain ⟨g, hg𝓖, hgf⟩ := happrox f hf
    exact le_of_tendsto (hgf z).abs (Eventually.of_forall fun m => hg _ (hg𝓖 m))

/-- **Theorem 3.7.1, statement (iii) implies the Glivenko–Cantelli property, under the book's
finite envelope** (van der Vaart and Wellner (2023), proof of Theorem 3.7.1, (iii) ⇒ (i),
pp. 495–496): if the Efron bootstrap process `Ĝₙ` converges weakly in `ℓ^∞(𝓕)`
(unconditionally, on the product of `(𝒳^∞, P^∞)` and the uniform law of the resampling indices)
to a Borel probability measure, then the pointwise measurable class `𝓕` is
`P`-Glivenko–Cantelli. The envelope `G` is only assumed finite, as in the book; no moment
condition is assumed.

Proof, as in the book: the Lévy-type inequality for the bootstrap values and Problem 2.3.2
give an integrable envelope (`exists_integrable_envelope_of_weakConv_bootProcLInf`; the book:
`P*Fᵖ < ∞` for every `p < 2`); `n^{-1/2}‖Ĝₙ‖_𝓕 → 0` in probability and in mean
(`tendsto_lintegral_of_forall_le_add`, an `L₁` uniform integrability argument in place of the
book's Hölder bound, which needs `p > 1`); the comparison `(1 − 1/n)ⁿ E‖𝔾ₙ‖ ≤ E‖Ĝₙ‖`
gives the Glivenko–Cantelli property in mean
(`tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf_of_integrable`); Lemma 2.4.6
upgrades it to almost sure convergence.

Deviations from the book: pointwise measurability (Example 2.3.4, p. 174) in place of
measurable members; the limit need not be tight. This removes the envelope `G ∈ L₂(P)` of
`isGlivenkoCantelli_of_weakConv_bootProcLInf`. -/
theorem isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    IsGlivenkoCantelli P 𝓕 := by
  obtain ⟨H, hHm, hHi, -, hH⟩ := exists_integrable_envelope_of_weakConv_bootProcLInf hpm hG hw
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have hFi : ∀ f ∈ 𝓕, Integrable f P := fun f hf =>
    hHi.mono' (hFm f hf).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hH f hf z)
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg => hFi g (h𝓖𝓕 hg)
  -- `E ‖ℙₙ − P‖_𝓖 → 0`
  set D : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (n : ℝ)⁻¹ *
    ∫⁻ x, ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ ∂(Measure.pi fun _ : Fin n => P) with hDdef
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf_of_integrable P h𝓖𝓕 h𝓖c h𝓖m h𝓖i
      hHm hHi (fun g hg => hH g (h𝓖𝓕 hg)) hG hw
  -- the weak Glivenko-Cantelli property
  have hsup : ∀ n, 0 < n → ∀ ω : ℕ → 𝒳, canonEmpiricalSup P 𝓖 n ω = ENNReal.ofReal (n : ℝ)⁻¹ *
      ⨆ g ∈ 𝓖, ‖∑ i : Fin n, (g (seqTake n ω i) - ∫ z, g z ∂P)‖ₑ := by
    intro n hn ω
    simp only [canonEmpiricalSup, ofReal_abs_empDev_eq P hn, ENNReal.mul_iSup]
    refine iSup_congr fun g => iSup_congr fun _ => ?_
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    rfl
  have hint : ∀ n, 0 < n → ∫⁻ ω, canonEmpiricalSup P 𝓖 n ω ∂canonLaw P = D n := by
    intro n hn
    have hΦ : Measurable fun x : Fin n → 𝒳 => ⨆ g ∈ 𝓖, ‖∑ i, (g (x i) - ∫ z, g z ∂P)‖ₑ :=
      Measurable.biSup _ h𝓖c fun g hg => (Finset.measurable_sum _ fun i _ =>
        ((h𝓖m g hg).comp (measurable_pi_apply i)).sub_const _).eNorm
    have hseqm : Measurable (seqTake (𝒳 := 𝒳) n) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    simp only [hsup n hn]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hm := lintegral_map hΦ hseqm (μ := canonLaw P)
    rw [map_canonLaw_seqTake] at hm
    rw [hDdef]
    exact congrArg _ hm.symm
  have hW : IsWeakGlivenkoCantelli P 𝓕 := by
    refine ⟨hFi, fun x hx => ?_⟩
    have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
    have hlim := ENNReal.Tendsto.div_const hD (Or.inr hx0)
    rw [ENNReal.zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have heq := congrFun (congrFun (canonEmpiricalSup_eq_of_pointwise P h𝓖𝓕 h𝓖m happrox hHi
      hH) n)
    calc canonLaw P {ω | ∃ f ∈ 𝓕, x < |empDev P canonSample n f ω|}
        ≤ canonLaw P {ω | ENNReal.ofReal x ≤ canonEmpiricalSup P 𝓖 n ω} := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨f, hf, hlt⟩ := hω
          show ENNReal.ofReal x ≤ canonEmpiricalSup P 𝓖 n ω
          rw [← heq ω]
          exact (ENNReal.ofReal_le_ofReal hlt.le).trans
            (le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
              ENNReal.ofReal |empDev P canonSample n f ω|) f hf le_rfl)
      _ ≤ (∫⁻ ω, canonEmpiricalSup P 𝓖 n ω ∂canonLaw P) / ENNReal.ofReal x :=
          meas_ge_le_lintegral_div (measurable_canonEmpiricalSup P h𝓖c h𝓖m n).aemeasurable
            hx0 ENNReal.ofReal_ne_top
      _ = D n / ENNReal.ofReal x := by rw [hint n hn]
  exact hW.isGlivenkoCantelli h𝓖𝓕 h𝓖c h𝓖m happrox hHi hH

/-- **Theorem 3.7.1, (iii) ⇒ the Glivenko–Cantelli property, under a finite envelope**
(van der Vaart and Wellner (2023), proof of Theorem 3.7.1, pp. 495–496): if the Efron bootstrap
process satisfies (iii), `sup_{h ∈ BL₁} |E_M h(Ĝₙ) − ∫ h dν| →P* 0` with `Ĝₙ` asymptotically
measurable jointly in the data and the resampling indices (`ProdCondWeakConvOuterProb`), then
the pointwise measurable class `𝓕` with a finite envelope is `P`-Glivenko–Cantelli. Through
`ProdCondWeakConvOuterProb.weakConv_prod` this is
`isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope`, whose docstring gives the proof and
the deviations (pointwise measurability; the limit need not be tight). -/
theorem isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope
    (hpm : IsPointwiseMeasurable 𝓕) {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    {ν : Measure (LInf 𝓕)} [IsProbabilityMeasure ν]
    (h : ProdCondWeakConvOuterProb (canonLaw P) (fun n => unifLaw (id : (Fin n → Fin n) → _))
      (fun n ω I => bootProcLInf hG (fun i : Fin n => canonSample i ω) I) atTop ν) :
    IsGlivenkoCantelli P 𝓕 :=
  isGlivenkoCantelli_of_weakConv_bootProcLInf_of_envelope hpm hG
    (h.weakConv_prod fun n ω => aemeasurable_bootProcLInf (X := canonSample) hG n ω)

/-- **Statement (iii) gives the unconditional weak convergence of the Poissonized process,
under a finite envelope** (van der Vaart and Wellner (2023), proof of Theorem 3.7.1, (iii) ⇒ (i),
pp. 494–496, up to the final appeal to Theorem 2.9.2): if the pointwise measurable class `𝓕`
has a finite envelope `G` and the Efron bootstrap process converges weakly (unconditionally) to
a Borel probability measure `ν`, then `𝓕` has a measurable envelope `H ∈ L₁(P)` and the Poisson
multiplier process `Ŷₙ = n^{-1/2} ∑ᵢ ξᵢ (δ_{Xᵢ} − P)` (`ξᵢ` i.i.d. `Po(1) − 1`) converges weakly
to `ν` on `(𝒳^∞ × ℝⁿ, P^∞ × Qⁿ)`. Proof: the integrable envelope and the Glivenko–Cantelli
property in mean from statement (iii) (this file), and the coupling of `Ĝₙ` with `Ŷₙ`
(`weakConv_poissonMultProc_iff_weakConv_bootProcLInf`), which needs only these two facts.

With the converse of the unconditional multiplier central limit theorem (Theorem 2.9.2, p. 269)
under an integrable envelope (`isDonskerL2_of_weakConv_multProcCentredLInf_of_integrable`) this
gives (iii) ⇒ (i) under the book's finite envelope, for a tight limit
(`isDonskerL2_of_weakConv_bootProcLInf_of_envelope`). -/
theorem exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf (hpm : IsPointwiseMeasurable 𝓕)
    {G : 𝒳 → ℝ} (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {ν : Measure (LInf 𝓕)}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → Fin n))
      (fun n => (canonLaw P).prod (unifLaw (id : (Fin n → Fin n) → _)))
      (fun n p => bootProcLInf hG (fun i : Fin n => canonSample i p.1) p.2) atTop ν) :
    ∃ (H : 𝒳 → ℝ) (hHi : Integrable H P) (hH : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ H z),
      WeakConv (Ω := fun n => (ℕ → 𝒳) × (Fin n → ℝ))
        (fun n => (canonLaw P).prod (Measure.pi fun _ : Fin n => poissonMultLaw))
        (fun n p => multProcCentredLInf P hHi hH (fun i : Fin n => (p.2 i, canonSample i p.1)))
        atTop ν := by
  obtain ⟨H, hHm, hHi, -, hH⟩ := exists_integrable_envelope_of_weakConv_bootProcLInf hpm hG hw
  obtain ⟨hFm, 𝓖, h𝓖𝓕, h𝓖c, happrox⟩ := hpm
  have h𝓖m : ∀ g ∈ 𝓖, Measurable g := fun g hg => hFm g (h𝓖𝓕 hg)
  have h𝓖i : ∀ g ∈ 𝓖, Integrable g P := fun g hg =>
    hHi.mono' (h𝓖m g hg).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hH g (h𝓖𝓕 hg) z)
  have hmean := tendsto_lintegral_centredSumSup_of_weakConv_bootProcLInf_of_integrable P h𝓖𝓕
    h𝓖c h𝓖m h𝓖i hHm hHi (fun g hg => hH g (h𝓖𝓕 hg)) hG hw
  exact ⟨H, hHi, hH, (weakConv_poissonMultProc_iff_weakConv_bootProcLInf h𝓖𝓕 h𝓖c h𝓖m happrox
    hHi hH hG hmean).2 hw⟩

end FiniteEnvelope

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity of the finite-envelope theorems**
(`isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope`; the same
hypotheses feed `exists_weakConv_poissonMultProc_of_weakConv_bootProcLInf`): for every law
`P` on `ℝ`, the rational half-line indicators with the envelope `1` satisfy statement (iii) of
Theorem 3.7.1 (`exists_prodCondWeakConvOuterProb_ratHalfLine`), so the hypotheses hold, and the
class is `P`-Glivenko–Cantelli. This conclusion is known for this class by other means. A
class none of whose envelopes is in `L₂(P)` that satisfies (iii) is the spike class of
`tfae_isDonsker_poissonMultProcOf_bootProcLInf_spikeClass`. -/
theorem isGlivenkoCantelli_ratHalfLineClass_of_bootstrap (P : Measure ℝ)
    [IsProbabilityMeasure P] : IsGlivenkoCantelli P ratHalfLineClass := by
  obtain ⟨hpm, -⟩ := isPointwiseMeasurable_ratHalfLineClass_and_isDonsker P
  obtain ⟨ν, hν, -, -, h⟩ := exists_prodCondWeakConvOuterProb_ratHalfLine P
  exact isGlivenkoCantelli_of_prodCondWeakConvOuterProb_bootProcLInf_of_envelope hpm
    ratHalfLineClass_le_one h

end Examples

end EmpiricalProcess
