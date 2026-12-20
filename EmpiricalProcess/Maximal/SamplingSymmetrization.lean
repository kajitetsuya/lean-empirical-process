/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.SamplingWithoutReplacementChaining
import EmpiricalProcess.Symmetrization.Desymmetrization

/-!
# Symmetrization by sampling without replacement

van der Vaart and Wellner (2023), §2.14.6.1, **Lemma 2.14.41** (printed p. 351): the tail of
`‖ℙₙ − P‖_F` is bounded by the tail of `‖ℙ̃_{n,N} − ℙ_N‖_F`, the deviation of the mean of a
sample of size `n` drawn without replacement from an i.i.d. sample `X₁, …, X_N` from its mean.

## Setting

For a population `z : Fin N → 𝒳`, a permutation `σ` and an injection `ι : Fin n ↪ Fin N` (the
sample positions), `ℙ̃_{n,N} f − ℙ_N f` is `permSampleMean (f ∘ z) ι σ − popMean (f ∘ z)`. The
joint law of `X = (X₁, …, X_N) ∼ P^N` and a uniform permutation is described by integrating the
proportion of permutations over `P^N`.

## Main results

* `one_sub_mul_measure_le_prod`: the ghost-sample step: for a countable class with
  `Var f ≤ σ²`, `(1 − σ²/(n'(1 − a)²τ²)) Pⁿ(∃f, |ℙₙ f − P f| > τ)` is at most
  `(Pⁿ ⊗ P^{n'})(∃f, |ℙₙ f − ℙ'_{n'} f| > aτ)`.
* `measure_perm_eq_lintegral_card`: averaging over permutations: for `N = n + n'`, the
  probability that the first `n` coordinates deviate is the integral of the proportion of
  permutations for which the sampled coordinates deviate.
* `one_sub_mul_measure_le_lintegral_card`: **Lemma 2.14.41** (Devroye's inequality), in the
  multiplied form `(1 − σ²/((1 − a)²τ²n')) P(‖ℙₙ − P‖_F > τ) ≤ P(‖ℙ̃_{n,N} − ℙ_N‖_F > τ a n'/N)`.

## Deviations from the book

* The book cites Lemma 2.14.41 to Devroye (1982) and Shorack and Wellner (1986, pp. 829–830)
  without proof. It is proved here, for countable classes of measurable functions (the events
  are then measurable; the reduction of pointwise separable classes is made where the lemma is
  used), with the classical Chebyshev ghost-sample argument and the exchangeability of `P^N`.
* The book's factor `[1 − σ²/((1 − a)²t²n')]^{−1}` is written as a multiplier on the left side,
  which avoids division when the bracket is not positive. `n, n' ≥ 1`, `τ > 0`, and `a < 1`
  suffices (the book: `0 < a < 1`).
-/

namespace EmpiricalProcess.SamplingWithoutReplacement

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P]

/-! ### The ghost-sample step -/

theorem measurable_sum_comp {ι' : Type*} [Fintype ι'] {Ω : Type*} [MeasurableSpace Ω]
    {f : 𝒳 → ℝ} (hf : Measurable f) {v : Ω → ι' → 𝒳} (hv : Measurable v) :
    Measurable fun ω => ∑ k, f (v ω k) :=
  Finset.measurable_sum _ fun k _ => hf.comp ((measurable_pi_apply k).comp hv)

/-- The ghost-sample step of **Lemma 2.14.41**: for a countable class `F` of measurable functions
in `L₂(P)` with `Var f ≤ σ²`, `n, n' ≥ 1`, `τ > 0` and `0 < a < 1`,
`(1 − σ²/(n'(1 − a)²τ²)) Pⁿ(∃ f ∈ F, |ℙₙ f − P f| > τ)` is at most
`(Pⁿ ⊗ P^{n'})(∃ f ∈ F, |ℙₙ f − ℙ'_{n'} f| > aτ)`, with `ℙ'_{n'}` the empirical measure of an
independent sample of size `n'`. -/
theorem one_sub_mul_measure_le_prod {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hFL : ∀ f ∈ F, MemLp f 2 P) {σ2 : ℝ}
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) {n n' : ℕ} (hn' : 0 < n') {τ a : ℝ} (hτ : 0 < τ)
    (ha1 : a < 1) :
    (1 - ENNReal.ofReal (σ2 / (n' * (1 - a) ^ 2 * τ ^ 2))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n' => P))
        {p | ∃ f ∈ F, a * τ < |(∑ k, f (p.1 k)) / n - (∑ k, f (p.2 k)) / n'|} := by
  set Pn := Measure.pi fun _ : Fin n => P
  set Pn' := Measure.pi fun _ : Fin n' => P
  set A := {x : Fin n → 𝒳 | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} with hA
  set B := {p : (Fin n → 𝒳) × (Fin n' → 𝒳) |
    ∃ f ∈ F, a * τ < |(∑ k, f (p.1 k)) / n - (∑ k, f (p.2 k)) / n'|} with hB
  have hAm : MeasurableSet A := by
    have : A = ⋃ f ∈ F, {x : Fin n → 𝒳 | τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} := by
      ext x; simp [hA]
    rw [this]
    refine MeasurableSet.biUnion hF fun f hf => measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (((measurable_sum_comp (hFm f hf) measurable_id).div_const _).sub_const _)
  have hBm : MeasurableSet B := by
    have : B = ⋃ f ∈ F, {p : (Fin n → 𝒳) × (Fin n' → 𝒳) |
        a * τ < |(∑ k, f (p.1 k)) / n - (∑ k, f (p.2 k)) / n'|} := by
      ext x; simp [hB]
    rw [this]
    refine MeasurableSet.biUnion hF fun f hf => measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (((measurable_sum_comp (hFm f hf) measurable_fst).div_const _).sub
        ((measurable_sum_comp (hFm f hf) measurable_snd).div_const _))
  set c := ENNReal.ofReal (σ2 / (n' * (1 - a) ^ 2 * τ ^ 2))
  have hpt : ∀ x, (1 - c) * A.indicator 1 x ≤ Pn' (Prod.mk x ⁻¹' B) := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      obtain ⟨f, hf, hlt⟩ := hx
      have h1a : 0 < 1 - a := sub_pos.2 ha1
      have hcheb := one_sub_le_measure_two_mul_lt P (hFL f hf) hn'
        (t := 2 * ((1 - a) * τ)) (by positivity)
      have hc : ENNReal.ofReal (4 * variance f P / (n' * (2 * ((1 - a) * τ)) ^ 2)) ≤ c := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hn'' : (0 : ℝ) < n' := by exact_mod_cast hn'
        rw [show 4 * variance f P / (n' * (2 * ((1 - a) * τ)) ^ 2) =
          variance f P / (n' * (1 - a) ^ 2 * τ ^ 2) by field_simp; ring]
        exact div_le_div_of_nonneg_right (hvar f hf) (by positivity)
      refine le_trans (tsub_le_tsub_left hc 1) (hcheb.trans (measure_mono ?_))
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      simp only [Set.mem_preimage, hB, Set.mem_ofPred_eq]
      refine ⟨f, hf, ?_⟩
      have hn'' : (n' : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
      have hy' : |(∑ k, f (y k)) / n' - ∫ z, f z ∂P| < (1 - a) * τ := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
        have e : (n' : ℝ)⁻¹ * ∑ i, (f (y i) - ∫ z, f z ∂P) =
            (∑ k, f (y k)) / n' - ∫ z, f z ∂P := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
        rw [e] at hy
        linarith
      have := abs_sub_abs_le_abs_sub ((∑ k, f (x k)) / n - ∫ z, f z ∂P)
        ((∑ k, f (y k)) / n' - ∫ z, f z ∂P)
      have e2 : (∑ k, f (x k)) / n - ∫ z, f z ∂P - ((∑ k, f (y k)) / n' - ∫ z, f z ∂P) =
          (∑ k, f (x k)) / n - (∑ k, f (y k)) / n' := by ring
      rw [e2] at this
      nlinarith
    · rw [Set.indicator_of_notMem hx, mul_zero]; exact zero_le
  calc (1 - c) * Pn A = ∫⁻ x, (1 - c) * A.indicator 1 x ∂Pn := by
        rw [lintegral_const_mul' _ _ (by
          exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), lintegral_indicator_one hAm]
    _ ≤ ∫⁻ x, Pn' (Prod.mk x ⁻¹' B) ∂Pn := lintegral_mono hpt
    _ = (Pn.prod Pn') B := (Measure.prod_apply hBm).symm

/-! ### Pooling and averaging over permutations -/

section Pool

variable {n n' N : ℕ} (h : n + n' = N)

/-- The positions of the two samples in the pooled sample of size `N = n + n'`. -/
def poolEquiv : Fin n ⊕ Fin n' ≃ Fin N := finSumFinEquiv.trans (finCongr h)

/-- The first `n` positions of the pooled sample. -/
def firstEmb : Fin n ↪ Fin N :=
  ⟨fun k => poolEquiv h (.inl k), fun _ _ e => Sum.inl_injective ((poolEquiv h).injective e)⟩

theorem firstEmb_apply (k : Fin n) : firstEmb h k = poolEquiv h (.inl k) := rfl

/-- Pooling two samples: `(x, y) ↦ z` with `z` equal to `x` on the first `n` positions and to `y`
on the last `n'`. -/
def poolMap : (Fin n → 𝒳) × (Fin n' → 𝒳) ≃ᵐ (Fin N → 𝒳) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin n' => 𝒳).symm.trans
    (MeasurableEquiv.arrowCongr' (poolEquiv h) (MeasurableEquiv.refl 𝒳))

theorem poolMap_apply_inl (x : Fin n → 𝒳) (y : Fin n' → 𝒳) (k : Fin n) :
    poolMap h (x, y) (poolEquiv h (.inl k)) = x k := by
  simp [poolMap, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  rfl

theorem poolMap_apply_inr (x : Fin n → 𝒳) (y : Fin n' → 𝒳) (k : Fin n') :
    poolMap h (x, y) (poolEquiv h (.inr k)) = y k := by
  simp [poolMap, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
  rfl

theorem measurePreserving_poolMap :
    MeasurePreserving (poolMap (𝒳 := 𝒳) h)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n' => P))
      (Measure.pi fun _ : Fin N => P) :=
  (measurePreserving_arrowCongr' (fun _ => P) (fun _ => P) (poolEquiv h)
    (MeasurableEquiv.refl 𝒳) fun _ => MeasurePreserving.id P).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n' => P))

theorem sum_pool (c : Fin N → ℝ) :
    ∑ i, c i = ∑ k : Fin n, c (poolEquiv h (.inl k)) + ∑ k : Fin n', c (poolEquiv h (.inr k)) := by
  rw [← Equiv.sum_comp (poolEquiv h), Fintype.sum_sum_type]

/-- The pooled identity `ℙₙ f − ℙ_N f = (n'/N)(ℙₙ f − ℙ'_{n'} f)`. -/
theorem permSampleMean_one_sub_popMean_eq (hn : 0 < n) (hn' : 0 < n') (c : Fin N → ℝ) :
    permSampleMean c (firstEmb h) 1 - popMean c = (n' / N : ℝ) *
      ((∑ k : Fin n, c (poolEquiv h (.inl k))) / n -
        (∑ k : Fin n', c (poolEquiv h (.inr k))) / n') := by
  have hN : (N : ℝ) = n + n' := by rw [← h]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0' : (n' : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hN0 : (N : ℝ) ≠ 0 := by rw [hN]; positivity
  simp only [permSampleMean, popMean, firstEmb_apply, Equiv.Perm.coe_one, id_eq, sum_pool h c]
  field_simp
  rw [hN]; ring

open Classical in
/-- Averaging over permutations: for a countable class `F` of measurable functions and the first
`n` positions `ι` of the pooled sample, `P^N(∃ f ∈ F, |ℙ̃ f − ℙ_N f| > s)` with the identity
permutation equals the integral over `P^N` of the proportion of permutations `σ` for which
`|ℙ̃_σ f − ℙ_N f| > s` for some `f ∈ F`. -/
theorem measure_perm_eq_lintegral_card {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (ι : Fin n ↪ Fin N) (s : ℝ) :
    (Measure.pi fun _ : Fin N => P)
        {z | ∃ f ∈ F, s < |permSampleMean (fun i => f (z i)) ι 1 - popMean (fun i => f (z i))|} =
      ∫⁻ z, ((univ.filter fun σ : Equiv.Perm (Fin N) => ∃ f ∈ F,
          s < |permSampleMean (fun i => f (z i)) ι σ - popMean (fun i => f (z i))|).card : ℝ≥0∞) /
        (N.factorial : ℝ≥0∞) ∂(Measure.pi fun _ : Fin N => P) := by
  classical
  set PN := Measure.pi fun _ : Fin N => P
  set A : Equiv.Perm (Fin N) → Set (Fin N → 𝒳) := fun σ =>
    {z | ∃ f ∈ F, s < |permSampleMean (fun i => f (z i)) ι σ - popMean (fun i => f (z i))|}
    with hA
  have hAm : ∀ σ, MeasurableSet (A σ) := by
    intro σ
    have : A σ = ⋃ f ∈ F, {z : Fin N → 𝒳 |
        s < |permSampleMean (fun i => f (z i)) ι σ - popMean (fun i => f (z i))|} := by
      ext z; simp [hA]
    rw [this]
    refine MeasurableSet.biUnion hF fun f hf => measurableSet_lt measurable_const ?_
    simp only [permSampleMean, popMean]
    exact continuous_abs.measurable.comp
      (((measurable_sum_comp (hFm f hf) (v := fun z : Fin N → 𝒳 => fun k => z (σ (ι k)))
        (Measurable.of_eval fun k => measurable_pi_apply _)).div_const _).sub
        ((measurable_sum_comp (hFm f hf) measurable_id).div_const _))
  -- each permutation gives the same probability
  have hinv : ∀ σ, PN (A σ) = PN (A 1) := by
    intro σ
    set e := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl 𝒳)
    have he : MeasurePreserving e PN PN :=
      measurePreserving_arrowCongr' (fun _ => P) (fun _ => P) σ.symm (MeasurableEquiv.refl 𝒳)
        fun _ => MeasurePreserving.id P
    have hpre : A σ = e ⁻¹' A 1 := by
      ext z
      have hez : ∀ i, e z i = z (σ i) := fun i => by
        simp [e, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
      have hpop : ∀ f : 𝒳 → ℝ, popMean (fun i => f (e z i)) = popMean (fun i => f (z i)) := by
        intro f
        simp only [popMean, hez]
        rw [Equiv.sum_comp σ (fun i => f (z i))]
      simp only [hA, Set.mem_ofPred_eq, Set.mem_preimage, hpop]
      simp only [permSampleMean, Equiv.Perm.coe_one, id_eq, hez]
    rw [hpre, he.measure_preimage (hAm 1).nullMeasurableSet]
  have hcard : ∀ z, ((univ.filter fun σ : Equiv.Perm (Fin N) => z ∈ A σ).card : ℝ≥0∞) =
      ∑ σ, (A σ).indicator 1 z := by
    intro z
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hz : z ∈ A σ <;> simp [hz]
  have hfac : (N.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  have hfac' : (N.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc PN (A 1) = (∑ σ : Equiv.Perm (Fin N), PN (A σ)) / N.factorial := by
        rw [Finset.sum_congr rfl fun σ _ => hinv σ, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm,
          ENNReal.mul_div_cancel_right hfac hfac']
    _ = (∫⁻ z, ∑ σ, (A σ).indicator 1 z ∂PN) / N.factorial := by
        rw [lintegral_finsetSum _ fun σ _ => (measurable_one.indicator (hAm σ))]
        simp_rw [lintegral_indicator_one (hAm _)]
    _ = ∫⁻ z, ((univ.filter fun σ : Equiv.Perm (Fin N) => z ∈ A σ).card : ℝ≥0∞) /
          (N.factorial : ℝ≥0∞) ∂PN := by
        simp_rw [hcard, div_eq_mul_inv]
        rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hfac)]
    _ = _ := rfl

open Classical in
/-- **Lemma 2.14.41** (p. 351; Devroye 1982): for a countable class `F` of measurable functions
in `L₂(P)` with `Var f ≤ σ²` (book: `σ² ≥ ‖P(f − Pf)²‖_F`), `n, n' ≥ 1`, `N = n + n'`,
`a < 1` and `τ > 0`,
`(1 − σ²/((1 − a)²τ²n')) P(‖ℙₙ − P‖_F > τ) ≤ P(‖ℙ̃_{n,N} − ℙ_N‖_F > τ a n'/N)`, where the right
side is the integral over `X ∼ P^N` of the proportion of permutations `σ` for which the sample
in the positions `σ(ι(1)), …, σ(ι(n))` deviates. (The book divides by the bracket.) -/
theorem one_sub_mul_measure_le_lintegral_card {F : Set (𝒳 → ℝ)} (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) (hFL : ∀ f ∈ F, MemLp f 2 P) {σ2 : ℝ}
    (hvar : ∀ f ∈ F, variance f P ≤ σ2) (hn : 0 < n) (hn' : 0 < n') {τ a : ℝ} (hτ : 0 < τ)
    (ha1 : a < 1) :
    (1 - ENNReal.ofReal (σ2 / ((1 - a) ^ 2 * τ ^ 2 * n'))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ f ∈ F, τ < |(∑ k, f (x k)) / n - ∫ z, f z ∂P|} ≤
      ∫⁻ z, ((univ.filter fun σ : Equiv.Perm (Fin N) => ∃ f ∈ F,
          τ * a * n' / N < |permSampleMean (fun i => f (z i)) (firstEmb h) σ -
            popMean (fun i => f (z i))|).card : ℝ≥0∞) /
        (N.factorial : ℝ≥0∞) ∂(Measure.pi fun _ : Fin N => P) := by
  have h1 := one_sub_mul_measure_le_prod P hF hFm hFL hvar (n := n) hn' hτ ha1
  rw [show σ2 / (n' * (1 - a) ^ 2 * τ ^ 2) = σ2 / ((1 - a) ^ 2 * τ ^ 2 * n') by ring] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← measure_perm_eq_lintegral_card P hF hFm (firstEmb h)]
  have hNpos : (0 : ℝ) < N := by rw [← h]; push_cast; positivity
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast hn'
  rw [← (measurePreserving_poolMap P h).measure_preimage]
  · congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    rw [permSampleMean_one_sub_popMean_eq h hn hn']
    simp only [poolMap_apply_inl, poolMap_apply_inr]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n' / N)]
    constructor
    · intro hlt
      calc τ * a * n' / N = (n' / N) * (a * τ) := by ring
        _ < _ := mul_lt_mul_of_pos_left hlt (by positivity)
    · intro hlt
      have : (n' / N) * (a * τ) < (n' / N) *
          |(∑ k, f (x k)) / n - (∑ k, f (y k)) / n'| := by
        calc (n' / N) * (a * τ) = τ * a * n' / N := by ring
          _ < _ := hlt
      exact lt_of_mul_lt_mul_left this (by positivity)
  · -- measurability of the target event
    have : {z : Fin N → 𝒳 | ∃ f ∈ F, τ * a * n' / N <
        |permSampleMean (fun i => f (z i)) (firstEmb h) 1 - popMean (fun i => f (z i))|} =
        ⋃ f ∈ F, {z : Fin N → 𝒳 | τ * a * n' / N <
          |permSampleMean (fun i => f (z i)) (firstEmb h) 1 - popMean (fun i => f (z i))|} := by
      ext z; simp
    rw [this]
    refine (MeasurableSet.biUnion hF fun f hf => measurableSet_lt measurable_const ?_)
      |>.nullMeasurableSet
    simp only [permSampleMean, popMean]
    exact continuous_abs.measurable.comp
      (((measurable_sum_comp (hFm f hf)
        (v := fun z : Fin N → 𝒳 => fun k => z ((1 : Equiv.Perm (Fin N)) (firstEmb h k)))
        (Measurable.of_eval fun k => measurable_pi_apply _)).div_const _).sub
        ((measurable_sum_comp (hFm f hf) measurable_id).div_const _))

open Classical in
/-- Non-vacuity of **Lemma 2.14.41**: it applies to the class consisting of a single measurable
`[0, 1]`-valued function (`Var f ≤ 1/4`), with `a = 1/2`. The class is a single function, so
only the one-function case of the lemma is exercised. -/
example {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {n n' : ℕ} (hn : 0 < n)
    (hn' : 0 < n') {τ : ℝ} (hτ : 0 < τ) :
    (1 - ENNReal.ofReal ((1 / 4) / ((1 - 1 / 2) ^ 2 * τ ^ 2 * n'))) *
        (Measure.pi fun _ : Fin n => P)
          {x | ∃ g ∈ ({f} : Set (𝒳 → ℝ)), τ < |(∑ k, g (x k)) / n - ∫ z, g z ∂P|} ≤
      ∫⁻ z, ((univ.filter fun σ : Equiv.Perm (Fin (n + n')) => ∃ g ∈ ({f} : Set (𝒳 → ℝ)),
          τ * (1 / 2) * n' / (n + n' : ℕ) < |permSampleMean (fun i => g (z i))
            (firstEmb (rfl : n + n' = n + n')) σ - popMean (fun i => g (z i))|).card : ℝ≥0∞) /
        ((n + n').factorial : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (n + n') => P) := by
  have hL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hb x])
  have hv : variance f P ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := P) (a := 0) (b := 1)
      (ae_of_all _ fun x => ⟨(hb x).1, (hb x).2⟩) hf.aemeasurable
    norm_num at this ⊢; linarith
  exact one_sub_mul_measure_le_lintegral_card P rfl (Set.countable_singleton f)
    (by simpa using hf) (by simpa using hL) (by simpa using hv) hn hn' hτ (by norm_num)

end Pool

end EmpiricalProcess.SamplingWithoutReplacement
