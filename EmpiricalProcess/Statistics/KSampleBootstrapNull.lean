/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.KSampleBootstrap
import EmpiricalProcess.Statistics.TwoSampleCriticalValuesNull

/-!
# The bootstrap `k`-sample test under the null hypothesis

van der Vaart and Wellner (2023), Problem 3.8.2 (p. 512), last sentence, with the bootstrap of
§3.8.2 (pp. 510–511). This file discharges the bootstrap hypothesis of
`EmpiricalProcess.Statistics.KSampleBootstrap` under the null hypothesis: `k + 1` independent
i.i.d. samples from `P` on the product `((𝒳^∞)^{k+1}, (P^∞)^{⊗(k+1)})` of canonical spaces.

## Main results

* `poolBootLawLInf_comp_finCongr`: the one-sample bootstrap law depends on the pooled sample
  only up to relabelling.
* `exists_measurableEquiv_kSamplePool`: for every choice of sizes, a measure-preserving
  measurable equivalence of the product of `k + 1` canonical spaces with the product of two
  canonical spaces that carries the pooled sample of the `k + 1` samples to the pooled sample
  `(X₁, …, X_m, Y₁, …, Y_{m'})` of two samples, for any `m + m' = N` (the proof below uses
  `m = ⌈N/2⌉`, `m' = ⌊N/2⌋`; infinite products are invariant under reindexing,
  `Measure.infinitePi_map_piCongrLeft`). Events in the pooled sample therefore have the same
  outer probability in both models.
* `exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool`: **Theorem 3.8.6 for the pooled
  sample of `k + 1` samples**: under bracketing entropy, for sizes `nⱼ → ∞` with
  `nⱼ ≥ c ∑ₗ nₗ` (`c > 0`), the conditional laws of the one-sample bootstrap processes
  `√nⱼ(ℙ̂ⱼ − ℍ_N)` converge in outer probability to the law of the `P`-Brownian bridge.
* `kSampleBootTest_of_l2Bracketing`: **the bootstrap `k`-sample test with no assumed step
  other than the strict crossing of the limit law at `c` and the absence of an atom there**:
  the conditional law of `‖K̂‖_𝓕` converges to the null limit of `‖K‖_𝓕`, `ĉ_α → c`, and
  `P*(‖K‖_𝓕 > ĉ_α) → α`.
* `map_norm_eq_map_sq_of_kSample_one`, `IsStrictUpperQuantile.map_sq`: for two samples
  (`k = 1`) the null limit of `‖K‖_𝓕` is the law of `‖𝔾_P‖²_𝓕`, whose strict crossing and
  absence of atoms follow from Corollary A.2.10;
  `kSampleBootTest_two_of_l2Bracketing` is the two-sample test with every hypothesis discharged.
* Non-vacuity: `condWeakConvOuterProb_kSampleBootLaw_ratHalfLine` (three samples of sizes
  `(j + 1)(i + 1)` from any law on `ℝ`, the Kolmogorov–Smirnov class) and
  `kSampleBootTest_two_ratHalfLine` (two samples, the level `α` attained, for every law with a
  half-line of positive variance).

## Relation to the book

* Here the resample sizes are assumed of order `N` (`nⱼ ≥ c N`) because the library's
  Theorem 3.8.6 assumes it; this is not claimed to be necessary. The convergence of the
  statistic itself (`weakConv_kSampleProc`) needs no condition on the ratios `nⱼ/N`.
* Only the in-probability statement is transferred: the identification of the two models
  depends on the sizes, so almost sure statements along a sequence of sizes do not transfer.
* For `k ≥ 2` the theorems here keep the strict crossing of the law of `‖∑_{j<k} 𝔾ⱼ²‖_𝓕` and
  the absence of an atom as hypotheses; both are discharged for every `k ≥ 1` (the absence of an
  atom when some member of `𝓕` has positive variance) in
  `EmpiricalProcess.Statistics.KSampleExactLevel`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace EmpiricalProcess

/-! ### Relabelling the pooled sample -/

section Relabel

variable {𝒳 : Type*} {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- The one-sample bootstrap law `poolBootLawLInf` depends on the pooled sample only through
its values: relabelling by `Fin N = Fin N'` does not change it. -/
theorem poolBootLawLInf_comp_finCongr (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) {N N' : ℕ}
    (h : N = N') (z : Fin N' → 𝒳) (k : ℕ) :
    poolBootLawLInf hG (z ∘ finCongr h) k = poolBootLawLInf hG z k := by
  subst h
  rfl

end Relabel

/-! ### Reindexing infinite products -/

section Reindex

/-- An injection of `Fin N` into each of two countably infinite types extends to a bijection
between them. -/
private theorem exists_equiv_comp_eq {α β : Type*} [Countable α] [Countable β] [Infinite α]
    [Infinite β] {N : ℕ} {f : Fin N → α} {g : Fin N → β} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ e : α ≃ β, ∀ t, e (f t) = g t := by
  classical
  have hfi : (range f)ᶜ.Infinite := (finite_range f).infinite_compl
  have hgi : (range g)ᶜ.Infinite := (finite_range g).infinite_compl
  have : Infinite ((range f)ᶜ : Set α) := hfi.to_subtype
  have : Infinite ((range g)ᶜ : Set β) := hgi.to_subtype
  let _ : Encodable ((range f)ᶜ : Set α) := Encodable.ofCountable _
  let _ : Encodable ((range g)ᶜ : Set β) := Encodable.ofCountable _
  let _ : Denumerable ((range f)ᶜ : Set α) := Denumerable.ofEncodableOfInfinite _
  let _ : Denumerable ((range g)ᶜ : Set β) := Denumerable.ofEncodableOfInfinite _
  let e₁ : range f ≃ range g := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  let e₂ : ((range f)ᶜ : Set α) ≃ ((range g)ᶜ : Set β) :=
    (Denumerable.eqv _).trans (Denumerable.eqv _).symm
  refine ⟨(Equiv.Set.sumCompl (range f)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (range g))), fun t => ?_⟩
  simp only [Equiv.trans_apply]
  rw [Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self t)]
  simp [e₁, Equiv.Set.sumCompl_apply_inl]

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The pooled sample of two samples `(X₁, …, X_m, Y₁, …, Y_{m'})` lists coordinate `(0, s)`,
then `(1, s)`, of `Fin 2 × ℕ`. -/
private def twoPoolIndex (m m' : ℕ) (u : Fin (m + m')) : Fin 2 × ℕ :=
  if (u : ℕ) < m then (0, u) else (1, u - m)

private theorem twoPoolIndex_injective (m m' : ℕ) : Function.Injective (twoPoolIndex m m') := by
  intro u v h
  simp only [twoPoolIndex] at h
  ext
  split_ifs at h with hu hv hv <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The pooled sample of `k + 1` samples lists coordinate `(j, s)`, `s < nⱼ`, of
`Fin (k + 1) × ℕ` in the `j`th block. -/
private def kPoolIndex {k : ℕ} (n : Fin k → ℕ) (t : Fin (∑ j, n j)) : Fin k × ℕ :=
  ((finSigmaFinEquiv.symm t).1, (finSigmaFinEquiv.symm t).2)

private theorem kPoolIndex_injective {k : ℕ} (n : Fin k → ℕ) :
    Function.Injective (kPoolIndex n) := by
  intro t t' h
  simp only [kPoolIndex, Prod.mk.injEq] at h
  apply finSigmaFinEquiv.symm.injective
  obtain ⟨h1, h2⟩ := h
  exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg n h1)).2 h2)

/-- **The pooled sample of `k + 1` samples is the pooled sample of two samples after a
measure-preserving reindexing.** For sizes `n₀, …, n_k` with `∑ⱼ nⱼ = m + m'`, there is a
measurable equivalence `E` of `(𝒳^∞)^{k+1}` with `𝒳^∞ × 𝒳^∞`, carrying `(P^∞)^{⊗(k+1)}` to
`P^∞ ⊗ P^∞`, such that the pooled sample of the `k + 1` samples is
`(E(ω)₁(1), …, E(ω)₁(m), E(ω)₂(1), …, E(ω)₂(m'))`. -/
theorem exists_measurableEquiv_kSamplePool (P : Measure 𝒳) [IsProbabilityMeasure P] {k : ℕ}
    (n : Fin (k + 1) → ℕ) {m m' : ℕ} (h : ∑ j, n j = m + m') :
    ∃ E : (Fin (k + 1) → ℕ → 𝒳) ≃ᵐ (ℕ → 𝒳) × (ℕ → 𝒳),
      MeasurePreserving E (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        ((canonLaw P).prod (canonLaw P)) ∧
      ∀ ω, kSamplePool n ω = Fin.append (fun t : Fin m => (E ω).1 t)
        (fun t : Fin m' => (E ω).2 t) ∘ finCongr h := by
  obtain ⟨e, he⟩ := exists_equiv_comp_eq
    ((twoPoolIndex_injective m m').comp (finCongr h).injective) (kPoolIndex_injective n)
  let E1 := (MeasurableEquiv.curry (Fin (k + 1)) ℕ 𝒳).symm
  let E2 := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × ℕ => 𝒳) e.symm
  let E3 := MeasurableEquiv.curry (Fin 2) ℕ 𝒳
  let E4 := MeasurableEquiv.piFinTwo fun _ : Fin 2 => ℕ → 𝒳
  have h1 : MeasurePreserving E1 (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
      (Measure.infinitePi fun _ : Fin (k + 1) × ℕ => P) := by
    refine ⟨E1.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun _ _ => P)
  have h2 : MeasurePreserving E2 (Measure.infinitePi fun _ : Fin (k + 1) × ℕ => P)
      (Measure.infinitePi fun _ : Fin 2 × ℕ => P) :=
    ⟨E2.measurable, Measure.infinitePi_map_piCongrLeft (fun _ => P) e.symm⟩
  have h3 : MeasurePreserving E3 (Measure.infinitePi fun _ : Fin 2 × ℕ => P)
      (Measure.pi fun _ : Fin 2 => canonLaw P) := by
    refine ⟨E3.measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun _ _ => P)
  have h4 : MeasurePreserving E4 (Measure.pi fun _ : Fin 2 => canonLaw P)
      ((canonLaw P).prod (canonLaw P)) :=
    measurePreserving_piFinTwo _
  refine ⟨E1.trans (E2.trans (E3.trans E4)), h4.comp (h3.comp (h2.comp h1)), fun ω => ?_⟩
  funext t
  have key : ∀ u : Fin (m + m'), Fin.append (fun s : Fin m =>
      ((E1.trans (E2.trans (E3.trans E4))) ω).1 s)
      (fun s : Fin m' => ((E1.trans (E2.trans (E3.trans E4))) ω).2 s) u =
      ω (e (twoPoolIndex m m' u)).1 (e (twoPoolIndex m m' u)).2 := by
    intro u
    induction u using Fin.addCases with
    | left s =>
      rw [Fin.append_left]
      simp [twoPoolIndex, E1, E2, E3, E4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
        Function.uncurry_def]
    | right s =>
      rw [Fin.append_right]
      simp [twoPoolIndex, E1, E2, E3, E4, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
        Function.uncurry_def]
  rw [Function.comp_apply, key, show twoPoolIndex m m' (finCongr h t) =
    ((twoPoolIndex m m') ∘ (finCongr h)) t from rfl, he t]
  rfl

end Reindex

/-! ### Theorem 3.8.6 for the pooled sample of `k + 1` samples -/

section Null

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ}

/-- `⌈N/2⌉ / N → 1/2`. -/
private theorem tendsto_ceil_half_div {ι : Type*} {l : Filter ι} {N : ι → ℕ}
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

/-- **Theorem 3.8.6 for the pooled sample of `k + 1` samples under the null hypothesis.** Let
`𝓕` be pointwise measurable with an envelope `G ∈ L₂(P)` and a finite `L₂(P)` bracketing
integral, and let `k + 1` independent i.i.d. samples from `P` have sizes `nⱼ → ∞` with
`nⱼ ≥ c ∑ₗ nₗ` eventually (`c > 0`), along a countably generated filter. Then the law `ν_P` of
the `P`-Brownian bridge (tight, marginals `N(0, Cov_P)`) is the limit, in outer probability, of
the conditional laws of all `k + 1` one-sample bootstrap processes `√nⱼ(ℙ̂ⱼ − ℍ_N)` given the
pooled sample. Proof: transfer, sample size by sample size, to the two-sample model by
`exists_measurableEquiv_kSamplePool`, and apply the library's Theorem 3.8.6
(`exists_poolBootLawLInf_limit_of_donsker`) with the split `N = ⌈N/2⌉ + ⌊N/2⌋`. -/
theorem exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) {k : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) :
    ∃ νP : Measure (LInf 𝓕), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      ∀ j, CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => poolBootLawLInf hG (kSamplePool (n i) ω) (n i j)) l νP := by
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
  have hNt : Tendsto (fun i => ∑ j, n i j) l atTop := tendsto_atTop_mono
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le (n i j)) (Finset.mem_univ 0)) (hn 0)
  have hmm : ∀ i, ∑ j, n i j = (∑ j, n i j + 1) / 2 + (∑ j, n i j) / 2 := fun i => by omega
  have hd1 : Tendsto (fun x : ℕ => (x + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun x hx => by omega⟩
  have hd2 : Tendsto (fun x : ℕ => x / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun x hx => by omega⟩
  have hm : Tendsto (fun i => (∑ j, n i j + 1) / 2) l atTop := hd1.comp hNt
  have hm' : Tendsto (fun i => (∑ j, n i j) / 2) l atTop := hd2.comp hNt
  obtain ⟨νP, hνp, htν, hνm, -, H⟩ := exists_poolBootLawLInf_limit_of_donsker hX hXind hXid hY
    hYind hYid hYX hpm hGP' hG hnet haecP haecQ hm hm' (tendsto_ceil_half_div hNt)
  refine ⟨νP, hνp, htν, fun d φ => by rw [hνm, hPX], fun j => ?_⟩
  have hk : ∀ᶠ i in l, c * ((((∑ q, n i q + 1) / 2 : ℕ) : ℝ) + (((∑ q, n i q) / 2 : ℕ) : ℝ)) ≤
      n i j := (hnc j).mono fun i hi => by
    rw [← Nat.cast_add, ← hmm i]
    push_cast
    exact hi
  have hlib := (H (fun i => n i j) c hc hk).1
  rw [condWeakConvOuterProb_iff] at hlib ⊢
  intro ε hε
  refine (hlib ε hε).congr fun i => ?_
  obtain ⟨E, hE, hEz⟩ := exists_measurableEquiv_kSamplePool P (n i) (hmm i)
  rw [← hE.measure_preimage_equiv]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hEz ω, poolBootLawLInf_comp_finCongr]
  rfl

/-- **The bootstrap `k`-sample test under the null hypothesis** (Problem 3.8.2, last sentence,
with §3.8.2). Let `𝓕` be pointwise measurable with an envelope `G ∈ L₂(P)` and a finite
`L₂(P)` bracketing integral, and let `k + 1` independent i.i.d. samples from `P` have sizes
`nⱼ → ∞` with `nⱼ ≥ c ∑ₗ nₗ` eventually (`c > 0`), along a countably generated filter. Then
there is a tight law `ν` on `ℓ^∞(𝓕)` with the marginals of `∑_{j<k} 𝔾ⱼ²` (i.i.d. `P`-Brownian
bridges) such that `‖K‖_𝓕 ⇝ L = ν ∘ ‖·‖⁻¹`, the conditional law of the bootstrap statistic
`‖K̂‖_𝓕` given the pooled sample converges to `L` in outer probability, and, whenever `L`
crosses `α` strictly at `c'` without an atom there, the bootstrap critical value converges to
`c'` in outer probability and `P*(‖K‖_𝓕 > ĉ_α) → α`. -/
theorem kSampleBootTest_of_l2Bracketing [Nonempty 𝓕] {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P)
    (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z) (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤)
    (hB : IsPointwiseCenteredBounded P 𝓕) {k : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {n : ι → Fin (k + 1) → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) :
    ∃ ν : Measure (LInf 𝓕), IsProbabilityMeasure ν ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K) ∧
      (∀ d (φ : Fin d → 𝓕), ν.map (coordVec φ) = (Measure.pi fun _ : Fin k =>
        multivariateGaussian 0 (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)).map
          kSampleSqSum) ∧
      WeakConv (fun _ : ι => Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => ‖kSampleProc hB (n i) ω‖) l (ν.map (‖·‖)) ∧
      CondWeakConvOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
        (fun i ω => kSampleBootLaw hG (kSamplePool (n i) ω) (n i)) l (ν.map (‖·‖)) ∧
      ∀ α c' : ℝ, IsStrictUpperQuantile (ν.map (‖·‖)) α c' → ν.map (‖·‖) {c'} = 0 →
        TendstoOuterProb (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          (fun i ω => kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l (fun _ => c') ∧
        Tendsto (fun i => (Measure.pi fun _ : Fin (k + 1) => canonLaw P)
          {ω | kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α < ‖kSampleProc hB (n i) ω‖})
          l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨νP, hνP, htP, hmP, hboot⟩ :=
    exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool hpm hGP hG hJ hn hc hnc
  have : IsProbabilityMeasure νP := hνP
  have hFm : ∀ f ∈ 𝓕, Measurable f := hpm.1
  have hS : ∀ d (φ : Fin d → 𝓕),
      (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x).PosSemidef := fun d φ => by
    have h := posSemidef_covMatrix_of_envelope (μ := canonLaw P) (X := canonSample)
      (measurable_canonSample 0) hpm (by rw [map_canonSample]; exact hGP) hG φ
    rwa [map_canonSample] at h
  obtain ⟨ν₀, hν₀, ht₀, hw₀, hint₀⟩ :=
    (isDonskerL2_of_l2Bracketing hFm hJ).exists_weakConv hFm (hGP.integrable one_le_two) hG
  have : IsProbabilityMeasure ν₀ := hν₀
  have heq : ν₀ = νP := measure_eq_of_map_coordVec_eq_of_isTight ht₀ htP fun d φ => by
    rw [map_coordVec_eq (hint₀ d φ), hmP, empiricalCovMatrix_eq_covMatrix_map
      (measurable_canonSample 0) fun j => hFm _ (φ j).2, map_canonSample]
  rw [heq] at hw₀
  obtain ⟨ν, hν, htν, -, hmν, hwN⟩ := weakConv_kSampleProc hFm hB htP (by exact hw₀) hS hmP hn
  have : IsProbabilityMeasure ν := hν
  have hpos : ∀ᶠ i in l, 0 < ∑ j, n i j := by
    filter_upwards [(hn 0).eventually_gt_atTop 0] with i hi
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => Nat.zero_le (n i j))
      (Finset.mem_univ 0))
  refine ⟨ν, hν, htν, hmν, hwN, condWeakConvOuterProb_kSampleBootLaw hG htP hS hmP htν hmν
    (N := fun i => ∑ j, n i j) (z := fun i ω => kSamplePool (n i) ω) hpos hpos hboot,
    fun α c' hc' hatom => ?_⟩
  exact tendsto_measure_kSampleBootCritVal_lt hFm hB hG htP (by exact hw₀) hS hmP htν hmν hn
    hboot hc' hatom

end Null

/-! ### Two samples: the strict crossing discharged -/

section Two

variable {I : Type*}

/-- `‖g · g‖ = ‖g‖²` in `ℓ^∞(I)` (the C*-identity). -/
theorem norm_mul_self_lInf (g : LInf I) : ‖g * g‖ = ‖g‖ ^ 2 := by
  have hs : star g = g := lp.ext (funext fun i => by simp [lp.star_apply])
  rw [sq, ← CStarRing.norm_star_mul_self, hs]

/-- **For two samples the null limit of `‖K‖_𝓕` is the law of `‖𝔾_P‖²_𝓕`**: if `ν_P` is
tight with centered Gaussian marginals `N(0, S c)` and `ν` is tight with the marginals of `Z²`,
`Z ∼ N(0, S c)` (the case `k = 1` of the null limit of Problem 3.8.2), then
`ν ∘ ‖·‖⁻¹ = (ν_P ∘ ‖·‖⁻¹) ∘ (x ↦ x²)⁻¹`. -/
theorem map_norm_eq_map_sq_of_kSample_one {νP : Measure (LInf I)} [IsProbabilityMeasure νP]
    (htP : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K)
    {S : ∀ d : ℕ, (Fin d → I) → Matrix (Fin d) (Fin d) ℝ}
    (hmP : ∀ d (c : Fin d → I), νP.map (coordVec c) = multivariateGaussian 0 (S d c))
    {ν : Measure (LInf I)} [IsProbabilityMeasure ν]
    (htν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (hmν : ∀ d (c : Fin d → I), ν.map (coordVec c) =
      (Measure.pi fun _ : Fin 1 => multivariateGaussian 0 (S d c)).map kSampleSqSum) :
    ν.map (‖·‖) = (νP.map (‖·‖)).map fun x => x ^ 2 := by
  have hsq : Continuous fun g : LInf I => g * g := continuous_id.mul continuous_id
  have hν₂ : IsProbabilityMeasure (νP.map fun g : LInf I => g * g) :=
    (Measure.isProbabilityMeasure_map_iff hsq.measurable.aemeasurable).2 inferInstance
  have ht₂ : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf I), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ (νP.map fun g : LInf I => g * g) K := by
    intro ε hε
    obtain ⟨K, hK, hνK⟩ := htP ε hε
    refine ⟨_, hK.image hsq, hνK.trans ?_⟩
    rw [Measure.map_apply hsq.measurable (hK.image hsq).isClosed.measurableSet]
    exact measure_mono fun g hg => mem_image_of_mem _ hg
  have hsqv : ∀ d, Continuous fun y : EuclideanSpace ℝ (Fin d) =>
      (WithLp.toLp 2 fun a => y a ^ 2 : EuclideanSpace ℝ (Fin d)) := fun d => by fun_prop
  have heq : ν = νP.map fun g : LInf I => g * g := by
    refine measure_eq_of_map_coordVec_eq_of_isTight htν ht₂ fun d c => ?_
    have h1 : (fun g : LInf I => coordVec c (g * g)) =
        (fun y : EuclideanSpace ℝ (Fin d) => (WithLp.toLp 2 fun a => y a ^ 2 :
          EuclideanSpace ℝ (Fin d))) ∘ coordVec c := by
      funext g
      simp [coordVec, sq]
    have h2 : (kSampleSqSum : (Fin 1 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
        (fun y : EuclideanSpace ℝ (Fin d) => (WithLp.toLp 2 fun a => y a ^ 2 :
          EuclideanSpace ℝ (Fin d))) ∘ Function.eval 0 := by
      funext z
      simp [kSampleSqSum]
    rw [hmν, Measure.map_map (continuous_coordVec c).measurable hsq.measurable,
      show coordVec c ∘ (fun g : LInf I => g * g) = fun g => coordVec c (g * g) from rfl, h1,
      ← Measure.map_map (hsqv d).measurable (continuous_coordVec c).measurable, hmP, h2,
      ← Measure.map_map (hsqv d).measurable (measurable_pi_apply 0),
      (measurePreserving_eval (fun _ : Fin 1 => multivariateGaussian 0 (S d c)) 0).map_eq]
  rw [heq, Measure.map_map continuous_norm.measurable hsq.measurable,
    Measure.map_map (continuous_pow 2).measurable continuous_norm.measurable]
  congr 1
  funext g
  exact norm_mul_self_lInf g

/-- **Squaring preserves a strict crossing**: if `L` has no mass on `(−∞, 0)` and crosses `α`
strictly at `c > 0`, then `L ∘ (x ↦ x²)⁻¹` crosses `α` strictly at `c²`. -/
theorem IsStrictUpperQuantile.map_sq {L : Measure ℝ} (hL : L (Iio 0) = 0) {α c : ℝ}
    (h : IsStrictUpperQuantile L α c) (hc : 0 < c) :
    IsStrictUpperQuantile (L.map fun x => x ^ 2) α (c ^ 2) := by
  have hm : Measurable fun x : ℝ => x ^ 2 := continuous_pow 2 |>.measurable
  intro ε hε
  rw [Measure.map_apply hm measurableSet_Ioi, Measure.map_apply hm measurableSet_Ioi]
  constructor
  · set η := Real.sqrt (c ^ 2 + ε) - c with hη
    have hη0 : 0 < η := by
      rw [hη, sub_pos, Real.lt_sqrt hc.le]
      linarith
    refine lt_of_le_of_lt ?_ (h η hη0).1
    calc L ((fun x : ℝ => x ^ 2) ⁻¹' Ioi (c ^ 2 + ε)) ≤ L (Iio 0 ∪ Ioi (c + η)) := by
          refine measure_mono fun x hx => ?_
          simp only [mem_preimage, mem_Ioi] at hx
          rcases lt_or_ge x 0 with hx0 | hx0
          · exact Or.inl hx0
          · right
            rw [mem_Ioi, hη, add_sub_cancel]
            rcases hx0.eq_or_lt with h0 | h0
            · subst h0
              nlinarith [sq_nonneg c]
            · exact (Real.sqrt_lt' h0).2 hx
      _ ≤ L (Iio 0) + L (Ioi (c + η)) := measure_union_le _ _
      _ = L (Ioi (c + η)) := by rw [hL, zero_add]
  · set η := min (c / 2) (ε / (4 * c)) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by positivity)
    refine lt_of_lt_of_le (h η hη0).2 (measure_mono fun x hx => ?_)
    simp only [mem_preimage, mem_Ioi] at hx ⊢
    have h1 : η ≤ c / 2 := min_le_left _ _
    have h2 : η ≤ ε / (4 * c) := min_le_right _ _
    have h3 : 2 * c * η ≤ ε / 2 := by
      calc 2 * c * η ≤ 2 * c * (ε / (4 * c)) := by gcongr
        _ = ε / 2 := by field_simp; ring
    nlinarith

/-- **Squaring creates no atom at `c² > 0`** for a law with no mass on `(−∞, 0)` and no atom at
`c`. -/
theorem measure_singleton_map_sq_eq_zero {L : Measure ℝ} (hL : L (Iio 0) = 0) {c : ℝ}
    (hc : 0 < c) (hatom : L {c} = 0) : (L.map fun x => x ^ 2) {c ^ 2} = 0 := by
  have hm : Measurable fun x : ℝ => x ^ 2 := continuous_pow 2 |>.measurable
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  refine measure_mono_null (t := {c} ∪ Iio 0) (fun x hx => ?_)
    (measure_union_null hatom hL)
  simp only [mem_preimage, mem_singleton_iff] at hx
  rcases lt_or_ge x 0 with hx0 | hx0
  · exact Or.inr hx0
  · left
    have := (sq_eq_sq₀ hx0 hc.le).1 hx
    exact this

/-- **The bootstrap two-sample test (`k = 1`) with every hypothesis discharged.** Under the
hypotheses of `kSampleBootTest_of_l2Bracketing` for two samples, if some `f ∈ 𝓕` has positive
variance under `P`, then for every `α ∈ (0, 1)`, with `c_P` the upper `α`-quantile of
`‖𝔾_P‖_𝓕` (`𝔾_P ∼ ν_P`, the `P`-Brownian bridge): `c_P > 0`, the bootstrap critical value
`ĉ_α` for `‖K‖_𝓕 = ‖n₀(ℙ_{0,n₀} − ℍ_N)² + n₁(ℙ_{1,n₁} − ℍ_N)²‖_𝓕` converges to `c_P²` in outer
probability, and `P*(‖K‖_𝓕 > ĉ_α) → α`. The strict crossing and the absence of an atom come
from Corollary A.2.10 for `‖𝔾_P‖_𝓕` and `map_norm_eq_map_sq_of_kSample_one`. -/
theorem kSampleBootTest_two_of_l2Bracketing {𝒳 : Type*} [MeasurableSpace 𝒳]
    {𝓕 : Set (𝒳 → ℝ)} {G : 𝒳 → ℝ} [Nonempty 𝓕] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hpm : IsPointwiseMeasurable 𝓕) (hGP : MemLp G 2 P) (hG : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ G z)
    (hJ : l2BracketingIntegral P 1 𝓕 ≠ ⊤) (hB : IsPointwiseCenteredBounded P 𝓕) {ι : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {n : ι → Fin 2 → ℕ}
    (hn : ∀ j, Tendsto (fun i => n i j) l atTop) {c : ℝ} (hc : 0 < c)
    (hnc : ∀ j, ∀ᶠ i in l, c * ∑ q, (n i q : ℝ) ≤ n i j) {f : 𝒳 → ℝ} (hf : f ∈ 𝓕)
    (hv : 0 < variance f P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ νP : Measure (LInf 𝓕), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → 𝓕), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : 𝒳 → ℝ) x)) ∧
      0 < upperQuantile (νP.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 2 => canonLaw P)
        (fun i ω => kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α) l
        (fun _ => upperQuantile (νP.map (‖·‖)) α ^ 2) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 2 => canonLaw P)
        {ω | kSampleBootCritVal hG (kSamplePool (n i) ω) (n i) α < ‖kSampleProc hB (n i) ω‖})
        l (𝓝 (ENNReal.ofReal α)) := by
  obtain ⟨ν, hν, htν, hmν, -, -, hall⟩ :=
    kSampleBootTest_of_l2Bracketing (k := 1) hpm hGP hG hJ hB hn hc hnc
  have : IsProbabilityMeasure ν := hν
  obtain ⟨νP, hνP, htP, hmP, -⟩ :=
    exists_condWeakConvOuterProb_poolBootLawLInf_kSamplePool hpm hGP hG hJ hn hc hnc
  have : IsProbabilityMeasure νP := hνP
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

/-! ### Non-vacuity -/

section Examples

/-- The class of rational half-line indicators is pointwise centered-bounded under every law. -/
theorem isPointwiseCenteredBounded_ratHalfLineClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseCenteredBounded P ratHalfLineClass :=
  isPointwiseCenteredBounded_of_envelope (integrable_const 1) ratHalfLineClass_le_one

/-- The class of rational half-line indicators: pointwise measurable, bounded by `1`, with a
finite `L₂(P)` bracketing integral for every law `P` on `ℝ`. -/
private theorem ratHalfLineClass_facts (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsPointwiseMeasurable ratHalfLineClass ∧
      l2BracketingIntegral P 1 ratHalfLineClass ≠ ⊤ ∧
      IsPointwiseCenteredBounded P ratHalfLineClass := by
  have hmeas : ∀ f ∈ ratHalfLineClass, Measurable f := by
    rintro _ ⟨q, rfl⟩
    exact measurable_const.indicator measurableSet_Ici
  refine ⟨⟨hmeas, ratHalfLineClass, subset_rfl, countable_range _, fun f hf =>
      ⟨fun _ => f, fun _ => hf, fun _ => tendsto_const_nhds⟩⟩,
    ne_top_of_le_ne_top l2BracketingIntegral_monotoneUnitClass_ne_top
      (bracketingIntegral_mono_set ratHalfLineClass_subset),
    isPointwiseCenteredBounded_ratHalfLineClass P⟩

/-- Sizes `nⱼ = (j + 1)(i + 1)` satisfy `nⱼ ≥ c ∑ₗ nₗ` with `c = 2/((k + 1)(k + 2))`. -/
private theorem kSampleSizes_ge {k : ℕ} (i : ℕ) (j : Fin (k + 1)) :
    2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ∑ q : Fin (k + 1), ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ)
      ≤ (((j : ℕ) + 1) * (i + 1) : ℕ) := by
  have hrange : ∀ m : ℕ, (∑ q ∈ Finset.range (m + 1), (q + 1)) * 2 = (m + 1) * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hNnat : (∑ q : Fin (k + 1), ((q : ℕ) + 1)) * 2 = (k + 1) * (k + 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun q => q + 1) (k + 1)]
    exact hrange k
  have hN : ((∑ q : Fin (k + 1), ((q : ℕ) + 1) : ℕ) : ℝ) * 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hNnat
    push_cast at this ⊢
    linarith
  have hs : ∑ q : Fin (k + 1), ((((q : ℕ) + 1) * (i + 1) : ℕ) : ℝ) =
      ((∑ q : Fin (k + 1), ((q : ℕ) + 1) : ℕ) : ℝ) * ((i : ℝ) + 1) := by
    push_cast
    rw [Finset.sum_mul]
  have hK : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [hs, show 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      (((∑ q : Fin (k + 1), ((q : ℕ) + 1) : ℕ) : ℝ) * ((i : ℝ) + 1)) =
      (((∑ q : Fin (k + 1), ((q : ℕ) + 1) : ℕ) : ℝ) * 2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((i : ℝ) + 1) by ring, hN, div_self hK.ne', one_mul]
  push_cast
  have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  nlinarith

/-- **Non-vacuity of the bootstrap conditional convergence for `k ≥ 2`**: three samples from
any law `P` on `ℝ`, the Kolmogorov–Smirnov class of rational half-line indicators, sizes
`nⱼ = (j + 1)(i + 1)`: `‖K‖_𝓕` converges weakly to the law `L` of the norm of the null limit
`ν` (marginals of `𝔾₁² + 𝔾₂²`), and the conditional law of the bootstrap statistic `‖K̂‖_𝓕`
given the pooled sample converges to the same `L` in outer probability. -/
theorem condWeakConvOuterProb_kSampleBootLaw_ratHalfLine (P : Measure ℝ)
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
        (fun i ω => kSampleBootLaw ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 3 => ((j : ℕ) + 1) * (i + 1))) atTop (ν.map (‖·‖)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ, hB⟩ := ratHalfLineClass_facts P
  obtain ⟨ν, hν, htν, hmν, hwN, hcond, -⟩ := kSampleBootTest_of_l2Bracketing (k := 2) hpm
    (memLp_const 1) ratHalfLineClass_le_one hJ (isPointwiseCenteredBounded_ratHalfLineClass P)
    (fun j => tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)) (c := 2 / ((((2 : ℕ) : ℝ) + 1) * (((2 : ℕ) : ℝ) + 2)))
    (by positivity) fun j => Eventually.of_forall fun i => kSampleSizes_ge i j
  exact ⟨ν, hν, htν, hmν, hwN, hcond⟩

/-- **Non-vacuity of the bootstrap test with every hypothesis discharged**: two samples of
sizes `i + 1` and `2(i + 1)` from a law `P` on `ℝ` under which some half-line indicator
`1{x ≥ q}` has positive variance (e.g. `variance_indicator_Ici_one_twoPoint_pos`), the class of
rational half-line indicators, and `α ∈ (0, 1)`: the bootstrap critical value converges in
outer probability to `c_P² > 0` and the test has asymptotic level exactly `α`. -/
theorem kSampleBootTest_two_ratHalfLine (P : Measure ℝ) [IsProbabilityMeasure P] {q : ℚ}
    (hq : 0 < variance ((Ici (q : ℝ)).indicator fun _ => (1 : ℝ)) P) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ νP : Measure (LInf ratHalfLineClass), IsProbabilityMeasure νP ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf ratHalfLineClass), IsCompact K ∧
        ENNReal.ofReal (1 - ε) ≤ νP K) ∧
      (∀ d (φ : Fin d → ratHalfLineClass), νP.map (coordVec φ) = multivariateGaussian 0
        (covMatrix P fun x => WithLp.toLp 2 fun j => (φ j : ℝ → ℝ) x)) ∧
      0 < upperQuantile (νP.map (‖·‖)) α ∧
      TendstoOuterProb (Measure.pi fun _ : Fin 2 => canonLaw P)
        (fun i ω => kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) α) atTop
        (fun _ => upperQuantile (νP.map (‖·‖)) α ^ 2) ∧
      Tendsto (fun i => (Measure.pi fun _ : Fin 2 => canonLaw P)
        {ω | kSampleBootCritVal ratHalfLineClass_le_one
          (kSamplePool (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω)
          (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) α <
            ‖kSampleProc (isPointwiseCenteredBounded_ratHalfLineClass P)
              (fun j : Fin 2 => ((j : ℕ) + 1) * (i + 1)) ω‖})
        atTop (𝓝 (ENNReal.ofReal α)) := by
  have : Nonempty ratHalfLineClass := ⟨⟨_, mem_range_self (0 : ℚ)⟩⟩
  obtain ⟨hpm, hJ, -⟩ := ratHalfLineClass_facts P
  exact kSampleBootTest_two_of_l2Bracketing hpm (memLp_const 1) ratHalfLineClass_le_one hJ
    (isPointwiseCenteredBounded_ratHalfLineClass P)
    (fun j => tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      (tendsto_add_atTop_nat 1)) (c := 2 / ((((1 : ℕ) : ℝ) + 1) * (((1 : ℕ) : ℝ) + 2)))
    (by positivity) (fun j => Eventually.of_forall fun i => kSampleSizes_ge i j)
    (mem_range_self q) hq hα0 hα1

end Examples

end EmpiricalProcess
