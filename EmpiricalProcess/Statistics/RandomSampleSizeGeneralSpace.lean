/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.RandomSampleSizePathContinuity

/-!
# Random sample size on a general probability space

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1
"Random Sample Size", pp. 487–489. The book takes the sample sizes `N_n` (and `ν`, `νₙ`) to be
maps "defined on the same probability space as the sequence of observations" (p. 487). This file
proves Theorems 3.6.1, 3.6.2 (on `[0, M] × 𝓕` for every real `M`) and 3.6.4 and Corollary 3.6.3
for an arbitrary probability space `(Ω, μ)` carrying i.i.d. observations `X₀, X₁, …` with law
`P`, and a `P`-Donsker class in the book's sense (`IsDonsker`, p. 130) with measurable members.
The coordinate-projection model `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)` of
`EmpiricalProcess.Statistics.RandomSampleSizeDonsker` is a special case.

## Hypotheses on `Ω`

Each `Xᵢ : Ω → 𝒳` is measurable, the `Xᵢ` are independent (`iIndepFun X μ`), and each has law
`P`. Nothing else is assumed: in particular the map `ω ↦ (Xᵢ(ω))ᵢ` from `Ω` to `𝒳^∞` need not be
perfect (Lemma 1.2.5, p. 10), and `N_n`, `νₙ` need not be measurable.

No perfectness is needed because only upper bounds on outer probabilities of events determined
by the data are transferred from `(𝒳^∞, P^∞)` to `Ω`, and for any measurable `T : Ω → Ω'`,
`μ*(T⁻¹ A) ≤ (μ ∘ T⁻¹)*(A)` for every `A ⊆ Ω'` (`Measure.le_map_apply`). Weak convergence is
characterized by such upper bounds (Theorem 1.3.4 (iii), p. 17), and so are asymptotic tightness,
Anscombe's condition and the block oscillations of the partial sums
(`WeakConv.comp_of_map_eq`, `AsymptoticallyTight.comp_of_map_eq`,
`AnscombeCondition.comp_of_map_eq`). Rényi mixing under `μ(· | B)` for an arbitrary event
`B ⊆ Ω` is proved directly on `Ω` from the independence of the `Xᵢ`.

## Main results

* `map_seq_eq_canonLaw`: the law of `(Xᵢ)ᵢ` is `P^∞`.
* `IsDonsker.tendstoOuterProb_empProcLInfOf_sub_of_iIndep`: **Theorem 3.6.4**.
* `IsDonsker.weakConv_cond_empProcLInfOf_of_iIndep`: Rényi mixing; and
  `IsDonsker.stableConv_empProcLInfOf_of_iIndep`,
  `IsDonsker.weakConv_empProcLInfOf_prodMk_of_iIndep`: **Corollary 3.6.3** and the joint
  convergence with an independent limit.
* `IsDonsker.weakConv_empProcLInfOf_randomIndex_of_iIndep`: **Theorem 3.6.1** (random `ν`, any
  real `c_n → ∞`).
* `IsDonsker.stableConv_seqEmpProcLInfRealOf_of_iIndep`,
  `IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk_of_iIndep`: **Theorem 3.6.2** on
  `[0, M] × 𝓕` for every real `M`, with the Kiefer–Müller limit.
* Non-vacuity with observations not of the form `p.1 i`: on `(ℝ^∞ × ℝ, P^∞ ⊗ Q)` the
  observations `Xᵢ(x, z) = x_{i+1}` skip the first coordinate, which is used, together with the
  extra factor, by the random limit; for the half-value steps under any law (not pointwise
  separable when the law has no atoms):
  `weakConv_empProcLInfOf_randomIndex_of_iIndep_halfStepClass`. This example is a relabelled
  product model, in which `ω ↦ (Xᵢ(ω))ᵢ` happens to be a perfect map (a coordinate projection);
  it shows that the hypotheses can be discharged outside the form `p.1 i`, but it does not
  exercise the absence of perfectness.

## Deviations from the book

As in `EmpiricalProcess.Statistics.RandomSampleSizeDonsker`: `N_n` need not be measurable or
positive (`𝔾₀ = 0`); `c_n` is any real sequence tending to infinity; in Theorem 3.6.2 the `νₙ`
need not be measurable, `E` need not be complete, convergence is in outer probability, and `M`
is any real number; members of `𝓕` are measurable and `𝓕` is nonempty. The route for
Theorem 3.6.1 is Anscombe's condition and Rényi mixing, not the book's continuity argument at
the random time (for that route see `EmpiricalProcess.Statistics.RandomSampleSizePathContinuity`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-! ### Transfer of upper bounds along a measurable map -/

section Transfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {μ' : Measure Ω'} {T : Ω → Ω'}

/-- **Weak convergence transfers along a measurable map**: if `Yα ⇝ L` on `(Ω', μ')` and
`μ ∘ T⁻¹ = μ'`, then `Yα ∘ T ⇝ L` on `(Ω, μ)`. Only the upper bound `μ*(T⁻¹ A) ≤ μ'*(A)` is
used, through the closed-set criterion (Theorem 1.3.4 (iii), p. 17); `T` need not be perfect. -/
theorem WeakConv.comp_of_map_eq {ι D : Type*} {l : Filter ι} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]
    {Y : ι → Ω' → D} {L : Measure D} [IsProbabilityMeasure L]
    (h : WeakConv (fun _ : ι => μ') Y l L) (hT : AEMeasurable T μ) (hTμ : μ.map T = μ') :
    WeakConv (fun _ : ι => μ) (fun i ω => Y i (T ω)) l L :=
  weakConv_of_forall_isClosed fun F hF => by
    refine le_trans (limsup_le_limsup (Eventually.of_forall fun i => ?_))
      (h.limsup_measure_le_of_isClosed hF)
    rw [← hTμ]
    exact Measure.le_map_apply hT {ω' | Y i ω' ∈ F}

/-- **Asymptotic tightness transfers along a measurable map** with `μ ∘ T⁻¹ = μ'`. -/
theorem AsymptoticallyTight.comp_of_map_eq {ι E : Type*} {l : Filter ι} [PseudoMetricSpace E]
    {Y : ι → Ω' → E} (h : AsymptoticallyTight (fun _ : ι => μ') Y l) (hT : AEMeasurable T μ)
    (hTμ : μ.map T = μ') : AsymptoticallyTight (fun _ : ι => μ) (fun i ω => Y i (T ω)) l := by
  intro ε hε
  obtain ⟨K, hK, hKδ⟩ := h ε hε
  refine ⟨K, hK, fun δ hδ => le_trans (limsup_le_limsup (Eventually.of_forall fun i => ?_))
    (hKδ δ hδ)⟩
  rw [← hTμ]
  exact Measure.le_map_apply hT {ω' | Y i ω' ∉ Metric.thickening δ K}

/-- **Anscombe's condition transfers along a measurable map** with `μ ∘ T⁻¹ = μ'`. -/
theorem AnscombeCondition.comp_of_map_eq {𝓕 : Set (𝒳 → ℝ)} {X : ℕ → Ω' → 𝒳}
    (h : AnscombeCondition μ' X P 𝓕) (hT : AEMeasurable T μ) (hTμ : μ.map T = μ') :
    AnscombeCondition μ (fun i ω => X i (T ω)) P 𝓕 := by
  intro x η hx hη
  obtain ⟨ε, hε, hev⟩ := h x η hx hη
  refine ⟨ε, hε, hev.mono fun a ha => le_trans ?_ ha⟩
  rw [← hTμ]
  exact Measure.le_map_apply hT {ω' | ∃ k : ℕ, |(k : ℝ) - a| ≤ ε * a ∧ ∃ f ∈ 𝓕,
    x < |empProc P f (fun i : Fin k => X i ω') - empProc P f (fun i : Fin a => X i ω')|}

end Transfer

/-! ### i.i.d. observations on a general probability space -/

section General

variable [IsProbabilityMeasure P] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The sequence `ω ↦ (Xᵢ(ω))ᵢ` is measurable. -/
theorem measurable_seq_of_forall (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω (i : ℕ) => X i ω :=
  measurable_pi_iff.2 hX

/-- **The law of an i.i.d. sequence is `P^∞`**: for independent measurable `Xᵢ` with law `P`, the
image of `μ` under `ω ↦ (Xᵢ(ω))ᵢ` is `P^∞`. -/
theorem map_seq_eq_canonLaw (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) : μ.map (fun ω (i : ℕ) => X i ω) = canonLaw P := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hX).1 hind]
  simp_rw [hlaw]

/-- `IsDonsker.exists_canonLaw_blockOsc_le` for i.i.d. observations on a general space. -/
theorem IsDonsker.exists_blockOsc_le_of_iIndep {𝓕 : Set (𝒳 → ℝ)} (hD : IsDonsker P 𝓕)
    (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hlaw : ∀ i, μ.map (X i) = P) {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ m : ℕ in atTop, μ {ω | ∃ j < K,
      ∃ a ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ b ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => X i ω) a -
          centeredPartialSum P f (fun i => X i ω) b|} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hev⟩ := hD.exists_canonLaw_blockOsc_le hFm hx hη
  refine ⟨K, hK, hev.mono fun m hm => le_trans ?_ hm⟩
  rw [← map_seq_eq_canonLaw hX hind hlaw]
  exact Measure.le_map_apply (measurable_seq_of_forall hX).aemeasurable {ω' : ℕ → 𝒳 | ∃ j < K,
      ∃ a ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ b ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => canonSample i ω') a -
          centeredPartialSum P f (fun i => canonSample i ω') b|}

/-- **Theorem 3.6.4** (Donsker random sample size, p. 489) **on a general probability space**:
let `𝓕` be a `P`-Donsker class of measurable functions (`IsDonsker`, p. 130) and `X₀, X₁, …`
i.i.d. with law `P` on `(Ω, μ)`. If the `ℕ`-valued maps `N_n` on `Ω` satisfy `N_n / n → 1` in
outer probability, then `𝔾_{N_n} − 𝔾_n → 0` in outer probability in `ℓ^∞(𝓕)`. -/
theorem IsDonsker.tendstoOuterProb_empProcLInfOf_sub_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {N : ℕ → Ω → ℕ}
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / n - 1|}) atTop (𝓝 0)) :
    TendstoOuterProb μ
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin (N n ω) => X i ω) -
        empProcLInfOf P hD.1 (fun i : Fin n => X i ω)) atTop (fun _ => 0) := by
  have hA : AnscombeCondition μ X P 𝓕 :=
    (hD.anscombeCondition hFm).comp_of_map_eq (measurable_seq_of_forall hX).aemeasurable
      (map_seq_eq_canonLaw hX hind hlaw)
  have hN' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ
      {ω | ε * (id n : ℕ) < |(N n ω : ℝ) - (id n : ℕ)|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hN ε hε).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    congr 1
    ext ω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Set.mem_ofPred_eq, id]
    rw [show (N n ω : ℝ) / n - 1 = ((N n ω : ℝ) - n) / n by field_simp, abs_div,
      abs_of_pos hn', lt_div_iff₀ hn']
  have := distTendstoOuterProb_empProcLInfOf_of_anscombe hA hD.1 tendsto_id hN'
  intro ε hε
  refine (this ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp [dist_eq_norm]

/-- **Rényi mixing of the empirical process of an arbitrary Donsker class on a general
probability space** (Corollary 3.6.3, p. 489, as convergence under every conditional law): for a
nonempty `P`-Donsker class of measurable functions with `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)` and i.i.d.
observations `X₀, X₁, …` with law `P` on `(Ω, μ)`, `𝔾ₙ ⇝ L` under `μ(· | B)` for every
measurable `B ⊆ Ω` with `μ(B) > 0`. The proof is that of `IsDonsker.weakConv_cond_empProcLInfOf`,
with asymptotic tightness transferred by `AsymptoticallyTight.comp_of_map_eq`. -/
theorem IsDonsker.weakConv_cond_empProcLInfOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {B : Set Ω} (hB : MeasurableSet B) (hB0 : μ B ≠ 0) :
    WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => X i ω)) atTop L := by
  classical
  have hTm := (measurable_seq_of_forall hX).aemeasurable (μ := μ)
  have hTμ := map_seq_eq_canonLaw hX hind hlaw
  have hP : μ.map (X 0) = P := hlaw 0
  have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hP]; exact hlaw i⟩
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hD.memLp_two hf (hFm f hf)
  set Y : ℕ → Ω → LInf 𝓕 := fun n p => empProcLInfOf P hD.1 (fun i : Fin n => X i p)
    with hYdef
  set N : ∀ k, (Fin k → 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) := fun k c =>
    multivariateGaussian 0 (empiricalCovMatrix μ X fun j => (c j : 𝒳 → ℝ)) with hNdef
  -- the limit `L` is tight
  have hLt : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf 𝓕), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ L K := by
    have hD' := hD
    obtain ⟨hB', ν, hν, hνt, hw⟩ := hD'
    rw [← hw.unique hL]
    exact hνt
  have hT0 := (hL.asymptoticallyTight_of_isTight hLt).comp_of_map_eq hTm hTμ
  have hT : AsymptoticallyTight (fun _ : ℕ => μ) Y atTop := hT0
  -- the marginals under every conditional law
  have hmarg : ∀ B' : Set Ω, MeasurableSet B' → μ B' ≠ 0 →
      ∀ k (c : Fin k → 𝓕), WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B')
        (fun n p => coordVec c (Y n p)) atTop (N k c) := by
    intro B' hB' hB'0 k c
    have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB'0
    have hBr : μ.real B' ≠ 0 := (ENNReal.toReal_pos hB'0 (measure_ne_top _ _)).ne'
    set 𝓕c : Set (𝒳 → ℝ) := Set.range fun j => (c j : 𝒳 → ℝ) with h𝓕c
    set φ : Fin k → 𝓕c := fun j => ⟨c j, j, rfl⟩ with hφdef
    set G : 𝒳 → ℝ := fun z => ∑ j, |(c j : 𝒳 → ℝ) z| with hGdef
    have hG : ∀ f ∈ 𝓕c, ∀ z, |f z| ≤ G z := by
      rintro _ ⟨j, rfl⟩ z
      exact Finset.single_le_sum (f := fun j => |(c j : 𝒳 → ℝ) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hGi : Integrable G (μ.map (X 0)) := by
      rw [hP]
      exact integrable_finsetSum _ fun j _ => ((hf2 _ (c j).2).integrable one_le_two).abs
    have hFmc : ∀ f ∈ 𝓕c, Measurable f := by
      rintro _ ⟨j, rfl⟩
      exact hFm _ (c j).2
    have hf2c : ∀ f ∈ 𝓕c, MemLp f 2 (μ.map (X 0)) := by
      rintro _ ⟨j, rfl⟩
      rw [hP]
      exact hf2 _ (c j).2
    have hcv : (fun n p => coordVec c (Y n p)) = fun n p =>
        coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p)) := by
      funext n p
      simp only [coordVec, hYdef, empProcLInfOf_apply, empProcLInf_apply, hP]
      rfl
    rw [hcv]
    refine weakConv_of_lipschitz fun f hlip _ c' hc' => ?_
    obtain ⟨Kf, hKf⟩ := hlip
    have hlim := tendsto_setIntegral_coordVec_empProcLInf hX hind hid hFmc hGi hG hf2c φ f hKf
      hB'
    have hfm : ∀ n, Measurable fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) := fun n =>
      f.continuous.measurable.comp (measurable_coordVec_empProcLInf hX hFmc hGi hG φ n)
    have hfb : ∀ n, IsBoundedMap fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) := fun n =>
      ⟨‖f‖, fun ω => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    have e : ∀ n, innerExp (ProbabilityTheory.cond μ B') (fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p)))) =
        (μ.real B')⁻¹ * ∫ p in B', f (coordVec φ
          (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))) ∂μ := fun n => by
      rw [innerExp_eq_integral (hfb n) (hfm n), ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hlim' : Tendsto (fun n => innerExp (ProbabilityTheory.cond μ B') (fun p =>
        f (coordVec φ (empProcLInf (μ.map (X 0)) hGi hG (fun i : Fin n => X i p))))) atTop
        (𝓝 (∫ v, f v ∂(N k c))) := by
      simp_rw [e]
      have := hlim.const_mul (μ.real B')⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hBr, one_mul] at this
    exact hlim'.eventually (lt_mem_nhds hc')
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
  obtain ⟨LB, hLBp, hLBt, hW, hmB⟩ :=
    exists_weakConv_of_asymptoticallyTight N (hT.cond hB hB0) (hmarg B hB hB0)
  have hU0 : μ Set.univ ≠ 0 := by simp
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ Set.univ) :=
    ProbabilityTheory.cond_isProbabilityMeasure hU0
  obtain ⟨L1, hL1p, hL1t, hW1, hm1⟩ :=
    exists_weakConv_of_asymptoticallyTight N (hT.cond MeasurableSet.univ hU0)
      (hmarg Set.univ MeasurableSet.univ hU0)
  rw [ProbabilityTheory.cond_univ] at hW1
  have hLμ := hL.comp_of_map_eq hTm hTμ
  have hL1 : L1 = L := hW1.unique hLμ
  have hEq : LB = L1 := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLBt hL1t fun k c => ?_
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
      integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable, hmB k c g, hm1 k c g]
  rw [← hL1, ← hEq]
  exact hW

/-- **Theorem 3.6.1** (Donsker random sample size, p. 487) **on a general probability space**,
with a random limit `ν`. Let `𝓕` be a nonempty `P`-Donsker class of measurable functions
(`IsDonsker`, p. 130), with `𝔾ₙ ⇝ L` in `ℓ^∞(𝓕)` on `(𝒳^∞, P^∞)`, and let `X₀, X₁, …` be i.i.d.
with law `P` on a probability space `(Ω, μ)`. Let `N_n` be `ℕ`-valued maps on `Ω` with
`N_n / c_n → ν` in outer probability, for a deterministic real sequence `c_n → ∞` and a random
variable `ν` on `Ω` with `P(ν > 0) = 1`. Then `𝔾_{N_n} ⇝ L`.

Relative to the book: `N_n` need not be measurable or positive (`𝔾₀ = 0`), and `c_n` need not
be integer valued. The proof is that of `IsDonsker.weakConv_empProcLInfOf_randomIndex`, with the
block oscillations transferred (`IsDonsker.exists_blockOsc_le_of_iIndep`) and Rényi mixing on `Ω`
(`IsDonsker.weakConv_cond_empProcLInfOf_of_iIndep`). -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {N : ℕ → Ω → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : Ω → ℝ} (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν ω|}) atTop
      (𝓝 0)) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω)) atTop L := by
  classical
  set Gp : ℕ → Ω → LInf 𝓕 := fun k ω => empProcLInfOf P hDon.1
    (fun i : Fin k => X i ω) with hGpdef
  have key : ∀ F : Set (LInf 𝓕), IsClosed F → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, μ {ω | Gp (N n ω) ω ∈ F} ≤
        L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
    intro F hF ρ hρ η hη
    obtain ⟨δ₀, M, hδ₀, hδ₀2, hM1, hE1⟩ := exists_measure_lt_or_lt_le hνm hνpos hη
    set D : ℝ := 3 * M / δ₀ with hDdef
    have hDpos : 0 < D := by positivity
    have hDδ : D * δ₀ = 3 * M := by rw [hDdef]; field_simp
    set x : ℝ := ρ / (4 * √D) with hxdef
    have hsD := Real.sqrt_pos.2 hDpos
    have hx : 0 < x := by positivity
    have hxD : (2 + √2) * x * √D ≤ ρ := by
      have h2 : √2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have : x * √D = ρ / 4 := by rw [hxdef]; field_simp
      rw [mul_assoc, this]
      have := mul_le_mul_of_nonneg_right h2.le (by positivity : (0 : ℝ) ≤ ρ / 4)
      linarith
    obtain ⟨K, hK2, hev⟩ := hDon.exists_blockOsc_le_of_iIndep hFm hX hind hlaw hx hη
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    set h : ℝ := δ₀ / (3 * K) with hhdef
    have hh : 0 < h := by positivity
    have h3hK : 3 * h * K = δ₀ := by rw [hhdef]; field_simp
    have hhδ : h ≤ δ₀ / 2 :=
      div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
    have hhM : h ≤ M := by linarith
    set r : ℕ := ⌊(M - δ₀) / h⌋₊ + 1 with hrdef
    set B : ℕ → Set Ω := fun j => {ω | δ₀ ≤ ν ω ∧ ⌊(ν ω - δ₀) / h⌋₊ = j} with hBdef
    have hBm : ∀ j, MeasurableSet (B j) := fun j =>
      (measurableSet_le measurable_const hνm).inter
        (measurableSet_eq_fun ((hνm.sub_const _).div_const _).nat_floor measurable_const)
    set t : ℕ → ℝ := fun j => δ₀ + j * h with htdef
    have ht0 : ∀ j, δ₀ ≤ t j := fun j => by
      simp only [htdef]
      have : (0 : ℝ) ≤ j * h := by positivity
      linarith
    set a : ℕ → ℕ → ℕ := fun j n => ⌈c n * t j⌉₊ with hadef
    have ha : ∀ j, Tendsto (a j) atTop atTop := fun j =>
      tendsto_nat_ceil_atTop.comp (hc.atTop_mul_const (hδ₀.trans_le (ht0 j)))
    -- each cell: conditional portmanteau
    have hj : ∀ j, ∀ᶠ n in atTop,
        μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) ≤
          μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
      intro j
      by_cases hB0 : μ (B j) = 0
      · refine Eventually.of_forall fun n => ?_
        rw [hB0, zero_mul]
        exact le_of_le_of_eq (measure_mono Set.inter_subset_left) hB0
      · have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
        have hW := hDon.weakConv_cond_empProcLInfOf_of_iIndep hFm hX hind hlaw hL (hBm j) hB0
        have hWa : WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ (B j))
            (fun n ω => Gp (a j n) ω) atTop L := fun f => (hW f).comp (ha j)
        have hls := hWa.limsup_measure_le_of_isClosed (F := Metric.cthickening ρ F)
          Metric.isClosed_cthickening
        have hlt := hls.trans_lt (ENNReal.lt_add_right (measure_ne_top L _)
          (ENNReal.ofReal_pos.2 hη).ne')
        filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
        rw [ProbabilityTheory.cond_apply (hBm j)] at hn
        calc μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})
            = μ (B j) * ((μ (B j))⁻¹ *
                μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 (measure_ne_top _ _), one_mul]
          _ ≤ _ := mul_le_mul_right hn.le _
    have hall := (Filter.eventually_all_finset (Finset.range r)).2 fun j _ => hj j
    have hE2 := (ENNReal.tendsto_nhds_zero.1 (hN h hh)) (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.2 hη)
    have hm : Tendsto (fun n => ⌈2 * M * c n⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (hc.const_mul_atTop (by positivity))
    filter_upwards [hall, hE2, hc.eventually_ge_atTop (1 / h), hm.eventually_ge_atTop m₀]
      with n hn hn2 hcn hmn
    set m : ℕ := ⌈2 * M * c n⌉₊ with hmdef
    have hcpos : 0 < c n := lt_of_lt_of_le (by positivity) hcn
    have hhc : 1 ≤ h * c n := by rwa [div_le_iff₀ hh, mul_comm] at hcn
    have hMc : 1 ≤ M * c n := hhc.trans (mul_le_mul_of_nonneg_right hhM hcpos.le)
    have hm1 : 2 * M * c n ≤ m := Nat.le_ceil _
    have hm2 : (m : ℝ) < 2 * M * c n + 1 := Nat.ceil_lt_add_one (by positivity)
    -- the events
    set E1 : Set Ω := {ω | ν ω < δ₀ ∨ M < ν ω}
    set E2 : Set Ω := {ω | h < |(N n ω : ℝ) / c n - ν ω|}
    set E3 : Set Ω := {ω | ∃ j < K,
      ∃ p ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)),
      ∃ q ∈ Set.Icc (m * j / K) (min m (m * (j + 1) / K)), ∃ f ∈ 𝓕,
        x * √(m : ℝ) < |centeredPartialSum P f (fun i => X i ω) p -
          centeredPartialSum P f (fun i => X i ω) q|}
    have hincl : {ω | Gp (N n ω) ω ∈ F} ⊆ E1 ∪ E2 ∪ E3 ∪
        ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
      simp only [E1, Set.mem_ofPred_eq, not_or, not_lt] at h1
      simp only [E2, Set.mem_ofPred_eq, not_lt] at h2
      simp only [E3, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h3
      obtain ⟨hν1, hν2⟩ := h1
      set j : ℕ := ⌊(ν ω - δ₀) / h⌋₊ with hjdef
      have hνδ : 0 ≤ (ν ω - δ₀) / h := div_nonneg (by linarith) hh.le
      have hjr : j ∈ Finset.range r := by
        refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
        exact div_le_div_of_nonneg_right (by linarith) hh.le
      have hBj : ω ∈ B j := ⟨hν1, rfl⟩
      refine h4 (Set.mem_biUnion hjr ⟨hBj, ?_⟩)
      -- the cell bounds
      have hj1 : (j : ℝ) ≤ (ν ω - δ₀) / h := Nat.floor_le hνδ
      have hj2 : (ν ω - δ₀) / h < j + 1 := Nat.lt_floor_add_one _
      have ht1 : t j ≤ ν ω := by
        simp only [htdef]; rw [le_div_iff₀ hh] at hj1; linarith
      have ht2 : ν ω < t j + h := by
        simp only [htdef]; rw [div_lt_iff₀ hh] at hj2; linarith
      have hNc : |(N n ω : ℝ) - c n * ν ω| ≤ h * c n := by
        have e : (N n ω : ℝ) / c n - ν ω = ((N n ω : ℝ) - c n * ν ω) / c n := by
          field_simp
        rw [e, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos] at h2
        exact h2
      set p : ℕ := N n ω with hpdef
      set q : ℕ := a j n with hqdef
      have hq1 : c n * t j ≤ q := Nat.le_ceil _
      have hq2 : (q : ℝ) < c n * t j + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hcpos.le (hδ₀.le.trans (ht0 j)))
      have hct1 : c n * t j ≤ c n * ν ω := mul_le_mul_of_nonneg_left ht1 hcpos.le
      have hct2 : c n * ν ω ≤ c n * t j + h * c n := by
        have := mul_lt_mul_of_pos_left ht2 hcpos
        linarith
      have hcδ : c n * δ₀ ≤ c n * t j := mul_le_mul_of_nonneg_left (ht0 j) hcpos.le
      have hcM : c n * ν ω ≤ M * c n := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hν2 hcpos.le
      have hhcM : h * c n ≤ M * c n := mul_le_mul_of_nonneg_right hhM hcpos.le
      have e1 := abs_le.1 hNc
      have hqδ : c n * δ₀ ≤ q := hcδ.trans hq1
      have hpq : |(p : ℝ) - q| ≤ q / K := by
        have hKpos : (0 : ℝ) < K := by linarith
        rw [le_div_iff₀ hKpos]
        have hd : |(p : ℝ) - q| ≤ 3 * h * c n := by
          rw [abs_le]; constructor <;> linarith
        calc |(p : ℝ) - q| * K ≤ 3 * h * c n * K := mul_le_mul_of_nonneg_right hd hKpos.le
          _ = c n * δ₀ := by rw [← h3hK]; ring
          _ ≤ q := hqδ
      have hpm : p ≤ m := by
        have : (p : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hqm : q ≤ m := by
        have : (q : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have hq0 : 0 < q := by
        have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqδ
        exact_mod_cast this
      have hmq : (m : ℝ) ≤ D * q := by
        have h1 : D * (c n * δ₀) = 3 * M * c n := by rw [← hDδ]; ring
        have h2 : D * (c n * δ₀) ≤ D * q := mul_le_mul_of_nonneg_left hqδ hDpos.le
        linarith
      refine Metric.mem_cthickening_of_dist_le _ (Gp (N n ω) ω) ρ F hω ?_
      rw [dist_eq_norm]
      refine lp.norm_le_of_forall_le hρ.le fun f => ?_
      have hb : ∀ j' < K, ∀ p' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
          ∀ q' ∈ Set.Icc (m * j' / K) (min m (m * (j' + 1) / K)),
            |centeredPartialSum P f (fun i => X i ω) p' -
              centeredPartialSum P f (fun i => X i ω) q'| ≤ x * √(m : ℝ) :=
        fun j' hj' p' hp' q' hq' => h3 j' hj' p' hp' q' hq' f f.2
      have := abs_empProc_sub_le_of_block hK2 hb hpm hqm hq0 hpq hmq
      simp only [hGpdef, FunLike.coe_sub, Pi.sub_apply, empProcLInfOf_apply, Real.norm_eq_abs]
      rw [abs_sub_comm]
      exact this.trans hxD
    -- the bound
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range r)) B := fun j _ j' _ hjj' =>
      Set.disjoint_left.2 fun ω h1 h2 => hjj' (h1.2.symm.trans h2.2)
    have hsumB : ∑ j ∈ Finset.range r, μ (B j) ≤ 1 := by
      rw [← measure_biUnion_finset hdisj fun j _ => hBm j]
      exact prob_le_one
    calc μ {ω | Gp (N n ω) ω ∈ F}
        ≤ μ (E1 ∪ E2 ∪ E3 ∪
          ⋃ j ∈ Finset.range r, (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F})) :=
          measure_mono hincl
      _ ≤ μ E1 + μ E2 + μ E3 + ∑ j ∈ Finset.range r,
          μ (B j ∩ {ω | Gp (a j n) ω ∈ Metric.cthickening ρ F}) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le _ _))
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          ∑ j ∈ Finset.range r, μ (B j) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) :=
          add_le_add (add_le_add (add_le_add hE1 hn2) (hm₀ m hmn))
            (Finset.sum_le_sum fun j hj => hn j hj)
      _ = ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          (∑ j ∈ Finset.range r, μ (B j)) * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by
          rw [Finset.sum_mul]
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η +
          1 * (L (Metric.cthickening ρ F) + ENNReal.ofReal η) := by gcongr
      _ = L (Metric.cthickening ρ F) + ENNReal.ofReal (4 * η) := by
          rw [one_mul, show (4 : ℝ) * η = η + η + η + η by ring,
            ENNReal.ofReal_add (by positivity) hη.le, ENNReal.ofReal_add (by positivity) hη.le,
            ENNReal.ofReal_add hη.le hη.le]
          ring
  -- the closed-set criterion
  refine weakConv_of_forall_isClosed fun F hF => ENNReal.le_of_forall_pos_le_add
    fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have hth := tendsto_measure_cthickening_of_isClosed (μ := L) ⟨1, one_pos, measure_ne_top _ _⟩
    hF
  have hlt : L F < L F + (ε / 2 : ℝ≥0) :=
    ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hε.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hth.eventually (gt_mem_nhds hlt))
  have hρ : L (Metric.cthickening (δ / 2) F) < L F + (ε / 2 : ℝ≥0) :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hb := key F hF (δ / 2) (half_pos hδ) (ε / 8) (by positivity)
  refine (limsup_le_of_le (h := hb)).trans ?_
  have e : ENNReal.ofReal (4 * ((ε : ℝ) / 8)) = ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show 4 * ((ε : ℝ) / 8) = ((ε / 2 : ℝ≥0) : ℝ) by push_cast; ring, ENNReal.ofReal_coe_nnreal]
  rw [e]
  calc L (Metric.cthickening (δ / 2) F) + ((ε / 2 : ℝ≥0) : ℝ≥0∞)
      ≤ L F + (ε / 2 : ℝ≥0) + (ε / 2 : ℝ≥0) := add_le_add hρ.le le_rfl
    _ = L F + ε := by
        rw [add_assoc, ← ENNReal.coe_add, add_halves]

/-- **Rényi mixing of the sequential empirical process on a general probability space** (the
core of Theorem 3.6.2, pp. 488–489, on `[0, 1] × 𝓕`): for a nonempty `P`-Donsker class of
measurable functions with `ℤₙ ⇝ L` in `ℓ^∞([0, 1] × 𝓕)` on `(𝒳^∞, P^∞)` and i.i.d. observations
with law `P` on `(Ω, μ)`, `ℤₙ ⇝ L` under `μ(· | B)` for every measurable `B` with `μ(B) > 0`. The
proof is that of `IsDonsker.weakConv_cond_seqEmpProcLInfOf`. -/
theorem IsDonsker.weakConv_cond_seqEmpProcLInfOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L)
    {B : Set Ω} (hB : MeasurableSet B) (hB0 : μ B ≠ 0) :
    WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => X i ω)) atTop L := by
  classical
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  have := ProbabilityTheory.cond_isProbabilityMeasure (μ := μ) hB0
  have hBr : μ.real B ≠ 0 := (ENNReal.toReal_pos hB0 (measure_ne_top _ _)).ne'
  set N : ∀ k, (Fin k → Set.Icc (0 : ℝ) 1 × 𝓕) → Measure (EuclideanSpace ℝ (Fin k)) :=
    fun k c => multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2) with hNdef
  obtain ⟨L', hL'p, hL't, hL', hmarg'⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  have hLeq : L' = L := hL'.unique hL
  have hT0 := (hL'.asymptoticallyTight_of_isTight hL't).comp_of_map_eq
    ((measurable_seq_of_forall hX).aemeasurable (μ := μ)) (map_seq_eq_canonLaw hX hind hlaw)
  have hT : AsymptoticallyTight (fun _ : ℕ => ProbabilityTheory.cond μ B)
      (fun n p => seqEmpProcLInfOf P hDon.1 n (fun i => X i p)) atTop := hT0.cond hB hB0
  have hmarg : ∀ k (c : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕),
      WeakConv (fun _ : ℕ => ProbabilityTheory.cond μ B)
        (fun n p => coordVec c (seqEmpProcLInfOf P hDon.1 n (fun i => X i p))) atTop
        (N k c) := by
    intro k c
    set 𝓕c : Set (𝒳 → ℝ) := Set.range fun j => ((c j).2 : 𝒳 → ℝ) with h𝓕c
    set c' : Fin k → Set.Icc (0 : ℝ) 1 × 𝓕c := fun j => ((c j).1, ⟨(c j).2, j, rfl⟩)
      with hc'def
    set G : 𝒳 → ℝ := fun z => ∑ j, |((c j).2 : 𝒳 → ℝ) z| with hGdef
    have hG : ∀ f ∈ 𝓕c, ∀ z, |f z| ≤ G z := by
      rintro _ ⟨j, rfl⟩ z
      exact Finset.single_le_sum (f := fun j => |((c j).2 : 𝒳 → ℝ) z|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hGi : Integrable G P :=
      integrable_finsetSum _ fun j _ => ((hf2 _ (c j).2.2).integrable one_le_two).abs
    have hFmc : ∀ f ∈ 𝓕c, Measurable f := by
      rintro _ ⟨j, rfl⟩
      exact hFm _ (c j).2.2
    have hf2c : ∀ f ∈ 𝓕c, MemLp f 2 P := by
      rintro _ ⟨j, rfl⟩
      exact hf2 _ (c j).2.2
    have hcv : (fun n p => coordVec c (seqEmpProcLInfOf P hDon.1 n (fun i => X i p))) =
        fun n p => coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p)) := rfl
    rw [hcv]
    refine weakConv_of_lipschitz fun f hlip _ a ha => ?_
    obtain ⟨Kf, hKf⟩ := hlip
    have hlim := tendsto_setIntegral_coordVec_seqEmpProcLInf hX hind hlaw hFmc hf2c hGi hG c'
      f hKf hB
    have hfm : ∀ n, Measurable fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))) := fun n =>
      f.continuous.measurable.comp (measurable_toLp_mul_sum (X := X)
        (fun j => range ⌊(n : ℝ) * ((c' j).1 : ℝ)⌋₊) (fun j i _ => hX i)
        (fun j => ((c' j).2 : 𝒳 → ℝ)) (fun j => hFmc _ (c' j).2.2) (fun _ => (√(n : ℝ))⁻¹)
        (fun j => ∫ z, ((c' j).2 : 𝒳 → ℝ) z ∂P))
    have hfb : ∀ n, IsBoundedMap fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))) := fun n =>
      ⟨‖f‖, fun ω => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _⟩
    have e : ∀ n, innerExp (ProbabilityTheory.cond μ B) (fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p)))) =
        (μ.real B)⁻¹ * ∫ p in B, f (coordVec c'
          (seqEmpProcLInf P hGi hG n (fun i => X i p))) ∂μ := fun n => by
      rw [innerExp_eq_integral (hfb n) (hfm n), ProbabilityTheory.cond,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
    have hlim' : Tendsto (fun n => innerExp (ProbabilityTheory.cond μ B) (fun p =>
        f (coordVec c' (seqEmpProcLInf P hGi hG n (fun i => X i p))))) atTop
        (𝓝 (∫ v, f v ∂(N k c))) := by
      simp_rw [e]
      have := hlim.const_mul (μ.real B)⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ hBr, one_mul] at this
    exact hlim'.eventually (lt_mem_nhds ha)
  obtain ⟨LB, hLBp, hLBt, hW, hmargB⟩ := exists_weakConv_of_asymptoticallyTight N hT hmarg
  have hEq : LB = L' := by
    refine measure_eq_of_map_coordVec_eq_of_isTight hLBt hL't fun k c => ?_
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable,
      integral_map (continuous_coordVec c).measurable.aemeasurable
        g.continuous.aestronglyMeasurable, hmargB k c g, hmarg' k c g]
  rw [← hLeq, ← hEq]
  exact hW

/-- **Corollary 3.6.3** (p. 489) **on a general probability space**: for a nonempty `P`-Donsker
class of measurable functions with `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)` and i.i.d. observations with law `P`
on `(Ω, μ)`, `𝔾ₙ` converges stably and mixing to `L`: `E* f(𝔾ₙ) Z → ∫ f dL · E Z` for every
`f ∈ C_b(ℓ^∞(𝓕))` and every bounded measurable `Z` on `Ω` (`StableConv`, §1.15, p. 114). -/
theorem IsDonsker.stableConv_empProcLInfOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => canonSample i ω)) atTop L) :
    StableConv μ mΩ (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => X i ω)) atTop
      (L.prod μ) :=
  stableConv_prod_of_weakConv_cond_self fun _ hB hB0 =>
    hD.weakConv_cond_empProcLInfOf_of_iIndep hFm hX hind hlaw hL hB hB0

/-- **Joint convergence with an independent limit on a general probability space**
(Corollary 3.6.3, p. 489, with Example 1.15.7, p. 118): under the hypotheses of
`IsDonsker.stableConv_empProcLInfOf_of_iIndep`, if `νₙ → ν` in outer probability for a
measurable `ν : Ω → E` into a separable pseudometric space, then `(𝔾ₙ, νₙ) ⇝ L ⊗ (μ ∘ ν⁻¹)`. -/
theorem IsDonsker.weakConv_empProcLInfOf_prodMk_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hD : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hD.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Ω → E} (hν : Measurable ν) {νn : ℕ → Ω → E}
    (hνn : TendstoOuterProb μ νn atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => (empProcLInfOf P hD.1 (fun i : Fin n => X i ω), νn n ω)) atTop
      (L.prod (μ.map ν)) :=
  StableConv.weakConv_prodMk_of_mixing le_rfl (stableConv_prod_of_weakConv_cond le_rfl
    fun _ hB hB0 => hD.weakConv_cond_empProcLInfOf_of_iIndep hFm hX hind hlaw hL hB hB0) hν hνn

/-- Stable and mixing convergence of `ℤₙ` on `[0, 1] × 𝓕` on a general probability space. -/
theorem IsDonsker.stableConv_seqEmpProcLInfOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L) :
    StableConv μ mΩ (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => X i ω)) atTop
      (L.prod μ) :=
  stableConv_prod_of_weakConv_cond_self fun _ hB hB0 =>
    hDon.weakConv_cond_seqEmpProcLInfOf_of_iIndep hFm hX hind hlaw hL hB hB0

/-- Stable and mixing convergence of `ℤₙ` on `[0, M] × 𝓕`, natural `M`, on a general
probability space: along `Mn`, apply `R_M` to `ℤ_{Mn}` on `[0, 1]`. -/
theorem IsDonsker.stableConv_seqEmpProcLInfMOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕))} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hDon.1 n (fun i => canonSample i ω)) atTop L) (M : ℕ) :
    StableConv μ mΩ (fun n ω => seqEmpProcLInfMOf P hDon.1 M n (fun i => X i ω)) atTop
      ((L.map (rescaleTimeLInf M)).prod μ) := by
  have hS := hDon.stableConv_seqEmpProcLInfOf_of_iIndep hFm hX hind hlaw hL
  have hRc := continuous_rescaleTimeLInf (𝓕 := 𝓕) M
  obtain ⟨φ, htend, hid⟩ : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n x,
      rescaleTimeLInf M (seqEmpProcLInfOf P hDon.1 (φ n) x) =
        seqEmpProcLInfMOf P hDon.1 M n x := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exact ⟨id, tendsto_id, fun n x => (seqEmpProcLInfMOf_zero hDon.1 n x _).symm⟩
    · exact ⟨(M * ·), tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hM) tendsto_id,
        rescaleTimeLInf_seqEmpProcLInfOf hDon.1 hM⟩
  intro f Z hZ hZb
  have h := (hS (f.compContinuous ⟨_, hRc⟩) Z hZ hZb).comp htend
  convert h using 1
  · funext n
    simp only [Function.comp_apply, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, hid]
  · have e : (fun p : LInf (Set.Icc (0 : ℝ) 1 × 𝓕) × Ω =>
        (f.compContinuous ⟨_, hRc⟩) p.1 * Z p.2) =
        fun p => f (rescaleTimeLInf M p.1) * Z p.2 := rfl
    rw [e, integral_prod_mul (fun z => f z) Z,
      integral_prod_mul (fun z => f (rescaleTimeLInf M z)) Z,
      integral_map hRc.measurable.aemeasurable f.continuous.aestronglyMeasurable]

/-- **Theorem 3.6.2, stable form, for real `M` on a general probability space** (p. 488 and the
remark on p. 489): for a nonempty `P`-Donsker class of measurable functions and i.i.d.
observations with law `P` on `(Ω, μ)`, the sequential empirical process `ℤₙ` on `[0, M] × 𝓕`
converges stably and mixing to `K ⊗ μ`, `K` the Kiefer–Müller law on `[0, M] × 𝓕`. -/
theorem IsDonsker.stableConv_seqEmpProcLInfRealOf_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K) :
    StableConv μ mΩ (fun n ω => seqEmpProcLInfRealOf P hDon.1 M n (fun i => X i ω)) atTop
      (K.prod μ) := by
  obtain ⟨L, hLp, -, hL, -⟩ := hDon.exists_weakConv_seqEmpProcLInfOf hFm hDon.1
  obtain ⟨-, hKM⟩ := hDon.isKieferMullerLaw_map_restrict hFm hL M
  have hS := hDon.stableConv_seqEmpProcLInfMOf_of_iIndep hFm hX hind hlaw hL (timeCeil M)
  have : IsProbabilityMeasure (L.map (rescaleTimeLInf (𝓕 := 𝓕) (timeCeil M))) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_rescaleTimeLInf _).aemeasurable).2
      inferInstance
  rw [hK.unique hKM]
  exact hS.comp_continuous_prod (continuous_restrictTimeLInf (le_timeCeil M))

/-- **Theorem 3.6.2** (mixing Donsker theorem, p. 488) **for real `M` on a general probability
space**: let `𝓕` be a nonempty `P`-Donsker class of measurable functions (`IsDonsker`, p. 130)
and `X₀, X₁, …` i.i.d. with law `P` on `(Ω, μ)`. Let `M` be real and `K` the Kiefer–Müller law on
`[0, M] × 𝓕` (`IsKieferMullerLaw`; it exists by `IsDonsker.exists_isKieferMullerLaw`). If
`νₙ → ν` in outer probability for a measurable `ν : Ω → E` into a separable pseudometric space,
then `(ℤₙ, νₙ) ⇝ K ⊗ (μ ∘ ν⁻¹)` in `ℓ^∞([0, M] × 𝓕) × E`: the limits are independent. -/
theorem IsDonsker.weakConv_seqEmpProcLInfRealOf_prodMk_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) (M : ℝ)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K)
    {E : Type*} [PseudoMetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ν : Ω → E} (hν : Measurable ν) {νn : ℕ → Ω → E}
    (hνn : TendstoOuterProb μ νn atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => (seqEmpProcLInfRealOf P hDon.1 M n (fun i => X i ω), νn n ω)) atTop
      (K.prod (μ.map ν)) := by
  have := hK.1
  refine StableConv.weakConv_prodMk_of_mixing le_rfl ?_ hν hνn
  rw [trim_eq_self]
  exact hDon.stableConv_seqEmpProcLInfRealOf_of_iIndep hFm hX hind hlaw M hK

end General

/-! ### Non-vacuity with observations not of the form `p.1 i`

The space below is a relabelled product model: `ω ↦ (Xᵢ(ω))ᵢ` is a coordinate projection, hence
perfect. The examples discharge the hypotheses of the general-space theorems outside the form
`p.1 i`; they do not exercise the absence of perfectness. -/

section Examples

/-- On `(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` the shifted coordinates `Xᵢ(x, z) = x_{i+1}` are i.i.d. with
law `Q`; the first coordinate `x₀` and the extra factor `z` are not observed. (The map
`(x, z) ↦ (x_{i+1})ᵢ` is a coordinate projection, so it is perfect.) -/
theorem measurable_iIndepFun_map_succ_fst_canonLaw_prod (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    (∀ i, Measurable fun p : (ℕ → ℝ) × ℝ => p.1 (i + 1)) ∧
      iIndepFun (fun i (p : (ℕ → ℝ) × ℝ) => p.1 (i + 1)) ((canonLaw Q).prod (gaussianReal 0 1))
      ∧ ∀ i, ((canonLaw Q).prod (gaussianReal 0 1)).map (fun p : (ℕ → ℝ) × ℝ => p.1 (i + 1)) =
        Q :=
  ⟨fun i => (measurable_pi_apply (i + 1)).comp measurable_fst,
    (iIndepFun_fst_canonLaw_prod (gaussianReal 0 1)).precomp Nat.succ_injective,
    fun i => map_fst_canonLaw_prod (gaussianReal 0 1) (i + 1)⟩

/-- **Non-vacuity of Theorem 3.6.1 with observations not of the form `p.1 i`**: on
`(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` with the observations `Xᵢ(x, z) = x_{i+1}`, the half-value steps
(a Donsker class under every `Q`, not pointwise separable when `Q` has no atoms), the random
limit `ν = 1 + x₀² + z²` (a function of
unobserved coordinates, not degenerate) and `N_n = ⌊nν⌋`, `𝔾_{N_n} ⇝ L`, the limit of `𝔾ₙ`. -/
theorem weakConv_empProcLInfOf_randomIndex_of_iIndep_halfStepClass (Q : Measure ℝ)
    [IsProbabilityMeasure Q] {L : Measure (LInf halfStepClass)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw Q) (fun n ω => empProcLInfOf Q
      (isDonsker_halfStepClass Q).1 (fun i : Fin n => canonSample i ω)) atTop L) :
    WeakConv (fun _ : ℕ => (canonLaw Q).prod (gaussianReal 0 1))
      (fun n p => empProcLInfOf Q (isDonsker_halfStepClass Q).1
        (fun i : Fin ⌊(n : ℝ) * (1 + p.1 0 ^ 2 + p.2 ^ 2)⌋₊ => p.1 (i + 1))) atTop L := by
  obtain ⟨hX, hind, hlaw⟩ := measurable_iIndepFun_map_succ_fst_canonLaw_prod Q
  refine (isDonsker_halfStepClass Q).weakConv_empProcLInfOf_randomIndex_of_iIndep
    measurable_halfStepClass hX hind hlaw hL tendsto_natCast_atTop_atTop
    (ν := fun p => 1 + p.1 0 ^ 2 + p.2 ^ 2)
    ((measurable_const.add (((measurable_pi_apply 0).comp measurable_fst).pow_const 2)).add
      (measurable_snd.pow_const 2))
    (Eventually.of_forall fun p => by positivity) fun ε hε => ?_
  refine tendsto_measure_lt_abs_of_eventually_le (b := fun n => 1 / (n : ℝ))
    tendsto_one_div_atTop_nhds_zero_nat ?_ hε
  filter_upwards [eventually_gt_atTop 0] with n hn p
  exact abs_natFloor_mul_div_sub_le hn (by positivity)

/-- **Non-vacuity of Theorem 3.6.2 for real `M` with observations not of the form `p.1 i`**:
on `(ℝ^∞ × ℝ, Q^∞ ⊗ N(0, 1))` with the observations `Xᵢ(x, z) = x_{i+1}`, the half-value steps,
`M = 3/2` and `νₙ = ν = z`, `(ℤₙ, z) ⇝ K ⊗ N(0, 1)` with `K` the Kiefer–Müller law on
`[0, 3/2] × halfStepClass`. -/
theorem exists_weakConv_seqEmpProcLInfRealOf_prodMk_of_iIndep_halfStepClass (Q : Measure ℝ)
    [IsProbabilityMeasure Q] :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) (3 / 2) × halfStepClass)),
      IsKieferMullerLaw Q (3 / 2) K ∧
      WeakConv (fun _ : ℕ => (canonLaw Q).prod (gaussianReal 0 1))
        (fun n p => (seqEmpProcLInfRealOf Q (isDonsker_halfStepClass Q).1 (3 / 2) n
          (fun i => p.1 (i + 1)), p.2)) atTop (K.prod (gaussianReal 0 1)) := by
  obtain ⟨hX, hind, hlaw⟩ := measurable_iIndepFun_map_succ_fst_canonLaw_prod Q
  obtain ⟨K, hK⟩ := (isDonsker_halfStepClass Q).exists_isKieferMullerLaw
    measurable_halfStepClass (3 / 2)
  refine ⟨K, hK, ?_⟩
  have h := (isDonsker_halfStepClass Q).weakConv_seqEmpProcLInfRealOf_prodMk_of_iIndep
    measurable_halfStepClass hX hind hlaw (3 / 2) hK measurable_snd
    (νn := fun _ p => p.2) (fun ε hε => by simp [not_lt.2 hε.le])
  rwa [Measure.map_snd_prod, measure_univ, one_smul] at h

end Examples

end EmpiricalProcess
