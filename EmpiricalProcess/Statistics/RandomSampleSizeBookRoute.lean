/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ConvexHullDonsker
import EmpiricalProcess.Statistics.RandomSampleSizeGeneralSpace

/-!
# Random sample size: the book's route on a general space, and the relabelling for general `c_n`

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §3.6.1,
proof of Theorem 3.6.1 (p. 488). The book proves Theorem 3.6.1 in three steps: (1) for
`c_n = n` and `N_n ≤ Mn`, by the continuous mapping theorem applied to
`(ℤₙ, N_n/n) ⇝ (ℤ, ν)` at the random time; (2) for `c_n = n`, by truncating `N_n ∧ Mn`;
(3) for a general deterministic `c_n → ∞`, by relabelling. This file carries out all three steps
for i.i.d. observations on an arbitrary probability space `(Ω, μ)`, with step (3) repaired.

## Main results

* `IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le_of_iIndep`: step (1) on a general `Ω`.
* `IsDonsker.weakConv_empProcLInfOf_randomIndex_natCast_of_iIndep`: step (2) on a general `Ω`.
* `IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep`: **Theorem 3.6.1 by the
  book's relabelling route**, any real `c_n → ∞`, on a general `Ω`; and
  `IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel`, its case in the coordinate-projection
  model `(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`.
* `CoarseTaggedReal.measure_preimage_someFalse_lt` and
  `CoarseTaggedReal.exists_weakConv_randomIndex_relabel`: a probability space on which
  `ω ↦ (Xᵢ(ω))ᵢ` is **not perfect**, and Theorem 3.6.1 on it (a dyadic series Donsker class,
  data-dependent `ν`, `c_n = √n`).

## The relabelling step

The book (p. 488) assumes, after passing to subsequences, that the `c_n` are strictly increasing
integers, sets `N'_k = N_n` if `c_n = k` and `N'_k = kν` if `k` is not a value of `c_n`, and
notes that then `N'_k / k → ν`. Since `kν` is not integer valued, it is not a sample size (a
minor gap). Here `N'_k = ⌈kν⌉` off the range, which gives `|N'_k / k − ν| ≤ 1/k` where `ν > 0`.
The reduction to integers uses
`N_n / ⌈c_n⌉ → ν`, and the passage to subsequences is made through the closed-set criterion
for weak convergence (Theorem 1.3.4 (iii), p. 17).

## Hypotheses and deviations

`𝓕` is a nonempty `P`-Donsker class in the book's sense (`IsDonsker`, p. 130) with measurable
members; the `Xᵢ : Ω → 𝒳` are measurable, independent, with law `P`; nothing else is assumed of
`Ω`. The `N_n` need not be measurable or positive (`𝔾₀ = 0`), `c_n` need not be integer
valued, and convergence of `N_n / c_n` is in outer probability; `ν` is measurable with
`P(ν > 0) = 1`. The limit `L` is that of `𝔾ₙ` on `(𝒳^∞, P^∞)`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

/-! ### Two elementary estimates for the relabelling -/

section Estimates

/-- Replacing a positive real `c` by `⌈c⌉`: `|a/⌈c⌉ − v| ≤ |a/c − v| + |v|/c`. -/
private theorem abs_div_natCeil_sub_le {c : ℝ} (hc : 0 < c) (a v : ℝ) :
    |a / ⌈c⌉₊ - v| ≤ |a / c - v| + |v| / c := by
  set c' : ℝ := (⌈c⌉₊ : ℝ) with hc'def
  have h1 : c ≤ c' := Nat.le_ceil c
  have h2 : c' < c + 1 := Nat.ceil_lt_add_one hc.le
  have hc'0 : 0 < c' := hc.trans_le h1
  have e : a / c' - v = c / c' * (a / c - v) - (c' - c) / c' * v := by
    field_simp
    ring
  rw [e]
  have hA : |c / c' * (a / c - v)| ≤ |a / c - v| := by
    rw [abs_mul, abs_of_pos (div_pos hc hc'0)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hc'0).2 h1)
  have hB : |(c' - c) / c' * v| ≤ |v| / c := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.2 h1) hc'0.le), div_mul_eq_mul_div,
      div_le_div_iff₀ hc'0 hc]
    have h3 : (c' - c) * c ≤ c' := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg v)
    nlinarith [abs_nonneg v]
  exact (abs_sub _ _).trans (add_le_add hA hB)

/-- A real `v ≥ 0` and `k > 0` give `|⌈kv⌉/k − v| ≤ 1/k`. -/
private theorem abs_natCeil_mul_div_sub_le {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 ≤ v) :
    |(⌈(k : ℝ) * v⌉₊ : ℝ) / k - v| ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ (k : ℝ) * v := by positivity
  have h1 : (k : ℝ) * v ≤ ⌈(k : ℝ) * v⌉₊ := Nat.le_ceil _
  have h2 : (⌈(k : ℝ) * v⌉₊ : ℝ) < k * v + 1 := Nat.ceil_lt_add_one h0
  rw [show (⌈(k : ℝ) * v⌉₊ : ℝ) / k - v = ((⌈(k : ℝ) * v⌉₊ : ℝ) - k * v) / k by field_simp,
    abs_div, abs_of_pos hk', div_le_div_iff_of_pos_right hk', abs_le]
  constructor <;> linarith

/-- If `N_n / c_n → ν` in outer probability with `c_n → ∞`, then also `N_n / ⌈c_n⌉ → ν`. -/
private theorem tendsto_measure_lt_abs_div_natCeil_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {N : ℕ → Ω → ℕ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {ν : Ω → ℝ} (hνm : Measurable ν)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / c n - ν ω|}) atTop
      (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε < |(N n ω : ℝ) / ⌈c n⌉₊ - ν ω|}) atTop (𝓝 0) := by
  have htail : Tendsto (fun t : ℝ => μ {ω | t < |ν ω|}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun t : ℝ => {ω | t < |ν ω|})
      (fun t => (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp hνm)).nullMeasurableSet)
      (fun s t hst ω (hω : t < |ν ω|) => show s < |ν ω| from hst.trans_lt hω)
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ t : ℝ, {ω | t < |ν ω|}) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω =>
        lt_irrefl _ (show |ν ω| < |ν ω| from Set.mem_iInter.1 hω (|ν ω|))
    rwa [hempty, measure_empty] at h
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  have h2 := htail.comp (Tendsto.const_mul_atTop hε2 hc)
  have h3 := (hN (ε / 2) hε2).add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc.eventually_gt_atTop 0] with n hcn
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change ε < |(N n ω : ℝ) / ⌈c n⌉₊ - ν ω| at hω
  have hb := abs_div_natCeil_sub_le hcn (N n ω) (ν ω)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  have h4 : |ν ω| / c n ≤ ε / 2 := by
    rw [div_le_iff₀ hcn]
    linarith [hcon.2]
  linarith

end Estimates

section BookRouteGeneral

variable [IsProbabilityMeasure P] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → 𝒳}

/-- The core of the book's route on a general probability space, for `1 ≤ M`. -/
private theorem weakConv_randomIndex_of_le_aux_of_iIndep {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕]
    (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P) {M : ℝ} (hM1 : 1 ≤ M)
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hK : IsKieferMullerLaw P M K)
    {N : ℕ → Ω → ℕ} (hNM : ∀ n ω, (N n ω : ℝ) ≤ M * n) {ν : Ω → ℝ} (hνm : Measurable ν)
    (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : TendstoOuterProb μ (fun n ω => (N n ω : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω)) atTop
      (K.map (timeSliceLInf ⟨1, zero_le_one, hM1⟩)) := by
  have hM : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hf2 : ∀ f ∈ 𝓕, MemLp f 2 P := fun f hf => hDon.memLp_two hf (hFm f hf)
  have := hK.1
  have : IsProbabilityMeasure (μ.map ν) :=
    (Measure.isProbabilityMeasure_map_iff hνm.aemeasurable).2 inferInstance
  have hJ := hDon.weakConv_seqEmpProcLInfRealOf_prodMk_of_iIndep hFm hX hind hlaw M hK hνm hN
  have hpos : ∀ᵐ r ∂μ.map ν, 0 < r :=
    (ae_map_iff hνm.aemeasurable (measurableSet_lt measurable_const measurable_id)).2 hνpos
  have hle : ∀ᵐ r ∂μ.map ν, r ≤ M :=
    (ae_map_iff hνm.aemeasurable (measurableSet_le measurable_id measurable_const)).2
      (ae_le_of_tendstoOuterProb_of_le (fun n ω => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simpa using hM.le
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_le_iff₀ hn']
          exact hNM n ω) hN)
  have hmap := hJ.map_of_ae_continuousAt''
    (hK.ae_continuousAt_randomTimeSliceLInf hf2 hM hpos)
  rw [hK.map_prod_randomTimeSliceLInf hf2 hM (hpos.and hle) ⟨1, zero_le_one, hM1⟩ one_pos]
    at hmap
  have e : (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω)) = fun n ω =>
      randomTimeSliceLInf hM.le
        (seqEmpProcLInfRealOf P hDon.1 M n (fun i => X i ω), (N n ω : ℝ) / n) := by
    funext n ω
    exact (randomTimeSliceLInf_seqEmpProcLInfRealOf hDon.1 hM.le (hNM n ω)
      (fun i => X i ω)).symm
  rw [e]
  exact hmap

/-- **Theorem 3.6.1 by the book's route on a general probability space**, under the special
assumptions `c_n = n` and `N_n ≤ Mn` of the first step of the proof (p. 488). Let `𝓕` be a
nonempty `P`-Donsker class of measurable functions (`IsDonsker`, p. 130) with `𝔾ₙ ⇝ L` on
`(𝒳^∞, P^∞)`, and let `X₀, X₁, …` be independent measurable maps with law `P` on a probability
space `(Ω, μ)`. If the `ℕ`-valued maps `N_n` on `Ω` satisfy `N_n ≤ Mn` for a real `M` and
`N_n / n → ν` in outer probability for a random variable `ν` with `P(ν > 0) = 1`, then
`𝔾_{N_n} ⇝ L`, where `𝔾_N = N^{-1/2} ∑_{i < N} (δ_{Xᵢ} − P)`.

The proof is the book's: `(ℤₙ, N_n/n) ⇝ K ⊗ (μ ∘ ν⁻¹)` (Theorem 3.6.2 on `Ω`), the identity
`𝔾_{N_n} = (N_n/n)^{-1/2} ℤₙ(N_n/n, ·)`, the continuous mapping theorem (Theorem 1.3.6) at the
points where the Kiefer–Müller paths are continuous in time, and the law of `ν^{-1/2} ℤ(ν, ·)`
for `ν` independent of `ℤ`. The map `ω ↦ (Xᵢ(ω))ᵢ` need not be perfect, and `N_n` need not be
measurable. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {M : ℝ} {N : ℕ → Ω → ℕ} (hNM : ∀ n ω, (N n ω : ℝ) ≤ M * n) {ν : Ω → ℝ}
    (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : TendstoOuterProb μ (fun n ω => (N n ω : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω)) atTop L := by
  set M' : ℝ := max M 1 with hM'def
  have hM1 : (1 : ℝ) ≤ M' := le_max_right _ _
  obtain ⟨K, hK⟩ := hDon.exists_isKieferMullerLaw hFm M'
  have hNM' : ∀ n ω, (N n ω : ℝ) ≤ M' * n := fun n ω =>
    (hNM n ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have h1 := weakConv_randomIndex_of_le_aux_of_iIndep hDon hFm hX hind hlaw hM1 hK hNM' hνm
    hνpos hN
  have h2 := weakConv_randomIndex_of_le_aux_of_iIndep hDon hFm hX hind hlaw hM1 hK
    (N := fun n _ => n) (fun n _ => le_mul_of_one_le_left (Nat.cast_nonneg _) hM1)
    (ν := fun _ => 1) measurable_const (Eventually.of_forall fun _ => one_pos) (fun ε hε => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [div_self hn', not_lt.2 hε.le])
  have := hK.1
  have : IsProbabilityMeasure (K.map (timeSliceLInf (𝓕 := 𝓕) ⟨1, zero_le_one, hM1⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_timeSliceLInf _).aemeasurable).2
      inferInstance
  have hLΩ := hL.comp_of_map_eq (T := fun ω (i : ℕ) => X i ω)
    (measurable_seq_of_forall hX).aemeasurable (map_seq_eq_canonLaw hX hind hlaw)
  rw [h2.unique hLΩ] at h1
  exact h1

/-- **Theorem 3.6.1 by the book's route with `c_n = n` on a general probability space** (proof
of Theorem 3.6.1, p. 488, second paragraph: the truncation `N_{n,M} = N_n ∧ Mn`). Under the
hypotheses of `IsDonsker.weakConv_empProcLInfOf_randomIndex_of_le_of_iIndep` without the bound
`N_n ≤ Mn`: if `N_n / n → ν` in outer probability for a random variable `ν` with `P(ν > 0) = 1`,
then `𝔾_{N_n} ⇝ L`. Proof: `𝔾_{N_n ∧ mn} ⇝ L` for every `m ≥ 1` by the bounded case, and
`P*(N_n ∧ mn ≠ N_n) ≤ P(ν > m − 1) + P*(|N_n/n − ν| > 1)`, where the last term tends to zero
and `P(ν > m − 1) → 0` as `m → ∞`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_natCast_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
    {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {N : ℕ → Ω → ℕ} {ν : Ω → ℝ} (hνm : Measurable ν) (hνpos : ∀ᵐ ω ∂μ, 0 < ν ω)
    (hN : TendstoOuterProb μ (fun n ω => (N n ω : ℝ) / n) atTop ν) :
    WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω)) atTop L := by
  classical
  have htr : ∀ m : ℕ, 0 < m → WeakConv (fun _ : ℕ => μ)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin (min (N n ω) (m * n)) => X i ω))
      atTop L := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine hDon.weakConv_empProcLInfOf_randomIndex_of_le_of_iIndep hFm hX hind hlaw hL
      (M := m) (fun n ω => ?_) (ν := fun ω => min (ν ω) m) (hνm.min measurable_const) ?_ ?_
    · push_cast
      exact min_le_right _ _
    · filter_upwards [hνpos] with ω hω
      exact lt_min hω hm'
    · intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hN ε hε)
        (fun _ => bot_le) (fun n => measure_mono ?_)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      show ε < dist ((N n ω : ℝ) / n) (ν ω)
      have e : ((min (N n ω) (m * n) : ℕ) : ℝ) / n = min ((N n ω : ℝ) / n) m := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [hm'.le]
        · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          rw [Nat.cast_min, Nat.cast_mul, ← min_div_div_right hn'.le,
            mul_div_cancel_right₀ _ hn'.ne']
      beta_reduce at hω
      rw [e, Real.dist_eq] at hω
      rw [Real.dist_eq]
      refine hω.trans_le ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
      simp
  have htail : Tendsto (fun m : ℕ => μ {ω | (m : ℝ) - 1 < ν ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun m : ℕ => {ω | (m : ℝ) - 1 < ν ω})
      (fun m => (measurableSet_lt measurable_const hνm).nullMeasurableSet)
      (fun i j hij ω (hω : (j : ℝ) - 1 < ν ω) => show (i : ℝ) - 1 < ν ω by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith) ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ m : ℕ, {ω | (m : ℝ) - 1 < ν ω}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (ν ω + 1)
      have := Set.mem_iInter.1 hω m
      simp only [Set.mem_ofPred_eq] at this
      linarith
    rwa [hempty, measure_empty] at h
  refine weakConv_of_forall_isClosed fun F hF => ENNReal.le_of_forall_pos_le_add
    fun ε hε _ => ?_
  set η : ℝ := (ε : ℝ) / 3 with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨m, hmt, hm1⟩ := (((ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη)).and (eventually_gt_atTop 0)).exists
  have hls := (htr m hm1).limsup_measure_le_of_isClosed hF
  have hlt := hls.trans_lt (ENNReal.lt_add_right (measure_ne_top L F)
    (ENNReal.ofReal_pos.2 hη).ne')
  have hE := (ENNReal.tendsto_nhds_zero.1 (hN 1 one_pos)) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.2 hη)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt hlt, hE, eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hincl : {ω | empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω) ∈ F} ⊆
      {ω | empProcLInfOf P hDon.1 (fun i : Fin (min (N n ω) (m * n)) => X i ω) ∈ F} ∪
        {ω | (m : ℝ) - 1 < ν ω} ∪ {ω | 1 < dist ((N n ω : ℝ) / n) (ν ω)} := by
    intro ω (hω : empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω) ∈ F)
    by_cases hNm : N n ω ≤ m * n
    · refine Or.inl (Or.inl ?_)
      show empProcLInfOf P hDon.1 (fun i : Fin (min (N n ω) (m * n)) => X i ω) ∈ F
      rw [min_eq_left hNm]
      exact hω
    · by_cases hν : (m : ℝ) - 1 < ν ω
      · exact Or.inl (Or.inr hν)
      · refine Or.inr ?_
        show 1 < dist ((N n ω : ℝ) / n) (ν ω)
        have h3 : (m : ℝ) * n < N n ω := by exact_mod_cast not_le.1 hNm
        have h4 : (m : ℝ) < (N n ω : ℝ) / n := by rwa [lt_div_iff₀ hn']
        rw [Real.dist_eq]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  calc μ {ω | empProcLInfOf P hDon.1 (fun i : Fin (N n ω) => X i ω) ∈ F}
      ≤ μ {ω | empProcLInfOf P hDon.1 (fun i : Fin (min (N n ω) (m * n)) => X i ω) ∈ F} +
          μ {ω | (m : ℝ) - 1 < ν ω} + μ {ω | 1 < dist ((N n ω : ℝ) / n) (ν ω)} :=
        (measure_mono hincl).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ (L F + ENNReal.ofReal η) + ENNReal.ofReal η + ENNReal.ofReal η :=
        add_le_add (add_le_add h1.le hmt) h2
    _ = L F + ε := by
        rw [add_assoc, add_assoc, ← ENNReal.ofReal_add hη.le hη.le,
          ← ENNReal.ofReal_add hη.le (by positivity),
          show η + (η + η) = (ε : ℝ) by rw [hηdef]; ring, ENNReal.ofReal_coe_nnreal]

/-- **Theorem 3.6.1 by the book's relabelling route on a general probability space** (proof of
Theorem 3.6.1, p. 488, last paragraph). Let `𝓕` be a nonempty `P`-Donsker class of measurable
functions (`IsDonsker`, p. 130) with `𝔾ₙ ⇝ L` on `(𝒳^∞, P^∞)`, and let `X₀, X₁, …` be
independent measurable maps with law `P` on a probability space `(Ω, μ)`. Let `N_n` be
`ℕ`-valued maps on `Ω` with `N_n / c_n → ν` in outer probability, for a deterministic real
sequence `c_n → ∞` and a random variable `ν` with `P(ν > 0) = 1`. Then `𝔾_{N_n} ⇝ L`.

The proof follows the book's reduction of a general `c_n` to `c_n = n`
(`IsDonsker.weakConv_empProcLInfOf_randomIndex_natCast_of_iIndep`) by relabelling, with one
repair. If `𝔾_{N_n} ⇝ L` failed, some closed `F` and `a > L(F)` would have `P*(𝔾_{N_n} ∈ F) > a`
along a subsequence `m_j`, which may be chosen with `k_j = ⌈c_{m_j}⌉` strictly increasing (the
book likewise reduces to integer, strictly increasing `c_n` by passing to subsequences). Put
`N'_k = N_{m_j}` if `k = k_j` and `N'_k = ⌈kν⌉` if `k` is not of this form. The book takes
`N'_k = kν` off the range, which is not integer valued; with `⌈kν⌉`,
`|N'_k / k − ν| ≤ 1/k` off the range when `ν > 0`, so `N'_k / k → ν` in outer probability (using
`N_n / ⌈c_n⌉ → ν`, which follows from `N_n / c_n → ν`). Hence `𝔾_{N'_k} ⇝ L`, and along
`k = k_j` this contradicts `P*(𝔾_{N_{m_j}} ∈ F) > a`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep {𝓕 : Set (𝒳 → ℝ)}
    [Nonempty 𝓕] (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = P)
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
  set G : ℕ → Ω → LInf 𝓕 := fun k ω => empProcLInfOf P hDon.1 (fun i : Fin k => X i ω)
    with hGdef
  have hk : Tendsto (fun n => ⌈c n⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hc
  refine weakConv_of_forall_isClosed fun F hF => ?_
  by_contra hcon
  obtain ⟨a, haL, hal⟩ := exists_between (not_le.1 hcon)
  obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop (frequently_lt_of_lt_limsup (h := hal))
  obtain ⟨ψ, hψ, hkψ⟩ := strictMono_subseq_of_tendsto_atTop (hk.comp hφ.tendsto_atTop)
  set m : ℕ → ℕ := fun j => φ (ψ j) with hmdef
  set q : ℕ → ℕ := fun j => ⌈c (m j)⌉₊ with hqdef
  have hq : StrictMono q := hkψ
  have hm : Tendsto m atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  set N' : ℕ → Ω → ℕ := fun k ω =>
    if h : ∃ j, q j = k then N (m (Nat.find h)) ω else ⌈(k : ℝ) * ν ω⌉₊ with hN'def
  have hN'q : ∀ j ω, N' (q j) ω = N (m j) ω := by
    intro j ω
    have h : ∃ j', q j' = q j := ⟨j, rfl⟩
    rw [hN'def]
    dsimp only
    rw [dite_eq_left h, hq.injective (Nat.find_spec h)]
  have hN'conv : TendstoOuterProb μ (fun k ω => (N' k ω : ℝ) / k) atTop ν := by
    intro ε hε
    have hj := (tendsto_measure_lt_abs_div_natCeil_sub hc hνm hN hε).comp hm
    rw [ENNReal.tendsto_nhds_zero] at hj ⊢
    intro η hη
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hj η hη)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.2 ⟨max (q J) (K₀ + 1), fun k hk => ?_⟩
    by_cases h : ∃ j, q j = k
    · obtain ⟨j, rfl⟩ := h
      have hjJ : J ≤ j := hq.le_iff_le.1 (le_of_max_le_left hk)
      refine le_trans (le_of_eq ?_) (hJ j hjJ)
      show μ _ = μ _
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, hN'q]
      exact Iff.rfl
    · have hkpos : (K₀ : ℝ) + 1 ≤ k := by exact_mod_cast le_of_max_le_right hk
      have hk0 : 0 < k := by
        have : (0 : ℝ) < k := by linarith [(K₀.cast_nonneg : (0 : ℝ) ≤ K₀)]
        exact_mod_cast this
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
      have hkε : 1 / (k : ℝ) < ε := by
        rw [div_lt_iff₀ hk']
        rw [div_lt_iff₀ hε] at hK₀
        nlinarith
      refine le_trans (le_of_eq (measure_mono_null ?_ (ae_iff.1 hνpos))) zero_le
      intro ω (hω : ε < dist ((N' k ω : ℝ) / k) (ν ω))
      show ¬ 0 < ν ω
      intro hν
      have e : N' k ω = ⌈(k : ℝ) * ν ω⌉₊ := by
        rw [hN'def]
        dsimp only
        rw [dite_eq_right h]
      rw [Real.dist_eq, e] at hω
      linarith [abs_natCeil_mul_div_sub_le hk0 hν.le]
  have hW := hDon.weakConv_empProcLInfOf_randomIndex_natCast_of_iIndep hFm hX hind hlaw hL hνm
    hνpos hN'conv
  have hev := eventually_lt_of_limsup_lt ((hW.limsup_measure_le_of_isClosed hF).trans_lt haL)
  obtain ⟨j, hj⟩ := (hq.tendsto_atTop.eventually hev).exists
  have e : {ω | G (N' (q j) ω) ω ∈ F} = {ω | G (N (m j) ω) ω ∈ F} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hN'q]
  have h1 : μ {ω | G (N (m j) ω) ω ∈ F} < a := by
    rw [← e]
    exact hj
  have h2 : a < μ {ω | G (N (m j) ω) ω ∈ F} := hφa (ψ j)
  exact lt_asymm h1 h2

/-- **Theorem 3.6.1 by the book's relabelling route in the coordinate-projection model**
`(𝒳^∞ × 𝒵, P^∞ ⊗ Q)`, with observations the first factor: the special case
`Xᵢ(x, z) = xᵢ` of `IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep`. -/
theorem IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝓕 : Set (𝒳 → ℝ)} [Nonempty 𝓕] (hDon : IsDonsker P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (Q : Measure 𝒵) [IsProbabilityMeasure Q] {L : Measure (LInf 𝓕)} [IsProbabilityMeasure L]
    (hL : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInfOf P hDon.1 (fun i : Fin n => canonSample i ω)) atTop L)
    {N : ℕ → (ℕ → 𝒳) × 𝒵 → ℕ} {c : ℕ → ℝ} (hc : Tendsto c atTop atTop)
    {ν : (ℕ → 𝒳) × 𝒵 → ℝ} (hνm : Measurable ν) (hνpos : ∀ᵐ p ∂(canonLaw P).prod Q, 0 < ν p)
    (hN : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ((canonLaw P).prod Q)
      {p | ε < |(N n p : ℝ) / c n - ν p|}) atTop (𝓝 0)) :
    WeakConv (fun _ : ℕ => (canonLaw P).prod Q)
      (fun n p => empProcLInfOf P hDon.1 (fun i : Fin (N n p) => p.1 i)) atTop L :=
  hDon.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep hFm
    (X := fun i (p : (ℕ → 𝒳) × 𝒵) => p.1 i)
    (fun i => (measurable_pi_apply i).comp measurable_fst) (iIndepFun_fst_canonLaw_prod Q)
    (map_fst_canonLaw_prod Q) hL hc hνm hνpos hN

end BookRouteGeneral

/-! ### Non-vacuity on a probability space whose data map is not perfect -/

section NonPerfect

/-- `ℝ × Bool` with the σ-algebra generated by the first coordinate: the measurable sets are
the `{z | z.1 ∈ B}` for Borel `B ⊆ ℝ`, so the tag `z.2` is invisible to the σ-algebra. -/
def CoarseTaggedReal : Type := ℝ × Bool

instance : MeasurableSpace CoarseTaggedReal :=
  MeasurableSpace.comap (Prod.fst : ℝ × Bool → ℝ) inferInstance

/-- The real coordinate of `CoarseTaggedReal`. -/
def CoarseTaggedReal.val (z : CoarseTaggedReal) : ℝ := Prod.fst (α := ℝ) (β := Bool) z

/-- The tag of `CoarseTaggedReal`. -/
def CoarseTaggedReal.tag (z : CoarseTaggedReal) : Bool := Prod.snd (α := ℝ) (β := Bool) z

/-- The point `(x, b)` of `CoarseTaggedReal`. -/
def CoarseTaggedReal.mk (x : ℝ) (b : Bool) : CoarseTaggedReal := ((x, b) : ℝ × Bool)

theorem CoarseTaggedReal.measurable_val : Measurable CoarseTaggedReal.val :=
  fun t ht => ⟨t, ht, rfl⟩

theorem CoarseTaggedReal.measurable_mk (b : Bool) :
    Measurable fun x : ℝ => CoarseTaggedReal.mk x b := by
  rintro s ⟨t, ht, rfl⟩
  exact ht

/-- The product σ-algebra on `CoarseTaggedReal^∞` is generated by the real coordinates. -/
theorem CoarseTaggedReal.pi_eq_comap :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → CoarseTaggedReal)) =
      MeasurableSpace.comap (fun (x : ℕ → CoarseTaggedReal) i => (x i).val)
        MeasurableSpace.pi := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact iSup_congr fun i => MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace ℝ))
    (f := CoarseTaggedReal.val) (g := fun b : ℕ → CoarseTaggedReal => b i)

/-- The sequences with at least one tag `false`. -/
def CoarseTaggedReal.someFalse : Set (ℕ → CoarseTaggedReal) := {x | ∃ i, (x i).tag = false}

/-- **`someFalse` has outer probability one under every product law**: its only measurable
superset is the whole space, because the product σ-algebra does not see the tags. -/
theorem CoarseTaggedReal.measure_someFalse (P : Measure CoarseTaggedReal)
    [IsProbabilityMeasure P] : canonLaw P CoarseTaggedReal.someFalse = 1 := by
  set S := toMeasurable (canonLaw P) CoarseTaggedReal.someFalse with hSdef
  have hS : MeasurableSet[MeasurableSpace.comap
      (fun (x : ℕ → CoarseTaggedReal) i => (x i).val) MeasurableSpace.pi] S :=
    CoarseTaggedReal.pi_eq_comap ▸ measurableSet_toMeasurable _ _
  obtain ⟨C, -, hC⟩ := hS
  have huniv : S = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx' : (fun i => CoarseTaggedReal.mk (x i).val false) ∈ S :=
      subset_toMeasurable _ _ ⟨0, rfl⟩
    rw [← hC] at hx' ⊢
    exact hx'
  rw [← measure_toMeasurable, ← hSdef, huniv, measure_univ]

variable (Q : Measure ℝ) [IsProbabilityMeasure Q]

/-- The observations `Xᵢ(ω) = (ωᵢ, true)` on `(ℝ^∞, Q^∞)`: independent, measurable, with law
`Q ∘ x ↦ (x, true)`. -/
theorem CoarseTaggedReal.iid_mk_true :
    (∀ i, Measurable fun ω : ℕ → ℝ => CoarseTaggedReal.mk (ω i) true) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) => CoarseTaggedReal.mk (ω i) true) (canonLaw Q) ∧
      ∀ i, (canonLaw Q).map (fun ω : ℕ → ℝ => CoarseTaggedReal.mk (ω i) true) =
        Q.map fun x => CoarseTaggedReal.mk x true := by
  refine ⟨fun i => (CoarseTaggedReal.measurable_mk true).comp (measurable_pi_apply i),
    (iIndepFun_canonSample Q).comp (fun _ x => CoarseTaggedReal.mk x true)
      (fun _ => CoarseTaggedReal.measurable_mk true), fun i => ?_⟩
  rw [show (fun ω : ℕ → ℝ => CoarseTaggedReal.mk (ω i) true) =
      (fun x => CoarseTaggedReal.mk x true) ∘ canonSample i from rfl,
    ← Measure.map_map (CoarseTaggedReal.measurable_mk true) (measurable_canonSample i),
    map_canonSample]

/-- **The data map is not perfect**: for `T(ω) = ((ωᵢ, true))ᵢ` on `(ℝ^∞, Q^∞)` and
`A = someFalse`, `μ*(T⁻¹A) = 0 < 1 = (μ ∘ T⁻¹)*(A)`. A perfect map has
`μ*(T ∈ A) = (μ ∘ T⁻¹)*(A)` for every `A` (van der Vaart and Wellner, 2023, pp. 9–10), so `T`
is not perfect. -/
theorem CoarseTaggedReal.measure_preimage_someFalse_lt :
    canonLaw Q ((fun (ω : ℕ → ℝ) i => CoarseTaggedReal.mk (ω i) true) ⁻¹'
        CoarseTaggedReal.someFalse) <
      ((canonLaw Q).map fun (ω : ℕ → ℝ) i => CoarseTaggedReal.mk (ω i) true)
        CoarseTaggedReal.someFalse := by
  obtain ⟨hX, hind, hlaw⟩ := CoarseTaggedReal.iid_mk_true Q
  have : IsProbabilityMeasure (Q.map fun x => CoarseTaggedReal.mk x true) :=
    (Measure.isProbabilityMeasure_map_iff
      (CoarseTaggedReal.measurable_mk true).aemeasurable).2 inferInstance
  have hempty : ((fun (ω : ℕ → ℝ) i => CoarseTaggedReal.mk (ω i) true) ⁻¹'
      CoarseTaggedReal.someFalse) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨i, hi⟩ => ?_
    exact Bool.noConfusion hi
  rw [hempty, measure_empty, map_seq_eq_canonLaw hX hind hlaw,
    CoarseTaggedReal.measure_someFalse]
  exact zero_lt_one

/-- The dyadic `ℓ¹` series class over the half-lines `{z | z.1 ≤ i}` on `CoarseTaggedReal`. -/
noncomputable def CoarseTaggedReal.dyadicClass : Set (CoarseTaggedReal → ℝ) :=
  l1SeriesClass fun i : ℕ => fun z => (1 / 2 : ℝ) ^ i *
    (CoarseTaggedReal.val ⁻¹' Set.Iic (i : ℝ)).indicator 1 z

theorem CoarseTaggedReal.isDonsker_dyadicClass (P : Measure CoarseTaggedReal)
    [IsProbabilityMeasure P] : IsDonsker P CoarseTaggedReal.dyadicClass :=
  isDonsker_l1SeriesClass_dyadic fun _ =>
    CoarseTaggedReal.measurable_val measurableSet_Iic

theorem CoarseTaggedReal.measurable_of_mem_dyadicClass {h : CoarseTaggedReal → ℝ}
    (hh : h ∈ CoarseTaggedReal.dyadicClass) : Measurable h := by
  obtain ⟨c, -, -, hpt⟩ := hh
  exact measurable_of_tendsto_metrizable (fun N => Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_const.mul (measurable_const.indicator
      (CoarseTaggedReal.measurable_val measurableSet_Iic)))) (tendsto_pi_nhds.2 hpt)

instance CoarseTaggedReal.nonempty_dyadicClass : Nonempty CoarseTaggedReal.dyadicClass :=
  ⟨⟨0, fun _ => 0, by simp, by simp, fun x => by simp⟩⟩

/-- `|⌊cv⌋/c − v| ≤ 1/c` for real `c > 0` and `v ≥ 0`. -/
private theorem abs_natFloor_mul_div_sub_le_real {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 ≤ v) :
    |(⌊c * v⌋₊ : ℝ) / c - v| ≤ 1 / c := by
  have h0 : 0 ≤ c * v := by positivity
  have h1 : (⌊c * v⌋₊ : ℝ) ≤ c * v := Nat.floor_le h0
  have h2 : c * v < ⌊c * v⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [show (⌊c * v⌋₊ : ℝ) / c - v = ((⌊c * v⌋₊ : ℝ) - c * v) / c by field_simp,
    abs_div, abs_of_pos hc, div_le_div_iff_of_pos_right hc, abs_le]
  constructor <;> linarith

/-- **Non-vacuity of the book's relabelling route on a space whose data map is not perfect.**
On `(ℝ^∞, Q^∞)` take the observations `Xᵢ(ω) = (ωᵢ, true)` in `CoarseTaggedReal`, so that
`ω ↦ (Xᵢ(ω))ᵢ` is not perfect (`CoarseTaggedReal.measure_preimage_someFalse_lt`), the
Donsker class `CoarseTaggedReal.dyadicClass`, the data-dependent `ν = 1 + ω₀²`, the non-integer
normalization `c_n = √n` and `N_n = ⌊√n ν⌋`. With `L` the limit of `𝔾ₙ` on the canonical model,
`𝔾_{N_n} ⇝ L` on `(ℝ^∞, Q^∞)`.

The members of `dyadicClass` depend only on the real coordinate. The example shows that the
theorem needs no perfectness hypothesis even when the data map is not perfect; it does not
exhibit a measurability obstruction that a perfectness-based proof would meet. -/
theorem CoarseTaggedReal.exists_weakConv_randomIndex_relabel :
    ∃ L : Measure (LInf CoarseTaggedReal.dyadicClass), IsProbabilityMeasure L ∧
      WeakConv (fun _ : ℕ => canonLaw (Q.map fun x => CoarseTaggedReal.mk x true))
        (fun n ω => empProcLInfOf (Q.map fun x => CoarseTaggedReal.mk x true)
          (CoarseTaggedReal.isDonsker_dyadicClass _).1
          (fun i : Fin n => canonSample i ω)) atTop L ∧
      WeakConv (fun _ : ℕ => canonLaw Q)
        (fun n ω => empProcLInfOf (Q.map fun x => CoarseTaggedReal.mk x true)
          (CoarseTaggedReal.isDonsker_dyadicClass _).1
          (fun i : Fin ⌊Real.sqrt n * (1 + ω 0 ^ 2)⌋₊ => CoarseTaggedReal.mk (ω i) true))
        atTop L := by
  obtain ⟨hX, hind, hlaw⟩ := CoarseTaggedReal.iid_mk_true Q
  have : IsProbabilityMeasure (Q.map fun x => CoarseTaggedReal.mk x true) :=
    (Measure.isProbabilityMeasure_map_iff
      (CoarseTaggedReal.measurable_mk true).aemeasurable).2 inferInstance
  have hDon := CoarseTaggedReal.isDonsker_dyadicClass (Q.map fun x => CoarseTaggedReal.mk x true)
  obtain ⟨hB, L, hLp, -, hL⟩ := hDon
  refine ⟨L, hLp, hL, ?_⟩
  have hc : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine IsDonsker.weakConv_empProcLInfOf_randomIndex_relabel_of_iIndep
    (CoarseTaggedReal.isDonsker_dyadicClass _)
    (fun _ hh => CoarseTaggedReal.measurable_of_mem_dyadicClass hh) hX hind hlaw hL hc
    (ν := fun ω => 1 + ω 0 ^ 2) (measurable_const.add ((measurable_pi_apply 0).pow_const 2))
    (Eventually.of_forall fun ω => by positivity) fun ε hε => ?_
  refine tendsto_measure_lt_abs_of_eventually_le (b := fun n : ℕ => 1 / Real.sqrt n) ?_ ?_ hε
  · exact (tendsto_inv_atTop_zero.comp hc).congr fun n => by simp [one_div]
  · filter_upwards [eventually_gt_atTop 0] with n hn ω
    have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    exact abs_natFloor_mul_div_sub_le_real this (by positivity)

end NonPerfect

end EmpiricalProcess
