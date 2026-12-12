/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosContiguity

/-!
# Fang and Santos (2019): Lemma S.1.1 under Assumption S.1

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Supplementary Appendix, Section S.1: Assumption S.1 (pp. 1–2), Lemma S.1.1
(p. 2) and its proof (pp. 3–4), in particular the step (S.10): "since (S.9) and `{P^n_{n,λ}}`
being contiguous to `{P^n_{n,0}}` imply the support of `G₀ + θ'(λ)` is a (weak) subset of the
support of `G₀`, Assumption S.1 (iii) yields `P(G₀ + θ'(λ) ∈ D₀) = 1`".

`HadamardDirDiff.weakConv_local` (in `Literature/FangSantosLocal.lean`) takes the law of
`G₀ + θ'` concentrated on compacts inside `D₀` as a hypothesis; the contiguity route of
`Literature/FangSantosContiguity.lean` derives it from a joint weak limit with the likelihood
ratio. This file derives it, as the paper does, from contiguity and Assumption S.1 (iii) alone
("`G₀` is tight and its support is included in `D₀`").

## Main declarations

* `Contiguous.exists_isOpen_measure_eq_zero` — the support step: if `Qₙ ◁ Pₙ`, `Xₙ ⇝ L₀` under
  `Pₙ` and `Xₙ ⇝ L₁` under `Qₙ`, a point with an `L₀`-null open neighbourhood has an `L₁`-null
  open neighbourhood (the support of `L₁` lies in the support of `L₀`).
* `exists_isCompact_subset_measure_compl_le_of_support` — a tight measure whose support lies in
  `D₀` (every point outside `D₀` has a null open neighbourhood) is concentrated on compacts
  inside `D₀`.
* `HadamardDirDiff.weakConv_local_of_contiguous_of_support` — **Lemma S.1.1** (and Lemma 3.1)
  under Assumption S.1: contiguity, the convergence of Assumption S.1 (ii) under the null and
  under the local laws, and Assumption S.1 (iii) in the paper's form. An `example` instantiates
  it in the Gaussian location experiment of `Literature/FangSantosContiguity.lean`.

## Conventions

The support condition "the support of `G₀` is included in `D₀`" is written: every `x ∉ D₀` has
an open neighbourhood `U` with `L(U) = 0`, `L` the law of `G₀`. Tightness is
`∀ η > 0, ∃ K compact, L(Kᶜ) ≤ η`. The null laws `Pₙ` are not assumed constant in `n`
(Assumption S.1 (iv) has `P_{n,0}` constant); Assumption S.1 (ii) at `λ = 0` is the null
convergence `r_n(θ̂_n − θ₀) ⇝ G₀` under `Pₙ`, and at `λ` the local convergence
`r_n(θ̂_n − θ_n) ⇝ G₀` under `Qₙ`. As in `HadamardDirDiff.weakConv_local`, Assumption 1 is used
with `φ'` continuous on `D`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

section Support

variable {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D] [OpensMeasurableSpace D]

/-- **The support step of (S.10)** (Fang and Santos (2019), Supplementary Appendix pp. 3–4): if
`Qₙ ◁ Pₙ`, `Xₙ ⇝ L₀` under `Pₙ` and `Xₙ ⇝ L₁` under `Qₙ`, then every point with an `L₀`-null
open neighbourhood has an `L₁`-null open neighbourhood: the support of `L₁` is contained in the
support of `L₀`. -/
theorem Contiguous.exists_isOpen_measure_eq_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] (hQP : Contiguous Q P atTop) {X : ∀ n, Ω n → D}
    {L₀ L₁ : Measure D} [IsFiniteMeasure L₀] [IsProbabilityMeasure L₁]
    (h₀ : WeakConv P X atTop L₀) (h₁ : WeakConv Q X atTop L₁) {x : D} {U : Set D}
    (hU : IsOpen U) (hxU : x ∈ U) (hL₀ : L₀ U = 0) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ L₁ V = 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hxU
  have hr2 : 0 < r / 2 := half_pos hr
  have hFU : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hF0 : L₀ (closedBall x (r / 2)) = 0 := measure_mono_null hFU hL₀
  have hP : Tendsto (fun n => P n {ω | X n ω ∈ closedBall x (r / 2)}) atTop (𝓝 0) := by
    have hls := h₀.limsup_measure_le_of_isClosed (F := closedBall x (r / 2)) isClosed_closedBall
    rw [hF0] at hls
    refine tendsto_order.2 ⟨fun a ha => absurd ha (not_lt_bot), fun a ha => ?_⟩
    exact eventually_lt_of_limsup_lt (lt_of_le_of_lt hls ha)
  have hQ := hQP.tendsto_measure le_rfl _ hP
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self hr2, ?_⟩
  refine le_antisymm ?_ zero_le
  refine (h₁.le_liminf_one_sub_measure_of_isOpen isOpen_ball).trans ?_
  have hle : ∀ n, 1 - Q n {ω | X n ω ∉ ball x (r / 2)} ≤
      Q n {ω | X n ω ∈ closedBall x (r / 2)} := by
    intro n
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = Q n univ := measure_univ.symm
      _ ≤ Q n ({ω | X n ω ∈ closedBall x (r / 2)} ∪ {ω | X n ω ∉ ball x (r / 2)}) := by
          refine measure_mono fun ω _ => ?_
          by_cases hω : X n ω ∈ ball x (r / 2)
          · exact Or.inl (ball_subset_closedBall hω)
          · exact Or.inr hω
      _ ≤ _ := measure_union_le _ _
  calc liminf (fun n => 1 - Q n {ω | X n ω ∉ ball x (r / 2)}) atTop
      ≤ liminf (fun n => Q n {ω | X n ω ∈ closedBall x (r / 2)}) atTop :=
        liminf_le_liminf (Eventually.of_forall hle)
    _ = 0 := hQ.liminf_eq
    _ ≤ 0 := le_rfl

omit [OpensMeasurableSpace D] in
/-- A tight measure whose support lies in `D₀` is concentrated on compacts inside `D₀`: if every
`x ∉ D₀` has an open neighbourhood of measure zero and `L(Kᶜ) ≤ η` for some compact `K`, then
`L(K'ᶜ) ≤ η` for some compact `K' ⊆ D₀`. The set `D₀` need not be measurable. -/
theorem exists_isCompact_subset_measure_compl_le_of_support {L : Measure D} {D₀ : Set D}
    (hsupp : ∀ x ∉ D₀, ∃ U, IsOpen U ∧ x ∈ U ∧ L U = 0)
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η) :
    ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ K ⊆ D₀ ∧ L Kᶜ ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hK, hLK⟩ := htight η hη
  set 𝒰 : Set (Set D) := {U | IsOpen U ∧ L U = 0} with h𝒰
  set N : Set D := ⋃₀ 𝒰 with hN
  have hNo : IsOpen N := isOpen_sUnion fun U hU => hU.1
  -- `L(K ∩ N) = 0`: exhaust `N` by the closed sets `(thickening δ Nᶜ)ᶜ`
  have hC : ∀ m : ℕ, L (K ∩ (thickening (1 / ((m : ℝ) + 1)) Nᶜ)ᶜ) = 0 := by
    intro m
    have hCc : IsCompact (K ∩ (thickening (1 / ((m : ℝ) + 1)) Nᶜ)ᶜ) :=
      hK.inter_right isOpen_thickening.isClosed_compl
    have hcov : K ∩ (thickening (1 / ((m : ℝ) + 1)) Nᶜ)ᶜ ⊆ ⋃ U : 𝒰, (U : Set D) := by
      rintro y ⟨-, hy⟩
      have hyN : y ∈ N := by
        by_contra hyN
        exact hy (self_subset_thickening Nat.one_div_pos_of_nat _ hyN)
      obtain ⟨U, hU, hyU⟩ := mem_sUnion.1 hyN
      exact mem_iUnion.2 ⟨⟨U, hU⟩, hyU⟩
    obtain ⟨t, ht⟩ := hCc.elim_finite_subcover (fun U : 𝒰 => (U : Set D))
      (fun U => U.2.1) hcov
    refine measure_mono_null ht ?_
    exact (measure_biUnion_null_iff t.countable_toSet).2 fun U _ => U.2.2
  have hKN : K ∩ N ⊆ ⋃ m : ℕ, K ∩ (thickening (1 / ((m : ℝ) + 1)) Nᶜ)ᶜ := by
    rintro y ⟨hyK, hyN⟩
    have hy : y ∉ closure Nᶜ := by rw [hNo.isClosed_compl.closure_eq]; exact not_not.2 hyN
    obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z ∈ Nᶜ, ε ≤ dist y z := by
      by_contra hcon
      push Not at hcon
      exact hy (Metric.mem_closure_iff.2 fun ε hε => (hcon ε hε).imp fun z hz => hz)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨m, hyK, fun hyt => ?_⟩
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hyt
    exact absurd (hεN z hz) (not_le.2 (hyz.trans hm))
  have hKN0 : L (K ∩ N) = 0 := measure_mono_null hKN (measure_iUnion_null hC)
  refine ⟨K ∩ Nᶜ, hK.inter_right hNo.isClosed_compl, ?_, ?_⟩
  · rintro x ⟨-, hxN⟩
    by_contra hx
    obtain ⟨U, hU, hxU, hLU⟩ := hsupp x hx
    exact hxN (mem_sUnion.2 ⟨U, ⟨hU, hLU⟩, hxU⟩)
  · calc L (K ∩ Nᶜ)ᶜ ≤ L (Kᶜ ∪ (K ∩ N)) := by
          refine measure_mono fun y hy => ?_
          by_cases hyK : y ∈ K
          · exact Or.inr ⟨hyK, by_contra fun hyN => hy ⟨hyK, hyN⟩⟩
          · exact Or.inl hyK
      _ ≤ L Kᶜ + L (K ∩ N) := measure_union_le _ _
      _ = L Kᶜ := by rw [hKN0, add_zero]
      _ ≤ ENNReal.ofReal η := hLK

end Support

section LemmaS11

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D]
  [BorelSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
  {φ : D → E} {Dφ : Set D} {θ₀ : D} {D₀ : Set D} {φ' : D → E}

/-- **Lemma S.1.1** of Fang and Santos (2019) (Supplementary Appendix p. 2, proof pp. 3–4; the
dependent-data form of Lemma 3.1, p. 394) **under Assumption S.1**: let `Pₙ` be the null laws and
`Qₙ ◁ Pₙ` the local laws (S.1 (iv)), `r_n(θ_n − θ₀) → θ' ∈ D₀` (S.1 (i)),
`r_n(θ̂_n − θ₀) ⇝ G₀` under `Pₙ` and `r_n(θ̂_n − θ_n) ⇝ G₀` under `Qₙ` (S.1 (ii) at `0` and at
`λ`), and `G₀ ∼ L` tight with support in `D₀` (S.1 (iii)). Then, under `Qₙ`,
`r_n(φ(θ̂_n) − φ(θ_n)) ⇝ φ'(G₀ + θ') − φ'(θ')` (display (S.1)). The step (S.10), that
`G₀ + θ'` lies in `D₀`, is derived from contiguity and the support condition, as in the paper.
As in `HadamardDirDiff.weakConv_local`, `φ'` is assumed continuous on all of `D`. -/
theorem HadamardDirDiff.weakConv_local_of_contiguous_of_support
    (hφ : HadamardDirDiff φ Dφ θ₀ D₀ φ') (hφ' : Continuous φ') {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) (hQP : Contiguous Q P atTop) {θs : ℕ → D}
    (hθs : ∀ᶠ n in atTop, θs n ∈ Dφ) {θ' : D} (hθ' : θ' ∈ D₀)
    (hlim : Tendsto (fun n => r n • (θs n - θ₀)) atTop (𝓝 θ'))
    {θh : ∀ n, Ω n → D} (hθh : ∀ n ω, θh n ω ∈ Dφ) {L : Measure D}
    (hnull : WeakConv P (fun n ω => r n • (θh n ω - θ₀)) atTop L)
    (hloc : WeakConv Q (fun n ω => r n • (θh n ω - θs n)) atTop L)
    (htight : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hsupp : ∀ x ∉ D₀, ∃ U, IsOpen U ∧ x ∈ U ∧ L U = 0) :
    WeakConv Q (fun n ω => r n • (φ (θh n ω) - φ (θs n))) atTop
      (L.map fun h => φ' (h + θ') - φ' θ') := by
  have := hloc.isProbabilityMeasure
  set L₁ : Measure D := L.map fun h => h + θ' with hL₁
  have hmeas : Measurable fun h : D => h + θ' := measurable_add_const θ'
  -- (S.9): `r_n(θ̂_n − θ₀) ⇝ G₀ + θ'` under `Qₙ`
  have h9 : WeakConv Q (fun n ω => r n • (θh n ω - θ₀)) atTop L₁ := by
    have h := weakConv_add_const hloc (Y := fun n _ => r n • (θs n - θ₀)) (c := θ')
      (tendsto_measure_dist_const_lt Q hlim)
    have e : (fun n (ω : Ω n) => r n • (θh n ω - θs n) + r n • (θs n - θ₀)) =
        fun n ω => r n • (θh n ω - θ₀) := by
      funext n ω; rw [← smul_add, sub_add_sub_cancel]
    rwa [e] at h
  have : IsProbabilityMeasure L₁ := h9.isProbabilityMeasure
  -- (S.10): the support of `G₀ + θ'` lies in that of `G₀`, hence in `D₀`
  have hsupp₁ : ∀ x ∉ D₀, ∃ U, IsOpen U ∧ x ∈ U ∧ L₁ U = 0 := fun x hx => by
    obtain ⟨U, hU, hxU, hLU⟩ := hsupp x hx
    exact hQP.exists_isOpen_measure_eq_zero hnull h9 hU hxU hLU
  have htight₁ : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧ L₁ Kᶜ ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K, hK, hLK⟩ := htight η hη
    have hKc : IsCompact ((fun h => h + θ') '' K) :=
      hK.image (continuous_id.add continuous_const)
    refine ⟨(fun h => h + θ') '' K, hKc, ?_⟩
    rw [hL₁, Measure.map_apply hmeas hKc.isClosed.measurableSet.compl]
    rw [preimage_compl]
    exact (measure_mono (compl_subset_compl.2 (subset_preimage_image _ K))).trans hLK
  exact hφ.weakConv_local hφ' hr hθs hθ' hlim hθh hloc
    (exists_isCompact_subset_measure_compl_le_of_support hsupp₁ htight₁)

end LemmaS11

/-- Non-vacuity of `HadamardDirDiff.weakConv_local_of_contiguous_of_support` for
`φ(θ) = max{θ, 0}` at `θ₀ = 0` in the Gaussian location experiment (`N(0, 1)` against
`N(t, 1)`, statistic `ω/(n + 1)`, `r_n = n + 1`): the null and local convergences and contiguity
are derived, `G₀ ∼ N(0, 1)` is tight, and `D₀ = ℝ`. -/
example (t : ℝ) :
    WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
      (fun n ω => ((n : ℝ) + 1) • (max (ω / ((n : ℝ) + 1)) 0 - max (t / ((n : ℝ) + 1)) 0))
      atTop ((ProbabilityTheory.gaussianReal 0 1).map fun h => max (h + t) 0 - max t 0) := by
  have hφ := hadamardDirDiff_max_zero 0
  rw [maxZeroDeriv_zero] at hφ
  have hnull : WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => ProbabilityTheory.gaussianReal 0 1)
      (fun n ω => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - 0)) atTop
      (ProbabilityTheory.gaussianReal 0 1) := by
    have h := (weakConv_gaussShift t succ_smul_div_succ).map continuous_fst
    rwa [map_fst_map_logNormalTilt_gaussPair] at h
  have hloc : WeakConv (Ω := fun _ : ℕ => ℝ) (fun _ => gaussShift t)
      (fun n ω => ((n : ℝ) + 1) • (ω / ((n : ℝ) + 1) - t / ((n : ℝ) + 1))) atTop
      (ProbabilityTheory.gaussianReal 0 1) :=
    (contiguous_gaussShift t).weakConv_local_of_leCamLaw_eq (θ₀ := (0 : ℝ))
      (tendsto_succ_smul_div_succ t) (weakConv_gaussShift t succ_smul_div_succ)
      (leCamLaw_gaussPair t)
  exact hφ.weakConv_local_of_contiguous_of_support (φ := fun θ : ℝ => max θ 0)
    (continuous_id.max continuous_const) tendsto_natCast_add_one_atTop (contiguous_gaussShift t)
    (Eventually.of_forall fun _ => trivial) trivial (tendsto_succ_smul_div_succ t)
    (fun _ _ => trivial) hnull hloc
    (fun η hη => (exists_isCompact_measure_compl_le_ofReal _ η hη).imp fun _ hK => hK)
    (fun x hx => absurd trivial hx)

end EmpiricalProcess
