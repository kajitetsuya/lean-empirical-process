/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.Portmanteau
import EmpiricalProcess.Weak.Argmax
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Contiguity and Le Cam's third lemma

van der Vaart and Wellner (2023), §3.11, pp. 549–558.

Nets of probability measures `Pα, Qα` on measurable spaces `Ωα` are indexed by a filter `l` on
an index type `ι`, as for `WeakConv`. A subnet is encoded by a filter `l' ≤ l` (along a subnet
`β ↦ α(β)` a statement about `Xα` holds iff it holds along the image filter, which is `≤ l`);
this encoding is the library's own. Sequences are `l = atTop` on `ℕ`. Outer probabilities are
measures of arbitrary sets, as in `EmpiricalProcess.Weak.Portmanteau`.

The likelihood ratio `dQ/dP` is the Radon–Nikodym density of the `P`-absolutely continuous part
of `Q` (p. 550), which is Mathlib's `Q.rnDeriv P`; `likelihoodRatio Q P` is its real part. It
takes the value `0` where `Q.rnDeriv P = ∞`, a `P`-null set (the library's convention).

## Main declarations

* `Contiguous Q P l` (`Qα ◁ Pα`) and `MutuallyContiguous P Q l` (`Pα ◁▷ Qα`): Definition 3.11.1.
* Theorem 3.11.2: `contiguous_iff_outerProb` ((i) ⇔ (iv)), `contiguous_iff_measure_Ioi`
  ((i) ⇔ (ii)), `contiguous_iff_lintegral_eq_one` ((i) ⇔ (iii)).
* Theorem 3.11.5 (sequences), (i) ⇔ (v): `contiguous_atTop_iff`.
* Example 3.11.6 (log-normality): `contiguous_of_logNormal`.
* Theorem 3.11.7 (Le Cam's third lemma): `Contiguous.leCam_third`, with the limit law
  `leCamLaw M` (`L(B) = E 1_B(X) V`) and the addenda `leCamLaw_eq_zero`,
  `leCamLaw_compl_eq_zero` (separable case), `leCamLaw_isTight` (tight case).
* Lemma 3.11.11 (stated in the book with references only): `LANExpansionStatement`, a `Prop`,
  with the differentiability condition (3.11.10) as `DifferentiableInQuadraticMean`. It is
  proved in `EmpiricalProcess.Statistics.LANDQM` (`lanExpansionStatement`).
* Auxiliary: `Contiguous.exists_eventually_lt` (a uniform form of contiguity used in the proofs
  of (i) ⇒ (ii) and (i) ⇒ (iii), replacing the book's construction of `εα`),
  `exists_weakConv_ultrafilter` (Prohorov's theorem for real maps along ultrafilters, from
  Mathlib's `isCompact_closure_of_isTightMeasureSet`).

## Deviations and gaps

* In (ii) and (iii) of Theorem 3.11.2 the subnets range over nontrivial filters `l' ≤ l`
  (`l'.NeBot`); along the trivial filter every weak convergence holds vacuously.
* (iii) is stated as `∫⁻ ofReal x dν = 1` for the limit law `ν` on `ℝ`, i.e. `EV = 1`; (ii) as
  `L (Ioi 0) = 1`.
* The proofs of (i) ⇒ (ii), (i) ⇒ (iii) and (ii) ⇒ (i), (iii) ⇒ (i) are direct and do not go
  through the auxiliary limit `W` of `dPα/(dPα + dQα)` used in the book (p. 551).
* Le Cam's third lemma is proved for a pseudo-metric space `D` with the pair `(Xα, dQα/dPα)`
  converging in `D × ℝ`, and the conclusion includes that `L` is a probability measure. The
  book's lower-semicontinuous portmanteau step is replaced by the open-set form
  (`WeakConv.le_liminf_one_sub_measure_of_isOpen`) and a staircase approximation of `v ↦ v⁺`.
* Not formalized: Theorem 3.11.5 (ii)–(iv) along subsequences; Example 3.11.8 (normal case) in
  general (its centered case, with the first coordinate in a separable Banach space, is
  `leCamLaw_map_logNormalTilt_eq` in `EmpiricalProcess.DirectionalDelta.Contiguity`);
  Problems 3.11.1–3.11.5 are in `EmpiricalProcess.Statistics.ContiguityExamples`,
  `ContiguityLimitExperiments`, `ChangePointLindeberg`, `ChangePointLindebergArray`,
  `Statistics.LocalPowerExamples` and `IndependenceLocalPower` (3.11.4–3.11.5 in the readings stated
  there).
* Theorem 3.11.9 (log likelihood ratios in `[−∞, ∞]`) is in
  `EmpiricalProcess.Statistics.ContiguityLogLikelihood`.
* Theorem 3.11.12, first assertion: `weakConv_empProc_of_lan` and `weakConv_empProc_of_dqm` in
  `EmpiricalProcess.Statistics.ContiguousAlternatives`, and
  `weakConv_empProc_of_differentiableInQuadraticMean` in `EmpiricalProcess.Statistics.LANDQM`;
  second assertion: `weakConv_empProc_centered_of_differentiableInQuadraticMean`, and
  Example 3.11.13 (one-sided bounds, and the book's limit under a no-atom condition):
  `tendsto_measure_norm_gt_of_differentiableInQuadraticMean`, both in
  `EmpiricalProcess.Statistics.ContiguousAlternativesCentered`; the no-atom condition for
  `𝔾 ≢ 0`, hence the book's limit in that case, is proved in
  `EmpiricalProcess.Statistics.KolmogorovSmirnovPower`.
* Theorem 3.11.17 is in `EmpiricalProcess.Statistics.ChangePointSequential` (first assertion)
  and `EmpiricalProcess.Statistics.ChangePointCentered` (second assertion); Lemma 3.11.16 is in
  `EmpiricalProcess.Statistics.LANTriangular` and Example 3.11.18 in
  `EmpiricalProcess.Statistics.ChangePointAlternatives` and `ChangePointSequential`.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

section Def

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **Contiguity** (Definition 3.11.1, p. 549): `Qα ◁ Pα` if `Pα(Aα) → 0` along a subnet implies
`Qα(Aα) → 0` along this subnet, for all measurable `Aα`. Subnets are filters `l' ≤ l`. -/
def Contiguous (Q P : ∀ i, Measure (Ω i)) (l : Filter ι) : Prop :=
  ∀ l' ≤ l, ∀ A : ∀ i, Set (Ω i), (∀ i, MeasurableSet (A i)) →
    Tendsto (fun i => P i (A i)) l' (𝓝 0) → Tendsto (fun i => Q i (A i)) l' (𝓝 0)

/-- **Two-sided contiguity** `Pα ◁▷ Qα` (Definition 3.11.1, p. 549): `Pα ◁ Qα` and `Qα ◁ Pα`. -/
def MutuallyContiguous (P Q : ∀ i, Measure (Ω i)) (l : Filter ι) : Prop :=
  Contiguous Q P l ∧ Contiguous P Q l

variable {P Q : ∀ i, Measure (Ω i)} {l : Filter ι}

/-- Contiguity extends to arbitrary (non-measurable) sets, with outer probabilities: the sets
may be replaced by measurable hulls for `Pα + Qα`. -/
theorem Contiguous.tendsto_measure [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]
    (h : Contiguous Q P l) {l' : Filter ι} (hl' : l' ≤ l) (A : ∀ i, Set (Ω i))
    (hA : Tendsto (fun i => P i (A i)) l' (𝓝 0)) :
    Tendsto (fun i => Q i (A i)) l' (𝓝 0) := by
  have hfin : ∀ i, (P i + Q i) (A i) ≠ ∞ := fun i => measure_ne_top _ _
  have hP : ∀ i, P i (toMeasurable (P i + Q i) (A i)) = P i (A i) := fun i => by
    simpa using Measure.measure_toMeasurable_add_inter_left MeasurableSet.univ (hfin i)
  have hQ : ∀ i, Q i (toMeasurable (P i + Q i) (A i)) = Q i (A i) := fun i => by
    simpa using Measure.measure_toMeasurable_add_inter_right MeasurableSet.univ (hfin i)
  have := h l' hl' (fun i => toMeasurable (P i + Q i) (A i))
    (fun i => measurableSet_toMeasurable _ _) (by simpa only [hP] using hA)
  simpa only [hQ] using this

/-- **Theorem 3.11.2, (i) ⇔ (iv)** (p. 550): `Qα ◁ Pα` iff for all maps `Tα : Ωα → ℝ`,
`Tα → 0` in outer `Pα`-probability along a subnet implies `Tα → 0` in outer `Qα`-probability
along it. -/
theorem contiguous_iff_outerProb [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)] :
    Contiguous Q P l ↔ ∀ l' ≤ l, ∀ T : ∀ i, Ω i → ℝ,
      (∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε < |T i ω|}) l' (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i => Q i {ω | ε < |T i ω|}) l' (𝓝 0) := by
  constructor
  · intro h l' hl' T hT ε hε
    exact h.tendsto_measure hl' _ (hT ε hε)
  · intro h l' hl' A hA hPA
    have hset : ∀ i, {ω | (1 / 2 : ℝ) < |(A i).indicator (fun _ => (1 : ℝ)) ω|} = A i := by
      intro i; ext ω
      by_cases hω : ω ∈ A i
      · simp [hω]; norm_num
      · simp [hω]
    have := h l' hl' (fun i => (A i).indicator fun _ => (1 : ℝ)) (fun ε hε => ?_) (1 / 2)
      (by norm_num)
    · simpa only [hset] using this
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPA (fun _ => zero_le)
        fun i => measure_mono fun ω hω => ?_
      by_contra hn
      simp [hn] at hω
      linarith [hω]

/-- A uniform form of contiguity (used in place of the book's construction of `εα` in the proof
of Theorem 3.11.2 (i) ⇒ (ii), p. 550): if `Qα ◁ Pα` and `Aₖ,α` decreases in `k` with
`Pα(Aₖ,α) ≤ εₖ → 0` eventually, then for every `δ > 0` some `k` has `Qα(Aₖ,α) < δ`
eventually. -/
theorem Contiguous.exists_eventually_lt [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (Q i)] (h : Contiguous Q P l)
    (A : ℕ → ∀ i, Set (Ω i)) (hA : ∀ k i, MeasurableSet (A k i))
    (hanti : ∀ i, Antitone fun k => A k i) (ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (hP : ∀ k, ∀ᶠ i in l, P i (A k i) ≤ ε k) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ k, ∀ᶠ i in l, Q i (A k i) < δ := by
  classical
  by_contra hcon
  push Not at hcon
  have hfreq : ∀ k, ∃ᶠ i in l, δ ≤ Q i (A k i) := hcon
  set S : ℕ → Set ι := fun k => {i | δ ≤ Q i (A k i)} with hS
  have hSanti : Antitone S := fun j k hjk i (hi : δ ≤ Q i (A k i)) =>
    hi.trans (measure_mono (hanti i hjk))
  set l' : Filter ι := ⨅ k, l ⊓ 𝓟 (S k) with hl'
  have hdir : Directed (· ≥ ·) fun k => l ⊓ 𝓟 (S k) := by
    refine Antitone.directed_ge fun j k hjk => ?_
    exact inf_le_inf_left _ (principal_mono.2 (hSanti hjk))
  have hne : l'.NeBot := iInf_neBot_of_directed' hdir fun k => frequently_iff_neBot.1 (hfreq k)
  have hl'l : l' ≤ l := iInf_le_of_le 0 inf_le_left
  have hSev : ∀ k, ∀ᶠ i in l', i ∈ S k := fun k =>
    mem_iInf_of_mem k (mem_inf_of_right (mem_principal_self _))
  -- the diagonal sets
  set B : ∀ i, Set (Ω i) := fun i =>
    if hall : ∀ k, i ∈ S k then ⋂ k, A k i
    else if (Nat.find (not_forall.1 hall)) = 0 then ∅
    else A (Nat.find (not_forall.1 hall) - 1) i with hB
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i
    simp only [hB]
    split_ifs
    · exact MeasurableSet.iInter fun k => hA k i
    · exact MeasurableSet.empty
    · exact hA _ i
  have hBsub : ∀ k i, i ∈ S k → B i ⊆ A k i := by
    intro k i hik
    simp only [hB]
    split_ifs with hall h0
    · exact iInter_subset _ k
    · exact empty_subset _
    · refine hanti i ?_
      have : k < Nat.find (not_forall.1 hall) := by
        by_contra hk
        exact Nat.find_spec (not_forall.1 hall) (hSanti (not_lt.1 hk) hik)
      omega
  have hBQ : ∀ i, i ∈ S 0 → δ ≤ Q i (B i) := by
    intro i hi0
    simp only [hB]
    split_ifs with hall h0
    · have hlim := tendsto_measure_iInter_atTop (μ := Q i) (s := fun k => A k i)
        (fun k => (hA k i).nullMeasurableSet) (hanti i) ⟨0, measure_ne_top _ _⟩
      exact ge_of_tendsto' hlim fun k => hall k
    · exact absurd (h0 ▸ Nat.find_spec (not_forall.1 hall)) (not_not.2 hi0)
    · have := Nat.find_min (not_forall.1 hall) (show Nat.find (not_forall.1 hall) - 1 <
        Nat.find (not_forall.1 hall) by omega)
      exact not_not.1 this
  -- `P(B) → 0` along `l'`
  have hPB : Tendsto (fun i => P i (B i)) l' (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨k, hk⟩ := (((tendsto_order.1 hε).2 η hη).and (Filter.eventually_ge_atTop 0)).exists
    filter_upwards [hSev k, hl'l (hP k)] with i hik hPk
    exact (measure_mono (hBsub k i hik)).trans (hPk.trans hk.1.le)
  have hQB := h l' hl'l B hBm hPB
  obtain ⟨i, hi1, hi2⟩ := (((tendsto_order.1 hQB).2 δ hδ).and (hSev 0)).exists
  exact absurd (hBQ i hi2) (not_le.2 hi1)

end Def

section Seq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}

/-- **Theorem 3.11.5, (i) ⇔ (v)** (p. 551): for sequences, `Qₙ ◁ Pₙ` iff `Pₙ(Aₙ) → 0` implies
`Qₙ(Aₙ) → 0` (no subsequences needed). -/
theorem contiguous_atTop_iff [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)] :
    Contiguous Q P atTop ↔ ∀ A : ∀ n, Set (Ω n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => P n (A n)) atTop (𝓝 0) → Tendsto (fun n => Q n (A n)) atTop (𝓝 0) := by
  classical
  refine ⟨fun h A hA hP => h atTop le_rfl A hA hP, fun h l' hl' A hA hPA => ?_⟩
  by_contra hcon
  rw [ENNReal.tendsto_nhds_zero] at hcon
  push Not at hcon
  obtain ⟨δ, hδ, hfr⟩ := hcon
  have hfr' : ∀ k : ℕ, ∃ᶠ n in atTop, δ < Q n (A n) ∧ P n (A n) ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    have hk := (ENNReal.tendsto_nhds_zero.1 hPA) ((k : ℝ≥0∞) + 1)⁻¹ (by simp)
    exact ((hfr.and_eventually hk).filter_mono hl').mono fun n hn => ⟨hn.1, hn.2⟩
  obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hfr'
  set B : ∀ n, Set (Ω n) := fun n => if hn : ∃ k, φ k = n then A n else ∅ with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => by
    simp only [hB]; split_ifs
    · exact hA n
    · exact MeasurableSet.empty
  have hPB : Tendsto (fun n => P n (B n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨K, hK⟩ := ENNReal.exists_inv_nat_lt hη.ne'
    filter_upwards [eventually_ge_atTop (φ K)] with n hn
    simp only [hB]
    split_ifs with hex
    · obtain ⟨k, rfl⟩ := hex
      have hKk : K ≤ k := hφ.le_iff_le.1 hn
      refine (hφP k).2.trans ?_
      calc ((k : ℝ≥0∞) + 1)⁻¹ ≤ (K : ℝ≥0∞)⁻¹ := by
            gcongr; exact le_trans (by exact_mod_cast hKk) le_self_add
        _ ≤ η := hK.le
    · simp
  have hQB := (h B hBm hPB).comp hφ.tendsto_atTop
  have hev := (tendsto_order.1 hQB).2 δ hδ
  obtain ⟨k, hk⟩ := hev.exists
  have hBk : B (φ k) = A (φ k) := by simp [hB]
  simp only [Function.comp, hBk] at hk
  exact absurd (hφP k).1 (not_lt.2 hk.le)

end Seq

section LR

variable {α : Type*} [MeasurableSpace α]

/-- The likelihood ratio `dQ/dP` as a real map. -/
noncomputable def likelihoodRatio (Q P : Measure α) (ω : α) : ℝ := (Q.rnDeriv P ω).toReal

theorem measurable_likelihoodRatio (Q P : Measure α) : Measurable (likelihoodRatio Q P) :=
  (Measure.measurable_rnDeriv Q P).ennreal_toReal

theorem likelihoodRatio_nonneg (Q P : Measure α) (ω : α) : 0 ≤ likelihoodRatio Q P ω :=
  ENNReal.toReal_nonneg

theorem ofReal_likelihoodRatio_le (Q P : Measure α) (ω : α) :
    ENNReal.ofReal (likelihoodRatio Q P ω) ≤ Q.rnDeriv P ω :=
  ENNReal.ofReal_toReal_le

theorem ofReal_likelihoodRatio_ae_eq (Q P : Measure α) [IsFiniteMeasure Q] :
    ∀ᵐ ω ∂P, ENNReal.ofReal (likelihoodRatio Q P ω) = Q.rnDeriv P ω := by
  filter_upwards [Measure.rnDeriv_lt_top Q P] with ω hω
  exact ENNReal.ofReal_toReal hω.ne

/-- `E_P dQ/dP ≤ 1` (p. 550). -/
theorem lintegral_likelihoodRatio_le_one (Q P : Measure α) [IsProbabilityMeasure Q] :
    ∫⁻ ω, ENNReal.ofReal (likelihoodRatio Q P ω) ∂P ≤ 1 :=
  (lintegral_mono fun ω => ofReal_likelihoodRatio_le Q P ω).trans
    ((Measure.lintegral_rnDeriv_le).trans_eq measure_univ)

/-- Markov's inequality for the likelihood ratio: `P(dQ/dP > c) ≤ 1/c`. -/
theorem measure_lt_likelihoodRatio_le (Q P : Measure α) [IsProbabilityMeasure Q] (c : ℕ) :
    P {ω | (c : ℝ) < likelihoodRatio Q P ω} ≤ (c : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_lintegral₀ (μ := P)
    (Measure.measurable_rnDeriv Q P).aemeasurable (c : ℝ≥0∞)).trans
    ((Measure.lintegral_rnDeriv_le).trans_eq measure_univ))
  gcongr
  intro hω
  refine le_trans ?_ (ofReal_likelihoodRatio_le Q P _)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hω.le

/-- The singular part of `Q` with respect to `P` lives on a `P`-null set `N`, so that
`Q(E) ≤ ∫_E dQ/dP dP + Q(N)`. -/
theorem exists_null_measure_diff_le (Q P : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    ∃ N, MeasurableSet N ∧ P N = 0 ∧ ∀ E, MeasurableSet E →
      Q (E \ N) ≤ ∫⁻ ω in E, ENNReal.ofReal (likelihoodRatio Q P ω) ∂P := by
  have h := Measure.mutuallySingular_singularPart Q P
  obtain ⟨M, hMm, hMs, hMP⟩ : ∃ M, MeasurableSet M ∧ Q.singularPart P M = 0 ∧ P Mᶜ = 0 :=
    ⟨h.nullSet, h.measurableSet_nullSet, h.measure_nullSet, h.measure_compl_nullSet⟩
  refine ⟨Mᶜ, hMm.compl, hMP, fun E hE => ?_⟩
  rw [sdiff_compl]
  have hEN : MeasurableSet (E ∩ M) := hE.inter hMm
  have h0 : Q.singularPart P (E ∩ M) = 0 := measure_mono_null inter_subset_right hMs
  have hdec : Q (E ∩ M) = Q.singularPart P (E ∩ M) +
      ∫⁻ ω in E ∩ M, Q.rnDeriv P ω ∂P := by
    conv_lhs => rw [Measure.haveLebesgueDecomposition_add Q P]
    rw [_root_.add_apply, withDensity_apply _ hEN]
  rw [hdec, h0, zero_add]
  calc ∫⁻ ω in E ∩ M, Q.rnDeriv P ω ∂P
      = ∫⁻ ω in E ∩ M, ENNReal.ofReal (likelihoodRatio Q P ω) ∂P :=
        (setLIntegral_congr_fun_ae hEN ((ofReal_likelihoodRatio_ae_eq Q P).mono
          fun ω hω _ => hω.symm))
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- The singular part of `Q` with respect to `P` lives on a `P`-null set `N`, so that
`Q(E) ≤ ∫_E dQ/dP dP + Q(N)`. -/
theorem exists_null_measure_le (Q P : Measure α) [IsFiniteMeasure Q] [IsFiniteMeasure P] :
    ∃ N, MeasurableSet N ∧ P N = 0 ∧ ∀ E, MeasurableSet E →
      Q E ≤ ∫⁻ ω in E, ENNReal.ofReal (likelihoodRatio Q P ω) ∂P + Q N := by
  obtain ⟨N, hNm, hN0, hN⟩ := exists_null_measure_diff_le Q P
  refine ⟨N, hNm, hN0, fun E hE => ?_⟩
  calc Q E ≤ Q (E \ N ∪ N) := measure_mono fun ω hω => by
        by_cases h : ω ∈ N
        · exact Or.inr h
        · exact Or.inl ⟨hω, h⟩
    _ ≤ Q (E \ N) + Q N := measure_union_le _ _
    _ ≤ _ := by gcongr; exact hN E hE

end LR

/-- Truncation `x ↦ min(x⁺, c)` as a bounded continuous map into `ℝ≥0`. -/
noncomputable def truncNN (c : ℝ≥0) : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (Real.toNNReal x) c, continuous_real_toNNReal.min continuous_const⟩ c
    fun x y => by
      simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right _ _)
        (NNReal.coe_nonneg _) (by exact_mod_cast min_le_right _ _)

theorem truncNN_apply (c : ℝ≥0) (x : ℝ) : truncNN c x = min (Real.toNNReal x) c := rfl

theorem coe_truncNN_le (c : ℝ≥0) (x : ℝ) : ((truncNN c x : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal x := by
  rw [truncNN_apply, ENNReal.ofReal]
  exact ENNReal.coe_le_coe.2 (min_le_left _ _)

theorem iSup_coe_truncNN (x : ℝ) :
    ⨆ k : ℕ, ((truncNN k x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x := by
  refine le_antisymm (iSup_le fun k => coe_truncNN_le _ x) ?_
  obtain ⟨k, hk⟩ := exists_nat_ge (Real.toNNReal x)
  refine le_iSup_of_le k ?_
  rw [truncNN_apply, min_eq_left hk, ENNReal.ofReal]

theorem iSup_lintegral_truncNN {E : Type*} [MeasurableSpace E] (ν : Measure E) {π : E → ℝ}
    (hπ : Measurable π) :
    ⨆ k : ℕ, ∫⁻ e, ((truncNN k (π e) : ℝ≥0) : ℝ≥0∞) ∂ν = ∫⁻ e, ENNReal.ofReal (π e) ∂ν := by
  rw [← lintegral_iSup]
  · simp only [iSup_coe_truncNN]
  · intro k
    exact ((truncNN k).continuous.measurable.comp hπ).coe_nnreal_ennreal
  · intro j k hjk e
    simp only [truncNN_apply]
    exact ENNReal.coe_le_coe.2 (min_le_min_left _ (by exact_mod_cast hjk))

section Ratio

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

/-- **Theorem 3.11.2, (i) ⇒ (iii)** (p. 550), in a form also used for Le Cam's third lemma: if
`Qα ◁ Pα` and `Yα ⇝ ν` under `Pα` along a subnet, where `π(Yα) = dQα/dPα` for a continuous
`π`, then `E π(Y) = 1` for `Y ~ ν`. -/
theorem Contiguous.lintegral_ofReal_eq_one (h : Contiguous Q P l) {l' : Filter ι}
    (hl' : l' ≤ l) [l'.NeBot] {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Y : ∀ i, Ω i → E} {π : E → ℝ} (hπ : Continuous π)
    (hY : ∀ i ω, π (Y i ω) = likelihoodRatio (Q i) (P i) ω) {ν : Measure E}
    [IsProbabilityMeasure ν] (hconv : WeakConv P Y l' ν) :
    ∫⁻ e, ENNReal.ofReal (π e) ∂ν = 1 := by
  set V := fun i => likelihoodRatio (Q i) (P i)
  have hlim : ∀ k : ℕ, Tendsto (fun i => ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i) l'
      (𝓝 (∫⁻ e, ((truncNN k (π e) : ℝ≥0) : ℝ≥0∞) ∂ν)) := by
    intro k
    have := hconv.tendsto_outerLIntegral ((truncNN k).compContinuous ⟨π, hπ⟩)
    refine this.congr fun i => ?_
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hY]
    exact outerLIntegral_of_measurable
      ((truncNN k).continuous.measurable.comp (measurable_likelihoodRatio _ _)).coe_nnreal_ennreal
  refine le_antisymm ?_ ?_
  · rw [← iSup_lintegral_truncNN ν hπ.measurable]
    refine iSup_le fun k => le_of_tendsto' (hlim k) fun i => ?_
    exact (lintegral_mono fun ω => coe_truncNN_le _ _).trans
      (lintegral_likelihoodRatio_le_one _ _)
  · choose N hNm hN0 hNle using fun i => exists_null_measure_le (Q i) (P i)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hδ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨k, hk⟩ := h.exists_eventually_lt (fun k i => {ω | (k : ℝ) < V i ω} ∪ N i)
      (fun k i => (measurableSet_lt measurable_const (measurable_likelihoodRatio _ _)).union
        (hNm i))
      (fun i j k hjk => union_subset_union_left _ fun ω (hω : (k : ℝ) < V i ω) =>
        lt_of_le_of_lt (show (j : ℝ) ≤ k by exact_mod_cast hjk) hω)
      (fun k => (k : ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero
      (fun k => Eventually.of_forall fun i => (measure_union_le _ _).trans (by
        rw [hN0 i, add_zero]; exact measure_lt_likelihoodRatio_le _ _ k)) hδ
    have hev : ∀ᶠ i in l', 1 ≤ ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i + ε := by
      filter_upwards [hl' hk] with i hi
      set F := {ω | V i ω ≤ k}
      have hF : MeasurableSet F := measurableSet_le (measurable_likelihoodRatio _ _)
        measurable_const
      have h1 : ∫⁻ ω in F, ENNReal.ofReal (V i ω) ∂P i ≤
          ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i := by
        refine le_trans ?_ (setLIntegral_le_lintegral F _)
        refine setLIntegral_mono ((truncNN k).continuous.measurable.comp
          (measurable_likelihoodRatio _ _)).coe_nnreal_ennreal fun ω hω => ?_
        rw [truncNN_apply, min_eq_left (by
          rw [Real.toNNReal_le_iff_le_coe]; exact hω), ENNReal.ofReal]
      have h2 : Q i Fᶜ ≤ Q i ({ω | (k : ℝ) < V i ω} ∪ N i) :=
        measure_mono fun ω hω => Or.inl (not_le.1 (show ¬ (V i ω ≤ k) from hω))
      have h3 : Q i (N i) ≤ Q i ({ω | (k : ℝ) < V i ω} ∪ N i) :=
        measure_mono subset_union_right
      calc (1 : ℝ≥0∞) = Q i F + Q i Fᶜ := by rw [measure_add_measure_compl hF, measure_univ]
        _ ≤ (∫⁻ ω in F, ENNReal.ofReal (V i ω) ∂P i + Q i (N i)) + Q i Fᶜ := by
          gcongr; exact hNle i F hF
        _ ≤ ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i + (ε / 2 + ε / 2) := by
          rw [add_assoc]; gcongr
          · exact h3.trans hi.le
          · exact h2.trans hi.le
        _ = _ := by rw [ENNReal.add_halves]
    have := ge_of_tendsto ((hlim k).add tendsto_const_nhds) hev
    refine this.trans (add_le_add_left ?_ _)
    exact lintegral_mono fun e => coe_truncNN_le _ _

end Ratio

section Stair

/-- Staircase approximation from below: `stair k N v = (k+1)⁻¹ · #{j < N : (j+1)/(k+1) < v}`. -/
noncomputable def stair (k N : ℕ) (v : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range N,
    {v : ℝ | ((j : ℝ) + 1) / ((k : ℝ) + 1) < v}.indicator (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) v

theorem stair_eq (k N : ℕ) (v : ℝ) : stair k N v = ((k : ℝ≥0∞) + 1)⁻¹ *
    ((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) < ((k : ℝ) + 1) * v).card := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [stair, Set.indicator_apply, mem_ofPred_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [div_lt_iff₀ hk, mul_comm v]

theorem ofReal_mul_succ (k : ℕ) (v : ℝ) :
    ENNReal.ofReal (((k : ℝ) + 1) * v) = ((k : ℝ≥0∞) + 1) * ENNReal.ofReal v := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

theorem inv_succ_mul_cancel (k : ℕ) (b : ℝ≥0∞) :
    ((k : ℝ≥0∞) + 1)⁻¹ * (((k : ℝ≥0∞) + 1) * b) = b := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem stair_le (k N : ℕ) (v : ℝ) : stair k N v ≤ ENNReal.ofReal v := by
  rw [stair_eq]
  set x := ((k : ℝ) + 1) * v
  have hsub : (Finset.range N).filter (fun j : ℕ => ((j : ℝ) + 1) < x) ⊆
      Finset.range (⌈x⌉₊ - 1) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have : j + 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hj.2)
    omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_range _).le
  have hx : ((⌈x⌉₊ - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal x := by
    rcases le_or_gt x 0 with hx | hx
    · rw [Nat.ceil_eq_zero.2 hx]; simp
    · rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [Nat.cast_sub h1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hx.le]
  calc ((k : ℝ≥0∞) + 1)⁻¹ *
        (((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) < x).card : ℝ≥0∞)
      ≤ ((k : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal x := by
        gcongr; exact (Nat.cast_le.2 hcard).trans hx
    _ = ENNReal.ofReal v := by rw [ofReal_mul_succ, inv_succ_mul_cancel]

theorem stair_mono (k : ℕ) (v : ℝ) : Monotone fun N => stair k N v := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem ofReal_le_iSup_stair (k : ℕ) (v : ℝ) :
    ENNReal.ofReal v ≤ (⨆ N, stair k N v) + ((k : ℝ≥0∞) + 1)⁻¹ := by
  set x := ((k : ℝ) + 1) * v
  refine le_trans ?_ (add_le_add_left (le_iSup (fun N => stair k N v) ⌈x⌉₊) _)
  rw [stair_eq]
  have hsub : Finset.range (⌈x⌉₊ - 1) ⊆
      (Finset.range ⌈x⌉₊).filter (fun j : ℕ => ((j : ℝ) + 1) < x) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨by omega, ?_⟩
    exact_mod_cast Nat.lt_ceil.1 (show j + 1 < ⌈x⌉₊ by omega)
  have hcard := (Finset.card_range _).symm.le.trans (Finset.card_le_card hsub)
  have hx : ENNReal.ofReal x ≤ ((⌈x⌉₊ - 1 : ℕ) : ℝ≥0∞) + 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
      zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, Nat.cast_zero, zero_add]
      linarith [Nat.ceil_eq_zero.1 h0]
    · rw [Nat.cast_sub h0, Nat.cast_one]
      linarith [Nat.le_ceil x]
  calc ENNReal.ofReal v = ((k : ℝ≥0∞) + 1)⁻¹ * ENNReal.ofReal x := by
        rw [ofReal_mul_succ, inv_succ_mul_cancel]
    _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ * (((⌈x⌉₊ - 1 : ℕ) : ℝ≥0∞) + 1) := by gcongr
    _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ * ((((Finset.range ⌈x⌉₊).filter
          fun j : ℕ => ((j : ℝ) + 1) < x).card : ℝ≥0∞) + 1) := by
        gcongr
    _ = _ := by rw [mul_add, mul_one]

theorem setLIntegral_stair {β : Type*} [MeasurableSpace β] (μ : Measure β) (k N : ℕ)
    {f : β → ℝ} (hf : Measurable f) (S : Set β) :
    ∫⁻ x in S, stair k N (f x) ∂μ = ∑ j ∈ Finset.range N,
      ((k : ℝ≥0∞) + 1)⁻¹ * μ ({x | ((j : ℝ) + 1) / ((k : ℝ) + 1) < f x} ∩ S) := by
  simp only [stair]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hm : MeasurableSet {x | ((j : ℝ) + 1) / ((k : ℝ) + 1) < f x} :=
      measurableSet_lt measurable_const hf
    have : (fun x => {v : ℝ | ((j : ℝ) + 1) / ((k : ℝ) + 1) < v}.indicator
        (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) (f x)) =
        {x | ((j : ℝ) + 1) / ((k : ℝ) + 1) < f x}.indicator (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) := by
      funext x; simp only [Set.indicator_apply, mem_ofPred_eq]
    rw [this, lintegral_indicator_const hm, Measure.restrict_apply hm]
  · intro j _
    exact (measurable_const.indicator (measurableSet_lt measurable_const measurable_id)).comp hf

end Stair

theorem ennreal_le_liminf_add {ι : Type*} {l : Filter ι} (u v : ι → ℝ≥0∞) :
    liminf u l + liminf v l ≤ liminf (fun i => u i + v i) l := by
  rcases eq_or_ne (liminf u l) 0 with hu | hu
  · rw [hu, zero_add]; exact liminf_le_liminf (Eventually.of_forall fun i => le_add_self)
  rcases eq_or_ne (liminf v l) 0 with hv | hv
  · rw [hv, add_zero]; exact liminf_le_liminf (Eventually.of_forall fun i => le_self_add)
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_lt_add_of_lt_add hc hu hv
  refine hab.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [eventually_lt_of_lt_liminf ha, eventually_lt_of_lt_liminf hb] with i h1 h2
  exact add_le_add h1.le h2.le

theorem le_liminf_finset_sum {ι β : Type*} {l : Filter ι} (s : Finset β) (u : β → ι → ℝ≥0∞) :
    ∑ j ∈ s, liminf (u j) l ≤ liminf (fun i => ∑ j ∈ s, u j i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add le_rfl ih).trans ((ennreal_le_liminf_add _ _).trans (le_of_eq ?_))
    congr 1; funext i; rw [Finset.sum_insert ha]

section LeCam

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι} {D : Type*} [MeasurableSpace D]

/-- The measure `L(B) = E 1_B(X) V` of Le Cam's third lemma, for `(X, V) ~ M`. -/
noncomputable def leCamLaw (M : Measure (D × ℝ)) : Measure D :=
  (M.withDensity fun p => ENNReal.ofReal p.2).map Prod.fst

theorem leCamLaw_apply (M : Measure (D × ℝ)) {B : Set D} (hB : MeasurableSet B) :
    leCamLaw M B = ∫⁻ p in Prod.fst ⁻¹' B, ENNReal.ofReal p.2 ∂M := by
  rw [leCamLaw, Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB)]

variable [PseudoMetricSpace D] [OpensMeasurableSpace D]

/-- **Le Cam's third lemma** (Theorem 3.11.7, p. 552): if `Qα ◁ Pα` and
`(Xα, dQα/dPα) ⇝ (X, V) ~ M` under `Pα` in `D × ℝ`, then `L(B) = E 1_B(X) V` is a probability
measure and `Xα ⇝ L` under `Qα`. -/
theorem Contiguous.leCam_third [l.NeBot] (h : Contiguous Q P l) {X : ∀ i, Ω i → D}
    {M : Measure (D × ℝ)} [IsProbabilityMeasure M]
    (hconv : WeakConv P (fun i ω => (X i ω, likelihoodRatio (Q i) (P i) ω)) l M) :
    IsProbabilityMeasure (leCamLaw M) ∧ WeakConv Q X l (leCamLaw M) := by
  have hprob : IsProbabilityMeasure (leCamLaw M) := ⟨by
    rw [leCamLaw_apply _ MeasurableSet.univ, preimage_univ, Measure.restrict_univ]
    exact h.lintegral_ofReal_eq_one le_rfl continuous_snd (fun i ω => rfl) hconv⟩
  refine ⟨hprob, ?_⟩
  set V := fun i => likelihoodRatio (Q i) (P i)
  -- the open-set inequality
  have key : ∀ G : Set D, IsOpen G →
      leCamLaw M G ≤ liminf (fun i => 1 - Q i {ω | X i ω ∉ G}) l := by
    intro G hG
    set R := liminf (fun i => 1 - Q i {ω | X i ω ∉ G}) l
    have hk : ∀ k : ℕ, leCamLaw M G ≤ R + ((k : ℝ≥0∞) + 1)⁻¹ := by
      intro k
      have hGm : MeasurableSet (Prod.fst ⁻¹' G : Set (D × ℝ)) :=
        measurable_fst hG.measurableSet
      -- the step for fixed `N`
      have hN : ∀ N, ∫⁻ p in Prod.fst ⁻¹' G, stair k N p.2 ∂M ≤ R := by
        intro N
        rw [setLIntegral_stair M k N measurable_snd]
        set c : ℕ → ℝ := fun j => ((j : ℝ) + 1) / ((k : ℝ) + 1)
        have hU : ∀ j, IsOpen (G ×ˢ Ioi (c j)) := fun j => hG.prod isOpen_Ioi
        have hport : ∀ j, M (G ×ˢ Ioi (c j)) ≤
            liminf (fun i => 1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)}) l :=
          fun j => hconv.le_liminf_one_sub_measure_of_isOpen (hU j)
        -- Claim A
        have hA : ∀ i, ∑ j ∈ Finset.range N, ((k : ℝ≥0∞) + 1)⁻¹ *
            (1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)}) ≤ 1 - Q i {ω | X i ω ∉ G} := by
          intro i
          set S := {ω | X i ω ∉ G}
          set H := toMeasurable (P i + Q i) S
          have hHm : MeasurableSet H := measurableSet_toMeasurable _ _
          have hfin : (P i + Q i) S ≠ ∞ := measure_ne_top _ _
          have hQH : Q i H = Q i S := by
            simpa using Measure.measure_toMeasurable_add_inter_right MeasurableSet.univ hfin
          have hstep : ∀ j, 1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)} ≤
              P i ({ω | c j < V i ω} ∩ Hᶜ) := by
            intro j
            set T := toMeasurable (P i) {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)}
            have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
            have hST : S ⊆ T := fun ω hω => subset_toMeasurable _ _
              (show (X i ω, V i ω) ∉ G ×ˢ Ioi (c j) from fun hm => hω hm.1)
            have hHT : P i (H \ T) = 0 := by
              have := measure_toMeasurable_diff_eq_zero (μ := P i + Q i) hTm hST
              rw [_root_.add_apply, add_eq_zero] at this
              exact this.1
            have hsub : ({ω | c j < V i ω} ∩ Hᶜ)ᶜ ⊆ T ∪ (H \ T) := by
              intro ω hω
              by_cases hωT : ω ∈ T
              · exact Or.inl hωT
              · right
                refine ⟨?_, hωT⟩
                by_contra hωH
                refine hω ⟨?_, hωH⟩
                by_contra hV
                exact hωT (subset_toMeasurable _ _ (show (X i ω, V i ω) ∉ G ×ˢ Ioi (c j) from
                  fun hm => hV hm.2))
            have hE : MeasurableSet ({ω | c j < V i ω} ∩ Hᶜ) :=
              (measurableSet_lt measurable_const (measurable_likelihoodRatio _ _)).inter
                hHm.compl
            calc 1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)} = 1 - P i T := by
                  rw [measure_toMeasurable]
              _ ≤ 1 - P i ({ω | c j < V i ω} ∩ Hᶜ)ᶜ := by
                  refine tsub_le_tsub_left ?_ 1
                  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by
                    rw [hHT, add_zero]))
              _ = _ := by
                  rw [prob_compl_eq_one_sub hE, ENNReal.sub_sub_cancel ENNReal.one_ne_top
                    prob_le_one]
          calc ∑ j ∈ Finset.range N, ((k : ℝ≥0∞) + 1)⁻¹ *
                (1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)})
              ≤ ∑ j ∈ Finset.range N, ((k : ℝ≥0∞) + 1)⁻¹ * P i ({ω | c j < V i ω} ∩ Hᶜ) :=
                Finset.sum_le_sum fun j _ => by gcongr; exact hstep j
            _ = ∫⁻ ω in Hᶜ, stair k N (V i ω) ∂P i :=
                (setLIntegral_stair _ k N (measurable_likelihoodRatio _ _) _).symm
            _ ≤ ∫⁻ ω in Hᶜ, (Q i).rnDeriv (P i) ω ∂P i :=
                lintegral_mono fun ω => (stair_le k N _).trans (ofReal_likelihoodRatio_le _ _ ω)
            _ ≤ Q i Hᶜ := Measure.setLIntegral_rnDeriv_le _
            _ = 1 - Q i S := by rw [prob_compl_eq_one_sub hHm, hQH]
        have hset : ∀ j, {p : D × ℝ | c j < p.2} ∩ Prod.fst ⁻¹' G = G ×ˢ Ioi (c j) := by
          intro j; ext p; simp [and_comm]
        calc ∑ j ∈ Finset.range N, ((k : ℝ≥0∞) + 1)⁻¹ * M ({p : D × ℝ | c j < p.2} ∩
              Prod.fst ⁻¹' G)
            ≤ ∑ j ∈ Finset.range N, liminf (fun i => ((k : ℝ≥0∞) + 1)⁻¹ *
              (1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)})) l := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [hset j]
              refine le_trans ?_ (ENNReal.le_liminf_mul (u := fun _ => ((k : ℝ≥0∞) + 1)⁻¹))
              rw [liminf_const]
              gcongr
              exact hport j
          _ ≤ liminf (fun i => ∑ j ∈ Finset.range N, ((k : ℝ≥0∞) + 1)⁻¹ *
              (1 - P i {ω | (X i ω, V i ω) ∉ G ×ˢ Ioi (c j)})) l :=
              le_liminf_finset_sum _ _
          _ ≤ R := liminf_le_liminf (Eventually.of_forall hA)
      calc leCamLaw M G = ∫⁻ p in Prod.fst ⁻¹' G, ENNReal.ofReal p.2 ∂M :=
            leCamLaw_apply M hG.measurableSet
        _ ≤ ∫⁻ p in Prod.fst ⁻¹' G, ((⨆ N, stair k N p.2) + ((k : ℝ≥0∞) + 1)⁻¹) ∂M :=
            lintegral_mono fun p => ofReal_le_iSup_stair k p.2
        _ = ∫⁻ p in Prod.fst ⁻¹' G, ⨆ N, stair k N p.2 ∂M +
              ((k : ℝ≥0∞) + 1)⁻¹ * M (Prod.fst ⁻¹' G) := by
            rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        _ ≤ (⨆ N, ∫⁻ p in Prod.fst ⁻¹' G, stair k N p.2 ∂M) + ((k : ℝ≥0∞) + 1)⁻¹ := by
            gcongr
            · rw [lintegral_iSup (fun N => ?_) (fun N N' hNN' p => stair_mono k p.2 hNN')]
              simp only [stair]
              exact Finset.measurable_sum _ fun j _ =>
                (measurable_const.indicator (measurableSet_lt measurable_const
                  measurable_id)).comp measurable_snd
            · calc ((k : ℝ≥0∞) + 1)⁻¹ * M (Prod.fst ⁻¹' G) ≤ ((k : ℝ≥0∞) + 1)⁻¹ * 1 := by
                    gcongr; exact prob_le_one
                _ = _ := mul_one _
        _ ≤ R + ((k : ℝ≥0∞) + 1)⁻¹ := by gcongr; exact iSup_le hN
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hε.ne')
    refine (hk n).trans (add_le_add le_rfl (le_trans ?_ hn.le))
    exact ENNReal.inv_le_inv.2 le_self_add
  refine weakConv_of_forall_isClosed fun F hF => ?_
  have h1 := key Fᶜ hF.isOpen_compl
  simp only [mem_compl_iff, not_not] at h1
  rw [ENNReal.liminf_const_sub _ _ ENNReal.one_ne_top,
    prob_compl_eq_one_sub hF.measurableSet] at h1
  have hle : limsup (fun i => Q i {ω | X i ω ∈ F}) l ≤ 1 :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i => prob_le_one)
  exact (ENNReal.sub_le_sub_iff_left hle ENNReal.one_ne_top).1 h1 |>.trans' le_rfl

end LeCam

section Converse

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

/-- Prohorov's theorem in the form used in the proof of Theorem 3.11.2 (p. 551): a uniformly
tight net of real maps converges weakly along every ultrafilter. Uniform tightness is written as
`P(|Y| > k) ≤ 1/k`. -/
theorem exists_weakConv_ultrafilter (Y : ∀ i, Ω i → ℝ) (hY : ∀ i, Measurable (Y i))
    (hT : ∀ (k : ℕ) i, P i {ω | (k : ℝ) < |Y i ω|} ≤ (k : ℝ≥0∞)⁻¹) (U : Ultrafilter ι) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ WeakConv P Y (U : Filter ι) ν := by
  let law : ι → ProbabilityMeasure ℝ := fun i =>
    ⟨(P i).map (Y i), inferInstance⟩
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range law} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨Icc (-(k : ℝ)) k, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show (P i).map (Y i) (Icc (-(k : ℝ)) k)ᶜ ≤ ε
    rw [Measure.map_apply (hY i) measurableSet_Icc.compl]
    refine (measure_mono fun ω hω => ?_).trans ((hT k i).trans hk.le)
    simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hω
    show (k : ℝ) < |Y i ω|
    rcases hω with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · exact lt_of_lt_of_le h (le_abs_self _)
  have hc := isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨ν, -, hν⟩ := (isCompact_iff_ultrafilter_le_nhds.1 hc) (U.map law) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun i => subset_closure ⟨i, rfl⟩)
  refine ⟨ν, inferInstance, fun f => ?_⟩
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν f
  refine this.congr fun i => ?_
  show ∫ x, f x ∂((P i).map (Y i)) = _
  rw [outerExp_eq_integral (isBoundedMap_comp f (Y i)) (f.continuous.measurable.comp (hY i)),
    integral_map (hY i).aemeasurable f.continuous.aestronglyMeasurable]

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- `Pα(|dQα/dPα| > k) ≤ 1/k`, the uniform tightness used with Prohorov's theorem (p. 551). -/
theorem abs_likelihoodRatio_tail (k : ℕ) (i : ι) :
    P i {ω | (k : ℝ) < |likelihoodRatio (Q i) (P i) ω|} ≤ (k : ℝ≥0∞)⁻¹ := by
  simp_rw [abs_of_nonneg (likelihoodRatio_nonneg _ _ _)]
  exact measure_lt_likelihoodRatio_le _ _ k

/-- **Theorem 3.11.2, (iii) ⇒ (i)** (p. 551). -/
theorem contiguous_of_forall_lintegral_eq_one
    (h : ∀ l' ≤ l, l'.NeBot → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' ν →
      ∫⁻ x, ENNReal.ofReal x ∂ν = 1) :
    Contiguous Q P l := by
  intro l' hl' A hA hPA
  rw [tendsto_iff_ultrafilter]
  intro U hU
  set V := fun i => likelihoodRatio (Q i) (P i)
  obtain ⟨ν, hν, hconv⟩ := exists_weakConv_ultrafilter V
    (fun i => measurable_likelihoodRatio _ _) abs_likelihoodRatio_tail U
  have hEV := h U (hU.trans hl') inferInstance ν hν hconv
  have hlim : ∀ k : ℕ, Tendsto (fun i => ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i)
      (U : Filter ι) (𝓝 (∫⁻ x, ((truncNN k x : ℝ≥0) : ℝ≥0∞) ∂ν)) := by
    intro k
    refine (hconv.tendsto_outerLIntegral (truncNN k)).congr fun i => ?_
    exact outerLIntegral_of_measurable
      ((truncNN k).continuous.measurable.comp (measurable_likelihoodRatio _ _)).coe_nnreal_ennreal
  -- `Q(A) + E min(V, k) ≤ 1 + k P(A)`
  have hineq : ∀ (k : ℕ) i, Q i (A i) + ∫⁻ ω, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i ≤
      1 + k * P i (A i) := by
    intro k i
    have hg : Measurable fun ω => ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) :=
      ((truncNN k).continuous.measurable.comp (measurable_likelihoodRatio _ _)).coe_nnreal_ennreal
    rw [← lintegral_add_compl _ (hA i)]
    have h1 : ∫⁻ ω in A i, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i ≤ k * P i (A i) := by
      calc ∫⁻ ω in A i, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i ≤ ∫⁻ ω in A i, (k : ℝ≥0∞) ∂P i :=
            lintegral_mono fun ω => by
              rw [truncNN_apply]
              exact (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (ENNReal.coe_natCast k)
        _ = _ := by rw [setLIntegral_const]
    have h2 : ∫⁻ ω in (A i)ᶜ, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i ≤ Q i (A i)ᶜ :=
      (lintegral_mono fun ω => (coe_truncNN_le _ _).trans (ofReal_likelihoodRatio_le _ _ ω)).trans
        (Measure.setLIntegral_rnDeriv_le _)
    calc Q i (A i) + (∫⁻ ω in A i, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i +
          ∫⁻ ω in (A i)ᶜ, ((truncNN k (V i ω) : ℝ≥0) : ℝ≥0∞) ∂P i)
        ≤ Q i (A i) + (k * P i (A i) + Q i (A i)ᶜ) := by gcongr
      _ = 1 + k * P i (A i) := by
        rw [add_comm (k * P i (A i)), ← add_assoc, measure_add_measure_compl (hA i),
          measure_univ]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hsup : ⨆ k : ℕ, ∫⁻ x, ((truncNN k x : ℝ≥0) : ℝ≥0∞) ∂ν = 1 := by
    have := iSup_lintegral_truncNN ν measurable_id
    simp only [id] at this
    rw [this, ← hEV]
  have hlt : 1 - ε < ⨆ k : ℕ, ∫⁻ x, ((truncNN k x : ℝ≥0) : ℝ≥0∞) ∂ν := by
    rw [hsup]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hlt
  -- along `U`, `E min(V, k) − k P(A)` tends to `E min(V, k) > 1 − ε`
  have hPk : Tendsto (fun i => (k : ℝ≥0∞) * P i (A i)) (U : Filter ι) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hPA.mono_left hU) (Or.inr (ENNReal.natCast_ne_top k))
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧
      1 - ε + δ < ∫⁻ x, ((truncNN k x : ℝ≥0) : ℝ≥0∞) ∂ν := by
    obtain ⟨m, hm1, hm2⟩ := exists_between hk
    refine ⟨m - (1 - ε), tsub_pos_of_lt hm1, ?_⟩
    rwa [add_tsub_cancel_of_le hm1.le]
  have hev2 := (tendsto_order.1 (hlim k)).1 _ hδ
  have hev3 := (tendsto_order.1 hPk).2 δ hδ0
  filter_upwards [hev2, hev3] with i hi1 hi2
  have hfin : (1 - ε + δ) ≠ ∞ := ne_top_of_lt hi1
  have key : Q i (A i) + (1 - ε + δ) ≤ 1 + δ :=
    (add_le_add le_rfl hi1.le).trans ((hineq k i).trans (add_le_add le_rfl hi2.le))
  -- conclude `Q(A) ≤ ε`
  by_cases hε1 : 1 ≤ ε
  · exact prob_le_one.trans hε1
  · push Not at hε1
    have h1 : 1 - ε + δ + ε = 1 + δ := by
      rw [add_comm (1 - ε) δ, add_assoc, tsub_add_cancel_of_le hε1.le, add_comm]
    have : Q i (A i) + (1 - ε + δ) ≤ ε + (1 - ε + δ) := by
      rw [add_comm ε, h1]; exact key
    exact (ENNReal.add_le_add_iff_right hfin).1 this

end Converse

section RatioQ

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

theorem ofReal_one_div_succ (k : ℕ) :
    ENNReal.ofReal (1 / ((k : ℝ) + 1)) = ((k : ℝ≥0∞) + 1)⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
    zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

theorem iInter_Iic_one_div_succ : ⋂ k : ℕ, Iic (1 / ((k : ℝ) + 1)) = Iic 0 := by
  ext x
  simp only [mem_iInter, mem_Iic]
  refine ⟨fun h => ?_, fun h k => h.trans (by positivity)⟩
  by_contra hx
  push Not at hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
  exact absurd (h k) (not_le.2 hk)

omit [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] in
/-- `Q(A ∩ {dP/dQ > 1/(k+1)}) ≤ (k+1) P(A)`. -/
theorem measure_inter_lt_likelihoodRatio_le (k : ℕ) (i : ι) {A : Set (Ω i)} :
    Q i (A ∩ {ω | 1 / ((k : ℝ) + 1) < likelihoodRatio (P i) (Q i) ω}) ≤
      ((k : ℝ≥0∞) + 1) * P i A := by
  set S := A ∩ {ω | 1 / ((k : ℝ) + 1) < likelihoodRatio (P i) (Q i) ω}
  have h1 : ((k : ℝ≥0∞) + 1)⁻¹ * Q i S ≤ P i A := by
    calc ((k : ℝ≥0∞) + 1)⁻¹ * Q i S = ∫⁻ ω in S, ((k : ℝ≥0∞) + 1)⁻¹ ∂Q i := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in S, ENNReal.ofReal (likelihoodRatio (P i) (Q i) ω) ∂Q i := by
          refine setLIntegral_mono (measurable_likelihoodRatio _ _).ennreal_ofReal fun ω hω => ?_
          rw [← ofReal_one_div_succ]; exact ENNReal.ofReal_le_ofReal hω.2.le
      _ ≤ ∫⁻ ω in A, (P i).rnDeriv (Q i) ω ∂Q i :=
          (lintegral_mono_set inter_subset_left).trans
            (lintegral_mono fun ω => ofReal_likelihoodRatio_le _ _ ω)
      _ ≤ P i A := Measure.setLIntegral_rnDeriv_le _
  calc Q i S = ((k : ℝ≥0∞) + 1) * (((k : ℝ≥0∞) + 1)⁻¹ * Q i S) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

/-- **Theorem 3.11.2, (i) ⇒ (ii)** (p. 550). -/
theorem Contiguous.measure_Ioi_eq_one (h : Contiguous Q P l) {l' : Filter ι} (hl' : l' ≤ l)
    [l'.NeBot] {L : Measure ℝ} [IsProbabilityMeasure L]
    (hconv : WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' L) : L (Ioi 0) = 1 := by
  set R := fun i => likelihoodRatio (P i) (Q i)
  choose N hNm hN0 hNle using fun i => exists_null_measure_diff_le (P i) (Q i)
  set c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hcanti : Antitone c := fun j k hjk => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hjk 1)
  have hIic : L (Iic 0) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) bot_le
    rw [zero_add]
    have hδ' : (0 : ℝ≥0∞) < δ := by exact_mod_cast hδ
    obtain ⟨k, hk⟩ := h.exists_eventually_lt (fun k i => {ω | R i ω < c k} \ N i)
      (fun k i => (measurableSet_lt (measurable_likelihoodRatio _ _) measurable_const).diff
        (hNm i))
      (fun i j k hjk => sdiff_subset_sdiff_left fun ω (hω : R i ω < c k) =>
        lt_of_lt_of_le hω (hcanti hjk))
      (fun k => ENNReal.ofReal (c k))
      (by
        have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at this)
      (fun k => Eventually.of_forall fun i => by
        refine (hNle i _ (measurableSet_lt (measurable_likelihoodRatio _ _)
          measurable_const)).trans ?_
        calc ∫⁻ ω in {ω | R i ω < c k}, ENNReal.ofReal (R i ω) ∂Q i
            ≤ ∫⁻ ω in {ω | R i ω < c k}, ENNReal.ofReal (c k) ∂Q i :=
              setLIntegral_mono measurable_const fun ω hω => ENNReal.ofReal_le_ofReal hω.le
          _ ≤ ENNReal.ofReal (c k) := by
              rw [setLIntegral_const]
              exact mul_le_of_le_one_right zero_le prob_le_one) hδ'
    have hQ : ∀ i, Q i ({ω | R i ω < c k} \ N i) = Q i {ω | R i ω < c k} :=
      fun i => measure_sdiff_null (hN0 i)
    have hport := hconv.le_liminf_one_sub_measure_of_isOpen (isOpen_Iio (a := c k))
    have hcompl : ∀ i, 1 - Q i {ω | R i ω ∉ Iio (c k)} = Q i {ω | R i ω < c k} := fun i => by
      have hm : MeasurableSet {ω | R i ω < c k} :=
        measurableSet_lt (measurable_likelihoodRatio _ _) measurable_const
      rw [show {ω | R i ω ∉ Iio (c k)} = {ω | R i ω < c k}ᶜ from rfl,
        prob_compl_eq_one_sub hm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    simp only [hcompl] at hport
    calc L (Iic 0) ≤ L (Iio (c k)) := measure_mono fun x (hx : x ≤ 0) =>
          (show x < c k from lt_of_le_of_lt hx (by positivity))
      _ ≤ liminf (fun i => Q i {ω | R i ω < c k}) l' := hport
      _ ≤ limsup (fun i => Q i {ω | R i ω < c k}) l' := liminf_le_limsup
      _ ≤ δ := limsup_le_of_le (by isBoundedDefault)
          ((hk.filter_mono hl').mono fun i hi => by rw [← hQ i]; exact hi.le)
  rw [← prob_compl_eq_zero_iff measurableSet_Ioi, compl_Ioi]
  exact hIic

end RatioQ

section Equivalences

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
  {l : Filter ι}

/-- **Theorem 3.11.2, (ii) ⇒ (i)** (p. 551). -/
theorem contiguous_of_forall_measure_Ioi
    (h : ∀ l' ≤ l, l'.NeBot → ∀ L : Measure ℝ, IsProbabilityMeasure L →
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' L → L (Ioi 0) = 1) :
    Contiguous Q P l := by
  intro l' hl' A hA hPA
  rw [tendsto_iff_ultrafilter]
  intro U hU
  set R := fun i => likelihoodRatio (P i) (Q i)
  obtain ⟨L, hL, hconv⟩ := exists_weakConv_ultrafilter (P := Q) R
    (fun i => measurable_likelihoodRatio _ _) (abs_likelihoodRatio_tail (P := Q) (Q := P)) U
  have h1 := h U (hU.trans hl') inferInstance L hL hconv
  have hIic : L (Iic 0) = 0 := by
    rw [← compl_Ioi, prob_compl_eq_zero_iff measurableSet_Ioi]; exact h1
  have hanti : Antitone fun k : ℕ => Iic (1 / ((k : ℝ) + 1)) := fun j k hjk =>
    Iic_subset_Iic.2 (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hjk 1))
  have hlimL : Tendsto (fun k : ℕ => L (Iic (1 / ((k : ℝ) + 1)))) atTop (𝓝 (L (Iic 0))) := by
    have := tendsto_measure_iInter_atTop (μ := L)
      (fun k => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [iInter_Iic_one_div_succ] at this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlimL).2 _ (by rw [hIic]; exact hε2)).exists
  have hlims := hconv.limsup_measure_le_of_isClosed (isClosed_Iic (a := 1 / ((k : ℝ) + 1)))
  have hev1 := eventually_lt_of_limsup_lt (hlims.trans_lt hk)
  have hPk : Tendsto (fun i => ((k : ℝ≥0∞) + 1) * P i (A i)) (U : Filter ι) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hPA.mono_left hU) (Or.inr (by simp))
  have hev2 := (tendsto_order.1 hPk).2 _ hε2
  filter_upwards [hev1, hev2] with i h1 h2
  calc Q i (A i) ≤ Q i (A i ∩ {ω | 1 / ((k : ℝ) + 1) < R i ω}) +
        Q i {ω | R i ω ∈ Iic (1 / ((k : ℝ) + 1))} := by
        refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_cases hc : 1 / ((k : ℝ) + 1) < R i ω
        · exact Or.inl ⟨hω, hc⟩
        · exact Or.inr (not_lt.1 hc)
    _ ≤ ((k : ℝ≥0∞) + 1) * P i (A i) + ε / 2 :=
        add_le_add (measure_inter_lt_likelihoodRatio_le k i) h1.le
    _ ≤ ε / 2 + ε / 2 := add_le_add h2.le le_rfl
    _ = ε := ENNReal.add_halves ε

/-- **Theorem 3.11.2, (i) ⇔ (ii)** (p. 550). -/
theorem contiguous_iff_measure_Ioi :
    Contiguous Q P l ↔ ∀ l' ≤ l, l'.NeBot → ∀ L : Measure ℝ, IsProbabilityMeasure L →
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' L → L (Ioi 0) = 1 :=
  ⟨fun h _ hl' _ _ _ hconv => h.measure_Ioi_eq_one hl' hconv, contiguous_of_forall_measure_Ioi⟩

/-- **Theorem 3.11.2, (i) ⇔ (iii)** (p. 550). -/
theorem contiguous_iff_lintegral_eq_one :
    Contiguous Q P l ↔ ∀ l' ≤ l, l'.NeBot → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' ν →
      ∫⁻ x, ENNReal.ofReal x ∂ν = 1 :=
  ⟨fun h _ hl' _ _ _ hconv => h.lintegral_ofReal_eq_one hl' continuous_id (fun _ _ => rfl) hconv,
    contiguous_of_forall_lintegral_eq_one⟩

theorem lintegral_ofReal_map_exp_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal x ∂((ProbabilityTheory.gaussianReal μ v).map Real.exp) =
      ENNReal.ofReal (Real.exp (μ + v / 2)) := by
  rw [lintegral_map ENNReal.measurable_ofReal Real.measurable_exp,
    ← ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall fun x => (Real.exp_pos x).le)]
  · have := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := μ) (v := v)) 1
    simp only [ProbabilityTheory.mgf, id, one_mul, one_pow, mul_one] at this
    rw [this]
  · simpa using ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1

/-- **Example 3.11.6** (log-normality, p. 552): if `dPα/dQα ⇝ e^{N(μ, σ²)}` under `Qα`, then
`Qα ◁ Pα`, and `Pα ◁▷ Qα` if and only if `μ = −σ²/2`. -/
theorem contiguous_of_logNormal [l.NeBot] {μ : ℝ} {v : ℝ≥0}
    (hconv : WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l
      ((ProbabilityTheory.gaussianReal μ v).map Real.exp)) :
    Contiguous Q P l ∧ (MutuallyContiguous P Q l ↔ μ = -(v : ℝ) / 2) := by
  set L := (ProbabilityTheory.gaussianReal μ v).map Real.exp with hLdef
  have huniq : ∀ l' ≤ l, l'.NeBot → ∀ L' : Measure ℝ, IsProbabilityMeasure L' →
      WeakConv Q (fun i => likelihoodRatio (P i) (Q i)) l' L' → L' = L := by
    intro l' hl' hne L' _ hL'
    exact WeakConv.unique hL' fun f => (hconv f).mono_left hl'
  have hQP : Contiguous Q P l := by
    refine contiguous_of_forall_measure_Ioi fun l' hl' hne L' hL' hconv' => ?_
    rw [huniq l' hl' hne L' hL' hconv', hLdef,
      Measure.map_apply Real.measurable_exp measurableSet_Ioi]
    have : Real.exp ⁻¹' Ioi 0 = univ := by ext x; simp [Real.exp_pos]
    rw [this, measure_univ]
  have hE : ∫⁻ x, ENNReal.ofReal x ∂L = 1 ↔ μ = -(v : ℝ) / 2 := by
    rw [lintegral_ofReal_map_exp_gaussianReal, ENNReal.ofReal_eq_one, Real.exp_eq_one_iff]
    constructor <;> intro h <;> linarith
  refine ⟨hQP, ⟨fun h => hE.1 ?_, fun h => ⟨hQP, ?_⟩⟩⟩
  · exact (contiguous_iff_lintegral_eq_one (P := Q) (Q := P)).1 h.2 l le_rfl inferInstance L
      inferInstance hconv
  · refine (contiguous_iff_lintegral_eq_one (P := Q) (Q := P)).2 fun l' hl' hne ν hν hconv' => ?_
    rw [huniq l' hl' hne ν hν hconv']
    exact hE.2 h

end Equivalences

section LeCamAddendum

variable {D : Type*} [MeasurableSpace D]

/-- Addendum to Theorem 3.11.7 (p. 552): every measurable `B` that is null for the law of `X`
(that is, `M (fst ⁻¹' B) = 0`) is `L`-null; in particular `L ≪ law(X)`. The separable case of
the addendum is `leCamLaw_compl_eq_zero` (take `B = Sᶜ`). -/
theorem leCamLaw_eq_zero (M : Measure (D × ℝ)) {B : Set D} (hB : MeasurableSet B)
    (hM : M (Prod.fst ⁻¹' B) = 0) : leCamLaw M B = 0 := by
  rw [leCamLaw_apply M hB]
  exact setLIntegral_measure_zero _ _ hM

/-- Addendum to Theorem 3.11.7 (p. 552), "if `X` is separable, then so is `L`": if `X`
concentrates on a measurable set `S` (for instance a separable Borel set), so does `L`. Stated
for an arbitrary measurable `S`, which is more general than the book's separable `S`. -/
theorem leCamLaw_compl_eq_zero (M : Measure (D × ℝ)) {S : Set D} (hS : MeasurableSet S)
    (hM : M (Prod.fst ⁻¹' Sᶜ) = 0) : leCamLaw M Sᶜ = 0 :=
  leCamLaw_eq_zero M hS.compl hM

/-- Addendum to Theorem 3.11.7 (p. 552): if `X` is tight, so is `L`. Tightness is written
`P(X ∈ K) ≥ 1 − ε`, as in `EmpiricalProcess.Weak.Portmanteau`. -/
theorem leCamLaw_isTight [PseudoMetricSpace D] [OpensMeasurableSpace D] (M : Measure (D × ℝ))
    [IsProbabilityMeasure M] [IsProbabilityMeasure (leCamLaw M)]
    (hX : ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ M (Prod.fst ⁻¹' K)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : Set D, IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ leCamLaw M K := by
  intro ε hε
  have hfin : ∫⁻ p, ENNReal.ofReal p.2 ∂M ≠ ∞ := by
    have := leCamLaw_apply M MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ, measure_univ] at this
    rw [← this]; exact ENNReal.one_ne_top
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ := by
    rcases lt_or_ge δ 1 with h1 | h1
    · obtain ⟨η, hη1, hη2⟩ := exists_between hδ
      refine ⟨η.toReal, ENNReal.toReal_pos hη1.ne' (ne_top_of_lt (hη2.trans h1)), ?_⟩
      rwa [ENNReal.ofReal_toReal (ne_top_of_lt (hη2.trans h1))]
    · exact ⟨1 / 2, by norm_num, lt_of_lt_of_le (by norm_num) h1⟩
  obtain ⟨K₀, hK₀, hMK₀⟩ := hX η hη
  set K := closure K₀
  have hMK : ENNReal.ofReal (1 - η) ≤ M (Prod.fst ⁻¹' K) :=
    hMK₀.trans (measure_mono (preimage_mono subset_closure))
  refine ⟨K, hK₀.closure, ?_⟩
  have hKm : MeasurableSet K := isClosed_closure.measurableSet
  have hcompl : M (Prod.fst ⁻¹' Kᶜ) < δ := by
    rw [preimage_compl, prob_compl_eq_one_sub (measurable_fst hKm)]
    refine lt_of_le_of_lt ?_ hηδ
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (η + (1 - η)) := by simp
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal (1 - η) := ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr
  have hLc : leCamLaw M Kᶜ < ENNReal.ofReal ε := by
    rw [leCamLaw_apply M hKm.compl]; exact hδε _ hcompl
  rw [prob_compl_eq_one_sub hKm] at hLc
  have hL1 : leCamLaw M K ≤ 1 := prob_le_one
  have h2 : 1 ≤ leCamLaw M K + ENNReal.ofReal ε := by
    have := (ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top ENNReal.one_ne_top hL1) hL1).1 hLc
    rw [add_comm]; exact this.le
  rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one, tsub_le_iff_right]
  exact h2

end LeCamAddendum

section LAN

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Differentiability in quadratic mean (3.11.10)** (p. 554):
`∫ [√n (dPₙ^{1/2} − dP^{1/2}) − ½ h dP^{1/2}]² → 0`. The square-root densities are taken with
respect to the dominating measure `P + Pₙ`; the integral does not depend on this choice (the
choice of dominating measure is the library's own). -/
def DifferentiableInQuadraticMean (P : Measure 𝒳) (Pn : ℕ → Measure 𝒳) (h : 𝒳 → ℝ) : Prop :=
  Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal ((Real.sqrt n *
      (Real.sqrt ((Pn n).rnDeriv (P + Pn n) x).toReal - Real.sqrt (P.rnDeriv (P + Pn n) x).toReal)
      - h x / 2 * Real.sqrt (P.rnDeriv (P + Pn n) x).toReal) ^ 2) ∂(P + Pn n)) atTop (𝓝 0)

/-- The event, in `𝒳ⁿ`, that the remainder `Rₙ` of Lemma 3.11.11 is finite and at most `ε` in
absolute value:
`Rₙ = ∑ log (dPₙ/dP)(xᵢ) − n^{-1/2} ∑ h(xᵢ) + ½ Ph²`, with `log 0 = −∞`. -/
def lanRemainderSmall (P : Measure 𝒳) (Pn : ℕ → Measure 𝒳) (h : 𝒳 → ℝ) (n : ℕ) (ε : ℝ) :
    Set (Fin n → 𝒳) :=
  {x | (∀ i, 0 < likelihoodRatio (Pn n) P (x i)) ∧
    |∑ i, Real.log (likelihoodRatio (Pn n) P (x i)) - (Real.sqrt n)⁻¹ * ∑ i, h (x i) +
      (∫ y, h y ^ 2 ∂P) / 2| ≤ ε}

/-- **Lemma 3.11.11** (p. 554), the local asymptotic normality expansion, as a `Prop`: for a
measurable `h` (the book's "for some measurable function `h`") satisfying (3.11.10), `Ph = 0`,
`Ph² < ∞`, and `∑ log (dPₙ/dP)(Xᵢ) = n^{-1/2} ∑ h(Xᵢ) − ½ Ph² + Rₙ` with `Rₙ → 0` in probability
under both `Pⁿ` and `Pₙⁿ`. Convergence of the extended-real `Rₙ` in probability is written as
`P(|Rₙ| ≤ ε, Rₙ finite) → 1`. The book gives no proof (it refers to Hájek and Šidák (1967),
Bickel et al. (1993) and van der Vaart (1988)); the `Prop` is proved for every `𝒳` in
`EmpiricalProcess.Statistics.LANDQM` (`lanExpansionStatement`).

An earlier form of this `Prop` omitted `Measurable h` and was false: on `Bool` with the trivial
σ-algebra, `P = Pₙ = δ_true` and `h = 1_{true}` satisfy the library's (3.11.10) (a lower
Lebesgue integral, all of whose measurable minorants vanish) while `h ∉ L₂(P)`
(`exists_differentiableInQuadraticMean_not_memLp_bot` in `EmpiricalProcess.Statistics.LANDQM`). -/
def LANExpansionStatement (𝒳 : Type*) [MeasurableSpace 𝒳] : Prop :=
  ∀ (P : Measure 𝒳) [IsProbabilityMeasure P] (Pn : ℕ → Measure 𝒳)
    [∀ n, IsProbabilityMeasure (Pn n)] (h : 𝒳 → ℝ), Measurable h →
    DifferentiableInQuadraticMean P Pn h →
    MemLp h 2 P ∧ ∫ x, h x ∂P = 0 ∧ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (Measure.pi fun _ : Fin n => P) (lanRemainderSmall P Pn h n ε)ᶜ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin n => Pn n) (lanRemainderSmall P Pn h n ε)ᶜ)
        atTop (𝓝 0)

end LAN

end EmpiricalProcess
