/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.Contiguity
import EmpiricalProcess.Statistics.ContiguityBridge
import EmpiricalProcess.Statistics.LANTriangular
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Contiguity: Problems 3.11.1–3.11.3

van der Vaart and Wellner (2023), §3.11, Problems and Complements 1–3 (p. 558), in the encoding
of `EmpiricalProcess.Statistics.Contiguity` (nets as filters `l`, subnets as filters `l' ≤ l`,
`likelihoodRatio Q P` for `dQ/dP`).

## Main results

* **Problem 3.11.2** (`forall_tendsto_and_not_contiguous_countableOrdinal`,
  `exists_net_forall_tendsto_and_not_contiguous`): a net of probability measures on `Bool`,
  indexed by the countable ordinals `[0, ω₁)` (a directed partial order), along which
  `Pα(Aα) → 0` implies `Qα(Aα) → 0` for every choice of measurable `Aα`, but `Qα ◁ Pα` fails
  (along a subnet). Proved as stated. The key fact is that countable intersections of tails of
  `[0, ω₁)` are tails (`iInter_mem_atTop_countableOrdinal`), so a net tending to `0` is
  eventually `0`. A simpler example in the filter encoding (the filter `⊤` on `ℕ`, a directed
  preorder rather than a partial order) is `bernoulliNet_forall_tendsto_top_and_not_contiguous`.
* **Problem 3.11.1, second assertion, one-sided form**:
  `Contiguous.absolutelyContinuous_of_weakConv` ("only if", for pairs on any measurable space),
  `contiguous_of_forall_absolutelyContinuous` ("if", for pairs on `ℝ`) and
  `contiguous_iff_forall_absolutelyContinuous`, with
  `absolutelyContinuous_of_lintegral_likelihoodRatio_eq_one` and
  `exists_pair_map_likelihoodRatio` (every law `V` on `[0, ∞)` with `EV ≤ 1` is the law of
  `dQ/dP` under `P` for a pair on `ℝ`).
* **Problem 3.11.3 (ii)** (`lindeberg_arrayScore_of_tendstoStepApprox`): the Lindeberg condition
  for the tangent vectors `n^{-1/2}h(·, i/n)` from `hₙ → h` in `L₂(P × λ)` alone.

## Deviations and gaps

* Problem 3.11.1: the book's pairs `(P, Q)` satisfy both `dPα/dQα ⇝ dP/dQ` under `Qα` and
  `dQα/dPα ⇝ dQ/dP` under `Pα`. Here only the second convergence is required. The "only if"
  half is therefore stronger than the book's; the "if" half quantifies over more pairs and is
  weaker than the book's. The first assertion (existence of a joint limit pair along a subnet
  or, for sequences, a subsequence), the book's two-sided form of the second assertion and its
  sequential form are in `EmpiricalProcess.Statistics.ContiguityLimitExperiments`.
* Problem 3.11.2: the reference to Le Cam (1986), p. 87, is not used.
* Problem 3.11.3 (ii): the hypothesis `Aₙ(s) → A(s)` in probability is not needed; `h` is
  assumed jointly measurable with `L₂(P)` slices, as in the library's Lemma 3.11.16. The
  proof of Lemma 3.11.16 (p. 556) already notes that (3.11.15) gives the Lindeberg condition in
  expectation; the form in probability follows from it by Markov's inequality, since the sum is
  nonnegative with expectation the Lindeberg sum of (ii) (not stated separately here). Part (i)
  is in `EmpiricalProcess.Statistics.ChangePointLindeberg` and is reading-dependent: it holds
  for the Lindeberg condition in probability (plausibly the intended reading); for the
  condition in expectation it fails when read without the standing assumption (3.11.14), by a
  counterexample that cannot satisfy (3.11.14), and it fails also under (3.11.14), by the
  counterexample in `EmpiricalProcess.Statistics.ChangePointLindebergArray`.
* Problems 3.11.4 and 3.11.5 (local asymptotic power of the bootstrap and permutation
  independence tests of §3.9, and of the statistics `Aₙ⁺` and `Bₙ`) are open-ended; the readings
  formalized (a reduction for data-dependent critical values under contiguity, and the
  statistic `Bₙ`) are in `EmpiricalProcess.Statistics.LocalPowerProblems`; the statistic `Aₙ⁺`
  is in `EmpiricalProcess.Statistics.LocalPowerPositivePart`; the independence process, the
  statistic `Kₙ` and the bootstrap test of §3.9 under contiguous alternatives are in
  `EmpiricalProcess.Statistics.IndependenceLocalPower`.
* Non-vacuity: `example`s for `Contiguous.absolutelyContinuous_of_weakConv` and
  `contiguous_of_forall_absolutelyContinuous` (constant nets `Pα = Qα`),
  `exists_pair_map_likelihoodRatio` and Problem 3.11.3 (ii).
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Problem 3.11.2: the net-level condition does not imply contiguity -/

section Problem2

/-- The laws `Pₙ = (n + 1)⁻¹ δ_true + (1 − (n + 1)⁻¹) δ_false` on `Bool` of
`not_contiguous_of_forall_tendsto_top`. -/
noncomputable def bernoulliNet (n : ℕ) : Measure Bool :=
  ENNReal.ofReal (1 / ((n : ℝ) + 1)) • Measure.dirac true +
    ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) • Measure.dirac false

theorem bernoulliNet_true (n : ℕ) : bernoulliNet n {true} = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  simp [bernoulliNet]

instance (n : ℕ) : IsProbabilityMeasure (bernoulliNet n) := by
  constructor
  have h1 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  simp only [bernoulliNet, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1 (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- Along the top filter a sequence of `[0, ∞]` tends to `0` only if it vanishes. -/
theorem eq_zero_of_tendsto_top {f : ℕ → ℝ≥0∞} (hf : Tendsto f ⊤ (𝓝 0)) (i : ℕ) : f i = 0 :=
  tendsto_nhds_unique (tendsto_pure_nhds f i) (hf.mono_left le_top)

/-- **Problem 3.11.2 in the filter encoding** (p. 558; equivalently, for nets on directed
preorders, not on directed sets in the book's partial-order sense; the book's form is
`forall_tendsto_and_not_contiguous_countableOrdinal`): the net-level condition does not imply
contiguity. The index is `ℕ` with the filter `⊤`, the eventuality filter of the net `n ↦ n` on
`ℕ` preordered so that any two elements are comparable both ways; the ordinary sequence
(`atTop ≤ ⊤`) is a subnet. Along `⊤`, `Pₙ(Aₙ) → 0` forces `Pₙ(Aₙ) = 0` for all `n`, hence
`true ∉ Aₙ` and `Qₙ(Aₙ) = δ_true(Aₙ) = 0`; along the subnet, `Pₙ{true} = (n + 1)⁻¹ → 0` while
`Qₙ{true} = 1`. (Le Cam (1986), p. 87, cited by the book, is not used.) -/
theorem bernoulliNet_forall_tendsto_top_and_not_contiguous :
    (∀ A : ℕ → Set Bool, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun i => bernoulliNet i (A i)) ⊤ (𝓝 0) →
      Tendsto (fun i => Measure.dirac true (A i)) ⊤ (𝓝 0)) ∧
    ¬ Contiguous (fun _ : ℕ => Measure.dirac true) bernoulliNet ⊤ := by
  constructor
  · intro A _ hA
    have hz : ∀ i, Measure.dirac true (A i) = 0 := by
      intro i
      have h0 := eq_zero_of_tendsto_top hA i
      have hnot : true ∉ A i := by
        intro hmem
        have hle := measure_mono (μ := bernoulliNet i) (singleton_subset_iff.2 hmem)
        rw [h0, bernoulliNet_true, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
        have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
        linarith
      simp [hnot]
    simp only [hz]
    exact tendsto_const_nhds
  · intro h
    have hP : Tendsto (fun i : ℕ => bernoulliNet i {true}) atTop (𝓝 0) := by
      simp only [bernoulliNet_true]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have := h atTop le_top (fun _ => {true}) (fun _ => measurableSet_singleton _) hP
    simp only [Measure.dirac_apply_of_mem (mem_singleton true)] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

/-! #### The net on the countable ordinals -/

open Ordinal Cardinal in
/-- The countable ordinals `[0, ω₁)`, a linearly ordered (in particular directed and partially
ordered) index set. -/
abbrev CountableOrdinal : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

open Ordinal Cardinal in
instance : Nonempty CountableOrdinal := ⟨⟨0, omega_pos 1⟩⟩

open Ordinal Cardinal in
/-- **Countable intersections of tails of `[0, ω₁)` are tails**: `atTop` on the countable
ordinals is closed under countable intersections, since a countable set of countable ordinals
is bounded below `ω₁` (`cof ω₁ = ℵ₁`). -/
theorem iInter_mem_atTop_countableOrdinal {s : ℕ → Set CountableOrdinal}
    (hs : ∀ k, s k ∈ (atTop : Filter CountableOrdinal)) :
    ⋂ k, s k ∈ (atTop : Filter CountableOrdinal) := by
  choose b hb using fun k => mem_atTop_sets.1 (hs k)
  have hlt : ⨆ k, (b k).1 < ω₁ := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun k => (b k).2
    rw [cof_omega_one, mk_nat]
    exact aleph0_lt_aleph_one
  refine mem_atTop_sets.2 ⟨⟨_, hlt⟩, fun β hβ => mem_iInter.2 fun k => hb k β ?_⟩
  exact (le_ciSup Ordinal.bddAbove_of_small k).trans hβ

/-- Along the countable ordinals, a net in `[0, ∞]` tending to `0` is eventually `0`. -/
theorem eventually_eq_zero_of_tendsto_countableOrdinal {f : CountableOrdinal → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) : ∀ᶠ β in atTop, f β = 0 := by
  have hk : ∀ k : ℕ, {β | f β < (k : ℝ≥0∞)⁻¹} ∈ (atTop : Filter CountableOrdinal) := fun k =>
    hf (Iio_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)))
  filter_upwards [iInter_mem_atTop_countableOrdinal hk] with β hβ
  by_contra hne
  obtain ⟨k, hkβ⟩ := ENNReal.exists_inv_nat_lt hne
  exact (lt_asymm (mem_iInter.1 hβ k) hkβ).elim

open Ordinal Cardinal in
/-- The finite part `n` of a countable ordinal `β = ω·q + n`. -/
noncomputable def finitePart (β : CountableOrdinal) : ℕ :=
  Classical.choose (lt_omega0.1 (mod_lt β.1 omega0_ne_zero))

open Ordinal Cardinal in
theorem finitePart_spec (β : CountableOrdinal) : ((finitePart β : ℕ) : Ordinal) = β.1 % ω :=
  (Classical.choose_spec (lt_omega0.1 (mod_lt β.1 omega0_ne_zero))).symm

open Ordinal Cardinal in
/-- Every tail of the countable ordinals contains ordinals of arbitrarily large finite part. -/
theorem exists_le_finitePart (β₀ : CountableOrdinal) (N : ℕ) :
    ∃ β : CountableOrdinal, β₀ ≤ β ∧ N ≤ finitePart β := by
  have hlt : β₀.1 + N < ω₁ := (isSuccLimit_omega 1).add_natCast_lt β₀.2 N
  refine ⟨⟨_, hlt⟩, Subtype.mk_le_mk.2 le_self_add, ?_⟩
  have hfin : β₀.1 % ω + N < ω := by
    obtain ⟨m, hm⟩ := lt_omega0.1 (mod_lt β₀.1 omega0_ne_zero)
    rw [hm, ← Nat.cast_add]
    exact natCast_lt_omega0 _
  have hmod : (β₀.1 + N) % ω = β₀.1 % ω + N := by
    conv_lhs => rw [← div_add_mod β₀.1 ω]
    rw [add_assoc, mul_add_mod_self, mod_eq_of_lt hfin]
  have h := finitePart_spec ⟨_, hlt⟩
  simp only at h
  rw [hmod] at h
  have : ((N : ℕ) : Ordinal) ≤ ((finitePart ⟨_, hlt⟩ : ℕ) : Ordinal) := by
    rw [h]; exact le_add_self
  exact_mod_cast this

/-- The subnet `atTop ⊓ comap finitePart atTop` of the countable ordinals is nontrivial. -/
theorem neBot_atTop_inf_comap_finitePart :
    (atTop ⊓ comap finitePart atTop : Filter CountableOrdinal).NeBot := by
  rw [inf_neBot_iff]
  intro s hs s' hs'
  obtain ⟨β₀, hβ₀⟩ := mem_atTop_sets.1 hs
  obtain ⟨t, ht, hts⟩ := mem_comap.1 hs'
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 ht
  obtain ⟨β, hβ, hNβ⟩ := exists_le_finitePart β₀ N
  exact ⟨β, hβ₀ β hβ, hts (hN _ hNβ)⟩

/-- **Problem 3.11.2** (p. 558): "`Pα(Aα) → 0` implies `Qα(Aα) → 0` for every choice of measurable
sets `Aα`" along the net itself does not imply `Qα ◁ Pα`. The directed set is the set of
countable ordinals `[0, ω₁)` (a linear, hence partial, order), `P_β` is the law
`bernoulliNet (finitePart β)` (mass `(n + 1)⁻¹` at `true`, `n` the finite part of `β`) and
`Q_β = δ_true`. Along `atTop`, `P_β(A_β) → 0` forces `P_β(A_β) = 0` eventually (countable
intersections of tails are tails), hence `true ∉ A_β` and `Q_β(A_β) = 0` eventually; along the
subnet `atTop ⊓ comap finitePart atTop`, `P_β{true} → 0` while `Q_β{true} = 1`. (Le Cam (1986),
p. 87, cited by the book, is not used.) -/
theorem forall_tendsto_and_not_contiguous_countableOrdinal :
    (∀ A : CountableOrdinal → Set Bool, (∀ β, MeasurableSet (A β)) →
      Tendsto (fun β => bernoulliNet (finitePart β) (A β)) atTop (𝓝 0) →
      Tendsto (fun β => Measure.dirac true (A β)) atTop (𝓝 0)) ∧
    ¬ Contiguous (fun _ : CountableOrdinal => Measure.dirac true)
      (fun β => bernoulliNet (finitePart β)) atTop := by
  constructor
  · intro A _ hA
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_eq_zero_of_tendsto_countableOrdinal hA] with β h0
    have hnot : true ∉ A β := by
      intro hmem
      have hle := measure_mono (μ := bernoulliNet (finitePart β)) (singleton_subset_iff.2 hmem)
      rw [h0, bernoulliNet_true, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      have : (0 : ℝ) < 1 / ((finitePart β : ℝ) + 1) := by positivity
      linarith
    simp [hnot]
  · intro h
    have := neBot_atTop_inf_comap_finitePart
    have hP : Tendsto (fun β => bernoulliNet (finitePart β) {true})
        (atTop ⊓ comap finitePart atTop) (𝓝 0) := by
      simp only [bernoulliNet_true]
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_comap.mono_left inf_le_right))
    have h1 := h _ inf_le_left (fun _ => {true}) (fun _ => measurableSet_singleton _) hP
    simp only [Measure.dirac_apply_of_mem (mem_singleton true)] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Problem 3.11.2**, existential form: there are nets of probability measures, indexed by a
partially ordered directed set, such that `Pα(Aα) → 0` implies `Qα(Aα) → 0` for every choice of
measurable `Aα` but `Qα ◁ Pα` fails. -/
theorem exists_net_forall_tendsto_and_not_contiguous :
    ∃ (D : Type 1) (_ : PartialOrder D) (_ : IsDirectedOrder D) (P Q : D → Measure Bool),
      (∀ β, IsProbabilityMeasure (P β)) ∧ (∀ β, IsProbabilityMeasure (Q β)) ∧
      (∀ A : D → Set Bool, (∀ β, MeasurableSet (A β)) →
        Tendsto (fun β => P β (A β)) atTop (𝓝 0) → Tendsto (fun β => Q β (A β)) atTop (𝓝 0)) ∧
      ¬ Contiguous Q P atTop :=
  ⟨CountableOrdinal, inferInstance, inferInstance, fun β => bernoulliNet (finitePart β),
    fun _ => Measure.dirac true, fun _ => inferInstance, fun _ => inferInstance,
    forall_tendsto_and_not_contiguous_countableOrdinal.1,
    forall_tendsto_and_not_contiguous_countableOrdinal.2⟩

end Problem2

/-! ### Problem 3.11.1: contiguity and limit experiments -/

section Problem1

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P Q : ∀ i, Measure (Ω i)} {l : Filter ι}

/-- For probability measures, `E_P dQ/dP = 1` forces `Q ≪ P` (the singular part has mass
`1 − E_P dQ/dP`). -/
theorem absolutelyContinuous_of_lintegral_likelihoodRatio_eq_one {α : Type*} [MeasurableSpace α]
    {P' Q' : Measure α} [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (h : ∫⁻ ω, ENNReal.ofReal (likelihoodRatio Q' P' ω) ∂P' = 1) : Q' ≪ P' := by
  rw [← Measure.singularPart_eq_zero]
  have hdec := congrArg (fun m : Measure α => m univ) (Measure.singularPart_add_rnDeriv Q' P')
  simp only [Measure.coe_add, Pi.add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, measure_univ] at hdec
  rw [lintegral_congr_ae (ofReal_likelihoodRatio_ae_eq Q' P')] at h
  rw [h] at hdec
  have hs : Q'.singularPart P' univ ≤ 0 :=
    (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 (hdec.le.trans (zero_add 1).symm.le)
  exact Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 hs)

/-- **Problem 3.11.1, the second assertion, "only if" half, in a stronger form** (p. 558): if
`Qα ◁ Pα`, then along every nontrivial subnet along which `dQα/dPα ⇝ dQ/dP` under `Pα` (the law
of the limit computed under `P`), `Q ≪ P`, for any pair of probability measures `(P, Q)` on any
measurable space. Only the convergence under `Pα` is used (the book also requires
`dPα/dQα ⇝ dP/dQ` under `Qα`). Proof: by Theorem 3.11.2 (iii), `E_P dQ/dP = 1`. -/
theorem Contiguous.absolutelyContinuous_of_weakConv [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (h : Contiguous Q P l) {l' : Filter ι} (hl' : l' ≤ l)
    [l'.NeBot] {α : Type*} [MeasurableSpace α] {P' Q' : Measure α} [IsProbabilityMeasure P']
    [IsProbabilityMeasure Q']
    (hconv : WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l'
      (P'.map (likelihoodRatio Q' P'))) : Q' ≪ P' := by
  have hm := measurable_likelihoodRatio Q' P'
  have : IsProbabilityMeasure (P'.map (likelihoodRatio Q' P')) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 := (contiguous_iff_lintegral_eq_one.1 h) l' hl' inferInstance _ inferInstance hconv
  rw [lintegral_map ENNReal.measurable_ofReal hm] at h1
  exact absolutelyContinuous_of_lintegral_likelihoodRatio_eq_one h1

/-- **Every law of a likelihood ratio arises from a pair of measures on `ℝ`**: if `V` is a
probability law on `ℝ` with `V(−∞, 0) = 0` and `c = ∫ v dV(v) ≤ 1`, then `P = V` and
`Q = v·V + (1 − c)δ_{−1}` are probability measures with `dQ/dP ∼ V` under `P`, and `Q ≪ P` holds
only if `c = 1`. -/
theorem exists_pair_map_likelihoodRatio (V : Measure ℝ) [IsProbabilityMeasure V]
    (hV0 : V (Iio 0) = 0) (hV1 : ∫⁻ v, ENNReal.ofReal v ∂V ≤ 1) :
    ∃ Q' : Measure ℝ, IsProbabilityMeasure Q' ∧ V.map (likelihoodRatio Q' V) = V ∧
      (Q' ≪ V → ∫⁻ v, ENNReal.ofReal v ∂V = 1) := by
  set c := ∫⁻ v, ENNReal.ofReal v ∂V with hc
  set Q' : Measure ℝ := V.withDensity (fun v => ENNReal.ofReal v) + (1 - c) • Measure.dirac (-1)
    with hQ'
  have hneg : V {(-1 : ℝ)} = 0 :=
    measure_mono_null (singleton_subset_iff.2 (show (-1 : ℝ) ∈ Iio 0 by norm_num)) hV0
  have hfinW : IsFiniteMeasure (V.withDensity fun v => ENNReal.ofReal v) :=
    isFiniteMeasure_withDensity (hV1.trans_lt ENNReal.one_lt_top).ne
  have hfinS : IsFiniteMeasure ((1 - c) • Measure.dirac (-1 : ℝ)) := by
    constructor
    simp only [Measure.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact tsub_le_self.trans_lt ENNReal.one_lt_top
  refine ⟨Q', ⟨?_⟩, ?_, ?_⟩
  · simp only [hQ', Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ, smul_eq_mul,
      mul_one]
    exact add_tsub_cancel_of_le hV1
  · have hsing : ((1 - c) • Measure.dirac (-1 : ℝ)) ⟂ₘ V := by
      refine (Measure.MutuallySingular.smul _ ?_)
      exact ⟨{(-1 : ℝ)}ᶜ, (measurableSet_singleton _).compl, by simp, by simpa using hneg⟩
    have hr : Q'.rnDeriv V =ᵐ[V] fun v => ENNReal.ofReal v := by
      have h1 := Measure.rnDeriv_add (V.withDensity fun v => ENNReal.ofReal v)
        ((1 - c) • Measure.dirac (-1 : ℝ)) V
      have h2 := Measure.rnDeriv_withDensity V ENNReal.measurable_ofReal
      have h3 := Measure.rnDeriv_eq_zero_of_mutuallySingular hsing
        (Measure.AbsolutelyContinuous.refl V)
      filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
      rw [hQ', hv1, Pi.add_apply, hv2, hv3, Pi.zero_apply, add_zero]
    have hpos : ∀ᵐ v ∂V, 0 ≤ v := by
      rw [ae_iff]
      convert hV0 using 2
      ext v
      simp
    have hae : likelihoodRatio Q' V =ᵐ[V] id := by
      filter_upwards [hr, hpos] with v hv hv0
      simp [likelihoodRatio, hv, ENNReal.toReal_ofReal hv0]
    rw [Measure.map_congr hae, Measure.map_id]
  · intro hac
    have h1 : ((1 - c) • Measure.dirac (-1 : ℝ)) {(-1 : ℝ)} = 0 := by
      refine nonpos_iff_eq_zero.1 ((?_ : _ ≤ Q' {(-1 : ℝ)}).trans (hac hneg).le)
      rw [hQ', Measure.add_apply]
      exact le_add_self
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.dirac_apply_of_mem (mem_singleton _),
      smul_eq_mul, mul_one, tsub_eq_zero_iff_le] at h1
    exact le_antisymm hV1 h1

/-- **Problem 3.11.1, the second assertion, "if" half, with pairs on `ℝ`** (p. 558): if along
every nontrivial subnet, every pair of probability measures `(P, Q)` on `ℝ` with
`dQα/dPα ⇝ dQ/dP` under `Pα` (law computed under `P`) has `Q ≪ P`, then `Qα ◁ Pα`. Proof: every
weak limit `V` of `dQα/dPα` under `Pα` satisfies `V(−∞, 0) = 0` (portmanteau) and `EV ≤ 1`
(portmanteau for lower semicontinuous functions), so it is the law of `dQ/dP` under `P` for a
pair on `ℝ` (`exists_pair_map_likelihoodRatio`), and `Q ≪ P` gives `EV = 1`; Theorem 3.11.2
(iii) concludes. The book's pairs also satisfy `dPα/dQα ⇝ dP/dQ` under `Qα`; the book's "if"
half, whose hypothesis concerns only those pairs, is
`contiguous_iff_forall_pair_absolutelyContinuous` in
`EmpiricalProcess.Statistics.ContiguityLimitExperiments`. -/
theorem contiguous_of_forall_absolutelyContinuous [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]
    (h : ∀ l' ≤ l, l'.NeBot → ∀ P' Q' : Measure ℝ, IsProbabilityMeasure P' →
      IsProbabilityMeasure Q' →
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' (P'.map (likelihoodRatio Q' P')) →
      Q' ≪ P') : Contiguous Q P l := by
  refine contiguous_iff_lintegral_eq_one.2 fun l' hl' hne ν hν hconv => ?_
  have h0 : ν (Iio 0) = 0 := by
    have := hconv.le_liminf_one_sub_measure_of_isOpen (isOpen_Iio (a := (0 : ℝ)))
    have hz : ∀ i, (1 : ℝ≥0∞) - P i {ω | likelihoodRatio (Q i) (P i) ω ∉ Iio (0 : ℝ)} = 0 := by
      intro i
      have : {ω | likelihoodRatio (Q i) (P i) ω ∉ Iio (0 : ℝ)} = univ := by
        ext ω; simp [likelihoodRatio_nonneg]
      rw [this, measure_univ, tsub_self]
    simp only [hz, liminf_const] at this
    exact nonpos_iff_eq_zero.1 this
  have h1 : ∫⁻ v, ENNReal.ofReal v ∂ν ≤ 1 := by
    refine (hconv.lintegral_le_liminf_of_lsc ENNReal.continuous_ofReal.lowerSemicontinuous).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_))
    exact lintegral_likelihoodRatio_le_one (Q i) (P i)
  obtain ⟨Q', hQ', hmap, hac⟩ := exists_pair_map_likelihoodRatio ν h0 h1
  rw [← hmap] at hconv
  exact hac (h l' hl' hne ν Q' hν hQ' hconv)

/-- **Problem 3.11.1, the second assertion, one-sided form** (p. 558): `Qα ◁ Pα` iff along every
nontrivial subnet and for every pair of probability measures `(P, Q)` on `ℝ` with
`dQα/dPα ⇝ dQ/dP` under `Pα`, `Q ≪ P`. See `Contiguous.absolutelyContinuous_of_weakConv` (any
measurable space) and `contiguous_of_forall_absolutelyContinuous`. -/
theorem contiguous_iff_forall_absolutelyContinuous [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] :
    Contiguous Q P l ↔ ∀ l' ≤ l, l'.NeBot → ∀ P' Q' : Measure ℝ, IsProbabilityMeasure P' →
      IsProbabilityMeasure Q' →
      WeakConv P (fun i => likelihoodRatio (Q i) (P i)) l' (P'.map (likelihoodRatio Q' P')) →
      Q' ≪ P' :=
  ⟨fun h _ hl' _ _ _ _ _ hconv => h.absolutelyContinuous_of_weakConv hl' hconv,
    contiguous_of_forall_absolutelyContinuous⟩

/-- Non-vacuity of `exists_pair_map_likelihoodRatio`: the point mass at `1` (`E V = 1`). -/
example : ∃ Q' : Measure ℝ, IsProbabilityMeasure Q' ∧
    (Measure.dirac (1 : ℝ)).map (likelihoodRatio Q' (Measure.dirac 1)) = Measure.dirac 1 ∧
    (Q' ≪ Measure.dirac 1 → ∫⁻ v, ENNReal.ofReal v ∂(Measure.dirac (1 : ℝ)) = 1) :=
  exists_pair_map_likelihoodRatio _ (by simp) (by simp)

/-- A constant net converges weakly to the law of its (measurable) map. -/
theorem weakConv_const_likelihoodRatio (P' : Measure ℝ) [IsProbabilityMeasure P'] :
    WeakConv (fun _ : ℕ => P') (fun _ => likelihoodRatio P' P') atTop
      (P'.map (likelihoodRatio P' P')) := by
  intro f
  refine tendsto_const_nhds.congr fun n => ?_
  rw [outerExp_eq_integral (isBoundedMap_comp f _)
      (f.continuous.measurable.comp (measurable_likelihoodRatio P' P')),
    integral_map (measurable_likelihoodRatio P' P').aemeasurable f.continuous.aestronglyMeasurable]

/-- Non-vacuity of `Contiguous.absolutelyContinuous_of_weakConv`: the constant net `Pα = Qα = P'`
is contiguous and its likelihood ratios converge to the law of `dP'/dP'` under `P'`. -/
example (P' : Measure ℝ) [IsProbabilityMeasure P'] : P' ≪ P' :=
  Contiguous.absolutelyContinuous_of_weakConv (P := fun _ : ℕ => P') (Q := fun _ => P')
    (fun _ _ _ _ h => h) le_rfl (weakConv_const_likelihoodRatio P')

/-- Non-vacuity of `contiguous_of_forall_absolutelyContinuous`: its hypothesis holds for the
constant net `Pα = Qα = P'`. -/
example (P' : Measure ℝ) [IsProbabilityMeasure P'] :
    ∀ l' ≤ (atTop : Filter ℕ), l'.NeBot → ∀ P'' Q'' : Measure ℝ, IsProbabilityMeasure P'' →
      IsProbabilityMeasure Q'' →
      WeakConv (fun _ => P') (fun _ => likelihoodRatio P' P') l'
        (P''.map (likelihoodRatio Q'' P'')) → Q'' ≪ P'' :=
  fun _ hl' _ _ _ _ _ hconv => Contiguous.absolutelyContinuous_of_weakConv
    (P := fun _ : ℕ => P') (Q := fun _ => P') (l := atTop) (fun _ _ _ _ h => h) hl' hconv

end Problem1

/-! ### Problem 3.11.3 (ii): the Lindeberg condition from (3.11.15) -/

section Problem3

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} {h : 𝒳 → ℝ → ℝ}

/-- **Problem 3.11.3 (ii)** (p. 558), in a stronger form: if `hₙ → h` in `L₂(P × λ)` (condition
(3.11.15), `TendstoStepApprox`), then the Lindeberg condition holds for the tangent vectors
`n^{-1/2}h(·, i/n)`: `∑ᵢ P[gₙᵢ² 𝟙{|gₙᵢ| > ε}] → 0` for every `ε > 0`, with
`gₙᵢ = n^{-1/2}h(·, i/n)` (`arrayScore`; the library's `i ∈ Fin n` is the book's `i + 1`). The
book's further hypothesis `Aₙ(s) → A(s)` in probability for every `s` is not needed. Additional
hypotheses (as in Lemma 3.11.16 of the library): `h` jointly measurable, `h ∈ L₂(P × λ)` and
`L₂(P)` slices `h(·, t)`, `t ∈ [0, 1]`. By Markov's inequality the random Lindeberg sum
`n⁻¹∑ᵢ h²(Xₙᵢ, i/n)𝟙{|h(Xₙᵢ, i/n)| > ε√n}`, whose expectation under the null is this sum, then
tends to `0` in probability (not stated separately). The convergence of variances
`n⁻¹∑ᵢ Ph²(·, i/n) → (P × λ)h²` holds as well (`TriangularDQM.tendsto_variance` in
`triangularDQM_of_arrayDifferentiableInQuadraticMean`, whose proof this extracts). -/
theorem lindeberg_arrayScore_of_tendstoStepApprox (hhm : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 (P.prod (volume.restrict (Icc (0 : ℝ) 1))))
    (hslice2 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (fun x => h x t) 2 P)
    (h15 : TendstoStepApprox P h) :
    ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
      (arrayScore h n i x) ∂P) atTop (𝓝 0) := by
  set ν := P.prod (volume.restrict (Icc (0 : ℝ) 1)) with hνdef
  have hstepm := measurable_stepApprox hhm
  have hsl2 : ∀ n (i : Fin n), MemLp (fun x => h x ((((i : ℕ) : ℝ) + 1) / n)) 2 P := fun n i =>
    hslice2 _ (mem_Icc_succ_div i)
  intro ε hε
  have hc : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have hL := tendsto_integral_indicator_sq_of_tendsto_lintegral_sq_sub (f₀ := Function.uncurry h)
    (f := fun n => Function.uncurry (stepApprox h n)) hstepm hh2 h15 hc
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  refine Eq.trans (b := ∫ z, {y : ℝ | ε * Real.sqrt n < |y|}.indicator (fun y => y ^ 2)
    (h z.1 (⌈(n : ℝ) * z.2⌉₊ / n)) ∂ν) rfl ?_
  rw [integral_prod_natCeil_eq (G := fun x t =>
      {y : ℝ | ε * Real.sqrt n < |y|}.indicator (fun y => y ^ 2) (h x t)) hn
    ((measurable_indicator_abs_lt_sq _).comp hhm)
    (fun x t => indicator_nonneg (fun y _ => sq_nonneg y) _)
    fun i => integrable_indicator_abs_lt_sq (hsl2 n i) _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1; funext x
  have := indicator_abs_lt_sq_const_mul (inv_pos.2 hq) ε (h x ((((i : ℕ) : ℝ) + 1) / n))
  simp only [arrayScore, div_eq_mul_inv, mul_comm _ (Real.sqrt n)⁻¹] at this ⊢
  rw [this, inv_pow, Real.sq_sqrt hn0.le, inv_inv]

/-- Non-vacuity of `lindeberg_arrayScore_of_tendstoStepApprox`: a time-constant `h(x, t) = ±1`
on `Bool` under `δ_true` satisfies all hypotheses. -/
example : ∀ ε > 0, Tendsto (fun n => ∑ i, ∫ x, {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2)
    (arrayScore (fun (b : Bool) (_ : ℝ) => if b then (1 : ℝ) else -1) n i x)
      ∂(Measure.dirac true)) atTop (𝓝 0) := by
  have hm : Measurable (Function.uncurry fun (b : Bool) (_ : ℝ) => if b then (1 : ℝ) else -1) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else -1)).comp measurable_fst
  have hb : ∀ z : Bool × ℝ,
      ‖Function.uncurry (fun (b : Bool) (_ : ℝ) => if b then (1 : ℝ) else -1) z‖ ≤ 1 := by
    rintro ⟨b, t⟩; cases b <;> simp
  refine lindeberg_arrayScore_of_tendstoStepApprox hm
    (MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hb))
    (fun t _ => MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun b => by cases b <;> simp)) ?_
  simp only [TendstoStepApprox, stepApprox, sub_self]
  simp

end Problem3


end EmpiricalProcess
