/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable

/-!
# Convergence of reverse submartingales; the last assertion of Lemma 2.4.6

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Lemma 2.4.6 (p. 188): for a class `𝓕` with envelope `F`, `P* F < ∞`, there are versions of the
measurable covers `‖ℙₙ − P‖*_𝓕` adapted to the symmetric σ-fields `Σₙ`; "any such versions form
a reverse submartingale and converge almost surely to a constant". The first two assertions are
`ae_le_condExp_canonEmpiricalSupCover` (in `EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable`);
this file proves the last one.

## Main results

* `ae_not_frequently_of_reverse_submartingale`, `ae_exists_tendsto_of_reverse_submartingale`,
  `ae_exists_tendsto_of_reverse_submartingale_of_nonneg`: an `L₁`-bounded (for instance,
  nonnegative) reverse submartingale for an antitone sequence of σ-algebras converges almost
  everywhere, by Doob's upcrossing inequality for the reversed processes.
* `exists_ae_eq_const_of_measurable_permInvariantSigma`: a real function on `(𝒳^∞, P^∞)` that is
  measurable for every `Σ_N` is almost surely constant (Hewitt–Savage zero-one law).
* `exists_ae_tendsto_canonEmpiricalSupCover`,
  `exists_forall_ae_tendsto_of_ae_eq_measurableCover`: **Lemma 2.4.6, last assertion**.

## Deviations from the book

* The members of `𝓕` need not be measurable (the book: measurable functions). The envelope `F`
  is `P`-integrable and bounds the members everywhere. The book's hypothesis `P* F < ∞` for a
  possibly non-measurable envelope is treated in
  `EmpiricalProcess.Donsker.GlivenkoCantelliEntropyNecessity`
  (`exists_forall_ae_tendsto_of_outerLIntegral_ne_top`), by setting the members to zero on the
  null set where the measurable cover of `F` is infinite.
* The constant is shown here to exist and be finite; it is identified with
  `lim E* ‖ℙₙ − P‖_𝓕` in `EmpiricalProcess.Donsker.GlivenkoCantelliReverseMean`
  (`exists_forall_ae_tendsto_and_tendsto_outerLIntegral`).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open ReverseMartingale

/-! ### Almost sure convergence of reverse submartingales -/

section ReverseSubmartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → ℝ}

/-- For `a < b`, almost surely a reverse submartingale is not both frequently below `a` and
frequently above `b`. Here `ℱ` is antitone, `Y k` is `ℱ k`-measurable and integrable, and
`∫_s Y (k + 1) ≤ ∫_s Y k` for `s ∈ ℱ (k + 1)` and `k ≥ n₀`; the statement is for the process
`k ↦ Y (max k n₀)`, which agrees with `Y` from `n₀` on. The proof is Doob's upcrossing
inequality for the reversed submartingales `j ↦ Y (max (N − j) n₀)` (`submartingale_reverse`),
uniformly in the horizon `N`, applied to chains of downcrossings as in Lévy's downward theorem
(`ReverseMartingale.ae_not_frequently`). -/
theorem ae_not_frequently_of_reverse_submartingale (hℱ : Antitone ℱ) (hle : ∀ k, ℱ k ≤ m0)
    (hY : ∀ k, StronglyMeasurable[ℱ k] (Y k)) (hint : ∀ k, Integrable (Y k) μ) {n₀ : ℕ}
    (hsub : ∀ k, n₀ ≤ k → ∀ s, MeasurableSet[ℱ (k + 1)] s →
      ∫ ω in s, Y (k + 1) ω ∂μ ≤ ∫ ω in s, Y k ω ∂μ) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂μ, ¬((∃ᶠ k in atTop, Y (max k n₀) ω < a) ∧ ∃ᶠ k in atTop, b < Y (max k n₀) ω) := by
  set f : ℕ → Ω → ℝ := fun k => Y (max k n₀) with hf_def
  set U : ℕ → Ω → ℕ := fun N => upcrossingsBefore a b (fun k ω => f (N - k) ω) N with hU
  set C : ℝ := (∫ ω, (Y n₀ ω - a)⁺ ∂μ) / (b - a) with hC
  have hba : 0 < b - a := sub_pos.2 hab
  have hS := fun N => submartingale_reverse hℱ hle hY hint hsub N
  have hUint : ∀ N, Integrable (fun ω => (U N ω : ℝ)) μ := fun N =>
    (hS N).stronglyAdapted.integrable_upcrossingsBefore hab
  have hUle : ∀ N, ∫ ω, (U N ω : ℝ) ∂μ ≤ C := by
    intro N
    have h := (hS N).mul_integral_upcrossingsBefore_le_integral_pos_part a b N
    have e : max (N - N) n₀ = n₀ := by omega
    simp only [e] at h
    rw [hC, le_div_iff₀' hba]
    exact h
  set E : ℕ → ℕ → Set Ω := fun K N => {ω | HasDown (fun n => f n ω) a b K 0 N} with hE
  have hEle : ∀ K N, 0 < K → μ (E K N) ≤ ENNReal.ofReal (C / K) := by
    intro K N hK
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsub' : E K N ⊆ {ω | (K : ℝ) ≤ U N ω} := by
      intro ω hω
      have := le_upcrossingsBefore_of_hasDown (f := f) (M' := N) hab hω le_rfl
      simp only [Nat.sub_zero] at this
      show (K : ℝ) ≤ U N ω
      exact Nat.cast_le.2 this
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Nat.cast_nonneg (U N ω) : (0 : ℝ) ≤ U N ω)) (hUint N)
      (K : ℝ)
    refine (measure_mono hsub').trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hK', mul_comm]
    exact hmk.trans (hUle N)
  have hEmono : ∀ K, Monotone (E K) := fun K _ _ hNM _ hω => HasDown.mono hω hNM
  set B : Set Ω :=
    {ω | (∃ᶠ n in atTop, f n ω < a) ∧ ∃ᶠ n in atTop, b < f n ω} with hB
  have hBle : ∀ K : ℕ, 0 < K → μ B ≤ ENNReal.ofReal (C / K) := by
    intro K hK
    have hsub' : B ⊆ ⋃ N, E K N := by
      intro ω hω
      obtain ⟨M, hM⟩ := exists_hasDown hω.1 hω.2 K 0
      exact Set.mem_iUnion.2 ⟨M, hM⟩
    refine (measure_mono hsub').trans ?_
    rw [(hEmono K).measure_iUnion]
    exact iSup_le fun N => hEle K N hK
  have hB0 : μ B = 0 := by
    have hlim : Tendsto (fun K : ℕ => ENNReal.ofReal (C / K)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
    exact le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun K hK => hBle K hK⟩))
      bot_le
  rw [ae_iff]
  simpa only [not_not] using hB0

/-- **Almost sure convergence of `L₁`-bounded reverse submartingales.** Let `ℱ` be antitone,
`Y k` be `ℱ k`-measurable and integrable, with `∫_s Y (k + 1) ≤ ∫_s Y k` for `s ∈ ℱ (k + 1)`
and `k ≥ n₀` (so that `E[Y k | ℱ (k + 1)] ≥ Y (k + 1)`), and `‖Y k‖₁ ≤ R` for `k ≥ n₀`. Then
`Y k` converges almost everywhere to a real limit. -/
theorem ae_exists_tendsto_of_reverse_submartingale (hℱ : Antitone ℱ) (hle : ∀ k, ℱ k ≤ m0)
    (hY : ∀ k, StronglyMeasurable[ℱ k] (Y k)) (hint : ∀ k, Integrable (Y k) μ) {n₀ : ℕ}
    (hsub : ∀ k, n₀ ≤ k → ∀ s, MeasurableSet[ℱ (k + 1)] s →
      ∫ ω in s, Y (k + 1) ω ∂μ ≤ ∫ ω in s, Y k ω ∂μ) {R : ℝ≥0}
    (hbdd : ∀ k, n₀ ≤ k → eLpNorm (Y k) 1 μ ≤ R) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun k => Y k ω) atTop (𝓝 c) := by
  set f : ℕ → Ω → ℝ := fun k => Y (max k n₀) with hf_def
  have hrat : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      ¬((∃ᶠ n in atTop, f n ω < a) ∧ ∃ᶠ n in atTop, (b : ℝ) < f n ω) := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a b hab
    exact ae_not_frequently_of_reverse_submartingale hℱ hle hY hint hsub (Rat.cast_lt.2 hab)
  have hbdd' : ∀ n, eLpNorm (f n) 1 μ ≤ R := fun n => hbdd _ (le_max_right _ _)
  filter_upwards [hrat, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero
    ((iSup_le hbdd').trans_lt ENNReal.coe_lt_top)] with ω h₁ h₂
  have hfY : (fun k => f k ω) =ᶠ[atTop] fun k => Y k ω :=
    eventually_atTop.2 ⟨n₀, fun k hk => by simp only [hf_def, max_eq_left hk]⟩
  suffices ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c) by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, (tendsto_congr' hfY).1 hc⟩
  by_cases h : IsBoundedUnder (· ≤ ·) atTop fun n => |f n ω|
  · rw [isBoundedUnder_le_abs] at h
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ h.1 h.2
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact h₁ a b (Rat.cast_lt.1 hab)
  · obtain ⟨a, b, hab, h₁', h₂'⟩ := ENNReal.exists_upcrossings_of_not_bounded_under h₂.ne h
    exact absurd ⟨h₁', h₂'⟩ (h₁ a b hab)

/-- **Almost sure convergence of nonnegative reverse submartingales**: under the hypotheses of
`ae_exists_tendsto_of_reverse_submartingale` with `Y ≥ 0` in place of the `L₁` bound, `Y k`
converges almost everywhere to a real limit (the means `∫ Y k`, `k ≥ n₀`, decrease, so `Y` is
bounded in `L₁` from `n₀` on). -/
theorem ae_exists_tendsto_of_reverse_submartingale_of_nonneg (hℱ : Antitone ℱ)
    (hle : ∀ k, ℱ k ≤ m0) (hY : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hint : ∀ k, Integrable (Y k) μ) (hnn : ∀ k ω, 0 ≤ Y k ω) {n₀ : ℕ}
    (hsub : ∀ k, n₀ ≤ k → ∀ s, MeasurableSet[ℱ (k + 1)] s →
      ∫ ω in s, Y (k + 1) ω ∂μ ≤ ∫ ω in s, Y k ω ∂μ) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun k => Y k ω) atTop (𝓝 c) := by
  have hmean : ∀ j, ∫ ω, Y (n₀ + j) ω ∂μ ≤ ∫ ω, Y n₀ ω ∂μ := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have := hsub (n₀ + j) (Nat.le_add_right _ _) univ MeasurableSet.univ
      simp only [Measure.restrict_univ] at this
      exact this.trans ih
  refine ae_exists_tendsto_of_reverse_submartingale hℱ hle hY hint hsub
    (R := (∫ ω, Y n₀ ω ∂μ).toNNReal) fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [eLpNorm_one_eq_lintegral_eNorm (hint _).1]
  have heq : ∫⁻ ω, ‖Y (n₀ + j) ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, Y (n₀ + j) ω ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint _) (Eventually.of_forall fun ω => hnn _ ω)]
    exact lintegral_congr fun ω => Real.eNorm_of_nonneg (hnn _ ω)
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (hmean j)

end ReverseSubmartingale

/-! ### The exchangeable σ-field and Lemma 2.4.6 -/

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- **Functions of the exchangeable σ-field are almost surely constant** (Hewitt–Savage
zero-one law): a real function on `(𝒳^∞, P^∞)` that is measurable for every symmetric σ-field
`Σ_N` (`permInvariantSigma 𝒳 N`) is almost surely equal to a constant. -/
theorem exists_ae_eq_const_of_measurable_permInvariantSigma {L : (ℕ → 𝒳) → ℝ}
    (hL : ∀ N, Measurable[permInvariantSigma 𝒳 N] L) :
    ∃ c : ℝ, L =ᵐ[canonLaw P] fun _ => c := by
  set m : MeasurableSpace (ℕ → 𝒳) := ⨅ N, permInvariantSigma 𝒳 N with hmdef
  have hm : m ≤ MeasurableSpace.pi := iInf_le_of_le 0 (permInvariantSigma_le 0)
  have hLm : Measurable[m] L := fun s hs =>
    MeasurableSpace.measurableSet_iInf.2 fun N => hL N hs
  set g : (ℕ → 𝒳) → ℝ := fun ω => Real.arctan (L ω) with hgdef
  have hgm : StronglyMeasurable[m] g :=
    (Real.continuous_arctan.measurable.comp hLm).stronglyMeasurable
  have hgi : Integrable g (canonLaw P) := by
    refine Integrable.of_bound (hgm.mono hm).aestronglyMeasurable (Real.pi / 2)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have h01 : ∀ s, MeasurableSet[m] s → canonLaw P s = 0 ∨ canonLaw P s = 1 := by
    intro s hs
    have hs' := MeasurableSpace.measurableSet_iInf.1 hs
    exact measure_eq_zero_or_one_of_perm_invariant (hs' 0).1 fun N π hπ => (hs' N).2 π hπ
  have hce := condExp_ae_eq_integral_of_measure_eq_zero_or_one hm h01 hgi
  rw [condExp_of_stronglyMeasurable hm hgm hgi] at hce
  have : (ae (canonLaw P)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω₀, hω₀⟩ := hce.exists
  refine ⟨L ω₀, ?_⟩
  filter_upwards [hce] with ω hω
  exact Real.arctan_strictMono.injective (hω.trans hω₀.symm)

/-- **Lemma 2.4.6, last assertion** (van der Vaart and Wellner 2023, p. 188): for any class
`𝓕` with an integrable envelope `F`, the adapted versions `‖ℙₙ − P‖*_𝓕`
(`canonEmpiricalSupCover`) of the measurable covers converge almost surely to a constant
`c < ∞` on `(𝒳^∞, P^∞)`. They form a nonnegative reverse submartingale for the symmetric
σ-fields (`ae_le_condExp_canonEmpiricalSupCover`), which converges almost surely
(`ae_exists_tendsto_of_reverse_submartingale_of_nonneg`); its limit superior is measurable for
every `Σ_N`, hence almost surely constant by the Hewitt–Savage zero-one law
(`exists_ae_eq_const_of_measurable_permInvariantSigma`).

Deviations from the book: the members of `𝓕` need not be measurable; the envelope is
`P`-integrable and bounds the members everywhere. For the book's `P* F < ∞` see
`exists_forall_ae_tendsto_of_outerLIntegral_ne_top`. -/
theorem exists_ae_tendsto_canonEmpiricalSupCover {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᵐ ω ∂canonLaw P,
      Tendsto (fun n => canonEmpiricalSupCover P 𝓕 n ω) atTop (𝓝 c) := by
  set Y : ℕ → (ℕ → 𝒳) → ℝ := fun k ω => (canonEmpiricalSupCover P 𝓕 k ω).toReal with hYdef
  have hY : ∀ k, StronglyMeasurable[permInvariantSigma 𝒳 k] (Y k) := fun _ =>
    measurable_symmCover_permInvariantSigma.ennreal_toReal.stronglyMeasurable
  have hconv := ae_exists_tendsto_of_reverse_submartingale_of_nonneg (Y := Y)
    antitone_permInvariantSigma permInvariantSigma_le hY
    (integrable_toReal_canonEmpiricalSupCover hFi hF) (fun _ _ => ENNReal.toReal_nonneg)
    (n₀ := 1) (fun _ hk _ hs => setIntegral_toReal_canonEmpiricalSupCover_succ_le hFi hF hk hs)
  set L : (ℕ → 𝒳) → ℝ := fun ω => limsup (fun k => Y k ω) atTop with hLdef
  have hL : ∀ N, Measurable[permInvariantSigma 𝒳 N] L := by
    intro N
    have hshift : L = fun ω => limsup (fun k => Y (k + N) ω) atTop := funext fun ω => by
      show limsup (fun k => Y k ω) atTop = limsup ((fun k => Y k ω) ∘ fun k => k + N) atTop
      rw [limsup_comp, map_add_atTop_eq_nat]
    rw [hshift]
    exact Measurable.limsup (mδ := permInvariantSigma 𝒳 N) fun k =>
      (hY (k + N)).measurable.mono (antitone_permInvariantSigma (Nat.le_add_left N k)) le_rfl
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_measurable_permInvariantSigma (P := P) hL
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [hconv, hc, ae_all_iff.2 (ae_canonEmpiricalSupCover_lt_top hFi hF)]
    with ω h1 h2 h3
  obtain ⟨c', hc'⟩ := h1
  have hLc : L ω = c' := hc'.limsup_eq
  have hYc : Tendsto (fun k => Y k ω) atTop (𝓝 c) := by
    rw [← h2, hLc]; exact hc'
  have := ENNReal.tendsto_ofReal hYc
  refine this.congr fun k => ?_
  exact ENNReal.ofReal_toReal (h3 k).ne

/-- **Lemma 2.4.6, last assertion, for any versions**: there is a constant `c < ∞` such that
every sequence `V n` of versions of the measurable covers `‖ℙₙ − P‖*_𝓕` (maps almost surely
equal to the measurable cover of `‖ℙₙ − P‖_𝓕` for each `n`, adapted or not) converges almost
surely to `c`. -/
theorem exists_forall_ae_tendsto_of_ae_eq_measurableCover {F : 𝒳 → ℝ} (hFi : Integrable F P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ V : ℕ → (ℕ → 𝒳) → ℝ≥0∞,
      (∀ n, V n =ᵐ[canonLaw P] measurableCover (canonLaw P) (canonEmpiricalSup P 𝓕 n)) →
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => V n ω) atTop (𝓝 c) := by
  obtain ⟨c, hc, hlim⟩ := exists_ae_tendsto_canonEmpiricalSupCover hFi hF
  refine ⟨c, hc, fun V hV => ?_⟩
  have hall : ∀ᵐ ω ∂canonLaw P, ∀ n, V n ω = canonEmpiricalSupCover P 𝓕 n ω :=
    ae_all_iff.2 fun n => (hV n).trans (canonEmpiricalSupCover_ae_eq P 𝓕 n).symm
  filter_upwards [hlim, hall] with ω h1 h2
  exact h1.congr fun n => (h2 n).symm

/-- **Non-vacuity of Lemma 2.4.6, last assertion**: for the half-lines `1_{(−∞, t]}` under any
law on `ℝ`, with the envelope `1`, the symmetric covers of `‖ℙₙ − P‖_𝓕` converge almost surely
to a finite constant. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => canonEmpiricalSupCover P
      (range fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)) n ω) atTop (𝓝 c) := by
  refine exists_ae_tendsto_canonEmpiricalSupCover (F := fun _ => 1) (integrable_const 1) ?_
  rintro _ ⟨t, rfl⟩ z
  by_cases hz : z ∈ Iic t
  · simp [indicator_of_mem hz]
  · simp [indicator_of_notMem hz]

end Canonical

end EmpiricalProcess
