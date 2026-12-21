/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Martingale.Convergence

/-!
# Lévy's downward theorem

Let `μ` be a finite measure, `ℱ : ℕ → MeasurableSpace Ω` an antitone sequence of
sub-σ-algebras and `g` an integrable real function. Then `μ[g | ℱ n] → μ[g | ⨅ n, ℱ n]`
almost everywhere and in `L¹`. This is the convergence theorem for reverse (backward)
martingales; standard, see e.g. Durrett, *Probability: Theory and Examples*, 5th ed. (2019),
§4.7, or Williams, *Probability with Martingales* (1991), Chapter 14 (locators not checked
here).

## Proof

1. *Existence of the limit.* For a horizon `N`, the process `k ↦ μ[g | ℱ (N - k)]` is a
   martingale for the filtration `k ↦ ℱ (N - k)` (truncated subtraction), whose value at time
   `N` is `μ[g | ℱ 0]`. Doob's upcrossing inequality bounds the expected number of its
   upcrossings of `[a, b]` before `N` by `(‖g‖₁ + |a| μ(Ω)) / (b - a)`, uniformly in `N`.
   A chain of `K` downcrossings of `[a, b]` by `n ↦ μ[g | ℱ n] ω` within `[1, N]` produces `K`
   upcrossings of the reversed process before `N`. The events "there is such a chain within
   `[1, N]`" increase in `N`, so the event that the original sequence is frequently below `a`
   and frequently above `b` has measure at most `C / K` for every `K`, hence measure zero.
   Together with the a.e. finiteness of `liminf ‖μ[g | ℱ n]‖` this gives a.e. convergence.
2. *Identification.* The limit `Z = limsup μ[g | ℱ n]` is `ℱ N`-measurable for every `N`,
   hence `⨅ n, ℱ n`-measurable. Conditional expectations of `g` are uniformly integrable,
   so the convergence also holds in `L¹` (Vitali), and `∫_s Z = ∫_s g` for `s ∈ ⨅ n, ℱ n`.

## Main statements

* `EmpiricalProcess.tendsto_ae_condExp_antitone`: a.e. convergence.
* `EmpiricalProcess.tendsto_eLpNorm_condExp_antitone`: `L¹` convergence.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EmpiricalProcess

namespace ReverseMartingale

variable {Ω : Type*}

/-- `HasDown x a b K L M`: the real sequence `x` has a chain of `K` downcrossings from above `b`
to below `a` at times `L < t₁ ≤ s₁ < t₂ ≤ s₂ < ⋯ ≤ s_K ≤ M`, with `b < x tᵢ` and `x sᵢ < a`
(the inequalities `tᵢ ≤ sᵢ` are strict as soon as `a < b`). -/
def HasDown (x : ℕ → ℝ) (a b : ℝ) : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | K + 1, L, M => ∃ t s, L < t ∧ t ≤ s ∧ s ≤ M ∧ b < x t ∧ x s < a ∧ HasDown x a b K s M

theorem HasDown.mono {x : ℕ → ℝ} {a b : ℝ} :
    ∀ {K L M M' : ℕ}, HasDown x a b K L M → M ≤ M' → HasDown x a b K L M'
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨t, s, hLt, hts, hsM, ht, hs, h⟩, hM =>
    ⟨t, s, hLt, hts, hsM.trans hM, ht, hs, h.mono hM⟩

theorem exists_hasDown {x : ℕ → ℝ} {a b : ℝ} (h₁ : ∃ᶠ n in atTop, x n < a)
    (h₂ : ∃ᶠ n in atTop, b < x n) : ∀ K L : ℕ, ∃ M, HasDown x a b K L M
  | 0, L => ⟨L, trivial⟩
  | K + 1, L => by
    obtain ⟨t, hLt, ht⟩ := frequently_atTop.1 h₂ (L + 1)
    obtain ⟨s, hts, hs⟩ := frequently_atTop.1 h₁ t
    obtain ⟨M, hM⟩ := exists_hasDown h₁ h₂ K s
    exact ⟨max M s, t, s, hLt, hts, le_max_right _ _, ht, hs, hM.mono (le_max_left _ _)⟩

/-- A chain of `K` downcrossings within `(L, M]` of `n ↦ f n ω` gives `K` upcrossings before
`M' - L` of the process reversed at the horizon `M' ≥ M`. -/
theorem le_upcrossingsBefore_of_hasDown {f : ℕ → Ω → ℝ} {ω : Ω} {a b : ℝ} (hab : a < b)
    {M' : ℕ} : ∀ {K L M : ℕ}, HasDown (fun n => f n ω) a b K L M → M ≤ M' →
      K ≤ upcrossingsBefore a b (fun k ω => f (M' - k) ω) (M' - L) ω
  | 0, _, _, _, _ => Nat.zero_le _
  | K + 1, L, M, ⟨t, s, hLt, hts, hsM, ht, hs, h⟩, hM => by
    have ih := le_upcrossingsBefore_of_hasDown hab h hM
    have hsM' : s ≤ M' := hsM.trans hM
    have h₁ : f (M' - (M' - s)) ω < a := by rwa [Nat.sub_sub_self hsM']
    have h₂ : b < f (M' - (M' - t)) ω := by rwa [Nat.sub_sub_self (hts.trans hsM')]
    have hlt := upcrossingsBefore_lt_of_exists_upcrossing (f := fun k ω => f (M' - k) ω)
      (N₁ := M' - s) (N₂ := M' - t) hab le_rfl h₁ (Nat.sub_le_sub_left hts M') h₂
    have hmono : upcrossingsBefore a b (fun k ω => f (M' - k) ω) (M' - t + 1) ω ≤
        upcrossingsBefore a b (fun k ω => f (M' - k) ω) (M' - L) ω :=
      upcrossingsBefore_mono hab (show M' - t + 1 ≤ M' - L by omega) ω
    omega

variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : ℕ → MeasurableSpace Ω} {g : Ω → ℝ}

/-- The filtration `k ↦ ℱ (N - k)` (truncated subtraction) obtained by reversing an antitone
sequence of sub-σ-algebras at the horizon `N`. -/
def revFiltration (hℱ : Antitone ℱ) (hle : ∀ n, ℱ n ≤ m0) (N : ℕ) : Filtration ℕ m0 where
  seq k := ℱ (N - k)
  mono' _ _ hij := hℱ (Nat.sub_le_sub_left hij N)
  le' _ := hle _

/-- For `a < b`, almost surely the sequence `μ[g | ℱ n] ω` is not both frequently below `a` and
frequently above `b`. -/
theorem ae_not_frequently (hℱ : Antitone ℱ) (hle : ∀ n, ℱ n ≤ m0) {a b : ℝ} (hab : a < b) :
    ∀ᵐ ω ∂μ, ¬((∃ᶠ n in atTop, μ[g | ℱ n] ω < a) ∧ ∃ᶠ n in atTop, b < μ[g | ℱ n] ω) := by
  set f : ℕ → Ω → ℝ := fun n => μ[g | ℱ n] with hf_def
  set U : ℕ → Ω → ℕ := fun N => upcrossingsBefore a b (fun k ω => f (N - k) ω) N with hU
  set C : ℝ := (∫ ω, |g ω| ∂μ + |a| * μ.real Set.univ) / (b - a) with hC
  have hba : 0 < b - a := sub_pos.2 hab
  -- Doob's upcrossing inequality for the reversed martingales, uniformly in the horizon.
  have hUint : ∀ N, Integrable (fun ω => (U N ω : ℝ)) μ := fun N =>
    (martingale_condExp g (revFiltration hℱ hle N) μ).stronglyAdapted.integrable_upcrossingsBefore
      hab
  have hUle : ∀ N, ∫ ω, (U N ω : ℝ) ∂μ ≤ C := by
    intro N
    have hmart := martingale_condExp g (revFiltration hℱ hle N) μ
    have h := hmart.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
    have hpos : ∫ ω, (μ[g | ℱ (N - N)] ω - a)⁺ ∂μ ≤ ∫ ω, |g ω| ∂μ + |a| * μ.real Set.univ := by
      have hi : Integrable (μ[g | ℱ (N - N)]) μ := integrable_condExp
      calc ∫ ω, (μ[g | ℱ (N - N)] ω - a)⁺ ∂μ
          ≤ ∫ ω, (|μ[g | ℱ (N - N)] ω| + |a|) ∂μ := by
            refine integral_mono (hi.sub (integrable_const a)).pos_part
              (hi.abs.add (integrable_const _)) fun ω => ?_
            rw [posPart_def]
            exact sup_le (by linarith [le_abs_self (μ[g | ℱ (N - N)] ω), neg_abs_le a])
              (by positivity)
        _ = ∫ ω, |μ[g | ℱ (N - N)] ω| ∂μ + |a| * μ.real Set.univ := by
            rw [integral_add hi.abs (integrable_const _), integral_const, smul_eq_mul,
              mul_comm]
        _ ≤ _ := add_le_add_left (integral_abs_condExp_le g) _
    rw [hC, le_div_iff₀' hba]
    exact h.trans hpos
  -- The events "a chain of `K` downcrossings within `[1, N]`".
  set E : ℕ → ℕ → Set Ω := fun K N => {ω | HasDown (fun n => f n ω) a b K 0 N} with hE
  have hEle : ∀ K N, 0 < K → μ (E K N) ≤ ENNReal.ofReal (C / K) := by
    intro K N hK
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    have hsub : E K N ⊆ {ω | (K : ℝ) ≤ U N ω} := by
      intro ω hω
      have := le_upcrossingsBefore_of_hasDown (f := f) (M' := N) hab hω le_rfl
      simp only [Nat.sub_zero] at this
      show (K : ℝ) ≤ U N ω
      exact Nat.cast_le.2 this
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Nat.cast_nonneg (U N ω) : (0 : ℝ) ≤ U N ω)) (hUint N)
      (K : ℝ)
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hK', mul_comm]
    exact hmk.trans (hUle N)
  have hEmono : ∀ K, Monotone (E K) := fun K _ _ hNM _ hω => HasDown.mono hω hNM
  -- The bad event.
  set B : Set Ω :=
    {ω | (∃ᶠ n in atTop, f n ω < a) ∧ ∃ᶠ n in atTop, b < f n ω} with hB
  have hBle : ∀ K : ℕ, 0 < K → μ B ≤ ENNReal.ofReal (C / K) := by
    intro K hK
    have hsub : B ⊆ ⋃ N, E K N := by
      intro ω hω
      obtain ⟨M, hM⟩ := exists_hasDown hω.1 hω.2 K 0
      exact Set.mem_iUnion.2 ⟨M, hM⟩
    refine (measure_mono hsub).trans ?_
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

/-- `μ[g | ℱ n]` converges almost everywhere along an antitone sequence of σ-algebras. -/
theorem ae_exists_tendsto (hℱ : Antitone ℱ) (hle : ∀ n, ℱ n ≤ m0) (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 c) := by
  have hrat : ∀ᵐ ω ∂μ, ∀ a b : ℚ, a < b →
      ¬((∃ᶠ n in atTop, μ[g | ℱ n] ω < a) ∧ ∃ᶠ n in atTop, (b : ℝ) < μ[g | ℱ n] ω) := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    intro a b hab
    exact ae_not_frequently hℱ hle (Rat.cast_lt.2 hab)
  have hbdd : ∀ n, eLpNorm (μ[g | ℱ n]) 1 μ ≤ (eLpNorm g 1 μ).toNNReal := fun n => by
    rw [ENNReal.coe_toNNReal (memLp_one_iff_integrable.2 hg).eLpNorm_lt_top.ne]
    exact eLpNorm_condExp_le_eLpNorm g le_rfl
  have hsup : (⨆ n, eLpNorm (μ[g | ℱ n]) 1 μ) < ⊤ :=
    (iSup_le hbdd).trans_lt ENNReal.coe_lt_top
  filter_upwards [hrat, ae_bdd_liminf_atTop_of_eLpNorm_bdd one_ne_zero hsup] with ω h₁ h₂
  by_cases h : IsBoundedUnder (· ≤ ·) atTop fun n => |μ[g | ℱ n] ω|
  · rw [isBoundedUnder_le_abs] at h
    refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ h.1 h.2
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact h₁ a b (Rat.cast_lt.1 hab)
  · obtain ⟨a, b, hab, h₁', h₂'⟩ := ENNReal.exists_upcrossings_of_not_bounded_under h₂.ne h
    exact absurd ⟨h₁', h₂'⟩ (h₁ a b hab)

end ReverseMartingale

open ReverseMartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : ℕ → MeasurableSpace Ω} {g : Ω → ℝ}

/-- **Lévy's downward theorem**, almost everywhere version: along an antitone sequence of
sub-σ-algebras `ℱ n`, `μ[g | ℱ n] → μ[g | ⨅ n, ℱ n]` almost everywhere. -/
theorem tendsto_ae_condExp_antitone (hℱ : Antitone ℱ) (hle : ∀ n, ℱ n ≤ m0)
    (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => μ[g | ℱ n] ω) atTop (𝓝 (μ[g | ⨅ n, ℱ n] ω)) := by
  have hleinf : ⨅ n, ℱ n ≤ m0 := iInf_le_of_le 0 (hle 0)
  set f : ℕ → Ω → ℝ := fun n => μ[g | ℱ n] with hf_def
  set Z : Ω → ℝ := fun ω => limsup (fun n => f n ω) atTop with hZ_def
  have hZt : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_exists_tendsto hℱ hle hg] with ω ⟨c, hc⟩
    simp only [hZ_def]
    rw [hc.limsup_eq]
    exact hc
  -- `Z` is `ℱ N`-measurable for every `N`, hence `⨅ n, ℱ n`-measurable.
  have hZm : ∀ N, Measurable[ℱ N] Z := by
    intro N
    have hZN : Z = fun ω => limsup (fun n => f (n + N) ω) atTop := by
      funext ω
      show _ = limsup ((fun n => f n ω) ∘ fun n => n + N) atTop
      rw [limsup_comp, map_add_atTop_eq_nat]
    rw [hZN]
    exact Measurable.limsup (mδ := ℱ N) fun n =>
      (stronglyMeasurable_condExp.mono (hℱ (Nat.le_add_left N n))).measurable
  have hZinfm : Measurable[⨅ n, ℱ n] Z := fun _ hs =>
    MeasurableSpace.measurableSet_iInf.2 fun N => hZm N hs
  have hZinf : StronglyMeasurable[⨅ n, ℱ n] Z := hZinfm.stronglyMeasurable
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n =>
    integrable_condExp.aestronglyMeasurable
  have hui := hg.uniformIntegrable_condExp hle
  have hZint : Integrable Z μ :=
    hui.integrable_of_tendstoInMeasure (tendstoInMeasure_of_tendsto_ae hfm hZt)
  have hL1 : Tendsto (fun n => eLpNorm (f n - Z) 1 μ) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm
      (memLp_one_iff_integrable.2 hZint) hui.1 hZt
  have hZeq : Z =ᵐ[μ] μ[g | ⨅ n, ℱ n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hleinf hg
      (fun s _ _ => hZint.integrableOn) (fun s hs _ => ?_)
      (hZinf.mono le_rfl).aestronglyMeasurable
    have hlim := tendsto_setIntegral_of_L1' Z (Eventually.of_forall fun n => integrable_condExp)
      hL1 s
    have hconst : ∀ n, ∫ x in s, f n x ∂μ = ∫ x in s, g x ∂μ := fun n =>
      setIntegral_condExp (hle n) hg (MeasurableSpace.measurableSet_iInf.1 hs n)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hconst n).symm)
  filter_upwards [hZt, hZeq] with ω h₁ h₂
  rwa [← h₂]

/-- **Lévy's downward theorem**, `L¹` version: along an antitone sequence of sub-σ-algebras
`ℱ n`, `μ[g | ℱ n] → μ[g | ⨅ n, ℱ n]` in `L¹(μ)`. -/
theorem tendsto_eLpNorm_condExp_antitone (hℱ : Antitone ℱ) (hle : ∀ n, ℱ n ≤ m0)
    (hg : Integrable g μ) :
    Tendsto (fun n => eLpNorm (μ[g | ℱ n] - μ[g | ⨅ n, ℱ n]) 1 μ) atTop (𝓝 0) :=
  tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun _ => integrable_condExp.aestronglyMeasurable)
    (memLp_one_iff_integrable.2 integrable_condExp) (hg.uniformIntegrable_condExp hle).1
    (tendsto_ae_condExp_antitone hℱ hle hg)

end EmpiricalProcess
