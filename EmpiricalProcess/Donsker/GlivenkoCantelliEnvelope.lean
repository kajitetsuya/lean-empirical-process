/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliSeparable
import EmpiricalProcess.Outer.Transform
import Mathlib.Probability.BorelCantelli

/-!
# Envelopes and total boundedness of Glivenko–Cantelli classes (Problems 2.4.1, 2.4.11)

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.4,
Problem 2.4.1 (p. 189) and Problem 2.4.11 (p. 191), with the perfectness of coordinate
projections of the canonical product space that they need (Lemma 1.2.5, p. 10).

## Main results

* `measurableCover_comp_measurableEquiv_ae_eq`: measurable covers commute with a
  measure-preserving measurable equivalence.
* `measurableCover_canonLaw_comp_init_ae_eq`, `measurableCover_canonLaw_comp_eval_ae_eq`:
  **Lemma 1.2.5** (p. 10) on `(𝒳^∞, P^∞)`: the projection onto the first `n` coordinates and
  the coordinate projections are perfect, `(T ∘ πₙ)* = T* ∘ πₙ` almost surely.
* `IsGlivenkoCantelli.outerLIntegral_iSup_abs_sub_lt_top`: **Problem 2.4.1**, first assertion:
  `P* ‖f − P f‖_𝓕 < ∞` for a Glivenko–Cantelli class.
* `IsGlivenkoCantelli.outerLIntegral_iSup_abs_lt_top`,
  `IsGlivenkoCantelli.exists_integrable_envelope`: **Problem 2.4.1**, second assertion: if also
  `‖P‖_𝓕 < ∞`, the envelope `sup_f |f|` has `P* sup_f |f| < ∞`, and a measurable integrable
  `E ≥ 0` dominates every member off one null set.
* `IsGlivenkoCantelli.exists_finset_l1Net_of_iSup_abs_integral_ne_top`: **Problem 2.4.11**,
  first assertion, under the book's hypothesis `‖P‖_𝓕 < ∞`.
* `IsGlivenkoCantelli.exists_finset_lpNet`: **Problem 2.4.11**, second assertion: under an
  envelope in `L_r(P)`, `1 ≤ r < ∞`, the class is totally bounded in `L_r(P)`.

## Deviations from the book

* **Problem 2.4.1.** The book's hypothesis is `‖ℙₙ − P‖*_𝓕 → 0` almost surely for a class of
  measurable functions; here it is `IsGlivenkoCantelli P 𝓕`, which also asks the members to be
  integrable (the book's `P f` presupposes it). The members need not be measurable. The book's
  hint applies the Borel–Cantelli lemma to the events `{‖f(Xₙ) − P f‖*_𝓕 ≥ n}`; here they are
  the events `{h*(Xₙ) ≥ n + 1}` for the measurable cover `h*` of `x ↦ sup_f |f(x) − P f|`,
  which are independent, and their summability is turned into `∫ h* dP < ∞` directly. The
  link with `‖ℙₙ − P‖_𝓕` is the perfectness of the coordinate projections.
* **Envelope.** The envelope `sup_f |f|` may be infinite on a null set, and then no real-valued
  envelope exists (`iSup_abs_spikesAtOne_eq_top`). The hint to Problem 2.4.11 takes it finite
  everywhere ("no loss of generality"); that step is valid after setting the members to zero on
  a null set, which is done here: the measurable envelope dominates the members off one null
  set, and Problem 2.4.11 is reduced to the first assertion of
  `IsGlivenkoCantelli.exists_finset_l1Net` by setting the members to zero on that null set,
  which keeps the Glivenko–Cantelli property.
* **Problem 2.4.11, second assertion.** The book states it for `r ∈ (1, ∞)`; the proof covers
  `1 ≤ r < ∞`. The envelope bounds the members everywhere and lies in `L_r(P)` (it need not be
  measurable, only almost everywhere strongly measurable). The book gives no hint for this
  assertion; the proof splits `|f − g|^r ≤ (2M)^{r−1} |f − g| + (2F)^r 1{F > M}` and uses the
  `L₁(P)` nets.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### Perfect maps -/

section Perfect

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β}

/-- Measurable covers commute with a measure-preserving measurable equivalence:
`(T ∘ e)* = T* ∘ e` almost surely. -/
theorem measurableCover_comp_measurableEquiv_ae_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (T : β → ℝ≥0∞) :
    measurableCover μ (T ∘ e) =ᵐ[μ] measurableCover ν T ∘ e := by
  have hm := measurable_measurableCover ν T
  refine (measurableCover_ae_le (hm.comp e.measurable)
    (Eventually.of_forall fun a => le_measurableCover ν T (e a))).antisymm ?_
  have hW : Measurable (measurableCover μ (T ∘ e)) := measurable_measurableCover _ _
  have h1 : measurableCover ν T ≤ᵐ[ν] measurableCover μ (T ∘ e) ∘ e.symm :=
    measurableCover_ae_le (hW.comp e.symm.measurable) (Eventually.of_forall fun b => by
      have := le_measurableCover μ (T ∘ e) (e.symm b)
      simpa using this)
  filter_upwards [he.quasiMeasurePreserving.ae h1] with a ha
  rw [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at ha
  exact ha

/-- **Lemma 1.2.5** (p. 10) through a measure-preserving equivalence with a product: if
`e : α ≃ β × γ` carries `μ` to `ν × κ`, then `a ↦ (e a).1` is perfect. -/
theorem measurableCover_comp_fst_comp_ae_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Measure γ} [IsProbabilityMeasure κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e μ (ν.prod κ)) (T : β → ℝ≥0∞) :
    measurableCover μ (fun a => T (e a).1) =ᵐ[μ] fun a => measurableCover ν T (e a).1 :=
  (measurableCover_comp_measurableEquiv_ae_eq e he (T ∘ Prod.fst)).trans
    (he.quasiMeasurePreserving.ae_eq_comp (measurableCover_comp_fst_ae_eq (μ₁ := ν) (μ₂ := κ) T))

end Perfect

section Canonical

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

-- `seqInitTail` and `measurePreserving_seqInitTail` duplicate `seqSplitAt` and
-- `measurePreserving_seqSplitAt` in `EmpiricalProcess.Statistics.Poissonization`, which cannot be
-- imported cheaply here.

/-- Split a sequence into its first `k` terms and the shifted remainder. -/
def seqInitTail (k : ℕ) : (ℕ → 𝒳) ≃ᵐ (Fin k → 𝒳) × (ℕ → 𝒳) where
  toFun ω := (fun j => ω j, fun i => ω (k + i))
  invFun p i := if h : i < k then p.1 ⟨i, h⟩ else p.2 (i - k)
  left_inv ω := by
    funext i
    by_cases h : i < k
    · simp [h]
    · simp only [h, dite_false]
      congr 1
      omega
  right_inv p := by
    refine Prod.ext (funext fun j => by simp [j.2]) (funext fun i => ?_)
    simp
  measurable_toFun :=
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i => ?_
    show Measurable fun p : (Fin k → 𝒳) × (ℕ → 𝒳) =>
      if h : i < k then p.1 ⟨i, h⟩ else p.2 (i - k)
    by_cases h : i < k
    · simp only [h, dite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, dite_false]
      exact (measurable_pi_apply _).comp measurable_snd

/-- The split `ω ↦ ((ω₀, …, ω_{k−1}), (ω_k, ω_{k+1}, …))` carries `P^∞` to `P^k × P^∞`. -/
theorem measurePreserving_seqInitTail (P : Measure 𝒳) [IsProbabilityMeasure P] (k : ℕ) :
    MeasurePreserving (seqInitTail k) (canonLaw P)
      ((Measure.pi fun _ : Fin k => P).prod (canonLaw P)) := by
  set A : (ℕ → 𝒳) → Fin k → 𝒳 := fun ω j => ω j
  set B : (ℕ → 𝒳) → ℕ → 𝒳 := fun ω i => ω (k + i)
  have hA : Measurable A := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hB : Measurable B := measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x)
    (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hi
  have hST : Disjoint {i : ℕ | i < k} {i | k ≤ i} :=
    Set.disjoint_left.2 fun i (h1 : i < k) (h2 : k ≤ i) => absurd h1 (not_lt.2 h2)
  have hind := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi hST
  have hAB : IndepFun A B (canonLaw P) := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) ?_
    · show MeasurableSpace.comap A MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : ℕ | i < k}) =>
        MeasurableSpace.comap (fun ω : ℕ → 𝒳 => ω i) inferInstance) (j : ℕ) j.2 le_rfl
    · show MeasurableSpace.comap B MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂_of_le (f := fun i (_ : i ∈ {i : ℕ | k ≤ i}) =>
        MeasurableSpace.comap (fun ω : ℕ → 𝒳 => ω i) inferInstance) (k + i)
        (Nat.le_add_right k i) le_rfl
  have hmA : (canonLaw P).map A = Measure.pi fun _ : Fin k => P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P) Fin.val_injective
  have hmB : (canonLaw P).map B = canonLaw P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => P)
      (f := fun i => k + i) fun i j h => by simpa using h
  refine ⟨(seqInitTail k).measurable, ?_⟩
  have : (seqInitTail k : (ℕ → 𝒳) → (Fin k → 𝒳) × (ℕ → 𝒳)) = fun ω => (A ω, B ω) := rfl
  rw [this, (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB,
    hmA, hmB]

variable (P : Measure 𝒳) [IsProbabilityMeasure P]

/-- **Lemma 1.2.5** (p. 10) on the canonical space: the projection `ω ↦ (ω₀, …, ω_{n−1})` of
`(𝒳^∞, P^∞)` onto `(𝒳ⁿ, Pⁿ)` is perfect for `[0, ∞]`-valued maps. -/
theorem measurableCover_canonLaw_comp_init_ae_eq (n : ℕ) (T : (Fin n → 𝒳) → ℝ≥0∞) :
    measurableCover (canonLaw P) (fun ω => T fun i => ω i) =ᵐ[canonLaw P]
      fun ω => measurableCover (Measure.pi fun _ : Fin n => P) T fun i => ω i :=
  measurableCover_comp_fst_comp_ae_eq (seqInitTail n) (measurePreserving_seqInitTail P n) T

/-- The projection onto the first `n` coordinates carries `P^∞` to `Pⁿ`. -/
theorem measurePreserving_canonLaw_init (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → 𝒳) (i : Fin n) => ω i) (canonLaw P)
      (Measure.pi fun _ : Fin n => P) :=
  ⟨measurable_pi_iff.2 fun _ => measurable_pi_apply _,
    map_sample_eq_pi measurable_canonSample (iIndepFun_canonSample P) (map_canonSample P) n⟩

/-- **Lemma 1.2.5** (p. 10) on the canonical space: every coordinate projection `ω ↦ ωₙ` of
`(𝒳^∞, P^∞)` onto `(𝒳, P)` is perfect for `[0, ∞]`-valued maps. -/
theorem measurableCover_canonLaw_comp_eval_ae_eq (n : ℕ) (T : 𝒳 → ℝ≥0∞) :
    measurableCover (canonLaw P) (fun ω => T (ω n)) =ᵐ[canonLaw P]
      fun ω => measurableCover P T (ω n) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) (Fin.last n)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => P)
      (P.prod (Measure.pi fun _ : Fin n => P)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) (Fin.last n)
  have he1 : ∀ y : Fin (n + 1) → 𝒳, (e y).1 = y (Fin.last n) := fun y => rfl
  have h1 := measurableCover_canonLaw_comp_init_ae_eq P (n + 1) (fun y => T (e y).1)
  have h2 := (measurePreserving_canonLaw_init P (n + 1)).quasiMeasurePreserving.ae_eq_comp
    (measurableCover_comp_fst_comp_ae_eq e he T)
  simp only [he1] at h1 h2
  exact h1.trans h2

end Canonical

/-! ### Problem 2.4.1 -/

section Envelope

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
  {𝓕 : Set (𝒳 → ℝ)}

/-- A `[0, ∞]`-valued `t` is at most `1 + ∑ₙ 1{n + 1 ≤ t}`. -/
theorem le_one_add_tsum_indicator (t : ℝ≥0∞) :
    t ≤ 1 + ∑' n : ℕ, if (n : ℝ≥0∞) + 1 ≤ t then 1 else 0 := by
  rcases eq_or_ne t ⊤ with rfl | ht
  · have : (∑' n : ℕ, if (n : ℝ≥0∞) + 1 ≤ ⊤ then (1 : ℝ≥0∞) else 0) = ⊤ := by
      simp only [le_top, ↓reduceIte]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [this, add_top]
  set k : ℕ := ⌊t.toReal⌋₊ with hk
  have hkt : (k : ℝ≥0∞) ≤ t := by
    rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  have htk : t ≤ 1 + k := by
    rw [← ENNReal.ofReal_toReal ht, add_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
  refine htk.trans (add_le_add le_rfl ?_)
  calc (k : ℝ≥0∞) = ∑ _n ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
    _ = ∑ n ∈ Finset.range k, (if (n : ℝ≥0∞) + 1 ≤ t then 1 else 0) :=
        Finset.sum_congr rfl fun n hn => by
          have : (n : ℝ≥0∞) + 1 ≤ t := (show (n : ℝ≥0∞) + 1 ≤ k by
            exact_mod_cast Finset.mem_range.1 hn).trans hkt
          simp only [this, ↓reduceIte]
    _ ≤ _ := ENNReal.sum_le_tsum _

omit [IsProbabilityMeasure P] in
/-- The increment identity: `f(ωₙ) − P f = (n + 1)(ℙₙ₊₁ − P) f − n (ℙₙ − P) f`. -/
theorem sub_integral_eq_empDev (f : 𝒳 → ℝ) (n : ℕ) (ω : ℕ → 𝒳) :
    f (ω n) - ∫ z, f z ∂P =
      ((n : ℝ) + 1) * empDev P canonSample (n + 1) f ω - n * empDev P canonSample n f ω := by
  unfold empDev canonSample
  rw [Finset.sum_range_succ]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring

/-- **Problem 2.4.1** (p. 189), first assertion: for a `P`-Glivenko–Cantelli class,
`P* sup_{f ∈ 𝓕} |f − P f| < ∞`. The members need not be measurable; see the module docstring
for the proof. -/
theorem IsGlivenkoCantelli.outerLIntegral_iSup_abs_sub_lt_top (hGC : IsGlivenkoCantelli P 𝓕) :
    outerLIntegral P (fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P|) < ∞ := by
  obtain ⟨-, Δ, hΔm, hΔ, hae⟩ := hGC
  set h : 𝒳 → ℝ≥0∞ := fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P| with hdef
  set H := measurableCover P h with hHdef
  have hHm : Measurable H := measurable_measurableCover P h
  -- the pointwise bound through the increments of `ℙₙ − P`
  have hpt : ∀ (n : ℕ) (ω : ℕ → 𝒳), h (ω n) ≤ ((n : ℝ≥0∞) + 1) * (Δ (n + 1) ω + Δ n ω) := by
    intro n ω
    refine iSup₂_le fun f hf => ?_
    have hle : ∀ k, ENNReal.ofReal |empDev P canonSample k f ω| ≤ Δ k ω := fun k =>
      (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => ENNReal.ofReal |empDev P canonSample k g ω|)
        f hf le_rfl).trans (hΔ k ω)
    rw [sub_integral_eq_empDev f n ω]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ENNReal.ofReal |((n : ℝ) + 1) * empDev P canonSample (n + 1) f ω -
          n * empDev P canonSample n f ω|
        ≤ ENNReal.ofReal (((n : ℝ) + 1) * (|empDev P canonSample (n + 1) f ω| +
            |empDev P canonSample n f ω|)) := by
          refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
            abs_of_nonneg hn0, mul_add]
          gcongr
          linarith
      _ = ((n : ℝ≥0∞) + 1) * (ENNReal.ofReal |empDev P canonSample (n + 1) f ω| +
            ENNReal.ofReal |empDev P canonSample n f ω|) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (abs_nonneg _)
            (abs_nonneg _), ENNReal.ofReal_add hn0 zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
      _ ≤ _ := by gcongr <;> exact hle _
  -- perfectness of the coordinate projections
  have hcov : ∀ n : ℕ, ∀ᵐ ω ∂canonLaw P, H (ω n) ≤ ((n : ℝ≥0∞) + 1) * (Δ (n + 1) ω + Δ n ω) := by
    intro n
    have hU : Measurable fun ω => ((n : ℝ≥0∞) + 1) * (Δ (n + 1) ω + Δ n ω) :=
      measurable_const.mul ((hΔm _).add (hΔm _))
    filter_upwards [measurableCover_ae_le hU (Eventually.of_forall (hpt n)),
      measurableCover_canonLaw_comp_eval_ae_eq P n h] with ω h1 h2
    show measurableCover P h (ω n) ≤ _
    rw [← h2]
    exact h1
  -- the events `{H(ωₙ) ≥ n + 1}` happen finitely often almost surely
  set A : ℕ → Set (ℕ → 𝒳) := fun n => {ω | (n : ℝ≥0∞) + 1 ≤ H (ω n)} with hAdef
  have hBm : ∀ n : ℕ, MeasurableSet {x : 𝒳 | (n : ℝ≥0∞) + 1 ≤ H x} := fun n =>
    measurableSet_le measurable_const hHm
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const (hHm.comp (measurable_pi_apply n))
  have hlim : canonLaw P (limsup A atTop) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae, ae_all_iff.2 hcov] with ω hω hc
    rw [mem_limsup_iff_frequently_mem, not_frequently]
    have hsum : Tendsto (fun n => Δ (n + 1) ω + Δ n ω) atTop (𝓝 0) := by
      simpa using (hω.comp (tendsto_add_atTop_nat 1)).add hω
    filter_upwards [hsum.eventually (gt_mem_nhds one_pos)] with n hn
    simp only [hAdef, mem_ofPred_eq, not_le]
    calc H (ω n) ≤ ((n : ℝ≥0∞) + 1) * (Δ (n + 1) ω + Δ n ω) := hc n
      _ < ((n : ℝ≥0∞) + 1) * 1 :=
          (ENNReal.mul_lt_mul_iff_right (by positivity) (by simp)).2 hn
      _ = (n : ℝ≥0∞) + 1 := mul_one _
  -- independence and the second Borel–Cantelli lemma
  have hind : iIndepSet A (canonLaw P) := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_canonSample P))
      fun i => MeasurableSpace.generateFrom_le ?_
    rintro _ rfl
    exact ⟨_, hBm i, rfl⟩
  have hsum : ∑' n, canonLaw P (A n) ≠ ∞ := by
    intro htop
    have := measure_limsup_eq_one hAm hind htop
    rw [hlim] at this
    exact zero_ne_one this
  have hAP : ∀ n : ℕ, canonLaw P (A n) = P {x | (n : ℝ≥0∞) + 1 ≤ H x} := fun n => by
    have h := Measure.map_apply (μ := canonLaw P) (measurable_canonSample n) (hBm n)
    rw [map_canonSample P n] at h
    exact h.symm
  simp only [hAP] at hsum
  -- integration
  calc outerLIntegral P h = ∫⁻ x, H x ∂P := outerLIntegral_eq_lintegral_measurableCover h
    _ ≤ ∫⁻ x, (1 + ∑' n : ℕ, {y | (n : ℝ≥0∞) + 1 ≤ H y}.indicator 1 x) ∂P := by
        refine lintegral_mono fun x => (le_one_add_tsum_indicator (H x)).trans_eq ?_
        congr 1
        refine tsum_congr fun n => ?_
        by_cases hx : (n : ℝ≥0∞) + 1 ≤ H x
        · simp only [hx, ↓reduceIte,
            indicator_of_mem (show x ∈ {y | (n : ℝ≥0∞) + 1 ≤ H y} from hx), Pi.one_apply]
        · simp only [hx, ↓reduceIte,
            indicator_of_notMem (show x ∉ {y | (n : ℝ≥0∞) + 1 ≤ H y} from hx)]
    _ = 1 + ∑' n : ℕ, P {x | (n : ℝ≥0∞) + 1 ≤ H x} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => (measurable_one.indicator (hBm n)).aemeasurable]
        simp only [lintegral_indicator_one (hBm _)]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, lt_top_iff_ne_top.2 hsum⟩

/-- **Problem 2.4.1** (p. 189), second assertion: a `P`-Glivenko–Cantelli class with
`‖P‖_𝓕 = sup_{f ∈ 𝓕} |P f| < ∞` has `P* sup_{f ∈ 𝓕} |f| < ∞`. -/
theorem IsGlivenkoCantelli.outerLIntegral_iSup_abs_lt_top (hGC : IsGlivenkoCantelli P 𝓕)
    (hP : (⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|) ≠ ∞) :
    outerLIntegral P (fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x|) < ∞ := by
  set c := ⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|
  have hle : ∀ x, (⨆ f ∈ 𝓕, ENNReal.ofReal |f x|) ≤
      (⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P|) + c := fun x =>
    iSup₂_le fun f hf => by
      calc ENNReal.ofReal |f x| ≤ ENNReal.ofReal (|f x - ∫ z, f z ∂P| + |∫ z, f z ∂P|) :=
            ENNReal.ofReal_le_ofReal (by
              have := abs_add_le (f x - ∫ z, f z ∂P) (∫ z, f z ∂P)
              simpa using this)
        _ = ENNReal.ofReal |f x - ∫ z, f z ∂P| + ENNReal.ofReal |∫ z, f z ∂P| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ _ := add_le_add (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) =>
              ENNReal.ofReal |g x - ∫ z, g z ∂P|) f hf le_rfl)
            (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => ENNReal.ofReal |∫ z, g z ∂P|) f hf le_rfl)
  calc outerLIntegral P (fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x|)
      ≤ outerLIntegral P (fun x => (⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P|) + c) :=
        outerLIntegral_mono hle
    _ ≤ outerLIntegral P (fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x - ∫ z, f z ∂P|) +
          outerLIntegral P (fun _ => c) := outerLIntegral_add_le _ _
    _ < ∞ := by
        rw [outerLIntegral_of_measurable measurable_const, lintegral_const, measure_univ,
          mul_one]
        exact ENNReal.add_lt_top.2 ⟨hGC.outerLIntegral_iSup_abs_sub_lt_top,
          lt_top_iff_ne_top.2 hP⟩

/-- **Problem 2.4.1** (p. 189), "`P F* < ∞` for an envelope function `F`": under
`‖P‖_𝓕 < ∞`, a `P`-Glivenko–Cantelli class has a measurable, nonnegative, integrable `E` that
dominates every member off one measurable null set `N`. (The envelope `sup_f |f|` can be
infinite on a null set, so `N` cannot be dropped in general.) -/
theorem IsGlivenkoCantelli.exists_integrable_envelope (hGC : IsGlivenkoCantelli P 𝓕)
    (hP : (⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|) ≠ ∞) :
    ∃ E : 𝒳 → ℝ, Measurable E ∧ Integrable E P ∧ (∀ z, 0 ≤ E z) ∧
      ∃ N : Set 𝒳, MeasurableSet N ∧ P N = 0 ∧ ∀ f ∈ 𝓕, ∀ z ∉ N, |f z| ≤ E z := by
  set h : 𝒳 → ℝ≥0∞ := fun x => ⨆ f ∈ 𝓕, ENNReal.ofReal |f x|
  set H := measurableCover P h
  have hHm : Measurable H := measurable_measurableCover P h
  have hHi : ∫⁻ x, H x ∂P < ∞ := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact hGC.outerLIntegral_iSup_abs_lt_top hP
  refine ⟨fun z => (H z).toReal, hHm.ennreal_toReal, ?_, fun z => ENNReal.toReal_nonneg,
    {z | H z = ∞}, measurableSet_eq_fun hHm measurable_const, ?_, fun f hf z hz => ?_⟩
  · refine ⟨hHm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hHi
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · exact measure_eq_zero_iff_ae_notMem.2 ((ae_lt_top hHm hHi.ne).mono fun z hz => hz.ne)
  · have hz' : H z ≠ ∞ := hz
    have h1 : ENNReal.ofReal |f z| ≤ H z :=
      (le_iSup₂_of_le (f := fun g (_ : g ∈ 𝓕) => ENNReal.ofReal |g z|) f hf le_rfl).trans
        (le_measurableCover P h z)
    exact (ENNReal.ofReal_le_iff_le_toReal hz').1 h1

/-- Setting the members of a Glivenko–Cantelli class to zero on a null set keeps the
Glivenko–Cantelli property. -/
theorem IsGlivenkoCantelli.image_indicator_compl (hGC : IsGlivenkoCantelli P 𝓕) {N : Set 𝒳}
    (hN : P N = 0) : IsGlivenkoCantelli P ((fun f => Nᶜ.indicator f) '' 𝓕) := by
  obtain ⟨hint, Δ, hΔm, hΔ, hae⟩ := hGC
  have hNc : ∀ᵐ z ∂P, z ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
  have heq : ∀ f : 𝒳 → ℝ, Nᶜ.indicator f =ᵐ[P] f := fun f => by
    filter_upwards [hNc] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  refine isGlivenkoCantelli_of_ae_le ?_ hΔm ?_ hae
  · rintro _ ⟨f, hf, rfl⟩
    exact (integrable_congr (heq f)).2 (hint f hf)
  · filter_upwards [ae_forall_coord_of_ae hNc] with ω hω n
    show (⨆ g ∈ (fun f => Nᶜ.indicator f) '' 𝓕,
      ENNReal.ofReal |empDev P canonSample n g ω|) ≤ _
    refine (iSup₂_le fun g hg => ?_).trans (hΔ n ω)
    obtain ⟨f, hf, rfl⟩ := hg
    have hdev : empDev P canonSample n (Nᶜ.indicator f) ω = empDev P canonSample n f ω := by
      unfold empDev
      rw [integral_congr_ae (heq f)]
      congr 2
      exact Finset.sum_congr rfl fun i _ =>
        indicator_of_mem (show canonSample i ω ∈ Nᶜ from hω i) f
    rw [hdev]
    exact le_iSup₂_of_le (f := fun f (_ : f ∈ 𝓕) =>
      ENNReal.ofReal |empDev P canonSample n f ω|) f hf le_rfl

/-! ### Problem 2.4.11 -/

/-- **Problem 2.4.11** (p. 191), first assertion, under the book's hypothesis: a
`P`-Glivenko–Cantelli class with `‖P‖_𝓕 < ∞` is totally bounded in `L₁(P)`: for every `ε > 0`
there is a finite `ε`-net inside `𝓕`. The integrable envelope comes from Problem 2.4.1
(`IsGlivenkoCantelli.exists_integrable_envelope`); the members are set to zero on the null set
off which it dominates them, and `IsGlivenkoCantelli.exists_finset_l1Net` applies. -/
theorem IsGlivenkoCantelli.exists_finset_l1Net_of_iSup_abs_integral_ne_top
    (hGC : IsGlivenkoCantelli P 𝓕) (hP : (⨆ f ∈ 𝓕, ENNReal.ofReal |∫ z, f z ∂P|) ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 1 P < ENNReal.ofReal ε := by
  classical
  obtain ⟨E, -, hEi, hE0, N, -, hN0, hEN⟩ := hGC.exists_integrable_envelope hP
  set ι : (𝒳 → ℝ) → 𝒳 → ℝ := fun f => Nᶜ.indicator f with hιdef
  have hιE : ∀ g ∈ ι '' 𝓕, ∀ z, |g z| ≤ E z := by
    rintro _ ⟨f, hf, rfl⟩ z
    by_cases hz : z ∈ N
    · show |Nᶜ.indicator f z| ≤ E z
      rw [indicator_of_notMem (show z ∉ Nᶜ from not_not.2 hz), abs_zero]; exact hE0 z
    · show |Nᶜ.indicator f z| ≤ E z
      rw [indicator_of_mem (show z ∈ Nᶜ from hz)]; exact hEN f hf z hz
  obtain ⟨S', hS', hnet⟩ := (hGC.image_indicator_compl hN0).exists_finset_l1Net hEi hιE hε
  have hchoice : ∀ g, ∃ f, g ∈ ι '' 𝓕 → f ∈ 𝓕 ∧ ι f = g := fun g => by
    by_cases hg : g ∈ ι '' 𝓕
    · obtain ⟨f, hf, rfl⟩ := hg; exact ⟨f, fun _ => ⟨hf, rfl⟩⟩
    · exact ⟨g, fun h => absurd h hg⟩
  choose σ hσ using hchoice
  have hιae : ∀ f : 𝒳 → ℝ, ι f =ᵐ[P] f := fun f => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with z hz
    exact indicator_of_mem (show z ∈ Nᶜ from hz) f
  refine ⟨S'.image σ, fun g hg => ?_, fun f hf => ?_⟩
  · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
    exact (hσ g' (hS' hg')).1
  · obtain ⟨g', hg', hfg⟩ := hnet (ι f) ⟨f, hf, rfl⟩
    refine ⟨σ g', Finset.mem_image_of_mem σ hg', ?_⟩
    have hg'σ := (hσ g' (hS' hg')).2
    rw [← eLpNorm_congr_ae ((hιae f).sub (hιae (σ g'))), hg'σ]
    exact hfg

/-- The pointwise splitting used for Problem 2.4.11 in `L_r`: for `0 ≤ d ≤ 2E`, `p ≥ 1` and
`M ≥ 0`, `d^p ≤ (2M)^{p−1} d + 1{M < E} (2E)^p`. -/
theorem rpow_le_mul_add_indicator {d E M p : ℝ} (hd : 0 ≤ d) (hdE : d ≤ 2 * E) (hM : 0 ≤ M)
    (hp : 1 ≤ p) :
    d ^ p ≤ (2 * M) ^ (p - 1) * d + (if M < E then (2 * E) ^ p else 0) := by
  rcases le_or_gt E M with hEM | hME
  · simp only [not_lt.2 hEM, ↓reduceIte, add_zero]
    rcases hd.eq_or_lt with rfl | hd'
    · rw [Real.zero_rpow (by linarith), mul_zero]
    · have hsplit : d ^ p = d ^ (p - 1) * d := by
        rw [← Real.rpow_add_one hd'.ne']; ring_nf
      rw [hsplit]
      gcongr
      all_goals linarith
  · simp only [hME, ↓reduceIte]
    have h1 : d ^ p ≤ (2 * E) ^ p := Real.rpow_le_rpow hd hdE (by linarith)
    have h2 : 0 ≤ (2 * M) ^ (p - 1) * d := mul_nonneg (Real.rpow_nonneg (by linarith) _) hd
    linarith

/-- **Problem 2.4.11** (p. 191), second assertion: a `P`-Glivenko–Cantelli class with an
envelope `F` in `L_r(P)`, `1 ≤ r < ∞`, is totally bounded in `L_r(P)`: for every `ε > 0` there is
a finite `ε`-net inside `𝓕`. The book states it for `1 < r < ∞`; the envelope need not be
measurable (only almost everywhere strongly measurable). With
`|f − g|^r ≤ (2M)^{r−1} |f − g| + (2F)^r 1{F > M}`, an `L₁(P)` net
(`IsGlivenkoCantelli.exists_finset_l1Net`) of small enough radius is an `L_r(P)` net. -/
theorem IsGlivenkoCantelli.exists_finset_lpNet (hGC : IsGlivenkoCantelli P 𝓕) {r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hr : r ≠ ∞) {F : 𝒳 → ℝ} (hFr : MemLp F r P)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) r P < ENNReal.ofReal ε := by
  have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr1).ne'
  set p : ℝ := r.toReal with hpdef
  have hp1 : 1 ≤ p := by
    rw [hpdef, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hr hr1
  have hp0 : 0 < p := by linarith
  -- a measurable version `E` of the envelope
  set G : 𝒳 → ℝ := hFr.aestronglyMeasurable.aemeasurable.mk F with hGdef
  have hGm : Measurable G := hFr.aestronglyMeasurable.aemeasurable.measurable_mk
  have hFG : F =ᵐ[P] G := hFr.aestronglyMeasurable.aemeasurable.ae_eq_mk
  set E : 𝒳 → ℝ := fun z => |G z| with hEdef
  have hEm : Measurable E := continuous_abs.measurable.comp hGm
  have hEr : ∫⁻ z, ‖G z‖ₑ ^ p ∂P < ∞ := by
    have h := ((memLp_congr_ae hFG).1 hFr).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr hGm.aestronglyMeasurable] at h
    have h' := ENNReal.rpow_lt_top_iff_of_pos (by rw [one_div]; exact inv_pos.2 hp0) |>.1 h
    exact h'
  have hfE : ∀ f ∈ 𝓕, ∀ᵐ z ∂P, |f z| ≤ E z := fun f hf => by
    filter_upwards [hFG] with z hz
    exact (hF f hf z).trans (hz ▸ le_abs_self _)
  -- the tail term
  set τ : ℕ → ℝ≥0∞ := fun M => ∫⁻ z, ENNReal.ofReal
    (if (M : ℝ) < E z then (2 * E z) ^ p else 0) ∂P with hτdef
  have hτm : ∀ M : ℕ, Measurable fun z => ENNReal.ofReal
      (if (M : ℝ) < E z then (2 * E z) ^ p else 0) := fun M =>
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const hEm)
      ((measurable_const.mul hEm).pow_const p) measurable_const)
  have hbound : ∫⁻ z, ENNReal.ofReal ((2 * E z) ^ p) ∂P ≠ ∞ := by
    have he : ∀ z, ENNReal.ofReal ((2 * E z) ^ p) = ENNReal.ofReal (2 ^ p) * ‖G z‖ₑ ^ p :=
      fun z => by
        rw [Real.mul_rpow zero_le_two (abs_nonneg _), ENNReal.ofReal_mul (by positivity),
          Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    simp only [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEr.ne
  have hτ : Tendsto τ atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0)
      (fun z => ENNReal.ofReal ((2 * E z) ^ p)) hτm
      (fun M => Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal (by
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (by have := abs_nonneg (G z); linarith) _)) hbound
      (Eventually.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈E z⌉₊] with M hM
        have : E z ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        simp only [not_lt.2 this, ↓reduceIte, ENNReal.ofReal_zero])
    simpa only [lintegral_zero] using h
  -- the choice of the constants
  have hε2 : 0 < ε ^ p / 2 := by positivity
  obtain ⟨M, hM⟩ := (hτ.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε2))).exists
  set c : ℝ := (2 * (M : ℝ)) ^ (p - 1) with hcdef
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set δ : ℝ := ε ^ p / 2 / (c + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hcδ : c * δ < ε ^ p / 2 := by
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨S, hS, hnet⟩ := hGC.exists_finset_l1Net (hFr.integrable hr1) hF hδ
  refine ⟨S, hS, fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f hf
  have hgF := hS hg
  have hfi := hGC.1 f hf
  have hgi := hGC.1 g hgF
  -- the integral of `|f − g|^p`
  have hpt : ∀ᵐ z ∂P, ‖(f - g) z‖ₑ ^ p ≤ ENNReal.ofReal c * ‖(f - g) z‖ₑ +
      ENNReal.ofReal (if (M : ℝ) < E z then (2 * E z) ^ p else 0) := by
    filter_upwards [hfE f hf, hfE g hgF] with z h1 h2
    have hd : |f z - g z| ≤ 2 * E z := (abs_sub _ _).trans (by linarith)
    have := rpow_le_mul_add_indicator (abs_nonneg (f z - g z)) hd (Nat.cast_nonneg M) hp1
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      hp0.le, ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (mul_nonneg hc0 (abs_nonneg _))
      (by split_ifs <;> positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have hint : ∫⁻ z, ‖(f - g) z‖ₑ ^ p ∂P < ENNReal.ofReal (ε ^ p) := by
    calc ∫⁻ z, ‖(f - g) z‖ₑ ^ p ∂P
        ≤ ∫⁻ z, (ENNReal.ofReal c * ‖(f - g) z‖ₑ +
            ENNReal.ofReal (if (M : ℝ) < E z then (2 * E z) ^ p else 0)) ∂P :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal c * eLpNorm (f - g) 1 P + τ M := by
          rw [lintegral_add_right' _ (hτm M).aemeasurable,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_eNorm]
          exact (hfi.sub hgi).aestronglyMeasurable
      _ < ENNReal.ofReal (ε ^ p / 2) + ENNReal.ofReal (ε ^ p / 2) := by
          have hA : ENNReal.ofReal c * eLpNorm (f - g) 1 P ≤ ENNReal.ofReal (ε ^ p / 2) :=
            calc ENNReal.ofReal c * eLpNorm (f - g) 1 P ≤ ENNReal.ofReal c * ENNReal.ofReal δ :=
                  mul_le_mul_right hfg.le _
              _ = ENNReal.ofReal (c * δ) := (ENNReal.ofReal_mul hc0).symm
              _ ≤ _ := ENNReal.ofReal_le_ofReal hcδ.le
          exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA)
            hA hM
      _ = ENNReal.ofReal (ε ^ p) := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
  refine ⟨g, hg, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr (hfi.sub hgi).aestronglyMeasurable,
    ← hpdef]
  calc (∫⁻ z, ‖(f - g) z‖ₑ ^ p ∂P) ^ (1 / p) < ENNReal.ofReal (ε ^ p) ^ (1 / p) :=
        ENNReal.rpow_lt_rpow hint (by positivity)
    _ = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
          Real.rpow_rpow_inv hε.le hp0.ne']

end Envelope

/-! ### Non-vacuity -/

/-- **Non-vacuity of Problem 2.4.1**: the half-lines `{1_{(−∞, t]} : t ∈ ℝ}` are
`P`-Glivenko–Cantelli for every `P` on `ℝ` (`isGlivenkoCantelli_Iic`), so
`P* sup_t |1_{(−∞, t]} − P(−∞, t]| < ∞`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    outerLIntegral P (fun x => ⨆ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)),
      ENNReal.ofReal |f x - ∫ z, f z ∂P|) < ∞ :=
  (isGlivenkoCantelli_Iic P).outerLIntegral_iSup_abs_sub_lt_top

/-- **Non-vacuity of Problem 2.4.11 in `L_r`**: the half-lines are totally bounded in
`L_r(P)` for every `1 ≤ r < ∞` (constant envelope `1`). -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr : r ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ range (fun t : ℝ => (Iic t).indicator 1) ∧
      ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∃ g ∈ S,
        eLpNorm (f - g) r P < ENNReal.ofReal ε :=
  (isGlivenkoCantelli_Iic P).exists_finset_lpNet hr1 hr (memLp_const (1 : ℝ)) (by
    rintro _ ⟨t, rfl⟩ z
    by_cases hz : z ∈ Iic t
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]) hε

/-- **Non-vacuity of Problem 2.4.11 under `‖P‖_𝓕 < ∞`**: the half-lines have `|P f| ≤ 1`. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℝ → ℝ), (S : Set (ℝ → ℝ)) ⊆ range (fun t : ℝ => (Iic t).indicator 1) ∧
      ∀ f ∈ range (fun t : ℝ => (Iic t).indicator (1 : ℝ → ℝ)), ∃ g ∈ S,
        eLpNorm (f - g) 1 P < ENNReal.ofReal ε := by
  refine (isGlivenkoCantelli_Iic P).exists_finset_l1Net_of_iSup_abs_integral_ne_top
    (ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top (iSup₂_le ?_)) hε
  rintro _ ⟨t, rfl⟩
  rw [ENNReal.ofReal_le_one, integral_indicator_one measurableSet_Iic]
  rw [abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- The spikes `{k 1_{{1}} : k ∈ ℕ}`, used to show that the envelope `sup_f |f|` of a
Glivenko–Cantelli class with `‖P‖_𝓕 < ∞` can be infinite on a null set. -/
noncomputable def spikesAtOne : Set (ℝ → ℝ) := range fun k : ℕ => ({1} : Set ℝ).indicator fun _ => (k : ℝ)

/-- Under the point mass at `0`, `spikesAtOne` is Glivenko–Cantelli: almost surely no observation
equals `1`, and then `ℙₙ f = P f = 0` for every member. -/
theorem isGlivenkoCantelli_spikesAtOne :
    IsGlivenkoCantelli (Measure.dirac (0 : ℝ)) spikesAtOne := by
  have h1 : ∀ᵐ z ∂Measure.dirac (0 : ℝ), z ∉ ({1} : Set ℝ) := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (by norm_num)
  have hf0 : ∀ f ∈ spikesAtOne, f =ᵐ[Measure.dirac (0 : ℝ)] 0 := by
    rintro _ ⟨k, rfl⟩
    filter_upwards [h1] with z hz
    simp [indicator_of_notMem hz]
  refine isGlivenkoCantelli_of_ae_le (fun f hf => (integrable_congr (hf0 f hf)).2
    (integrable_zero _ _ _)) (D := fun _ _ => 0) (fun _ => measurable_const) ?_
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  filter_upwards [ae_forall_coord_of_ae h1] with ω hω n
  refine iSup₂_le fun f hf => le_of_eq ?_
  obtain ⟨k, rfl⟩ := hf
  rw [ENNReal.ofReal_eq_zero, abs_nonpos_iff]
  unfold empDev canonSample
  rw [integral_congr_ae (hf0 _ ⟨k, rfl⟩)]
  simp [indicator_of_notMem (hω _)]

/-- **The envelope of Problem 2.4.1 can be infinite on a null set**: `spikesAtOne` is
Glivenko–Cantelli under the point mass at `0` with `‖P‖_𝓕 = 0`, yet `sup_f |f(1)| = ∞`, so it has
no real-valued envelope, and the null set in `IsGlivenkoCantelli.exists_integrable_envelope`
cannot be dropped. -/
theorem iSup_abs_spikesAtOne_eq_top :
    (⨆ f ∈ spikesAtOne, ENNReal.ofReal |∫ z, f z ∂Measure.dirac (0 : ℝ)|) = 0 ∧
      (⨆ f ∈ spikesAtOne, ENNReal.ofReal |f 1|) = ∞ := by
  refine ⟨le_antisymm (iSup₂_le fun f hf => ?_) zero_le, ?_⟩
  · obtain ⟨k, rfl⟩ := hf
    rw [integral_dirac]
    simp
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (r : ℝ)
    refine le_iSup₂_of_le (f := fun f (_ : f ∈ spikesAtOne) => ENNReal.ofReal |f 1|) _ ⟨k, rfl⟩ ?_
    simp only [indicator_of_mem (mem_singleton (1 : ℝ)), Nat.abs_cast]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hk

end EmpiricalProcess
