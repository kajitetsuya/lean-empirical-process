/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingMeasure

/-!
# Lag measures from any coupling

`HasBlockCoupling μ X lag` says that `lag` bounds the cost of coupling later blocks with independent copies. This is all
that the chaining uses, together with a finite total mass of `lagSum μ X lag`. The measures `lagMeasure μ X` have this property
(`hasBlockCoupling_lagMeasure`), and so do the measures of a copy that is independent of the past
(`DependentEmpiricalProcess.IndependentCopy`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳}
  {lag : ℕ → Measure 𝒳}

/-- Every later block can be coupled with an independent copy, at a cost bounded by the measures `lag`. -/
def HasBlockCoupling (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (lag : ℕ → Measure 𝒳) : Prop :=
  ∀ t k m : ℕ, ∃ γ : Measure (((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ.map (fun ω => (pastTuple X t ω, blockTuple X (t + k) m ω)) ∧
      γ.map (fun p => (p.1.1, p.2)) = (μ.map (pastTuple X t)).prod (μ.map (blockTuple X (t + k) m)) ∧
      ∀ (i : Fin m) (g : 𝒳 → ℝ≥0∞), Measurable g →
        ∫⁻ p in {p | p.1.2 i ≠ p.2 i}, (g (p.1.2 i) + g (p.2 i)) ∂γ ≤ ∫⁻ x, g x ∂lag (k + i)

theorem hasBlockCoupling_lagMeasure [StandardBorelSpace 𝒳] [Nonempty 𝒳] [IsProbabilityMeasure μ]
    (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) : HasBlockCoupling μ X (lagMeasure μ X) :=
  fun t k m => by
    rw [hst.map_blockTuple hXm]
    exact exists_block_coupling hXm hst t k m

/-- The coupling of two blocks that are `k` apart, without the variables before them. -/
theorem HasBlockCoupling.exists_blocks [MeasurableEq 𝒳] [IsProbabilityMeasure μ] (hcp : HasBlockCoupling μ X lag) (hXm : ∀ i, Measurable (X i))
    (s q k m : ℕ) : ∃ γ : Measure (((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ.map (fun ω => (blockTuple X s q ω, blockTuple X (s + q + k) m ω)) ∧
      γ.map (fun p => (p.1.1, p.2)) = (μ.map (blockTuple X s q)).prod (μ.map (blockTuple X (s + q + k) m)) ∧
      ∀ (i : Fin m) (g : 𝒳 → ℝ≥0∞), Measurable g →
        ∫⁻ p in {p | p.1.2 i ≠ p.2 i}, (g (p.1.2 i) + g (p.2 i)) ∂γ ≤ ∫⁻ x, g x ∂lag (k + i) := by
  obtain ⟨γ, hγ, h1, h2, h3⟩ := hcp (s + q) k m
  let r₁ : (Fin (s + q) → 𝒳) → Fin q → 𝒳 := fun x i => x (Fin.natAdd s i)
  have m₁ : Measurable r₁ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  let r : ((Fin (s + q) → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) → ((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) :=
    fun p => ((r₁ p.1.1, p.1.2), p.2)
  have mr : Measurable r := by fun_prop
  have hp := measurable_pastTuple hXm (s + q)
  have hb := measurable_blockTuple hXm (s + q + k) m
  refine ⟨γ.map r, (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 hγ, ?_, ?_, fun i g hg => ?_⟩
  · have h := congrArg (Measure.map fun p : (Fin (s + q) → 𝒳) × (Fin m → 𝒳) => (r₁ p.1, p.2)) h1
    rw [Measure.map_map (by fun_prop) measurable_fst, Measure.map_map (by fun_prop) (hp.prodMk hb)] at h
    rw [Measure.map_map measurable_fst mr]
    exact h
  · have h := congrArg (Measure.map fun p : (Fin (s + q) → 𝒳) × (Fin m → 𝒳) => (r₁ p.1, p.2)) h2
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (s + q)
    have := isProbabilityMeasure_map_blockTuple (μ := μ) hXm (s + q + k) m
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [Measure.map_map (by fun_prop) mr]
    refine h.trans ?_
    have h5 := Measure.map_prod_map (μ.map (pastTuple X (s + q))) (μ.map (blockTuple X (s + q + k) m)) m₁ measurable_id
    rw [Measure.map_id] at h5
    refine h5.symm.trans ?_
    rw [Measure.map_map m₁ hp]
    rfl
  · have hN : MeasurableSet {p : ((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) | p.1.2 i ≠ p.2 i} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    have hgm : Measurable fun p : ((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.1.2 i) + g (p.2 i) :=
      (hg.comp (by fun_prop : Measurable fun p : ((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.1.2 i)).add
        (hg.comp (by fun_prop : Measurable fun p : ((Fin q → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.2 i))
    rw [setLIntegral_map hN hgm mr]
    exact h3 i g hg

theorem _root_.StrictMono.apply_add_le {a : ℕ → ℕ} (ha : StrictMono a) (s i : ℕ) : a s + i ≤ a (s + i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (ha (Nat.lt_succ_self (s + i))))

/-- **Couplings along any increasing sequence of times.** If the measures of the lags decrease with the lag, then they also
serve for the observations at times `a 0 < a 1 < ⋯`, which need not be stationary. -/
theorem HasBlockCoupling.comp_strictMono [MeasurableEq 𝒳] (hcp : HasBlockCoupling μ X lag) (hXm : ∀ i, Measurable (X i)) (hlag : Antitone lag)
    {a : ℕ → ℕ} (ha : StrictMono a) : HasBlockCoupling μ (fun i => X (a i)) lag := fun t k m => by
  obtain ⟨T, hT, hTk⟩ : ∃ T, (∀ i < t, a i < T) ∧ T + k ≤ a (t + k) := by
    rcases t with _ | t
    · exact ⟨0, fun i hi => absurd hi (by omega), by simpa using ha.id_le k⟩
    · refine ⟨a t + 1, fun i hi => Nat.lt_succ_of_le (ha.monotone (by omega)), ?_⟩
      have := ha.apply_add_le (t + 1) k
      have := ha (show t < t + 1 by omega)
      omega
  have hi : ∀ i, a (t + k) + i ≤ a (t + k + i) := ha.apply_add_le (t + k)
  have hiM : ∀ i : Fin m, a (t + k + i) - a (t + k) < a (t + k + m) - a (t + k) := fun i => by
    have := ha (show t + k + i < t + k + m by omega)
    have := hi i
    omega
  set M := a (t + k + m) - a (t + k) with hM
  obtain ⟨γ, hγ, h1, h2, h3⟩ := hcp T (a (t + k) - T) M
  have hTs : T + (a (t + k) - T) = a (t + k) := by omega
  rw [hTs] at h1 h2
  let r₁ : (Fin T → 𝒳) → Fin t → 𝒳 := fun x i => x ⟨a i, hT i i.2⟩
  let r₂ : (Fin M → 𝒳) → Fin m → 𝒳 := fun x i => x ⟨a (t + k + i) - a (t + k), hiM i⟩
  have m₁ : Measurable r₁ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have m₂ : Measurable r₂ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  let r : ((Fin T → 𝒳) × (Fin M → 𝒳)) × (Fin M → 𝒳) → ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) :=
    fun p => ((r₁ p.1.1, r₂ p.1.2), r₂ p.2)
  have mr : Measurable r := by fun_prop
  have hp := measurable_pastTuple hXm T
  have hb := measurable_blockTuple hXm (a (t + k)) M
  have eb : (r₂ ∘ blockTuple X (a (t + k)) M) = blockTuple (fun i => X (a i)) (t + k) m := by
    ext ω i
    change X (a (t + k) + (a (t + k + i) - a (t + k))) ω = X (a (t + k + i)) ω
    rw [Nat.add_sub_cancel' ((Nat.le_add_right _ _).trans (hi i))]
  refine ⟨γ.map r, (Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 hγ, ?_, ?_, fun i g hg => ?_⟩
  · have h := congrArg (Measure.map fun p : (Fin T → 𝒳) × (Fin M → 𝒳) => (r₁ p.1, r₂ p.2)) h1
    rw [Measure.map_map (by fun_prop) measurable_fst, Measure.map_map (by fun_prop) (hp.prodMk hb)] at h
    rw [Measure.map_map measurable_fst mr]
    refine h.trans ?_
    rw [← eb]; rfl
  · have h := congrArg (Measure.map fun p : (Fin T → 𝒳) × (Fin M → 𝒳) => (r₁ p.1, r₂ p.2)) h2
    have : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      have h4 := congrArg (fun ν => ν univ) h1
      simp only [Measure.map_apply measurable_fst .univ, Measure.map_apply (hp.prodMk hb) .univ, preimage_univ, measure_univ] at h4
      exact h4.symm
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm T
    have := isProbabilityMeasure_map_blockTuple (μ := μ) hXm (a (t + k)) M
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    rw [Measure.map_map (by fun_prop) mr]
    refine h.trans ?_
    have h5 := Measure.map_prod_map (μ.map (pastTuple X T)) (μ.map (blockTuple X (a (t + k)) M)) m₁ m₂
    refine h5.symm.trans ?_
    rw [Measure.map_map m₁ hp, Measure.map_map m₂ hb, eb]
    rfl
  · have hN : MeasurableSet {p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) | p.1.2 i ≠ p.2 i} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    have hgm : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.1.2 i) + g (p.2 i) :=
      (hg.comp (by fun_prop : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.1.2 i)).add
        (hg.comp (by fun_prop : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => p.2 i))
    rw [setLIntegral_map hN hgm mr]
    refine (h3 ⟨_, hiM i⟩ g hg).trans (lintegral_mono' (hlag ?_) le_rfl)
    have := hi i
    simp only
    omega

variable [IsProbabilityMeasure μ]

/-- **Covariance inequality** from the coupling. -/
theorem abs_integral_mul_sub_le_of_hasBlockCoupling (hXm : ∀ i, Measurable (X i))
    (hcp : HasBlockCoupling μ X lag) (hlag : ∀ k, IsFiniteMeasure (lag k))
    {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M) (i k : ℕ) :
    |∫ ω, f (X i ω) * g (X (i + k + 1) ω) ∂μ - (∫ ω, f (X i ω) ∂μ) * ∫ ω, g (X (i + k + 1) ω) ∂μ| ≤
      M * ∫ x, |g x| ∂lag k := by
  obtain ⟨γ, hγ, h1, h2, h3⟩ := hcp (i + 1) k 1
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM (X 0 (Classical.choice (nonempty_of_isProbabilityMeasure μ))))
  have hga : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have mF : Measurable fun q : (Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳) => f (q.1 (Fin.last i)) * g (q.2 0) :=
    (hf.comp ((measurable_pi_apply _).comp measurable_fst)).mul (hg.comp ((measurable_pi_apply _).comp measurable_snd))
  have m1 : Measurable fun p : ((Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳)) × (Fin 1 → 𝒳) => f (p.1.1 (Fin.last i)) * g (p.1.2 0) :=
    mF.comp measurable_fst
  have m2 : Measurable fun p : ((Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳)) × (Fin 1 → 𝒳) => f (p.1.1 (Fin.last i)) * g (p.2 0) :=
    mF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have b : ∀ x y, |f x * g y| ≤ M * M := fun x y => by
    rw [abs_mul]; exact mul_le_mul (hfM _) (hgM _) (abs_nonneg _) hM
  have i1 : ∫ p, f (p.1.1 (Fin.last i)) * g (p.1.2 0) ∂γ = ∫ ω, f (X i ω) * g (X (i + k + 1) ω) ∂μ := by
    have e := congrArg (fun σ => ∫ q, f (q.1 (Fin.last i)) * g (q.2 0) ∂σ) h1
    rw [integral_map measurable_fst.aemeasurable mF.aestronglyMeasurable, integral_map
      ((measurable_pastTuple hXm _).prodMk (measurable_blockTuple hXm _ _)).aemeasurable mF.aestronglyMeasurable] at e
    refine e.trans (integral_congr_ae (.of_forall fun ω => ?_))
    simp only [pastTuple, blockTuple, Fin.val_last, Fin.val_zero]
    rw [show i + 1 + k + 0 = i + k + 1 by ring]
  have i2 : ∫ p, f (p.1.1 (Fin.last i)) * g (p.2 0) ∂γ = (∫ ω, f (X i ω) ∂μ) * ∫ ω, g (X (i + k + 1) ω) ∂μ := by
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (i + 1)
    have := isProbabilityMeasure_map_blockTuple (μ := μ) hXm (i + 1 + k) 1
    have e := congrArg (fun σ => ∫ q, f (q.1 (Fin.last i)) * g (q.2 0) ∂σ) h2
    rw [integral_map (φ := fun p : ((Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳)) × (Fin 1 → 𝒳) => (p.1.1, p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).aemeasurable mF.aestronglyMeasurable] at e
    have mf : Measurable fun x : Fin (i + 1) → 𝒳 => f (x (Fin.last i)) := hf.comp (measurable_pi_apply _)
    have mg : Measurable fun x : Fin 1 → 𝒳 => g (x 0) := hg.comp (measurable_pi_apply _)
    refine e.trans ((integral_prod_mul (fun x : Fin (i + 1) → 𝒳 => f (x (Fin.last i))) (fun x : Fin 1 → 𝒳 => g (x 0))).trans ?_)
    rw [integral_map (measurable_pastTuple hXm _).aemeasurable mf.aestronglyMeasurable,
      integral_map (measurable_blockTuple hXm _ _).aemeasurable mg.aestronglyMeasurable]
    congr 1
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [blockTuple, Fin.val_zero]
    rw [show i + 1 + k + 0 = i + k + 1 by ring]
  set N : Set (((Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳)) × (Fin 1 → 𝒳)) := {p | p.1.2 0 ≠ p.2 0} with hN
  have hfin := hlag k
  have hgi : Integrable (fun x => |g x|) (lag k) := .of_bound hga.aestronglyMeasurable M (.of_forall fun x => by simpa using hgM x)
  have hpt : ∀ p : ((Fin (i + 1) → 𝒳) × (Fin 1 → 𝒳)) × (Fin 1 → 𝒳),
      ‖f (p.1.1 (Fin.last i)) * g (p.1.2 0) - f (p.1.1 (Fin.last i)) * g (p.2 0)‖ₑ ≤
        N.indicator (fun p => ENNReal.ofReal (M * |g (p.1.2 0)|) + ENNReal.ofReal (M * |g (p.2 0)|)) p := fun p => by
    by_cases h : p.1.2 0 = p.2 0
    · simp [h]
    · rw [indicator_of_mem (show p ∈ N from h), Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_sub, abs_mul, ← mul_add]
      exact mul_le_mul (hfM _) (abs_sub _ _) (abs_nonneg _) hM
  have key : ‖∫ p, (f (p.1.1 (Fin.last i)) * g (p.1.2 0) - f (p.1.1 (Fin.last i)) * g (p.2 0)) ∂γ‖ₑ ≤
      ENNReal.ofReal (M * ∫ x, |g x| ∂lag k) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans ((lintegral_indicator_le _ _).trans ?_))
    refine (h3 0 (fun x => ENNReal.ofReal (M * |g x|)) (hga.const_mul M).ennreal_ofReal).trans (le_of_eq ?_)
    rw [Fin.val_zero, add_zero, ← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul M) (.of_forall fun x => mul_nonneg hM (abs_nonneg _))).symm
  rw [← i1, ← i2, ← integral_sub (.of_bound m1.aestronglyMeasurable (M * M) (.of_forall fun p => b _ _))
    (.of_bound m2.aestronglyMeasurable (M * M) (.of_forall fun p => b _ _))]
  rw [Real.eNorm_eq_ofReal_abs] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg fun _ => abs_nonneg _))).1 key

/-- **Variances of partial sums** of a sequence with a common marginal distribution, for a bounded function, with the measures of a coupling. -/
theorem integral_sum_sub_sq_le_lagSum (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)] {g : 𝒳 → ℝ} (hg : Measurable g) {M : ℝ}
    (hgM : ∀ x, |g x| ≤ M) (q : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range q, (g (X i ω) - ∫ x, g x ∂μ.map (X 0))) ^ 2 ∂μ ≤
      q * (4 * (M * ∫ x, |g x| ∂lagSum μ X lag)) :=
  integral_sum_sub_sq_le_lagSum_of_covariance hXm hid hg hgM (abs_integral_mul_sub_le_of_hasBlockCoupling hXm hcp
    (fun k => isFiniteMeasure_of_le (lagSum μ X lag) ((Measure.le_sum lag k).trans (Measure.le_add_left le_rfl)))
    hg hg hgM hgM) q

/-- **Variances of sums over blocks**, for a bounded function, with the measures of a coupling. -/
theorem integral_sum_add_sub_sq_le_lagSum (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag) [hQ : IsFiniteMeasure (lagSum μ X lag)] {g : 𝒳 → ℝ} (hg : Measurable g) {M : ℝ}
    (hgM : ∀ x, |g x| ≤ M) (r q : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range q, (g (X (r + i) ω) - ∫ x, g x ∂μ.map (X 0))) ^ 2 ∂μ ≤
      q * (4 * (M * ∫ x, |g x| ∂lagSum μ X lag)) := by
  have e : lagSum μ (fun i => X (r + i)) lag = lagSum μ X lag := by rw [lagSum, lagSum, hid]
  have : IsFiniteMeasure (lagSum μ (fun i => X (r + i)) lag) := e ▸ hQ
  have h := integral_sum_sub_sq_le_lagSum_of_covariance (X := fun i => X (r + i)) (lag := lag) (fun i => hXm _)
    (fun i => (hid _).trans (hid _).symm) hg hgM (fun i k => by
      simpa only [add_assoc] using abs_integral_mul_sub_le_of_hasBlockCoupling hXm hcp
        (fun k => isFiniteMeasure_of_le (lagSum μ X lag) ((Measure.le_sum lag k).trans (Measure.le_add_left le_rfl)))
        hg hg hgM hgM (r + i) k) q
  rw [e, hid (r + 0)] at h
  exact h

end DependentEmpiricalProcess
