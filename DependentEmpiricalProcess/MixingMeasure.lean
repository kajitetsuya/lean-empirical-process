/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.NestedCoupling
import DependentEmpiricalProcess.StationaryUniformLaw
import DependentEmpiricalProcess.FiniteMaximal

/-!
# The mixing measure of an absolutely regular stationary sequence

For a stationary sequence with summable coefficients of absolute regularity there is one finite measure `Q` on the space
of observations that controls the dependence for all bounded functions at the same time (Rio 2017, Section 8.3).

* `crossMeasure μ X t k`: the total variation of the difference between the joint distribution of the `t` first
  variables and the path from time `t + k` on, and the product of their distributions, as a measure of the variable at
  time `t + k`. Its mass is at most `2 b (k + 1)`.
* `lagMeasure μ X k`: the limit of these measures as the past grows.
* `mixingMeasure μ X = P + ∑ₖ lagMeasure μ X k`, where `P` is the distribution of the observations.
* `lagSum μ X lag = P + ∑ₖ lag k`: the same with other measures for the lags.

## Main results

* `mixingMeasure_univ_le`: the mass of the mixing measure is at most `1 + 2 ∑ₖ b (k + 1)`.
* `integral_sum_sub_sq_le_mixingMeasure`: the variance of a sum of `q` terms is at most `4 q ‖g‖_∞ ∫ |g| dQ`.
* `exists_block_coupling`: the coupling of a block with an independent copy, with the lag measures as bounds.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω}
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {lag : ℕ → Measure 𝒳}

/-- The variables before time `t`. -/
def pastTuple (X : ℕ → Ω → 𝒳) (t : ℕ) (ω : Ω) : Fin t → 𝒳 := fun i => X i ω

/-- The `q` variables from time `s` on. -/
def blockTuple (X : ℕ → Ω → 𝒳) (s q : ℕ) (ω : Ω) : Fin q → 𝒳 := fun i => X (s + i) ω

theorem measurable_blockTuple (hXm : ∀ i, Measurable (X i)) (s q : ℕ) : Measurable (blockTuple X s q) :=
  measurable_pi_iff.2 fun _ => hXm _

theorem isProbabilityMeasure_map_blockTuple [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (s q : ℕ) :
    IsProbabilityMeasure (μ.map (blockTuple X s q)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_blockTuple hXm s q).aemeasurable).2 inferInstance

/-- The path from time `s` on. -/
def futurePath (X : ℕ → Ω → 𝒳) (s : ℕ) (ω : Ω) : ℕ → 𝒳 := fun i => X (s + i) ω

theorem measurable_pastTuple (hXm : ∀ i, Measurable (X i)) (t : ℕ) : Measurable (pastTuple X t) :=
  measurable_pi_iff.2 fun _ => hXm _

theorem measurable_futurePath (hXm : ∀ i, Measurable (X i)) (s : ℕ) : Measurable (futurePath X s) :=
  measurable_pi_iff.2 fun _ => hXm _

/-- The joint distribution of the past before time `t` and the future from time `t + k` on. -/
noncomputable def jointLaw (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (t k : ℕ) : Measure ((Fin t → 𝒳) × (ℕ → 𝒳)) :=
  μ.map fun ω => (pastTuple X t ω, futurePath X (t + k) ω)

/-- The product of the distributions of the past before time `t` and of the future from time `t + k` on. -/
noncomputable def productLaw (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (t k : ℕ) : Measure ((Fin t → 𝒳) × (ℕ → 𝒳)) :=
  (μ.map (pastTuple X t)).prod (μ.map (futurePath X (t + k)))

/-- The first variable of the future. -/
def nextValue {t : ℕ} (p : (Fin t → 𝒳) × (ℕ → 𝒳)) : 𝒳 := p.2 0

theorem measurable_nextValue {t : ℕ} : Measurable (nextValue (𝒳 := 𝒳) (t := t)) :=
  (measurable_pi_apply 0).comp measurable_snd

/-- The distance between the joint distribution and the product, as a measure of the variable at time `t + k`. -/
noncomputable def crossMeasure (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (t k : ℕ) : Measure 𝒳 :=
  ((jointLaw μ X t k - productLaw μ X t k) + (productLaw μ X t k - jointLaw μ X t k)).map nextValue

/-- The limit of `crossMeasure μ X t k` as `t` tends to infinity, for a stationary sequence. -/
noncomputable def lagMeasure (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (k : ℕ) : Measure 𝒳 :=
  crossMeasure μ X 0 k + Measure.sum fun t => crossMeasure μ X (t + 1) k - crossMeasure μ X t k

/-- **The mixing measure**: the distribution of the observations plus the lag measures. -/
noncomputable def mixingMeasure (μ : Measure Ω) (X : ℕ → Ω → 𝒳) : Measure 𝒳 :=
  μ.map (X 0) + Measure.sum fun k => lagMeasure μ X k

instance isFiniteMeasure_jointLaw [IsFiniteMeasure μ] (t k : ℕ) : IsFiniteMeasure (jointLaw μ X t k) :=
  inferInstanceAs (IsFiniteMeasure (μ.map _))

instance isFiniteMeasure_productLaw [IsFiniteMeasure μ] (t k : ℕ) : IsFiniteMeasure (productLaw μ X t k) :=
  inferInstanceAs (IsFiniteMeasure (Measure.prod _ _))

instance isFiniteMeasure_crossMeasure [IsFiniteMeasure μ] (t k : ℕ) : IsFiniteMeasure (crossMeasure μ X t k) :=
  inferInstanceAs (IsFiniteMeasure (Measure.map _ _))

theorem isProbabilityMeasure_map_futurePath [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (s : ℕ) :
    IsProbabilityMeasure (μ.map (futurePath X s)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_futurePath hXm s).aemeasurable).2 inferInstance

theorem isProbabilityMeasure_map_pastTuple [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (t : ℕ) :
    IsProbabilityMeasure (μ.map (pastTuple X t)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pastTuple hXm t).aemeasurable).2 inferInstance

/-- The path from time `s` on of a stationary sequence has the distribution of the whole path. -/
theorem IsStationary.map_futurePath (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) (s : ℕ) :
    μ.map (futurePath X s) = μ.map (futurePath X 0) := by
  have := hst.map_shift hXm s
  have e : futurePath X 0 = fun ω i => X i ω := by ext ω i; simp [futurePath]
  rw [e]; exact this

theorem IsStationary.map_blockTuple (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) (s q : ℕ) :
    μ.map (blockTuple X s q) = μ.map (pastTuple X q) := by
  have hr : Measurable fun (x : ℕ → 𝒳) (i : Fin q) => x i := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have h := congrArg (Measure.map fun (x : ℕ → 𝒳) (i : Fin q) => x i) (hst.map_shift hXm s)
  rw [Measure.map_map hr (measurable_pi_iff.2 fun i => hXm _), Measure.map_map hr (measurable_pi_iff.2 fun i => hXm _)] at h
  exact h

theorem IsStationary.map_eq (hst : IsStationary μ X) (hXm : ∀ i, Measurable (X i)) (s : ℕ) :
    μ.map (X s) = μ.map (X 0) := (hst.isPairwiseStationary hXm).map_eq s

/-- Mass of the cross measure. -/
theorem crossMeasure_univ_le [IsProbabilityMeasure μ] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (t k : ℕ) :
    crossMeasure μ X t k univ ≤ 2 * ENNReal.ofReal (b (k + 1)) := by
  have hXm := hX.measurable
  have hreg : AbsolutelyRegularLE μ ((inferInstance : MeasurableSpace (Fin t → 𝒳)).comap (pastTuple X t))
      (MeasurableSpace.pi.comap (futurePath X (t + k))) (b (k + 1)) := by
    rcases t with _ | t
    · refine (absolutelyRegularLE_bot (μ := μ) (MeasurableSpace.pi.comap (futurePath X (0 + k)))).mono ?_ le_rfl
        (hX.rate_nonneg _)
      have : pastTuple X 0 = fun _ => Fin.elim0 := by ext ω i; exact i.elim0
      rw [this, MeasurableSpace.comap_const]
    · refine (hX.mixing t (k + 1)).mono ?_ ?_ le_rfl
      · exact ((@measurable_pi_iff _ _ _ (𝒢 t) _ (pastTuple X (t + 1))).2 fun i =>
          (hX.measurable_past i).mono (hX.past_mono (Fin.is_le i)) le_rfl).comap_le
      · exact ((@measurable_pi_iff _ _ _ (ℱ (t + (k + 1))) _ _).2 fun i =>
          (hX.measurable_future _).mono (hX.future_anti (by omega)) le_rfl).comap_le
  have h1 := measurable_pastTuple hXm t
  have h2 := measurable_futurePath hXm (t + k)
  have a : ∀ D, MeasurableSet D → jointLaw μ X t k D ≤ productLaw μ X t k D + ENNReal.ofReal (b (k + 1)) := fun D hD =>
    hreg.measure_map_le h1.comap_le h2.comap_le (comap_measurable _) (comap_measurable _) hD
  have a' : ∀ D, MeasurableSet D → productLaw μ X t k D ≤ jointLaw μ X t k D + ENNReal.ofReal (b (k + 1)) := fun D hD => by
    have h3 := (abs_sub_le_iff.1 (hreg.abs_measureReal_map_sub_le h1.comap_le h2.comap_le (comap_measurable _)
      (comap_measurable _) hD)).2
    have : productLaw μ X t k D = ENNReal.ofReal ((productLaw μ X t k).real D) := (ofReal_measureReal).symm
    rw [this, ← ofReal_measureReal (μ := jointLaw μ X t k), ← ENNReal.ofReal_add measureReal_nonneg hreg.nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    change (productLaw μ X t k).real D - (jointLaw μ X t k).real D ≤ _ at h3
    linarith
  rw [crossMeasure, Measure.map_apply measurable_nextValue .univ, preimage_univ, _root_.add_apply, two_mul]
  exact add_le_add (sub_univ_le a) (sub_univ_le a')

/-- For a stationary sequence, the cross measure increases with the length of the past. -/
theorem crossMeasure_le_succ [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (t k : ℕ) :
    crossMeasure μ X t k ≤ crossMeasure μ X (t + 1) k := by
  let θ : (Fin (t + 1) → 𝒳) × (ℕ → 𝒳) → (Fin t → 𝒳) × (ℕ → 𝒳) := fun p => (fun i => p.1 i.succ, p.2)
  have hθ : Measurable θ :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hp := measurable_pastTuple hXm
  have hf := measurable_futurePath hXm
  let r : (ℕ → 𝒳) → (Fin t → 𝒳) × (ℕ → 𝒳) := fun x => (fun i => x i, fun i => x (t + k + i))
  have hr : Measurable r := (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have e1 : (jointLaw μ X (t + 1) k).map θ = jointLaw μ X t k := by
    have h := congrArg (Measure.map r) (hst.map_futurePath hXm 1)
    rw [Measure.map_map hr (hf 1), Measure.map_map hr (hf 0)] at h
    rw [jointLaw, Measure.map_map hθ ((hp _).prodMk (hf _)), jointLaw]
    refine Eq.trans ?_ (h.trans ?_)
    · congr 1; ext1 ω
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [θ, r, pastTuple, futurePath, add_comm]
      · simp only [Function.comp_apply, θ, r, futurePath]; congr 1; omega
    · congr 1; ext1 ω
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [r, pastTuple, futurePath]
  have e2 : (productLaw μ X (t + 1) k).map θ = productLaw μ X t k := by
    have hs : Measurable fun x : Fin (t + 1) → 𝒳 => fun i : Fin t => x i.succ :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h0 : Measurable fun x : ℕ → 𝒳 => fun i : Fin t => x i := measurable_pi_iff.2 fun i => measurable_pi_apply _
    have h := congrArg (Measure.map fun x : ℕ → 𝒳 => fun i : Fin t => x i) (hst.map_futurePath hXm 1)
    rw [Measure.map_map h0 (hf 1), Measure.map_map h0 (hf 0)] at h
    have h' : (μ.map (pastTuple X (t + 1))).map (fun x : Fin (t + 1) → 𝒳 => fun i : Fin t => x i.succ) =
        μ.map (pastTuple X t) := by
      rw [Measure.map_map hs (hp _)]
      refine Eq.trans ?_ (h.trans ?_)
      · congr 1; ext ω i; simp [pastTuple, futurePath, add_comm]
      · congr 1; ext ω i; simp [pastTuple, futurePath]
    have := isProbabilityMeasure_map_futurePath (μ := μ) hXm (t + 1 + k)
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (t + 1)
    rw [productLaw, productLaw, ← h', hst.map_futurePath hXm (t + k), ← hst.map_futurePath hXm (t + 1 + k)]
    have := Measure.map_prod_map (μ.map (pastTuple X (t + 1))) (μ.map (futurePath X (t + 1 + k))) hs measurable_id
    rw [Measure.map_id] at this
    exact this.symm
  have a := map_sub_map_le (jointLaw μ X (t + 1) k) (productLaw μ X (t + 1) k) hθ
  have a' := map_sub_map_le (productLaw μ X (t + 1) k) (jointLaw μ X (t + 1) k) hθ
  rw [e1, e2] at a a'
  have := Measure.map_mono (add_le_add a a') (measurable_nextValue (𝒳 := 𝒳) (t := t))
  rw [← Measure.map_add _ _ hθ, Measure.map_map measurable_nextValue hθ] at this
  exact this

/-- Forgetting the last variable of the past makes the cross measure smaller. -/
theorem crossMeasure_succ_right_le [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i)) (t k : ℕ) :
    crossMeasure μ X t (k + 1) ≤ crossMeasure μ X (t + 1) k := by
  let θ : (Fin (t + 1) → 𝒳) × (ℕ → 𝒳) → (Fin t → 𝒳) × (ℕ → 𝒳) := fun p => (fun i => p.1 i.castSucc, p.2)
  have hs : Measurable fun x : Fin (t + 1) → 𝒳 => fun i : Fin t => x i.castSucc :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hθ : Measurable θ := (hs.comp measurable_fst).prodMk measurable_snd
  have hp := measurable_pastTuple hXm
  have hf := measurable_futurePath hXm
  have hk : t + (k + 1) = t + 1 + k := by omega
  have e1 : (jointLaw μ X (t + 1) k).map θ = jointLaw μ X t (k + 1) := by
    rw [jointLaw, Measure.map_map hθ ((hp _).prodMk (hf _)), jointLaw, hk]
    rfl
  have e2 : (productLaw μ X (t + 1) k).map θ = productLaw μ X t (k + 1) := by
    have := isProbabilityMeasure_map_futurePath (μ := μ) hXm (t + 1 + k)
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (t + 1)
    have h' : (μ.map (pastTuple X (t + 1))).map (fun x : Fin (t + 1) → 𝒳 => fun i : Fin t => x i.castSucc) =
        μ.map (pastTuple X t) := by
      rw [Measure.map_map hs (hp _)]; rfl
    have h := Measure.map_prod_map (μ.map (pastTuple X (t + 1))) (μ.map (futurePath X (t + 1 + k))) hs measurable_id
    rw [Measure.map_id] at h
    rw [productLaw, productLaw, hk, ← h', h]
    rfl
  have a := map_sub_map_le (jointLaw μ X (t + 1) k) (productLaw μ X (t + 1) k) hθ
  have a' := map_sub_map_le (productLaw μ X (t + 1) k) (jointLaw μ X (t + 1) k) hθ
  rw [e1, e2] at a a'
  have := Measure.map_mono (add_le_add a a') (measurable_nextValue (𝒳 := 𝒳) (t := t))
  rw [← Measure.map_add _ _ hθ, Measure.map_map measurable_nextValue hθ] at this
  exact this

section Limit

variable [IsProbabilityMeasure μ]

theorem crossMeasure_add_sum (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (k T : ℕ) :
    crossMeasure μ X 0 k + ∑ t ∈ Finset.range T, (crossMeasure μ X (t + 1) k - crossMeasure μ X t k) =
      crossMeasure μ X T k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, add_comm]
    exact Measure.sub_add_cancel_of_le (crossMeasure_le_succ hXm hst T k)

theorem crossMeasure_le_lagMeasure (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (t k : ℕ) :
    crossMeasure μ X t k ≤ lagMeasure μ X k := by
  rw [← crossMeasure_add_sum hXm hst k t, lagMeasure]
  refine add_le_add le_rfl (Measure.le_iff.2 fun s hs => ?_)
  rw [Measure.sum_apply _ hs, sum_apply]
  exact sum_le_tsum _

theorem lagMeasure_univ_le (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (k : ℕ) :
    lagMeasure μ X k univ ≤ 2 * ENNReal.ofReal (b (k + 1)) := by
  rw [lagMeasure, _root_.add_apply, Measure.sum_apply _ .univ, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine iSup_le fun T => ?_
  rw [← sum_apply, ← _root_.add_apply, crossMeasure_add_sum hX.measurable hst]
  exact crossMeasure_univ_le hX T k

theorem lagMeasure_apply_eq_iSup (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (k : ℕ) {s : Set 𝒳}
    (hs : MeasurableSet s) : lagMeasure μ X k s = ⨆ T, crossMeasure μ X T k s := by
  rw [lagMeasure, _root_.add_apply, Measure.sum_apply _ hs, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine iSup_congr fun T => ?_
  rw [← sum_apply, ← _root_.add_apply, crossMeasure_add_sum hXm hst]

/-- The measures of the lags decrease with the lag. -/
theorem antitone_lagMeasure (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) : Antitone (lagMeasure μ X) := by
  refine antitone_nat_of_succ_le fun k => Measure.le_iff.2 fun s hs => ?_
  rw [lagMeasure_apply_eq_iSup hXm hst (k + 1) hs]
  exact iSup_le fun T => (crossMeasure_succ_right_le hXm T k).trans (crossMeasure_le_lagMeasure hXm hst (T + 1) k) s

/-- **The mass of the mixing measure.** -/
theorem mixingMeasure_univ_le (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) :
    mixingMeasure μ X univ ≤ 1 + 2 * ∑' k, ENNReal.ofReal (b (k + 1)) := by
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable 0).aemeasurable).2 inferInstance
  rw [mixingMeasure, _root_.add_apply, measure_univ, Measure.sum_apply _ .univ, ← ENNReal.tsum_mul_left]
  gcongr with k
  exact lagMeasure_univ_le hX hst k

theorem isFiniteMeasure_mixingMeasure (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hst : IsStationary μ X) (hb : Summable b) :
    IsFiniteMeasure (mixingMeasure μ X) := by
  refine ⟨(mixingMeasure_univ_le hX hst).trans_lt ?_⟩
  have := ((summable_nat_add_iff 1).2 hb).tsum_ofReal_ne_top
  exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (by simp) this.lt_top⟩

end Limit

theorem map_le_mixingMeasure : μ.map (X 0) ≤ mixingMeasure μ X := Measure.le_add_right le_rfl

theorem lintegral_mixingMeasure (g : 𝒳 → ℝ≥0∞) :
    ∫⁻ x, g x ∂mixingMeasure μ X = ∫⁻ x, g x ∂(μ.map (X 0)) + ∑' k, ∫⁻ x, g x ∂lagMeasure μ X k := by
  rw [mixingMeasure, lintegral_add_measure, lintegral_sum_measure]

theorem lintegral_lagMeasure_le (g : 𝒳 → ℝ≥0∞) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫⁻ x, g x ∂lagMeasure μ X j ≤ ∫⁻ x, g x ∂mixingMeasure μ X := by
  rw [lintegral_mixingMeasure]
  exact (sum_le_tsum _).trans le_add_self

/-- The distribution of the observations plus the measures `lag`. -/
noncomputable def lagSum (μ : Measure Ω) (X : ℕ → Ω → 𝒳) (lag : ℕ → Measure 𝒳) : Measure 𝒳 :=
  μ.map (X 0) + Measure.sum lag

theorem mixingMeasure_eq_lagSum : mixingMeasure μ X = lagSum μ X (lagMeasure μ X) := rfl

theorem map_le_lagSum : μ.map (X 0) ≤ lagSum μ X lag := Measure.le_add_right le_rfl

theorem lintegral_lagSum (g : 𝒳 → ℝ≥0∞) :
    ∫⁻ x, g x ∂lagSum μ X lag = ∫⁻ x, g x ∂(μ.map (X 0)) + ∑' k, ∫⁻ x, g x ∂lag k := by
  rw [lagSum, lintegral_add_measure, lintegral_sum_measure]

theorem lintegral_lag_le (g : 𝒳 → ℝ≥0∞) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫⁻ x, g x ∂lag j ≤ ∫⁻ x, g x ∂lagSum μ X lag := by
  rw [lintegral_lagSum]
  exact (sum_le_tsum _).trans le_add_self

section Covariance

variable [IsProbabilityMeasure μ]

/-- **Covariance inequality** with the lag measure. -/
theorem abs_integral_mul_sub_le (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X) (hlag : ∀ k, IsFiniteMeasure (lagMeasure μ X k))
    {f g : 𝒳 → ℝ} (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M) (i k : ℕ) :
    |∫ ω, f (X i ω) * g (X (i + k + 1) ω) ∂μ - (∫ ω, f (X i ω) ∂μ) * ∫ ω, g (X (i + k + 1) ω) ∂μ| ≤
      M * ∫ x, |g x| ∂lagMeasure μ X k := by
  have hga : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have hgn : ∀ {t : ℕ}, Measurable fun p : (Fin t → 𝒳) × (ℕ → 𝒳) => |g (nextValue p)| := @fun _ => hga.comp measurable_nextValue
  set J := jointLaw μ X (i + 1) k with hJ
  set R := productLaw μ X (i + 1) k with hPi
  obtain ⟨ρ, hρ, e1, e2⟩ := exists_commonPart_eq J R
  let φ : (Fin (i + 1) → 𝒳) × (ℕ → 𝒳) → ℝ := fun p => f (p.1 (Fin.last i)) * g (nextValue p)
  have hφ : Measurable φ := (hf.comp ((measurable_pi_apply _).comp measurable_fst)).mul (hg.comp measurable_nextValue)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM (X 0 (Classical.choice (nonempty_of_isProbabilityMeasure μ))))
  have hφb : ∀ p, |φ p| ≤ M * |g (nextValue p)| := fun p => by
    simp only [φ, abs_mul]; exact mul_le_mul_of_nonneg_right (hfM _) (abs_nonneg _)
  have hφi : ∀ (σ : Measure ((Fin (i + 1) → 𝒳) × (ℕ → 𝒳))) [IsFiniteMeasure σ], Integrable φ σ := fun σ _ =>
    Integrable.of_bound hφ.aestronglyMeasurable (M * M) (.of_forall fun p => (hφb p).trans
      (mul_le_mul_of_nonneg_left (hgM _) hM))
  have hgi : ∀ (σ : Measure 𝒳) [IsFiniteMeasure σ], Integrable (fun x => |g x|) σ := fun σ _ =>
    Integrable.of_bound hga.aestronglyMeasurable M (.of_forall fun x => by simpa using hgM x)
  have i1 : ∫ p, φ p ∂J = ∫ ω, f (X i ω) * g (X (i + k + 1) ω) ∂μ := by
    rw [hJ, jointLaw, integral_map ((measurable_pastTuple hXm _).prodMk (measurable_futurePath hXm _)).aemeasurable
      hφ.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [φ, pastTuple, nextValue, futurePath, Fin.val_last]
    rw [show i + 1 + k + 0 = i + k + 1 by ring]
  have i2 : ∫ p, φ p ∂R = (∫ ω, f (X i ω) ∂μ) * ∫ ω, g (X (i + k + 1) ω) ∂μ := by
    have := isProbabilityMeasure_map_futurePath (μ := μ) hXm (i + 1 + k)
    have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (i + 1)
    rw [hPi, productLaw]
    have h := integral_prod_mul (μ := μ.map (pastTuple X (i + 1))) (ν := μ.map (futurePath X (i + 1 + k)))
      (fun x : Fin (i + 1) → 𝒳 => f (x (Fin.last i))) (fun x : ℕ → 𝒳 => g (x 0))
    refine h.trans ?_
    have mf : Measurable fun x : Fin (i + 1) → 𝒳 => f (x (Fin.last i)) := hf.comp (measurable_pi_apply _)
    have mg : Measurable fun x : ℕ → 𝒳 => g (x 0) := hg.comp (measurable_pi_apply _)
    rw [integral_map (measurable_pastTuple hXm _).aemeasurable mf.aestronglyMeasurable,
      integral_map (measurable_futurePath hXm _).aemeasurable mg.aestronglyMeasurable]
    simp only [pastTuple, futurePath, Fin.val_last]
    rw [show i + 1 + k + 0 = i + k + 1 by ring]
  have i3 : ∫ p, φ p ∂J - ∫ p, φ p ∂R = ∫ p, φ p ∂(J - R) - ∫ p, φ p ∂(R - J) := by
    have h1 := congrArg (fun σ => ∫ p, φ p ∂σ) e1
    have h2 := congrArg (fun σ => ∫ p, φ p ∂σ) e2
    simp only [integral_add_measure (hφi _) (hφi _)] at h1 h2
    rw [h1, h2]; ring
  have hbd : ∀ (σ : Measure ((Fin (i + 1) → 𝒳) × (ℕ → 𝒳))) [IsFiniteMeasure σ],
      |∫ p, φ p ∂σ| ≤ M * ∫ p, |g (nextValue p)| ∂σ := fun σ _ => by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hφi σ).abs ?_ hφb)
    exact (Integrable.of_bound hgn.aestronglyMeasurable M
      (.of_forall fun x => by simpa using hgM _)).const_mul M
  rw [← i1, ← i2, i3]
  have hint : ∀ (σ : Measure ((Fin (i + 1) → 𝒳) × (ℕ → 𝒳))) [IsFiniteMeasure σ], Integrable (fun p => |g (nextValue p)|) σ :=
    fun σ _ => Integrable.of_bound hgn.aestronglyMeasurable M
      (.of_forall fun x => by simpa using hgM _)
  have := hlag k
  calc |∫ p, φ p ∂(J - R) - ∫ p, φ p ∂(R - J)| ≤ |∫ p, φ p ∂(J - R)| + |∫ p, φ p ∂(R - J)| := abs_sub _ _
    _ ≤ M * ∫ p, |g (nextValue p)| ∂(J - R) + M * ∫ p, |g (nextValue p)| ∂(R - J) := add_le_add (hbd _) (hbd _)
    _ = M * ∫ x, |g x| ∂crossMeasure μ X (i + 1) k := by
        rw [crossMeasure, integral_map measurable_nextValue.aemeasurable hga.aestronglyMeasurable,
          integral_add_measure (hint _) (hint _), mul_add]
    _ ≤ M * ∫ x, |g x| ∂lagMeasure μ X k := mul_le_mul_of_nonneg_left
        (integral_mono_measure (crossMeasure_le_lagMeasure hXm hst _ _) (.of_forall fun _ => abs_nonneg _) (hgi _)) hM

/-- **Variances of partial sums** of a sequence with a common marginal distribution, for a bounded function, from a bound
for the covariances at each lag. -/
theorem integral_sum_sub_sq_le_lagSum_of_covariance (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    [IsFiniteMeasure (lagSum μ X lag)] {g : 𝒳 → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M)
    (hcov₀ : ∀ i k, |∫ ω, g (X i ω) * g (X (i + k + 1) ω) ∂μ - (∫ ω, g (X i ω) ∂μ) * ∫ ω, g (X (i + k + 1) ω) ∂μ| ≤
      M * ∫ x, |g x| ∂lag k) (q : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range q, (g (X i ω) - ∫ x, g x ∂μ.map (X 0))) ^ 2 ∂μ ≤
      q * (4 * (M * ∫ x, |g x| ∂lagSum μ X lag)) := by
  have hga : Measurable fun x => |g x| := continuous_abs.measurable.comp hg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgM (X 0 (Classical.choice (nonempty_of_isProbabilityMeasure μ))))
  have hgi : ∀ (σ : Measure 𝒳) [IsFiniteMeasure σ], Integrable (fun x => |g x|) σ := fun σ _ =>
    Integrable.of_bound hga.aestronglyMeasurable M (.of_forall fun x => by simpa using hgM x)
  have hlag : ∀ k, IsFiniteMeasure (lag k) := fun k =>
    isFiniteMeasure_of_le (lagSum μ X lag) ((Measure.le_sum lag k).trans (Measure.le_add_left le_rfl))
  set Y : ℕ → Ω → ℝ := fun i ω => g (X i ω) with hY
  set c := ∫ x, g x ∂μ.map (X 0) with hc
  have hm : ∀ i, Measurable (Y i) := fun i => hg.comp (hXm i)
  have hYa : ∀ i ω, |Y i ω| ≤ M := fun i ω => hgM _
  have hmean : ∀ i, ∫ ω, Y i ω ∂μ = c := fun i => by
    rw [hc, ← hid i, integral_map (hXm i).aemeasurable hg.aestronglyMeasurable]
  have h2 : ∀ i, MemLp (Y i) 2 μ := fun i => .of_bound (hm i).aestronglyMeasurable M (.of_forall fun ω => hYa i ω)
  set C : ℕ → ℕ → ℝ := fun i j => ∫ ω, (Y i ω - c) * (Y j ω - c) ∂μ with hC
  have hCsymm : ∀ i j, C i j = C j i := fun i j => by simp only [hC, mul_comm]
  have hCi : ∀ i j, Integrable (fun ω => (Y i ω - c) * (Y j ω - c)) μ := fun i j =>
    ((h2 i).sub (memLp_const c)).integrable_mul ((h2 j).sub (memLp_const c))
  have hCe : ∀ i j, C i j = ∫ ω, Y i ω * Y j ω ∂μ - (∫ ω, Y i ω ∂μ) * ∫ ω, Y j ω ∂μ := fun i j => by
    have := covariance_eq_sub (h2 i) (h2 j)
    rw [covariance, hmean, hmean] at this
    rw [hmean, hmean]; exact this
  set G : ℕ → ℝ≥0∞ := fun k => k.casesOn (∫⁻ x, ENNReal.ofReal (M * |g x|) ∂μ.map (X 0))
    (fun k => ∫⁻ x, ENNReal.ofReal (M * |g x|) ∂lag k) with hG
  have hGsum : ∑' k, G k = ∫⁻ x, ENNReal.ofReal (M * |g x|) ∂lagSum μ X lag := by
    rw [lintegral_lagSum, tsum_eq_zero_add' CompleteLattice.summable]
    rfl
  have hof : ∀ (σ : Measure 𝒳) [IsFiniteMeasure σ], ∫⁻ x, ENNReal.ofReal (M * |g x|) ∂σ =
      ENNReal.ofReal (M * ∫ x, |g x| ∂σ) := fun σ _ => by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal ((hgi σ).const_mul M)
      (.of_forall fun x => mul_nonneg hM (abs_nonneg _))).symm
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hcov : ∀ i k, ENNReal.ofReal |C i (i + k)| ≤ G k := fun i k => by
    rcases k with _ | k
    · simp only [hG, hof]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ C i (i + 0) := integral_nonneg fun ω => mul_self_nonneg _
      rw [abs_of_nonneg h1, hCe, add_zero]
      have h3 : ∫ ω, Y i ω * Y i ω ∂μ ≤ M * ∫ x, |g x| ∂μ.map (X 0) := by
        rw [← integral_const_mul, ← hid i, integral_map (hXm i).aemeasurable (hga.const_mul M).aestronglyMeasurable]
        refine integral_mono ((h2 i).integrable_mul (h2 i)) ((((h2 i).integrable one_le_two).abs).const_mul M) fun ω => ?_
        change Y i ω * Y i ω ≤ M * |Y i ω|
        rw [← abs_mul_abs_self]
        exact mul_le_mul_of_nonneg_right (hYa i ω) (abs_nonneg _)
      linarith [mul_self_nonneg (∫ ω, Y i ω ∂μ)]
    · simp only [hG]
      rw [hof (lag k)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hCe]
      exact hcov₀ i k
  have hcov' : ∀ i j, ENNReal.ofReal |C i j| ≤ G (timeDist i j) := fun i j => by
    rcases le_total i j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : timeDist i (i + k) = k := by simp [timeDist]
      rw [this]; exact hcov i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have : timeDist (j + k) j = k := by simp [timeDist]
      rw [this, hCsymm]; exact hcov j k
  have hexp : ∫ ω, (∑ i ∈ Finset.range q, (Y i ω - c)) ^ 2 ∂μ = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, C i j := by
    simp only [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCi i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hCi i j
  have hI0 : 0 ≤ ∫ x, |g x| ∂lagSum μ X lag := integral_nonneg fun _ => abs_nonneg _
  have key : ENNReal.ofReal (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, C i j) ≤
      ENNReal.ofReal (q * (4 * (M * ∫ x, |g x| ∂lagSum μ X lag))) := by
    calc ENNReal.ofReal (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, C i j)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, |C i j|) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _)
      _ = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, ENNReal.ofReal |C i j| := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _]
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _
      _ ≤ ∑ i ∈ Finset.range q, 2 * ∑' k, G k := Finset.sum_le_sum fun i _ =>
          (Finset.sum_le_sum fun j _ => hcov' i j).trans (sum_dist_le G i _)
      _ = ENNReal.ofReal (q * (2 * (M * ∫ x, |g x| ∂lagSum μ X lag))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, hGsum, hof, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_mul (zero_le_two (α := ℝ)), ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hM hI0]) (Nat.cast_nonneg _))
  change ∫ ω, (∑ i ∈ Finset.range q, (Y i ω - c)) ^ 2 ∂μ ≤ _
  rw [hexp]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-- **Variances of partial sums** of a stationary sequence, for a bounded function, with the mixing measure. -/
theorem integral_sum_sub_sq_le_mixingMeasure (hXm : ∀ i, Measurable (X i)) (hst : IsStationary μ X)
    [hQ : IsFiniteMeasure (mixingMeasure μ X)] {g : 𝒳 → ℝ} (hg : Measurable g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (q : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range q, (g (X i ω) - ∫ x, g x ∂μ.map (X 0))) ^ 2 ∂μ ≤
      q * (4 * (M * ∫ x, |g x| ∂mixingMeasure μ X)) := by
  have : IsFiniteMeasure (lagSum μ X (lagMeasure μ X)) := hQ
  exact integral_sum_sub_sq_le_lagSum_of_covariance hXm (hst.map_eq hXm) hg hgM (abs_integral_mul_sub_le hXm hst
    (fun k => isFiniteMeasure_of_le (mixingMeasure μ X) ((Measure.le_sum _ k).trans (Measure.le_add_left le_rfl))) hg hg hgM hgM) q

end Covariance

section BlockCoupling

/-- **Coupling of a block with an independent copy.** The block of `m` variables from time `t + k` on is replaced by a
block with the same distribution that is independent of the variables before time `t`. On the event that the variables at
position `i` differ, both have small distributions: the sum of their integrals is at most that of the lag measure. -/
theorem exists_block_coupling [StandardBorelSpace 𝒳] [Nonempty 𝒳] [IsProbabilityMeasure μ] (hXm : ∀ i, Measurable (X i))
    (hst : IsStationary μ X) (t k m : ℕ) :
    ∃ γ : Measure (((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳)), IsProbabilityMeasure γ ∧
      γ.map Prod.fst = μ.map (fun ω => (pastTuple X t ω, fun i : Fin m => X (t + k + i) ω)) ∧
      γ.map (fun p => (p.1.1, p.2)) = (μ.map (pastTuple X t)).prod (μ.map (pastTuple X m)) ∧
      ∀ (i : Fin m) (g : 𝒳 → ℝ≥0∞), Measurable g →
        ∫⁻ p in {p | p.1.2 i ≠ p.2 i}, (g (p.1.2 i) + g (p.2 i)) ∂γ ≤ ∫⁻ x, g x ∂lagMeasure μ X (k + i) := by
  have hp := measurable_pastTuple hXm
  have hf := measurable_futurePath hXm
  have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm t
  have := isProbabilityMeasure_map_pastTuple (μ := μ) hXm m
  have := isProbabilityMeasure_map_futurePath (μ := μ) hXm (t + k)
  let r : (Fin t → 𝒳) × (ℕ → 𝒳) → (Fin t → 𝒳) × (Fin m → 𝒳) := fun p => (p.1, fun i => p.2 i)
  have hr0 : Measurable fun x : ℕ → 𝒳 => fun i : Fin m => x i := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hr : Measurable r := measurable_fst.prodMk (hr0.comp measurable_snd)
  set ν := (jointLaw μ X t k).map r with hν
  set π := (productLaw μ X t k).map r with hπ
  have eν : ν = μ.map (fun ω => (pastTuple X t ω, fun i : Fin m => X (t + k + i) ω)) := by
    rw [hν, jointLaw, Measure.map_map hr ((hp _).prodMk (hf _))]; rfl
  have eπ : π = (μ.map (pastTuple X t)).prod (μ.map (pastTuple X m)) := by
    have h1 := Measure.map_prod_map (μ.map (pastTuple X t)) (μ.map (futurePath X (t + k))) measurable_id hr0
    rw [Measure.map_id] at h1
    rw [hπ, productLaw]
    refine h1.symm.trans ?_
    congr 1
    rw [hst.map_futurePath hXm, Measure.map_map hr0 (hf _)]
    congr 1; ext ω i; simp [futurePath, pastTuple]
  have hprobν : IsProbabilityMeasure ν := by
    rw [eν]
    exact (Measure.isProbabilityMeasure_map_iff ((hp _).prodMk (measurable_pi_iff.2 fun i => hXm _)).aemeasurable).2
      inferInstance
  have hprobπ : IsProbabilityMeasure π := by rw [eπ]; infer_instance
  have hfst : ν.fst = π.fst := by
    rw [eν, eπ, Measure.fst_prod, Measure.fst, Measure.map_map measurable_fst
      ((hp _).prodMk (measurable_pi_iff.2 fun i => hXm _))]
    rfl
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_nested_coupling m ν π hfst
  have hγ : IsProbabilityMeasure γ := ⟨by
    rw [← preimage_univ (f := (Prod.fst : ((Fin t → 𝒳) × (Fin m → 𝒳)) × ((Fin t → 𝒳) × (Fin m → 𝒳)) → _)),
      ← Measure.map_apply measurable_fst .univ, g1, measure_univ]⟩
  have hae : ∀ᵐ p ∂γ, p.1.1 = p.2.1 := by
    have hm : MeasurableSet {q : (Fin t → 𝒳) × (Fin t → 𝒳) | q.1 = q.2} := measurableSet_eq_fun measurable_fst measurable_snd
    have hmm : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × ((Fin t → 𝒳) × (Fin m → 𝒳)) => (p.1.1, p.2.1) := by fun_prop
    have h1 : ∀ᵐ q ∂(γ.map fun p => (p.1.1, p.2.1)), q.1 = q.2 := by
      rw [g3, ae_map_iff measurable_prodMk_self.aemeasurable hm]
      exact .of_forall fun _ => rfl
    exact ae_of_ae_map hmm.aemeasurable h1
  have hθ : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × ((Fin t → 𝒳) × (Fin m → 𝒳)) => (p.1, p.2.2) := by fun_prop
  refine ⟨γ.map fun p => (p.1, p.2.2), (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).2 hγ, ?_, ?_, fun i g hg => ?_⟩
  · rw [Measure.map_map measurable_fst hθ, ← eν, ← g1]; rfl
  · rw [Measure.map_map (by fun_prop) hθ, ← eπ, ← g2]
    refine Measure.map_congr ?_
    filter_upwards [hae] with p hp
    exact Prod.ext hp rfl
  · have hN : MeasurableSet {p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) | p.1.2 i ≠ p.2 i} :=
      (measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
        ((measurable_pi_apply _).comp measurable_snd)).compl
    have m1 : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.1.2 i) :=
      hg.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
    have m2 : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.2 i) :=
      hg.comp ((measurable_pi_apply _).comp measurable_snd)
    have m3 : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × ((Fin t → 𝒳) × (Fin m → 𝒳)) => g (p.1.2 i) :=
      hg.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
    have m12 : Measurable fun p : ((Fin t → 𝒳) × (Fin m → 𝒳)) × (Fin m → 𝒳) => g (p.1.2 i) + g (p.2 i) := m1.add m2
    rw [setLIntegral_map hN m12 hθ]
    -- the tuple from position `i` on is a function of the path from time `t + (k + i)` on
    let θ : (Fin t → 𝒳) × (ℕ → 𝒳) → (Fin t → 𝒳) × ({j : Fin m // i ≤ j} → 𝒳) := fun p => (p.1, fun j => p.2 (j.1 - i))
    have hθ' : Measurable θ := measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd)
    have eJ : ν.map (futureFrom i) = (jointLaw μ X t (k + i)).map θ := by
      rw [hν, jointLaw, jointLaw, Measure.map_map hr ((hp _).prodMk (hf _)), Measure.map_map (measurable_futureFrom i)
        (hr.comp ((hp _).prodMk (hf _))), Measure.map_map hθ' ((hp _).prodMk (hf _))]
      congr 1; ext1 ω
      refine Prod.ext rfl (funext fun j => ?_)
      have : (i : ℕ) ≤ j.1 := j.2
      simp only [Function.comp_apply, futureFrom, r, θ, futurePath]
      congr 1; omega
    have ePi : π.map (futureFrom i) = (productLaw μ X t (k + i)).map θ := by
      have s1 : Measurable fun x : ℕ → 𝒳 => fun j : {j : Fin m // i ≤ j} => x j.1 := measurable_pi_iff.2 fun j => measurable_pi_apply _
      have s2 : Measurable fun x : ℕ → 𝒳 => fun j : {j : Fin m // i ≤ j} => x (j.1 - i) := measurable_pi_iff.2 fun j => measurable_pi_apply _
      have := isProbabilityMeasure_map_futurePath (μ := μ) hXm (t + (k + i))
      have h1 := Measure.map_prod_map (μ.map (pastTuple X t)) (μ.map (futurePath X (t + k))) measurable_id s1
      have h2 := Measure.map_prod_map (μ.map (pastTuple X t)) (μ.map (futurePath X (t + (k + i)))) measurable_id s2
      rw [hπ, productLaw, productLaw, Measure.map_map (measurable_futureFrom i) hr]
      refine h1.symm.trans (Eq.trans ?_ h2)
      congr 1
      rw [Measure.map_map s1 (hf _), Measure.map_map s2 (hf _)]
      congr 1; ext ω j
      have : (i : ℕ) ≤ j.1 := j.2
      simp only [Function.comp_apply, futurePath]
      congr 1; omega
    have key : ∀ (α β : Measure ((Fin t → 𝒳) × (ℕ → 𝒳))) [IsFiniteMeasure α] [IsFiniteMeasure β],
        ∫⁻ q, g (headAt i q) ∂(α.map θ - β.map θ) ≤ ∫⁻ p, g (nextValue p) ∂(α - β) := fun α β _ _ => by
      refine (lintegral_mono' (map_sub_map_le α β hθ') le_rfl).trans (le_of_eq ?_)
      refine (lintegral_map (hg.comp (measurable_headAt i)) hθ').trans ?_
      refine lintegral_congr fun p => ?_
      simp [θ, headAt, nextValue]
    obtain ⟨b1, b2⟩ := g4 i g hg
    rw [eJ, ePi] at b1 b2
    calc ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, (g (p.1.2 i) + g (p.2.2 i)) ∂γ
        = ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.1.2 i) ∂γ + ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.2.2 i) ∂γ :=
          lintegral_add_left m3 _
      _ ≤ ∫⁻ p, g (nextValue p) ∂(jointLaw μ X t (k + i) - productLaw μ X t (k + i)) +
          ∫⁻ p, g (nextValue p) ∂(productLaw μ X t (k + i) - jointLaw μ X t (k + i)) :=
          add_le_add (b1.trans (key _ _)) (b2.trans (key _ _))
      _ = ∫⁻ x, g x ∂crossMeasure μ X t (k + i) := by
          rw [crossMeasure, lintegral_map hg measurable_nextValue, lintegral_add_measure]
      _ ≤ _ := lintegral_mono' (crossMeasure_le_lagMeasure hXm hst _ _) le_rfl

end BlockCoupling

end DependentEmpiricalProcess
