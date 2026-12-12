/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierJointStar

/-!
# Common finite-mask control for joint-star multiplier averages

The source point and all anchor points must lie in appropriate common
measurable full-measure sets. Separate AE block comparisons do not give
control for every anchor without this repair (vdV&W 2023, pp. 274–275).
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

/-- The block's OWN joint majorant, using only the data and weights in `I`.
Its argument is a full data vector, restricted literally to those coordinates. -/
noncomputable def multiplierJointStarAvgOn {X : Type*} [MeasurableSpace X]
    (P : Measure X) (R : Measure ℝ) (H : Set (X → ℝ)) {N : ℕ}
    (I : Finset (Fin N)) (x : Fin N → X) : ℝ≥0∞ :=
  multiplierJointStarAvg P R H (fun i : {j : Fin N // j ∈ I} => x i)

private theorem measurePreserving_finset_restrict
    {A : Type*} [MeasurableSpace A] (Q : Measure A) [IsProbabilityMeasure Q]
    {N : ℕ} (I : Finset (Fin N)) :
    MeasurePreserving (fun x : Fin N → A => fun i : {j : Fin N // j ∈ I} => x i)
      (Measure.pi fun _ : Fin N => Q) (Measure.pi fun _ : {j : Fin N // j ∈ I} => Q) := by
  classical
  convert measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => Q) (fun i => i ∈ I))
      using 1 <;> congr!

/-- Every block average is measurable, without any measurability of the raw
class supremum or of the individual class members. -/
theorem measurable_multiplierJointStarAvgOn
    {X : Type*} [MeasurableSpace X] (P : Measure X) (R : Measure ℝ) [SigmaFinite R]
    (H : Set (X → ℝ)) {N : ℕ} (I : Finset (Fin N)) :
    Measurable (multiplierJointStarAvgOn P R H I) := by
  classical
  exact (measurable_jointStarAverage _ _ _).comp
    (measurable_pi_iff.2 fun i => measurable_pi_apply (i : Fin N))

/-- A deterministic finite partition gives an AE upper bound by the sum of
the blocks' OWN joint-star averages. The proof uses raw triangle inequalities,
joint-cover minimality and ordinary weight Fubini, with no raw-sup measurability. -/
theorem ae_multiplierJointStarAvg_le_mask
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ)) {N q : ℕ}
    (σ : Fin N → Option (Fin q)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => P),
      multiplierJointStarAvg P R H x ≤
        ∑ o : Option (Fin q), multiplierJointStarAvgOn P R H
          (Finset.univ.filter fun i => σ i = o) x := by
  classical
  let J (o : Option (Fin q)) : Finset (Fin N) := Finset.univ.filter fun i => σ i = o
  let C (o : Option (Fin q)) : ({i : Fin N // i ∈ J o} → X) × ({i : Fin N // i ∈ J o} → ℝ) → ℝ≥0∞ :=
    measurableCover ((Measure.pi fun _ : {i : Fin N // i ∈ J o} => P).prod
      (Measure.pi fun _ : {i : Fin N // i ∈ J o} => R))
      (fun z => ⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ)
  have hC (o : Option (Fin q)) : Measurable (C o) := measurable_measurableCover _ _
  let K : (Fin N → X) × (Fin N → ℝ) → ℝ≥0∞ := fun z =>
    ∑ o : Option (Fin q), C o ((fun i : {j : Fin N // j ∈ J o} => z.1 i),
      (fun i : {j : Fin N // j ∈ J o} => z.2 i))
  have hmap (o : Option (Fin q)) : Measurable
      (fun z : (Fin N → X) × (Fin N → ℝ) =>
        ((fun i : {j : Fin N // j ∈ J o} => z.1 i), (fun i : {j : Fin N // j ∈ J o} => z.2 i))) :=
    (measurable_pi_iff.2 fun i : {j : Fin N // j ∈ J o} =>
      (measurable_pi_apply (i : Fin N)).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun i : {j : Fin N // j ∈ J o} =>
        (measurable_pi_apply (i : Fin N)).comp measurable_snd)
  have hK : Measurable K := Finset.measurable_sum _ fun o _ => (hC o).comp (hmap o)
  have hraw (z : (Fin N → X) × (Fin N → ℝ)) :
      (⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) ≤ K z := by
    refine iSup₂_le fun h hh => ?_
    have heq : (∑ i, z.2 i * h (z.1 i)) =
        ∑ o : Option (Fin q), ∑ i : {j : Fin N // j ∈ J o}, z.2 i * h (z.1 i) := by
      have hsum (o : Option (Fin q)) :
          (∑ i : {j : Fin N // j ∈ J o}, z.2 i * h (z.1 i)) =
            ∑ i ∈ J o, z.2 i * h (z.1 i) :=
        (Finset.sum_subtype (p := fun j : Fin N => j ∈ J o) (F := inferInstance)
          (J o) (fun _ => Iff.rfl) (fun i : Fin N => z.2 i * h (z.1 i))).symm
      simp_rw [hsum]
      exact (Finset.sum_fiberwise Finset.univ σ (fun i => z.2 i * h (z.1 i))).symm
    rw [heq]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
    have hc := le_measurableCover
      ((Measure.pi fun _ : {i : Fin N // i ∈ J o} => P).prod
        (Measure.pi fun _ : {i : Fin N // i ∈ J o} => R))
      (fun z : ({i : Fin N // i ∈ J o} → X) × ({i : Fin N // i ∈ J o} → ℝ) =>
        ⨆ g ∈ H, ‖∑ i, z.2 i * g (z.1 i)‖ₑ)
      ((fun i => z.1 i), (fun i => z.2 i))
    exact (le_iSup₂_of_le h hh le_rfl).trans hc
  have hmin := measurableCover_ae_le (μ :=
    (Measure.pi fun _ : Fin N => P).prod (Measure.pi fun _ : Fin N => R))
    hK (Eventually.of_forall hraw)
  filter_upwards [Measure.ae_ae_of_ae_prod hmin] with x hx
  calc
    multiplierJointStarAvg P R H x ≤ ∫⁻ w, K (x, w) ∂Measure.pi (fun _ : Fin N => R) :=
      lintegral_mono_ae hx
    _ = ∑ o : Option (Fin q), ∫⁻ w,
        C o ((fun i : {j : Fin N // j ∈ J o} => x i), (fun i : {j : Fin N // j ∈ J o} => w i))
          ∂Measure.pi (fun _ : Fin N => R) :=
      lintegral_finsetSum _ fun o _ =>
        (hC o).comp (show Measurable (fun w : Fin N → ℝ =>
          ((fun i : {j : Fin N // j ∈ J o} => x i),
            (fun i : {j : Fin N // j ∈ J o} => w i))) from
          measurable_const.prodMk (measurable_pi_iff.2
            fun i : {j : Fin N // j ∈ J o} => measurable_pi_apply (i : Fin N)))
    _ = ∑ o : Option (Fin q), multiplierJointStarAvgOn P R H (J o) x := by
      apply Finset.sum_congr rfl
      intro o _
      exact (measurePreserving_finset_restrict R (J o)).lintegral_comp
        ((hC o).comp measurable_prodMk_left)

/-- Every coordinate block is AE below the full joint-star average. The
omitted coordinates are integrated with their OWN data and weight laws. -/
theorem ae_multiplierJointStarAvgOn_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    {N : ℕ} (I : Finset (Fin N)) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => P),
      multiplierJointStarAvgOn P R H I x ≤ multiplierJointStarAvg P R H x := by
  classical
  let p : Fin N → Prop := fun i => i ∈ I
  let : DecidablePred p := fun i => Classical.propDecidable (p i)
  let eX := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => X) p
  let eR := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) p
  let PI := Measure.pi fun _ : Subtype p => P
  let PC := Measure.pi fun _ : {i // ¬p i} => P
  let RI := Measure.pi fun _ : Subtype p => R
  let RC := Measure.pi fun _ : {i // ¬p i} => R
  let a : H → (Subtype p → X) → (Subtype p → ℝ) → ℝ :=
    fun h x w => ∑ i, w i * h.1 (x i)
  let b : H → ({i // ¬p i} → X) → ({i // ¬p i} → ℝ) → ℝ :=
    fun h x w => ∑ i, w i * h.1 (x i)
  have hbi (h : H) (x : {i // ¬p i} → X) : Integrable (b h x) RC := by
    exact integrable_finsetSum _ fun i _ =>
      (integrable_comp_eval (μ := fun _ : {i // ¬p i} => R)
        (i := i) (f := fun t : ℝ => t) hRi).mul_const _
  have hb0 (h : H) (x : {i // ¬p i} → X) : ∫ w, b h x w ∂RC = 0 := by
    rw [show b h x = (fun w => ∑ i, w i * h.1 (x i)) from rfl]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_comp_eval (μ := fun _ : {i // ¬p i} => R)
        (i := i) (f := fun t : ℝ => t) hRi).mul_const _]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_mul_const, integral_comp_eval (μ := fun _ : {i // ¬p i} => R)
      (i := i) (f := fun t : ℝ => t) aestronglyMeasurable_id, hR0, zero_mul]
  let T : ((Subtype p → X) × ({i // ¬p i} → X)) ×
      ((Subtype p → ℝ) × ({i // ¬p i} → ℝ)) → ℝ≥0∞ := fun z =>
    ⨆ h : H, ‖a h z.1.1 z.2.1 + b h z.1.2 z.2.2‖ₑ
  have heX : MeasurePreserving eX (Measure.pi fun _ : Fin N => P) (PI.prod PC) :=
    by
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => P) p
        using 1
      congr!
  have heR : MeasurePreserving eR (Measure.pi fun _ : Fin N => R) (RI.prod RC) :=
    by
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => R) p
        using 1
      congr!
  have htrans := jointStarAverage_comp_equiv_ae
    (Measure.pi fun _ : Fin N => P) (PI.prod PC)
    (Measure.pi fun _ : Fin N => R) (RI.prod RC) eX eR heX heR T
  have hraw : T ∘ (eX.prodCongr eR) =
      (fun z : (Fin N → X) × (Fin N → ℝ) =>
        ⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) := by
    funext z
    change (⨆ h : H, ‖(∑ i : Subtype p, z.2 i * h.1 (z.1 i)) +
      ∑ i : {i // ¬p i}, z.2 i * h.1 (z.1 i)‖ₑ) = _
    have hsum (h : H) :
        (∑ i : Subtype p, z.2 i * h.1 (z.1 i)) +
          (∑ i : {i // ¬p i}, z.2 i * h.1 (z.1 i)) =
            ∑ i, z.2 i * h.1 (z.1 i) := by
      have hI := (Finset.sum_subtype (p := p) (F := inferInstance) I
        (fun _ => Iff.rfl) (fun i => z.2 i * h.1 (z.1 i))).symm
      have hC := (Finset.sum_subtype (p := fun i => ¬p i) (F := inferInstance) Iᶜ
        (fun i => by simp only [p, Finset.mem_compl])
        (fun i => z.2 i * h.1 (z.1 i))).symm
      rw [hI, hC]
      exact Finset.sum_add_sum_compl I _
    simp_rw [hsum]
    simp only [iSup_subtype]
  rw [hraw] at htrans
  have hlow := ae_jointStarAverage_add_centered PI PC RI RC a b hbi hb0
  filter_upwards [htrans, heX.quasiMeasurePreserving.ae hlow] with x hx hxl
  dsimp only [Function.comp_apply] at hx
  change jointStarAverage PI RI (fun z => ⨆ h, ‖a h z.1 z.2‖ₑ) (eX x).1 ≤
    jointStarAverage (PI.prod PC) (RI.prod RC) T (eX x) at hxl
  rw [← hx] at hxl
  simp only [a, iSup_subtype] at hxl
  convert hxl using 1 <;> congr!

/-- A measurable pointwise envelope bounds the actual joint-star average AE.
Extended first moments and infinite envelope values retain 0*infinity=0.
This structural bound is used for the empty-sample and zero-moment cases. -/
theorem ae_multiplierJointStarAvg_le_sum_envelope
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (H : Set (X → ℝ)) (E : X → ℝ≥0∞) (hE : Measurable E)
    (hdom : ∀ h ∈ H, ∀ x, ‖h x‖ₑ ≤ E x) :
    ∀ᵐ x ∂Measure.pi (fun _ : I => P),
      multiplierJointStarAvg P R H x ≤
        (∫⁻ t, ‖t‖ₑ ∂R) * ∑ i, E (x i) := by
  classical
  let K : (I → X) × (I → ℝ) → ℝ≥0∞ := fun z => ∑ i, ‖z.2 i‖ₑ * E (z.1 i)
  have hK : Measurable K := Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_snd).enorm).mul
      (hE.comp ((measurable_pi_apply i).comp measurable_fst))
  have hraw (z : (I → X) × (I → ℝ)) :
      (⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) ≤ K z := by
    refine iSup₂_le fun h hh => (enorm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [enorm_mul]
    exact mul_le_mul' le_rfl (hdom h hh (z.1 i))
  have hmin := measurableCover_ae_le (μ :=
    (Measure.pi fun _ : I => P).prod (Measure.pi fun _ : I => R))
    hK (Eventually.of_forall hraw)
  filter_upwards [Measure.ae_ae_of_ae_prod hmin] with x hx
  calc
    multiplierJointStarAvg P R H x ≤ ∫⁻ w, K (x, w) ∂Measure.pi (fun _ : I => R) :=
      lintegral_mono_ae hx
    _ = ∑ i, (∫⁻ w : I → ℝ, ‖w i‖ₑ * E (x i) ∂Measure.pi (fun _ : I => R)) :=
      lintegral_finsetSum _ fun i _ =>
        (measurable_pi_apply i).enorm.mul_const (E (x i))
    _ = ∑ i, (∫⁻ t, ‖t‖ₑ ∂R) * E (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_mul_const _ (measurable_pi_apply i).enorm]
      congr 1
      exact (measurePreserving_eval (fun _ : I => R) i).lintegral_comp measurable_enorm
    _ = _ := (Finset.mul_sum _ _ _).symm

open Classical in
/-- One measurable source-good set and an equally probable shrunk Markov
anchor set make control valid for EVERY admissible anchor tuple. The finite
mask and block inequalities are DERIVED from the joint-star definitions. -/
theorem exists_jointStar_control_sets
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (E : X → ℝ≥0∞) (hE : Measurable E) (hdom : ∀ h ∈ H, ∀ x, ‖h x‖ₑ ≤ E x)
    (N : ℕ) :
    ∃ G A : Set (Fin N → X), MeasurableSet G ∧
      (∀ᵐ x ∂Measure.pi (fun _ : Fin N => P), x ∈ G) ∧ MeasurableSet A ∧
      (1 / 2 : ℝ≥0∞) ≤ (Measure.pi fun _ : Fin N => P) A ∧
      (∀ y ∈ A, multiplierJointStarAvg P R H y ≤
        2 * ∫⁻ z, multiplierJointStarAvg P R H z ∂Measure.pi (fun _ : Fin N => P)) ∧
      ∀ x ∈ G, ∀ y : Fin 3 → Fin N → X, (∀ l, y l ∈ A) →
        multiplierJointStarAvg P R H x ≤
          ∑ i ∈ Finset.univ.filter (fun i => ∀ l, y l i ≠ x i),
            (∫⁻ t, ‖t‖ₑ ∂R) * E (x i) + ∑ l, multiplierJointStarAvg P R H (y l) := by
  classical
  let ν := Measure.pi fun _ : Fin N => P
  let S := multiplierJointStarAvg (I := Fin N) P R H
  let m := ∫⁻ t, ‖t‖ₑ ∂R
  have hS : Measurable S := measurable_jointStarAverage _ _ _
  let B : Set (Fin N → X) := {x | ∀ I : Finset (Fin N),
    multiplierJointStarAvgOn P R H I x ≤ S x}
  have hBm : MeasurableSet B := by
    simpa only [B, ofPred_forall] using MeasurableSet.iInter
      (fun I : Finset (Fin N) => measurableSet_le
        (measurable_multiplierJointStarAvgOn P R H I) hS)
  have hBae : ∀ᵐ x ∂ν, x ∈ B :=
    ae_all_iff.2 fun I => ae_multiplierJointStarAvgOn_le P R H hRi hR0 I
  have henv (I : Finset (Fin N)) : ∀ᵐ x ∂ν,
      multiplierJointStarAvgOn P R H I x ≤ ∑ i ∈ I, m * E (x i) := by
    have h := (measurePreserving_finset_restrict P I).quasiMeasurePreserving.ae
      (ae_multiplierJointStarAvg_le_sum_envelope P R H E hE hdom)
    filter_upwards [h] with x hx
    have hs : (∑ i : {j : Fin N // j ∈ I}, E (x i)) = ∑ i ∈ I, E (x i) :=
      (Finset.sum_subtype (p := fun j : Fin N => j ∈ I) (F := inferInstance)
        I (fun _ => Iff.rfl) (fun i : Fin N => E (x i))).symm
    simpa only [multiplierJointStarAvgOn, m, hs, Finset.mul_sum] using hx
  let G : Set (Fin N → X) := {x |
    (∀ σ : Fin N → Option (Fin 3), S x ≤ ∑ o : Option (Fin 3),
      multiplierJointStarAvgOn P R H (Finset.univ.filter fun i => σ i = o) x) ∧
    ∀ I : Finset (Fin N), multiplierJointStarAvgOn P R H I x ≤ ∑ i ∈ I, m * E (x i)}
  have hMaskMeas : MeasurableSet {x : Fin N → X |
      ∀ σ : Fin N → Option (Fin 3), S x ≤ ∑ o : Option (Fin 3),
        multiplierJointStarAvgOn P R H (Finset.univ.filter fun i => σ i = o) x} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun σ => measurableSet_le hS
      (Finset.measurable_sum Finset.univ fun o _ =>
        measurable_multiplierJointStarAvgOn P R H (Finset.univ.filter fun i => σ i = o))
  have hEnvMeas : MeasurableSet {x : Fin N → X |
      ∀ I : Finset (Fin N), multiplierJointStarAvgOn P R H I x ≤ ∑ i ∈ I, m * E (x i)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun I => measurableSet_le
      (measurable_multiplierJointStarAvgOn P R H I)
      (Finset.measurable_sum I fun i _ => (hE.comp (measurable_pi_apply i)).const_mul m)
  have hGm : MeasurableSet G := hMaskMeas.inter hEnvMeas
  have hGae : ∀ᵐ x ∂ν, x ∈ G := by
    filter_upwards [ae_all_iff.2 (fun σ : Fin N → Option (Fin 3) =>
      ae_multiplierJointStarAvg_le_mask P R H σ), ae_all_iff.2 henv] with x hx he
    exact ⟨hx, he⟩
  let M : Set (Fin N → X) := {x | S x ≤ 2 * ∫⁻ z, S z ∂ν}
  let A := M ∩ B
  have hMm : MeasurableSet M := measurableSet_le hS measurable_const
  have hAeq : ν A = ν M := by
    apply measure_congr
    filter_upwards [hBae] with x hx
    simp only [A, mem_inter_iff, hx, and_true]
  refine ⟨G, A, hGm, hGae, hMm.inter hBm, ?_, ?_, ?_⟩
  · rw [hAeq]
    exact half_le_measure_le_two_mul_lintegral hS
  · intro y hy
    exact hy.1
  · intro x hx y hy
    let σ : Fin N → Option (Fin 3) := fun i =>
      if h : ∃ l, y l i = x i then some (Classical.choose h) else none
    let J : Option (Fin 3) → Finset (Fin N) :=
      fun o => Finset.univ.filter fun i => σ i = o
    have heq (l : Fin 3) : multiplierJointStarAvgOn P R H (J (some l)) x =
        multiplierJointStarAvgOn P R H (J (some l)) (y l) := by
      unfold multiplierJointStarAvgOn
      congr 1
      funext i
      have hi : σ i = some l := (Finset.mem_filter.1 i.property).2
      dsimp only [σ] at hi
      split_ifs at hi with hex
      · have hp : Classical.choose hex = l := Option.some.inj hi
        simpa only [hp] using (Classical.choose_spec hex).symm
    have hnone : J none = Finset.univ.filter (fun i => ∀ l, y l i ≠ x i) := by
      ext i
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, σ]
      split_ifs with hex
      · simp only [false_iff, not_forall, not_not]
        exact hex
      · push Not at hex
        simpa only [true_iff] using hex
    calc
      S x ≤ ∑ o : Option (Fin 3), multiplierJointStarAvgOn P R H (J o) x := hx.1 σ
      _ = (∑ l : Fin 3, multiplierJointStarAvgOn P R H (J (some l)) x) +
          multiplierJointStarAvgOn P R H (J none) x := by
        rw [Fintype.sum_option, add_comm]
      _ ≤ (∑ l : Fin 3, S (y l)) + ∑ i ∈ J none, m * E (x i) := by
        apply add_le_add (Finset.sum_le_sum fun l _ => ?_) (hx.2 (J none))
        rw [heq]
        exact (hy l).2 _
      _ = _ := by
        rw [add_comm, hnone]

end EmpiricalProcess
