/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bootstrap.MultiplierJointStarControl
import EmpiricalProcess.Probability.RegularJointMajorant
import EmpiricalProcess.Donsker.Reduction
import EmpiricalProcess.Bootstrap.MultiplierIsoperimetryLimsup

/-!
# Unrestricted-class joint-star multiplier concentration and limsup bounds

The star is taken jointly before integrating multipliers, as in vdV&W (2023),
Lemma 2.9.8 and Corollary 2.9.9, pp. 274–275. Finite-mask control and a common
source-good set/shrunk anchor set replace countability of the original class.
The numerical dyadic and layer-cake arguments retain the library constants.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {𝓗 : Set (𝒳 → ℝ)} {R : Measure ℝ}

/-- One-size concentration from DERIVED common-good-set control, for any
measurable envelope dominating the raw original class. No class Pm is assumed. -/
theorem measure_jointStarAvg_gt_le_envelope
    (P : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (F : 𝒳 → ℝ≥0∞) (hF : Measurable F) (hdom : ∀ h ∈ 𝓗, ∀ x, ‖h x‖ₑ ≤ F x)
    {N k : ℕ} (hk : 3 ≤ k) (τ : ℝ≥0∞) :
    Measure.pi (fun _ : Fin N => P)
        {x | 6 * ∫⁻ z, multiplierJointStarAvg P R 𝓗 z
          ∂(Measure.pi fun _ : Fin N => P) + τ < multiplierJointStarAvg P R 𝓗 x} ≤
      (2 / 3) ^ k + N * P {y | τ / 2 < (∫⁻ t, ‖t‖ₑ ∂R) * F y} +
        (N * P {y | τ / 2 < k * ((∫⁻ t, ‖t‖ₑ ∂R) * F y)}) ^ 2 := by
  classical
  set ν := Measure.pi fun _ : Fin N => P
  set S := multiplierJointStarAvg (I := Fin N) P R 𝓗
  set E := ∫⁻ z, S z ∂ν
  set m₁ := ∫⁻ t, ‖t‖ₑ ∂R
  set W : 𝒳 → ℝ≥0∞ := fun y => m₁ * F y with hWdef
  have hW : Measurable W := hF.const_mul _
  obtain ⟨G, A, _, hG, hA, hA2, hAmean, hctrl⟩ :=
    exists_jointStar_control_sets P R 𝓗 hRi hR0 F hF hdom N
  set D₁ := {y | τ / 2 < W y}
  set D₂ := {y | τ / 2 < k * W y}
  have hD₁ : MeasurableSet D₁ := measurableSet_lt measurable_const hW
  set C := {x : Fin N → 𝒳 | (k : ℕ∞) ≤ controlNumber (fun _ : Fin 3 => A) x}
  set B₁ := ⋃ i : Fin N, (fun x : Fin N → 𝒳 => x i) ⁻¹' D₁
  set B₂ := ⋃ i : Fin N, ⋃ j : Fin N, ({x : Fin N → 𝒳 | x i ∈ D₂ ∧ x j ∈ D₂} ∩ {_x | i ≠ j})
  have hsub : ∀ᵐ x ∂ν, 6 * E + τ < S x → x ∈ C ∪ B₁ ∪ B₂ := by
    filter_upwards [hG] with x hxG
    intro hx
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hC, hB1⟩, hB2⟩ := hcon
    have hlt : controlNumber (fun _ : Fin 3 => A) x < k := not_le.1 hC
    obtain ⟨y, hy, hcount⟩ := exists_uncontrolledCount_eq (ne_top_of_lt hlt)
    have hcountk : uncontrolledCount y x < k := by
      rw [← hcount] at hlt; exact_mod_cast hlt
    have hcontrol := hctrl x hxG y hy
    have hyl : ∑ l, S (y l) ≤ 6 * E := by
      calc ∑ l, S (y l) ≤ ∑ _l : Fin 3, 2 * E := Finset.sum_le_sum fun l _ => hAmean (y l) (hy l)
        _ = 6 * E := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
            norm_num
    have hU : ∑ i ∈ Finset.univ.filter (fun i => ∀ l, y l i ≠ x i), W (x i) ≤ τ := by
      refine sum_le_of_le_half _ (w := fun i => W (x i)) (k := k) ?_ (fun i => ?_) ?_
      · simpa [uncontrolledCount] using hcountk
      · by_contra h
        exact hB1 (mem_iUnion.2 ⟨i, not_le.1 h⟩)
      · intro i j hij hi hj
        exact hB2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ⟨⟨hi, hj⟩, hij⟩⟩⟩)
    have : S x ≤ 6 * E + τ := by
      calc S x ≤ _ := hcontrol
        _ ≤ τ + 6 * E := add_le_add hU hyl
        _ = 6 * E + τ := add_comm _ _
    exact absurd hx (not_lt.2 this)
  have hC : ν C ≤ (2 / 3) ^ k := by
    have := measure_le_controlNumber_le_pow (μ := P) (q := 3) (by norm_num) hA hA2 hk
    simpa only [Nat.cast_ofNat] using this
  have hB₁ : ν B₁ ≤ N * P D₁ := by
    refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
    have hev : ∀ i : Fin N, ν ((fun x : Fin N → 𝒳 => x i) ⁻¹' D₁) = P D₁ := fun i =>
      (measurePreserving_eval (fun _ : Fin N => P) i).measure_preimage hD₁.nullMeasurableSet
    simp_rw [hev]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB₂ : ν B₂ ≤ (N * P D₂) ^ 2 := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ i : Fin N, ν (⋃ j : Fin N, ({x : Fin N → 𝒳 | x i ∈ D₂ ∧ x j ∈ D₂} ∩ {_x | i ≠ j}))
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, P D₂ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          by_cases hij : i = j
          · simp [hij]
          · rw [← pi_eval_mem_and_mem P hij]
            exact measure_mono inter_subset_left
      _ = (N * P D₂) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ν {x | 6 * E + τ < S x} ≤ ν (C ∪ B₁ ∪ B₂) := measure_mono_ae hsub
    _ ≤ ν C + ν B₁ + ν B₂ := (measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hC hB₁) hB₂


/-- Lemma 2.9.8's dyadic numerical bound for an arbitrary raw class and a
measurable pointwise envelope. The concentration/control input is derived. -/
theorem tsum_measure_jointStarAvg_gt_le_envelope (P : Measure 𝒳) [IsProbabilityMeasure P]
    [IsProbabilityMeasure R] (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (F : 𝒳 → ℝ≥0∞) (hF : Measurable F)
    (hdom : ∀ h ∈ 𝓗, ∀ x, ‖h x‖ₑ ≤ F x) {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, Measure.pi (fun _ : Fin (2 ^ n) => P)
        {x | 6 * ∫⁻ z, multiplierJointStarAvg P R 𝓗 z ∂(Measure.pi fun _ : Fin (2 ^ n) => P) +
          ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarAvg P R 𝓗 x} ≤
      2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 * (∫⁻ y, F y ^ 2 ∂P) / ENNReal.ofReal (t ^ 2) := by
  set m₁ := ∫⁻ s, ‖s‖ₑ ∂R
  set W : 𝒳 → ℝ≥0∞ := fun y => m₁ * F y with hWdef
  set V : 𝒳 → ℝ≥0∞ := fun y => W y ^ 2 with hVdef
  have hV : Measurable V := ((hF).const_mul _).pow_const _
  set c : ℝ≥0∞ := ENNReal.ofReal (t ^ 2 / 4) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, ENNReal.ofReal_ne_zero_iff]  -- `0 < t²/4`
    positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  -- the bound for one `n`
  have hn : ∀ n : ℕ, Measure.pi (fun _ : Fin (2 ^ n) => P)
      {x | 6 * ∫⁻ z, multiplierJointStarAvg P R 𝓗 z ∂(Measure.pi fun _ : Fin (2 ^ n) => P) +
        ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarAvg P R 𝓗 x} ≤
          2 ^ 33 * dyadicConv P V c n := by
    intro n
    set τ := ENNReal.ofReal (t * √(2 ^ n))
    have hτ : (τ / 2) ^ 2 = c * 2 ^ n := ofReal_mul_sqrt_div_two_sq ht.le n
    refine le_mul_of_forall_le_two_div_three_pow prob_le_one fun l hl => ?_
    have hk : 3 ≤ 2 ^ l :=
      le_trans (by norm_num) (Nat.pow_le_pow_right two_pos hl)
    have hA := measure_jointStarAvg_gt_le_envelope (N := 2 ^ n) P hRi hR0 F hF hdom hk τ
    push_cast at hA
    refine hA.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · -- `2ⁿ P(W > τ/2) ≤ γ(n) ≤ β(n)`
      refine le_trans ?_ (dyadicTail_le_dyadicConv (n : ℤ))
      rw [dyadicTail, zpow_natCast]
      refine mul_le_mul_right (measure_mono fun y hy => ?_) _
      simp only [mem_ofPred_eq] at hy ⊢
      rw [← hτ]
      exact ENNReal.pow_lt_pow_left two_ne_zero hy
    · -- `2ⁿ P(2^l W > τ/2) ≤ 2^{4l} β(n)`
      refine pow_le_pow_left₀ zero_le ?_ 2
      refine le_trans ?_ (two_pow_mul_measure_le_dyadicConv n l)
      refine mul_le_mul_right (measure_mono fun y hy => ?_) _
      simp only [mem_ofPred_eq] at hy ⊢
      have hsq := ENNReal.pow_lt_pow_left two_ne_zero hy
      rw [hτ, mul_pow, ← pow_mul] at hsq
      have hsplit : (2 : ℝ≥0∞) ^ n = 2 ^ (2 * l) * 2 ^ ((n : ℤ) - (2 * l : ℕ)) := by
        rw [← zpow_natCast (2 : ℝ≥0∞) (2 * l), ← ENNReal.zpow_add h2 h2t, ← zpow_natCast]
        congr 1
        ring
      rw [hsplit, mul_left_comm] at hsq
      have h2l0 : (2 : ℝ≥0∞) ^ (2 * l) ≠ 0 := pow_ne_zero _ h2
      have h2lt : (2 : ℝ≥0∞) ^ (2 * l) ≠ ⊤ := ENNReal.pow_ne_top h2t
      rw [mul_comm l 2] at hsq
      exact (ENNReal.mul_lt_mul_iff_right h2l0 h2lt).1 hsq
  calc _ ≤ ∑' n : ℕ, 2 ^ 33 * dyadicConv P V c n := ENNReal.tsum_le_tsum hn
    _ = 2 ^ 33 * ∑' n : ℕ, dyadicConv P V c n := ENNReal.tsum_mul_left
    _ ≤ 2 ^ 33 * (2 * ∑' j : ℤ, dyadicTail P V c j) := mul_le_mul_right tsum_dyadicConv_le _
    _ ≤ 2 ^ 33 * (2 * (2 * c⁻¹ * ∫⁻ y, V y ∂P)) :=
        mul_le_mul_right (mul_le_mul_right (tsum_dyadicTail_le hV hc0 hct) _) _
    _ = 2 ^ 37 * m₁ ^ 2 * (∫⁻ y, F y ^ 2 ∂P) / ENNReal.ofReal (t ^ 2) := by
        have hVint : ∫⁻ y, V y ∂P = m₁ ^ 2 * ∫⁻ y, F y ^ 2 ∂P := by
          rw [← lintegral_const_mul _ ((hF).pow_const _)]
          simp only [hVdef, hWdef, mul_pow]
        have hcinv : c⁻¹ = 4 * (ENNReal.ofReal (t ^ 2))⁻¹ := by
          rw [hcdef, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
            ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl (by simp)), div_eq_mul_inv]
          norm_num
        rw [hVint, hcinv, div_eq_mul_inv]
        ring


/-- Lemma 2.9.8 (vdV&W 2023, pp. 274–275) for the actual unrestricted
class and its original OUTER second moment. The first star is JOINT before
weight integration. Extended moments, empty classes and zero m1 are retained. -/
theorem tsum_measure_multiplierJointStarAvg_gt_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, (Measure.pi fun _ : Fin (2 ^ n) => P)
        {x | 6 * ∫⁻ z, multiplierJointStarAvg P R H z
              ∂(Measure.pi fun _ : Fin (2 ^ n) => P) +
          ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarAvg P R H x} ≤
      2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 *
        outerLIntegral P (fun x => envSup H x ^ 2) / ENNReal.ofReal (t ^ 2) := by
  let F := measurableCover P (envSup H)
  have hF : Measurable F := measurable_measurableCover _ _
  have hdom (h : X → ℝ) (hh : h ∈ H) (x : X) : ‖h x‖ₑ ≤ F x :=
    (le_iSup₂_of_le h hh le_rfl).trans (le_measurableCover P (envSup H) x)
  have hbound := tsum_measure_jointStarAvg_gt_le_envelope P hRi hR0 F hF hdom ht
  have heq : (∫⁻ x, F x ^ 2 ∂P) = outerLIntegral P (fun x => envSup H x ^ 2) := by
    rw [outerLIntegral_eq_lintegral_measurableCover]
    exact lintegral_congr_ae (measurableCover_sq_ae_eq P (envSup H))
  simpa only [heq] using hbound

/-- The empty sample has zero joint-star average. Both finite data and
weight spaces are singletons, so no exceptional-version value remains. -/
theorem multiplierJointStarAvg_zero
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ)) (x : Fin 0 → X) :
    multiplierJointStarAvg P R H x = 0 := by
  let E := measurableCover P (envSup H)
  have hE : Measurable E := measurable_measurableCover _ _
  have hdom (h : X → ℝ) (hh : h ∈ H) (y : X) : ‖h y‖ₑ ≤ E y :=
    (le_iSup₂_of_le h hh le_rfl).trans (le_measurableCover P (envSup H) y)
  have hd := ae_multiplierJointStarAvg_le_sum_envelope (I := Fin 0) P R H E hE hdom
  obtain ⟨y, hy⟩ := hd.exists
  rw [Subsingleton.elim x y]
  exact le_antisymm (by simpa using hy) zero_le

/-- Adding one observation increases the source joint-star average AE.
The proof uses actual mean-zero independent additions, not a supplied
monotonicity premise, and retains the original unrestricted class. -/
theorem ae_multiplierJointStarAvg_castSucc_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) => P),
      multiplierJointStarAvg P R H (fun j : Fin n => x (Fin.castSucc j)) ≤
        multiplierJointStarAvg P R H x := by
  classical
  let eX : (Fin (n + 1) → X) ≃ᵐ ((Fin n → X) × X) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (Fin.last n)).trans
      (MeasurableEquiv.prodComm (α := X) (β := Fin n → X))
  let eR : (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
      (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ))
  have heX : MeasurePreserving eX (Measure.pi fun _ : Fin (n + 1) => P)
      ((Measure.pi fun _ : Fin n => P).prod P) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) (Fin.last n))
  have heR : MeasurePreserving eR (Measure.pi fun _ : Fin (n + 1) => R)
      ((Measure.pi fun _ : Fin n => R).prod R) :=
    Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => R) (Fin.last n))
  have hx1 (x : Fin (n + 1) → X) : (eX x).1 = fun j => x (Fin.castSucc j) := by
    funext j
    change x ((Fin.last n).succAbove j) = x (Fin.castSucc j)
    rw [Fin.succAbove_last]
  have hx2 (x : Fin (n + 1) → X) : (eX x).2 = x (Fin.last n) := rfl
  have hr1 (w : Fin (n + 1) → ℝ) : (eR w).1 = fun j => w (Fin.castSucc j) := by
    funext j
    change w ((Fin.last n).succAbove j) = w (Fin.castSucc j)
    rw [Fin.succAbove_last]
  have hr2 (w : Fin (n + 1) → ℝ) : (eR w).2 = w (Fin.last n) := rfl
  let a : H → (Fin n → X) → (Fin n → ℝ) → ℝ := fun h x w => ∑ i, w i * h.1 (x i)
  let b : H → X → ℝ → ℝ := fun h x t => t * h.1 x
  have hbi (h : H) (x : X) : Integrable (b h x) R := hRi.mul_const _
  have hb0 (h : H) (x : X) : ∫ t, b h x t ∂R = 0 := by
    rw [show b h x = (fun t => t * h.1 x) from rfl,
      integral_mul_const, hR0, zero_mul]
  let T : ((Fin n → X) × X) × ((Fin n → ℝ) × ℝ) → ℝ≥0∞ := fun z =>
    ⨆ h : H, ‖a h z.1.1 z.2.1 + b h z.1.2 z.2.2‖ₑ
  have hraw : T ∘ (eX.prodCongr eR) =
      (fun z : (Fin (n + 1) → X) × (Fin (n + 1) → ℝ) =>
        ⨆ h ∈ H, ‖∑ i, z.2 i * h (z.1 i)‖ₑ) := by
    funext z
    change (⨆ h : H, ‖a h (eX z.1).1 (eR z.2).1 +
      b h (eX z.1).2 (eR z.2).2‖ₑ) = _
    rw [hx1, hx2, hr1, hr2]
    have hs (h : H) : (∑ i : Fin n, z.2 (Fin.castSucc i) * h.1 (z.1 (Fin.castSucc i))) +
        z.2 (Fin.last n) * h.1 (z.1 (Fin.last n)) = ∑ i, z.2 i * h.1 (z.1 i) :=
      (Fin.sum_univ_castSucc (fun i => z.2 i * h.1 (z.1 i))).symm
    simp only [a, b]
    simp_rw [hs]
    simp only [iSup_subtype]
  have ht := jointStarAverage_comp_equiv_ae
    (Measure.pi fun _ : Fin (n + 1) => P) ((Measure.pi fun _ : Fin n => P).prod P)
    (Measure.pi fun _ : Fin (n + 1) => R) ((Measure.pi fun _ : Fin n => R).prod R)
    eX eR heX heR T
  rw [hraw] at ht
  have hl := ae_jointStarAverage_add_centered (Measure.pi fun _ : Fin n => P) P
    (Measure.pi fun _ : Fin n => R) R a b hbi hb0
  filter_upwards [ht, heX.quasiMeasurePreserving.ae hl] with x hx hxl
  dsimp only [Function.comp_apply] at hx
  change jointStarAverage (Measure.pi fun _ : Fin n => P) (Measure.pi fun _ : Fin n => R)
    (fun z => ⨆ h : H, ‖a h z.1 z.2‖ₑ) (eX x).1 ≤
      jointStarAverage ((Measure.pi fun _ : Fin n => P).prod P)
        ((Measure.pi fun _ : Fin n => R).prod R) T (eX x) at hxl
  rw [← hx, hx1] at hxl
  simp only [a, iSup_subtype] at hxl
  convert hxl using 1 <;> congr!

private theorem jointAvg_div_sqrt_le_of_mono
    (S : ℕ → ℝ≥0∞) (hmono : Monotone S) {k : ℕ} (hk : k ≠ 0) :
    S k / ENNReal.ofReal √k ≤ ENNReal.ofReal √2 *
      (S (2 ^ (Nat.log 2 k + 1)) / ENNReal.ofReal √((2 : ℝ) ^ (Nat.log 2 k + 1))) := by
  set j := Nat.log 2 k
  have hk1 : 2 ^ j ≤ k := Nat.pow_log_le_self 2 hk
  have hk2 : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  set a := S (2 ^ (j + 1))
  have hmono : S k ≤ a :=
    hmono hk2.le
  have hsq : ENNReal.ofReal √((2 : ℝ) ^ j) ≤ ENNReal.ofReal √k := by
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact_mod_cast hk1
  have hsplit : ENNReal.ofReal √((2 : ℝ) ^ (j + 1)) =
      ENNReal.ofReal √2 * ENNReal.ofReal √((2 : ℝ) ^ j) := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two, pow_succ,
      mul_comm]
  have h0 : ENNReal.ofReal √2 ≠ 0 := by simp
  have ht : ENNReal.ofReal √2 ≠ ⊤ := ENNReal.ofReal_ne_top
  calc S k / ENNReal.ofReal √k
      ≤ a / ENNReal.ofReal √((2 : ℝ) ^ j) := ENNReal.div_le_div hmono hsq
    _ = ENNReal.ofReal √2 * (a / ENNReal.ofReal √((2 : ℝ) ^ (j + 1))) := by
        rw [hsplit, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h0 ht]

private theorem ae_monotone_multiplierJointStarAvg_sample
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (P : Measure X) [IsProbabilityMeasure P] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (Xn : ℕ → Ω → X) (hXm : ∀ i, Measurable (Xn i))
    (hX : iIndepFun Xn μ) (hXP : ∀ i, μ.map (Xn i) = P)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) :
    ∀ᵐ ω ∂μ, Monotone (fun N => multiplierJointStarAvg P R H
      (fun i : Fin N => Xn i ω)) := by
  have hsample (N : ℕ) : Measurable (fun ω => fun i : Fin N => Xn i ω) :=
    measurable_pi_iff.2 fun i => hXm i
  have hlaw := map_sample_eq_pi hXm hX hXP
  have hn (n : ℕ) : ∀ᵐ ω ∂μ,
      multiplierJointStarAvg P R H (fun i : Fin n => Xn i ω) ≤
        multiplierJointStarAvg P R H (fun i : Fin (n + 1) => Xn i ω) := by
    have hmp : MeasurePreserving (fun ω => fun i : Fin (n + 1) => Xn i ω)
        μ (Measure.pi fun _ : Fin (n + 1) => P) := ⟨hsample _, hlaw _⟩
    exact hmp.quasiMeasurePreserving.ae (ae_multiplierJointStarAvg_castSucc_le P R H hRi hR0 n)
  filter_upwards [ae_all_iff.2 hn] with ω hω
  exact monotone_nat_of_le_succ hω

private theorem measurable_jointAvg_fin
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ)) (N : ℕ) :
    Measurable (multiplierJointStarAvg (I := Fin N) P R H) :=
  measurable_jointStarAverage _ _ _

private theorem ae_jointAvg_zero_moment
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hm0 : ∫⁻ t, ‖t‖ₑ ∂R = 0) (N : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin N => P), multiplierJointStarAvg P R H x = 0 := by
  let E := measurableCover P (envSup H)
  have hE : Measurable E := measurable_measurableCover _ _
  have hdom (h : X → ℝ) (hh : h ∈ H) (x : X) : ‖h x‖ₑ ≤ E x :=
    (le_iSup₂_of_le h hh le_rfl).trans (le_measurableCover P (envSup H) x)
  filter_upwards [ae_multiplierJointStarAvg_le_sum_envelope
    (I := Fin N) P R H E hE hdom] with x hx
  exact le_antisymm (by simpa only [hm0, zero_mul] using hx) zero_le

section CorollarySample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → 𝒳} {P : Measure 𝒳}

private theorem ae_limsup_jointAvg_sample [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hXP : ∀ i, μ.map (X i) = P)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (hZ : outerLIntegral P (fun y => envSup 𝓗 y ^ 2) ≠ ⊤) :
    ∀ᵐ ω ∂μ, limsup (fun k =>
      multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k)
        atTop ≤
      ENNReal.ofReal (6 * √2) * limsup (fun k =>
        (∫⁻ ω, multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) ∂μ) /
          ENNReal.ofReal √k) atTop := by
  set S : ℕ → Ω → ℝ≥0∞ :=
    fun k ω => multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) with hSdef
  set u : ℕ → ℝ≥0∞ := fun k => (∫⁻ ω, S k ω ∂μ) / ENNReal.ofReal √k with hu
  set L := limsup u atTop with hLdef
  by_cases hL : L = ⊤
  · refine Eventually.of_forall fun ω => ?_
    rw [hL, ENNReal.mul_top (by simp)]
    exact le_top
  have hsample : ∀ N, Measurable fun ω => (fun i : Fin N => X i ω) := fun N =>
    measurable_pi_iff.2 fun i => hXm i
  have hlaw := map_sample_eq_pi hXm hX hXP
  have hES : ∀ N, ∫⁻ ω, S N ω ∂μ =
      ∫⁻ x, multiplierJointStarAvg P R 𝓗 x ∂(Measure.pi fun _ : Fin N => P) := fun N => by
    rw [← hlaw N, lintegral_map (measurable_jointAvg_fin P R 𝓗 _) (hsample N)]
  have hm₁ : ∫⁻ s, ‖s‖ₑ ∂R ≠ ⊤ := hRi.2.ne
  -- Borel–Cantelli along the dyadic sizes, at the levels `t = 1/(n+1)`
  have hBC : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,
      ¬ (6 * ∫⁻ ω, S (2 ^ j) ω ∂μ + ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) <
        S (2 ^ j) ω) := by
    intro n
    have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsum := tsum_measure_multiplierJointStarAvg_gt_le P R 𝓗 hRi hR0 ht
    have hfin : 2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 * (outerLIntegral P (fun y => envSup 𝓗 y ^ 2)) /
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ 2) ≠ ⊤ :=
      ENNReal.div_ne_top (by finiteness) (by simp; positivity)
    have heq : ∀ j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} =
        Measure.pi (fun _ : Fin (2 ^ j) => P) {x | 6 * ∫⁻ z, multiplierJointStarAvg P R 𝓗 z
          ∂(Measure.pi fun _ : Fin (2 ^ j) => P) +
          ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) <
            multiplierJointStarAvg P R 𝓗 x} := by
      intro j
      rw [hES, ← hlaw, Measure.map_apply (hsample _)
        (measurableSet_lt measurable_const (measurable_jointAvg_fin P R 𝓗 _))]
      rfl
    have hne : ∑' j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (1 / ((n : ℝ) + 1) * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} ≠ ⊤ := by
      simp_rw [heq]
      exact ne_top_of_le_ne_top hfin hsum
    filter_upwards [ae_eventually_notMem hne] with ω hω
    simpa using hω
  have hmono := ae_monotone_multiplierJointStarAvg_sample P μ R 𝓗 X hXm hX hXP hRi hR0
  filter_upwards [ae_all_iff.2 hBC, hmono] with ω hω hmω
  set e : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1)) with he
  have hbound : ∀ n, limsup (fun k => S k ω / ENNReal.ofReal √k) atTop ≤
      ENNReal.ofReal √2 * (6 * (L + e n) + e n) := by
    intro n
    have hpos : 0 < e n := ENNReal.ofReal_pos.2 (by positivity)
    have hlt : L < L + e n := ENNReal.lt_add_right hL hpos.ne'
    have hev := eventually_dyadic_of_eventually (eventually_lt_of_limsup_lt hlt)
    have hdy : ∀ᶠ j in atTop,
        S (2 ^ j) ω / ENNReal.ofReal √((2 : ℝ) ^ j) ≤ 6 * (L + e n) + e n := by
      filter_upwards [hω n, hev] with j hj hj'
      have hc0 : ENNReal.ofReal √((2 : ℝ) ^ j) ≠ 0 := by simp
      have hct : ENNReal.ofReal √((2 : ℝ) ^ j) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hE : ∫⁻ ω, S (2 ^ j) ω ∂μ = u (2 ^ j) * ENNReal.ofReal √((2 : ℝ) ^ j) := by
        simp only [hu]
        push_cast
        rw [ENNReal.div_mul_cancel hc0 hct]
      rw [ENNReal.div_le_iff hc0 hct]
      refine (not_lt.1 hj).trans ?_
      rw [hE, ENNReal.ofReal_mul (by positivity), add_mul, mul_assoc]
      gcongr
    have hall : ∀ᶠ k in atTop, S k ω / ENNReal.ofReal √k ≤
        ENNReal.ofReal √2 * (6 * (L + e n) + e n) := by
      obtain ⟨J, hJ⟩ := eventually_atTop.1 hdy
      refine eventually_atTop.2 ⟨2 ^ J, fun k hk => ?_⟩
      have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos J) hk).ne'
      refine (jointAvg_div_sqrt_le_of_mono (fun k => S k ω) hmω hk0).trans ?_
      have hJle : J ≤ Nat.log 2 k + 1 :=
        (Nat.le_log_of_pow_le (by norm_num) hk).trans (Nat.le_succ _)
      exact mul_le_mul_right (hJ _ hJle) _
    exact limsup_le_of_le (h := hall)
  have hlim : Tendsto (fun n => ENNReal.ofReal √2 * (6 * (L + e n) + e n)) atTop
      (𝓝 (ENNReal.ofReal √2 * (6 * (L + 0) + 0))) := by
    have h0 : Tendsto e atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [he] using this
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h0) (Or.inr (by norm_num))).add h0
  refine (ge_of_tendsto' hlim hbound).trans (le_of_eq ?_)
  simp only [add_zero]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring


private theorem lintegral_iSup_jointAvg_sample [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (hXP : ∀ i, μ.map (X i) = P)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) :
    ∫⁻ ω, ⨆ k, multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k ∂μ ≤
      9 * (⨆ k, (∫⁻ ω, multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) ∂μ) /
        ENNReal.ofReal √k) +
        2 ^ 21 * (∫⁻ s, ‖s‖ₑ ∂R) * (outerLIntegral P (fun y => envSup 𝓗 y ^ 2)) ^ (1 / 2 : ℝ) := by
  set S : ℕ → Ω → ℝ≥0∞ :=
    fun k ω => multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) with hSdef
  set u : ℕ → ℝ≥0∞ := fun k => (∫⁻ ω, S k ω ∂μ) / ENNReal.ofReal √k with hu
  set M := ⨆ k, u k with hMdef
  change ∫⁻ ω, ⨆ k, S k ω / ENNReal.ofReal √k ∂μ ≤ 9 * M +
    2 ^ 21 * (∫⁻ s, ‖s‖ₑ ∂R) * (outerLIntegral P (fun y => envSup 𝓗 y ^ 2)) ^ (1 / 2 : ℝ)
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.mul_top (by norm_num), top_add]
    exact le_top
  by_cases hZt : outerLIntegral P (fun y => envSup 𝓗 y ^ 2) = ⊤
  · by_cases hm0 : ∫⁻ s, ‖s‖ₑ ∂R = 0
    · have hsample (N : ℕ) : Measurable (fun ω => fun i : Fin N => X i ω) :=
        measurable_pi_iff.2 fun i => hXm i
      have hlaw := map_sample_eq_pi hXm hX hXP
      have h0 (k : ℕ) : ∀ᵐ ω ∂μ, S k ω = 0 := by
        have hmp : MeasurePreserving (fun ω => fun i : Fin k => X i ω)
            μ (Measure.pi fun _ : Fin k => P) := ⟨hsample k, hlaw k⟩
        exact hmp.quasiMeasurePreserving.ae (ae_jointAvg_zero_moment P R 𝓗 hm0 k)
      have he : (fun ω => ⨆ k, S k ω / ENNReal.ofReal √k) =ᵐ[μ] 0 := by
        filter_upwards [ae_all_iff.2 h0] with ω hω
        simp only [hω, ENNReal.zero_div, iSup_const, Pi.zero_apply]
      rw [lintegral_congr_ae he]
      simp only [Pi.zero_apply, lintegral_zero]
      exact zero_le
    · rw [hZt, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (mul_ne_zero (by norm_num) hm0), add_top]
      exact le_top
  have hZ : outerLIntegral P (fun y => envSup 𝓗 y ^ 2) ≠ ⊤ := hZt
  set m₁ := ∫⁻ s, ‖s‖ₑ ∂R
  set Z := outerLIntegral P (fun y => envSup 𝓗 y ^ 2)
  set σ := Z ^ (1 / 2 : ℝ)
  set K := 2 ^ 37 * m₁ ^ 2 * Z
  have hm₁ : m₁ ≠ ⊤ := hRi.2.ne
  have hσ : σ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hZ
  have hsample : ∀ N, Measurable fun ω => (fun i : Fin N => X i ω) := fun N =>
    measurable_pi_iff.2 fun i => hXm i
  have hSm : ∀ k, Measurable (S k) := fun k => (measurable_jointAvg_fin P R 𝓗 _).comp (hsample k)
  have hlaw := map_sample_eq_pi hXm hX hXP
  have hES : ∀ N, ∫⁻ ω, S N ω ∂μ =
      ∫⁻ x, multiplierJointStarAvg P R 𝓗 x ∂(Measure.pi fun _ : Fin N => P) := fun N => by
    rw [← hlaw N, lintegral_map (measurable_jointAvg_fin P R 𝓗 _) (hsample N)]
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal √((2 : ℝ) ^ j) with hc
  have hc0 : ∀ j, c j ≠ 0 := fun j => by simp [hc]
  have hct : ∀ j, c j ≠ ⊤ := fun j => ENNReal.ofReal_ne_top
  set y : Ω → ℝ≥0∞ := fun ω => ⨆ j, S (2 ^ j) ω / c j with hydef
  have hy : Measurable y := Measurable.iSup fun j => (hSm _).div_const _
  -- the supremum over all sizes is at most `√2` times the dyadic one
  have hmono := ae_monotone_multiplierJointStarAvg_sample P μ R 𝓗 X hXm hX hXP hRi hR0
  have hpt : ∀ᵐ ω ∂μ, (⨆ k, S k ω / ENNReal.ofReal √k) ≤ ENNReal.ofReal √2 * y ω := by
    filter_upwards [hmono] with ω hmω
    refine iSup_le fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp only [hSdef, multiplierJointStarAvg_zero, ENNReal.zero_div]
      exact zero_le
    · refine (jointAvg_div_sqrt_le_of_mono (fun k => S k ω) hmω hk).trans ?_
      exact mul_le_mul_right (le_iSup (fun j => S (2 ^ j) ω / c j) _) _
  -- the tail of the dyadic supremum, by Lemma 2.9.8
  have htail : ∀ s : ℝ≥0∞, s ≠ 0 → s ≠ ⊤ → μ {ω | 6 * M + s < y ω} ≤ K / s ^ 2 := by
    intro s hs0 hst
    set t := s.toReal
    have ht : 0 < t := ENNReal.toReal_pos hs0 hst
    have hsub : {ω | 6 * M + s < y ω} ⊆ ⋃ j : ℕ, {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
        ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} := by
      intro ω hω
      have hω' : 6 * M + s < ⨆ j, S (2 ^ j) ω / c j := hω
      obtain ⟨j, hj⟩ := lt_iSup_iff.1 hω'
      refine mem_iUnion.2 ⟨j, ?_⟩
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hc0 j)) (Or.inl (hct j))] at hj
      refine lt_of_le_of_lt ?_ hj
      have hE : ∫⁻ ω, S (2 ^ j) ω ∂μ = u (2 ^ j) * c j := by
        simp only [hu, hc]
        push_cast
        rw [ENNReal.div_mul_cancel (hc0 j) (hct j)]
      rw [hE, ENNReal.ofReal_mul ht.le, ENNReal.ofReal_toReal hst, add_mul, mul_assoc]
      gcongr
      exact le_iSup u _
    calc μ {ω | 6 * M + s < y ω} ≤ μ (⋃ j : ℕ, {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
          ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω}) := measure_mono hsub
      _ ≤ ∑' j : ℕ, μ {ω | 6 * ∫⁻ ω, S (2 ^ j) ω ∂μ +
          ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < S (2 ^ j) ω} := measure_iUnion_le _
      _ = ∑' j : ℕ, Measure.pi (fun _ : Fin (2 ^ j) => P)
          {x | 6 * ∫⁻ z, multiplierJointStarAvg P R 𝓗 z
            ∂(Measure.pi fun _ : Fin (2 ^ j) => P) +
            ENNReal.ofReal (t * √((2 : ℝ) ^ j)) < multiplierJointStarAvg P R 𝓗 x} := by
          refine tsum_congr fun j => ?_
          rw [hES, ← hlaw, Measure.map_apply (hsample _)
            (measurableSet_lt measurable_const (measurable_jointAvg_fin P R 𝓗 _))]
          rfl
      _ ≤ K / ENNReal.ofReal (t ^ 2) := tsum_measure_multiplierJointStarAvg_gt_le P R 𝓗 hRi hR0 ht
      _ = K / s ^ 2 := by rw [ENNReal.ofReal_pow ht.le, ENNReal.ofReal_toReal hst]
  -- the discrete layer-cake bound
  have h6M : 6 * M ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hM
  have hlayer : ∀ d : ℝ≥0∞, d ≠ 0 → d ≠ ⊤ → ∫⁻ ω, y ω ∂μ ≤ 6 * M + d + 2 * K / d := by
    intro d hd0 hdt
    have hterm : ∀ i : ℕ, ∫⁻ ω, (if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else 0) ∂μ =
        d * 2 ^ i * μ {ω | 6 * M + d * 2 ^ i < y ω} := by
      intro i
      rw [← lintegral_indicator_const (measurableSet_lt measurable_const hy)]
      refine lintegral_congr fun ω => ?_
      simp [Set.indicator_apply]
    have hmeas : ∀ i : ℕ, Measurable fun ω =>
        (if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else (0 : ℝ≥0∞)) := fun i =>
      Measurable.ite (measurableSet_lt measurable_const hy) measurable_const measurable_const
    have hsumeq : ∀ i : ℕ, d * 2 ^ i * (K / (d * 2 ^ i) ^ 2) = K / d * 2⁻¹ ^ i := by
      intro i
      have ha0 : d * 2 ^ i ≠ 0 := mul_ne_zero hd0 (pow_ne_zero _ two_ne_zero)
      have hat : d * 2 ^ i ≠ ⊤ := ENNReal.mul_ne_top hdt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      rw [div_eq_mul_inv, div_eq_mul_inv, sq, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat),
        ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt), ENNReal.inv_pow]
      calc d * 2 ^ i * (K * ((d⁻¹ * 2⁻¹ ^ i) * (d⁻¹ * 2⁻¹ ^ i)))
          = K * d⁻¹ * 2⁻¹ ^ i * ((d * 2 ^ i) * (d⁻¹ * 2⁻¹ ^ i)) := by ring
        _ = K * d⁻¹ * 2⁻¹ ^ i := by
            rw [← ENNReal.inv_pow, ← ENNReal.mul_inv (Or.inl hd0) (Or.inl hdt),
              ENNReal.mul_inv_cancel ha0 hat, mul_one]
    calc ∫⁻ ω, y ω ∂μ
        ≤ ∫⁻ ω, (6 * M + d + ∑' i : ℕ,
            if 6 * M + d * 2 ^ i < y ω then d * 2 ^ i else 0) ∂μ :=
          lintegral_mono fun ω => le_add_tsum_ite h6M hd0 hdt
      _ = 6 * M + d + ∑' i : ℕ, d * 2 ^ i * μ {ω | 6 * M + d * 2 ^ i < y ω} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun i => (hmeas i).aemeasurable]
          simp_rw [hterm]
      _ ≤ 6 * M + d + ∑' i : ℕ, d * 2 ^ i * (K / (d * 2 ^ i) ^ 2) := by
          gcongr with i
          exact htail _ (mul_ne_zero hd0 (pow_ne_zero _ two_ne_zero))
            (ENNReal.mul_ne_top hdt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      _ = 6 * M + d + 2 * K / d := by
          simp_rw [hsumeq]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
          simp only [K, div_eq_mul_inv]
          ring
  -- the choice of the level `d`
  set d₀ := 2 ^ 19 * m₁ * σ with hd₀
  have hK : 2 * K = d₀ ^ 2 := by
    have hσ2 : σ ^ 2 = Z := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hd₀, mul_pow, mul_pow, hσ2]
    ring
  have hy_le : ∫⁻ ω, y ω ∂μ ≤ 6 * M + 2 * d₀ := by
    by_cases hd0 : d₀ = 0
    · have hK0 : K = 0 := by
        have : 2 * K = 0 := by rw [hK, hd0]; simp
        simpa using this
      rw [hd0, mul_zero, add_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have := hlayer ε (ENNReal.coe_ne_zero.2 hε.ne') ENNReal.coe_ne_top
      simpa [hK0] using this
    · have hdt : d₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hm₁) hσ
      have := hlayer d₀ hd0 hdt
      rwa [hK, sq, ENNReal.mul_div_cancel_right hd0 hdt, add_assoc, ← two_mul] at this
  calc ∫⁻ ω, ⨆ k, multiplierJointStarAvg P R 𝓗 (fun i : Fin k => X i ω) / ENNReal.ofReal √k ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal √2 * y ω ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal √2 * ∫⁻ ω, y ω ∂μ := lintegral_const_mul _ hy
    _ ≤ ENNReal.ofReal √2 * (6 * M + 2 * d₀) := mul_le_mul_right hy_le _
    _ = ENNReal.ofReal √2 * ENNReal.ofReal 6 * M +
          ENNReal.ofReal √2 * ENNReal.ofReal (2 ^ 20) * (m₁ * σ) := by
        rw [ENNReal.ofReal_ofNat, show ENNReal.ofReal (2 ^ 20) = 2 ^ 20 by
          rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat], hd₀]
        ring
    _ ≤ ENNReal.ofReal 9 * M + ENNReal.ofReal (2 ^ 21) * (m₁ * σ) := by
        gcongr
        · exact ofReal_mul_sqrt_two_le (by norm_num) (by norm_num)
        · exact ofReal_mul_sqrt_two_le (by norm_num) (by norm_num)
    _ = 9 * M + 2 ^ 21 * m₁ * σ := by
        rw [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        ring


end CorollarySample

private theorem canonical_jointAvg_expectation
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ)) (N : ℕ) :
    (∫⁻ ω, multiplierJointStarAvg P R H (fun i : Fin N => (ω : ℕ → X) i) ∂canonLaw P) =
      ∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : Fin N => P) :=
  (measurePreserving_fst.comp (measurePreserving_seqInitTail P N)).lintegral_comp
    (measurable_jointAvg_fin P R H N)

/-- Corollary 2.9.9, first conclusion, for unrestricted raw classes on the
prescribed infinite canonical data product. All joint-star averages are the
actual new source objects; AE monotonicity and the original outerL2 input
are used, without class Pm/countability or supplied controls. -/
theorem ae_limsup_multiplierJointStarAvg_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤) :
    ∀ᵐ ω ∂canonLaw P,
      limsup (fun N => multiplierJointStarAvg P R H
        (fun i : Fin N => (ω : ℕ → X) i) / ENNReal.ofReal √N) atTop ≤
      ENNReal.ofReal (6 * √2) * limsup (fun N =>
        (∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : Fin N => P)) /
          ENNReal.ofReal √N) atTop := by
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → X) => ω i) (canonLaw P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x) (fun _ => measurable_id)
  have h := ae_limsup_jointAvg_sample (P := P) (R := R) (𝓗 := H)
    (X := fun (i : ℕ) (ω : ℕ → X) => ω i)
    (fun i => measurable_pi_apply i) hi (fun i => map_canonSample P i) hRi hR0 hL2.ne
  simp_rw [canonical_jointAvg_expectation P R H] at h
  exact h

/-- Corollary 2.9.9, second conclusion, including infinite outer envelope
moments and zero multiplier first moment. The discrete layer-cake proof
uses derived AE interpolation, with the empty sample treated exactly. -/
theorem lintegral_iSup_multiplierJointStarAvg_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (R : Measure ℝ) [IsProbabilityMeasure R] (H : Set (X → ℝ))
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) :
    (∫⁻ ω, ⨆ N, multiplierJointStarAvg P R H
      (fun i : Fin N => (ω : ℕ → X) i) / ENNReal.ofReal √N ∂canonLaw P) ≤
      9 * (⨆ N, (∫⁻ x, multiplierJointStarAvg P R H x
        ∂Measure.pi (fun _ : Fin N => P)) / ENNReal.ofReal √N) +
      2 ^ 21 * (∫⁻ t, ‖t‖ₑ ∂R) *
        outerLIntegral P (fun x => envSup H x ^ 2) ^ (1 / 2 : ℝ) := by
  have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → X) => ω i) (canonLaw P) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x) (fun _ => measurable_id)
  have h := lintegral_iSup_jointAvg_sample (P := P) (R := R) (𝓗 := H)
    (X := fun (i : ℕ) (ω : ℕ → X) => ω i)
    (fun i => measurable_pi_apply i) hi (fun i => map_canonSample P i) hRi hR0
  simp_rw [canonical_jointAvg_expectation P R H] at h
  exact h

/-- The book's unnormalized conditional average: a JOINT star on the
prescribed infinite canonical data product and arbitrary last space Z,
BEFORE integrating the actual multipliers (vdV&W 2023, p. 274). -/
noncomputable def multiplierJointStarSourceAvg
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    (H : Set (X → ℝ)) (ξ : ℕ → Z → ℝ) (N : ℕ) (ω : ℕ → X) : ℝ≥0∞ :=
  jointStarAverage (canonLaw P) Q (fun q : (ℕ → X) × Z =>
    ⨆ h ∈ H, ‖∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ) ω

/-- The NORMALIZED raw process in Corollary 2.9.9, with its joint star taken
before the multiplier integral. Equality to S_N/sqrt N is proved below;
it is not built into this definition, and N0 uses the real inverse of0. -/
noncomputable def multiplierJointStarSourceNorm
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    (H : Set (X → ℝ)) (ξ : ℕ → Z → ℝ) (N : ℕ) (ω : ℕ → X) : ℝ≥0∞ :=
  jointStarAverage (canonLaw P) Q (fun q : (ℕ → X) × Z =>
    ⨆ h ∈ H, ‖(Real.sqrt N)⁻¹ * ∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ) ω

private theorem jointStarAverage_const_mul_ae
    {D W : Type*} [MeasurableSpace D] [MeasurableSpace W]
    (μ : Measure D) [IsFiniteMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (s : NNReal) (T : D × W → ℝ≥0∞) :
    jointStarAverage μ ν (fun q => (s : ℝ≥0∞) * T q) =ᵐ[μ]
      fun x => (s : ℝ≥0∞) * jointStarAverage μ ν T x := by
  have hc := measurableCover_mul_ae_eq_of_measurable
    (μ := μ.prod ν) (T := T) (S := fun _ => s) measurable_const
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  calc
    _ = ∫⁻ w, (s : ℝ≥0∞) * measurableCover (μ.prod ν) T (x, w) ∂ν :=
      lintegral_congr_ae hx
    _ = _ := lintegral_const_mul _
      ((measurable_measurableCover (μ.prod ν) T).comp measurable_prodMk_left)

/-- Exact normalization of the actual source star, including N0 and zero
coefficients. Finite measurable scalar multiplication commutes AE with the
joint cover, by Lemma1.2.2(iv); no raw outer-Fubini identity is used. -/
theorem multiplierJointStarSourceNorm_scaling_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Z) [IsProbabilityMeasure Q]
    (H : Set (X → ℝ)) (ξ : ℕ → Z → ℝ) (N : ℕ) :
    multiplierJointStarSourceNorm P Q H ξ N =ᵐ[canonLaw P]
      fun ω => ENNReal.ofReal ((Real.sqrt N)⁻¹) * multiplierJointStarSourceAvg P Q H ξ N ω := by
  let s := Real.toNNReal ((Real.sqrt N)⁻¹)
  let T : (ℕ → X) × Z → ℝ≥0∞ := fun q =>
    ⨆ h ∈ H, ‖∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ
  have heq : (fun q : (ℕ → X) × Z =>
      ⨆ h ∈ H, ‖(Real.sqrt N)⁻¹ * ∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ) =
      (fun q => (s : ℝ≥0∞) * T q) := by
    funext q
    simp_rw [eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.2 (Real.sqrt_nonneg _))]
    simp only [T, ENNReal.mul_iSup]
    rfl
  have hs := jointStarAverage_const_mul_ae (canonLaw P) Q s T
  rw [← heq] at hs
  exact hs

/-- The actual source conditional average agrees with canonical finite
joint-star averages, for primitive measurable iid multipliers on ANY Z.
All finite-vector laws and structural coefficient bounds are derived. -/
theorem multiplierJointStarSourceAvg_ae_eq
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤) (N : ℕ) :
    multiplierJointStarSourceAvg P Q H ξ N =ᵐ[canonLaw P]
      fun ω => multiplierJointStarAvg P R H (fun i : Fin N => ω i) :=
  multiplierJointStarAvg_canonSource_ae P R H hL2 N Q
    (fun z i => ξ i z) (measurable_pi_iff.2 fun i => hξm i)
    (map_sample_eq_pi hξm hξi hξR N)

/-- The normalized book object equals S_N/sqrt N AE in the prescribed
canonical data product, for arbitrary multiplier Z and original raw H. -/
theorem multiplierJointStarSourceNorm_ae_eq
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤) (N : ℕ) :
    multiplierJointStarSourceNorm P Q H ξ N =ᵐ[canonLaw P]
      fun ω => multiplierJointStarAvg P R H (fun i : Fin N => ω i) / ENNReal.ofReal √N := by
  filter_upwards [multiplierJointStarSourceNorm_scaling_ae P Q H ξ N,
    multiplierJointStarSourceAvg_ae_eq P R Q H ξ hξm hξi hξR hL2 N] with ω hs ha
  rw [hs, ha]
  by_cases hN : N = 0
  · subst hN
    simp only [multiplierJointStarAvg_zero, mul_zero, ENNReal.zero_div]
  · have hpos : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
    rw [ENNReal.ofReal_inv_of_pos hpos, div_eq_mul_inv, mul_comm]

private theorem sourceAvg_zero_moment_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξR : ∀ i, Q.map (ξ i) = R)
    (hm0 : ∫⁻ t, ‖t‖ₑ ∂R = 0) (N : ℕ) :
    multiplierJointStarSourceAvg P Q H ξ N =ᵐ[canonLaw P] 0 := by
  have hR0 : ∀ᵐ t ∂R, t = 0 := by
    filter_upwards [(lintegral_eq_zero_iff measurable_eNorm).1 hm0] with t ht
    exact eNorm_eq_zero.1 ht
  have hsingle (i : Fin N) : ∀ᵐ z ∂Q, ξ i z = 0 :=
    (show MeasurePreserving (ξ i) Q R from ⟨hξm i, hξR i⟩).quasiMeasurePreserving.ae hR0
  have hN : ∀ᵐ z ∂Q, ∀ i : Fin N, ξ i z = 0 := ae_all_iff.2 hsingle
  let T : (ℕ → X) × Z → ℝ≥0∞ := fun q =>
    ⨆ h ∈ H, ‖∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ
  have hraw : T =ᵐ[(canonLaw P).prod Q] 0 := by
    have hp := (measurePreserving_snd (μ := canonLaw P) (ν := Q)).quasiMeasurePreserving.ae hN
    filter_upwards [hp] with q hq
    change (⨆ h ∈ H, ‖∑ i : Fin N, ξ i q.2 * h (q.1 i)‖ₑ) = 0
    refine le_antisymm (iSup₂_le fun h hh => ?_) zero_le
    simp only [hq, zero_mul, Finset.sum_const_zero, enorm_zero, le_refl]
  have hc : measurableCover ((canonLaw P).prod Q) T =ᵐ[(canonLaw P).prod Q] 0 := by
    filter_upwards [measurableCover_ae_le (μ := (canonLaw P).prod Q)
      measurable_const hraw.le] with q hq
    exact le_antisymm hq zero_le
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with ω hω
  simpa only [multiplierJointStarSourceAvg, jointStarAverage, T,
    Pi.zero_apply, lintegral_zero] using lintegral_congr_ae hω

private theorem sourceNorm_zero_moment_ae
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξR : ∀ i, Q.map (ξ i) = R)
    (hm0 : ∫⁻ t, ‖t‖ₑ ∂R = 0) (N : ℕ) :
    multiplierJointStarSourceNorm P Q H ξ N =ᵐ[canonLaw P] 0 := by
  filter_upwards [multiplierJointStarSourceNorm_scaling_ae P Q H ξ N,
    sourceAvg_zero_moment_ae P R Q H ξ hξm hξR hm0 N] with ω hs ha
  simpa only [ha, Pi.zero_apply, mul_zero] using hs

private theorem sourceNorm_expectation_eq
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤) (N : ℕ) :
    (∫⁻ ω, multiplierJointStarSourceNorm P Q H ξ N ω ∂canonLaw P) =
      (∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : Fin N => P)) /
        ENNReal.ofReal √N := by
  rw [lintegral_congr_ae
    (multiplierJointStarSourceNorm_ae_eq P R Q H ξ hξm hξi hξR hL2 N)]
  have hm : Measurable (fun ω : ℕ → X =>
      multiplierJointStarAvg P R H (fun i : Fin N => ω i)) :=
    (measurable_jointAvg_fin P R H N).comp
      (measurable_pi_iff.2 fun i : Fin N => measurable_pi_apply (i : ℕ))
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ hm, canonical_jointAvg_expectation P R H N]

/-- Corollary 2.9.9, FIRST display, with the literal normalized raw-process
JOINT star and actual iid multipliers on arbitrary last-coordinate Z. No
original class Pm/countability or standard-Borel data assumption is used. -/
theorem ae_limsup_multiplierJointStarSourceNorm_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    (hL2 : outerLIntegral P (fun x => envSup H x ^ 2) < ⊤) :
    ∀ᵐ ω ∂canonLaw P,
      limsup (fun N => multiplierJointStarSourceNorm P Q H ξ N ω) atTop ≤
        ENNReal.ofReal (6 * √2) * limsup (fun N =>
          ∫⁻ z, multiplierJointStarSourceNorm P Q H ξ N z ∂canonLaw P) atTop := by
  have he := ae_all_iff.2 (fun N =>
    multiplierJointStarSourceNorm_ae_eq P R Q H ξ hξm hξi hξR hL2 N)
  filter_upwards [he, ae_limsup_multiplierJointStarAvg_le P R H hRi hR0 hL2] with ω hω hh
  simpa only [hω, sourceNorm_expectation_eq P R Q H ξ hξm hξi hξR hL2] using hh

/-- Corollary 2.9.9, SECOND display, for the actual source normalized joint
star on arbitrary Z. Infinite original outer second moments and m1=0 are
both retained. The right-hand side uses the SAME source conditional norm. -/
theorem lintegral_iSup_multiplierJointStarSourceNorm_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0) :
    (∫⁻ ω, ⨆ N, multiplierJointStarSourceNorm P Q H ξ N ω ∂canonLaw P) ≤
      9 * (⨆ N, ∫⁻ z, multiplierJointStarSourceNorm P Q H ξ N z ∂canonLaw P) +
        2 ^ 21 * (∫⁻ t, ‖t‖ₑ ∂R) *
          outerLIntegral P (fun x => envSup H x ^ 2) ^ (1 / 2 : ℝ) := by
  by_cases hL : outerLIntegral P (fun x => envSup H x ^ 2) = ⊤
  · by_cases hm0 : ∫⁻ t, ‖t‖ₑ ∂R = 0
    · have hz := ae_all_iff.2 (fun N => sourceNorm_zero_moment_ae P R Q H ξ hξm hξR hm0 N)
      have he : (fun ω => ⨆ N, multiplierJointStarSourceNorm P Q H ξ N ω) =ᵐ[canonLaw P] 0 := by
        filter_upwards [hz] with ω hω
        simp only [hω, iSup_const, Pi.zero_apply]
      rw [lintegral_congr_ae he]
      simp only [Pi.zero_apply, lintegral_zero]
      exact zero_le
    · rw [hL, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (mul_ne_zero (by norm_num) hm0), add_top]
      exact le_top
  · have hL2 := lt_top_iff_ne_top.2 hL
    have hz := ae_all_iff.2 (fun N =>
      multiplierJointStarSourceNorm_ae_eq P R Q H ξ hξm hξi hξR hL2 N)
    have he : (fun ω => ⨆ N, multiplierJointStarSourceNorm P Q H ξ N ω) =ᵐ[canonLaw P]
        (fun ω => ⨆ N, multiplierJointStarAvg P R H
          (fun i : Fin N => (ω : ℕ → X) i) / ENNReal.ofReal √N) := by
      filter_upwards [hz] with ω hω
      simp only [hω]
    rw [lintegral_congr_ae he]
    simp_rw [sourceNorm_expectation_eq P R Q H ξ hξm hξi hξR hL2]
    exact lintegral_iSup_multiplierJointStarAvg_le P R H hRi hR0

/-- Lemma 2.9.8 in the FULL book shape: original unrestricted class,
infinite canonical data product, and iid multipliers on ANY last space Z.
The joint star precedes multiplier integration. Original outerL2 may be
infinite; the m1=0 case is proved directly from a common coefficient-zero set. -/
theorem tsum_measure_multiplierJointStarSourceAvg_gt_le
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (R : Measure ℝ) [IsProbabilityMeasure R]
    (Q : Measure Z) [IsProbabilityMeasure Q] (H : Set (X → ℝ))
    (ξ : ℕ → Z → ℝ) (hξm : ∀ i, Measurable (ξ i)) (hξi : iIndepFun ξ Q)
    (hξR : ∀ i, Q.map (ξ i) = R)
    (hRi : Integrable (fun t : ℝ => t) R) (hR0 : ∫ t, t ∂R = 0)
    {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, (canonLaw P) {ω |
      6 * (∫⁻ z, multiplierJointStarSourceAvg P Q H ξ (2 ^ n) z ∂canonLaw P) +
        ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarSourceAvg P Q H ξ (2 ^ n) ω}) ≤
      2 ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 *
        outerLIntegral P (fun x => envSup H x ^ 2) / ENNReal.ofReal (t ^ 2) := by
  by_cases hL : outerLIntegral P (fun x => envSup H x ^ 2) = ⊤
  · by_cases hm0 : ∫⁻ s, ‖s‖ₑ ∂R = 0
    · have hz (N : ℕ) := sourceAvg_zero_moment_ae P R Q H ξ hξm hξR hm0 N
      have hE (N : ℕ) : (∫⁻ z, multiplierJointStarSourceAvg P Q H ξ N z ∂canonLaw P) = 0 := by
        rw [lintegral_congr_ae (hz N)]
        simp only [Pi.zero_apply, lintegral_zero]
      have hprob (n : ℕ) : (canonLaw P) {ω |
          6 * (∫⁻ z, multiplierJointStarSourceAvg P Q H ξ (2 ^ n) z ∂canonLaw P) +
            ENNReal.ofReal (t * √(2 ^ n)) <
              multiplierJointStarSourceAvg P Q H ξ (2 ^ n) ω} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hz (2 ^ n)] with ω hω
        simp only [hE, hω, Pi.zero_apply, mul_zero, zero_add,
          not_lt, zero_le]
      simp only [hprob, tsum_zero]
      exact zero_le
    · have hc : (2 : ℝ≥0∞) ^ 37 * (∫⁻ s, ‖s‖ₑ ∂R) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hm0)
      rw [hL, ENNReal.mul_top hc, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
      exact le_top
  · have hL2 := lt_top_iff_ne_top.2 hL
    have hE (N : ℕ) :
        (∫⁻ z, multiplierJointStarSourceAvg P Q H ξ N z ∂canonLaw P) =
          ∫⁻ x, multiplierJointStarAvg P R H x ∂Measure.pi (fun _ : Fin N => P) := by
      rw [lintegral_congr_ae
        (multiplierJointStarSourceAvg_ae_eq P R Q H ξ hξm hξi hξR hL2 N)]
      exact canonical_jointAvg_expectation P R H N
    have hprob (n : ℕ) : (canonLaw P) {ω |
        6 * (∫⁻ z, multiplierJointStarSourceAvg P Q H ξ (2 ^ n) z ∂canonLaw P) +
          ENNReal.ofReal (t * √(2 ^ n)) <
            multiplierJointStarSourceAvg P Q H ξ (2 ^ n) ω} =
        (Measure.pi fun _ : Fin (2 ^ n) => P) {x |
          6 * (∫⁻ z, multiplierJointStarAvg P R H z
            ∂Measure.pi (fun _ : Fin (2 ^ n) => P)) +
          ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarAvg P R H x} := by
      calc
        _ = (canonLaw P) {ω |
          6 * (∫⁻ z, multiplierJointStarAvg P R H z
            ∂Measure.pi (fun _ : Fin (2 ^ n) => P)) +
          ENNReal.ofReal (t * √(2 ^ n)) <
            multiplierJointStarAvg P R H (fun i : Fin (2 ^ n) => (ω : ℕ → X) i)} := by
          apply measure_congr
          filter_upwards [multiplierJointStarSourceAvg_ae_eq
            P R Q H ξ hξm hξi hξR hL2 (2 ^ n)] with ω hω
          simp only [hE, hω]
        _ = _ := by
          have hmp : MeasurePreserving (fun ω : ℕ → X => fun i : Fin (2 ^ n) => ω i)
              (canonLaw P) (Measure.pi fun _ : Fin (2 ^ n) => P) :=
            measurePreserving_fst.comp (measurePreserving_seqInitTail P (2 ^ n))
          exact hmp.measure_preimage (measurableSet_lt measurable_const
            (measurable_jointAvg_fin P R H (2 ^ n))).nullMeasurableSet
    calc
      _ = ∑' n : ℕ, (Measure.pi fun _ : Fin (2 ^ n) => P) {x |
          6 * (∫⁻ z, multiplierJointStarAvg P R H z
            ∂Measure.pi (fun _ : Fin (2 ^ n) => P)) +
          ENNReal.ofReal (t * √(2 ^ n)) < multiplierJointStarAvg P R H x} :=
        tsum_congr hprob
      _ ≤ _ := tsum_measure_multiplierJointStarAvg_gt_le P R H hRi hR0 ht

end EmpiricalProcess
