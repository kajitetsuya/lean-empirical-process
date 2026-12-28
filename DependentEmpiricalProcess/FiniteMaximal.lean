/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.CouplingSequence
import StrongMixing.FukNagaev
import Mathlib.Probability.Moments.Basic

/-!
# Maximal inequalities for finitely many sums

* `lintegral_iSup_enorm_le_of_mgf`: the expected maximum of finitely many variables with Laplace transforms of
  Bernstein type.
* `lintegral_iSup_sum_le_of_iIndepFun`: the expected maximum of finitely many sums of bounded independent variables.
* `lintegral_iSup_sum_le_of_absolutelyRegular`: the same for an absolutely regular sequence, through blocks of length
  `q`. If the variables are bounded by `a`, and sums over at most `q` consecutive times have second moments of at most
  `V` per term, the bound is of the order `√(n V L) + q a L + n a b`, with `L` the logarithm of the number of sums, and
  `b` the coefficient of absolute regularity at lag `q`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]

theorem lintegral_iSup_enorm_le_of_mgf_at [Nonempty ι] {Z : ι → Ω → ℝ} {t c : ℝ} (ht : 0 < t)
    (h1 : ∀ j, Integrable (fun ω => Real.exp (t * Z j ω)) μ) (h2 : ∀ j, Integrable (fun ω => Real.exp (-t * Z j ω)) μ)
    (h3 : ∀ j, mgf (Z j) μ t ≤ Real.exp c) (h4 : ∀ j, mgf (Z j) μ (-t) ≤ Real.exp c) :
    ∫⁻ ω, ⨆ j, ‖Z j ω‖ₑ ∂μ ≤ ENNReal.ofReal ((1 + Real.log (2 * Fintype.card ι) + c) / t) := by
  set N : ℝ := 2 * Fintype.card ι with hN
  have hNpos : 0 < N := by have : 0 < Fintype.card ι := Fintype.card_pos; positivity
  set s := Real.log N + c with hs
  set G : Ω → ℝ := fun ω => (s + ∑ j, (Real.exp (t * Z j ω) + Real.exp (-t * Z j ω)) * Real.exp (-s)) / t with hG
  have hpt : ∀ ω j, |Z j ω| ≤ G ω := fun ω j => by
    rw [hG, le_div_iff₀ ht]
    have h5 : |Z j ω| * t ≤ s + Real.exp (t * |Z j ω| - s) := by
      have := Real.add_one_le_exp (t * |Z j ω| - s); linarith
    have h6 : Real.exp (t * |Z j ω| - s) ≤ (Real.exp (t * Z j ω) + Real.exp (-t * Z j ω)) * Real.exp (-s) := by
      rw [sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rcases abs_cases (Z j ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.exp_pos (-t * Z j ω)]
      · have : t * -Z j ω = -t * Z j ω := by ring
        rw [this]; linarith [Real.exp_pos (t * Z j ω)]
    refine h5.trans (add_le_add le_rfl (h6.trans ?_))
    exact Finset.single_le_sum (f := fun j => (Real.exp (t * Z j ω) + Real.exp (-t * Z j ω)) * Real.exp (-s))
      (fun _ _ => by positivity) (Finset.mem_univ j)
  have hI : ∀ j, Integrable (fun ω => (Real.exp (t * Z j ω) + Real.exp (-t * Z j ω)) * Real.exp (-s)) μ := fun j =>
    ((h1 j).add (h2 j)).mul_const _
  have hGi : Integrable G μ := ((integrable_const s).add (integrable_finsetSum _ fun j _ => hI j)).div_const t
  have hG0 : ∀ ω, 0 ≤ G ω := fun ω => (abs_nonneg _).trans (hpt ω (Classical.arbitrary ι))
  have hEG : ∫ ω, G ω ∂μ ≤ (1 + Real.log N + c) / t := by
    rw [hG, integral_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [integral_add (integrable_const s) (integrable_finsetSum _ fun j _ => hI j),
      integral_finsetSum _ fun j _ => hI j]
    have h7 : ∀ j, ∫ ω, (Real.exp (t * Z j ω) + Real.exp (-t * Z j ω)) * Real.exp (-s) ∂μ ≤
        2 * Real.exp c * Real.exp (-s) := fun j => by
      rw [integral_mul_const, integral_add (h1 j) (h2 j)]
      have := h3 j
      have := h4 j
      rw [mgf] at *
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h8 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h7 j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h8
    have h9 : (Fintype.card ι : ℝ) * (2 * Real.exp c * Real.exp (-s)) = 1 := by
      rw [hs, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hNpos]
      have := (Real.exp_pos c).ne'
      field_simp
      rw [hN]; ring
    rw [h9] at h8
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  calc ∫⁻ ω, ⨆ j, ‖Z j ω‖ₑ ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ := lintegral_mono fun ω => iSup_le fun j => by
        rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hpt ω j)
    _ = ENNReal.ofReal (∫ ω, G ω ∂μ) := (ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hEG

/-- **Expected maximum of finitely many variables with Laplace transforms of Bernstein type.** -/
theorem lintegral_iSup_enorm_le_of_mgf [Nonempty ι] {Z : ι → Ω → ℝ} {A B L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hL : 1 + Real.log (2 * Fintype.card ι) ≤ L)
    (h1 : ∀ j t, Integrable (fun ω => Real.exp (t * Z j ω)) μ)
    (h2 : ∀ j t, |t| ≤ 1 / B → mgf (Z j) μ t ≤ Real.exp (t ^ 2 * A)) :
    ∫⁻ ω, ⨆ j, ‖Z j ω‖ₑ ∂μ ≤ ENNReal.ofReal (2 * √(A * L) + B * L) := by
  have hL0 : 0 < L := by
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Fintype.card ι by linarith)
    linarith
  set t := min √(L / A) (1 / B) with ht
  have ht0 : 0 < t := lt_min (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have htB : |t| ≤ 1 / B := by rw [abs_of_pos ht0]; exact min_le_right _ _
  refine (lintegral_iSup_enorm_le_of_mgf_at (c := t ^ 2 * A) ht0 (fun j => h1 j t) (fun j => h1 j (-t))
    (fun j => h2 j t htB) fun j => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have := h2 j (-t) (by rwa [abs_neg]); rwa [neg_sq] at this
  have e1 : (1 + Real.log (2 * Fintype.card ι) + t ^ 2 * A) / t ≤ L * (1 / t) + t * A := by
    rw [div_le_iff₀ ht0]
    have : (L * (1 / t) + t * A) * t = L + t ^ 2 * A := by field_simp
    linarith
  have e2 : 1 / t ≤ √(A / L) + B := by
    rcases min_choice √(L / A) (1 / B) with h | h <;> rw [ht, h]
    · rw [one_div, ← Real.sqrt_inv, inv_div]; linarith
    · rw [one_div_one_div]; linarith [Real.sqrt_nonneg (A / L)]
  have e3 : t * A ≤ √(A * L) := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le).trans (le_of_eq ?_)
    rw [Real.sqrt_div hL0.le, Real.sqrt_mul hA.le]
    have := Real.sqrt_pos.2 hA
    field_simp
    rw [Real.sq_sqrt hA.le]
  have e4 : L * √(A / L) = √(A * L) := by
    rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
    have := Real.sqrt_pos.2 hL0
    field_simp
    rw [Real.sq_sqrt hL0.le]
  have := mul_le_mul_of_nonneg_left e2 hL0.le
  rw [mul_add, e4] at this
  linarith

theorem mgf_le_of_bounded {Y : Ω → ℝ} (hY : AEMeasurable Y μ) {B : ℝ} (hYB : ∀ᵐ ω ∂μ, |Y ω| ≤ B)
    (hY0 : ∫ ω, Y ω ∂μ = 0) {t : ℝ} (ht : |t| * B ≤ 1) :
    mgf Y μ t ≤ Real.exp (t ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) := by
  have hYi : MemLp Y 2 μ := MemLp.of_bound hY.aestronglyMeasurable B (by simpa using hYB)
  have h1 : ∀ᵐ ω ∂μ, Real.exp (t * Y ω) ≤ 1 + t * Y ω + t ^ 2 * Y ω ^ 2 := by
    filter_upwards [hYB] with ω hω
    have h2 : |t * Y ω| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans ht
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h2)).2
    nlinarith
  have i1 : Integrable (fun ω => 1 + t * Y ω) μ := (integrable_const _).add ((hYi.integrable one_le_two).const_mul _)
  have i2 : Integrable (fun ω => t ^ 2 * Y ω ^ 2) μ := hYi.integrable_sq.const_mul _
  calc mgf Y μ t ≤ ∫ ω, (1 + t * Y ω + t ^ 2 * Y ω ^ 2) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le) (i1.add i2) h1
    _ = 1 + t ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
        rw [integral_add i1 i2, integral_add (integrable_const _) ((hYi.integrable one_le_two).const_mul _),
          integral_const_mul, integral_const_mul, hY0]
        simp
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

/-- **Expected maximum of finitely many sums of bounded independent variables.** -/
theorem lintegral_iSup_sum_le_of_iIndepFun [Nonempty ι] {κ : Type*} {Y : κ → Ω → ι → ℝ} (hind : iIndepFun Y μ)
    (hY : ∀ k, Measurable (Y k)) (s : Finset κ) {A B L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hL : 1 + Real.log (2 * Fintype.card ι) ≤ L) (hYB : ∀ k j, ∀ᵐ ω ∂μ, |Y k ω j| ≤ B)
    (hY0 : ∀ k j, ∫ ω, Y k ω j ∂μ = 0) (hYA : ∀ j, ∑ k ∈ s, ∫ ω, Y k ω j ^ 2 ∂μ ≤ A) :
    ∫⁻ ω, ⨆ j, ‖∑ k ∈ s, Y k ω j‖ₑ ∂μ ≤ ENNReal.ofReal (2 * √(A * L) + B * L) := by
  have hYm : ∀ k j, Measurable fun ω => Y k ω j := fun k j => (measurable_pi_apply j).comp (hY k)
  have hsum : ∀ j, (fun ω => ∑ k ∈ s, Y k ω j) = ∑ k ∈ s, fun ω => Y k ω j := fun j => by
    ext ω; simp
  refine lintegral_iSup_enorm_le_of_mgf hA hB hL (fun j t => ?_) fun j t ht => ?_
  · have hb : ∀ᵐ ω ∂μ, ∀ k ∈ s, |Y k ω j| ≤ B := (ae_ball_iff s.countable_toSet).2 fun k _ => hYB k j
    refine Integrable.of_bound (((Finset.measurable_fun_sum _ fun k _ => hYm k j).const_mul t).exp.aestronglyMeasurable)
      (Real.exp (|t| * (s.card * B))) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    exact (Finset.sum_le_sum hω).trans (by simp)
  · have hi : iIndepFun (fun k ω => Y k ω j) μ := hind.comp (fun _ y => y j) fun _ => measurable_pi_apply j
    rw [hsum, hi.mgf_sum (fun k => hYm k j)]
    have hB' : |t| * B ≤ 1 := by rwa [le_div_iff₀ hB] at ht
    calc ∏ k ∈ s, mgf (fun ω => Y k ω j) μ t ≤ ∏ k ∈ s, Real.exp (t ^ 2 * ∫ ω, Y k ω j ^ 2 ∂μ) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun k _ =>
            mgf_le_of_bounded (hYm k j).aemeasurable (hYB k j) (hY0 k j) hB'
      _ = Real.exp (t ^ 2 * ∑ k ∈ s, ∫ ω, Y k ω j ^ 2 ∂μ) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hYA j) (sq_nonneg t))

theorem absolutelyRegularLE_bot (m : MeasurableSpace Ω) : AbsolutelyRegularLE μ ⊥ m 0 := by
  intro E hE
  have h1 : MeasurableSet[MeasurableSpace.comap Prod.snd m] E := by
    have : (⊥ : MeasurableSpace Ω).prod m = MeasurableSpace.comap Prod.snd m := by
      rw [MeasurableSpace.prod, MeasurableSpace.comap_bot, bot_sup_eq]
    rwa [this] at hE
  obtain ⟨B, _, rfl⟩ := h1
  simp

section Mixing

variable {𝒢 ℱ : ℕ → MeasurableSpace Ω} {ξ : ℕ → Ω → ι → ℝ} {a b V L : ℝ} {q : ℕ}

/-- **Expected maximum of finitely many sums of an absolutely regular sequence**, for a multiple `K q` of the block
length. -/
theorem lintegral_iSup_sum_blocks_le [Nonempty ι] (h𝒢 : Monotone 𝒢) (h𝒢le : ∀ t, 𝒢 t ≤ mΩ) (hℱ : Antitone ℱ)
    (hξ𝒢 : ∀ i, Measurable[𝒢 i] (ξ i)) (hξℱ : ∀ i, Measurable[ℱ i] (ξ i)) (hq : 1 ≤ q) (hb : 0 ≤ b)
    (hmix : ∀ t, AbsolutelyRegularLE μ (𝒢 t) (ℱ (t + q)) b) (ha : 0 < a) (hξa : ∀ i ω j, |ξ i ω j| ≤ a)
    (hξ0 : ∀ i j, ∫ ω, ξ i ω j ∂μ = 0) (hV : 0 < V)
    (hξV : ∀ k j, ∫ ω, (∑ i ∈ Finset.Ico (k * q) ((k + 1) * q), ξ i ω j) ^ 2 ∂μ ≤ q * V)
    (hL : 1 + Real.log (2 * Fintype.card ι) ≤ L) {K : ℕ} (hK : 1 ≤ K) :
    ∫⁻ ω, ⨆ j, ‖∑ i ∈ Finset.range (K * q), ξ i ω j‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * (2 * √(K * q * V * L) + q * a * L) + 2 * (K * q) * a * b) := by
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hξ𝒢 i).mono (h𝒢le i) le_rfl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hL0 : 0 < L := by
    have h1 : (1 : ℝ) ≤ 2 * Fintype.card ι := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      linarith
    linarith [Real.log_nonneg h1]
  -- the blocks and their past
  let U : ℕ → Ω → (Fin q → ι → ℝ) := fun k ω r => ξ (k * q + r) ω
  have hU : ∀ k, Measurable (U k) := fun k => measurable_pi_iff.2 fun r => hξm _
  let 𝒮 : ℕ → MeasurableSpace Ω := fun j => if j = 0 then ⊥ else 𝒢 ((j - 1) * q)
  have h𝒮 : Monotone 𝒮 := fun i j hij => by
    by_cases hi : i = 0
    · simp [𝒮, hi]
    · have hj : j ≠ 0 := by omega
      simp only [𝒮, hi, hj, ite_false]
      exact h𝒢 (Nat.mul_le_mul_right _ (by omega))
  have h𝒮le : ∀ j, 𝒮 j ≤ mΩ := fun j => by
    by_cases hj : j = 0
    · simp [𝒮, hj]
    · simp only [𝒮, hj, ite_false]; exact h𝒢le _
  have hUℱ : ∀ k, Measurable[ℱ (k * q)] (U k) := fun k =>
    @measurable_pi_iff _ _ _ (ℱ (k * q)) _ _ |>.2 fun r => (hξℱ _).mono (hℱ (Nat.le_add_right _ _)) le_rfl
  obtain ⟨W, hWm, hWU, hWne, hWind⟩ := exists_coupling_sequence (μ := μ) (S := fun _ => Ω) (mS := 𝒮)
    (T := fun _ => id) (V := U) (b := fun _ => b) (m := 2) one_le_two (fun j => measurable_id'' (h𝒮le j)) hU
    (fun i j hij => by rw [MeasurableSpace.comap_id]; exact measurable_id'' (h𝒮 hij))
    (fun i j hij => by
      rw [MeasurableSpace.comap_id]
      have hj : j ≠ 0 := by omega
      refine @measurable_pi_iff _ _ _ (𝒮 j) _ _ |>.2 fun r => (hξ𝒢 _).mono ?_ le_rfl
      simp only [𝒮, hj, ite_false]
      refine h𝒢 ?_
      calc i * q + r ≤ (i + 1) * q := by rw [add_mul, one_mul]; exact Nat.add_le_add_left r.2.le _
        _ ≤ (j - 1) * q := Nat.mul_le_mul_right _ (by omega))
    (fun j => by
      rw [MeasurableSpace.comap_id]
      by_cases hj : j = 0
      · simp only [𝒮, hj, ite_true]
        exact (absolutelyRegularLE_bot _).mono le_rfl le_rfl hb
      · simp only [𝒮, hj, ite_false]
        refine (hmix ((j - 1) * q)).mono le_rfl ?_ le_rfl
        have : (j - 1) * q + q = j * q := by
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          simp [add_mul]
        rw [this]
        exact (hUℱ j).comap_le)
  set π : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume with hπ
  set P := μ.prod π with hP
  let g : (Fin q → ι → ℝ) → ι → ℝ := fun v j => ∑ r, v r j
  have hg : Measurable g := by fun_prop
  let Y : ℕ → Ω × (ℕ → unitInterval) → ι → ℝ := fun k p => g (W k p)
  have hYm : ∀ k, Measurable (Y k) := fun k => hg.comp (hWm k)
  have hgU : ∀ k ω j, g (U k ω) j = ∑ i ∈ Finset.Ico (k * q) ((k + 1) * q), ξ i ω j := fun k ω j => by
    have : (k + 1) * q - k * q = q := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [Finset.sum_Ico_eq_sum_range, this, Finset.sum_range]
  have hlaw : ∀ k, IdentDistrib (W k) (U k) P μ := fun k => ⟨(hWm k).aemeasurable, (hU k).aemeasurable, hWU k⟩
  have hWa : ∀ k, ∀ᵐ p ∂P, ∀ r j, |W k p r j| ≤ a := fun k => by
    have hS : MeasurableSet {v : Fin q → ι → ℝ | ∀ r j, |v r j| ≤ a} := by
      simp only [ofPred_forall]
      exact .iInter fun r => .iInter fun j => measurableSet_le (by fun_prop) measurable_const
    exact (hlaw k).symm.ae_mem_snd hS (.of_forall fun ω r j => hξa _ _ _)
  have hYB : ∀ k j, ∀ᵐ p ∂P, |Y k p j| ≤ q * a := fun k j => by
    filter_upwards [hWa k] with p hp
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => hp r j).trans ?_)
    simp
  have hY0 : ∀ k j, ∫ p, Y k p j ∂P = 0 := fun k j => by
    have h1 := ((hlaw k).comp (u := fun v => g v j) ((measurable_pi_apply j).comp hg)).integral_eq
    have h2 : ∫ ω, g (U k ω) j ∂μ = 0 := by
      simp only [g, U]
      have h3 : ∀ i, Integrable (fun ω => ξ i ω j) μ := fun i => Integrable.of_bound
        ((measurable_pi_apply j).comp (hξm i)).aestronglyMeasurable a (.of_forall fun ω => hξa _ _ _)
      rw [integral_finsetSum _ fun r _ => h3 _]
      simp [hξ0]
    exact h1.trans h2
  have hY2 : ∀ k j, ∫ p, Y k p j ^ 2 ∂P ≤ q * V := fun k j => by
    have h1 := ((hlaw k).comp (u := fun v => g v j ^ 2) (((measurable_pi_apply j).comp hg).pow_const 2)).integral_eq
    refine (le_of_eq h1).trans ?_
    simp only [Function.comp_def, hgU]
    exact hξV k j
  -- the sums over the even and the odd blocks
  have hsub : ∀ (φ : ℕ → ℕ), (∀ i, φ i + 2 ≤ φ (i + 1)) → ∀ M ≤ K,
      ∫⁻ p, ⨆ j, ‖∑ i ∈ Finset.range M, Y (φ i) p j‖ₑ ∂P ≤
        ENNReal.ofReal (2 * √(K * q * V * L) + q * a * L) := fun φ hφ M hM => by
    have hi : iIndepFun (fun i => Y (φ i)) P := (hWind φ hφ).comp (fun _ => g) fun _ => hg
    refine lintegral_iSup_sum_le_of_iIndepFun hi (fun i => hYm _) (Finset.range M) (by positivity) (by positivity) hL
      (fun i j => hYB _ j) (fun i j => hY0 _ j) fun j => ?_
    refine (Finset.sum_le_sum fun i _ => hY2 (φ i) j).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
  have hbad : ∀ k, MeasurableSet {p : Ω × (ℕ → unitInterval) | U k p.1 ≠ W k p} := fun k =>
    (measurableSet_eq_fun ((hU k).comp measurable_fst) (hWm k)).compl
  set D : Ω × (ℕ → unitInterval) → ℝ≥0∞ := fun p => ∑ k ∈ Finset.range K,
    ({p | U k p.1 ≠ W k p} : Set (Ω × (ℕ → unitInterval))).indicator (fun _ => ENNReal.ofReal (2 * q * a)) p with hD
  have hpt : ∀ᵐ p ∂P, ⨆ j, ‖∑ i ∈ Finset.range (K * q), ξ i p.1 j‖ₑ ≤
      (⨆ j, ‖∑ i ∈ Finset.range ((K + 1) / 2), Y (2 * i) p j‖ₑ) +
        (⨆ j, ‖∑ i ∈ Finset.range (K / 2), Y (2 * i + 1) p j‖ₑ) + D p := by
    filter_upwards [ae_all_iff.2 hWa] with p hp
    refine iSup_le fun j => ?_
    have h1 : ∑ i ∈ Finset.range (K * q), ξ i p.1 j = ∑ k ∈ Finset.range K, g (U k p.1) j := by
      rw [← StrongMixing.sum_blocks]; exact Finset.sum_congr rfl fun k _ => (hgU k p.1 j).symm
    have h2 : ∑ k ∈ Finset.range K, g (U k p.1) j = ∑ i ∈ Finset.range ((K + 1) / 2), Y (2 * i) p j +
        ∑ i ∈ Finset.range (K / 2), Y (2 * i + 1) p j + ∑ k ∈ Finset.range K, (g (U k p.1) j - Y k p j) := by
      rw [← StrongMixing.sum_range_eq_even_add_odd (fun k => Y k p j), Finset.sum_sub_distrib]; ring
    rw [h1, h2]
    refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact le_iSup (fun j => ‖∑ i ∈ Finset.range ((K + 1) / 2), Y (2 * i) p j‖ₑ) j
    · exact le_iSup (fun j => ‖∑ i ∈ Finset.range (K / 2), Y (2 * i + 1) p j‖ₑ) j
    · refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      by_cases hk : U k p.1 = W k p
      · simp [Y, hk]
      · rw [indicator_of_mem (by exact hk), ← ofReal_norm, Real.norm_eq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Y, g, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ =>
          (abs_sub _ _).trans (add_le_add (hξa _ _ _) (hp k r j))).trans (le_of_eq ?_))
        simp; ring
  have hDint : ∫⁻ p, D p ∂P ≤ ENNReal.ofReal (2 * (K * q) * a * b) := by
    rw [hD, lintegral_finsetSum _ fun k _ => measurable_const.indicator (hbad k)]
    refine (Finset.sum_le_sum fun k _ => ?_ : _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (2 * q * a) * ENNReal.ofReal b).trans
      (le_of_eq ?_)
    · rw [lintegral_indicator_const (hbad k)]
      exact mul_le_mul_right (hWne k) _
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
  have hmS : ∀ (φ : ℕ → ℕ) M, Measurable fun p => ⨆ j, ‖∑ i ∈ Finset.range M, Y (φ i) p j‖ₑ := fun φ M =>
    .iSup fun j => (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply j).comp (hYm _)).eNorm
  have hF : Measurable fun ω => ⨆ j, ‖∑ i ∈ Finset.range (K * q), ξ i ω j‖ₑ :=
    .iSup fun j => (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply j).comp (hξm _)).eNorm
  calc ∫⁻ ω, ⨆ j, ‖∑ i ∈ Finset.range (K * q), ξ i ω j‖ₑ ∂μ
      = ∫⁻ p, ⨆ j, ‖∑ i ∈ Finset.range (K * q), ξ i p.1 j‖ₑ ∂P :=
        (measurePreserving_fst.lintegral_comp hF).symm
    _ ≤ _ := lintegral_mono_ae hpt
    _ = ∫⁻ p, ⨆ j, ‖∑ i ∈ Finset.range ((K + 1) / 2), Y (2 * i) p j‖ₑ ∂P +
          ∫⁻ p, ⨆ j, ‖∑ i ∈ Finset.range (K / 2), Y (2 * i + 1) p j‖ₑ ∂P + ∫⁻ p, D p ∂P := by
        rw [lintegral_add_left (by exact (hmS (fun i => 2 * i) _).add (hmS (fun i => 2 * i + 1) _)),
          lintegral_add_left (by exact hmS (fun i => 2 * i) _)]
    _ ≤ _ := add_le_add (add_le_add (hsub (fun i => 2 * i) (fun i => by omega) _ (by omega))
          (hsub (fun i => 2 * i + 1) (fun i => by omega) _ (by omega))) hDint
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Expected maximum of finitely many sums of an absolutely regular sequence**. If the variables are centered and
bounded by `a`, if sums over intervals of length `m ≤ q` have second moments of at most `m V`, and if the coefficient of
absolute regularity at lag `q ≤ n` is at most `b`, then the expected maximum of the sums over `n` times is of the order
`√(n V L) + q a L + n a b`, with `L` the logarithm of the number of sums. -/
theorem lintegral_iSup_sum_le_of_absolutelyRegular [Nonempty ι] (h𝒢 : Monotone 𝒢) (h𝒢le : ∀ t, 𝒢 t ≤ mΩ)
    (hℱ : Antitone ℱ) (hξ𝒢 : ∀ i, Measurable[𝒢 i] (ξ i)) (hξℱ : ∀ i, Measurable[ℱ i] (ξ i)) (hq : 1 ≤ q) (hb : 0 ≤ b)
    (hmix : ∀ t, AbsolutelyRegularLE μ (𝒢 t) (ℱ (t + q)) b) (ha : 0 < a) (hξa : ∀ i ω j, |ξ i ω j| ≤ a)
    (hξ0 : ∀ i j, ∫ ω, ξ i ω j ∂μ = 0) (hV : 0 < V)
    (hξV : ∀ i m j, m ≤ q → ∫ ω, (∑ i ∈ Finset.Ico i (i + m), ξ i ω j) ^ 2 ∂μ ≤ m * V)
    (hL : 1 + Real.log (2 * Fintype.card ι) ≤ L) {n : ℕ} (hqn : q ≤ n) :
    ∫⁻ ω, ⨆ j, ‖∑ i ∈ Finset.range n, ξ i ω j‖ₑ ∂μ ≤
      ENNReal.ofReal (4 * √(2 * n * V * L) + 2 * q * a * L + 4 * n * a * b) := by
  have hL0 : 0 < L := by
    have h1 : (1 : ℝ) ≤ 2 * Fintype.card ι := by
      have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      linarith
    linarith [Real.log_nonneg h1]
  set K := n / q + 1 with hK
  have hKn : n ≤ K * q := by
    have := Nat.div_add_mod n q
    have h2 := Nat.mod_lt n (show 0 < q by omega)
    rw [hK, add_mul, one_mul, mul_comm]; omega
  have hKn' : (K : ℝ) * q ≤ 2 * n := by
    have h1 : K * q ≤ 2 * n := by
      rw [hK, add_mul, one_mul]
      have := Nat.div_mul_le_self n q
      omega
    exact_mod_cast h1
  let ζ : ℕ → Ω → ι → ℝ := fun i ω j => if i < n then ξ i ω j else 0
  have hζ : ∀ {m : MeasurableSpace Ω} i, Measurable[m] (ξ i) → Measurable[m] (ζ i) := fun {m} i h => by
    by_cases hi : i < n
    · simpa only [ζ, hi, ite_true] using h
    · simp only [ζ, hi, ite_false]; exact @measurable_const _ _ _ m _
  have hsum : ∀ ω j (s : Finset ℕ), ∑ i ∈ s, ζ i ω j = ∑ i ∈ s with i < n, ξ i ω j := fun ω j s =>
    (Finset.sum_filter _ _).symm
  have hmain := lintegral_iSup_sum_blocks_le (μ := μ) (ξ := ζ) (V := V) (K := K) h𝒢 h𝒢le hℱ (fun i => hζ i (hξ𝒢 i))
    (fun i => hζ i (hξℱ i)) hq hb hmix ha
    (fun i ω j => by by_cases hi : i < n <;> simp [ζ, hi, hξa, ha.le])
    (fun i j => by by_cases hi : i < n <;> simp [ζ, hi, hξ0]) hV
    (fun k j => by
      simp only [hsum]
      have h1 : (Finset.Ico (k * q) ((k + 1) * q)).filter (· < n) =
          Finset.Ico (k * q) (k * q + (min ((k + 1) * q) n - k * q)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have h2 : min ((k + 1) * q) n - k * q ≤ q := by rw [add_mul, one_mul]; omega
      rw [h1]
      exact (hξV _ _ j h2).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hV.le)) hL (Nat.le_add_left 1 _)
  have h3 : ∀ ω j, ∑ i ∈ Finset.range (K * q), ζ i ω j = ∑ i ∈ Finset.range n, ξ i ω j := fun ω j => by
    rw [hsum]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [h3] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have h4 : √(K * q * V * L) ≤ √(2 * n * V * L) := Real.sqrt_le_sqrt (by gcongr)
  have h5 : 2 * ((K : ℝ) * q) * a * b ≤ 2 * (2 * n) * a * b := by gcongr
  linarith

end Mixing

end DependentEmpiricalProcess
