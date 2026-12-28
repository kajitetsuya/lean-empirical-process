/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockSup
import DependentEmpiricalProcess.Chain
import DependentEmpiricalProcess.FiniteMaximal
import EmpiricalProcess.Donsker.GlivenkoCantelliMean
import MartingaleLimit.Ergodic.Birkhoff

/-!
# Glivenko–Cantelli classes along absolutely regular sequences

Every class of functions that is Glivenko–Cantelli for independent observations from `P` remains so along an absolutely
regular sequence with marginal distribution `P`. No rate of mixing is needed, the class is arbitrary, and no
measurability of suprema is assumed. Convergence is in outer mean, and also almost sure if the sequence is stationary
and ergodic. Nobel and Dembo proved such a transfer principle for stationary sequences and permissible classes.

The proof divides the sample into blocks of a fixed length sampled with a large gap, and couples each block with
independent observations. The almost sure version is a uniform ergodic theorem: it follows from convergence in outer mean
by sliding blocks and Birkhoff's theorem.
-/

open MeasureTheory ProbabilityTheory Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {P : Measure 𝒳}
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → 𝒳} {b : ℕ → ℝ} {F : Set (𝒳 → ℝ)} {H : 𝒳 → ℝ≥0∞}

/-- The integral of an envelope over an event, in terms of the probability of the event and of the tail. -/
theorem setLIntegral_comp_le_mul_add {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {Y : Ω' → 𝒳} (hY : Measurable Y)
    (hH : Measurable H) (K : ℝ≥0∞) {A : Set Ω'} (hA : MeasurableSet A) :
    ∫⁻ p in A, H (Y p) ∂ν ≤ K * ν A + ∫⁻ x in {x | K < H x}, H x ∂(ν.map Y) := by
  have hS : MeasurableSet {x | K < H x} := measurableSet_lt measurable_const hH
  rw [← lintegral_indicator hS, lintegral_map (hH.indicator hS) hY, ← setLIntegral_const, ← lintegral_indicator hA,
    ← lintegral_indicator hA, ← lintegral_add_left (measurable_const.indicator hA)]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ A
  · simp only [Set.indicator_of_mem hp]
    by_cases hK : K < H (Y p)
    · rw [Set.indicator_of_mem (show Y p ∈ {x | K < H x} from hK)]
      exact le_add_self
    · exact (not_lt.1 hK).trans le_self_add
  · simp [Set.indicator_of_notMem hp]

/-- **Coupling a sampled block.** The uniform deviation over `m` points of the sequence with gaps of at least `q` has a
measurable majorant whose mean is that of `m` independent observations plus the cost of the coupling. -/
theorem exists_majorant_empiricalSup_sampled [StandardBorelSpace 𝒳] [Nonempty 𝒳] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hP : ∀ i, μ.map (X i) = P)
    (hHm : Measurable H) (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x) {q : ℕ} {φ : ℕ → ℕ}
    (hφ : ∀ i, φ i + q ≤ φ (i + 1)) (m : ℕ) (K : ℝ≥0∞) :
    ∃ Δ : Ω → ℝ≥0∞, Measurable Δ ∧ (∀ ω, empiricalSup P F m (fun l => X (φ l) ω) ≤ Δ ω) ∧
      ∫⁻ ω, Δ ω ∂μ ≤ outerLIntegral (Measure.pi fun _ : Fin m => P) (empiricalSup P F m) +
        2 * (K * ENNReal.ofReal (b q) + ∫⁻ x in {x | K < H x}, H x ∂P) := by
  classical
  have hφm : Monotone φ := monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans (hφ i)
  let 𝒮 : ℕ → MeasurableSpace Ω := fun j => if j = 0 then ⊥ else 𝒢 (φ (j - 1))
  have h𝒮 : Monotone 𝒮 := fun i j hij => by
    by_cases hi : i = 0
    · simp [𝒮, hi]
    · have hj : j ≠ 0 := by omega
      simp only [𝒮, hi, hj, ite_false]
      exact hX.past_mono (hφm (by omega))
  have h𝒮le : ∀ j, 𝒮 j ≤ mΩ := fun j => by
    by_cases hj : j = 0
    · simp [𝒮, hj]
    · simp only [𝒮, hj, ite_false]; exact hX.past_le _
  obtain ⟨W, hWm, hWV, hWne, hWind⟩ := exists_coupling_sequence (μ := μ) (S := fun _ => Ω) (mS := 𝒮)
    (T := fun _ => id) (V := fun i => X (φ i)) (b := fun _ => b q) (m := 1) le_rfl
    (fun j => measurable_id'' (h𝒮le j)) (fun i => hX.measurable _)
    (fun i j hij => by rw [MeasurableSpace.comap_id]; exact measurable_id'' (h𝒮 hij))
    (fun i j hij => by
      rw [MeasurableSpace.comap_id]
      have hj : j ≠ 0 := by omega
      refine (hX.measurable_past _).mono ?_ le_rfl
      simp only [𝒮, hj, ite_false]
      exact hX.past_mono (hφm (by omega)))
    (fun j => by
      rw [MeasurableSpace.comap_id]
      by_cases hj : j = 0
      · simp only [𝒮, hj, ite_true]
        exact (absolutelyRegularLE_bot _).mono le_rfl le_rfl (hX.rate_nonneg q)
      · simp only [𝒮, hj, ite_false]
        refine (hX.mixing (φ (j - 1)) q).mono le_rfl ?_ le_rfl
        have h1 := hφ (j - 1)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] at h1
        exact (hX.measurable_future (φ j)).comap_le.trans (hX.future_anti h1))
  set π : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ => volume with hπ
  set Q := μ.prod π with hQ
  set S := empiricalSup P F m with hS
  set M := measurableCover (Measure.pi fun _ : Fin m => P) S with hM
  have hMm : Measurable M := measurable_measurableCover _ _
  have hVm : ∀ i, Measurable fun p : Ω × (ℕ → unitInterval) => X (φ i) p.1 := fun i =>
    (hX.measurable _).comp measurable_fst
  set A : ℕ → Set (Ω × (ℕ → unitInterval)) := fun i => {p | X (φ i) p.1 ≠ W i p} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => (measurableSet_eq_fun (hVm i) (hWm i)).compl
  set D : ℕ → Ω × (ℕ → unitInterval) → ℝ≥0∞ := fun i => (A i).indicator fun p => H (X (φ i) p.1) + H (W i p) with hD
  have hDm : ∀ i, Measurable (D i) := fun i =>
    ((hHm.comp (hVm i)).add (hHm.comp (hWm i))).indicator (hAm i)
  have hWv : Measurable fun p (l : Fin m) => W l p := measurable_pi_iff.2 fun l => hWm l
  set Γ : Ω × (ℕ → unitInterval) → ℝ≥0∞ := fun p => M (fun l => W l p) + ‖(m : ℝ)⁻¹‖ₑ * ∑ l : Fin m, D l p with hΓ
  have hDs : Measurable fun p => ∑ l : Fin m, D l p :=
    Finset.measurable_sum (f := fun (l : Fin m) p => D l p) _ fun l _ => hDm l
  have hΓm : Measurable Γ := (hMm.comp hWv).add (hDs.const_mul _)
  have hle : ∀ ω u, S (fun l => X (φ l) ω) ≤ Γ (ω, u) := fun ω u => by
    refine (empiricalSup_le_add hH _ fun l => W l (ω, u)).trans (add_le_add (le_measurableCover _ _ _) ?_)
    gcongr with l
    by_cases h : X (φ l) ω = W l (ω, u)
    · simp [h]
    · simp only [h, ite_false, hD]
      rw [Set.indicator_of_mem (show (ω, u) ∈ A l from h)]
  refine ⟨fun ω => ∫⁻ u, Γ (ω, u) ∂π, hΓm.lintegral_prod_right', fun ω => ?_, ?_⟩
  · calc S (fun l => X (φ l) ω) = ∫⁻ _, S (fun l => X (φ l) ω) ∂π := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun u => hle ω u
  rw [← lintegral_prod _ hΓm.aemeasurable, ← hQ]
  simp only [hΓ]
  rw [lintegral_add_left (f := fun p => M fun l => W l p) (hMm.comp hWv), lintegral_const_mul _ hDs,
    lintegral_finsetSum (f := fun (l : Fin m) p => D l p) _ fun l _ => hDm l]
  have hWP : ∀ i, Q.map (W i) = P := fun i => (hWV i).trans (hP _)
  have hVP : ∀ i, Q.map (fun p => X (φ i) p.1) = P := fun i => by
    have h1 := Measure.map_map (μ := Q) (hX.measurable (φ i)) measurable_fst
    rw [show Q.map Prod.fst = μ from by rw [← Measure.fst, hQ, Measure.fst_prod], hP] at h1
    exact h1.symm
  refine add_le_add ?_ ?_
  · have hind : iIndepFun (fun l : Fin m => W l) Q :=
      (hWind id fun i => le_rfl).precomp (g := fun l : Fin m => (l : ℕ)) Fin.val_injective
    have h1 : Q.map (fun p (l : Fin m) => W l p) = Measure.pi fun _ : Fin m => P := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun l : Fin m => W l) fun l => (hWm l).aemeasurable).1 hind]
      simp only [hWP]
    rw [outerLIntegral_eq_lintegral_measurableCover, ← h1, lintegral_map (by rw [h1]; exact hMm) hWv, h1]
  · set C := 2 * (K * ENNReal.ofReal (b q) + ∫⁻ x in {x | K < H x}, H x ∂P) with hC
    have hDl : ∀ i, ∫⁻ p, D i p ∂Q ≤ C := fun i => by
      simp only [hD]
      rw [lintegral_indicator (hAm i), lintegral_add_left (f := fun p : Ω × (ℕ → unitInterval) => H (X (φ i) p.1))
        (hHm.comp (hVm i)), hC, two_mul]
      have h1 := setLIntegral_comp_le_mul_add (ν := Q) (hVm i) hHm K (hAm i)
      have h2 := setLIntegral_comp_le_mul_add (ν := Q) (hWm i) hHm K (hAm i)
      rw [hVP] at h1
      rw [hWP] at h2
      exact add_le_add (h1.trans (by gcongr; exact hWne i)) (h2.trans (by gcongr; exact hWne i))
    calc ‖(m : ℝ)⁻¹‖ₑ * ∑ l : Fin m, ∫⁻ p, D l p ∂Q ≤ ‖(m : ℝ)⁻¹‖ₑ * ∑ _l : Fin m, C := by gcongr; exact hDl _
      _ = (‖(m : ℝ)⁻¹‖ₑ * ‖(m : ℝ)‖ₑ) * C := by simp [mul_assoc]
      _ ≤ 1 * C := by
          gcongr
          rw [← eNorm_mul]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp
          · rw [inv_mul_cancel₀ (by positivity)]; simp
      _ = C := one_mul _

/-- The tail integrals of an integrable function tend to zero. -/
theorem tendsto_setLIntegral_lt_zero (hHm : Measurable H) (hHi : ∫⁻ x, H x ∂P ≠ ⊤) :
    Tendsto (fun K : ℕ => ∫⁻ x in {x | (K : ℝ≥0∞) < H x}, H x ∂P) atTop (𝓝 0) := by
  refine tendsto_setLIntegral_zero hHi ?_
  have h1 : Tendsto (fun K : ℕ => (∫⁻ x, H x ∂P) / K) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_div (a := ∫⁻ x, H x ∂P) ENNReal.tendsto_nat_nhds_top (Or.inr hHi)
    rwa [ENNReal.div_top] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  exact (measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => hx.le)).trans
    (meas_ge_le_lintegral_div hHm.aemeasurable (by simpa using hK.ne') (ENNReal.natCast_ne_top K))

/-- A bound on the uniform deviation along an absolutely regular sequence, in terms of blocks of `m` independent
observations. -/
theorem outerLIntegral_empiricalSup_le [StandardBorelSpace 𝒳] [Nonempty 𝒳] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hP : ∀ i, μ.map (X i) = P)
    (hHm : Measurable H) (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x) {q m n : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hn : 0 < n) (K : ℝ≥0∞) :
    outerLIntegral μ (fun ω => empiricalSup P F n fun i => X i ω) ≤
      outerLIntegral (Measure.pi fun _ : Fin m => P) (empiricalSup P F m) +
        2 * (K * ENNReal.ofReal (b q) + ∫⁻ x in {x | K < H x}, H x ∂P) +
        ‖(n : ℝ)⁻¹‖ₑ * ((q * m : ℕ) * ∫⁻ x, H x ∂P) := by
  classical
  set C := outerLIntegral (Measure.pi fun _ : Fin m => P) (empiricalSup P F m) +
        2 * (K * ENNReal.ofReal (b q) + ∫⁻ x in {x | K < H x}, H x ∂P) with hC
  set N := n / (q * m) with hN
  have hqm : 0 < q * m := Nat.mul_pos hq hm
  have hNn : q * (m * N) ≤ n := by rw [← mul_assoc]; exact Nat.mul_div_le n _
  choose Δ hΔm hΔ hΔi using fun j s => exists_majorant_empiricalSup_sampled hX hP hHm hH (q := q)
    (φ := fun l => q * (m * j + l) + s) (fun l => by simp only [mul_add, mul_one]; omega) m K
  have hHX : ∀ i, Measurable fun ω => H (X i ω) := fun i => hHm.comp (hX.measurable i)
  have hm1 : Measurable fun ω => ∑ j ∈ Finset.range N, ∑ s ∈ Finset.range q, m * Δ j s ω :=
    Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ => (hΔm j s).const_mul _
  have hm2 : Measurable fun ω => ∑ i ∈ Finset.Ico (q * (m * N)) n, H (X i ω) :=
    Finset.measurable_sum _ fun i _ => hHX i
  refine (outerLIntegral_le_lintegral (U := fun ω => ‖(n : ℝ)⁻¹‖ₑ *
      (∑ j ∈ Finset.range N, ∑ s ∈ Finset.range q, m * Δ j s ω + ∑ i ∈ Finset.Ico (q * (m * N)) n, H (X i ω)))
    ((hm1.add hm2).const_mul _) fun ω => ?_).trans ?_
  · refine (empiricalSup_le_sum_sampled hH hNn fun i => X i ω).trans ?_
    gcongr with j _ s _
    exact hΔ j s ω
  refine (lintegral_const_mul _ (hm1.add hm2)).trans_le ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_left hm1, mul_add]
  refine add_le_add ?_ ?_
  · rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun s _ => (hΔm j s).const_mul _]
    have h1 : ∀ j ∈ Finset.range N, ∫⁻ ω, ∑ s ∈ Finset.range q, m * Δ j s ω ∂μ ≤ q * (m * C) := fun j _ => by
      rw [lintegral_finsetSum _ fun s _ => (hΔm j s).const_mul _]
      refine (Finset.sum_le_card_nsmul _ _ (m * C) fun s _ => ?_).trans_eq (by simp)
      rw [lintegral_const_mul _ (hΔm j s)]
      gcongr
      exact hΔi j s
    calc _ ≤ ‖(n : ℝ)⁻¹‖ₑ * (N * (q * (m * C))) := by
          gcongr
          exact (Finset.sum_le_card_nsmul _ _ _ h1).trans_eq (by simp)
      _ = ‖(n : ℝ)⁻¹‖ₑ * ((q * (m * N) : ℕ) : ℝ≥0∞) * C := by push_cast; ring
      _ ≤ ‖(n : ℝ)⁻¹‖ₑ * (n : ℝ≥0∞) * C := by gcongr
      _ = C := by
          rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.inv_mul_cancel (by simpa using hn.ne') (ENNReal.natCast_ne_top n), one_mul]
  · gcongr
    rw [lintegral_finsetSum _ fun i _ => hHX i]
    have h2 : ∀ i, ∫⁻ ω, H (X i ω) ∂μ = ∫⁻ x, H x ∂P := fun i => by
      rw [← hP i, lintegral_map hHm (hX.measurable i)]
    simp only [h2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    gcongr
    have h3 := Nat.div_add_mod n (q * m)
    have h4 := Nat.mod_lt n hqm
    rw [← hN, mul_assoc] at h3
    omega

/-- **Glivenko–Cantelli classes along absolutely regular sequences.** If the coefficients of absolute regularity tend to
zero, at any rate, and every observation has distribution `P`, then the uniform deviation over a `P`-Glivenko–Cantelli
class tends to zero in outer mean. -/
theorem tendsto_outerLIntegral_empiricalSup_of_isAbsolutelyRegular [StandardBorelSpace 𝒳] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure P] (hX : IsAbsolutelyRegular μ 𝒢 ℱ X b) (hb : Tendsto b atTop (𝓝 0))
    (hP : ∀ i, μ.map (X i) = P) (hF : IsGlivenkoCantelli P F) :
    Tendsto (fun n => outerLIntegral μ fun ω => empiricalSup P F n fun i => X i ω) atTop (𝓝 0) := by
  have : Nonempty 𝒳 := P.nonempty_of_neZero
  obtain ⟨H, hHm, hHi, hH⟩ := hF.exists_lintegral_envelope
  set L := limsup (fun n => outerLIntegral μ fun ω => empiricalSup P F n fun i => X i ω) atTop with hL
  suffices h : L ≤ 0 from tendsto_of_le_liminf_of_limsup_le zero_le h
  set E : ℕ → ℝ≥0∞ := fun m => outerLIntegral (Measure.pi fun _ : Fin m => P) (empiricalSup P F m) with hE
  set τ : ℕ → ℝ≥0∞ := fun K => ∫⁻ x in {x | (K : ℝ≥0∞) < H x}, H x ∂P with hτ
  -- the length of the sample, then the gap, the truncation, and the length of the blocks tend to infinity
  have h1 : ∀ m K q : ℕ, 0 < m → 0 < q → L ≤ E m + 2 * (K * ENNReal.ofReal (b q) + τ K) := fun m K q hm hq => by
    have h2 : Tendsto (fun n : ℕ => E m + 2 * (K * ENNReal.ofReal (b q) + τ K) +
        ‖(n : ℝ)⁻¹‖ₑ * ((q * m : ℕ) * ∫⁻ x, H x ∂P)) atTop (𝓝 (E m + 2 * (K * ENNReal.ofReal (b q) + τ K) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h3 : Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eNorm
      simpa using ENNReal.Tendsto.mul_const h3 (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q * m)) hHi))
    rw [add_zero] at h2
    rw [← h2.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact outerLIntegral_empiricalSup_le hX hP hHm hH hq hm hn K
  have h2 : ∀ m K : ℕ, 0 < m → L ≤ E m + 2 * τ K := fun m K hm => by
    have h3 : Tendsto (fun q : ℕ => E m + 2 * (K * ENNReal.ofReal (b q) + τ K)) atTop
        (𝓝 (E m + 2 * (K * ENNReal.ofReal 0 + τ K))) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hb)
        (Or.inr (ENNReal.natCast_ne_top K))).add tendsto_const_nhds) (Or.inr ENNReal.ofNat_ne_top))
    rw [ENNReal.ofReal_zero, mul_zero, zero_add] at h3
    exact ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun q hq => h1 m K q hm hq)
  have h3 : ∀ m : ℕ, 0 < m → L ≤ E m := fun m hm => by
    have h4 : Tendsto (fun K : ℕ => E m + 2 * τ K) atTop (𝓝 (E m + 2 * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (tendsto_setLIntegral_lt_zero hHm hHi)
        (Or.inr ENNReal.ofNat_ne_top))
    rw [mul_zero, add_zero] at h4
    exact ge_of_tendsto' h4 fun K => h2 m K hm
  exact ge_of_tendsto hF.tendsto_outerLIntegral_empiricalSup ((eventually_gt_atTop 0).mono h3)

/-! ### The uniform ergodic theorem -/

/-- Birkhoff's theorem for functions with values in `[0, ∞]`, with the negligibility of a single term. -/
theorem ae_tendsto_sum_iterate_of_ergodic [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ) {g : Ω → ℝ≥0∞}
    (hg : Measurable g) (hgi : ∫⁻ ω, g ω ∂μ ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ * ∑ j ∈ Finset.range n, g (T^[j] ω)) atTop (𝓝 (∫⁻ ω, g ω ∂μ)) ∧
      Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ * g (T^[n] ω)) atTop (𝓝 0) := by
  have hfin : ∀ᵐ ω ∂μ, ∀ j, g (T^[j] ω) ≠ ⊤ := ae_all_iff.2 fun j =>
    (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae ((ae_lt_top hg hgi).mono fun _ h => h.ne)
  have hi : Integrable (fun ω => (g ω).toReal) μ := integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgi
  filter_upwards [hfin, MartingaleLimit.ae_tendsto_birkhoffAverage_integral_of_ergodic hT hi] with ω h1 h2
  rw [integral_toReal hg.aemeasurable (ae_lt_top hg hgi)] at h2
  set a : ℕ → ℝ := fun n => birkhoffAverage ℝ T (fun ω => (g ω).toReal) n ω with ha
  have ha' : ∀ n : ℕ, a n = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (g (T^[j] ω)).toReal := fun n => by
    simp [ha, birkhoffAverage, birkhoffSum]
  constructor
  · have h3 := (ENNReal.continuous_ofReal.tendsto _).comp h2
    rw [ENNReal.ofReal_toReal hgi] at h3
    refine h3.congr fun n => ?_
    rw [Function.comp_apply, ha', ENNReal.ofReal_mul (by positivity), ← Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_toReal (h1 j)
  · have h3 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) * a (n + 1) - a n) atTop (𝓝 0) := by
      have h4 := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).mul
        (h2.comp (tendsto_add_atTop_nat 1))
      have h5 := h4.sub h2
      simpa using h5
    have h4 := (ENNReal.continuous_ofReal.tendsto _).comp h3
    rw [ENNReal.ofReal_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h5 : (1 + 1 / (n : ℝ)) * a (n + 1) - a n = (n : ℝ)⁻¹ * (g (T^[n] ω)).toReal := by
      rw [ha', ha', Finset.sum_range_succ]
      push_cast
      field_simp
      ring
    rw [Function.comp_apply, h5, ENNReal.ofReal_mul (by positivity), ← Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_toReal (h1 n)]

/-- **Uniform ergodic theorem.** Along a stationary ergodic sequence, if the uniform deviation over a class with an
integrable envelope tends to zero in outer mean, then it tends to zero almost surely, with measurable majorants. -/
theorem exists_majorant_ae_tendsto_of_ergodic_of_mean [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ)
    {Y : Ω → 𝒳} (hY : Measurable Y) (hHm : Measurable H) (hHi : ∫⁻ ω, H (Y ω) ∂μ ≠ ⊤)
    (hH : ∀ f ∈ F, ∀ x, ‖f x - ∫ y, f y ∂P‖ₑ ≤ H x)
    (hmean : Tendsto (fun n => outerLIntegral μ fun ω => empiricalSup P F n fun i => Y (T^[i] ω)) atTop (𝓝 0)) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧ (∀ n ω, (empiricalSup P F n fun i => Y (T^[i] ω)) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  set S : ℕ → Ω → ℝ≥0∞ := fun n ω => empiricalSup P F n fun i => Y (T^[i] ω) with hS
  set M : ℕ → Ω → ℝ≥0∞ := fun m => measurableCover μ (S m) with hM
  have hMm : ∀ m, Measurable (M m) := fun m => measurable_measurableCover _ _
  have hTm : ∀ j, Measurable T^[j] := fun j => hT.measurable.iterate j
  have hG : Measurable fun ω => H (Y ω) := hHm.comp hY
  set U : ℕ → ℕ → Ω → ℝ≥0∞ := fun m n ω => ‖(n : ℝ)⁻¹‖ₑ * (∑ j ∈ Finset.range n, M m (T^[j] ω) +
    (∑ j ∈ Finset.range m, H (Y (T^[n + j] ω)) + ∑ j ∈ Finset.range m, H (Y (T^[j] ω)))) with hU
  have hUm : ∀ m n, Measurable (U m n) := fun m n =>
    ((Finset.measurable_sum _ fun j _ => (hMm m).comp (hTm j)).add
      ((Finset.measurable_sum _ fun j _ => hG.comp (hTm (n + j))).add
        (Finset.measurable_sum _ fun j _ => hG.comp (hTm j)))).const_mul _
  have hSU : ∀ m n ω, 0 < m → S n ω ≤ U m n ω := fun m n ω hm => by
    refine (empiricalSup_le_sum_sliding hH hm n fun i => Y (T^[i] ω)).trans ?_
    simp only [hU]
    gcongr with j _
    have h1 : (empiricalSup P F m fun l => Y (T^[j + l] ω)) = S m (T^[j] ω) := by
      simp only [hS, ← Function.iterate_add_apply, add_comm]
    exact h1.trans_le (le_measurableCover μ (S m) _)
  refine ⟨fun n ω => ⨅ m : ℕ, U (m + 1) n ω, fun n => .iInf fun m => hUm _ n,
    fun n ω => le_iInf fun m => hSU _ n ω m.succ_pos, ?_⟩
  have h1 : ∀ᵐ ω ∂μ, ∀ m, ∫⁻ ω, M m ω ∂μ ≠ ⊤ →
      Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ * ∑ j ∈ Finset.range n, M m (T^[j] ω)) atTop (𝓝 (∫⁻ ω, M m ω ∂μ)) :=
    ae_all_iff.2 fun m => by
      by_cases h : ∫⁻ ω, M m ω ∂μ = ⊤
      · exact .of_forall fun _ h' => (h' h).elim
      · filter_upwards [ae_tendsto_sum_iterate_of_ergodic hT (hMm m) h] with ω hω _ using hω.1
  have h2 : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ * H (Y (T^[n + j] ω))) atTop (𝓝 0) :=
    ae_all_iff.2 fun j => by
      have h3 : ∫⁻ ω, H (Y (T^[j] ω)) ∂μ ≠ ⊤ := by
        rwa [(hT.toMeasurePreserving.iterate j).lintegral_comp hG]
      filter_upwards [ae_tendsto_sum_iterate_of_ergodic hT (hG.comp (hTm j)) h3] with ω hω
      refine hω.2.congr fun n => ?_
      rw [Function.comp_apply, ← Function.iterate_add_apply, add_comm]
  have h3 : ∀ᵐ ω ∂μ, ∀ j, H (Y (T^[j] ω)) ≠ ⊤ := ae_all_iff.2 fun j =>
    (hT.toMeasurePreserving.iterate j).quasiMeasurePreserving.ae ((ae_lt_top hG hHi).mono fun _ h => h.ne)
  filter_upwards [h1, h2, h3] with ω h1 h2 h3
  refine tendsto_of_le_liminf_of_limsup_le zero_le ?_
  have h0 : Tendsto (fun n : ℕ => ‖(n : ℝ)⁻¹‖ₑ) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eNorm
  have h4 : ∀ m, limsup (fun n => ⨅ m : ℕ, U (m + 1) n ω) atTop ≤ outerLIntegral μ (S (m + 1)) := fun m => by
    rw [outerLIntegral_eq_lintegral_measurableCover]
    by_cases h : ∫⁻ ω, M (m + 1) ω ∂μ = ⊤
    · exact le_top.trans_eq h.symm
    have h5 : Tendsto (fun n => U (m + 1) n ω) atTop (𝓝 (∫⁻ ω, M (m + 1) ω ∂μ + (0 + 0))) := by
      simp only [hU, mul_add]
      refine (h1 (m + 1) h).add (.add ?_ ?_)
      · simp only [Finset.mul_sum]
        simpa using tendsto_finsetSum (Finset.range (m + 1)) fun j _ => h2 j
      · simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.sum_ne_top.2 fun j _ => h3 j))
    rw [add_zero, add_zero] at h5
    rw [← h5.limsup_eq]
    exact limsup_le_limsup (.of_forall fun n => iInf_le _ m)
  exact ge_of_tendsto' (hmean.comp (tendsto_add_atTop_nat 1)) h4

/-- **Glivenko–Cantelli classes along stationary absolutely regular sequences, almost sure version.** -/
theorem exists_majorant_ae_tendsto_of_isAbsolutelyRegular_of_ergodic [StandardBorelSpace 𝒳] [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : Ergodic T μ) {Y : Ω → 𝒳} (hY : Measurable Y)
    (hX : IsAbsolutelyRegular μ 𝒢 ℱ (fun i ω => Y (T^[i] ω)) b) (hb : Tendsto b atTop (𝓝 0))
    [IsProbabilityMeasure (μ.map Y)] (hF : IsGlivenkoCantelli (μ.map Y) F) :
    ∃ Δ : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (empiricalSup (μ.map Y) F n fun i => Y (T^[i] ω)) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  obtain ⟨H, hHm, hHi, hH⟩ := hF.exists_lintegral_envelope
  have hP : ∀ i, μ.map (fun ω => Y (T^[i] ω)) = μ.map Y := fun i => by
    have h1 := Measure.map_map (μ := μ) hY (hT.measurable.iterate i)
    rw [(hT.toMeasurePreserving.iterate i).map_eq] at h1
    exact h1.symm
  have hmean := tendsto_outerLIntegral_empiricalSup_of_isAbsolutelyRegular hX hb hP hF
  rw [lintegral_map hHm hY] at hHi
  exact exists_majorant_ae_tendsto_of_ergodic_of_mean hT hY hHm hHi hH hmean

end DependentEmpiricalProcess
