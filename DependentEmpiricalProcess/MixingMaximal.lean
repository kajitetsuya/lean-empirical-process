/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.ChainingLevels

/-!
# A maximal inequality for stationary absolutely regular sequences

* `lintegral_iSup_add_sum_blocks_le`: blocks of length `q` separated by gaps of length `q` may be replaced by independent
  blocks, one at a time, starting from the last one.
* `lintegral_iSup_sum_range_le_blockSup`: a partial sum is split into the blocks with even numbers, the blocks with odd
  numbers, and a remainder.
* `exists_lintegral_iSup_sum_range_le`: **the maximal inequality** for a class with finite approximations at every level.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {T : Type*}
  {lag : ℕ → Measure 𝒳}

/-- Blocks of length `q`, at least `q` apart from each other and from time zero. -/
structure IsSeparated (q : ℕ) (w : ℕ → ℕ) : Prop where
  le_zero : q ≤ w 0
  add_le_succ : ∀ j, w j + 2 * q ≤ w (j + 1)

theorem IsSeparated.add_le {q : ℕ} {w : ℕ → ℕ} (hw : IsSeparated q w) {i j : ℕ} (hij : i < j) : w i + 2 * q ≤ w j := by
  induction j, hij using Nat.le_induction with
  | base => exact hw.add_le_succ i
  | succ j _ ih => have := hw.add_le_succ j; omega

theorem IsSeparated.le {q : ℕ} {w : ℕ → ℕ} (hw : IsSeparated q w) (j : ℕ) : q ≤ w j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hw.le_zero
  · have := hw.add_le hj; omega

theorem IsSeparated.index_lt {q m : ℕ} {w : ℕ → ℕ} (hw : IsSeparated q w) (j : Fin m) (i : Fin q) : w j + i < w m - q := by
  have h1 := hw.add_le j.2
  omega

section Blocks

variable [IsProbabilityMeasure μ] [Countable T]

/-- **Separated blocks and independent blocks.** -/
theorem lintegral_iSup_add_sum_blocks_le [StandardBorelSpace 𝒳] (hXm : ∀ i, Measurable (X i))
    (hcp : HasBlockCoupling μ X lag)
    {h : T → 𝒳 → ℝ} (hh : ∀ t, Measurable (h t)) {e : 𝒳 → ℝ} (he : Measurable e) (hhe : ∀ t x, |h t x| ≤ e x)
    (he0 : ∀ x, 0 ≤ e x) (c : T → ℝ) {q : ℕ} {w : ℕ → ℕ} (hw : IsSeparated q w) (m : ℕ) (g : T → ℝ) :
    ∫⁻ ω, ⨆ t, ‖g t + ∑ j : Fin m, ∑ i : Fin q, (h t (X (w j + i) ω) - c t)‖ₑ ∂μ ≤
      ∫⁻ y, ⨆ t, ‖g t + ∑ j : Fin m, ∑ i : Fin q, (h t (y j i) - c t)‖ₑ ∂Measure.pi (fun j : Fin m => μ.map (blockTuple X (w j) q)) +
        m * ∑ i : Fin q, ∫⁻ x, ENNReal.ofReal (e x) ∂lag (q + i) := by
  classical
  have : Nonempty 𝒳 := (nonempty_of_isProbabilityMeasure μ).map (X 0)
  have hpl : ∀ s r, IsProbabilityMeasure (μ.map (blockTuple X s r)) := isProbabilityMeasure_map_blockTuple hXm
  set cost := ∑ i : Fin q, ∫⁻ x, ENNReal.ofReal (e x) ∂lag (q + i) with hcost
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hpp := isProbabilityMeasure_map_pastTuple (μ := μ) hXm (w m - q)
    obtain ⟨γ, hγ, h1, h2, h3⟩ := hcp (w m - q) q q
    rw [Nat.sub_add_cancel (hw.le m)] at h1 h2
    let S : (Fin (w m - q) → 𝒳) → T → ℝ := fun x t => ∑ j : Fin m, ∑ i : Fin q, (h t (x ⟨_, hw.index_lt j i⟩) - c t)
    let V : (Fin q → 𝒳) → T → ℝ := fun v t => ∑ i, (h t (v i) - c t)
    have hS : ∀ t, Measurable fun x => S x t := fun t => Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      ((hh t).comp (measurable_pi_apply _)).sub measurable_const
    have hV : ∀ t, Measurable fun x => V x t := fun t => Finset.measurable_sum _ fun i _ =>
      ((hh t).comp (measurable_pi_apply _)).sub measurable_const
    let F : (Fin (w m - q) → 𝒳) × (Fin q → 𝒳) → ℝ≥0∞ := fun p => ⨆ t, ‖g t + V p.2 t + S p.1 t‖ₑ
    have hF : Measurable F := .iSup fun t =>
      ((((hV t).comp measurable_snd).const_add (g t)).add ((hS t).comp measurable_fst)).eNorm
    have hpair : Measurable fun ω => (pastTuple X (w m - q) ω, blockTuple X (w m) q ω) :=
      (measurable_pastTuple hXm _).prodMk (measurable_blockTuple hXm _ _)
    have hκ : Measurable fun p : ((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) => (p.1.1, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hv : ∀ i, Measurable fun p : ((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) => p.1.2 i := fun i =>
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hw : ∀ i, Measurable fun p : ((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) => p.2 i := fun i =>
      (measurable_pi_apply i).comp measurable_snd
    let A : Fin q → Set (((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳)) := fun i => {p | p.1.2 i ≠ p.2 i}
    have hA : ∀ i, MeasurableSet (A i) := fun i => (measurableSet_eq_fun (hv i) (hw i)).compl
    have hem : ∀ i, Measurable fun p : ((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳) =>
        ENNReal.ofReal (e (p.1.2 i)) + ENNReal.ofReal (e (p.2 i)) := fun i =>
      ((he.comp (hv i)).ennreal_ofReal).add ((he.comp (hw i)).ennreal_ofReal)
    have hpw : ∀ p : ((Fin (w m - q) → 𝒳) × (Fin q → 𝒳)) × (Fin q → 𝒳), F p.1 ≤
        ∑ i, (A i).indicator (fun p => ENNReal.ofReal (e (p.1.2 i)) + ENNReal.ofReal (e (p.2 i))) p + F (p.1.1, p.2) :=
      fun p => iSup_le fun t => by
        have h4 : g t + V p.1.2 t + S p.1.1 t = ∑ i, (h t (p.1.2 i) - h t (p.2 i)) + (g t + V p.2 t + S p.1.1 t) := by
          simp only [V, Finset.sum_sub_distrib]; ring
        rw [h4]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ (le_iSup (fun t => ‖g t + V p.2 t + S p.1.1 t‖ₑ) t))
        refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        by_cases hvw : p.1.2 i = p.2 i
        · rw [hvw, sub_self]; simp
        · rw [indicator_of_mem (show p ∈ A i from hvw), Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (he0 _) (he0 _)]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hhe _ _) (hhe _ _)))
    calc ∫⁻ ω, ⨆ t, ‖g t + ∑ j : Fin (m + 1), ∑ i : Fin q, (h t (X (w j + i) ω) - c t)‖ₑ ∂μ
        = ∫⁻ ω, F (pastTuple X (w m - q) ω, blockTuple X (w m) q ω) ∂μ := by
          refine lintegral_congr fun ω => iSup_congr fun t => ?_
          rw [Fin.sum_univ_castSucc, add_comm (∑ j : Fin m, _), ← add_assoc]
          rfl
      _ = ∫⁻ p, F p.1 ∂γ := by rw [← lintegral_map hF hpair, ← h1, lintegral_map hF measurable_fst]
      _ ≤ ∫⁻ p, (∑ i, (A i).indicator (fun p => ENNReal.ofReal (e (p.1.2 i)) + ENNReal.ofReal (e (p.2 i))) p +
            F (p.1.1, p.2)) ∂γ := lintegral_mono hpw
      _ ≤ cost + ∫⁻ p, F (p.1.1, p.2) ∂γ := by
          rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => (hem i).indicator (hA i)),
            lintegral_finsetSum _ fun i _ => (hem i).indicator (hA i)]
          refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
          rw [lintegral_indicator (hA i)]
          exact h3 i (fun x => ENNReal.ofReal (e x)) he.ennreal_ofReal
      _ = cost + ∫⁻ v, ∫⁻ ω, ⨆ t, ‖(g t + V v t) + ∑ j : Fin m, ∑ i : Fin q, (h t (X (w j + i) ω) - c t)‖ₑ ∂μ
            ∂μ.map (blockTuple X (w m) q) := by
          congr 1
          rw [← lintegral_map hF hκ, h2, lintegral_prod_symm _ hF.aemeasurable]
          refine lintegral_congr fun v => ?_
          rw [lintegral_map (show Measurable fun x => F (x, v) from hF.comp measurable_prodMk_right) (measurable_pastTuple hXm _)]
          rfl
      _ ≤ cost + ∫⁻ v, (∫⁻ y, ⨆ t, ‖(g t + V v t) + ∑ j : Fin m, ∑ i : Fin q, (h t (y j i) - c t)‖ₑ
            ∂Measure.pi (fun j : Fin m => μ.map (blockTuple X (w j) q)) + m * cost) ∂μ.map (blockTuple X (w m) q) := by
          gcongr with v; exact ih fun t => g t + V v t
      _ = ∫⁻ y, ⨆ t, ‖g t + ∑ j : Fin (m + 1), ∑ i : Fin q, (h t (y j i) - c t)‖ₑ
            ∂Measure.pi (fun j : Fin (m + 1) => μ.map (blockTuple X (w j) q)) + (m + 1 : ℕ) * cost := by
          let G : (Fin q → 𝒳) × (Fin m → Fin q → 𝒳) → ℝ≥0∞ := fun p =>
            ⨆ t, ‖(g t + V p.1 t) + ∑ j : Fin m, ∑ i : Fin q, (h t (p.2 j i) - c t)‖ₑ
          have hG : Measurable G := .iSup fun t => ((((hV t).comp measurable_fst).const_add (g t)).add
            ((measurable_blockSum (hh t) (c t)).comp measurable_snd)).eNorm
          have h5 := (measurePreserving_piFinSuccAbove (fun j : Fin (m + 1) => μ.map (blockTuple X (w j) q)) (Fin.last m)).lintegral_comp hG
          have h6 : ∫⁻ y, ⨆ t, ‖g t + ∑ j : Fin (m + 1), ∑ i : Fin q, (h t (y j i) - c t)‖ₑ
              ∂Measure.pi (fun j : Fin (m + 1) => μ.map (blockTuple X (w j) q)) =
              ∫⁻ p, G p ∂(μ.map (blockTuple X (w m) q)).prod (Measure.pi fun j : Fin m => μ.map (blockTuple X (w j) q)) := by
            simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last] at h5
            rw [← h5]
            refine lintegral_congr fun y => iSup_congr fun t => ?_
            rw [Fin.sum_univ_castSucc, add_comm (∑ j : Fin m, _), ← add_assoc]
            simp [MeasurableEquiv.piFinSuccAbove, V, Fin.insertNthEquiv, Fin.init]
          rw [h6, lintegral_prod _ hG.aemeasurable, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
            mul_one, Nat.cast_succ, add_mul, one_mul, add_left_comm, add_comm cost]

omit [IsProbabilityMeasure μ] [Countable T] in
theorem sum_range_two_mul_mul (a : ℕ → ℝ) (q m : ℕ) :
    ∑ i ∈ Finset.range (2 * q * m), a i =
      ∑ j : Fin m, ∑ i : Fin q, a (2 * q * j + i) + ∑ j : Fin m, ∑ i : Fin q, a (2 * q * j + q + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * q * (m + 1) = 2 * q * m + q + q := by ring
    rw [e, Finset.sum_range_add, Finset.sum_range_add, ih, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      ← Fin.sum_univ_eq_sum_range (fun i => a (2 * q * m + i)), ← Fin.sum_univ_eq_sum_range (fun i => a (2 * q * m + q + i))]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- **Partial sums and independent blocks.** -/
theorem lintegral_iSup_sum_range_le_blockSup [StandardBorelSpace 𝒳] (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    {h : T → 𝒳 → ℝ} (hh : ∀ t, Measurable (h t)) {e : 𝒳 → ℝ} (he : Measurable e) (hhe : ∀ t x, |h t x| ≤ e x)
    (he0 : ∀ x, 0 ≤ e x) (hei : Integrable e (μ.map (X 0))) {q : ℕ} (hq : 0 < q) (R : ℕ) :
    ∫⁻ ω, ⨆ t, ‖∑ i ∈ Finset.range R, (h t (X i ω) - ∫ x, h t x ∂μ.map (X 0))‖ₑ ∂μ ≤
      blockSup μ X q (fun j : Fin ((R - q) / (2 * q)) => 2 * q * j + q) h +
        blockSup μ X q (fun j : Fin ((R - q) / (2 * q)) => 2 * q * j + 2 * q) h +
        2 * (((R - q) / (2 * q) : ℕ) * ∑ i : Fin q, ∫⁻ x, ENNReal.ofReal (e x) ∂lag (q + i)) +
        ENNReal.ofReal (6 * q * ∫ x, e x ∂μ.map (X 0)) := by
  classical
  set c : T → ℝ := fun t => ∫ x, h t x ∂μ.map (X 0) with hc
  set m := (R - q) / (2 * q) with hm
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  set P := μ.map (X 0) with hPdef
  have hle : 2 * q * m ≤ R - q := Nat.mul_div_le _ _
  have hlt : R - q < 2 * q * m + 2 * q := by
    have := Nat.div_add_mod (R - q) (2 * q); have := Nat.mod_lt (R - q) (show 0 < 2 * q by omega)
    rw [← hm] at *; omega
  set S := Finset.range R \ Finset.Ico q (q + 2 * q * m) with hS
  have hsub : Finset.Ico q (q + 2 * q * m) ⊆ Finset.range R := fun i hi => by
    rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  have hcard : S.card ≤ 3 * q := by
    rw [hS, Finset.card_sdiff_of_subset hsub, Finset.card_range, Nat.card_Ico]; omega
  have hI0 : 0 ≤ ∫ x, e x ∂P := integral_nonneg he0
  have hcI : ∀ t, |c t| ≤ ∫ x, e x ∂P := fun t =>
    abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hei (.of_forall (hhe t)))
  have hterm : ∀ t i, Measurable fun ω => h t (X i ω) - c t := fun t i => ((hh t).comp (hXm i)).sub measurable_const
  -- blocks
  have hodd := lintegral_iSup_add_sum_blocks_le hXm hcp hh he hhe he0 c (q := q) (w := fun j => 2 * q * j + q)
    ⟨by simp, fun j => by rw [mul_add]; omega⟩ m fun _ => 0
  have heven := lintegral_iSup_add_sum_blocks_le hXm hcp hh he hhe he0 c (q := q) (w := fun j => 2 * q * j + 2 * q)
    ⟨by simp only [mul_zero, zero_add]; omega, fun j => by
      change 2 * q * j + 2 * q + 2 * q ≤ 2 * q * (j + 1) + 2 * q; rw [mul_add]; omega⟩ m fun _ => 0
  simp only [zero_add] at hodd heven
  -- the remainder
  have hrem : ∫⁻ ω, ⨆ t, ‖∑ i ∈ S, (h t (X i ω) - c t)‖ₑ ∂μ ≤ ENNReal.ofReal (6 * q * ∫ x, e x ∂P) := by
    have hem : ∀ i, Measurable fun ω => ENNReal.ofReal (e (X i ω)) := fun i => (he.comp (hXm i)).ennreal_ofReal
    calc ∫⁻ ω, ⨆ t, ‖∑ i ∈ S, (h t (X i ω) - c t)‖ₑ ∂μ
        ≤ ∫⁻ ω, ∑ i ∈ S, (ENNReal.ofReal (e (X i ω)) +
            ENNReal.ofReal (∫ x, e x ∂P)) ∂μ := lintegral_mono fun ω => iSup_le fun t =>
          (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (he0 _) hI0]
            exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hhe _ _) (hcI t))))
      _ = ∑ i ∈ S, 2 * ENNReal.ofReal (∫ x, e x ∂P) := by
          rw [lintegral_finsetSum _ fun i _ => show Measurable fun ω => ENNReal.ofReal (e (X i ω)) +
            ENNReal.ofReal (∫ x, e x ∂P) from (hem _).add measurable_const]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, two_mul (ENNReal.ofReal _)]
          congr 1
          rw [ofReal_integral_eq_lintegral_ofReal hei (.of_forall he0), ← hid i,
            lintegral_map he.ennreal_ofReal (hXm _)]
      _ ≤ (3 * q : ℕ) * (2 * ENNReal.ofReal (∫ x, e x ∂P)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
  have hBm : ∀ k, Measurable fun ω => ⨆ t, ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + k + i) ω) - c t)‖ₑ := fun k =>
    .iSup fun t => (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => hterm t _).eNorm
  calc ∫⁻ ω, ⨆ t, ‖∑ i ∈ Finset.range R, (h t (X i ω) - c t)‖ₑ ∂μ
      ≤ ∫⁻ ω, ((⨆ t, ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + q + i) ω) - c t)‖ₑ) +
          (⨆ t, ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + 2 * q + i) ω) - c t)‖ₑ) +
          ⨆ t, ‖∑ i ∈ S, (h t (X i ω) - c t)‖ₑ) ∂μ := by
        refine lintegral_mono fun ω => iSup_le fun t => ?_
        have h1 : ∑ i ∈ Finset.range R, (h t (X i ω) - c t) =
            ∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + q + i) ω) - c t) +
            ∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + 2 * q + i) ω) - c t) + ∑ i ∈ S, (h t (X i ω) - c t) := by
          have h2 := sum_range_two_mul_mul (fun i => h t (X (q + i) ω) - c t) q m
          rw [← Finset.sum_sdiff hsub, add_comm, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, h2]
          congr 2
          · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [show q + (2 * q * (j : ℕ) + i) = 2 * q * j + q + i by ring]
          · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [show q + (2 * q * (j : ℕ) + q + i) = 2 * q * j + 2 * q + i by ring]
        rw [h1]
        refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact le_iSup (fun t => ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + q + i) ω) - c t)‖ₑ) t
        · exact le_iSup (fun t => ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + 2 * q + i) ω) - c t)‖ₑ) t
        · exact le_iSup (fun t => ‖∑ i ∈ S, (h t (X i ω) - c t)‖ₑ) t
    _ ≤ (blockSup μ X q (fun j : Fin m => 2 * q * j + q) h + m * ∑ i : Fin q, ∫⁻ x, ENNReal.ofReal (e x) ∂lag (q + i)) +
          (blockSup μ X q (fun j : Fin m => 2 * q * j + 2 * q) h + m * ∑ i : Fin q, ∫⁻ x, ENNReal.ofReal (e x) ∂lag (q + i)) +
          ENNReal.ofReal (6 * q * ∫ x, e x ∂P) := by
        rw [lintegral_add_left (show Measurable fun ω => (⨆ t, ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + q + i) ω) - c t)‖ₑ) +
          (⨆ t, ‖∑ j : Fin m, ∑ i : Fin q, (h t (X (2 * q * j + 2 * q + i) ω) - c t)‖ₑ) from (hBm q).add (hBm (2 * q))),
          lintegral_add_left (hBm q)]
        exact add_le_add (add_le_add hodd heven) hrem
    _ = _ := by ring

/-- **The maximal inequality.** Let the functions `f t` have finite approximations at the levels `δ₀ / 2 ^ j`, in `L₁`
with respect to the measure `lagSum μ X lag` of the coupling, with entropy numbers `H j`. Then the expected supremum of
the centered sums of `f t` minus its first approximation, over `R` consecutive times, is of the order `√R ∑ j, √(δ₀ 2 ^
(-j) H j)`, plus a term that tends to zero relative to `√R`, since `q` is of the order `√R`. -/
theorem exists_lintegral_iSup_sum_range_le [StandardBorelSpace 𝒳] (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag)
    [IsFiniteMeasure (lagSum μ X lag)] {f : T → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) {E : 𝒳 → ℝ} (hE : Measurable E)
    (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {H : ℕ → ℝ} (hHm : Monotone H)
    (hsum : Summable fun j => √(δ₀ / 2 ^ j * H j)) (C : ChainingLevels (lagSum μ X lag) f E δ₀ H) {R : ℕ}
    (hR : H 0 ≤ R * δ₀) :
    ∃ q : ℕ, R * δ₀ ≤ 4 * (q : ℝ) ^ 2 * H 0 ∧
      ∫⁻ ω, ⨆ t, ‖∑ i ∈ Finset.range R, ((f t (X i ω) - C.center 0 (C.cell 0 t) (X i ω)) -
          ∫ x, (f t x - C.center 0 (C.cell 0 t) x) ∂μ.map (X 0))‖ₑ ∂μ ≤
        ENNReal.ofReal √R * (ENNReal.ofReal (206 * ∑' j, √(δ₀ / 2 ^ j * H j)) +
          ENNReal.ofReal (2 * √(H 0 / δ₀)) * ∑' k, ∫⁻ x, ENNReal.ofReal (E x) ∂lag (q + k)) := by
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hH1 : ∀ j, 1 ≤ H j := fun j => by
    have : (0 : ℝ) ≤ Real.log (2 * (C.N j : ℝ) ^ 2) := by exact_mod_cast Real.log_natCast_nonneg (2 * C.N j ^ 2)
    linarith [C.log_le j]
  have hH0 := hH1 0
  have hR0 : (0 : ℝ) < R := by
    by_contra h
    have : (R : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hR; linarith
  -- the block length
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, 4 ^ K * H 0 ≤ R * δ₀ ∧ R * δ₀ < 4 ^ (K + 1) * H 0 := by
    have h1 : 1 ≤ R * δ₀ / H 0 := by rwa [le_div_iff₀ (by linarith), one_mul]
    obtain ⟨K, hK, hK'⟩ := exists_nat_pow_near h1 (show (1 : ℝ) < 4 by norm_num)
    exact ⟨K, by rwa [le_div_iff₀ (by linarith)] at hK, by rwa [div_lt_iff₀ (by linarith)] at hK'⟩
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have h4 : (4 : ℝ) ^ K = 2 ^ K * 2 ^ K := by rw [← mul_pow]; norm_num
  refine ⟨2 ^ K, by push_cast; rw [pow_succ] at hK2; rw [sq, ← h4]; linarith, ?_⟩
  set S := ∑' j, √(δ₀ / 2 ^ j * H j) with hS
  set h : T → 𝒳 → ℝ := fun t x => f t x - C.center 0 (C.cell 0 t) x with hh
  have hhm : ∀ t, Measurable (h t) := fun t => (hf t).sub (C.measurable_center _ _)
  have hhE : ∀ t x, |h t x| ≤ E x := fun t x => (C.abs_sub_le 0 t x).trans ((C.isLevel 0).le_envelope t x)
  have hEi : Integrable E (μ.map (X 0)) := .of_bound hE.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hE0 _)]; exact hE1 x)
  have hEI : ∫ x, E x ∂μ.map (X 0) ≤ 1 := by
    have := integral_mono hEi (integrable_const 1) hE1
    simpa using this
  have hEI0 : 0 ≤ ∫ x, E x ∂μ.map (X 0) := integral_nonneg hE0
  -- numbers
  have hS1 : √(δ₀ * H 0) ≤ S := by
    have := hsum.le_tsum 0 fun _ _ => Real.sqrt_nonneg _
    simpa using this
  have hsR : 0 < √(R : ℝ) := Real.sqrt_pos.2 hR0
  have hsδ : 0 < √δ₀ := Real.sqrt_pos.2 hδ₀
  have hsH : 1 ≤ √(H 0) := Real.one_le_sqrt.2 hH0
  have hsRδ : √(R * δ₀) = √R * √δ₀ := Real.sqrt_mul hR0.le _
  have hsδH : √(δ₀ * H 0) = √δ₀ * √(H 0) := Real.sqrt_mul hδ₀.le _
  have hsq1 : √(R : ℝ) * √R = R := Real.mul_self_sqrt hR0.le
  have hsq2 : √δ₀ * √δ₀ = δ₀ := Real.mul_self_sqrt hδ₀.le
  have hsq3 : √(H 0) * √(H 0) = H 0 := Real.mul_self_sqrt (by linarith)
  have hq1 : 2 ^ K * √(H 0) ≤ √R * √δ₀ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, sq, sq, sq, sq, ← h4, hsq1, hsq2, hsq3]; exact hK1
  have hq2 : √R * √δ₀ ≤ 2 * 2 ^ K * √(H 0) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, sq (√(R : ℝ)), sq (√δ₀), sq (√(H 0)), hsq1, hsq2, hsq3, sq ((2 : ℝ) ^ K), ← h4]
    rw [pow_succ] at hK2; linarith
  set m := (R - 2 ^ K) / (2 * 2 ^ K) with hm
  have hmR : (m : ℝ) * (2 * 2 ^ K) ≤ R := by
    have := (Nat.div_mul_le_self (R - 2 ^ K) (2 * 2 ^ K)).trans (Nat.sub_le _ _)
    exact_mod_cast this
  -- independent blocks
  have hblock : ∀ w : Fin m → ℕ, blockSup μ X (2 ^ K) w h ≤ ENNReal.ofReal (100 * √R * S) := fun w => by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have : IsEmpty (Fin m) := by rw [h0]; infer_instance
      simp [blockSup]
    refine (blockSup_sub_center_le hXm hid hcp hf hE hE0 hE1 hδ₀ hHm hsum C h0 (R := R) (by
      have : (0 : ℝ) ≤ m * 2 ^ K := by positivity
      linarith) hK1 w).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : R * δ₀ / 2 ^ K ≤ 2 * √R * S := by
      rw [div_le_iff₀ h2K]
      calc R * δ₀ = (√R * √δ₀) * (√R * √δ₀) := by rw [mul_mul_mul_comm, hsq1, hsq2]
        _ ≤ (√R * √δ₀) * (2 * 2 ^ K * √(H 0)) := by gcongr
        _ = 2 * √R * √(δ₀ * H 0) * 2 ^ K := by rw [hsδH]; ring
        _ ≤ _ := by gcongr
    rw [← hS]; linarith
  have hcost : ∑ i : Fin (2 ^ K), ∫⁻ x, ENNReal.ofReal (E x) ∂lag (2 ^ K + i) ≤
      ∑' k, ∫⁻ x, ENNReal.ofReal (E x) ∂lag (2 ^ K + k) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫⁻ x, ENNReal.ofReal (E x) ∂lag (2 ^ K + i))]
    exact sum_le_tsum _
  have h2m : 2 * (m : ℝ≥0∞) ≤ ENNReal.ofReal √R * ENNReal.ofReal (2 * √(H 0 / δ₀)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul hsR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_div' _ hδ₀.le, mul_div_assoc', mul_div_assoc', le_div_iff₀ hsδ]
    refine le_of_mul_le_mul_right ?_ h2K
    calc 2 * m * √δ₀ * 2 ^ K = m * (2 * 2 ^ K) * √δ₀ := by ring
      _ ≤ R * √δ₀ := by gcongr
      _ = √R * (√R * √δ₀) := by rw [← mul_assoc, hsq1]
      _ ≤ √R * (2 * 2 ^ K * √(H 0)) := by gcongr
      _ = _ := by ring
  have hlast : 6 * ((2 ^ K : ℕ) : ℝ) * ∫ x, E x ∂μ.map (X 0) ≤ 6 * √R * S := by
    push_cast
    calc 6 * 2 ^ K * ∫ x, E x ∂μ.map (X 0) ≤ 6 * 2 ^ K * 1 := by gcongr
      _ ≤ 6 * (2 ^ K * √(H 0)) := by nlinarith
      _ ≤ 6 * (√R * √δ₀) := by gcongr
      _ ≤ 6 * (√R * √(δ₀ * H 0)) := by
          rw [hsδH]
          have : √δ₀ * 1 ≤ √δ₀ * √(H 0) := by gcongr
          rw [mul_one] at this; gcongr
      _ ≤ 6 * (√R * S) := by gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ S := (Real.sqrt_nonneg _).trans hS1
  refine (lintegral_iSup_sum_range_le_blockSup hXm hid hcp hhm hE hhE hE0 hEi (q := 2 ^ K) (by positivity) R).trans ?_
  calc _ ≤ 2 * ENNReal.ofReal (100 * √R * S) +
        ENNReal.ofReal √R * ENNReal.ofReal (2 * √(H 0 / δ₀)) * (∑' k, ∫⁻ x, ENNReal.ofReal (E x) ∂lag (2 ^ K + k)) +
        ENNReal.ofReal (6 * √R * S) := by
        rw [two_mul (ENNReal.ofReal (100 * √R * S))]
        refine add_le_add (add_le_add (add_le_add (hblock _) (hblock _)) ?_) (ENNReal.ofReal_le_ofReal hlast)
        rw [← mul_assoc]
        exact mul_le_mul' h2m hcost
    _ = _ := by
        have h6 : 2 * ENNReal.ofReal (100 * √R * S) + ENNReal.ofReal (6 * √R * S) =
            ENNReal.ofReal √R * ENNReal.ofReal (206 * S) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hsR.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
        rw [add_right_comm, h6, mul_add, mul_assoc]

end Blocks

end DependentEmpiricalProcess
