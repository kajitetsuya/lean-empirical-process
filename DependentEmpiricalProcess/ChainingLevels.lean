/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.BlockChaining

/-!
# Chaining along the block length

* `ChainingLevels Q f E δ₀ H`: approximations of the functions `f t` by finitely many functions at each level `j`, with
  error at most `δ₀ / 2 ^ j` in `L₁(Q)`, and with `H j` an entropy number.
* `blockSup_sub_center_le`: the chaining bound. For blocks of length `q = 2 ^ K` with `4 ^ K H₀ ≤ R δ₀`, and at most `R`
  variables in total, the expected supremum of the sums of `f t` minus its first approximation is of the order
  `√R ∑ j, √(δ₀ 2 ^ (-j) H j)`, apart from a term at the first level.

The level used for blocks of length `2 ^ s` is the largest `j` with `4 ^ s H j ≤ R δ₀ / 2 ^ j`, so that shorter blocks go
with finer approximations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒳] {μ : Measure Ω} {X : ℕ → Ω → 𝒳} {T : Type*}
  {lag : ℕ → Measure 𝒳}

/-- Approximations of the functions `f t` by finitely many functions at each level. -/
structure ChainingLevels (Q : Measure 𝒳) (f : T → 𝒳 → ℝ) (E : 𝒳 → ℝ) (δ₀ : ℝ) (H : ℕ → ℝ) where
  /-- The number of functions at level `j`. -/
  N : ℕ → ℕ
  /-- The approximation of `f t` at level `j`. -/
  cell : ∀ j, T → Fin (N j)
  /-- The functions at level `j`. -/
  center : ∀ j, Fin (N j) → 𝒳 → ℝ
  /-- The bound on the error at level `j`. -/
  err : ℕ → T → 𝒳 → ℝ
  measurable_center : ∀ j u, Measurable (center j u)
  abs_sub_le : ∀ j t x, |f t x - center j (cell j t) x| ≤ err j t x
  isLevel : ∀ j, IsLevel Q E (err j) (δ₀ / 2 ^ j) (H j)
  log_le : ∀ j, 1 + Real.log (2 * (N j : ℝ) ^ 2) ≤ H j

/-! ### Two sums -/

theorem sum_inv_two_pow_le {S : Finset ℕ} {a : ℝ} (ha : 0 ≤ a) (hS : ∀ s ∈ S, ((2 : ℝ) ^ s)⁻¹ ≤ a) :
    ∑ s ∈ S, ((2 : ℝ) ^ s)⁻¹ ≤ 2 * a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using ha
  set s₀ := S.min' hne
  have h1 : ∀ m, ∑ s ∈ Finset.Ico s₀ (s₀ + m), ((2 : ℝ) ^ s)⁻¹ = 2 * ((2 : ℝ) ^ s₀)⁻¹ - 2 * ((2 : ℝ) ^ (s₀ + m))⁻¹ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, pow_succ]; field_simp; ring
  have h2 : S ⊆ Finset.Ico s₀ (s₀ + (S.max' hne + 1)) := fun s hs => by
    have := S.min'_le s hs; have := S.le_max' s hs
    simp only [Finset.mem_Ico]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity).trans ?_
  rw [h1]
  have h3 := hS s₀ (S.min'_mem hne)
  have h4 : (0 : ℝ) < ((2 : ℝ) ^ (s₀ + (S.max' hne + 1)))⁻¹ := by positivity
  linarith

/-- The sum over the block lengths is bounded by the entropy sum. -/
theorem sum_div_two_pow_le {δ₀ R : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) {H : ℕ → ℝ} (hH : ∀ j, 0 ≤ H j)
    (hsum : Summable fun j => √(δ₀ / 2 ^ j * H j)) {J : ℕ → ℕ} {K : ℕ}
    (hJ : ∀ s ≤ K, ∀ j, J s < j → R * (δ₀ / 2 ^ j) ≤ 4 ^ s * H j) :
    ∑ s ∈ Finset.range (K + 1), R * (δ₀ / 2 ^ J s) / 2 ^ s ≤ 2 * √R * ∑' j, √(δ₀ / 2 ^ j * H j) := by
  classical
  set w : ℕ → ℕ → ℝ := fun s j => if J s < j then R * (δ₀ / 2 ^ j) / 2 ^ s else 0 with hw
  have h1 : ∀ s, HasSum (w s) (R * (δ₀ / 2 ^ J s) / 2 ^ s) := fun s => by
    have h2 : HasSum (fun i : ℕ => R * (δ₀ / 2 ^ J s) / 2 ^ s * (1 / 2 / 2 ^ i)) (R * (δ₀ / 2 ^ J s) / 2 ^ s * 1) := by
      have := hasSum_geometric_two' (1 : ℝ)
      exact this.mul_left _
    rw [mul_one] at h2
    have h3 : Function.Injective fun i : ℕ => J s + 1 + i := add_right_injective _
    refine (h3.hasSum_iff fun j hj => ?_).1 (h2.congr_fun ?_)
    · have : ¬ J s < j := fun h => hj ⟨j - (J s + 1), by simp only; omega⟩
      simp [hw, this]
    · intro i
      have : J s < J s + 1 + i := by omega
      simp only [Function.comp, hw, this, ite_true, pow_add, pow_one]
      field_simp
  calc ∑ s ∈ Finset.range (K + 1), R * (δ₀ / 2 ^ J s) / 2 ^ s = ∑ s ∈ Finset.range (K + 1), ∑' j, w s j :=
        Finset.sum_congr rfl fun s _ => (h1 s).tsum_eq.symm
    _ = ∑' j, ∑ s ∈ Finset.range (K + 1), w s j := (Summable.tsum_finsetSum fun s _ => (h1 s).summable).symm
    _ ≤ ∑' j, 2 * √R * √(δ₀ / 2 ^ j * H j) := by
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_sum fun s _ => (h1 s).summable) (hsum.mul_left _)
        have hδ : 0 < δ₀ / 2 ^ j := by positivity
        rcases hR.eq_or_lt with rfl | hR
        · simp [hw]
        have h4 : ∑ s ∈ Finset.range (K + 1), w s j =
            R * (δ₀ / 2 ^ j) * ∑ s ∈ (Finset.range (K + 1)).filter (fun s => J s < j), ((2 : ℝ) ^ s)⁻¹ := by
          rw [Finset.mul_sum, Finset.sum_filter]; rfl
        rw [h4]
        have h5 : ∑ s ∈ (Finset.range (K + 1)).filter (fun s => J s < j), ((2 : ℝ) ^ s)⁻¹ ≤
            2 * √(H j / (R * (δ₀ / 2 ^ j))) := by
          refine sum_inv_two_pow_le (Real.sqrt_nonneg _) fun s hs => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hs
          refine Real.le_sqrt_of_sq_le ?_
          rw [le_div_iff₀ (by positivity), inv_pow, ← pow_mul, mul_comm s 2, pow_mul, inv_mul_le_iff₀ (by positivity)]
          norm_num
          exact hJ s (by omega) j hs.2
        refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ (hH j), Real.sqrt_mul hR.le]
        have h6 : √R * √R = R := Real.mul_self_sqrt hR.le
        have h7 : √(δ₀ / 2 ^ j) * √(δ₀ / 2 ^ j) = δ₀ / 2 ^ j := Real.mul_self_sqrt hδ.le
        have h8 : 0 < √R := Real.sqrt_pos.2 hR
        have h9 : 0 < √(δ₀ / 2 ^ j) := Real.sqrt_pos.2 hδ
        have h10 : R * (δ₀ / 2 ^ j) = (√R * √R) * (√(δ₀ / 2 ^ j) * √(δ₀ / 2 ^ j)) := by rw [h6, h7]
        nth_rewrite 1 [h10]
        generalize √(δ₀ / 2 ^ j) = a at h9 ⊢
        field_simp
    _ = _ := tsum_mul_left

/-- The choice of the levels. -/
theorem exists_level {δ₀ R : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) {H : ℕ → ℝ} (hH1 : ∀ j, 1 ≤ H j) (hHm : Monotone H) {K : ℕ}
    (hK : 4 ^ K * H 0 ≤ R * δ₀) :
    ∃ J : ℕ → ℕ, (∀ s ≤ K, 4 ^ s * H (J s) ≤ R * (δ₀ / 2 ^ J s)) ∧ (∀ s, J (s + 1) ≤ J s) ∧
      ∀ s ≤ K, ∀ j, J s < j → R * (δ₀ / 2 ^ j) ≤ 4 ^ s * H j := by
  classical
  have hex : ∀ s : ℕ, ∃ j, R * (δ₀ / 2 ^ j) < 4 ^ s * H j := fun s => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R * δ₀) (one_lt_two (α := ℝ))
    refine ⟨j, ?_⟩
    have h1 : R * (δ₀ / 2 ^ j) < 1 := by rw [mul_div_assoc', div_lt_one (by positivity)]; exact hj
    have h2 : (1 : ℝ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
    nlinarith [hH1 j]
  have hup : ∀ s i j, i ≤ j → R * (δ₀ / 2 ^ i) < 4 ^ s * H i → R * (δ₀ / 2 ^ j) < 4 ^ s * H j := fun s i j hij h => by
    have h1 : R * (δ₀ / 2 ^ j) ≤ R * (δ₀ / 2 ^ i) := by gcongr; norm_num
    have h2 : (4 : ℝ) ^ s * H i ≤ 4 ^ s * H j := by gcongr; exact hHm hij
    linarith
  refine ⟨fun s => Nat.find (hex s) - 1, fun s hs => ?_, fun s => ?_, fun s hs j hj => ?_⟩
  · have h0 : Nat.find (hex s) ≠ 0 := fun h => by
      have h1 := Nat.find_spec (hex s)
      rw [h, pow_zero, div_one] at h1
      have h2 : (4 : ℝ) ^ s * H 0 ≤ 4 ^ K * H 0 := by gcongr; linarith [hH1 0]; norm_num
      linarith
    exact not_lt.1 (Nat.find_min (hex s) (m := Nat.find (hex s) - 1) (by omega))
  · refine Nat.sub_le_sub_right (Nat.find_min' _ ?_) 1
    refine (Nat.find_spec (hex s)).trans_le ?_
    gcongr
    · linarith [hH1 (Nat.find (hex s))]
    · norm_num
    · omega
  · dsimp only at hj
    exact (hup s _ j (by omega) (Nat.find_spec (hex s))).le

section Chaining

variable [IsProbabilityMeasure μ] [StandardBorelSpace 𝒳] [Countable T] {f : T → 𝒳 → ℝ} {E : 𝒳 → ℝ} {δ₀ : ℝ} {H : ℕ → ℝ}

omit [StandardBorelSpace 𝒳] [Countable T] in
/-- The link between two levels. -/
theorem blockSup_link_le (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)]
    (hE1 : ∀ x, E x ≤ 1) (hδ₀ : 0 < δ₀) (hHm : Monotone H) (C : ChainingLevels (lagSum μ X lag) f E δ₀ H)
    {i j s n : ℕ} (hij : i ≤ j) (hn : 0 < n) {R : ℝ} (hnR : n * 2 ^ s ≤ R) (hR : 4 ^ s * H j ≤ R * (δ₀ / 2 ^ i))
    (u : Fin n → ℕ) : blockSup μ X (2 ^ s) u (fun t x => C.center j (C.cell j t) x - C.center i (C.cell i t) x) ≤
      ENNReal.ofReal (12 * (R * (δ₀ / 2 ^ i) / 2 ^ s)) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [blockSup]
  let U := {p : Fin (C.N j) × Fin (C.N i) // ∃ t, (C.cell j t, C.cell i t) = p}
  let c : T → U := fun t => ⟨(C.cell j t, C.cell i t), t, rfl⟩
  have : Nonempty U := hT.map c
  let g : U → 𝒳 → ℝ := fun u x => C.center j u.1.1 x - C.center i u.1.2 x
  have hg : ∀ u, Measurable (g u) := fun u => (C.measurable_center _ _).sub (C.measurable_center _ _)
  have hpt : ∀ t x, |C.center j (C.cell j t) x - C.center i (C.cell i t) x| ≤ C.err j t x + C.err i t x := fun t x => by
    have h1 := C.abs_sub_le j t x; have h2 := C.abs_sub_le i t x
    have h3 : C.center j (C.cell j t) x - C.center i (C.cell i t) x =
      -(f t x - C.center j (C.cell j t) x) + (f t x - C.center i (C.cell i t) x) := by ring
    rw [h3]; exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) h2)
  have hδ : δ₀ / 2 ^ j ≤ δ₀ / 2 ^ i := by gcongr; norm_num
  have hδi : 0 < δ₀ / 2 ^ i := by positivity
  have hei : ∀ j t, Integrable (C.err j t) (lagSum μ X lag) := fun j t =>
    .of_bound ((C.isLevel j).measurable t).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((C.isLevel j).nonneg _ _)]; exact ((C.isLevel j).le_envelope t x).trans (hE1 x))
  have hgM : ∀ u x, |g u x| ≤ 2 := by
    rintro ⟨_, t, rfl⟩ x
    refine (hpt t x).trans ?_
    linarith [(C.isLevel j).le_envelope t x, (C.isLevel i).le_envelope t x, hE1 x]
  have hgδ : ∀ u, ∫ x, |g u x| ∂lagSum μ X lag ≤ 2 * (δ₀ / 2 ^ i) := by
    rintro ⟨_, t, rfl⟩
    have h1 : ∫ x, |C.center j (C.cell j t) x - C.center i (C.cell i t) x| ∂lagSum μ X lag ≤
        ∫ x, (C.err j t x + C.err i t x) ∂lagSum μ X lag :=
      integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hei j t).add (hei i t)) (.of_forall (hpt t))
    rw [integral_add (hei j t) (hei i t)] at h1
    have h2 := (C.isLevel j).integral_le t; have h3 := (C.isLevel i).integral_le t
    exact h1.trans (by linarith)
  have hNj : (1 : ℝ) ≤ C.N j := by exact_mod_cast (C.cell j (Classical.arbitrary T)).pos
  have hNi : (1 : ℝ) ≤ C.N i := by exact_mod_cast (C.cell i (Classical.arbitrary T)).pos
  have hcard : 1 + Real.log (2 * Fintype.card U) ≤ H j := by
    have h1 : (Fintype.card U : ℝ) ≤ C.N j * C.N i := by
      have := Fintype.card_subtype_le fun p : Fin (C.N j) × Fin (C.N i) => ∃ t, (C.cell j t, C.cell i t) = p
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    rcases le_total (C.N i : ℝ) (C.N j) with h | h
    · refine le_trans ?_ (C.log_le j)
      gcongr
      nlinarith
    · refine le_trans ?_ ((C.log_le i).trans (hHm hij))
      gcongr
      nlinarith
  have hHj : 0 ≤ H j := by
    have : (0 : ℝ) ≤ Real.log (2 * (C.N j : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    linarith [C.log_le j]
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hnR' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hnR
  refine (blockSup_comp_le hXm hid hcp c hg two_pos hgM (by positivity) hgδ hcard (q := 2 ^ s) (by positivity) hn u).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set D := δ₀ / 2 ^ i
  have h4 : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
  have h5 : H j ≤ R * D / 2 ^ s / 2 ^ s := by rw [le_div_iff₀ h2s, le_div_iff₀ h2s]; rw [h4] at hR; linarith
  set u := R * D / 2 ^ s with hu
  have hu0 : 0 < u := by positivity
  push_cast
  have h6 : √(↑n * (2 ^ s * (4 * (2 * (2 * D)))) * H j) ≤ 4 * u := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ↑n * (2 ^ s * (4 * (2 * (2 * D)))) * H j = 16 * ((n * 2 ^ s) * D * H j) := by ring
      _ ≤ 16 * (R * D * (u / 2 ^ s)) := by gcongr
      _ = (4 * u) ^ 2 := by rw [hu]; field_simp; ring
  have h7 : 2 * (2 ^ s * 2) * H j ≤ 4 * u := by
    calc 2 * (2 ^ s * 2) * H j ≤ 2 * (2 ^ s * 2) * (u / 2 ^ s) := by gcongr
      _ = 4 * u := by field_simp; ring
  linarith

/-- **The chaining bound for independent blocks.** -/
theorem blockSup_sub_center_le (hXm : ∀ i, Measurable (X i)) (hid : ∀ i, μ.map (X i) = μ.map (X 0))
    (hcp : HasBlockCoupling μ X lag) [IsFiniteMeasure (lagSum μ X lag)]
    (hf : ∀ t, Measurable (f t)) (hE : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1) (hδ₀ : 0 < δ₀)
    (hHm : Monotone H) (hsum : Summable fun j => √(δ₀ / 2 ^ j * H j))
    (C : ChainingLevels (lagSum μ X lag) f E δ₀ H) {R : ℝ} {K n : ℕ} (hn : 0 < n) (hnR : n * 2 ^ K ≤ R)
    (hK : 4 ^ K * H 0 ≤ R * δ₀) (w : Fin n → ℕ) :
    blockSup μ X (2 ^ K) w (fun t x => f t x - C.center 0 (C.cell 0 t) x) ≤
      ENNReal.ofReal (76 * √R * ∑' j, √(δ₀ / 2 ^ j * H j) + 12 * (R * δ₀ / 2 ^ K)) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [blockSup]
  have hP : IsProbabilityMeasure (μ.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).2 inferInstance
  have hH1 : ∀ j, 1 ≤ H j := fun j => by
    have h1 : (1 : ℝ) ≤ C.N j := by exact_mod_cast (C.cell j (Classical.arbitrary T)).pos
    have : (0 : ℝ) ≤ Real.log (2 * (C.N j : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    linarith [C.log_le j]
  have hnR' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hnR
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_level hδ₀ hR0.le hH1 hHm hK
  have hem : ∀ j t, Measurable fun x => f t x - C.center j (C.cell j t) x := fun j t =>
    (hf t).sub (C.measurable_center _ _)
  have hfi : ∀ j t, Integrable (fun x => f t x - C.center j (C.cell j t) x) (μ.map (X 0)) := fun j t =>
    .of_bound (hem j t).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact (C.abs_sub_le j t x).trans (((C.isLevel j).le_envelope t x).trans (hE1 x)))
  have hsplit : ∀ (i j q : ℕ) {m : ℕ} (w : Fin m → ℕ), blockSup μ X q w (fun t x => f t x - C.center i (C.cell i t) x) ≤
      blockSup μ X q w (fun t x => f t x - C.center j (C.cell j t) x) +
        blockSup μ X q w (fun t x => C.center j (C.cell j t) x - C.center i (C.cell i t) x) := fun i j q m w => by
    refine blockSup_add_le (fun t x => by ring) (fun t => (C.measurable_center _ _).sub (C.measurable_center _ _)) (hfi j) ?_
    intro t
    refine ((hfi i t).sub (hfi j t)).congr (.of_forall fun x => ?_)
    simp
  set u : ℕ → ℝ := fun s => R * (δ₀ / 2 ^ J s) / 2 ^ s with hu
  have hu0 : ∀ s, 0 < u s := fun s => by positivity
  have h4 : ∀ s, (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := fun s => by rw [← mul_pow]; norm_num
  have hHu : ∀ s ≤ K, 2 ^ s * H (J s) ≤ u s := fun s hs => by
    rw [hu, le_div_iff₀ (by positivity)]
    have := hJ1 s hs; rw [h4] at this; linarith
  have key : ∀ s ≤ K, ∀ m : ℕ, 0 < m → m * 2 ^ s ≤ R → ∀ w : Fin m → ℕ, blockSup μ X (2 ^ s) w
      (fun t x => f t x - C.center (J s) (C.cell (J s) t) x) ≤ ENNReal.ofReal (38 * ∑ r ∈ Finset.range (s + 1), u r) := by
    intro s
    induction s with
    | zero =>
      intro _ m hm hmR w
      refine (blockSup_one_le hXm (fun t x => C.abs_sub_le (J 0) t x) hE hE0 hE1 (by positivity) (C.isLevel (J 0)) hid w).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hHu 0 (Nat.zero_le _)
      have h2 : m * (δ₀ / 2 ^ J 0) ≤ u 0 := by
        rw [hu]; simp only [pow_zero, div_one]; rw [pow_zero, mul_one] at hmR; gcongr
      simp only [pow_zero, one_mul] at h1
      rw [zero_add, Finset.sum_range_one]
      linarith [hu0 0]
    | succ s ih =>
      intro hs m hm hmR w
      have h2s : (0 : ℝ) < 2 ^ s := by positivity
      have hmR2 : ((m + m : ℕ) : ℝ) * 2 ^ s ≤ R := by push_cast; rw [pow_succ] at hmR; linarith
      have e : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
      rw [e]
      refine (blockSup_add_self_le hXm hcp (hem _) (fun t x => C.abs_sub_le (J (s + 1)) t x) hE hE0 hE1 (by positivity)
        (C.isLevel (J (s + 1))) (by positivity) w).trans ?_
      have hδ : δ₀ / 2 ^ J s ≤ δ₀ / 2 ^ J (s + 1) := by gcongr; norm_num; exact hJ2 s
      have h5 := blockSup_link_le hXm hid hcp hE1 hδ₀ hHm C (hJ2 s) (n := m + m) (by omega) hmR2
        ((hJ1 s (by omega)).trans (by gcongr)) (Fin.append w fun B => w B + 2 ^ s)
      refine (add_le_add le_rfl ((hsplit _ (J s) _ _).trans (add_le_add (ih (by omega) (m + m) (by omega) hmR2 _) h5))).trans ?_
      have h6 : R * (δ₀ / 2 ^ J (s + 1)) / 2 ^ s = 2 * u (s + 1) := by
        simp only [hu]; rw [pow_succ (2 : ℝ) s]; field_simp
      have h7 : m * (δ₀ / 2 ^ J (s + 1)) ≤ u (s + 1) := by
        simp only [hu]; rw [le_div_iff₀ (by positivity)]
        calc _ = (m * 2 ^ (s + 1)) * (δ₀ / 2 ^ J (s + 1)) := by ring
          _ ≤ _ := by gcongr
      have h8 := hHu (s + 1) hs
      have h9 : ((2 ^ s : ℕ) : ℝ) * H (J (s + 1)) ≤ u (s + 1) / 2 := by
        push_cast; rw [pow_succ] at h8; linarith
      have h10 : 0 ≤ ∑ r ∈ Finset.range (s + 1), u r := Finset.sum_nonneg fun r _ => (hu0 r).le
      have h11 := hH1 (J (s + 1))
      have h12 := hu0 (s + 1)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_range_succ _ (s + 1), h6]
      linarith
  have hS0 : 0 ≤ ∑' j, √(δ₀ / 2 ^ j * H j) := tsum_nonneg fun _ => Real.sqrt_nonneg _
  have h1 := key K le_rfl n hn hnR w
  have h2 := blockSup_link_le hXm hid hcp hE1 hδ₀ hHm C (Nat.zero_le (J K)) hn hnR ((hJ1 K le_rfl).trans (by
    gcongr; norm_num; exact Nat.zero_le _)) w
  have h3 := sum_div_two_pow_le hδ₀ hR0.le (fun j => zero_le_one.trans (hH1 j)) hsum hJ3
  refine (hsplit 0 (J K) _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [pow_zero, div_one] at h2 ⊢
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => (hu0 r).le)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ le_rfl)
  calc _ ≤ 38 * (2 * √R * ∑' j, √(δ₀ / 2 ^ j * H j)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

end Chaining

end DependentEmpiricalProcess
