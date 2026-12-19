/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.MEstimators
import EmpiricalProcess.Literature.DoubleMLRates

/-!
# Outer stochastic orders with arbitrary deterministic scales

Extends the fixed-space notion of van der Vaart and Wellner (2023), Definition
1.9.1, p. 52 and §3.2, p. 397 to sequences of varying measured spaces. The zero scale requires an exact zero on good outcomes.
-/

namespace EmpiricalProcess
open MeasureTheory Filter Topology Set MEstimators
open scoped ENNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {X : ∀ n, Ω n → E} {Y : ∀ n, Ω n → F} {r s : ℕ → ℝ}

/-- Outer big O at a deterministic scale, including zero, extending boundedness
in VW (2023), §3.2, p. 397. -/
def IsOuterO (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in atTop, μ n {ω | K * |r n| < ‖X n ω‖} ≤ ENNReal.ofReal ε

private theorem join_good {W : Type*} {A B C : Set W} [MeasurableSpace W] {ν : Measure W}
    {ε : ℝ} (he : 0 < ε) (ha : ν A ≤ ENNReal.ofReal (ε / 2))
    (hb : ν B ≤ ENNReal.ofReal (ε / 2))
    (hc : ∀ x, x ∉ A → x ∉ B → x ∉ C) : ν C ≤ ENNReal.ofReal ε := by
  have h : C ⊆ A ∪ B := fun x hx => by
    by_contra hn
    exact hc x (fun h => hn (.inl h)) (fun h => hn (.inr h)) hx
  refine (measure_mono h).trans ((measure_union_le _ _).trans ((add_le_add ha hb).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Local comparison off an event of vanishing outer measure (VW 2023, p. 397). -/
theorem IsOuterO.of_domination (h : IsOuterO μ X r) {A : ∀ n, Set (Ω n)}
    (ha : Tendsto (fun n => μ n (A n)) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ n in atTop, ∀ ω ∉ A n, ‖Y n ω‖ ≤ c * ‖X n ω‖) :
    IsOuterO μ Y r := by
  intro ε he
  obtain ⟨K,hK,hx⟩ := h _ (half_pos he)
  refine ⟨c*K, mul_pos hc hK, ?_⟩
  filter_upwards [hl, hx, eventually_le_ofReal_of_tendsto ha (half_pos he)] with n hn h1 h2
  apply join_good he h1 h2
  intro ω hw hg
  exact not_lt.mpr ((hn ω hg).trans ((mul_le_mul_of_nonneg_left (not_lt.mp hw) hc.le).trans_eq
    (mul_assoc _ _ _).symm))

/-- Addition with dependent inputs at a common scale (VW 2023, p. 397). -/
theorem IsOuterO.add {Y : ∀ n, Ω n → E} (hx : IsOuterO μ X r) (hy : IsOuterO μ Y r) :
    IsOuterO μ (fun n ω => X n ω + Y n ω) r := by
  intro ε he
  obtain ⟨K,hK,h1⟩ := hx _ (half_pos he)
  obtain ⟨L,hL,h2⟩ := hy _ (half_pos he)
  refine ⟨K+L, add_pos hK hL, ?_⟩
  filter_upwards [h1,h2] with n hn hm
  refine join_good he hn hm ?_
  intro ω h g
  simp only [mem_ofPred_eq, not_lt] at h g ⊢
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add h g)

/-- Finite sums at a common scale, without independence (VW 2023, p. 397). -/
theorem IsOuterO.sum {ι : Type*} (t : Finset ι) (f : ι → ∀ n, Ω n → E)
    (h : ∀ i ∈ t, IsOuterO μ (f i) r) :
    IsOuterO μ (fun n ω => ∑ i ∈ t, f i n ω) r := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
    simp [not_lt.mpr (abs_nonneg (r n))]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Deterministic rescaling even at zeros (VW 2023, p. 397). -/
theorem IsOuterO.smul [NormedSpace ℝ E] (hx : IsOuterO μ X r) (a : ℕ → ℝ) :
    IsOuterO μ (fun n ω => a n • X n ω) (fun n => a n * r n) := by
  intro ε he
  obtain ⟨K,hK,h1⟩ := hx ε he
  refine ⟨K,hK,h1.mono fun n hn => (measure_mono ?_).trans hn⟩
  intro ω hw
  change K * |r n| < ‖X n ω‖
  refine lt_of_not_ge fun h => ?_
  change K * |a n * r n| < ‖a n • X n ω‖ at hw
  rw [abs_mul, mul_left_comm, norm_smul, Real.norm_eq_abs] at hw
  exact hw.not_ge (mul_le_mul_of_nonneg_left h (abs_nonneg _))

/-- Bilinear rate calculus in varying spaces (VW 2023, p. 397). -/
theorem IsOuterO.bilinear [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hx : IsOuterO μ X r) (hy : IsOuterO μ Y s) (B : E →L[ℝ] F →L[ℝ] G) :
    IsOuterO μ (fun n ω => B (X n ω) (Y n ω)) (fun n => r n * s n) := by
  intro ε he
  obtain ⟨K,hK,h1⟩ := hx _ (half_pos he)
  obtain ⟨L,hL,h2⟩ := hy _ (half_pos he)
  refine ⟨(‖B‖+1)*K*L, by positivity, ?_⟩
  filter_upwards [h1,h2] with n hn hm
  refine join_good he hn hm ?_
  intro ω h g
  simp only [mem_ofPred_eq, not_lt] at h g ⊢
  calc
    _ ≤ ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖+1) * (K * |r n|) * (L * |s n|) := by

      gcongr
      linarith
    _ = _ := by rw [abs_mul]; ring

/-- Outer O times outer o is outer o under a bounded bilinear map
(VW 2023, Definition 1.9.1, p. 52 and p. 397). -/
theorem IsOuterO.bilinear_littleO [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (hx : IsOuterO μ X r) (hy : LittleOOuterProb μ (fun n ω => ‖Y n ω‖) (fun n _ => |s n|))
    (B : E →L[ℝ] F →L[ℝ] G) :
    LittleOOuterProb μ (fun n ω => ‖B (X n ω) (Y n ω)‖) (fun n _ => |r n * s n|) := by
  intro η hη
  apply tendsto_of_forall_eventually_le
  intro ε he
  obtain ⟨K,hK,h1⟩ := hx _ (half_pos he)
  let c := η / ((‖B‖+1)*K)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [h1, eventually_le_ofReal_of_tendsto (hy c hc) (half_pos he)] with n hn hm
  refine join_good he hn hm ?_
  intro ω h g
  simp only [mem_ofPred_eq, not_lt] at h g ⊢

  rw [abs_norm] at g ⊢
  calc
    _ ≤ ‖B‖ * ‖X n ω‖ * ‖Y n ω‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖+1) * (K * |r n|) * (c * |s n|) := by gcongr; linarith
    _ = _ := by rw [abs_mul]; unfold c; field_simp

/-- Compatibility with the fixed-space stochastic order in Chernozhukov et al.
(2018), Theorem 3.1, p. C26, including rates that vanish on some rows. -/
theorem isOuterO_iff_doubleML {W : Type*} [MeasurableSpace W] {ν : Measure W}
    {U : ℕ → W → ℝ} (hr : ∀ᶠ n in atTop, 0 ≤ r n) :
    IsOuterO (Ω := fun _ => W) (fun _ => ν) U r ↔ DoubleML.IsBigOInProbability ν U r := by
  constructor
  · intro h ε he
    obtain ⟨a, -, ha, ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
    obtain ⟨K, -, hk⟩ := h a (ENNReal.ofReal_pos.mp ha)
    refine ⟨K, ?_⟩
    filter_upwards [hr,hk] with n hn hh
    simpa only [abs_of_nonneg hn, Real.norm_eq_abs] using hh.trans ha'.le
  · intro h ε he
    obtain ⟨K,hk⟩ := h _ (ENNReal.ofReal_pos.mpr he)
    refine ⟨|K| + 1, by positivity, ?_⟩
    filter_upwards [hr,hk] with n hn hh
    refine (measure_mono ?_).trans hh
    intro w hw
    change (|K| + 1) * |r n| < ‖U n w‖ at hw
    rw [abs_of_nonneg hn, Real.norm_eq_abs] at hw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) hn) hw

end EmpiricalProcess
