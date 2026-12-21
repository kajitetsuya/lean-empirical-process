/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.GlivenkoCantelli

/-!
# Uniform laws from endpoint laws

The bracketing argument in van der Vaart and Wellner (2023), Theorem 2.4.1,
p. 185, separates from the sampling law. Averages and centers only need to
preserve order on the chosen brackets. They can vary from row to row.
-/

namespace EmpiricalProcess
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {T : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private theorem bracket_gap {l u x a b y ε : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (ha : a ≤ y) (hb : y ≤ b) (hw : b - a ≤ ε) :
    |x - y| ≤ |l - a| + |u - b| + ε := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self (u - b), neg_abs_le (l - a),
    abs_nonneg (l - a), abs_nonneg (u - b)]

/-- Outer-probability triangular form of VW (2023), Theorem 2.4.1, p. 185.
At each tolerance a finite number of brackets suffices. Their endpoints
may move if each endpoint sequence obeys its own law of large numbers. -/
theorem uniformLaw_of_endpointLaws (μ : ∀ n, Measure (Ω n)) (A : ∀ n, Ω n → T → ℝ)
    (P : ℕ → T → ℝ) (F : ℕ → Set T)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ l u : ℕ → Fin k → T,
      (∀ᶠ n in atTop, ∀ f ∈ F n, ∃ j, P n (u n j) - P n (l n j) ≤ ε ∧
        P n (l n j) ≤ P n f ∧ P n f ≤ P n (u n j) ∧
        ∀ ω, A n ω (l n j) ≤ A n ω f ∧ A n ω f ≤ A n ω (u n j)) ∧
      ∀ j, Tendsto (fun n => μ n {ω | ε < |A n ω (l n j) - P n (l n j)|}) atTop (𝓝 0) ∧
        Tendsto (fun n => μ n {ω | ε < |A n ω (u n j) - P n (u n j)|}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => μ n {ω | ∃ f ∈ F n, δ < |A n ω f - P n f|}) atTop (𝓝 0) := by
  obtain ⟨k,l,u,hb,ht⟩ := hc (δ/3) (by positivity)
  let E (f : ℕ → Fin k → T) n j := {ω | δ/3 < |A n ω (f n j) - P n (f n j)|}
  have h : Tendsto (fun n => ∑ j, (μ n (E l n j) + μ n (E u n j))) atTop (𝓝 0) := by
    simpa [E] using tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ =>
      ((ht j).1.add (ht j).2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hb] with n hn
  refine le_trans (measure_mono (t := ⋃ j, E l n j ∪ E u n j) ?_)
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_union_le _ _))
  rintro ω ⟨f,hf,hf'⟩
  obtain ⟨j,hw,hl,hu,ha⟩ := hn f hf
  refine mem_iUnion.mpr ⟨j, ?_⟩
  by_contra he
  simp only [E, mem_union, mem_ofPred_eq, not_or, not_lt] at he
  linarith [bracket_gap (ha ω).1 (ha ω).2 hl hu hw, he.1, he.2]

/-- Almost sure version of VW (2023), Theorem 2.4.1, p. 185. It gives a measurable
majorant for arbitrary order-preserving sampling rules, including dependent data. -/
theorem ae_uniformLaw_of_endpointLaws {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (A : ℕ → W → T → ℝ) (P : ℕ → T → ℝ) (F : ℕ → Set T)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∃ l u : ℕ → Fin k → T,
      (∀ n, ∀ f ∈ F n, ∃ j, P n (u n j) - P n (l n j) ≤ ε ∧
        P n (l n j) ≤ P n f ∧ P n f ≤ P n (u n j) ∧
        ∀ ω, A n ω (l n j) ≤ A n ω f ∧ A n ω f ≤ A n ω (u n j)) ∧
      (∀ j n, Measurable (fun ω => A n ω (l n j)) ∧ Measurable (fun ω => A n ω (u n j))) ∧
      ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω (l n j) - P n (l n j)) atTop (𝓝 0) ∧
        Tendsto (fun n => A n ω (u n j) - P n (u n j)) atTop (𝓝 0)) :
    ∃ Δ : ℕ → W → ℝ≥0∞, (∀ n, Measurable (Δ n)) ∧
      (∀ n ω, (⨆ f ∈ F n, ENNReal.ofReal |A n ω f - P n f|) ≤ Δ n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Δ n ω) atTop (𝓝 0) := by
  let e (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have he : ∀ i, 0 < e i := fun i => by unfold e; positivity
  choose k l u hcov hm ht using fun i => hc (e i) (he i)
  let D (n i : ℕ) (ω : W) := ∑ j : Fin (k i),
    (|A n ω (l i n j) - P n (l i n j)| + |A n ω (u i n j) - P n (u i n j)|)
  have hDm : ∀ n i, Measurable (D n i) := fun n i =>
    Finset.measurable_sum _ fun j _ =>
      (continuous_abs.measurable.comp ((hm i j n).1.sub_const _)).add
        (continuous_abs.measurable.comp ((hm i j n).2.sub_const _))
  refine ⟨fun n ω => ⨅ i, ENNReal.ofReal (D n i ω + e i), fun n => ?_, fun n ω => ?_, ?_⟩
  · exact Measurable.iInf fun i => ((hDm n i).add_const _).ennreal_ofReal
  · refine iSup₂_le fun f hf => le_iInf fun i => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨j,hw,hl,hu,ha⟩ := hcov i n f hf
    refine (bracket_gap (ha ω).1 (ha ω).2 hl hu hw).trans ?_
    exact add_le_add (Finset.single_le_sum (f := fun j : Fin (k i) =>
      |A n ω (l i n j) - P n (l i n j)| + |A n ω (u i n j) - P n (u i n j)|)
      (fun _ _ => by positivity) (Finset.mem_univ j)) le_rfl
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (ht i))] with ω hω
    have hD : ∀ i, Tendsto (fun n => D n i ω) atTop (𝓝 0) := by
      intro i
      simpa [D] using tendsto_finsetSum (Finset.univ : Finset (Fin (k i))) fun j _ =>
        ((hω i j).1.abs).add ((hω i j).2.abs)
    refine ENNReal.tendsto_nhds_zero.2 fun c hc' => ?_
    obtain ⟨a,ha,ha',hac⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc'
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt (half_pos (ENNReal.ofReal_pos.mp ha'))
    filter_upwards [(tendsto_order.mp (hD i)).2 _ (he i)] with n hn
    have hi' : e i < a / 2 := hi
    exact (iInf_le _ i).trans ((ENNReal.ofReal_le_ofReal (by linarith : D n i ω + e i ≤ a)).trans
      hac.le)

end EmpiricalProcess
