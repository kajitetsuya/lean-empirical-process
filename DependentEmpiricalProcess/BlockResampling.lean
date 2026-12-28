/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.TimeSubsets
import EmpiricalProcess.Bootstrap.InProbability

/-!
# Oscillation of resampled blocks

A resample consists of `k` blocks of `ℓ` consecutive observations. The starting points are drawn independently and
uniformly from a finite family, and the blocks may overlap. The blocks are divided into layers of disjoint blocks, and the
number of blocks in the later layers decreases geometrically in mean. So the oscillation over the resample is controlled
by the oscillation along sets of times, without any coupling.

* `blockRank`: the number of earlier blocks of the resample that start in the same window.
* `exists_majorant_sum_blocks`: the oscillation over a fixed resample.
* `sum_two_pow_blockRank_le`: the average of `∑ j, 2 ^ rank j` over the resamples.
* `exists_majorant_average_blocks`: the average of the oscillation over the resamples.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

section Combinatorics

variable {k : ℕ}

/-- The number of earlier blocks that start in the same window `[c ℓ, (c + 1) ℓ)`. -/
def blockRank (ℓ : ℕ) (u : Fin k → ℕ) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => i < j ∧ u i / ℓ = u j / ℓ).card

theorem blockRank_lt (ℓ : ℕ) (u : Fin k → ℕ) (j : Fin k) : blockRank ℓ u j < k := by
  refine (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, Finset.mem_univ _, by simp⟩)).trans_le (by simp)

theorem blockRank_lt_blockRank {ℓ : ℕ} {u : Fin k → ℕ} {i j : Fin k} (hij : i < j) (h : u i / ℓ = u j / ℓ) :
    blockRank ℓ u i < blockRank ℓ u j := by
  refine Finset.card_lt_card ⟨fun a ha => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.1.trans hij, ha.2.trans h⟩
  · have h1 : i ∈ Finset.univ.filter fun a : Fin k => a < i ∧ u a / ℓ = u i / ℓ := hs (by simp [hij, h])
    simp at h1

theorem eq_of_blockRank_eq {ℓ : ℕ} {u : Fin k → ℕ} {i j : Fin k} (h : u i / ℓ = u j / ℓ)
    (hr : blockRank ℓ u i = blockRank ℓ u j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hr (blockRank_lt_blockRank hij h).ne
  · exact hij
  · exact absurd hr.symm (blockRank_lt_blockRank hij h.symm).ne

/-- The layer of a block: the parity of its window and its rank. -/
def blockLayer (ℓ : ℕ) (u : Fin k → ℕ) (j : Fin k) : Fin 2 × Fin k :=
  (⟨u j / ℓ % 2, Nat.mod_lt _ two_pos⟩, ⟨blockRank ℓ u j, blockRank_lt ℓ u j⟩)

/-- The blocks of one layer are disjoint. -/
theorem disjoint_block_of_blockLayer_eq {ℓ : ℕ} (hℓ : 0 < ℓ) {u : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j)
    (h : blockLayer ℓ u i = blockLayer ℓ u j) : Disjoint (Finset.Ico (u i) (u i + ℓ)) (Finset.Ico (u j) (u j + ℓ)) := by
  have h1 : u i / ℓ % 2 = u j / ℓ % 2 := congrArg (fun p => p.1.1) h
  have h2 : blockRank ℓ u i = blockRank ℓ u j := congrArg (fun p => p.2.1) h
  have h3 : u i / ℓ ≠ u j / ℓ := fun h' => hij (eq_of_blockRank_eq h' h2)
  have key : ∀ a c : ℕ, a / ℓ + 2 ≤ c / ℓ → a + ℓ ≤ c := fun a c hac => by
    have h4 := Nat.lt_div_mul_add (a := a) hℓ
    have h5 := Nat.div_mul_le_self c ℓ
    have h6 := Nat.mul_le_mul_right ℓ hac
    rw [add_mul] at h6; omega
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [Finset.mem_Ico] at ht1 ht2
  rcases (by omega : u i / ℓ + 2 ≤ u j / ℓ ∨ u j / ℓ + 2 ≤ u i / ℓ) with h4 | h4
  · have := key _ _ h4; omega
  · have := key _ _ h4; omega

/-- The sum of the square roots of the numbers of blocks in the layers. -/
theorem sum_sqrt_card_blockLayer_le (ℓ : ℕ) (u : Fin k → ℕ) :
    ∑ p, √((Finset.univ.filter fun j => blockLayer ℓ u j = p).card : ℝ) ≤ 8 * √(∑ j, (2 : ℝ) ^ blockRank ℓ u j) := by
  set R := ∑ j, (2 : ℝ) ^ blockRank ℓ u j with hR
  have h1 : ∀ p : Fin 2 × Fin k, √((Finset.univ.filter fun j => blockLayer ℓ u j = p).card : ℝ) ≤ √R * (√2)⁻¹ ^ (p.2 : ℕ) := fun p => by
    have h2 : ((Finset.univ.filter fun j => blockLayer ℓ u j = p).card : ℝ) * 2 ^ (p.2 : ℕ) ≤ R := by
      calc ((Finset.univ.filter fun j => blockLayer ℓ u j = p).card : ℝ) * 2 ^ (p.2 : ℕ)
          = ∑ j with blockLayer ℓ u j = p, (2 : ℝ) ^ blockRank ℓ u j := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← (Finset.mem_filter.1 hj).2]; rfl
        _ ≤ R := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have h3 : √((2 : ℝ) ^ (p.2 : ℕ)) = √2 ^ (p.2 : ℕ) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt zero_le_two]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← h3, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt h2
  have h4 : (√2)⁻¹ ≤ (3 / 4 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) zero_le_two]; norm_num
  have h5 : ∑ r : Fin k, (√2)⁻¹ ^ (r : ℕ) ≤ (4 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range fun r => (√2)⁻¹ ^ r]
    calc ∑ r ∈ Finset.range k, (√2)⁻¹ ^ r ≤ ∑ r ∈ Finset.range k, (3 / 4 : ℝ) ^ r := by gcongr
      _ ≤ ∑' r : ℕ, (3 / 4 : ℝ) ^ r := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          fun _ _ => by positivity
      _ = 4 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc ∑ p, √((Finset.univ.filter fun j => blockLayer ℓ u j = p).card : ℝ) ≤ ∑ p : Fin 2 × Fin k, √R * (√2)⁻¹ ^ (p.2 : ℕ) :=
        Finset.sum_le_sum fun p _ => h1 p
    _ = 2 * (√R * ∑ r : Fin k, (√2)⁻¹ ^ (r : ℕ)) := by
        rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
    _ ≤ 2 * (√R * 4) := by gcongr
    _ = _ := by ring

/-- **The average of `2 ^ rank`.** If every window contains a fraction of at most `p` of the starting points, the average
over all resamples is at most `2 (1 + p) ^ k`. -/
theorem sum_two_pow_blockRank_le {M : ℕ} (ℓ : ℕ) (s : Fin M → ℕ) {p : ℝ}
    (hp : ∀ c, ((Finset.univ.filter fun i => s i / ℓ = c).card : ℝ) ≤ p * M) (hp0 : 0 ≤ p) (j : Fin k) :
    ∑ I : Fin k → Fin M, (2 : ℝ) ^ blockRank ℓ (fun j => s (I j)) j ≤ 2 * ((M : ℝ) * (1 + p)) ^ k := by
  classical
  set w : Fin M → Fin M → ℝ := fun i i₀ => if s i / ℓ = s i₀ / ℓ then 2 else 1 with hw
  have hw1 : ∀ i i₀, 1 ≤ w i i₀ := fun i i₀ => by simp only [hw]; split_ifs <;> norm_num
  have h1 : ∀ I : Fin k → Fin M, (2 : ℝ) ^ blockRank ℓ (fun j => s (I j)) j ≤ ∏ i, w (I i) (I j) := fun I => by
    rw [blockRank, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num) fun i _ => ?_
    split_ifs with h
    · exact (ite_eq_left h.2).ge
    · exact hw1 _ _
  have h2 : ∀ i₀, ∑ i, w i i₀ ≤ M * (1 + p) := fun i₀ => by
    have : ∀ i, w i i₀ = 1 + if s i / ℓ = s i₀ / ℓ then 1 else 0 := fun i => by
      simp only [hw]; split_ifs <;> norm_num
    simp only [this, Finset.sum_add_distrib, Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith [hp (s i₀ / ℓ)]
  have hM1 : ∀ _ : Fin M, (1 : ℝ) ≤ M := fun i => by exact_mod_cast Fin.pos i
  have h3 : ∀ i₀ : Fin M, ∑ I : Fin k → Fin M, (if I j = i₀ then ∏ i, w (I i) i₀ else 0) ≤
      2 * ((M : ℝ) * (1 + p)) ^ (k - 1) := fun i₀ => by
    have h4 : ∀ I : Fin k → Fin M, (if I j = i₀ then ∏ i, w (I i) i₀ else 0) =
        ∏ i, if i = j then (if I i = i₀ then w (I i) i₀ else 0) else w (I i) i₀ := fun I => by
      split_ifs with h
      · refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with h5 h6
        · rfl
        · exact absurd (h5 ▸ h) h6
        · rfl
      · refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
        simp [h]
    calc ∑ I : Fin k → Fin M, (if I j = i₀ then ∏ i, w (I i) i₀ else 0)
        = ∏ i, ∑ a, (if i = j then (if a = i₀ then w a i₀ else 0) else w a i₀) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
          exact Finset.sum_congr rfl fun I _ => h4 I
      _ ≤ ∏ i, if i = j then 2 else (M : ℝ) * (1 + p) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => ?_) fun i _ => ?_
          · have := hw1 a i₀
            split_ifs <;> linarith
          · split_ifs with h
            · simp [hw]
            · exact h2 i₀
      _ = 2 * ((M : ℝ) * (1 + p)) ^ (k - 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
          congr 1
          rw [Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi), Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ j)]
          simp
  calc ∑ I : Fin k → Fin M, (2 : ℝ) ^ blockRank ℓ (fun j => s (I j)) j
      ≤ ∑ I : Fin k → Fin M, ∑ i₀, if I j = i₀ then ∏ i, w (I i) i₀ else 0 := by
        refine Finset.sum_le_sum fun I _ => (h1 I).trans (le_of_eq ?_)
        simp
    _ = ∑ i₀, ∑ I : Fin k → Fin M, if I j = i₀ then ∏ i, w (I i) i₀ else 0 := Finset.sum_comm
    _ ≤ ∑ _i₀ : Fin M, 2 * ((M : ℝ) * (1 + p)) ^ (k - 1) := Finset.sum_le_sum fun i₀ _ => h3 i₀
    _ = M * (2 * ((M : ℝ) * (1 + p)) ^ (k - 1)) := by simp
    _ ≤ (M * (1 + p)) * (2 * ((M : ℝ) * (1 + p)) ^ (k - 1)) := by
        gcongr
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    _ = 2 * ((M : ℝ) * (1 + p)) ^ k := by
        have hk : k = k - 1 + 1 := by have := j.pos; omega
        conv_rhs => rw [hk, pow_succ]
        ring

end Combinatorics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {𝒳 : Type*} {X : ℕ → Ω → 𝒳}
  {𝓕 : Set (𝒳 → ℝ)} {m : ℕ} {cell : 𝓕 → Fin m} {n₀ ℓ : ℕ} {η : ℝ}

/-- **The oscillation over a fixed resample.** The blocks start at `u j` and may overlap. -/
theorem exists_majorant_sum_blocks (hη : 0 ≤ η) (hcell : ∀ A : Finset ℕ, n₀ ≤ A.card → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
      (∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √A.card)) (hℓ : 0 < ℓ) (hℓn : n₀ ≤ ℓ) {k : ℕ} (u : Fin k → ℕ) :
    ∃ Φ : Ω → ℝ≥0∞, Measurable Φ ∧ (∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ j, ∑ i ∈ Finset.Ico (u j) (u j + ℓ),
          ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Φ ω) ∧
      ∫⁻ ω, Φ ω ∂μ ≤ ENNReal.ofReal (8 * η * √ℓ * √(∑ j, (2 : ℝ) ^ blockRank ℓ u j)) := by
  classical
  -- the times of a layer
  set J : Fin 2 × Fin k → Finset (Fin k) := fun p => Finset.univ.filter fun j => blockLayer ℓ u j = p with hJ
  set A : Fin 2 × Fin k → Finset ℕ := fun p => (J p).biUnion fun j => Finset.Ico (u j) (u j + ℓ) with hA
  have hdisj : ∀ p, ((J p : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun j => Finset.Ico (u j) (u j + ℓ) :=
    fun p i hi j hj hij => disjoint_block_of_blockLayer_eq hℓ hij
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have hcard : ∀ p, (A p).card = (J p).card * ℓ := fun p => by
    rw [hA, Finset.card_biUnion (hdisj p)]; simp
  have hex : ∀ p, ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧ (∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ i ∈ A p, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √(A p).card) := fun p => by
    rcases Nat.eq_zero_or_pos (J p).card with h | h
    · have hA0 : A p = ∅ := by rw [hA]; simp [Finset.card_eq_zero.1 h]
      exact ⟨fun _ => 0, measurable_const, fun f g _ ω => by simp [hA0], by simp⟩
    · refine hcell _ (hℓn.trans ?_)
      rw [hcard]; exact Nat.le_mul_of_pos_left _ h
  choose Ψ hΨm hΨ hΨi using hex
  refine ⟨fun ω => ∑ p, Ψ p ω, Finset.measurable_fun_sum _ fun p _ => hΨm p, fun f g hfg ω => ?_, ?_⟩
  · have h1 : ∑ j, ∑ i ∈ Finset.Ico (u j) (u j + ℓ), ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ) =
        ∑ p, ∑ i ∈ A p, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ) := by
      rw [← Finset.sum_fiberwise Finset.univ (blockLayer ℓ u)]
      exact Finset.sum_congr rfl fun p _ => (Finset.sum_biUnion (hdisj p)).symm
    rw [h1]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact Finset.sum_le_sum fun p _ => hΨ p f g hfg ω
  · rw [lintegral_finsetSum _ fun p _ => hΨm p]
    refine (Finset.sum_le_sum fun p _ => hΨi p).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ∀ p, η * √((A p).card : ℝ) = η * √ℓ * √((J p).card : ℝ) := fun p => by
      rw [hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    simp only [h2]
    rw [← Finset.mul_sum]
    calc η * √ℓ * ∑ p, √((J p).card : ℝ) ≤ η * √ℓ * (8 * √(∑ j, (2 : ℝ) ^ blockRank ℓ u j)) := by
          gcongr; exact sum_sqrt_card_blockLayer_le ℓ u
      _ = _ := by ring

/-- **The average oscillation over the resamples.** Every window of `ℓ` consecutive times contains a fraction of at most
`c / k` of the starting points `s`. -/
theorem exists_majorant_average_blocks (hη : 0 ≤ η) (hcell : ∀ A : Finset ℕ, n₀ ≤ A.card → ∃ Ψ : Ω → ℝ≥0∞, Measurable Ψ ∧
      (∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ i ∈ A, ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Ψ ω) ∧
      ∫⁻ ω, Ψ ω ∂μ ≤ ENNReal.ofReal (η * √A.card)) (hℓ : 0 < ℓ) (hℓn : n₀ ≤ ℓ) {k M : ℕ} (hM : 0 < M) {s : Fin M → ℕ}
    {c : ℝ} (hc : 0 ≤ c) (hs : ∀ a, k * ((Finset.univ.filter fun i => s i / ℓ = a).card : ℝ) ≤ c * M) :
    ∃ Φ : (Fin k → Fin M) → Ω → ℝ≥0∞, (∀ I, Measurable (Φ I)) ∧ (∀ I, ∀ f g : 𝓕, cell f = cell g → ∀ ω,
        ENNReal.ofReal |∑ j, ∑ i ∈ Finset.Ico (s (I j)) (s (I j) + ℓ),
          ((f.1 (X i ω) - g.1 (X i ω)) - ∫ ω, (f.1 (X i ω) - g.1 (X i ω)) ∂μ)| ≤ Φ I ω) ∧
      ∫⁻ ω, unifAvg (fun I => Φ I ω) ∂μ ≤ ENNReal.ofReal (8 * η * √(2 * Real.exp c) * √(k * ℓ)) := by
  classical
  choose Φ hΦm hΦ hΦi using fun I : Fin k → Fin M => exists_majorant_sum_blocks hη hcell hℓ hℓn fun j => s (I j)
  refine ⟨Φ, hΦm, hΦ, ?_⟩
  rw [lintegral_unifAvg hΦm]
  refine (unifAvg_mono hΦi).trans ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set R : (Fin k → Fin M) → ℝ := fun I => ∑ j, (2 : ℝ) ^ blockRank ℓ (fun j => s (I j)) j with hR
  have hR0 : ∀ I, 0 ≤ R I := fun I => Finset.sum_nonneg fun _ _ => by positivity
  have hW : (Fintype.card (Fin k → Fin M) : ℝ) = (M : ℝ) ^ k := by simp
  have hRs : ∑ I, R I ≤ k * (2 * (M ^ k * Real.exp c)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hR]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hR]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => sum_two_pow_blockRank_le ℓ s (p := c / k) (fun a => ?_) (by positivity) j).trans ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ hk', mul_comm]; exact hs a
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      gcongr
      calc (1 + c / k) ^ k ≤ Real.exp (c / k) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            linarith [Real.add_one_le_exp (c / k)]
        _ = Real.exp c := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have h1 : ∑ I, √(R I) ≤ M ^ k * √(k * (2 * Real.exp c)) := by
    have h2 := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin k → Fin M)) (fun _ => zero_le_one) hR0
      (f := fun _ => (1 : ℝ))
    simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hW] at h2
    refine h2.trans ?_
    calc √((M : ℝ) ^ k) * √(∑ I, R I) ≤ √((M : ℝ) ^ k) * √(k * (2 * (M ^ k * Real.exp c))) := by gcongr
      _ = √((M : ℝ) ^ k) * (√((M : ℝ) ^ k) * √(k * (2 * Real.exp c))) := by
          rw [show (k : ℝ) * (2 * (M ^ k * Real.exp c)) = M ^ k * (k * (2 * Real.exp c)) by ring, Real.sqrt_mul (by positivity)]
      _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [unifAvg, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast, hW,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)]
  calc 8 * η * √ℓ * ∑ I, √(R I) ≤ 8 * η * √ℓ * (M ^ k * √(k * (2 * Real.exp c))) := by gcongr
    _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k) (2 * Real.exp c), Real.sqrt_mul (Nat.cast_nonneg k) (ℓ : ℝ)]; ring

end DependentEmpiricalProcess
