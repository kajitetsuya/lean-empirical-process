/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ExchangeableBootstrap
import EmpiricalProcess.Bootstrap.Inequality
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A multiplier inequality for exchangeable weights given the data

van der Vaart and Wellner (2023), proof of Theorem 3.7.13 (p. 502, second display): for fixed
data `x₁, …, xₙ` and exchangeable weights, the conditional mean of the weighted bootstrap
process on a class `𝓗` is bounded by sums of samples drawn without replacement from the data
(the exchangeable multiplier inequality, Lemma 3.7.7, p. 499, applied with `Zᵢ = δ_{xᵢ} − ℙₙ`
fixed), and those sums are bounded by Rademacher averages of subsamples. Page numbers are printed
pages.

## Main results

* `permPartialSup_le_two_mul_permRadAvg`: **symmetrization for sampling without replacement**.
  For `2k ≤ n`,
  `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ 2 √k E_σ E_e ‖k^{-1/2} ∑_{i<k} eᵢ δ_{x_{σ i}}‖_𝓗`,
  `σ` a uniform permutation and `e` uniform signs (`permRadAvg`).
* `permPartialSup_le`: for every `k ≤ n` and `1 ≤ n₀`,
  `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ (n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗 + 2 √k M`,
  `M = max_{n₀ ≤ K ≤ n} permRadAvg 𝓗 x K`.
* `permWeightedSup_le`: **the multiplier inequality for fixed weights summing to zero**,
  `E_σ ‖∑ᵢ ξᵢ δ_{x_{σ i}}‖_𝓗 ≤ 2 ((n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗 maxᵢ |ξᵢ| +
  2 (∫₀^∞ √#{i : |ξᵢ| > t} dt) M)`.
* `exchSupMean_le`: for an exchangeable weight law `Q`, the conditional mean
  `E_W ‖n^{-1/2} ∑ᵢ (Wᵢ − W̄) δ_{xᵢ}‖_𝓗` (`exchSupMean`) is bounded by the preceding right side
  integrated over the weights.

## Relation to the book

The book bounds `E_W ‖Ĝₙ‖_{𝓕_δ}` by Lemma 3.7.7 with `Zᵢ = δ_{Xᵢ} − ℙₙ` fixed, compares sampling
without and with replacement by Hoeffding's inequality (Proposition A.1.10) and then uses the
Efron bootstrap bound of the proof of Theorem 3.7.3 with `k` draws. Here the subsample sums are
instead symmetrized directly: for `2k ≤ n`, the first `k` and the next `k` positions of a uniform
permutation are exchangeable blockwise, Jensen's inequality over permutations of the last `n − k`
positions gives `E ‖S₁‖ ≤ E ‖S₁ − S₂‖`, and swapping paired positions introduces Rademacher signs.
For `k > n/2` the sum over the first `k` positions is minus the sum over the last `n − k`. The
resulting Rademacher averages of subsamples (`permRadAvg`) are those controlled almost surely by
the reverse martingale argument of display (3.7.5) in `Bootstrap/AlmostSure.lean`. The layer-cake
step is that of Lemmas 2.9.1 and 3.7.7, after sorting the weights. Constants are this library's.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Set Finset
open scoped ENNReal

variable {𝒳 : Type*}

/-! ### Averages over permutations -/

section PermAvg

/-- The real average over permutations of a coordinate: `m ∑_ρ f(ρ i) = m! ∑ₗ f l`. -/
theorem natCast_mul_sum_perm_apply {m : ℕ} (i : Fin m) (f : Fin m → ℝ) :
    (m : ℝ) * ∑ ρ : Equiv.Perm (Fin m), f (ρ i) = (m.factorial : ℝ) * ∑ l, f l := by
  have hi : ∀ i', ∑ ρ : Equiv.Perm (Fin m), f (ρ i') = ∑ ρ : Equiv.Perm (Fin m), f (ρ i) := by
    intro i'
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i' i))]
    simp [Equiv.Perm.mul_apply]
  calc (m : ℝ) * ∑ ρ : Equiv.Perm (Fin m), f (ρ i)
      = ∑ i' : Fin m, ∑ ρ : Equiv.Perm (Fin m), f (ρ i') := by
        rw [Finset.sum_congr rfl fun i' _ => hi i']
        simp
    _ = ∑ ρ : Equiv.Perm (Fin m), ∑ i', f (ρ i') := Finset.sum_comm
    _ = ∑ ρ : Equiv.Perm (Fin m), ∑ l, f l :=
        Finset.sum_congr rfl fun ρ _ => Equiv.sum_comp ρ f
    _ = (m.factorial : ℝ) * ∑ l, f l := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]

/-- Sums of integrals are at most integrals of sums (no measurability needed). -/
theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- A uniform average of integrals is at most the integral of the uniform average (no
measurability needed). -/
theorem unifAvg_lintegral_le {α W : Type*} [MeasurableSpace α] [Fintype W] {μ : Measure α}
    (f : W → α → ℝ≥0∞) :
    unifAvg (fun w => ∫⁻ a, f w a ∂μ) ≤ ∫⁻ a, unifAvg (fun w => f w a) ∂μ := by
  unfold unifAvg
  exact (mul_le_mul_right (sum_lintegral_le (μ := μ) Finset.univ f) _).trans
    (lintegral_const_mul_le _ _)

end PermAvg

/-! ### Centred subsample sums -/

section Partial

variable (𝓗 : Set (𝒳 → ℝ)) {n : ℕ}

/-- The empirical mean `ℙₙ h = n⁻¹ ∑ⱼ h(xⱼ)`. -/
noncomputable def empMean (x : Fin n → 𝒳) (h : 𝒳 → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ j, h (x j)

/-- The centered values sum to zero. -/
theorem sum_sub_empMean (x : Fin n → 𝒳) (h : 𝒳 → ℝ) : ∑ j, (h (x j) - empMean x h) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [empMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]

/-- The centered values along a permutation sum to zero. -/
theorem sum_sub_empMean_perm (x : Fin n → 𝒳) (h : 𝒳 → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, (h (x (σ i)) - empMean x h) = 0 :=
  (Equiv.sum_comp σ fun j => h (x j) - empMean x h).trans (sum_sub_empMean x h)

/-- `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗`: the conditional mean of the centered sum of a
sample of size `k` drawn without replacement from the data `x` (the first `k` coordinates of a
uniform permutation `σ`). -/
noncomputable def permPartialSup (x : Fin n → 𝒳) (k : ℕ) : ℝ≥0∞ :=
  unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
    ∑ i, if i.val < k then h (x (σ i)) - empMean x h else 0

/-- `ℙₙ ‖δₓ − ℙₙ‖_𝓗 = n⁻¹ ∑ⱼ sup_{h ∈ 𝓗} |h(xⱼ) − ℙₙ h|`. -/
noncomputable def centeredEnvAvg (x : Fin n → 𝒳) : ℝ≥0∞ :=
  (n : ℝ≥0∞)⁻¹ * ∑ j, supAbs 𝓗 fun h => h (x j) - empMean x h

/-- Small subsamples: `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ k ℙₙ‖δₓ − ℙₙ‖_𝓗`. -/
theorem permPartialSup_le_mul (x : Fin n → 𝒳) (k : ℕ) :
    permPartialSup 𝓗 x k ≤ k * centeredEnvAvg 𝓗 x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ σ : Equiv.Perm (Fin 0), (supAbs 𝓗 fun h =>
        ∑ i : Fin 0, if i.val < k then h (x (σ i)) - empMean x h else 0) = 0 := fun σ => by
      simp [supAbs]
    simp [permPartialSup, unifAvg, supAbs]
  set c : Fin n → ℝ≥0∞ := fun j => supAbs 𝓗 fun h => h (x j) - empMean x h with hc
  calc permPartialSup 𝓗 x k
      ≤ unifAvg fun σ : Equiv.Perm (Fin n) => ∑ i, if i.val < k then c (σ i) else 0 := by
        refine unifAvg_mono fun σ => (supAbs_mono (G := fun h =>
          ∑ i, if i.val < k then h (x (σ i)) - empMean x h else 0) fun _ _ => le_rfl).trans ?_
        refine (supAbs_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
        split_ifs
        · exact le_rfl
        · simp [supAbs]
    _ = ∑ i : Fin n, if i.val < k then (n : ℝ≥0∞)⁻¹ * ∑ j, c j else 0 := by
        rw [unifAvg_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · exact unifAvg_perm_apply i c
        · have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
          exact unifAvg_const 0
    _ ≤ k * centeredEnvAvg 𝓗 x := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, centeredEnvAvg]
        refine mul_le_mul_left ?_ _
        have : (Finset.univ.filter fun i : Fin n => i.val < k).card ≤ k := by
          calc (Finset.univ.filter fun i : Fin n => i.val < k).card
              ≤ (Finset.range k).card := Finset.card_le_card_of_injOn (fun i => i.val)
                (fun i hi => by simpa using (Finset.mem_filter.1 hi).2)
                (fun i _ j _ h => Fin.ext h)
            _ = k := Finset.card_range k
        exact_mod_cast this

end Partial

/-! ### Block permutations -/

section Blocks

variable {k m : ℕ}

/-- The position `k + j` of the second block, for `j < k ≤ m`. -/
def secondBlock (hkm : k ≤ m) (j : Fin k) : Fin (k + m) := Fin.natAdd k (Fin.castLE hkm j)

/-- The permutation of `Fin (k + m)` fixing the first `k` positions and acting as `ρ` on the
last `m`. -/
def blockPerm (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) ρ)).trans finSumFinEquiv

@[simp]
theorem blockPerm_castAdd (ρ : Equiv.Perm (Fin m)) (j : Fin k) :
    blockPerm ρ (Fin.castAdd m j) = Fin.castAdd m j := by
  simp [blockPerm]

@[simp]
theorem blockPerm_natAdd (ρ : Equiv.Perm (Fin m)) (l : Fin m) :
    blockPerm (k := k) ρ (Fin.natAdd k l) = Fin.natAdd k (ρ l) := by
  simp [blockPerm]

/-- The map exchanging positions `j` and `k + j` (for `j < k ≤ m`) when `b j = false`. -/
def pairSwapFun (hkm : k ≤ m) (b : Fin k → Bool) (i : Fin (k + m)) : Fin (k + m) :=
  if h : i.val < k then (if b ⟨i.val, h⟩ then i else ⟨i.val + k, by omega⟩)
  else if h' : i.val < k + k then
    (if b ⟨i.val - k, by omega⟩ then i else ⟨i.val - k, by omega⟩)
  else i

theorem pairSwapFun_castAdd (hkm : k ≤ m) (b : Fin k → Bool) (j : Fin k) :
    pairSwapFun hkm b (Fin.castAdd m j) =
      if b j then Fin.castAdd m j else secondBlock hkm j := by
  have h : (Fin.castAdd m j).val < k := j.2
  simp only [pairSwapFun, h, dite_true]
  have hj : (⟨(Fin.castAdd m j).val, h⟩ : Fin k) = j := Fin.ext rfl
  rw [hj]
  split_ifs
  · rfl
  · exact Fin.ext (by simp [secondBlock, add_comm])

theorem pairSwapFun_secondBlock (hkm : k ≤ m) (b : Fin k → Bool) (j : Fin k) :
    pairSwapFun hkm b (secondBlock hkm j) =
      if b j then secondBlock hkm j else Fin.castAdd m j := by
  have hv : (secondBlock hkm j).val = k + j.val := by simp [secondBlock]
  have h1 : ¬ (secondBlock hkm j).val < k := by omega
  have h2 : (secondBlock hkm j).val < k + k := by omega
  simp only [pairSwapFun, h1, h2, dite_true, dite_false]
  have hj : (⟨(secondBlock hkm j).val - k, by omega⟩ : Fin k) = j := Fin.ext (by simp [hv])
  rw [hj]
  split_ifs
  · rfl
  · exact Fin.ext (by simp [hv])

theorem pairSwapFun_of_le (hkm : k ≤ m) (b : Fin k → Bool) {i : Fin (k + m)}
    (hi : k + k ≤ i.val) : pairSwapFun hkm b i = i := by
  have h1 : ¬ i.val < k := by omega
  have h2 : ¬ i.val < k + k := by omega
  simp [pairSwapFun, h1, h2]

theorem pairSwapFun_involutive (hkm : k ≤ m) (b : Fin k → Bool) :
    Function.Involutive (pairSwapFun hkm b) := by
  intro i
  by_cases h1 : i.val < k
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = Fin.castAdd m j := ⟨⟨i.val, h1⟩, Fin.ext rfl⟩
    rw [pairSwapFun_castAdd]
    split_ifs with hb
    · simp [pairSwapFun_castAdd, hb]
    · simp [pairSwapFun_secondBlock, hb]
  by_cases h2 : i.val < k + k
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = secondBlock hkm j :=
      ⟨⟨i.val - k, by omega⟩, Fin.ext (by simp [secondBlock]; omega)⟩
    rw [pairSwapFun_secondBlock]
    split_ifs with hb
    · simp [pairSwapFun_secondBlock, hb]
    · simp [pairSwapFun_castAdd, hb]
  · have h3 : k + k ≤ i.val := by omega
    rw [pairSwapFun_of_le hkm b h3, pairSwapFun_of_le hkm b h3]

/-- The permutation exchanging positions `j` and `k + j` for each `j < k` with `b j = false`. -/
def pairSwap (hkm : k ≤ m) (b : Fin k → Bool) : Equiv.Perm (Fin (k + m)) :=
  (pairSwapFun_involutive hkm b).toPerm _

@[simp]
theorem pairSwap_apply (hkm : k ≤ m) (b : Fin k → Bool) (i : Fin (k + m)) :
    pairSwap hkm b i = pairSwapFun hkm b i := rfl

end Blocks

/-! ### Symmetrization for sampling without replacement -/

section Symmetrization

variable (𝓗 : Set (𝒳 → ℝ))

/-- **Jensen's step**: for `k ≤ m` and a fixed permutation `σ` of `Fin (k + m)`, averaging over
the permutations `ρ` of the last `m` positions, the centered sum over the first block is at most
the mean of the difference of the first two blocks:
`‖∑_{j<k} (δ_{x_{σ j}} − ℙₙ)‖_𝓗 ≤ E_ρ ‖∑_{j<k} (δ_{x_{σρ j}} − δ_{x_{σρ (k+j)}})‖_𝓗`. -/
theorem supAbs_firstBlock_le {k m : ℕ} (hkm : k ≤ m) (hk : 0 < k) (x : Fin (k + m) → 𝒳)
    (σ : Equiv.Perm (Fin (k + m))) :
    (supAbs 𝓗 fun h => ∑ j : Fin k, (h (x (σ (Fin.castAdd m j))) - empMean x h)) ≤
      unifAvg fun ρ : Equiv.Perm (Fin m) => supAbs 𝓗 fun h => ∑ j : Fin k,
        (h (x ((σ * blockPerm (k := k) ρ) (Fin.castAdd m j))) -
          h (x ((σ * blockPerm (k := k) ρ) (secondBlock hkm j)))) := by
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  refine iSup₂_le fun h hh => ?_
  set A := ∑ j : Fin k, (h (x (σ (Fin.castAdd m j))) - empMean x h) with hA
  set g : Fin m → ℝ := fun l => h (x (σ (Fin.natAdd k l))) - empMean x h with hg
  have hAB : A + ∑ l, g l = 0 := by
    rw [hA, hg, ← Fin.sum_univ_add (f := fun i => h (x (σ i)) - empMean x h)]
    exact sum_sub_empMean_perm x h σ
  set D : Equiv.Perm (Fin m) → ℝ := fun ρ => ∑ j : Fin k,
    (h (x ((σ * blockPerm (k := k) ρ) (Fin.castAdd m j))) -
      h (x ((σ * blockPerm (k := k) ρ) (secondBlock hkm j)))) with hD
  have hDρ : ∀ ρ, D ρ = A - ∑ j : Fin k, g (ρ (Fin.castLE hkm j)) := by
    intro ρ
    simp only [hD, hA, hg, Equiv.Perm.mul_apply, blockPerm_castAdd, secondBlock,
      blockPerm_natAdd, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ ρ, D ρ = (m.factorial : ℝ) * A -
      ∑ j : Fin k, ∑ ρ : Equiv.Perm (Fin m), g (ρ (Fin.castLE hkm j)) := by
    simp only [hDρ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ j : Fin k, (m : ℝ) * ∑ ρ : Equiv.Perm (Fin m), g (ρ (Fin.castLE hkm j)) =
      (m.factorial : ℝ) * (-A) := fun j => by
    rw [natCast_mul_sum_perm_apply, show ∑ l, g l = -A by linarith]
  have hsum : (m : ℝ) * ∑ ρ, D ρ = ((m : ℝ) + k) * (m.factorial : ℝ) * A := by
    rw [h1, mul_sub, Finset.mul_sum Finset.univ
      (fun j : Fin k => ∑ ρ : Equiv.Perm (Fin m), g (ρ (Fin.castLE hkm j))),
      Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : |A| ≤ (m.factorial : ℝ)⁻¹ * ∑ ρ, |D ρ| := by
    rw [le_inv_mul_iff₀ hfac]
    have h1 : (m : ℝ) * ((m.factorial : ℝ) * |A|) ≤ (m : ℝ) * ∑ ρ, |D ρ| := by
      calc (m : ℝ) * ((m.factorial : ℝ) * |A|) ≤ ((m : ℝ) + k) * (m.factorial : ℝ) * |A| := by
            have : (0 : ℝ) ≤ (k : ℝ) * (m.factorial : ℝ) * |A| := by positivity
            nlinarith
        _ = |(m : ℝ) * ∑ ρ, D ρ| := by
            rw [hsum, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + k),
              abs_of_pos hfac]
        _ = (m : ℝ) * |∑ ρ, D ρ| := by rw [abs_mul, abs_of_pos hmR]
        _ ≤ (m : ℝ) * ∑ ρ, |D ρ| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hmR.le
    exact le_of_mul_le_mul_left h1 hmR
  have : Nonempty (Equiv.Perm (Fin m)) := ⟨1⟩
  calc ENNReal.ofReal |A| ≤ ENNReal.ofReal ((m.factorial : ℝ)⁻¹ * ∑ ρ, |D ρ|) :=
        ENNReal.ofReal_le_ofReal hle
    _ = unifAvg fun ρ : Equiv.Perm (Fin m) => ENNReal.ofReal |D ρ| := by
        rw [unifAvg_ofReal _ fun _ => abs_nonneg _, Fintype.card_perm, Fintype.card_fin]
    _ ≤ _ := unifAvg_mono fun ρ => le_iSup₂_of_le (f := fun (h : 𝒳 → ℝ) (_ : h ∈ 𝓗) =>
        ENNReal.ofReal |∑ j : Fin k, (h (x ((σ * blockPerm (k := k) ρ) (Fin.castAdd m j))) -
          h (x ((σ * blockPerm (k := k) ρ) (secondBlock hkm j))))|) h hh le_rfl

/-- Exchanging paired positions turns the block difference into a Rademacher sum. -/
theorem sum_pairSwap_eq {k m : ℕ} (hkm : k ≤ m) (b : Fin k → Bool) (x : Fin (k + m) → 𝒳)
    (σ : Equiv.Perm (Fin (k + m))) (h : 𝒳 → ℝ) :
    ∑ j : Fin k, (h (x ((σ * pairSwap hkm b) (Fin.castAdd m j))) -
      h (x ((σ * pairSwap hkm b) (secondBlock hkm j)))) =
      ∑ j : Fin k, boolSign (b j) *
        (h (x (σ (Fin.castAdd m j))) - h (x (σ (secondBlock hkm j)))) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.Perm.mul_apply, pairSwap_apply, pairSwapFun_castAdd, pairSwapFun_secondBlock]
  cases b j <;> simp [boolSign]

/-- The triangle inequality for differences in `‖·‖_𝓗`. -/
theorem supAbs_sub_le (F G : (𝒳 → ℝ) → ℝ) :
    supAbs 𝓗 (fun h => F h - G h) ≤ supAbs 𝓗 F + supAbs 𝓗 G :=
  iSup₂_le fun h hh => (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans
      (add_le_add (le_iSup₂_of_le h hh le_rfl) (le_iSup₂_of_le h hh le_rfl)))

/-- **Symmetrization for sampling without replacement**: for `2k ≤ n`, data `x` and any class
`𝓗`, `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ 2 √k permRadAvg 𝓗 x k`, where `permRadAvg 𝓗 x k`
is `E_σ E_e ‖k^{-1/2} ∑_{i<k} eᵢ δ_{x_{σ i}}‖_𝓗`. The first `k` and the next `k` positions of a
uniform permutation are exchangeable blockwise; Jensen's inequality over the permutations of
the last `n − k` positions (`supAbs_firstBlock_le`) and swapping paired positions
(`sum_pairSwap_eq`) give the Rademacher signs. This replaces the book's use of Hoeffding's
inequality (Proposition A.1.10, p. 600) and of the Efron bootstrap bound in the proof of
Theorem 3.7.13 (p. 502). -/
theorem permPartialSup_le_two_mul_permRadAvg {n k : ℕ} (hk : 2 * k ≤ n) (x : Fin n → 𝒳) :
    permPartialSup 𝓗 x k ≤ 2 * ENNReal.ofReal √(k : ℝ) * permRadAvg 𝓗 x k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : permPartialSup 𝓗 x 0 = 0 := by simp [permPartialSup, supAbs, unifAvg]
    simp [h0]
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hkm : k ≤ m := by omega
  have : Nonempty (Equiv.Perm (Fin m)) := ⟨1⟩
  have : Nonempty (Fin k → Bool) := ⟨fun _ => true⟩
  set D : Equiv.Perm (Fin (k + m)) → ℝ≥0∞ := fun σ => supAbs 𝓗 fun h => ∑ j : Fin k,
    (h (x (σ (Fin.castAdd m j))) - h (x (σ (secondBlock hkm j)))) with hD
  set T : Equiv.Perm (Fin (k + m)) → ℝ≥0∞ := fun σ => unifAvg fun b : Fin k → Bool =>
    supAbs 𝓗 fun h => ∑ j : Fin k, boolSign (b j) * h (x (σ (Fin.castAdd m j))) with hT
  have hr : ∀ (F : Equiv.Perm (Fin (k + m)) → ℝ≥0∞) (τ : Equiv.Perm (Fin (k + m))),
      unifAvg (fun σ => F (σ * τ)) = unifAvg F := fun F τ =>
    unifAvg_comp_perm (Equiv.mulRight τ) F
  -- Jensen's step
  have hstep1 : permPartialSup 𝓗 x k ≤ unifAvg D := by
    calc permPartialSup 𝓗 x k = unifAvg fun σ : Equiv.Perm (Fin (k + m)) => supAbs 𝓗 fun h =>
          ∑ j : Fin k, (h (x (σ (Fin.castAdd m j))) - empMean x h) := by
          unfold permPartialSup
          congr 1
          funext σ
          congr 1
          funext h
          rw [← Finset.sum_filter, sum_filter_lt_eq_sum_castAdd]
      _ ≤ unifAvg fun σ => unifAvg fun ρ : Equiv.Perm (Fin m) => D (σ * blockPerm (k := k) ρ) :=
          unifAvg_mono fun σ => supAbs_firstBlock_le 𝓗 hkm hk0 x σ
      _ = unifAvg D := by
          rw [unifAvg_comm]
          simp only [hr, unifAvg_const]
  -- swapping paired positions
  have hstep2 : unifAvg D ≤ unifAvg T + unifAvg fun σ => T (σ * pairSwap hkm fun _ => false) := by
    calc unifAvg D = unifAvg fun b : Fin k → Bool =>
          unifAvg fun σ => D (σ * pairSwap hkm b) := by
          simp only [hr, unifAvg_const]
      _ = unifAvg fun σ => unifAvg fun b : Fin k → Bool => D (σ * pairSwap hkm b) :=
          unifAvg_comm _
      _ ≤ unifAvg fun σ : Equiv.Perm (Fin (k + m)) => unifAvg fun b : Fin k → Bool =>
          (supAbs 𝓗 fun h => ∑ j : Fin k, boolSign (b j) * h (x (σ (Fin.castAdd m j)))) +
          (supAbs 𝓗 fun h => ∑ j : Fin k, boolSign (b j) * h (x (σ (secondBlock hkm j)))) := by
          refine unifAvg_mono fun σ => unifAvg_mono fun b => ?_
          simp only [hD]
          simp_rw [sum_pairSwap_eq hkm b x σ, mul_sub, Finset.sum_sub_distrib]
          exact supAbs_sub_le 𝓗 _ _
      _ = unifAvg T + unifAvg fun σ => T (σ * pairSwap hkm fun _ => false) := by
          simp only [unifAvg_add, hT]
          congr 1
          refine congrArg unifAvg (funext fun σ => congrArg unifAvg (funext fun b => ?_))
          congr 1
          funext h
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [pairSwapFun_castAdd]
  -- the Rademacher averages
  have hstep3 : unifAvg T = ENNReal.ofReal √(k : ℝ) * permRadAvg 𝓗 x k := by
    have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk0)
    have hperm : permRadAvg 𝓗 x k = ENNReal.ofReal (√(k : ℝ))⁻¹ * unifAvg T := by
      rw [permRadAvg_eq, ← unifAvg_const_mul]
      congr 1
      funext σ
      simp only [hT]
      rw [← unifAvg_const_mul, ← unifAvg_comp_castAdd k m (fun b : Fin k → Bool =>
        ENNReal.ofReal (√(k : ℝ))⁻¹ * supAbs 𝓗 fun h =>
          ∑ j : Fin k, boolSign (b j) * h (x (σ (Fin.castAdd m j))))]
      congr 1
      funext e
      rw [← abs_of_pos (inv_pos.2 hsk), ← supAbs_const_mul]
      congr 1
      funext h
      rw [abs_of_pos (inv_pos.2 hsk), sum_filter_lt_eq_sum_castAdd]
    rw [hperm, ← mul_assoc, ← ENNReal.ofReal_mul hsk.le, mul_inv_cancel₀ hsk.ne',
      ENNReal.ofReal_one, one_mul]
  calc permPartialSup 𝓗 x k ≤ unifAvg T + unifAvg fun σ => T (σ * pairSwap hkm fun _ => false) :=
        hstep1.trans hstep2
    _ = 2 * ENNReal.ofReal √(k : ℝ) * permRadAvg 𝓗 x k := by
        rw [hr, hstep3, two_mul, add_mul]

/-- `‖·‖_𝓗` is invariant under negation. -/
theorem supAbs_neg (F : (𝒳 → ℝ) → ℝ) : supAbs 𝓗 (fun h => -F h) = supAbs 𝓗 F := by
  simp only [supAbs, abs_neg]

/-- The centered sum over the last `n − k` positions of a uniform permutation has the law of the
centered sum over the first `n − k` positions. -/
theorem unifAvg_supAbs_final_eq {n : ℕ} (x : Fin n → 𝒳) (k : ℕ) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
      ∑ i, if k ≤ i.val then h (x (σ i)) - empMean x h else 0) =
      permPartialSup 𝓗 x (n - k) := by
  unfold permPartialSup
  rw [← unifAvg_comp_perm (Equiv.mulRight Fin.revPerm)]
  congr 1
  funext σ
  congr 1
  funext h
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev,
    Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **Complements**: `E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 = E_σ ‖∑_{i<n−k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗`,
since the centered values sum to zero. -/
theorem permPartialSup_eq_sub {n : ℕ} (x : Fin n → 𝒳) (k : ℕ) :
    permPartialSup 𝓗 x k = permPartialSup 𝓗 x (n - k) := by
  rw [← unifAvg_supAbs_final_eq]
  unfold permPartialSup
  congr 1
  funext σ
  rw [← supAbs_neg]
  congr 1
  funext h
  have h0 := sum_sub_empMean_perm x h σ
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)] at h0
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simp only [not_lt] at h0
  linarith

/-- **The subsample bound**: for `k ≤ n` and `1 ≤ n₀`,
`E_σ ‖∑_{i<k} (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ 1{k ≥ 1} (n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗 + 2 √k M` with
`M = max_{n₀ ≤ K ≤ n} permRadAvg 𝓗 x K`: by complements reduce to `2k ≤ n`, then use the crude
bound below `n₀` and symmetrization above. -/
theorem permPartialSup_le {n : ℕ} (x : Fin n → 𝒳) {k : ℕ} (hkn : k ≤ n) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) :
    permPartialSup 𝓗 x k ≤ (if 1 ≤ k then ((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x else 0) +
      2 * ENNReal.ofReal √(k : ℝ) * ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have h0 : permPartialSup 𝓗 x 0 = 0 := by simp [permPartialSup, supAbs, unifAvg]
    simp [h0]
  have hk1 : 1 ≤ k := hk0
  simp only [hk1, ↓reduceIte]
  obtain ⟨k', hk'k, hk'n, hk'eq⟩ : ∃ k', k' ≤ k ∧ 2 * k' ≤ n ∧
      permPartialSup 𝓗 x k = permPartialSup 𝓗 x k' := by
    by_cases h2 : 2 * k ≤ n
    · exact ⟨k, le_rfl, h2, rfl⟩
    · exact ⟨n - k, by omega, by omega, permPartialSup_eq_sub 𝓗 x k⟩
  rw [hk'eq]
  by_cases hsmall : k' < n₀
  · refine le_add_right ((permPartialSup_le_mul 𝓗 x k').trans (mul_le_mul_left ?_ _))
    exact_mod_cast (by omega : k' ≤ n₀ - 1)
  · refine le_add_left ((permPartialSup_le_two_mul_permRadAvg 𝓗 hk'n x).trans ?_)
    refine mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (by exact_mod_cast hk'k))) _) ?_
    exact le_iSup₂_of_le (f := fun K (_ : K ∈ Finset.Icc n₀ n) => permRadAvg 𝓗 x K) k'
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩) le_rfl

end Symmetrization

/-! ### The layer-cake bound for sorted weights -/

section LayerCake

/-- For a monotone `v`, the set `{i : t < vᵢ}` consists of the last `c` positions. -/
theorem lt_iff_le_val_of_monotone {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) (t : ℝ)
    (i : Fin n) : t < v i ↔ n - (Finset.univ.filter fun j => t < v j).card ≤ i.val := by
  set S := Finset.univ.filter fun j => t < v j with hS
  rcases S.eq_empty_or_nonempty with he | hne
  · have hi := i.2
    rw [he, Finset.card_empty]
    have : ¬ t < v i := fun h => by
      have : i ∈ S := by simp [hS, h]
      rw [he] at this
      exact absurd this (Finset.notMem_empty i)
    simp only [this, false_iff, not_le, Nat.sub_zero]
    exact hi
  set i₀ := S.min' hne with hi₀
  have hi₀S : t < v i₀ := by simpa [hS] using S.min'_mem hne
  have hmem : ∀ j, t < v j ↔ i₀ ≤ j := fun j =>
    ⟨fun h => S.min'_le j (by simp [hS, h]), fun h => hi₀S.trans_le (hv h)⟩
  have hSeq : S = Finset.Ici i₀ := by
    rw [← Finset.filter_le_eq_Ici]
    ext j
    simp [hS, hmem j]
  have hc : S.card = n - i₀.val := by rw [hSeq, Fin.card_Ici]
  rw [hmem i, hc]
  have := i₀.2
  rw [Fin.le_def]
  omega

/-- For a monotone `v`, the set `{i : vᵢ < s}` consists of the first `c` positions. -/
theorem lt_iff_val_lt_of_monotone {n : ℕ} {v : Fin n → ℝ} (hv : Monotone v) (s : ℝ)
    (i : Fin n) : v i < s ↔ i.val < (Finset.univ.filter fun j => v j < s).card := by
  set S := Finset.univ.filter fun j => v j < s with hS
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty]
    have : ¬ v i < s := fun h => by
      have : i ∈ S := by simp [hS, h]
      rw [he] at this
      exact absurd this (Finset.notMem_empty i)
    simp [this]
  set i₁ := S.max' hne with hi₁
  have hi₁S : v i₁ < s := by simpa [hS] using S.max'_mem hne
  have hmem : ∀ j, v j < s ↔ j ≤ i₁ := fun j =>
    ⟨fun h => S.le_max' j (by simp [hS, h]), fun h => (hv h).trans_lt hi₁S⟩
  have hSeq : S = Finset.Iic i₁ := by
    rw [← Finset.filter_ge_eq_Iic]
    ext j
    simp [hS, hmem j]
  have hc : S.card = i₁.val + 1 := by rw [hSeq, Fin.card_Iic]
  rw [hmem i, hc, Fin.le_def]
  omega

/-- The number of `i` with `t < vᵢ` is at most `#{i : |vᵢ| > t}`. -/
theorem card_filter_lt_le_levelCount {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    (Finset.univ.filter fun j => t < v j).card ≤ levelCount v t :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (le_abs_self _)

/-- The number of `i` with `vᵢ < −t` is at most `#{i : |vᵢ| > t}`. -/
theorem card_filter_lt_neg_le_levelCount {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    (Finset.univ.filter fun j => v j < -t).card ≤ levelCount v t :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (lt_neg.1 hj).trans_le (neg_le_abs _)

variable (𝓗 : Set (𝒳 → ℝ))

/-- **The pointwise layer-cake bound** in `‖·‖_𝓗`: for nonnegative `w`,
`‖∑ᵢ wᵢ uᵢ‖_𝓗 ≤ ∫₀^∞ ‖∑_{i : wᵢ > t} uᵢ‖_𝓗 dt`. -/
theorem supAbs_sum_mul_le_lintegral {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u : (𝒳 → ℝ) → ι → ℝ) :
    (supAbs 𝓗 fun h => ∑ i, w i * u h i) ≤
      ∫⁻ t in Ioi 0, supAbs 𝓗 fun h => ∑ i, if t < w i then u h i else 0 := by
  refine iSup₂_le fun h hh => ?_
  show ENNReal.ofReal |∑ i, w i * u h i| ≤ _
  rw [sum_mul_eq_setIntegral w (u h) hw, ← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact le_iSup₂_of_le (f := fun (h : 𝒳 → ℝ) (_ : h ∈ 𝓗) =>
    ENNReal.ofReal |∑ i, if t < w i then u h i else 0|) h hh le_rfl

/-- `∫₀^∞ (1{#{|vᵢ| > t} ≥ 1} C + √#{|vᵢ| > t} R) dt ≤ C maxᵢ |vᵢ| + (∫₀^∞ √#{|vᵢ| > t} dt) R`. -/
theorem lintegral_levelCount_le {n : ℕ} (v : Fin n → ℝ) (C R : ℝ≥0∞) :
    ∫⁻ t in Ioi 0, ((if 1 ≤ levelCount v t then C else 0) +
      ENNReal.ofReal √(levelCount v t : ℝ) * R) ≤ C * (⨆ i, ‖v i‖ₑ) + layerWeight v * R := by
  set N := levelCount v with hN
  have hNm : Measurable N := measurable_levelCount v
  set M : NNReal := Finset.univ.sup fun i => ‖v i‖₊ with hM
  have hs : Measurable fun t => ENNReal.ofReal √(N t : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal √(k : ℝ))).comp hNm
  rw [lintegral_add_right _ (hs.mul_const R), lintegral_mul_const _ hs]
  refine add_le_add ?_ le_rfl
  calc (∫⁻ t in Ioi 0, (if 1 ≤ N t then C else 0))
      ≤ ∫⁻ t in Ioi 0, (Iio (M : ℝ)).indicator (fun _ => C) t := by
        refine lintegral_mono fun t => ?_
        split_ifs with h1
        · obtain ⟨i, hi⟩ : ∃ i, t < |v i| := by
            by_contra hcon
            push Not at hcon
            have : N t = 0 := by
              simp only [hN, levelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              exact fun i _ => not_lt.2 (hcon i)
            omega
          have hiM : |v i| ≤ (M : ℝ) := by
            have := Finset.le_sup (f := fun i => ‖v i‖₊) (Finset.mem_univ i)
            rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at this
            exact this
          rw [Set.indicator_of_mem (show t ∈ Iio (M : ℝ) from hi.trans_le hiM)]
        · exact bot_le
    _ = C * M := by
        rw [lintegral_indicator_const measurableSet_Iio,
          Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio,
          Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
    _ = C * (⨆ i, ‖v i‖ₑ) := by rw [hM, coe_finset_sup_nnnorm]

/-- **The multiplier inequality for sorted weights given the data**: for monotone weights
`v` and `1 ≤ n₀`,
`E_σ ‖∑ᵢ vᵢ (δ_{x_{σ i}} − ℙₙ)‖_𝓗 ≤ 2 (C maxᵢ |vᵢ| + 2 (∫₀^∞ √#{i : |vᵢ| > t} dt) M)` with
`C = (n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗` and `M = max_{n₀ ≤ K ≤ n} permRadAvg 𝓗 x K`. The level sets of
the positive and negative parts are final and initial segments. -/
theorem unifAvg_supAbs_sorted_le {n : ℕ} (x : Fin n → 𝒳) {v : Fin n → ℝ} (hv : Monotone v)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
      ∑ i, v i * (h (x (σ i)) - empMean x h)) ≤
      2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x * (⨆ i, ‖v i‖ₑ) +
        2 * layerWeight v * ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K) := by
  set C := ((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x with hC
  set M := ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K with hMdef
  set N := levelCount v with hN
  set B : ℝ → ℝ≥0∞ := fun t => (if 1 ≤ N t then C else 0) + ENNReal.ofReal √(N t : ℝ) * (2 * M)
    with hB
  -- the bound at a level for a count `c ≤ N t`
  have hlev : ∀ t c, c ≤ N t → c ≤ n → permPartialSup 𝓗 x c ≤ B t := by
    intro t c hc hcn
    refine (permPartialSup_le 𝓗 x hcn hn₀).trans (add_le_add ?_ ?_)
    · split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | omega
    · rw [mul_comm 2, mul_assoc]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
        (by exact_mod_cast hc))) _
  set vp : Fin n → ℝ := fun i => max (v i) 0 with hvp
  set vn : Fin n → ℝ := fun i => max (-v i) 0 with hvn
  have hp0 : ∀ i, 0 ≤ vp i := fun i => le_max_right _ _
  have hn0 : ∀ i, 0 ≤ vn i := fun i => le_max_right _ _
  have hsplit : ∀ i, v i = vp i - vn i := fun i => by
    simp only [hvp, hvn]
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hnp : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  -- the positive part
  have hpos : (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
      ∑ i, vp i * (h (x (σ i)) - empMean x h)) ≤ ∫⁻ t in Ioi 0, B t := by
    have h1 : ∀ σ : Equiv.Perm (Fin n), (supAbs 𝓗 fun h =>
        ∑ i, vp i * (h (x (σ i)) - empMean x h)) ≤ ∫⁻ t in Ioi 0, supAbs 𝓗 fun h =>
          ∑ i, if t < vp i then h (x (σ i)) - empMean x h else 0 := fun σ =>
      supAbs_sum_mul_le_lintegral 𝓗 vp hp0 (fun h i => h (x (σ i)) - empMean x h)
    refine (unifAvg_mono h1).trans ((unifAvg_lintegral_le (μ := volume.restrict (Ioi 0))
      (fun (σ : Equiv.Perm (Fin n)) (t : ℝ) => supAbs 𝓗 fun h =>
          ∑ i, if t < vp i then h (x (σ i)) - empMean x h else 0)).trans ?_)
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    set c := (Finset.univ.filter fun j => t < v j).card with hc
    have hcn : c ≤ n := (Finset.card_le_univ _).trans (by simp)
    have heq : (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
        ∑ i, if t < vp i then h (x (σ i)) - empMean x h else 0) = permPartialSup 𝓗 x c := by
      rw [← Nat.sub_sub_self hcn, ← unifAvg_supAbs_final_eq]
      congr 1
      funext σ
      congr 1
      funext h
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : t < vp i ↔ t < v i := by
        simp only [hvp, lt_max_iff]
        exact ⟨fun h => h.resolve_right (not_lt.2 ht0.le), Or.inl⟩
      exact if_congr (hiff.trans (lt_iff_le_val_of_monotone hv t i)) rfl rfl
    rw [heq]
    exact hlev t c (hc ▸ card_filter_lt_le_levelCount v t) hcn
  -- the negative part
  have hneg : (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
      ∑ i, vn i * (h (x (σ i)) - empMean x h)) ≤ ∫⁻ t in Ioi 0, B t := by
    have h1 : ∀ σ : Equiv.Perm (Fin n), (supAbs 𝓗 fun h =>
        ∑ i, vn i * (h (x (σ i)) - empMean x h)) ≤ ∫⁻ t in Ioi 0, supAbs 𝓗 fun h =>
          ∑ i, if t < vn i then h (x (σ i)) - empMean x h else 0 := fun σ =>
      supAbs_sum_mul_le_lintegral 𝓗 vn hn0 (fun h i => h (x (σ i)) - empMean x h)
    refine (unifAvg_mono h1).trans ((unifAvg_lintegral_le (μ := volume.restrict (Ioi 0))
      (fun (σ : Equiv.Perm (Fin n)) (t : ℝ) => supAbs 𝓗 fun h =>
          ∑ i, if t < vn i then h (x (σ i)) - empMean x h else 0)).trans ?_)
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    set c := (Finset.univ.filter fun j => v j < -t).card with hc
    have hcn : c ≤ n := (Finset.card_le_univ _).trans (by simp)
    have heq : (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
        ∑ i, if t < vn i then h (x (σ i)) - empMean x h else 0) = permPartialSup 𝓗 x c := by
      unfold permPartialSup
      congr 1
      funext σ
      congr 1
      funext h
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : t < vn i ↔ v i < -t := by
        simp only [hvn, lt_max_iff]
        constructor
        · rintro (h | h)
          · linarith
          · exact absurd h (not_lt.2 ht0.le)
        · intro h; left; linarith
      exact if_congr (hiff.trans (lt_iff_val_lt_of_monotone hv (-t) i)) rfl rfl
    rw [heq]
    exact hlev t c (hc ▸ card_filter_lt_neg_le_levelCount v t) hcn
  have hint : ∫⁻ t in Ioi 0, B t ≤ C * (⨆ i, ‖v i‖ₑ) + layerWeight v * (2 * M) :=
    lintegral_levelCount_le v C (2 * M)
  calc (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
        ∑ i, v i * (h (x (σ i)) - empMean x h))
      ≤ unifAvg fun σ : Equiv.Perm (Fin n) =>
        (supAbs 𝓗 fun h => ∑ i, vp i * (h (x (σ i)) - empMean x h)) +
        (supAbs 𝓗 fun h => ∑ i, vn i * (h (x (σ i)) - empMean x h)) := by
        refine unifAvg_mono fun σ => ?_
        have : (fun h : 𝒳 → ℝ => ∑ i, v i * (h (x (σ i)) - empMean x h)) = fun h =>
            (∑ i, vp i * (h (x (σ i)) - empMean x h)) -
              ∑ i, vn i * (h (x (σ i)) - empMean x h) := by
          funext h
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [hsplit i]; ring
        rw [this]
        exact supAbs_sub_le 𝓗 _ _
    _ ≤ (∫⁻ t in Ioi 0, B t) + ∫⁻ t in Ioi 0, B t := by
        rw [unifAvg_add]
        exact add_le_add hpos hneg
    _ ≤ (C * (⨆ i, ‖v i‖ₑ) + layerWeight v * (2 * M)) +
        (C * (⨆ i, ‖v i‖ₑ) + layerWeight v * (2 * M)) := add_le_add hint hint
    _ = _ := by ring

/-- **The multiplier inequality for fixed weights given the data**: for weights `ξ` summing to
zero, data `x`, any class `𝓗` and `1 ≤ n₀`,
`E_σ ‖∑ᵢ ξᵢ δ_{x_{σ i}}‖_𝓗 ≤ 2 ((n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗 maxᵢ |ξᵢ| +
  2 (∫₀^∞ √#{i : |ξᵢ| > t} dt) max_{n₀ ≤ K ≤ n} permRadAvg 𝓗 x K)`
(the analogue of Lemma 3.7.7, p. 499, with `Zᵢ = δ_{xᵢ} − ℙₙ` fixed, as used in the proof of
Theorem 3.7.13, p. 502). The weights are sorted first (`Tuple.sort`); the uniform permutation
absorbs the reordering. -/
theorem permWeightedSup_le {n : ℕ} (x : Fin n → 𝒳) (ξ : Fin n → ℝ) (hξ : ∑ i, ξ i = 0)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h => ∑ i, ξ i * h (x (σ i))) ≤
      2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x * (⨆ i, ‖ξ i‖ₑ) +
        2 * layerWeight ξ * ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K) := by
  set ρ := Tuple.sort ξ with hρ
  have hv : Monotone (ξ ∘ ρ) := Tuple.monotone_sort ξ
  have heq : (unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
      ∑ i, ξ i * h (x (σ i))) = unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
        ∑ i, (ξ ∘ ρ) i * (h (x (σ i)) - empMean x h) := by
    rw [← unifAvg_comp_perm (Equiv.mulRight ρ⁻¹)]
    congr 1
    funext σ
    congr 1
    funext h
    have hc : ∀ τ : Equiv.Perm (Fin n),
        ∑ i, ξ i * h (x (τ i)) = ∑ i, ξ i * (h (x (τ i)) - empMean x h) := fun τ => by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ, zero_mul, sub_zero]
    rw [hc, ← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [heq]
  refine (unifAvg_supAbs_sorted_le 𝓗 x hv hn₀).trans (le_of_eq ?_)
  have hmax : (⨆ i, ‖(ξ ∘ ρ) i‖ₑ) = ⨆ i, ‖ξ i‖ₑ := Equiv.iSup_comp (g := fun i => ‖ξ i‖ₑ) ρ
  rw [hmax, layerWeight_comp_perm]

/-- Composition with a permutation of the coordinates, as a measurable equivalence of `ℝⁿ`. -/
def compPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp
  measurable_toFun := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  measurable_invFun := measurable_pi_iff.2 fun i => measurable_pi_apply (σ.symm i)

/-- `E_W ‖n^{-1/2} ∑ᵢ (Wᵢ − W̄) δ_{xᵢ}‖_𝓗` for fixed data `x` and weights with law `Q` on `ℝⁿ`:
the conditional mean of the weighted bootstrap process `Ĝₙ` on `𝓗` given the data (§3.7.2,
p. 500). -/
noncomputable def exchSupMean {n : ℕ} (Q : Measure (Fin n → ℝ)) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  ∫⁻ w, supAbs 𝓗 (fun h => (√(n : ℝ))⁻¹ * ∑ i, centeredWeights w i * h (x i)) ∂Q

/-- **The exchangeable multiplier inequality given the data** (proof of Theorem 3.7.13, p. 502,
second display, with the library's constants): for an exchangeable weight law `Q` on `ℝⁿ`,
fixed data `x`, any class `𝓗` and `1 ≤ n₀`, with `ξ = W − W̄`,
`E_W ‖n^{-1/2} ∑ ξᵢ δ_{xᵢ}‖_𝓗 ≤ n^{-1/2} · 2 ((n₀ − 1) ℙₙ‖δₓ − ℙₙ‖_𝓗 E maxᵢ |ξᵢ| +
  2 E(∫₀^∞ √#{i : |ξᵢ| > t} dt) max_{n₀ ≤ K ≤ n} permRadAvg 𝓗 x K)`.
No measurability of `𝓗` is needed. -/
theorem exchSupMean_le {n : ℕ} {Q : Measure (Fin n → ℝ)} (hQ : IsExchangeableLaw Q)
    (x : Fin n → 𝒳) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    exchSupMean 𝓗 Q x ≤ ENNReal.ofReal (√(n : ℝ))⁻¹ *
      (2 * (((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q +
        2 * (∫⁻ w, layerWeight (centeredWeights w) ∂Q) *
          ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = ((n₀ - 1 : ℕ) : ℝ≥0∞) * centeredEnvAvg 𝓗 x := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⨆ K ∈ Finset.Icc n₀ n, permRadAvg 𝓗 x K := ⟨_, rfl⟩
  rw [← hC, ← hM]
  obtain ⟨G, hG⟩ : ∃ G : (Fin n → ℝ) → ℝ≥0∞, G = fun w =>
      supAbs 𝓗 (fun h => ∑ i, centeredWeights w i * h (x i)) := ⟨_, rfl⟩
  have hFc : ∀ w : Fin n → ℝ, supAbs 𝓗 (fun h => (√(n : ℝ))⁻¹ *
      ∑ i, centeredWeights w i * h (x i)) = ENNReal.ofReal (√(n : ℝ))⁻¹ * G w := fun w => by
    rw [supAbs_const_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), hG]
  have hnp : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  have hexch : ∀ σ : Equiv.Perm (Fin n), ∫⁻ w, G w ∂Q = ∫⁻ w, G (w ∘ σ) ∂Q := fun σ => by
    conv_lhs => rw [← hQ σ]
    exact lintegral_map_equiv G (compPermEquiv σ)
  have hperm : ∀ w, (unifAvg fun σ : Equiv.Perm (Fin n) => G (w ∘ σ)) =
      unifAvg fun σ : Equiv.Perm (Fin n) => supAbs 𝓗 fun h =>
        ∑ i, centeredWeights w i * h (x (σ i)) := fun w => by
    rw [← unifAvg_comp_perm (Equiv.inv (Equiv.Perm (Fin n)))]
    congr 1
    funext σ
    rw [hG]
    dsimp only
    congr 1
    funext h
    rw [centeredWeights_comp_perm, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hmaxm : Measurable fun w : Fin n → ℝ => ⨆ i, ‖centeredWeights w i‖ₑ :=
    Measurable.iSup fun i => ((measurable_pi_apply i).comp measurable_centeredWeights).eNorm
  have hlaym : Measurable fun w : Fin n → ℝ => layerWeight (centeredWeights w) :=
    measurable_layerWeight.comp measurable_centeredWeights
  have hGle : ∫⁻ w, G w ∂Q ≤ ∫⁻ w, 2 * (C * (⨆ i, ‖centeredWeights w i‖ₑ) +
      2 * layerWeight (centeredWeights w) * M) ∂Q := by
    have h1 : ∫⁻ w, G w ∂Q = unifAvg fun σ : Equiv.Perm (Fin n) => ∫⁻ w, G (w ∘ σ) ∂Q := by
      simp only [← hexch, unifAvg_const]
    rw [h1]
    refine (unifAvg_lintegral_le (μ := Q)
      (fun (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) => G (w ∘ ⇑σ))).trans
      (lintegral_mono fun w => ?_)
    rw [hperm, hC, hM]
    exact permWeightedSup_le 𝓗 x _ (sum_centeredWeights w) hn₀
  have hint : ∫⁻ w, 2 * (C * (⨆ i, ‖centeredWeights w i‖ₑ) +
      2 * layerWeight (centeredWeights w) * M) ∂Q = 2 * (C * ∫⁻ w, ⨆ i, ‖centeredWeights w i‖ₑ ∂Q +
        2 * (∫⁻ w, layerWeight (centeredWeights w) ∂Q) * M) := by
    have hm1 : Measurable fun w : Fin n → ℝ => C * (⨆ i, ‖centeredWeights w i‖ₑ) :=
      hmaxm.const_mul C
    have hm2 : Measurable fun w : Fin n → ℝ => 2 * layerWeight (centeredWeights w) * M :=
      (hlaym.const_mul 2).mul_const M
    have hm3 : Measurable fun w : Fin n → ℝ => C * (⨆ i, ‖centeredWeights w i‖ₑ) +
        2 * layerWeight (centeredWeights w) * M := hm1.add hm2
    rw [lintegral_const_mul _ hm3, lintegral_add_left hm1,
      lintegral_const_mul _ hmaxm,
      lintegral_mul_const _ (hlaym.const_mul 2), lintegral_const_mul _ hlaym]
  calc exchSupMean 𝓗 Q x = ∫⁻ w, ENNReal.ofReal (√(n : ℝ))⁻¹ * G w ∂Q :=
        lintegral_congr fun w => hFc w
    _ = ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ w, G w ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [← hint]
        exact mul_le_mul_right hGle _

/-- `ℙₙ‖δₓ − ℙₙ‖_𝓗 ≤ 2 ℙₙ‖δₓ‖_𝓗`. -/
theorem centeredEnvAvg_le {n : ℕ} (x : Fin n → 𝒳) : centeredEnvAvg 𝓗 x ≤ 2 * envAvg 𝓗 x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [centeredEnvAvg, envAvg]
  have hmean : (supAbs 𝓗 fun h => empMean x h) ≤ envAvg 𝓗 x := by
    rw [envAvg_eq]
    calc (supAbs 𝓗 fun h => empMean x h)
        = ENNReal.ofReal |(n : ℝ)⁻¹| * supAbs 𝓗 fun h => ∑ j, h (x j) := supAbs_const_mul _ _
      _ ≤ (n : ℝ≥0∞)⁻¹ * ∑ j, supAbs 𝓗 fun h => h (x j) := by
        rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
          ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
        exact mul_le_mul_right (supAbs_sum_le _ _) _
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc centeredEnvAvg 𝓗 x
      ≤ (n : ℝ≥0∞)⁻¹ * ∑ j : Fin n, ((supAbs 𝓗 fun h => h (x j)) + envAvg 𝓗 x) := by
        refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
        exact (supAbs_sub_le 𝓗 _ _).trans (add_le_add le_rfl hmean)
    _ = envAvg 𝓗 x + envAvg 𝓗 x := by
        rw [Finset.sum_add_distrib, mul_add, ← envAvg_eq, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _), one_mul]
    _ = 2 * envAvg 𝓗 x := (two_mul _).symm

end LayerCake

end EmpiricalProcess
