/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import DependentEmpiricalProcess.MixingMaximal
import EmpiricalProcess.Entropy.Haussler

/-!
# Uniform entropy in `L₁`, and the levels of the chaining

* `HasUniformL1Entropy f F N`: for every finite measure `R` and every `j`, the index set splits into `N j` cells on which
  the `L₁(R)` distances are at most `2 ^ (-j) ∫ F dR`.
* `hasUniformL1Entropy_of_lpPackingNumber_le`: a sufficient condition by packing numbers. For VC subgraph classes, see
  `exists_hasUniformL1Entropy_of_isVCSubgraph` in `DependentEmpiricalProcess.EntropyDonsker`.
* `HasUniformL1Entropy.exists_monotone`: the numbers of cells can be taken increasing.
* `HasUniformL1Entropy.levels`, `HasUniformL1Entropy.levelsZero`: the approximations that the maximal inequality uses.
-/

open MeasureTheory ProbabilityTheory Set EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {T : Type*}

/-- **Uniform entropy in `L₁`** with an envelope `F`: for every finite measure `R` and every `j`, the index set splits
into `N j` cells on which the `L₁(R)` distances are at most `2 ^ (-j) ∫ F dR`. -/
def HasUniformL1Entropy (f : T → 𝒳 → ℝ) (F : 𝒳 → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ (j : ℕ) (R : Measure 𝒳), IsFiniteMeasure R → Integrable F R →
    ∃ c : T → Fin (N j), ∀ s t, c s = c t → ∫ x, |f s x - f t x| ∂R ≤ (∫ x, F x ∂R) / 2 ^ j

/-- The entropy number at level `j`. -/
noncomputable def entropyNumber (N : ℕ → ℕ) (j : ℕ) : ℝ := 1 + Real.log (2 * (N j : ℝ) ^ 2)

theorem one_le_entropyNumber (N : ℕ → ℕ) (j : ℕ) : 1 ≤ entropyNumber N j := by
  have : (0 : ℝ) ≤ Real.log (2 * (N j : ℝ) ^ 2) := by exact_mod_cast Real.log_natCast_nonneg (2 * N j ^ 2)
  rw [entropyNumber]; linarith

theorem monotone_entropyNumber {N : ℕ → ℕ} (hN : Monotone N) : Monotone (entropyNumber N) := fun i j hij => by
  rcases Nat.eq_zero_or_pos (N i) with h | h
  · rw [show entropyNumber N i = 1 by simp [entropyNumber, h]]; exact one_le_entropyNumber N j
  · have h1 : (0 : ℝ) < N i := by exact_mod_cast h
    have h2 : (N i : ℝ) ≤ N j := by exact_mod_cast hN hij
    rw [entropyNumber, entropyNumber]
    gcongr

variable {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ} {N : ℕ → ℕ}

/-- The class restricted to a measurable set. -/
theorem HasUniformL1Entropy.indicator (h : HasUniformL1Entropy f F N) {A : Set 𝒳} (hA : MeasurableSet A) :
    HasUniformL1Entropy (fun t => A.indicator (f t)) (A.indicator F) N := fun j R _ hF => by
  obtain ⟨c, hc⟩ := h j (R.restrict A) inferInstance ((integrable_indicator_iff hA).1 hF)
  refine ⟨c, fun s t hst => ?_⟩
  rw [integral_indicator hA]
  refine le_trans (le_of_eq ?_) (hc s t hst)
  rw [← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

/-- Multiplication by a constant. -/
theorem HasUniformL1Entropy.const_mul (h : HasUniformL1Entropy f F N) {a : ℝ} (ha : 0 < a) :
    HasUniformL1Entropy (fun t x => a * f t x) (fun x => a * F x) N := fun j R hR hF => by
  have hF' : Integrable F R := by
    refine (hF.const_mul a⁻¹).congr (.of_forall fun x => ?_)
    simp only; rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  obtain ⟨c, hc⟩ := h j R hR hF'
  refine ⟨c, fun s t hst => ?_⟩
  simp only [← mul_sub, abs_mul, abs_of_pos ha]
  rw [integral_const_mul, integral_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc s t hst) ha.le

/-- A larger envelope. -/
theorem HasUniformL1Entropy.mono_envelope (h : HasUniformL1Entropy f F N) {G : 𝒳 → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hFG : ∀ x, F x ≤ G x) : HasUniformL1Entropy f G N := fun j R hR hG => by
  have hFi : Integrable F R := hG.mono' hF.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hFG x)
  obtain ⟨c, hc⟩ := h j R hR hFi
  exact ⟨c, fun s t hst => (hc s t hst).trans (div_le_div_of_nonneg_right (integral_mono hFi hG hFG) (by positivity))⟩

/-- A change of the index set. -/
theorem HasUniformL1Entropy.comp (h : HasUniformL1Entropy f F N) {T' : Type*} (φ : T' → T) :
    HasUniformL1Entropy (fun t => f (φ t)) F N := fun j R hR hF => by
  obtain ⟨c, hc⟩ := h j R hR hF
  exact ⟨fun t => c (φ t), fun s t => hc _ _⟩

/-- At finite families of points. -/
theorem HasUniformL1Entropy.uniformlyPartitioned (h : HasUniformL1Entropy f F N) (hf : ∀ t, Measurable (f t))
    (hF : Measurable F) (j : ℕ) : UniformlyPartitioned f F (N j) (1 / 2 ^ j) := fun ι s p => by
  have hi : ∀ g : 𝒳 → ℝ, Measurable g → ∀ i, Integrable g (Measure.dirac (p i)) := fun g hg i =>
    (integrable_const (g (p i))).congr (by
      rw [Filter.EventuallyEq, ae_dirac_iff (measurableSet_eq_fun measurable_const hg)])
  have hsum : ∀ g : 𝒳 → ℝ, Measurable g → ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (p i)) = ∑ i ∈ s, g (p i) := fun g hg => by
    rw [integral_finsetSum_measure fun i _ => hi g hg i]
    exact Finset.sum_congr rfl fun i _ => integral_dirac' _ _ hg.stronglyMeasurable
  obtain ⟨c, hc⟩ := h j (∑ i ∈ s, Measure.dirac (p i)) inferInstance (integrable_finsetSum_measure.2 fun i _ => hi F hF i)
  refine ⟨c, fun u v huv => ?_⟩
  have h1 := hc u v huv
  rw [hsum _ hF, hsum (fun x => |f u x - f v x|) (continuous_abs.measurable.comp ((hf u).sub (hf v)))] at h1
  rwa [one_div_mul_eq_div]

/-- **Uniform entropy from packing numbers** in `L₁`, uniformly over the probability measures. -/
theorem hasUniformL1Entropy_of_lpPackingNumber_le {𝓕 : Set (𝒳 → ℝ)} (hfm : ∀ g ∈ 𝓕, Measurable g)
    (hfF : ∀ g ∈ 𝓕, ∀ x, |g x| ≤ F x) (hN1 : ∀ j, 1 ≤ N j)
    (hN : ∀ (j : ℕ) (R : Measure 𝒳), IsProbabilityMeasure R → Integrable F R → 0 < ∫ x, F x ∂R →
      lpPackingNumber 1 R (ENNReal.ofReal ((∫ x, F x ∂R) / 2 ^ (j + 1))) 𝓕 ≤ N j) :
    HasUniformL1Entropy (fun g : 𝓕 => (g : 𝒳 → ℝ)) F N := fun j R hR hFi => by
  classical
  have hNn : Nonempty (Fin (N j)) := ⟨⟨0, hN1 j⟩⟩
  have hgi : ∀ g : 𝓕, Integrable (g : 𝒳 → ℝ) R := fun g =>
    hFi.mono' (hfm _ g.2).aestronglyMeasurable (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hfF _ g.2 x)
  rcases isEmpty_or_nonempty 𝓕 with h𝓕 | ⟨⟨g₀⟩⟩
  · exact ⟨fun g => isEmptyElim g, fun g => isEmptyElim g⟩
  have hF0 : ∀ x, 0 ≤ F x := fun x => (abs_nonneg _).trans (hfF _ g₀.2 x)
  have hI0 : 0 ≤ ∫ x, F x ∂R := integral_nonneg hF0
  rcases hI0.eq_or_lt with hI | hI
  · refine ⟨fun _ => Classical.arbitrary _, fun s t _ => ?_⟩
    have h1 : F =ᵐ[R] 0 := (integral_eq_zero_iff_of_nonneg hF0 hFi).1 hI.symm
    have h2 : ∫ x, |(s : 𝒳 → ℝ) x - (t : 𝒳 → ℝ) x| ∂R = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1] with x hx
      have h3 := hfF _ s.2 x; have h4 := hfF _ t.2 x
      rw [hx, Pi.zero_apply] at h3 h4
      rw [abs_nonpos_iff.1 h3, abs_nonpos_iff.1 h4]; simp
    rw [h2, ← hI]; simp
  -- normalization
  have hRne : R ≠ 0 := fun h => by rw [h, integral_zero_measure] at hI; exact lt_irrefl _ hI
  have hRu : R univ ≠ 0 := fun h => hRne (Measure.measure_univ_eq_zero.1 h)
  set r := (R univ)⁻¹ with hr
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 hRu)
  have hprob : IsProbabilityMeasure (r • R) := ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hRu (measure_ne_top _ _)]⟩
  have hint : ∀ g : 𝒳 → ℝ, ∫ x, g x ∂(r • R) = r.toReal * ∫ x, g x ∂R := fun g => integral_smul_measure g r
  have hrt : r ≠ ∞ := ENNReal.inv_ne_top.2 hRu
  have hpos : 0 < ∫ x, F x ∂(r • R) := by rw [hint]; positivity
  obtain ⟨S, hS, hSN, hnet⟩ := exists_finset_net_card_le_of_lpPackingNumber_le
    (hN j (r • R) hprob (hFi.smul_measure hrt) hpos)
  choose! net hnetS hnetd using hnet
  obtain ⟨e⟩ : Nonempty (S ↪ Fin (N j)) := Function.Embedding.nonempty_of_card_le (by simpa using hSN)
  refine ⟨fun g => e ⟨net g, hnetS g g.2⟩, fun s t hst => ?_⟩
  have h1 : net s = net t := congrArg Subtype.val (e.injective hst)
  have hdi : ∀ g g' : 𝓕, Integrable (fun x => |(g : 𝒳 → ℝ) x - (g' : 𝒳 → ℝ) x|) R := fun g g' => ((hgi g).sub (hgi g')).abs
  have hd : ∀ g : 𝓕, ∫ x, |(g : 𝒳 → ℝ) x - net g x| ∂R ≤ (∫ x, F x ∂R) / 2 ^ (j + 1) := fun g => by
    have h2 := hnetd g g.2
    have h3 : eLpNorm ((g : 𝒳 → ℝ) - net g) 1 (r • R) = ENNReal.ofReal (∫ x, |(g : 𝒳 → ℝ) x - net g x| ∂(r • R)) := by
      rw [eLpNorm_one_eq_lintegral_eNorm
        ((hfm _ g.2).sub (hfm _ (hS (hnetS g g.2)))).aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal ((hdi g ⟨net g, hS (hnetS g g.2)⟩).smul_measure hrt)
        (.of_forall fun _ => abs_nonneg _)]
      exact lintegral_congr fun x => Real.eNorm_eq_ofReal_abs _
    rw [h3, ENNReal.ofReal_le_ofReal_iff (by positivity), hint, hint, mul_div_assoc] at h2
    exact le_of_mul_le_mul_left h2 hr0
  have hsi := hgi s; have hti := hgi t
  have hni := hgi ⟨net t, hS (hnetS t t.2)⟩
  calc ∫ x, |(s : 𝒳 → ℝ) x - (t : 𝒳 → ℝ) x| ∂R
      ≤ ∫ x, (|(s : 𝒳 → ℝ) x - net s x| + |(t : 𝒳 → ℝ) x - net t x|) ∂R := by
        rw [h1]
        refine integral_mono (hsi.sub hti).abs ((hsi.sub hni).abs.add (hti.sub hni).abs) fun x => ?_
        change |(s : 𝒳 → ℝ) x - (t : 𝒳 → ℝ) x| ≤ |(s : 𝒳 → ℝ) x - net t x| + |(t : 𝒳 → ℝ) x - net t x|
        rw [abs_sub_comm ((t : 𝒳 → ℝ) x)]
        exact abs_sub_le _ _ _
    _ ≤ (∫ x, F x ∂R) / 2 ^ (j + 1) + (∫ x, F x ∂R) / 2 ^ (j + 1) := by
        rw [integral_add (hdi s ⟨net s, hS (hnetS s s.2)⟩) (hdi t ⟨net t, hS (hnetS t t.2)⟩)]
        exact add_le_add (hd s) (hd t)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-! ### Levels -/

section Levels

variable {Q : Measure 𝒳} [IsFiniteMeasure Q]

theorem HasUniformL1Entropy.exists_center [Nonempty T] (h : HasUniformL1Entropy f F N) (hFi : Integrable F Q) (j : ℕ) :
    ∃ (c : T → Fin (N j)) (r : Fin (N j) → T), ∀ t, ∫ x, |f t x - f (r (c t)) x| ∂Q ≤ (∫ x, F x ∂Q) / 2 ^ j := by
  obtain ⟨c, hc⟩ := h j Q inferInstance hFi
  exact ⟨c, Function.invFun c, fun t => hc _ _ (Function.invFun_eq (f := c) ⟨t, rfl⟩).symm⟩

omit [IsFiniteMeasure Q] in
/-- One level. -/
theorem isLevel_of_hasUniformL1Entropy (h : HasUniformL1Entropy f F N) (hf : ∀ t, Measurable (f t)) (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) {j : ℕ} (c : T → Fin (N j)) (r : Fin (N j) → T)
    (hc : ∀ t, ∫ x, |f t x - f (r (c t)) x| ∂Q ≤ (∫ x, F x ∂Q) / 2 ^ j) :
    IsLevel Q (fun x => 2 * F x) (fun t x => |f t x - f (r (c t)) x|) ((∫ x, 2 * F x ∂Q) / 2 ^ j) (entropyNumber N j) where
  measurable t := continuous_abs.measurable.comp ((hf t).sub (hf _))
  nonneg _ _ := abs_nonneg _
  le_envelope t x := (abs_sub _ _).trans (by linarith [hfF t x, hfF (r (c t)) x])
  integral_le t := (hc t).trans (by
    have := integral_nonneg hF0 (μ := Q)
    rw [integral_const_mul]; gcongr; linarith)
  exists_partition := by
    refine ⟨N j * N j, 1 / 2 ^ j, by positivity, by rw [one_div_mul_eq_div], by rw [entropyNumber, sq]; push_cast; rfl,
      fun ι s p => ?_⟩
    obtain ⟨c', hc'⟩ := h.uniformlyPartitioned hf hF j ι s p
    refine ⟨fun t => finProdFinEquiv (c t, c' t), fun u v huv => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (finProdFinEquiv.injective huv)
    simp only at h1 h2
    calc ∑ i ∈ s, abs (|f u (p i) - f (r (c u)) (p i)| - |f v (p i) - f (r (c v)) (p i)|)
        ≤ ∑ i ∈ s, |f u (p i) - f v (p i)| := Finset.sum_le_sum fun i _ => by
          rw [h1]
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
          congr 1; ring
      _ ≤ 1 / 2 ^ j * ∑ i ∈ s, F (p i) := hc' u v h2
      _ ≤ 1 / 2 ^ j * ∑ i ∈ s, 2 * F (p i) := by
          gcongr with i; linarith [hF0 (p i)]

/-- **Levels from uniform entropy**, starting at level `k`. -/
theorem HasUniformL1Entropy.levels [Nonempty T] (h : HasUniformL1Entropy f F N) (hf : ∀ t, Measurable (f t)) (hF : Measurable F)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F Q) (k : ℕ) :
    Nonempty (ChainingLevels Q f (fun x => 2 * F x) ((∫ x, 2 * F x ∂Q) / 2 ^ k) fun j => entropyNumber N (j + k)) := by
  choose c r hc using h.exists_center hFi
  exact ⟨{
    N := fun j => N (j + k)
    cell := fun j => c (j + k)
    center := fun j u => f (r (j + k) u)
    err := fun j t x => |f t x - f (r (j + k) (c (j + k) t)) x|
    measurable_center := fun j u => hf _
    abs_sub_le := fun j t x => le_rfl
    isLevel := fun j => by
      have := isLevel_of_hasUniformL1Entropy h hf hF hfF hF0 (c (j + k)) (r (j + k)) (hc (j + k))
      rwa [pow_add, mul_comm ((2 : ℝ) ^ j), ← div_div] at this
    log_le := fun j => le_rfl }⟩

/-- **Levels from uniform entropy**, with the zero function at the first level. -/
theorem HasUniformL1Entropy.levelsZero [Nonempty T] (h : HasUniformL1Entropy f F N) (hf : ∀ t, Measurable (f t))
    (hF : Measurable F) (hfF : ∀ t x, |f t x| ≤ F x) (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F Q) :
    ∃ C : ChainingLevels Q f (fun x => 2 * F x) (∫ x, 2 * F x ∂Q) (entropyNumber N), ∀ u x, C.center 0 u x = 0 := by
  choose c r hc using h.exists_center hFi
  have hI := integral_nonneg hF0 (μ := Q)
  refine ⟨{
    N := N
    cell := c
    center := fun j u x => if j = 0 then 0 else f (r j u) x
    err := fun j t x => if j = 0 then F x else |f t x - f (r j (c j t)) x|
    measurable_center := fun j u => by
      split_ifs
      · exact measurable_const
      · exact hf _
    abs_sub_le := fun j t x => by
      split_ifs
      · rw [sub_zero]; exact hfF t x
      · exact le_rfl
    isLevel := fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · simp only [ite_true, pow_zero, div_one]
        exact {
          measurable := fun _ => hF
          nonneg := fun _ => hF0
          le_envelope := fun _ x => by linarith [hF0 x]
          integral_le := fun _ => by rw [integral_const_mul]; linarith
          exists_partition := by
            have hN0 := (c 0 (Classical.arbitrary T)).pos
            refine ⟨N 0, 0, le_rfl, by rw [zero_mul, integral_const_mul]; linarith, ?_, fun ι s p =>
              ⟨fun _ => ⟨0, hN0⟩, fun _ _ _ => by simp⟩⟩
            have h1 : (1 : ℝ) ≤ N 0 := by exact_mod_cast hN0
            rw [entropyNumber]; gcongr; nlinarith }
      · simp only [hj, ite_false]
        exact isLevel_of_hasUniformL1Entropy h hf hF hfF hF0 (c j) (r j) (hc j)
    log_le := fun j => le_rfl }, fun u x => by simp⟩

end Levels

/-- The number of combinations of cells, or of brackets, up to level `j`. -/
def cumulativeCard (N : ℕ → ℕ) (j : ℕ) : ℕ := ∏ i ∈ Finset.range (j + 1), N i

theorem monotone_cumulativeCard {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) : Monotone (cumulativeCard N) :=
  monotone_nat_of_le_succ fun j => by
    rw [cumulativeCard, cumulativeCard, Finset.prod_range_succ _ (j + 1)]
    exact Nat.le_mul_of_pos_right _ (hN _)

theorem le_cumulativeCard {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) (j : ℕ) : N j ≤ cumulativeCard N j := by
  rw [cumulativeCard, Finset.prod_range_succ]
  exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i _ => hN i)

theorem one_le_cumulativeCard {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) (j : ℕ) : 1 ≤ cumulativeCard N j :=
  (hN j).trans (le_cumulativeCard hN j)

theorem entropyNumber_cumulativeCard_le {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j) (j : ℕ) :
    entropyNumber (cumulativeCard N) j ≤ ∑ i ∈ Finset.range (j + 1), entropyNumber N i := by
  have hN0 : ∀ j, (0 : ℝ) < N j := fun j => by exact_mod_cast hN j
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h1 : ∀ (N : ℕ → ℕ) j, (0 : ℝ) < N j → entropyNumber N j = 1 + Real.log 2 + 2 * Real.log (N j) := fun N j h => by
    rw [entropyNumber, Real.log_mul two_ne_zero (by positivity), Real.log_pow]; push_cast; ring
  rw [h1 _ j (by exact_mod_cast one_le_cumulativeCard hN j), Finset.sum_congr rfl fun i _ => h1 N i (hN0 i), Finset.sum_add_distrib,
    ← Finset.mul_sum, cumulativeCard, Nat.cast_prod, Real.log_prod fun i _ => (hN0 i).ne', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have : 0 ≤ (j : ℝ) * (1 + Real.log 2) := by positivity
  linarith

/-- The entropy condition for the combinations of brackets. -/
theorem summable_sqrt_entropyNumber_cumulativeCard {N : ℕ → ℕ} (hN : ∀ j, 1 ≤ N j)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    Summable fun j => √(entropyNumber (cumulativeCard N) j / 2 ^ j) := by
  have hr1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hr0 : 0 ≤ (√2)⁻¹ := by positivity
  have hg : Summable fun m : ℕ => ‖(√2)⁻¹ ^ m‖ := by
    simp only [norm_pow, Real.norm_of_nonneg hr0]; exact summable_geometric_of_lt_one hr0 hr1
  have hs' : Summable fun j => ‖√(entropyNumber N j / 2 ^ j)‖ := by
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hsum
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) (summable_norm_sum_mul_range_of_summable_norm hs' hg)
  have he : ∀ i, 0 ≤ entropyNumber N i := fun i => zero_le_one.trans (one_le_entropyNumber N i)
  have h2 : ∀ m : ℕ, √((2 : ℝ) ^ m) = √2 ^ m := fun m => by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt zero_le_two]
  have h3 : ∀ s : Finset ℕ, √(∑ i ∈ s, entropyNumber N i) ≤ ∑ i ∈ s, √(entropyNumber N i) := fun s => by
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
    calc ∑ i ∈ s, entropyNumber N i = ∑ i ∈ s, √(entropyNumber N i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (he i)).symm
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _
  refine le_trans ?_ (Real.le_norm_self _)
  calc √(entropyNumber (cumulativeCard N) j / 2 ^ j)
      ≤ √((∑ i ∈ Finset.range (j + 1), entropyNumber N i) / 2 ^ j) := Real.sqrt_le_sqrt (by
        gcongr; exact entropyNumber_cumulativeCard_le hN j)
    _ = √(∑ i ∈ Finset.range (j + 1), entropyNumber N i) / √2 ^ j := by
        rw [Real.sqrt_div (Finset.sum_nonneg fun i _ => he i), h2]
    _ ≤ (∑ i ∈ Finset.range (j + 1), √(entropyNumber N i)) / √2 ^ j := by gcongr; exact h3 _
    _ = _ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h4 : √2 ^ j = √2 ^ i * √2 ^ (j - i) := by rw [← pow_add]; congr 1; omega
        rw [Real.sqrt_div (he i), h2, h4, inv_pow]; field_simp

/-- Uniform entropy with numbers of cells that increase with the level. -/
theorem HasUniformL1Entropy.exists_monotone {f : T → 𝒳 → ℝ} {F : 𝒳 → ℝ} {N : ℕ → ℕ} (h : HasUniformL1Entropy f F N)
    (hsum : Summable fun j => √(entropyNumber N j / 2 ^ j)) :
    ∃ N' : ℕ → ℕ, Monotone N' ∧ HasUniformL1Entropy f F N' ∧ Summable fun j => √(entropyNumber N' j / 2 ^ j) := by
  have hN1 : ∀ j, 1 ≤ N j + 1 := fun _ => by omega
  refine ⟨cumulativeCard fun i => N i + 1, monotone_cumulativeCard hN1, fun j R hR hF => ?_,
    summable_sqrt_entropyNumber_cumulativeCard hN1 ?_⟩
  · obtain ⟨c, hc⟩ := h j R hR hF
    have hle : N j ≤ cumulativeCard (fun i => N i + 1) j := (Nat.le_succ _).trans (le_cumulativeCard hN1 j)
    exact ⟨fun t => Fin.castLE hle (c t), fun s t hst => hc s t (Fin.castLE_injective hle hst)⟩
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun j => ?_) (hsum.mul_left 2)
  have h1 : entropyNumber (fun i => N i + 1) j ≤ 4 * entropyNumber N j := by
    have hl2 := Real.log_two_lt_d9
    have hl20 := Real.log_two_gt_d9
    rcases Nat.eq_zero_or_pos (N j) with h | h
    · simp only [entropyNumber, h]; norm_num; linarith
    · have h0 : (1 : ℝ) ≤ N j := by exact_mod_cast h
      have h2 : Real.log ((N j : ℝ) + 1) ≤ Real.log 2 + Real.log (N j) := by
        rw [← Real.log_mul two_ne_zero (by positivity)]; exact Real.log_le_log (by positivity) (by linarith)
      have h3 : 0 ≤ Real.log (N j) := Real.log_nonneg h0
      simp only [entropyNumber]
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul two_ne_zero (by positivity), Real.log_pow, Real.log_pow]
      push_cast; linarith
  calc √(entropyNumber (fun i => N i + 1) j / 2 ^ j) ≤ √(4 * (entropyNumber N j / 2 ^ j)) :=
        Real.sqrt_le_sqrt (by rw [mul_div_assoc']; gcongr)
    _ = 2 * √(entropyNumber N j / 2 ^ j) := by
        rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]

end DependentEmpiricalProcess
