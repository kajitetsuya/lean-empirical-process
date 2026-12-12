/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.UlamTight
import EmpiricalProcess.Probability.BorellTISSharp
import EmpiricalProcess.Donsker.Uniform

/-!
# Expected intrinsic Gaussian moduli

The expectation step in van der Vaart and Wellner (2023), Theorem 2.8.2,
pp. 260–261, uses Gaussian concentration to upgrade a uniform probability
modulus. Tight path laws give separable supports, allowing countable norming
families without countability of the original index set.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem lipschitz_ciSup_real {E H : Type*} [MetricSpace E] [Nonempty H]
    (f : H → E → ℝ) {K : ℝ≥0} (hLip : ∀ i, LipschitzWith K (f i))
    (hBdd : ∀ x, BddAbove (range fun i => f i x)) :
    LipschitzWith K (fun x => ⨆ i, f i x) := by
  have hxy : ∀ x y, (⨆ i, f i x) ≤ (⨆ i, f i y) + K * dist x y := by
    intro x y
    apply ciSup_le
    intro i
    have hi := (hLip i).dist_le_mul x y
    rw [Real.dist_eq] at hi
    have hiy := le_ciSup (hBdd y) i
    have hia := (abs_le.1 hi).2
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have h1 := hxy x y
  have h2 := hxy y x
  rw [dist_comm y x] at h2
  constructor <;> linarith

private theorem exists_countable_lipschitz_norming {E H : Type*}
    [MetricSpace E] [Nonempty H] {S : Set E} (hS : TopologicalSpace.IsSeparable S)
    (f : H → E → ℝ) {K : ℝ≥0} (hLip : ∀ i, LipschitzWith K (f i))
    (hBdd : ∀ x, BddAbove (range fun i => f i x)) :
    ∃ B : Set H, B.Countable ∧ B.Nonempty ∧
      ∀ x ∈ S, (⨆ i, f i x) = ⨆ i : B, f i.1 x := by
  classical
  obtain ⟨D, hDc, hSD⟩ := hS
  have : Countable D := hDc.to_subtype
  have hap : ∀ (d : D) (n : ℕ), ∃ i : H,
      (⨆ j, f j d.1) - 1 / ((n : ℝ) + 1) < f i d.1 := by
    intro d n
    apply exists_lt_of_lt_ciSup
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose k hk using hap
  let i₀ : H := Classical.choice inferInstance
  let B : Set H := insert i₀ (range fun p : D × ℕ => k p.1 p.2)
  have hBc : B.Countable := (countable_range _).insert i₀
  have hBne : B.Nonempty := ⟨i₀, Or.inl rfl⟩
  have : Nonempty B := hBne.to_subtype
  have hkmem : ∀ (d : D) (n : ℕ), k d n ∈ B := fun d n =>
    Or.inr ⟨(d, n), rfl⟩
  have hBb : ∀ x, BddAbove (range fun i : B => f i.1 x) := by
    intro x
    apply (hBdd x).mono
    rintro y ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  have hle : ∀ x, (⨆ i : B, f i.1 x) ≤ ⨆ i, f i x :=
    fun x => ciSup_le fun i => le_ciSup (hBdd x) i.1
  have heD : EqOn (fun x => ⨆ i : B, f i.1 x) (fun x => ⨆ i, f i x) D := by
    intro x hx
    apply le_antisymm (hle x)
    have hlim : Tendsto (fun n : ℕ => (⨆ i, f i x) - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (⨆ i, f i x)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply le_of_tendsto' hlim
    intro n
    exact (hk ⟨x, hx⟩ n).le.trans (le_ciSup (hBb x) ⟨k ⟨x, hx⟩ n, hkmem ⟨x, hx⟩ n⟩)
  have hc := heD.closure (lipschitz_ciSup_real (fun i : B => f i.1)
    (fun i => hLip i.1) hBb).continuous (lipschitz_ciSup_real f hLip hBdd).continuous
  exact ⟨B, hBc, hBne, fun x hx => (hc (hSD hx)).symm⟩

private theorem lipschitz_abs_pair {T : Type*} (s t : T) :
    LipschitzWith 2 (fun z : LInf T => |z s - z t|) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq]
  have hs := abs_apply_sub_le z w s
  have ht := abs_apply_sub_le z w t
  have he : (z s - z t) - (w s - w t) = (z s - w s) - (z t - w t) := by ring
  calc abs (|z s - z t| - |w s - w t|) ≤ |(z s - z t) - (w s - w t)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ 2 * dist z w := by
      rw [he, dist_eq_norm]
      exact (abs_sub _ _).trans (by linarith)

private theorem abs_pair_le_norm {T : Type*} (s t : T) (z : LInf T) :
    |z s - z t| ≤ 2 * ‖z‖ :=
  (abs_sub _ _).trans (by linarith [abs_apply_le_norm z s, abs_apply_le_norm z t])

private theorem lInfModulus_ne_top {T : Type*} (ρ : T → T → ℝ≥0∞)
    (δ : ℝ≥0∞) (z : LInf T) : lInfModulus ρ δ z ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  exact iSup₂_le fun s t => iSup_le fun _ => ENNReal.ofReal_le_ofReal (abs_pair_le_norm s t z)

private theorem real_modulus_eq_ciSup {T : Type*} (ρ : T → T → ℝ≥0∞) (δ : ℝ≥0∞)
    [Nonempty {p : T × T // ρ p.1 p.2 < δ}] (z : LInf T) :
    (lInfModulus ρ δ z).toReal =
      ⨆ p : {p : T × T // ρ p.1 p.2 < δ}, |z p.1.1 - z p.1.2| := by
  classical
  let U := {p : T × T // ρ p.1 p.2 < δ}
  have hb : BddAbove (range fun p : U => |z p.1.1 - z p.1.2|) := by
    refine ⟨2 * ‖z‖, ?_⟩
    rintro y ⟨p, rfl⟩
    exact abs_pair_le_norm _ _ _
  have he : lInfModulus ρ δ z = ENNReal.ofReal (⨆ p : U, |z p.1.1 - z p.1.2|) := by
    apply le_antisymm
    · refine iSup₂_le fun s t => iSup_le fun hst => ?_
      exact ENNReal.ofReal_le_ofReal (le_ciSup hb ⟨(s, t), hst⟩)
    · rw [ENNReal.ofReal_le_iff_le_toReal (lInfModulus_ne_top ρ δ z)]
      apply ciSup_le
      intro p
      apply (ENNReal.ofReal_le_iff_le_toReal (lInfModulus_ne_top ρ δ z)).1
      exact le_iSup₂_of_le p.1.1 p.1.2 (le_iSup_of_le p.2 le_rfl)
  have hn : 0 ≤ ⨆ p : U, |z p.1.1 - z p.1.2| := by
    let p : U := Classical.choice inferInstance
    exact (abs_nonneg _).trans (le_ciSup hb p)
  rw [he, ENNReal.toReal_ofReal hn]

private theorem isGaussianProcess_pair {T : Type*} {ν : Measure (LInf T)}
    (hG : IsGaussianProcess (fun t (z : LInf T) => z t) ν) :
    IsGaussianProcess (fun p : T × T => fun z : LInf T => z p.1 - z p.2) ν := by
  classical
  apply hG.of_isGaussianProcess
  intro p
  let I : Finset T := {p.1, p.2}
  let a : I := ⟨p.1, by simp [I]⟩
  let b : I := ⟨p.2, by simp [I]⟩
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) a -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) b
  exact ⟨I, L, fun z => rfl⟩

private theorem gaussian_modulus_integrable_tail {T : Type*} {ν : Measure (LInf T)}
    (hG : IsGaussianProcess (fun t (z : LInf T) => z t) ν)
    (hTight : IsTightMeasureSet {ν}) (ρ : T → T → ℝ≥0∞) {δ : ℝ} (_hδ : 0 < δ)
    (hVar : ∀ s t, ρ s t < ENNReal.ofReal δ →
      Var[fun z : LInf T => z s - z t; ν] ≤ δ ^ 2) :
    Integrable (fun z => (lInfModulus ρ (ENNReal.ofReal δ) z).toReal) ν ∧
      ∀ u : ℝ, 0 ≤ u → ν {z | u ≤ |(lInfModulus ρ (ENNReal.ofReal δ) z).toReal -
        ∫ w, (lInfModulus ρ (ENNReal.ofReal δ) w).toReal ∂ν|} ≤
          ENNReal.ofReal (2 * Real.exp (-(u ^ 2 / (2 * δ ^ 2)))) := by
  classical
  have : IsProbabilityMeasure ν := hG.isProbabilityMeasure
  let U := {p : T × T // ρ p.1 p.2 < ENNReal.ofReal δ}
  by_cases hU : Nonempty U
  · have : Nonempty U := hU
    obtain ⟨S, hSm, hSs, hSν⟩ :=
      exists_measurableSet_isSeparable_measure_compl_eq_zero_of_isTightMeasureSet hTight
    let f : U → LInf T → ℝ := fun p z => |z p.1.1 - z p.1.2|
    have hBdd : ∀ z, BddAbove (range fun p : U => f p z) := by
      intro z
      refine ⟨2 * ‖z‖, ?_⟩
      rintro y ⟨p, rfl⟩
      exact abs_pair_le_norm _ _ _
    obtain ⟨B, hBc, hBne, hEq⟩ := exists_countable_lipschitz_norming hSs f
      (fun p => lipschitz_abs_pair p.1.1 p.1.2) hBdd
    have : Countable B := hBc.to_subtype
    have : Nonempty B := hBne.to_subtype
    let X : B → LInf T → ℝ := fun b z => z b.1.1.1 - z b.1.1.2
    have hX : IsGaussianProcess X ν :=
      (isGaussianProcess_pair hG).comp_right (fun b : B => b.1.1)
    have hv : ∀ b, Var[X b; ν] ≤ δ ^ 2 := fun b => hVar _ _ b.1.2
    have hxb : ∀ᵐ z ∂ν, BddAbove (range fun b : B => |X b z|) := by
      apply ae_of_all
      intro z
      refine ⟨2 * ‖z‖, ?_⟩
      rintro y ⟨b, rfl⟩
      exact abs_pair_le_norm _ _ _
    have hInt := BorellTIS.integrable_iSup_abs_of_ae_bddAbove hX hv hxb
    have he : ∀ᵐ z ∂ν, (lInfModulus ρ (ENNReal.ofReal δ) z).toReal = ⨆ b : B, |X b z| := by
      filter_upwards [show ∀ᵐ z ∂ν, z ∈ S from (ae_iff.2 hSν)] with z hz
      rw [real_modulus_eq_ciSup]
      exact hEq z hz
    refine ⟨hInt.congr (he.mono fun z hz => hz.symm), fun u hu => ?_⟩
    have hTail := BorellTISSharp.measure_le_abs_iSup_abs_sub_le_sharp hX hv hxb hu
    have hmean := integral_congr_ae he
    refine (measure_congr ?_).trans_le hTail
    filter_upwards [he] with z hz
    simp only [hz, hmean]
  · have hz : ∀ z : LInf T, lInfModulus ρ (ENNReal.ofReal δ) z = 0 := by
      intro z
      apply le_antisymm (iSup₂_le fun s t => iSup_le fun hst => ?_) bot_le
      exact False.elim (hU ⟨⟨(s, t), hst⟩⟩)
    constructor
    · simpa only [hz, ENNReal.toReal_zero] using (integrable_const (0 : ℝ))
    · intro u hu
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [hz, ENNReal.toReal_zero, integral_zero, sub_self, abs_zero,
          le_refl, ofPred_true, measure_univ, zero_pow two_ne_zero, zero_div,
          neg_zero, Real.exp_zero, mul_one, ENNReal.ofReal_ofNat]
        norm_num
      · have he : {z : LInf T | u ≤ |(lInfModulus ρ (ENNReal.ofReal δ) z).toReal -
            ∫ w, (lInfModulus ρ (ENNReal.ofReal δ) w).toReal ∂ν|} = ∅ := by
          simp only [hz, ENNReal.toReal_zero, integral_zero, sub_self, abs_zero]
          exact eq_empty_of_forall_notMem fun z h => (not_le_of_gt hu') h
        rw [he, measure_empty]
        exact bot_le

/-- The Gaussian probability-to-expectation step in Theorem 2.8.2 (van der
Vaart and Wellner (2023), pp. 260–261). A tight path law needs no countability
assumption on its coordinate index set. The actual strict-radius pairs have
increment variances bounded by delta squared. A quarter-tail probability gives
integrability and expected modulus at most x+2delta. Zero Gaussian means are not
required for this concentration step. The empirical bridge consumers derive
centered means when bounding coordinate moments and expected path norms. -/
theorem integral_lInfModulus_le_of_gaussian_probability {T : Type*}
    {ν : Measure (LInf T)} (hG : IsGaussianProcess (fun t (z : LInf T) => z t) ν)
    (hTight : IsTightMeasureSet {ν}) (ρ : T → T → ℝ≥0∞) {δ x : ℝ}
    (hδ : 0 < δ) (hx : 0 < x)
    (hVar : ∀ s t, ρ s t < ENNReal.ofReal δ →
      Var[fun z : LInf T => z s - z t; ν] ≤ δ ^ 2)
    (hProb : ν {z | ENNReal.ofReal x < lInfModulus ρ (ENNReal.ofReal δ) z} ≤
      ENNReal.ofReal (1 / 4 : ℝ)) :
    Integrable (fun z => (lInfModulus ρ (ENNReal.ofReal δ) z).toReal) ν ∧
      ∫ z, (lInfModulus ρ (ENNReal.ofReal δ) z).toReal ∂ν ≤ x + 2 * δ := by
  classical
  have : IsProbabilityMeasure ν := hG.isProbabilityMeasure
  obtain ⟨hint, htail⟩ := gaussian_modulus_integrable_tail hG hTight ρ hδ hVar
  refine ⟨hint, ?_⟩
  let M : LInf T → ℝ := fun z => (lInfModulus ρ (ENNReal.ofReal δ) z).toReal
  let m : ℝ := ∫ z, M z ∂ν
  by_contra hmean
  have hm : x + 2 * δ < m := not_le.1 hmean
  let A : Set (LInf T) := {z | x < M z}
  let B : Set (LInf T) := {z | M z ≤ x}
  have hA : ν A ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have he : A = {z | ENNReal.ofReal x < lInfModulus ρ (ENNReal.ofReal δ) z} := by
      ext z
      change x < (lInfModulus ρ (ENNReal.ofReal δ) z).toReal ↔
        ENNReal.ofReal x < lInfModulus ρ (ENNReal.ofReal δ) z
      conv_rhs => rw [← ENNReal.ofReal_toReal (lInfModulus_ne_top ρ _ z)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).symm
    rw [he]
    exact hProb
  have htail' := htail (2 * δ) (by positivity)
  have hratio : (2 * δ) ^ 2 / (2 * δ ^ 2) = 2 := by field_simp [hδ.ne']
  rw [hratio] at htail'
  have hB : ν B ≤ ENNReal.ofReal (2 * Real.exp (-2)) := by
    refine (measure_mono ?_).trans htail'
    intro z hz
    change M z ≤ x at hz
    change 2 * δ ≤ |M z - m|
    have h : 2 * δ ≤ m - M z := by linarith
    exact h.trans ((le_abs_self _).trans_eq (abs_sub_comm m (M z)))
  have hab : A ∪ B = univ := by
    ext z
    simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact lt_or_ge x (M z)
  have htot : (1 : ℝ≥0∞) ≤ ν A + ν B := by
    rw [← measure_univ (μ := ν), ← hab]
    exact measure_union_le A B
  have hsum : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4 : ℝ) +
      ENNReal.ofReal (2 * Real.exp (-2)) := htot.trans (add_le_add hA hB)
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hsum
  have he : 3 ≤ Real.exp (2 : ℝ) := by
    have h := Real.add_one_le_exp (2 : ℝ)
    linarith
  have hinv : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 3)).2 he
  linarith

/-- Uniform expectation-form Gaussian equicontinuity in Theorem 2.8.2
(van der Vaart and Wellner (2023), pp. 260–261), derived from uniform
probability equicontinuity. Index sets and their strict-radius pair families
may be uncountable. Every small positive-radius modulus is integrable. Gaussian
means may be nonzero here; the variance and quarter-tail inputs control the
modulus without a centering premise. -/
theorem uniform_integral_lInfModulus_of_gaussian_probability {I T : Type*}
    (ν : I → Measure (LInf T))
    (hG : ∀ i, IsGaussianProcess (fun t (z : LInf T) => z t) (ν i))
    (hTight : ∀ i, IsTightMeasureSet {ν i}) (ρ : I → T → T → ℝ≥0∞)
    (hVar : ∀ i (r : ℝ), 0 < r → ∀ s t, ρ i s t < ENNReal.ofReal r →
      Var[fun z : LInf T => z s - z t; ν i] ≤ r ^ 2)
    (hProb : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      ν i {z | ENNReal.ofReal x < lInfModulus (ρ i) (ENNReal.ofReal δ) z} ≤
        ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
      Integrable (fun z => (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal) (ν i) ∧
        ∫ z, (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal ∂ν i ≤ ε := by
  intro ε hε
  obtain ⟨a, ha, hPa⟩ := hProb (ε / 2) (by positivity) (1 / 4) (by norm_num)
  refine ⟨min a (ε / 8), lt_min ha (by positivity), fun r hr hra i => ?_⟩
  have hra' : r ≤ a := hra.trans (min_le_left _ _)
  have hPr : ν i {z | ENNReal.ofReal (ε / 2) <
      lInfModulus (ρ i) (ENNReal.ofReal r) z} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    refine (measure_mono fun z hz => ?_).trans (hPa i)
    exact hz.trans_le (lInfModulus_mono (ρ i) (ENNReal.ofReal_le_ofReal hra') z)
  obtain ⟨hi, hmean⟩ := integral_lInfModulus_le_of_gaussian_probability (hG i) (hTight i)
    (ρ i) hr (by positivity : 0 < ε / 2) (hVar i r hr) hPr
  refine ⟨hi, hmean.trans ?_⟩
  have hsmall := hra.trans (min_le_right a (ε / 8))
  linarith

private theorem norm_le_modulus_add_sum {T : Type*} (ρ : T → T → ℝ≥0∞)
    {r : ℝ} (S : Finset T) (hnet : ∀ t, ∃ s ∈ S, ρ t s < ENNReal.ofReal r)
    (z : LInf T) :
    ‖z‖ ≤ (lInfModulus ρ (ENNReal.ofReal r) z).toReal + ∑ s ∈ S, |z s| := by
  classical
  apply lp.norm_le_of_forall_le
  · exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro t
  rw [Real.norm_eq_abs]
  obtain ⟨s, hs, hts⟩ := hnet t
  have hdiff : |z t - z s| ≤ (lInfModulus ρ (ENNReal.ofReal r) z).toReal := by
    apply (ENNReal.ofReal_le_iff_le_toReal (lInfModulus_ne_top ρ _ z)).1
    exact le_iSup₂_of_le t s (le_iSup_of_le hts le_rfl)
  have hsum : |z s| ≤ ∑ u ∈ S, |z u| :=
    Finset.single_le_sum (fun u _ => abs_nonneg (z u)) hs
  have ht := abs_sub_le (z t) (z s) 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add hdiff hsum)

/-- The expected norm bound in uniform pre-Gaussianity (Theorem 2.8.2,
van der Vaart and Wellner (2023), pp. 260–261). One uniform finite intrinsic
net and one integrable expected-modulus bound, together with uniform coordinate
first moments, bound expected path norms. Integrability is derived before
the real norm integral is compared. -/
theorem uniform_integrable_norm_of_modulus {I T : Type*}
    (ν : I → Measure (LInf T))
    (hG : ∀ i, IsGaussianProcess (fun t (z : LInf T) => z t) (ν i))
    (ρ : I → T → T → ℝ≥0∞) {r C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i, Integrable (fun z => (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal) (ν i))
    (hME : ∀ i, ∫ z, (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal ∂ν i ≤ 1)
    (hcoord : ∀ i t, ∫ z, |z t| ∂ν i ≤ C) {N : ℕ}
    (hnet : ∀ i, ∃ S : Finset T, S.card ≤ N ∧
      ∀ t, ∃ s ∈ S, ρ i t s < ENNReal.ofReal r) :
    ∀ i, Integrable (fun z : LInf T => ‖z‖) (ν i) ∧
      ∫ z : LInf T, ‖z‖ ∂ν i ≤ 1 + N * C := by
  intro i
  classical
  have : IsProbabilityMeasure (ν i) := (hG i).isProbabilityMeasure
  obtain ⟨S, hSc, hS⟩ := hnet i
  have hInt : ∀ t, Integrable (fun z : LInf T => |z t|) (ν i) := fun t =>
    ((hG i).hasGaussianLaw_eval t).memLp_two.integrable one_le_two |>.abs
  have hsum : Integrable (fun z : LInf T => ∑ s ∈ S, |z s|) (ν i) :=
    integrable_finsetSum S (fun s _ => hInt s)
  have hdom := (hM i).add hsum
  have hn : Integrable (fun z : LInf T => ‖z‖) (ν i) :=
    hdom.mono' continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_le_modulus_add_sum (ρ i) S hS z)
  refine ⟨hn, ?_⟩
  calc ∫ z : LInf T, ‖z‖ ∂ν i ≤
      ∫ z : LInf T, (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal +
        ∑ s ∈ S, |z s| ∂ν i := integral_mono hn hdom (fun z =>
          norm_le_modulus_add_sum (ρ i) S hS z)
    _ = (∫ z, (lInfModulus (ρ i) (ENNReal.ofReal r) z).toReal ∂ν i) +
        ∑ s ∈ S, ∫ z, |z s| ∂ν i := by
      rw [integral_add (hM i) hsum, integral_finsetSum S (fun s _ => hInt s)]
    _ ≤ 1 + ∑ _s ∈ S, C := add_le_add (hME i) (Finset.sum_le_sum fun s _ => hcoord i s)
    _ ≤ 1 + N * C := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      gcongr

end EmpiricalProcess
