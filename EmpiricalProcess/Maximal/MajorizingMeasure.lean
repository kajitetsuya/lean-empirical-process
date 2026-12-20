/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.GenericChaining
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Majorizing measures

van der Vaart and Wellner (2023), §2.2.6, pp. 163–167: Theorem 2.2.20 and its consequence for
maximal inequalities (p. 165).

For a Borel probability measure `μ` on a semimetric space `(T, d)`, a Young function `ψ`, and
`D(t, T) = sup_s d(t, s)`, the *majorizing measure integral* at `t` is
`∫₀^{D(t,T)} ψ⁻¹(1 / μ(B(t, ε))) dε`, with `B(t, ε)` the closed ball. Theorem 2.2.20 constructs
from `μ` a `ψ`-admissible sequence whose two generic chaining series (the right side of
Theorem 2.2.14) are bounded by a constant multiple of the supremum over `t` of this integral.

## Main declarations

* `eccDist t = D(t, T)`, `majorizingIntegral ψ μ t`, and `massRadius μ a t`, the radius
  `inf {ε : μ(B(t, ε)) ≥ a}` of the proof.
* `IsYoung.exists_admissible_le_majorizingIntegral`: **Theorem 2.2.20**, with the explicit
  constant `72 + 6 ψ(4)`.
* `IsYoung.exists_genericChaining_majorizingIntegral`,
  `exists_genericChaining_psiExp_majorizingIntegral`: Theorem 2.2.20 combined with
  Theorem 2.2.14, the majorizing measure bound `‖sup_{s,t} |X_s − X_t|‖_φ ≲ C sup_t ∫₀^{D(t,T)}
  ψ⁻¹(1/μ(B(t, ε))) dε` stated on p. 165, for general `φ, ψ` and for `φ = ψ = ψ_p`.
* `majorizingIntegral_le`, `iSup_majorizingIntegral_lt_top`: non-vacuity; on a space of finite
  diameter where every point has mass at least `m > 0` the integral is at most
  `ψ⁻¹(1/m) diam T`.
* `majorizingIntegral_le_of_measure_ball_ge`: if `μ(B(t, ε)) ≥ h(ε)` then the integral is at most
  `∫₀^L ψ⁻¹(1/h(ε)) dε`; `iSup_majorizingIntegral_unitInterval_lt_top`: non-vacuity on an
  infinite space, `T = [0, 1]` with Lebesgue measure and `ψ = ψ_p`.

## Implementation notes

* `T` is a pseudo-emetric space (infinite distances allowed) with an opens-measurable
  σ-algebra, a generalization of the book's Borel probability measure on a metric space. Only the
  measurability of closed balls is used.
* **A gap in the book's proof, and the repair.** The book selects the points of `Tⱼ` greedily as
  minimizers of `rⱼ(t) = inf {ε : μ(B(t, ε)) ≥ 1/ψ(4ʲ)}` over the not yet covered points. Such
  minimizers need not exist when `T` is not compact. Here `rⱼ` is replaced by the quantized radius
  `ρⱼ(t) = ηⱼ 2^k`, the smallest value of this form strictly above `rⱼ(t)`, with
  `ηⱼ = M 8^{-j}` and `M` the supremum of the majorizing integrals. It satisfies
  `rⱼ < ρⱼ ≤ ηⱼ + 2 rⱼ` and takes values in a well-ordered set. The set `Tⱼ` is then built level
  by level as a separated set of maximal cardinality (`exists_pairwise_absorbing`), and the
  book's two properties of the greedy construction follow: every `t` lies within `4 ρⱼ(t)` of
  `Tⱼ`, and `ρⱼ(t) ≤ 2 ρⱼ(s)` whenever `t ∈ Tⱼ` and `d(s, t) ≤ ρⱼ(t)`. The extra terms `ηⱼ`
  contribute a multiple of `M`. The quantization also gives `μ(B(t, ρⱼ(t))) ≥ 1/ψ(4ʲ)` directly
  (for closed balls `ε ↦ μ(B(t, ε))` is right-continuous, so this is a convenience, not a gap in
  the book). In a metric space the balls `B(t, rⱼ(t))`, `t ∈ Tⱼ`, are disjoint as the book says;
  in a pseudo-metric space disjointness needs `rⱼ(t) + rⱼ(s) > 0`, which the quantized radius
  `ρⱼ > 0` guarantees.
* **Another gap: the level `j = 0`.** The book's lower bound
  `∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε ≥ ∑_{j≥0} 4ʲ (rⱼ(t) − rⱼ₊₁(t))`, with `r₀ = D(t, T)`, needs
  `ψ⁻¹(1/μ(B(t, ε))) ≥ 1` for `ε < r₀(t)`. The book imposes no normalization `ψ(1) ≤ 1`, and this
  fails for its main examples `ψ_p(x) = exp(xᵖ) − 1`, where `ψ_p⁻¹(1) = (log 2)^{1/p} < 1`: for
  `T = {t₀, t₁}`, `d(t₀, t₁) = 1` and `μ = δ_{t₀}`, at `t = t₀` the left side is
  `(log 2)^{1/p}` while `r₁(t₀) = 0` and the right side is at least `r₀(t₀) = 1`. Here the levels
  `j ≥ 1` are bounded as in the book (`3 ∑_{j≥1} rⱼ(t) 4ʲ ≤ 4 ∫…`) and the level `0` separately by
  `D(t, T) ≤ (ψ(4)/4) ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`, since `ψ⁻¹(1) ≥ 4/ψ(4)`; hence the
  constant depends on `ψ(4)`.
* The book's second display `d(t, Tⱼ)/ψ(4ʲ⁺¹) ≤ 4 rⱼ(t) μ(B(t, rⱼ₊₁(t))) ≤ ∫ (rⱼ + 2 rⱼ₊₁) dμ`
  drops the factor `4`; this only changes the constant. The integrals of `rⱼ` against `μ` are
  lower Lebesgue integrals, so no measurability of `rⱼ` is needed.
* Problem 2.2.21 (`M ≤ 2 M̄`) is proved in `EmpiricalProcess.Maximal.MajorizingMeasureMinimax`.
  Proposition 2.2.23 for `p`-concave metrics, with the cited result of Bednorz (2010) as an
  explicit hypothesis, and Proposition 2.2.21 as an explicit hypothesis are in
  `EmpiricalProcess.Maximal.MajorizingMeasureEquivalence`; for the exponential `ψ_p` the piece
  `M(T, d, ψ_p) ≍ A(T, d, ψ_p)` is proved in `EmpiricalProcess.Maximal.MajorizingMeasureGamma`.
  The general (ultrametric) assertion of Proposition 2.2.23, for a given compact ultrametric
  `ρ ≥ d`, is in `EmpiricalProcess.Maximal.MajorizingMeasureUltrametric`; the existence of `ρ`
  (Bednorz (2012)) is not formalized. Not formalized: the direct chaining bound
  with the modulus of continuity cited from Ledoux and Talagrand (1991) on p. 165; and the two
  unproved claims of p. 165 that the infimum of the majorizing integrals over `μ` is bounded by a
  multiple of the entropy integral, and that for `ψ_p` a convex combination of uniform measures on
  a sequence of `ε`-nets attains it up to constants. The third claim of p. 165, the equivalence
  for `ψ_p` of the infimum of the majorizing integrals with `γ_p(T, d)`, is proved in
  `EmpiricalProcess.Maximal.MajorizingMeasureGamma`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ψ φ : ℝ → ℝ}

/-! ### The radius `D(t, T)` and the majorizing integral -/

section Defs

variable {T : Type*} [PseudoEMetricSpace T]

/-- `D(t, T) = sup_{s ∈ T} d(t, s)` (p. 163). -/
noncomputable def eccDist (t : T) : ℝ≥0∞ := ⨆ s, edist t s

theorem edist_le_eccDist (t s : T) : edist t s ≤ eccDist t :=
  le_iSup (fun s => edist t s) s

theorem eccDist_le_add (s t : T) : eccDist t ≤ eccDist s + edist s t :=
  iSup_le fun y => calc edist t y ≤ edist t s + edist s y := edist_triangle _ _ _
    _ ≤ edist s t + eccDist s := by rw [edist_comm t s]; gcongr; exact edist_le_eccDist s y
    _ = eccDist s + edist s t := add_comm _ _

theorem closedEBall_eccDist (t : T) : closedEBall t (eccDist t) = univ :=
  eq_univ_of_forall fun y => mem_closedEBall.2 (by rw [edist_comm]; exact edist_le_eccDist t y)

variable [MeasurableSpace T]

/-- The majorizing measure integral `∫₀^{D(t,T)} ψ⁻¹(1 / μ(B(t, ε))) dε` of Theorem 2.2.20
(p. 163), with `B(t, ε)` the closed ball and `ψ⁻¹` the generalized inverse `youngInv ψ`. -/
noncomputable def majorizingIntegral (ψ : ℝ → ℝ) (μ : Measure T) (t : T) : ℝ≥0∞ :=
  ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t},
    youngInv ψ (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹

/-- The radius `r(t) = inf {ε : μ(B(t, ε)) ≥ a}` of the proof of Theorem 2.2.20 (p. 163), with
`a = 1/ψ(4ʲ)` there. -/
noncomputable def massRadius (μ : Measure T) (a : ℝ≥0∞) (t : T) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : a ≤ μ (closedEBall t ε)), ε

end Defs

/-! ### Lebesgue measure of the integration domains -/

theorem measurableSet_setOf_pos_ofReal_lt (r : ℝ≥0∞) :
    MeasurableSet {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < r} :=
  (measurableSet_Ioi (a := (0 : ℝ))).inter
    (measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := r)))

theorem volume_setOf_pos_ofReal_lt (r : ℝ≥0∞) :
    volume {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < r} = r := by
  by_cases hr : r = ⊤
  · subst hr
    have : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < ⊤} = Ioi 0 := by
      ext ε; simp
    rw [this, Real.volume_Ioi]
  · have : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < r} = Ioo 0 r.toReal := by
      ext ε
      simp only [Set.mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨h0, h⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le hr).1 h⟩
      · rintro ⟨h0, h⟩; exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0.le hr).2 h⟩
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hr]

/-! ### The radius `massRadius` -/

section Radius

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] {μ : Measure T}
  {a b ε : ℝ≥0∞} {t : T}

theorem massRadius_le (h : a ≤ μ (closedEBall t ε)) : massRadius μ a t ≤ ε :=
  iInf₂_le (f := fun ε (_ : a ≤ μ (closedEBall t ε)) => ε) ε h

theorem le_measure_of_massRadius_lt (h : massRadius μ a t < ε) : a ≤ μ (closedEBall t ε) := by
  obtain ⟨ε', h'⟩ := iInf_lt_iff.1 h
  obtain ⟨hε', hlt⟩ := iInf_lt_iff.1 h'
  exact hε'.trans (measure_mono (closedEBall_subset_closedEBall hlt.le))

theorem measure_lt_of_lt_massRadius (h : ε < massRadius μ a t) : μ (closedEBall t ε) < a :=
  lt_of_not_ge fun h' => absurd h (not_lt.2 (massRadius_le h'))

theorem massRadius_mono (hab : a ≤ b) : massRadius μ a t ≤ massRadius μ b t :=
  le_iInf₂ fun _ h => massRadius_le (hab.trans h)

theorem massRadius_le_eccDist [IsProbabilityMeasure μ] (ha : a ≤ 1) :
    massRadius μ a t ≤ eccDist t :=
  massRadius_le (by rw [closedEBall_eccDist, measure_univ]; exact ha)

omit [MeasurableSpace T] in
theorem closedEBall_subset_add (s t : T) (r : ℝ≥0∞) :
    closedEBall s r ⊆ closedEBall t (r + edist s t) := fun y hy =>
  mem_closedEBall.2 ((edist_triangle y s t).trans (by gcongr; exact mem_closedEBall.1 hy))

/-- `r(t) ≤ r(s) + d(s, t)` (p. 164). -/
theorem massRadius_le_add (s t : T) : massRadius μ a t ≤ massRadius μ a s + edist s t := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη hlt => ?_
  have hfin : massRadius μ a s ≠ ⊤ := ne_top_of_le_ne_top hlt.ne le_self_add
  have h1 : massRadius μ a s < massRadius μ a s + η :=
    ENNReal.lt_add_right hfin (by exact_mod_cast hη.ne')
  refine (massRadius_le ((le_measure_of_massRadius_lt h1).trans
    (measure_mono (closedEBall_subset_add s t _)))).trans (le_of_eq ?_)
  ring

end Radius

/-! ### Lower bounds for the majorizing integral -/

section Integral

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] {μ : Measure T}

/-- `ψ(4ʲ) ≥ 1` for `j ≥ 1` if `ψ(4) ≥ 1`. -/
theorem IsYoung.one_le_four_pow (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) {j : ℕ} (hj : j ≠ 0) :
    1 ≤ ψ (4 ^ j) :=
  hψ4.trans (hψ.mono (by norm_num) (le_self_pow₀ (by norm_num) hj))

/-- The levels `j ≥ 1` of the first part of the proof of Theorem 2.2.20 (p. 164):
`3 ∑_{j ≥ 1} rⱼ(t) 4ʲ ≤ 4 ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`, with `rⱼ` the radius for
`a = 1/ψ(4ʲ)`. -/
theorem IsYoung.three_mul_tsum_massRadius_le [IsProbabilityMeasure μ] (hψ : IsYoung ψ)
    (hψ4 : 1 ≤ ψ 4) (t : T) :
    3 * ∑' j : ℕ, massRadius μ (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ t * 4 ^ (j + 1) ≤
      4 * majorizingIntegral ψ μ t := by
  set R := {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t} with hR
  set r : ℕ → ℝ≥0∞ := fun j => massRadius μ (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ t with hr
  have hrD : ∀ j, r j ≤ eccDist t := fun j => massRadius_le_eccDist
    (ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 (hψ.one_le_four_pow hψ4 (by omega))))
  set A : ℕ → Set ℝ := fun j => {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < r j} with hA
  set g : ℕ → ℝ → ℝ≥0∞ := fun j => (A j).indicator fun _ => 4 ^ (j + 1) with hg
  have hAR : ∀ j, A j ⊆ R := fun j ε hε => ⟨hε.1, hε.2.trans_le (hrD j)⟩
  have hterm : ∀ j, r j * 4 ^ (j + 1) = ∫⁻ ε in R, g j ε := by
    intro j
    rw [hg, lintegral_indicator_const (measurableSet_setOf_pos_ofReal_lt _),
      Measure.restrict_apply (measurableSet_setOf_pos_ofReal_lt _), inter_eq_left.2 (hAR j),
      hA, volume_setOf_pos_ofReal_lt, mul_comm]
  have hpt : ∀ ε ∈ R, 3 * ∑' j, g j ε ≤
      4 * youngInv ψ (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹ := by
    intro ε _
    refine le_trans ?_ (three_mul_tsum_four_pow_le _)
    gcongr with j
    simp only [hg, indicator]
    split_ifs with hε h4
    · exact le_rfl
    · exfalso
      apply h4
      have hlt := measure_lt_of_lt_massRadius hε.2
      rw [ENNReal.lt_inv_iff_lt_inv] at hlt
      have h4' : youngExt ψ ((4 ^ (j + 1) : ℝ≥0) : ℝ≥0∞) ≤
          (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹ := by
        rw [youngExt_coe]
        push_cast
        exact hlt.le
      exact_mod_cast le_youngInv h4'
    · exact zero_le
    · exact le_rfl
  calc 3 * ∑' j : ℕ, r j * 4 ^ (j + 1)
      = 3 * ∫⁻ ε in R, ∑' j, g j ε := by
        rw [lintegral_tsum fun j =>
          (measurable_const.indicator (measurableSet_setOf_pos_ofReal_lt _)).aemeasurable]
        exact congrArg _ (tsum_congr hterm)
    _ = ∫⁻ ε in R, 3 * ∑' j, g j ε := by rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ∫⁻ ε in R, 4 * youngInv ψ (μ (closedEBall t (ENNReal.ofReal ε)))⁻¹ :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) hpt
    _ = 4 * majorizingIntegral ψ μ t := by rw [lintegral_const_mul' _ _ (by norm_num)]; rfl

/-- `ψ⁻¹(1) ≥ 4/ψ(4)` for a Young function with `ψ(4) ≥ 1`. -/
theorem IsYoung.ofReal_four_div_le_youngInv (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) {m : ℝ≥0∞}
    (hm : 1 ≤ m) : ENNReal.ofReal (4 / ψ 4) ≤ youngInv ψ m := by
  have hψ0 : 0 < ψ 4 := lt_of_lt_of_le one_pos hψ4
  have hx : 0 ≤ 4 / ψ 4 := by positivity
  have h1 : ψ (4 / ψ 4) ≤ 1 := by
    have := hψ.le_mul_self (t := 1 / ψ 4) (x := 4) (by positivity)
      ((div_le_one hψ0).2 hψ4) (by norm_num)
    rw [one_div_mul_eq_div, one_div, inv_mul_cancel₀ hψ0.ne'] at this
    exact this
  refine le_youngInv (x := (4 / ψ 4).toNNReal) ?_
  rw [youngExt_coe, Real.coe_toNNReal _ hx]
  exact (ENNReal.ofReal_le_one.2 h1).trans hm

/-- The level `0`: `D(t, T) ≤ (ψ(4)/4) ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`. -/
theorem IsYoung.eccDist_le_majorizingIntegral [IsProbabilityMeasure μ] (hψ : IsYoung ψ)
    (hψ4 : 1 ≤ ψ 4) (t : T) :
    eccDist t ≤ ENNReal.ofReal (ψ 4 / 4) * majorizingIntegral ψ μ t := by
  have hψ0 : 0 < ψ 4 := lt_of_lt_of_le one_pos hψ4
  have hlow : ENNReal.ofReal (4 / ψ 4) * eccDist t ≤ majorizingIntegral ψ μ t := by
    calc ENNReal.ofReal (4 / ψ 4) * eccDist t
        = ∫⁻ _ in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t}, ENNReal.ofReal (4 / ψ 4) := by
          rw [setLIntegral_const, volume_setOf_pos_ofReal_lt]
      _ ≤ majorizingIntegral ψ μ t :=
          setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun ε _ =>
            hψ.ofReal_four_div_le_youngInv hψ4 (ENNReal.one_le_inv.2 prob_le_one)
  calc eccDist t = ENNReal.ofReal (ψ 4 / 4) * (ENNReal.ofReal (4 / ψ 4) * eccDist t) := by
        have h1 : ψ 4 / 4 * (4 / ψ 4) = 1 := by field_simp
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h1, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- Non-vacuity: if `μ({t}) ≥ m`, the majorizing integral at `t` is at most `ψ⁻¹(1/m) D(t, T)`. -/
theorem majorizingIntegral_le {m : ℝ≥0∞} {t : T} (hm : m ≤ μ {t}) :
    majorizingIntegral ψ μ t ≤ youngInv ψ m⁻¹ * eccDist t := by
  calc majorizingIntegral ψ μ t
      ≤ ∫⁻ _ in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t}, youngInv ψ m⁻¹ :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun ε _ =>
          youngInv_mono ψ (ENNReal.inv_le_inv.2 (hm.trans (measure_mono
            (singleton_subset_iff.2 (mem_closedEBall_self)))))
    _ = youngInv ψ m⁻¹ * eccDist t := by rw [setLIntegral_const, volume_setOf_pos_ofReal_lt]

/-- Non-vacuity: on a space of finite diameter in which every point has mass at least `m > 0`
(e.g. a finite space with a measure charging every point), the supremum of the majorizing
integrals is finite. -/
theorem IsYoung.iSup_majorizingIntegral_lt_top (hψ : IsYoung ψ) {m : ℝ≥0∞} (hm0 : m ≠ 0)
    (hm : ∀ t, m ≤ μ {t}) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hD : ∀ s t : T, edist s t ≤ B) :
    ⨆ t, majorizingIntegral ψ μ t < ⊤ := by
  refine lt_of_le_of_lt (iSup_le fun t => (majorizingIntegral_le (hm t)).trans
    (show youngInv ψ m⁻¹ * eccDist t ≤ youngInv ψ m⁻¹ * B by
      gcongr; exact iSup_le fun s => hD t s)) ?_
  exact ENNReal.mul_lt_top (hψ.youngInv_lt_top (ENNReal.inv_ne_top.2 hm0)) hB.lt_top

/-- Non-vacuity for infinite spaces: if `D(t, T) ≤ L` and `μ(B(t, ε)) ≥ h(ε)` for `0 < ε < L`,
then the majorizing integral at `t` is at most `∫₀^L ψ⁻¹(1/h(ε)) dε`. -/
theorem majorizingIntegral_le_of_measure_ball_ge {t : T} {L : ℝ}
    (hL : eccDist t ≤ ENNReal.ofReal L) {h : ℝ → ℝ≥0∞}
    (hh : ∀ ε ∈ Ioo 0 L, h ε ≤ μ (closedEBall t (ENNReal.ofReal ε))) :
    majorizingIntegral ψ μ t ≤ ∫⁻ ε in Ioo 0 L, youngInv ψ (h ε)⁻¹ := by
  have hsub : {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t} ⊆ Ioo 0 L := fun ε hε =>
    ⟨hε.1, (ENNReal.ofReal_lt_ofReal_iff'.1 (hε.2.trans_le hL)).1⟩
  calc majorizingIntegral ψ μ t
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist t}, youngInv ψ (h ε)⁻¹ :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun ε hε =>
          youngInv_mono ψ (ENNReal.inv_le_inv.2 (hh ε (hsub hε)))
    _ ≤ ∫⁻ ε in Ioo 0 L, youngInv ψ (h ε)⁻¹ := lintegral_mono_set hsub

/-- `log (1 + x) ≤ 2 √x` for `x ≥ 0`. -/
theorem log_one_add_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ 2 * √x := by
  have hs : √(1 + x) ≤ 1 + √x := Real.sqrt_le_iff.2
    ⟨by positivity, by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]⟩
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 + x))
  rw [Real.log_sqrt (by linarith)] at h
  linarith

/-- Non-vacuity on an infinite space: for `T = [0, 1]` with Lebesgue measure and `ψ = ψ_p`,
`p ≥ 1`, the majorizing integrals are bounded, since `μ(B(t, ε)) ≥ ε/2` for `0 < ε < 1` and
`ψ_p⁻¹(2/ε) ≤ 4 ε^{-1/2}`, which is integrable on `(0, 1)`. -/
theorem iSup_majorizingIntegral_unitInterval_lt_top {p : ℝ} (hp : 1 ≤ p) :
    ⨆ t : unitInterval, majorizingIntegral (psiExp p) volume t < ⊤ := by
  have hint : ∫⁻ ε in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * ε ^ (-(1 / 2) : ℝ)) < ⊤ :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)).const_mul
      4).lintegral_lt_top
  refine lt_of_le_of_lt (iSup_le fun t => ?_) hint
  refine (majorizingIntegral_le_of_measure_ball_ge (L := 1)
    (h := fun ε => ENNReal.ofReal (ε / 2)) ?_ ?_).trans
    (setLIntegral_mono' measurableSet_Ioo fun ε hε => ?_)
  · refine iSup_le fun s => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [t.2.1, t.2.2, s.2.1, s.2.2]
  · intro ε hε
    rw [unitInterval.volume_apply]
    have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x - t| ≤ ε →
        x ∈ Subtype.val '' closedEBall t (ENNReal.ofReal ε) := fun x h0 h1 hd =>
      ⟨⟨x, h0, h1⟩, by
        rw [mem_closedEBall, edist_dist, Subtype.dist_eq, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal hd, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · calc ENNReal.ofReal (ε / 2) = volume (Icc (t : ℝ) (t + ε / 2)) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ ≤ _ := measure_mono fun x hx => hmem x (by linarith [hx.1, t.2.1])
            (by linarith [hx.2, hε.2])
            (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hε.1])
    · calc ENNReal.ofReal (ε / 2) = volume (Icc ((t : ℝ) - ε / 2) t) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ ≤ _ := measure_mono fun x hx => hmem x (by linarith [hx.1, hε.2])
            (by linarith [hx.2, t.2.2])
            (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hε.1])
  · obtain ⟨hε0, hε1⟩ := hε
    have hinv : (ENNReal.ofReal (ε / 2))⁻¹ = ENNReal.ofReal (2 / ε) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    rw [hinv, youngInv_psiExp hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hlog := log_one_add_le_two_mul_sqrt (by linarith : (0 : ℝ) ≤ 2 / ε)
    have hlog0 : 0 ≤ Real.log (1 + 2 / ε) := Real.log_nonneg (by linarith)
    have h2 : 1 ≤ 2 * √(2 / ε) := by nlinarith [Real.one_le_sqrt.2 hx]
    have hp1 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
    calc Real.log (1 + 2 / ε) ^ (1 / p) ≤ (2 * √(2 / ε)) ^ (1 / p) :=
          Real.rpow_le_rpow hlog0 hlog (by positivity)
      _ ≤ (2 * √(2 / ε)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hp1
      _ = 2 * (√2 * (√ε)⁻¹) := by rw [Real.rpow_one, Real.sqrt_div' _ hε0.le, div_eq_mul_inv]
      _ ≤ 4 * ε ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hε0.le, ← Real.sqrt_eq_rpow]
          have hs2 : √2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          nlinarith [inv_nonneg.2 (Real.sqrt_nonneg ε)]

end Integral

/-! ### Separated sets with disjoint balls -/

section Separated

variable {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  {μ : Measure T} {ρ : T → ℝ≥0∞} {a : ℝ≥0∞} {S : Set T}

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
/-- Points with `d(u, v) ≥ 2 (ρ(u) + ρ(v))` have disjoint balls `B(u, ρ(u))`, `B(v, ρ(v))`, if
`0 < ρ < ∞`. -/
theorem pairwiseDisjoint_closedBall_of_pairwise (hρ0 : ∀ t, 0 < ρ t) (hρtop : ∀ t, ρ t ≠ ⊤)
    (hS : S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) :
    S.PairwiseDisjoint fun u => closedEBall u (ρ u) := by
  intro u hu v hv huv
  refine Set.disjoint_left.2 fun x hxu hxv => ?_
  have h1 := hS hu hv huv
  have h2 : edist u v ≤ ρ u + ρ v := calc
    edist u v ≤ edist u x + edist x v := edist_triangle _ _ _
    _ = edist x u + edist x v := by rw [edist_comm u x]
    _ ≤ ρ u + ρ v := add_le_add (mem_closedEBall.1 hxu) (mem_closedEBall.1 hxv)
  have hpos : ρ u + ρ v ≠ 0 := (add_pos_of_pos_of_nonneg (hρ0 u) zero_le).ne'
  have hfin : ρ u + ρ v ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hρtop u, hρtop v⟩
  have hlt : ρ u + ρ v < 2 * (ρ u + ρ v) := by
    rw [two_mul]; exact ENNReal.lt_add_right hfin hpos
  exact absurd (h1.trans h2) (not_le.2 hlt)

variable [IsProbabilityMeasure μ]

/-- A finite separated set has at most `1/a` points if the balls carry mass at least `a`. -/
theorem card_mul_le_one_of_pairwise (hρ0 : ∀ t, 0 < ρ t) (hρtop : ∀ t, ρ t ≠ ⊤)
    (hball : ∀ t, a ≤ μ (closedEBall t (ρ t)))
    (hS : S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) {F : Finset T}
    (hF : (F : Set T) ⊆ S) : (F.card : ℝ≥0∞) * a ≤ 1 := by
  have hdisj := (pairwiseDisjoint_closedBall_of_pairwise hρ0 hρtop hS).subset hF
  calc (F.card : ℝ≥0∞) * a = ∑ _ ∈ F, a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ F, μ (closedEBall u (ρ u)) := Finset.sum_le_sum fun u _ => hball u
    _ = μ (⋃ u ∈ F, closedEBall u (ρ u)) :=
        (measure_biUnion_finset hdisj fun u _ => isClosed_closedEBall.measurableSet).symm
    _ ≤ 1 := prob_le_one

/-- Separated sets are finite, with a uniform bound on their cardinality. -/
theorem exists_ncard_le_of_pairwise (hρ0 : ∀ t, 0 < ρ t) (hρtop : ∀ t, ρ t ≠ ⊤)
    (hball : ∀ t, a ≤ μ (closedEBall t (ρ t))) (ha : 0 < a) :
    ∃ N : ℕ, ∀ S : Set T, (S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) →
      S.Finite ∧ S.ncard ≤ N := by
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt ha.ne' ENNReal.one_ne_top
  refine ⟨N, fun S hS => ?_⟩
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hF⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have := card_mul_le_one_of_pairwise hρ0 hρtop hball hS hFS
    rw [hF] at this
    exact absurd hN (not_lt.2 this)
  refine ⟨hfin, ?_⟩
  have := card_mul_le_one_of_pairwise hρ0 hρtop hball hS (F := hfin.toFinset) (by simp)
  rw [← Set.ncard_eq_toFinset_card S hfin] at this
  by_contra hlt
  have hlt := not_le.1 hlt
  have h2 : (N : ℝ≥0∞) * a ≤ (S.ncard : ℝ≥0∞) * a := by gcongr
  exact absurd (hN.trans_le (h2.trans this)) (lt_irrefl _)

/-- The construction of the sets `Tⱼ` in the proof of Theorem 2.2.20 (p. 163), in the library's
form: if the radii `ρ` take finitely many levels `κ(t) ≤ K`, ordered consistently with `ρ`, there
is a separated set `S` (`d(u, v) ≥ 2(ρ(u) + ρ(v))` for `u ≠ v` in `S`) such that every `s` is
within `2(ρ(s) + ρ(u))` of some `u ∈ S` with `ρ(u) ≤ ρ(s)`. The book's greedy choice of minimizers
is replaced by a choice of maximal cardinality, level by level. -/
theorem exists_pairwise_absorbing (hρ0 : ∀ t, 0 < ρ t) (hρtop : ∀ t, ρ t ≠ ⊤)
    (hball : ∀ t, a ≤ μ (closedEBall t (ρ t))) (ha : 0 < a) {κ : T → ℕ} {K : ℕ}
    (hK : ∀ t, κ t ≤ K) (hκ : ∀ s t, κ s ≤ κ t → ρ s ≤ ρ t) :
    ∃ S : Set T, (S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) ∧
      ∀ s, ∃ u ∈ S, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u) := by
  classical
  obtain ⟨N, hN⟩ := exists_ncard_le_of_pairwise hρ0 hρtop hball ha
  have step : ∀ (k : ℕ) (S₀ : Set T), (S₀.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) →
      (∀ u ∈ S₀, κ u ≤ k) → (∀ s, κ s < k → ∃ u ∈ S₀, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u)) →
      ∃ S : Set T, (S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) ∧ (∀ u ∈ S, κ u ≤ k) ∧
        ∀ s, κ s ≤ k → ∃ u ∈ S, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u) := by
    intro k S₀ h₀ hk₀ habs₀
    let P : ℕ → Prop := fun m => ∃ S : Set T, S₀ ⊆ S ∧
      (S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) ∧ (∀ u ∈ S, κ u ≤ k) ∧ S.ncard = m
    have hP0 : P S₀.ncard := ⟨S₀, subset_rfl, h₀, hk₀, rfl⟩
    obtain ⟨S, hS₀, hsep, hk, hm⟩ := Nat.findGreatest_spec (hN S₀ h₀).2 hP0
    refine ⟨S, hsep, hk, fun s hs => ?_⟩
    rcases hs.lt_or_eq with hlt | heq
    · obtain ⟨u, hu, h⟩ := habs₀ s hlt
      exact ⟨u, hS₀ hu, h⟩
    · by_contra hna
      push Not at hna
      have hsep' : ∀ u ∈ S, 2 * (ρ s + ρ u) ≤ edist s u := fun u hu =>
        hna u hu (hκ _ _ (by rw [heq]; exact hk u hu))
      have hsS : s ∉ S := by
        intro hs'
        have h := hsep' s hs'
        rw [edist_self, nonpos_iff_eq_zero, mul_eq_zero] at h
        rcases h with h | h
        · norm_num at h
        · exact (hρ0 s).ne' (add_eq_zero.1 h).1
      have hins : (insert s S).Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v := by
        refine Set.pairwise_insert.2 ⟨hsep, fun u hu _ => ⟨hsep' u hu, ?_⟩⟩
        rw [add_comm, edist_comm]
        exact hsep' u hu
      have hP : P (S.ncard + 1) := ⟨insert s S, hS₀.trans (subset_insert _ _), hins,
        fun u hu => by
          rcases mem_insert_iff.1 hu with rfl | hu
          · exact hs
          · exact hk u hu,
        Set.ncard_insert_of_notMem hsS (hN S hsep).1⟩
      have hcard' : S.ncard + 1 ≤ N := by
        rw [← Set.ncard_insert_of_notMem hsS (hN S hsep).1]; exact (hN (insert s S) hins).2
      have := Nat.le_findGreatest (P := P) hcard' hP
      omega
  have main : ∀ k : ℕ, ∃ S : Set T, (S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v) ∧
      (∀ u ∈ S, κ u ≤ k) ∧ ∀ s, κ s ≤ k → ∃ u ∈ S, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u) := by
    intro k
    induction k with
    | zero => exact step 0 ∅ (pairwise_empty _) (by simp) fun s hs => absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      obtain ⟨S₀, h₀, hk₀, habs₀⟩ := ih
      exact step (k + 1) S₀ h₀ (fun u hu => (hk₀ u hu).trans k.le_succ)
        fun s hs => habs₀ s (Nat.lt_succ_iff.1 hs)
  obtain ⟨S, hsep, -, habs⟩ := main K
  exact ⟨S, hsep, fun s => habs s (hK s)⟩

omit [MeasurableSpace T] [OpensMeasurableSpace T] [IsProbabilityMeasure μ] in
/-- Every point is within `4 ρ(s)` of an absorbing set (p. 164: `d(t, Tⱼ) ≤ 4 rⱼ(t)`). -/
theorem infEDist_le_of_absorbing
    (habs : ∀ s, ∃ u ∈ S, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u)) (s : T) :
    infEDist s S ≤ 4 * ρ s := by
  obtain ⟨u, hu, hle, hlt⟩ := habs s
  calc infEDist s S ≤ edist s u := infEDist_le_edist_of_mem hu
    _ ≤ 2 * (ρ s + ρ u) := hlt.le
    _ ≤ 2 * (ρ s + ρ s) := by gcongr
    _ = 4 * ρ s := by ring

omit [MeasurableSpace T] [OpensMeasurableSpace T] [IsProbabilityMeasure μ] in
/-- The claim `rⱼ₊₁(t) ≤ 2 rⱼ₊₁(s)` for `t ∈ Tⱼ₊₁` and `d(s, t) ≤ rⱼ₊₁(t)` of the proof of
Theorem 2.2.20 (p. 164), for a separated absorbing set. -/
theorem le_two_mul_of_absorbing (hρtop : ∀ t, ρ t ≠ ⊤)
    (hsep : S.Pairwise fun u v => 2 * (ρ u + ρ v) ≤ edist u v)
    (habs : ∀ s, ∃ u ∈ S, ρ u ≤ ρ s ∧ edist s u < 2 * (ρ s + ρ u)) {t : T} (ht : t ∈ S)
    {s : T} (hst : edist s t ≤ ρ t) : ρ t ≤ 2 * ρ s := by
  obtain ⟨u, hu, hle, hlt⟩ := habs s
  by_cases hut : u = t
  · subst hut
    exact hle.trans (le_mul_of_one_le_left zero_le one_le_two)
  · have h1 := hsep ht hu (Ne.symm hut)
    have h3 : edist t s ≤ ρ t := by rw [edist_comm]; exact hst
    have hts : edist t s ≠ ⊤ := ne_top_of_le_ne_top (hρtop t) h3
    have key : 2 * ρ t + 2 * ρ u < (ρ t + 2 * ρ s) + 2 * ρ u := calc
      2 * ρ t + 2 * ρ u = 2 * (ρ t + ρ u) := by ring
      _ ≤ edist t u := h1
      _ ≤ edist t s + edist s u := edist_triangle _ _ _
      _ < ρ t + 2 * (ρ s + ρ u) := ENNReal.add_lt_add_of_le_of_lt hts h3 hlt
      _ = (ρ t + 2 * ρ s) + 2 * ρ u := by ring
    have k2 := (ENNReal.add_lt_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hρtop u))).1 key
    rw [two_mul] at k2
    exact ((ENNReal.add_lt_add_iff_left (hρtop t)).1 k2).le

omit [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [IsProbabilityMeasure μ] in
/-- Quantization of a bounded radius: `r(t) < η 2^{κ(t)} ≤ η + 2 r(t)` with `κ` bounded. -/
theorem exists_quantized {η B : ℝ≥0∞} (hη0 : 0 < η) (hB : B ≠ ⊤) (r : T → ℝ≥0∞)
    (hr : ∀ t, r t ≤ B) :
    ∃ (κ : T → ℕ) (K : ℕ), (∀ t, κ t ≤ K) ∧ (∀ t, r t < η * 2 ^ κ t) ∧
      ∀ t, η * 2 ^ κ t ≤ η + 2 * r t := by
  classical
  have hex : ∀ x : ℝ≥0∞, x ≠ ⊤ → ∃ k : ℕ, x < η * 2 ^ k := by
    intro x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hη0.ne' hx
    refine ⟨n, hn.trans_le ?_⟩
    rw [mul_comm]
    gcongr
    exact_mod_cast (Nat.lt_two_pow_self).le
  have hrt : ∀ t, r t ≠ ⊤ := fun t => ne_top_of_le_ne_top hB (hr t)
  refine ⟨fun t => Nat.find (hex (r t) (hrt t)), Nat.find (hex B hB), fun t =>
    Nat.find_min' _ ((hr t).trans_lt (Nat.find_spec (hex B hB))),
    fun t => Nat.find_spec (hex (r t) (hrt t)), fun t => ?_⟩
  show η * 2 ^ Nat.find (hex (r t) (hrt t)) ≤ η + 2 * r t
  rcases h : Nat.find (hex (r t) (hrt t)) with _ | k
  · rw [pow_zero, mul_one]; exact le_self_add
  · have hk : k < Nat.find (hex (r t) (hrt t)) := by omega
    have := not_lt.1 (Nat.find_min (hex (r t) (hrt t)) hk)
    calc η * 2 ^ (k + 1) = 2 * (η * 2 ^ k) := by ring
      _ ≤ 2 * r t := by gcongr
      _ ≤ η + 2 * r t := le_add_self

/-- One level of the construction in the proof of Theorem 2.2.20: a finite nonempty set `S` with
at most `1/a` points, quantized radii `ρ ≤ η + 2 r` with `r = massRadius μ a`, every point within
`4 ρ` of `S`, disjoint balls `B(u, ρ(u))` of mass at least `a` around the points of `S`, and
`ρ(u) ≤ 2 ρ(s)` for `u ∈ S` and `d(s, u) ≤ ρ(u)`. -/
theorem exists_level_set [Nonempty T] {η B : ℝ≥0∞} (ha : 0 < a) (hη0 : 0 < η) (hηtop : η ≠ ⊤)
    (hB : B ≠ ⊤) (hrB : ∀ t, massRadius μ a t ≤ B) :
    ∃ (S : Set T) (ρ : T → ℝ≥0∞), S.Finite ∧ S.Nonempty ∧ (S.encard : ℝ≥0∞) * a ≤ 1 ∧
      (∀ t, ρ t ≤ η + 2 * massRadius μ a t) ∧ (∀ t, infEDist t S ≤ 4 * ρ t) ∧
      (∀ u ∈ S, a ≤ μ (closedEBall u (ρ u))) ∧
      S.PairwiseDisjoint (fun u => closedEBall u (ρ u)) ∧
      (∀ u ∈ S, ∀ s, edist s u ≤ ρ u → ρ u ≤ 2 * ρ s) := by
  obtain ⟨κ, K, hK, hlt, hle⟩ := exists_quantized hη0 hB _ hrB
  set ρ : T → ℝ≥0∞ := fun t => η * 2 ^ κ t with hρ
  have hρ0 : ∀ t, 0 < ρ t := fun t =>
    ENNReal.mul_pos hη0.ne' (pow_ne_zero _ (by norm_num))
  have hρtop : ∀ t, ρ t ≠ ⊤ := fun t => ENNReal.mul_ne_top hηtop (ENNReal.pow_ne_top (by simp))
  have hball : ∀ t, a ≤ μ (closedEBall t (ρ t)) := fun t => le_measure_of_massRadius_lt (hlt t)
  have hκ : ∀ s t, κ s ≤ κ t → ρ s ≤ ρ t := fun s t h => by
    simp only [hρ]; exact mul_le_mul' le_rfl (pow_le_pow_right₀ (by norm_num) h)
  obtain ⟨S, hsep, habs⟩ := exists_pairwise_absorbing hρ0 hρtop hball ha hK hκ
  have hfin := (exists_ncard_le_of_pairwise hρ0 hρtop hball ha).choose_spec S hsep |>.1
  refine ⟨S, ρ, hfin, ?_, ?_, hle, infEDist_le_of_absorbing habs, fun u _ => hball u,
    pairwiseDisjoint_closedBall_of_pairwise hρ0 hρtop hsep,
    fun u hu s hs => le_two_mul_of_absorbing hρtop hsep habs hu hs⟩
  · obtain ⟨u, hu, -⟩ := habs (Classical.arbitrary T)
    exact ⟨u, hu⟩
  · have := card_mul_le_one_of_pairwise hρ0 hρtop hball hsep (F := hfin.toFinset) (by simp)
    have he : S.encard = (hfin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    rw [he]
    simpa using this

end Separated

/-! ### Theorem 2.2.20 -/

section Main

/-- Superadditivity of the lower Lebesgue integral over series (no measurability needed). -/
theorem tsum_lintegral_le_lintegral_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ≥0∞) : ∑' n, ∫⁻ x, f n x ∂μ ≤ ∫⁻ x, ∑' n, f n x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have h : ∀ N, ∑ n ∈ Finset.range N, ∫⁻ x, f n x ∂μ ≤ ∫⁻ x, ∑ n ∈ Finset.range N, f n x ∂μ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      calc ∑ n ∈ Finset.range N, ∫⁻ x, f n x ∂μ + ∫⁻ x, f N x ∂μ
          ≤ ∫⁻ x, ∑ n ∈ Finset.range N, f n x ∂μ + ∫⁻ x, f N x ∂μ := by gcongr
        _ ≤ ∫⁻ x, (∑ n ∈ Finset.range N, f n x + f N x) ∂μ := le_lintegral_add _ _
  exact (h N).trans (lintegral_mono fun x => ENNReal.sum_le_tsum _)

theorem tsum_succ_le_tsum (f : ℕ → ℝ≥0∞) : ∑' j, f (j + 1) ≤ ∑' j, f j :=
  ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) f

theorem tsum_subtype_eq_sum_toFinset {T : Type*} {s : Set T} (hs : s.Finite) (f : T → ℝ≥0∞) :
    ∑' u : s, f u = ∑ u ∈ hs.toFinset, f u := by
  rw [tsum_subtype, tsum_eq_sum (s := hs.toFinset) fun b hb =>
    indicator_of_notMem (by simpa using hb) f]
  exact Finset.sum_congr rfl fun u hu => indicator_of_mem (hs.mem_toFinset.1 hu) f

/-- `∑ⱼ M 2⁻ʲ 4⁻ʲ 4ʲ = 2 M`. -/
theorem tsum_div_two_pow_div_four_pow_mul (M : ℝ≥0∞) :
    ∑' j : ℕ, M / 2 ^ j / 4 ^ j * 4 ^ j = 2 * M := by
  have h : ∀ j : ℕ, M / 2 ^ j / 4 ^ j * 4 ^ j = M * 2⁻¹ ^ j := fun j => by
    rw [ENNReal.div_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by simp)),
      div_eq_mul_inv, ENNReal.inv_pow]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]

/-- **Theorem 2.2.20** (majorizing measure, p. 163). Let `ψ` be a Young function with
`ψ(4) ≥ 1`. For every Borel probability measure `μ` on a nonempty semimetric space `T` there is a
`ψ`-admissible sequence of nonempty sets `Tⱼ` with
`sup_t ∑ⱼ d(t, Tⱼ) 4ʲ + ∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ ≤
K sup_t ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`, where `K = 72 + 6 ψ(4)` depends only on `ψ`.
Generalizations: `T` is a pseudo-emetric space with an opens-measurable σ-algebra. See the module
docstring for the repairs of the book's proof (existence of minimizers, the level `j = 0`). -/
theorem IsYoung.exists_admissible_le_majorizingIntegral (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) :
    ∃ K : ℝ≥0, ∀ {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
      [Nonempty T] (μ : Measure T) [IsProbabilityMeasure μ],
      ∃ S : ℕ → Set T, IsAdmissibleSeq ψ S ∧ (∀ j, (S j).Nonempty) ∧
        (⨆ t, chainSum S t) + chainAvg ψ S ≤ K * ⨆ t, majorizingIntegral ψ μ t := by
  classical
  set κψ : ℝ≥0 := (ψ 4 / 4).toNNReal with hκψ
  refine ⟨72 + 24 * κψ, fun {T} _ _ _ _ μ _ => ?_⟩
  set M := ⨆ t, majorizingIntegral ψ μ t with hM
  set t₀ : T := Classical.arbitrary T
  have hψj : ∀ j : ℕ, j ≠ 0 → 1 ≤ ENNReal.ofReal (ψ (4 ^ j)) := fun j hj =>
    ENNReal.one_le_ofReal.2 (hψ.one_le_four_pow hψ4 hj)
  have hI : ∀ t, majorizingIntegral ψ μ t ≤ M := fun t =>
    le_iSup (fun t => majorizingIntegral ψ μ t) t
  have hDM : ∀ t, eccDist t ≤ κψ * M := fun t =>
    (hψ.eccDist_le_majorizingIntegral hψ4 t).trans (by
      rw [hκψ, ENNReal.ofReal]; gcongr; exact hI t)
  -- the trivial sequence `Tⱼ = {t₀}`
  have hadm₁ : IsAdmissibleSeq ψ (fun _ => ({t₀} : Set T)) :=
    ⟨by simp, fun j hj => by simpa using hψj j (by omega)⟩
  have havg₁ : chainAvg ψ (fun _ => ({t₀} : Set T)) = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun j => ?_
    rw [ENNReal.tsum_eq_zero.2 fun u => by rw [infEDist_zero_of_mem u.2, zero_mul], mul_zero]
  have hK0 : ((72 + 24 * κψ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    have : (0 : ℝ≥0) < 72 + 24 * κψ := by positivity
    exact_mod_cast this.ne'
  by_cases hMtop : M = ⊤
  · refine ⟨fun _ => {t₀}, hadm₁, fun _ => singleton_nonempty _, ?_⟩
    rw [hMtop, ENNReal.mul_top hK0]
    exact le_top
  by_cases hM0 : M = 0
  · refine ⟨fun _ => {t₀}, hadm₁, fun _ => singleton_nonempty _, ?_⟩
    rw [havg₁, add_zero]
    refine iSup_le fun t => (ENNReal.tsum_eq_zero.2 fun j => ?_).le.trans zero_le
    have hD : eccDist t = 0 := by
      have := hDM t; rw [hM0, mul_zero, nonpos_iff_eq_zero] at this; exact this
    have : edist t t₀ = 0 := nonpos_iff_eq_zero.1 (hD ▸ edist_le_eccDist t t₀)
    simp only [infEDist_singleton, this, zero_mul]
  -- the main case `0 < M < ∞`
  have hMpos : 0 < M := pos_iff_ne_zero.2 hM0
  set a : ℕ → ℝ≥0∞ := fun n => (ENNReal.ofReal (ψ (4 ^ n)))⁻¹ with ha
  have ha0 : ∀ n, 0 < a n := fun n => ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  have ha1 : ∀ n, n ≠ 0 → a n ≤ 1 := fun n hn => ENNReal.inv_le_one.2 (hψj n hn)
  set η : ℕ → ℝ≥0∞ := fun n => M / 2 ^ n / 4 ^ n with hη
  have hη0 : ∀ n, 0 < η n := fun n => ENNReal.div_pos (ENNReal.div_pos hM0
    (ENNReal.pow_ne_top (by simp))).ne' (ENNReal.pow_ne_top (by simp))
  have hηtop : ∀ n, η n ≠ ⊤ := fun n => ENNReal.div_ne_top (ENNReal.div_ne_top hMtop
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))
  have hBtop : (κψ : ℝ≥0∞) * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hMtop
  have level := fun n : ℕ => exists_level_set (μ := μ) (ha0 (n + 1)) (hη0 (n + 1))
    (hηtop (n + 1)) hBtop fun t => (massRadius_le_eccDist (ha1 (n + 1) (by omega))).trans (hDM t)
  choose S' ρ hfin hne hcard hρle hinf hball hdisj hdouble using level
  set S : ℕ → Set T := fun n => if n = 0 then {t₀} else S' (n - 1) with hS
  have hS0 : S 0 = {t₀} := by simp [hS]
  have hSs : ∀ j, S (j + 1) = S' j := fun j => by simp [hS]
  set r : ℕ → T → ℝ≥0∞ := fun n t => if n = 0 then eccDist t else massRadius μ (a n) t with hr
  have hr0 : ∀ t, r 0 t = eccDist t := fun t => by simp [hr]
  have hrs : ∀ j t, r (j + 1) t = massRadius μ (a (j + 1)) t := fun j t => by simp [hr]
  -- per-level facts
  have F1 : ∀ n t, infEDist t (S n) ≤ 4 * η n + 8 * r n t := by
    intro n t
    rcases n with _ | j
    · rw [hS0, hr0, infEDist_singleton]
      calc edist t t₀ ≤ eccDist t := edist_le_eccDist t t₀
        _ ≤ 8 * eccDist t := le_mul_of_one_le_left zero_le (by norm_num)
        _ ≤ 4 * η 0 + 8 * eccDist t := le_add_self
    · rw [hSs, hrs]
      calc infEDist t (S' j) ≤ 4 * ρ j t := hinf j t
        _ ≤ 4 * (η (j + 1) + 2 * massRadius μ (a (j + 1)) t) := by gcongr; exact hρle j t
        _ = 4 * η (j + 1) + 8 * massRadius μ (a (j + 1)) t := by ring
  have F3 : ∀ n s u, r n u ≤ r n s + edist s u := by
    intro n s u
    rcases n with _ | j
    · rw [hr0, hr0]; exact eccDist_le_add s u
    · rw [hrs, hrs]; exact massRadius_le_add s u
  have FR : ∀ t, ∑' n, r n t * 4 ^ n ≤ (κψ + 2) * M := by
    intro t
    rw [tsum_eq_zero_add' ENNReal.summable, hr0, pow_zero, mul_one]
    have h3 := hψ.three_mul_tsum_massRadius_le hψ4 (μ := μ) t
    have hX : ∑' j, r (j + 1) t * 4 ^ (j + 1) ≤ 2 * M := by
      simp_rw [hrs]
      refine (ENNReal.mul_le_mul_iff_right (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by simp)).1 ?_
      calc 3 * ∑' j, massRadius μ (a (j + 1)) t * 4 ^ (j + 1)
          ≤ 4 * majorizingIntegral ψ μ t := h3
        _ ≤ 4 * M := by gcongr; exact hI t
        _ ≤ 3 * (2 * M) := by rw [← mul_assoc]; gcongr; norm_num
    calc eccDist t + ∑' j, r (j + 1) t * 4 ^ (j + 1) ≤ κψ * M + 2 * M := add_le_add (hDM t) hX
      _ = (κψ + 2) * M := by ring
  have FE : ∑' n, η n * 4 ^ n = 2 * M := tsum_div_two_pow_div_four_pow_mul M
  -- the first series
  have part1 : ⨆ t, chainSum S t ≤ 4 * (2 * M) + 8 * ((κψ + 2) * M) := by
    refine iSup_le fun t => ?_
    calc chainSum S t = ∑' n, infEDist t (S n) * 4 ^ n := rfl
      _ ≤ ∑' n, (4 * (η n * 4 ^ n) + 8 * (r n t * 4 ^ n)) := ENNReal.tsum_le_tsum fun n => by
          calc infEDist t (S n) * 4 ^ n ≤ (4 * η n + 8 * r n t) * 4 ^ n := by gcongr; exact F1 n t
            _ = _ := by ring
      _ = 4 * ∑' n, η n * 4 ^ n + 8 * ∑' n, r n t * 4 ^ n := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ 4 * (2 * M) + 8 * ((κψ + 2) * M) := by rw [FE]; gcongr; exact FR t
  -- the second series
  set g : ℕ → T → ℝ≥0∞ := fun j s =>
    4 * η j + 8 * r j s + 8 * (2 * η (j + 1) + 4 * r (j + 1) s) with hg
  have hterm : ∀ j, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
      ∑' u : S (j + 1), infEDist (u : T) (S j) ≤ ∫⁻ s, g j s ∂μ := by
    intro j
    have hfin' : (S (j + 1)).Finite := by rw [hSs]; exact hfin j
    rw [tsum_subtype_eq_sum_toFinset hfin' (fun u => infEDist u (S j)), Finset.mul_sum]
    have hpt : ∀ u ∈ hfin'.toFinset, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ * infEDist u (S j) ≤
        ∫⁻ s in closedEBall u (ρ j u), g j s ∂μ := by
      intro u hu
      have hu' : u ∈ S' j := by rw [← hSs]; exact hfin'.mem_toFinset.1 hu
      refine le_trans ?_ (iInf_mul_le_setLIntegral (g j) isClosed_closedEBall.measurableSet)
      rw [mul_comm]
      refine mul_le_mul' (le_iInf₂ fun s hs => ?_) (hball j u hu')
      have hsu : edist s u ≤ ρ j u := mem_closedEBall.1 hs
      have hρs : ρ j u ≤ 2 * η (j + 1) + 4 * r (j + 1) s := by
        rw [hrs]
        calc ρ j u ≤ 2 * ρ j s := hdouble j u hu' s hsu
          _ ≤ 2 * (η (j + 1) + 2 * massRadius μ (a (j + 1)) s) := by gcongr; exact hρle j s
          _ = 2 * η (j + 1) + 4 * massRadius μ (a (j + 1)) s := by ring
      calc infEDist u (S j) ≤ 4 * η j + 8 * r j u := F1 j u
        _ ≤ 4 * η j + 8 * (r j s + edist s u) := by gcongr; exact F3 j s u
        _ ≤ 4 * η j + 8 * (r j s + (2 * η (j + 1) + 4 * r (j + 1) s)) := by
            gcongr; exact hsu.trans hρs
        _ = g j s := by simp only [hg]; ring
    calc ∑ u ∈ hfin'.toFinset, (ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ * infEDist u (S j)
        ≤ ∑ u ∈ hfin'.toFinset, ∫⁻ s in closedEBall u (ρ j u), g j s ∂μ := Finset.sum_le_sum hpt
      _ = ∫⁻ s in ⋃ u ∈ hfin'.toFinset, closedEBall u (ρ j u), g j s ∂μ :=
          (lintegral_biUnion_finset ((hdisj j).subset (by
            intro u hu; rw [← hSs]; exact hfin'.mem_toFinset.1 hu))
            (fun u _ => isClosed_closedEBall.measurableSet) _).symm
      _ ≤ ∫⁻ s, g j s ∂μ := setLIntegral_le_lintegral _ _
  have hgsum : ∀ s, ∑' j, g j s * 4 ^ j ≤ 4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M)) := by
    intro s
    have hexp : ∀ j, g j s * 4 ^ j = 4 * (η j * 4 ^ j) + 8 * (r j s * 4 ^ j) +
        (4 * (η (j + 1) * 4 ^ (j + 1)) + 8 * (r (j + 1) s * 4 ^ (j + 1))) := fun j => by
      simp only [hg]; ring
    simp_rw [hexp]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have hE' := tsum_succ_le_tsum fun j => η j * 4 ^ j
    have hR' := tsum_succ_le_tsum fun j => r j s * 4 ^ j
    calc 4 * ∑' j, η j * 4 ^ j + 8 * ∑' j, r j s * 4 ^ j +
          (4 * ∑' j, η (j + 1) * 4 ^ (j + 1) + 8 * ∑' j, r (j + 1) s * 4 ^ (j + 1))
        ≤ 4 * ∑' j, η j * 4 ^ j + 8 * ∑' j, r j s * 4 ^ j +
          (4 * ∑' j, η j * 4 ^ j + 8 * ∑' j, r j s * 4 ^ j) := by gcongr
      _ = 4 * (2 * ∑' j, η j * 4 ^ j) + 8 * (2 * ∑' j, r j s * 4 ^ j) := by ring
      _ ≤ 4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M)) := by rw [FE]; gcongr; exact FR s
  have part2 : chainAvg ψ S ≤ 4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M)) := by
    calc chainAvg ψ S
        = ∑' j, ((ENNReal.ofReal (ψ (4 ^ (j + 1))))⁻¹ *
            ∑' u : S (j + 1), infEDist (u : T) (S j)) * 4 ^ j := by
          refine tsum_congr fun j => ?_
          rw [ENNReal.tsum_mul_right, mul_assoc]
      _ ≤ ∑' j, (∫⁻ s, g j s ∂μ) * 4 ^ j := ENNReal.tsum_le_tsum fun j => by
          gcongr; exact hterm j
      _ = ∑' j, ∫⁻ s, g j s * 4 ^ j ∂μ := tsum_congr fun j =>
          (lintegral_mul_const' _ _ (ENNReal.pow_ne_top (by simp))).symm
      _ ≤ ∫⁻ s, ∑' j, g j s * 4 ^ j ∂μ := tsum_lintegral_le_lintegral_tsum _
      _ ≤ ∫⁻ _, (4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M))) ∂μ := lintegral_mono hgsum
      _ = 4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M)) := by
          rw [lintegral_const, measure_univ, mul_one]
  refine ⟨S, ⟨?_, fun j hj => ?_⟩, fun n => ?_, ?_⟩
  · rw [hS0]; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hSs]
    have h := ENNReal.le_inv_iff_mul_le.2 (hcard k)
    simp only [ha, inv_inv] at h
    exact h
  · rcases n with _ | k
    · rw [hS0]; exact singleton_nonempty _
    · rw [hSs]; exact hne k
  · calc (⨆ t, chainSum S t) + chainAvg ψ S
        ≤ (4 * (2 * M) + 8 * ((κψ + 2) * M)) +
          (4 * (2 * (2 * M)) + 8 * (2 * ((κψ + 2) * M))) := add_le_add part1 part2
      _ = ((72 + 24 * κψ : ℝ≥0) : ℝ≥0∞) * M := by push_cast; ring

/-- **Theorem 2.2.20 combined with Theorem 2.2.14** (p. 165): for Young functions `φ`, `ψ`
satisfying the compatibility condition of Theorem 2.2.14 and `ψ(4) ≥ 1`, there is a constant `K`
depending only on `φ`, `ψ`, `c` such that every separable process on a nonempty semimetric space
with `‖X_s − X_t‖_ψ ≤ C d(s, t)` satisfies, for every Borel probability measure `ν` on `T`,
`‖sup_{s,t} |X_s − X_t|‖_φ ≤ K C sup_t ∫₀^{D(t,T)} ψ⁻¹(1/ν(B(t, ε))) dε`. -/
theorem IsYoung.exists_genericChaining_majorizingIntegral (hφ : IsYoung φ) (hψ : IsYoung ψ)
    (hψ4 : 1 ≤ ψ 4) {c : ℝ≥0} (hc : ChainingCompatible φ ψ c) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [Nonempty T]
      (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      orliczNormENN φ (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * ⨆ t, majorizingIntegral ψ ν t := by
  obtain ⟨K₁, hK₁⟩ := hφ.exists_genericChaining hψ hc
  obtain ⟨K₂, hK₂⟩ := hψ.exists_admissible_le_majorizingIntegral hψ4
  refine ⟨K₁ * K₂, fun {Ω} _ μ _ {T} _ _ _ _ X hX C hinc D hD hsep ν _ => ?_⟩
  obtain ⟨S, hS, hne, hsum⟩ := hK₂ ν
  refine (hK₁ μ X hX C hinc D hD hsep S hS hne).trans ?_
  calc (K₁ : ℝ≥0∞) * C * ((⨆ t, chainSum S t) + chainAvg ψ S)
      ≤ K₁ * C * (K₂ * ⨆ t, majorizingIntegral ψ ν t) := by gcongr
    _ = ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) * C * ⨆ t, majorizingIntegral ψ ν t := by push_cast; ring

/-- **Theorem 2.2.20 combined with Theorem 2.2.14, exponential case** (p. 165): for
`ψ = ψ_p`, `p ≥ 1`, there is a constant `K` depending only on `p` such that
`‖sup_{s,t} |X_s − X_t|‖_{ψ_p} ≤ K C sup_t ∫₀^{D(t,T)} ψ_p⁻¹(1/ν(B(t, ε))) dε` for every separable
process with `‖X_s − X_t‖_{ψ_p} ≤ C d(s, t)` and every Borel probability measure `ν` on `T`. (The
book's display on p. 165 uses `√(log(1/ν(B)))`, comparable to `ψ_2⁻¹(1/ν(B))` up to constants
for `ν(B) ≤ 1/2`.) -/
theorem exists_genericChaining_psiExp_majorizingIntegral {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {T : Type*} [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] [Nonempty T]
      (X : T → Ω → ℝ), (∀ t, AEMeasurable (X t) μ) →
      ∀ C : ℝ≥0, (∀ s t, orliczNorm (psiExp p) (fun ω => X s ω - X t ω) μ ≤ C * edist s t) →
      ∀ (D : Set T), D.Countable →
      ((fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[μ]
        fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      orliczNormENN (psiExp p) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) μ ≤
        K * C * ⨆ t, majorizingIntegral (psiExp p) ν t := by
  have hψ4 : 1 ≤ psiExp p 4 := by
    rw [psiExp]
    have h1 : (1 : ℝ) ≤ 4 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    have := Real.add_one_le_exp ((4 : ℝ) ^ p)
    linarith
  obtain ⟨K₂, hK₂⟩ := (isYoung_psiExp hp).exists_admissible_le_majorizingIntegral hψ4
  refine ⟨180 * K₂, fun {Ω} _ μ _ {T} _ _ _ _ X hX C hinc D hD hsep ν _ => ?_⟩
  obtain ⟨S, hS, hne, hsum⟩ := hK₂ ν
  refine (genericChaining_psiExp hp μ X hX C hinc D hD hsep S hS hne).trans ?_
  calc 180 * (C : ℝ≥0∞) * ⨆ t, chainSum S t
      ≤ 180 * C * (K₂ * ⨆ t, majorizingIntegral (psiExp p) ν t) := by
        gcongr
        exact le_add_self.trans (by rw [add_comm]; exact hsum)
    _ = ((180 * K₂ : ℝ≥0) : ℝ≥0∞) * C * ⨆ t, majorizingIntegral (psiExp p) ν t := by
        push_cast; ring

end Main

end EmpiricalProcess
