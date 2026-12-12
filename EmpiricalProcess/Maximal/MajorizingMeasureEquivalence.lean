/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasureMinimax
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Moments.Variance

/-!
# Majorizing measures: Propositions 2.2.21 and 2.2.23

van der Vaart and Wellner (2023), §2.2.6, pp. 165–167. For a Young function `ψ` and a semimetric
space `(T, d)` the book compares four quantities (p. 166):

* `S(T, d, ψ) = sup_X E sup_{s,t} |X_s − X_t|`, over separable processes with
  `‖X_s − X_t‖_ψ ≤ d(s, t)` (`expectedSupBound`);
* `M̄(T, d, ψ) = sup_μ ∫ ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε dμ(t)` (`majorizingSup`);
* `M(T, d, ψ) = inf_μ sup_t ∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε` (`majorizingInf`);
* `A(T, d, ψ) = inf_{(Tⱼ)} (sup_t ∑ⱼ d(t, Tⱼ) 4ʲ + ∑ⱼ ψ(4ʲ⁺¹)⁻¹ ∑_{t ∈ Tⱼ₊₁} d(t, Tⱼ) 4ʲ)` over
  `ψ`-admissible sequences (`admissibleInf`).

## Main declarations

* `IsYoung.exists_expectedSupBound_le_admissibleInf`: `S ≤ K A` for every semimetric space
  (Theorem 2.2.14 with `φ(x) = x`), when `ψ(1) > 0`.
* `IsYoung.exists_admissibleInf_le_majorizingInf`: `A ≤ K M` (Theorem 2.2.20), when `ψ(4) ≥ 1`;
  `one_le_of_admissibleInf_ne_top`: `A < ∞` forces `ψ(4) ≥ 1`.
* `IsYoung.majorizingInf_le_two_mul_majorizingSup`: `M ≤ 2 M̄` (Problem 2.2.21).
* `MajorizingSupLeExpectedSupBound`: the result of Bednorz (2010) cited in the proof of
  Proposition 2.2.23, `M̄ ≲ S` for `p`-concave metrics, as an explicit hypothesis.
* `IsYoung.exists_majorizingMeasure_equivalence_of_pConcave`: **Proposition 2.2.23** for a
  `p`-concave compact metric space (the assertion "if `dᵖ` is a metric for some `p > 1`, these
  quantities are also equivalent to `S(T, d, ψ)`"), assuming the cited result of Bednorz (2010).
* `GaussianContinuityMajorizingCriterion`: **Proposition 2.2.21** (continuity of Gaussian
  processes through majorizing measures), which the book cites from Talagrand and Ledoux and
  Talagrand (1991), as an explicit hypothesis.

## Implementation notes

* The book writes "infimum" for the supremum in the definition of `S(T, d, ψ)` (p. 166); `S` is a
  supremum, as its display shows. The processes in `S` live on probability spaces in `Type`.
* Separability is in the sense of Theorem 2.2.4 (the supremum over `T` is almost surely the
  supremum over a countable set). Expectations of suprema are lower Lebesgue integrals.
* `A < ∞` forces `ψ(4) ≥ 1` on a nonempty space (`one_le_of_admissibleInf_ne_top`), so the
  hypothesis `ψ(4) ≥ 1` of Theorem 2.2.20, which Proposition 2.2.23 does not state, is implied by
  the proposition's hypothesis that `A(T, d, ψ)` is finite.
* The growth condition of Proposition 2.2.23 is printed `ψ(2x) ≥ 2Cψ(x)` for `x ≥ 0` and some
  `C > 1`. It enters only through the cited results of Bednorz; the book's own steps need
  `ψ(1) > 0`, which is assumed separately: the growth condition does not imply it
  (`ψ(x) = (x² − 4)⁺` satisfies it with `C = 2` and has `ψ(1) = 0`).
* The first assertion of Proposition 2.2.23 for a general (not `p`-concave) metric, for a given
  compact ultrametric `ρ ≥ d`, is in `EmpiricalProcess.Maximal.MajorizingMeasureUltrametric`.
  Not formalized: the existence of `ρ` (Bednorz (2012)), and the
  "finally" clause for exponential `ψ` with `A` reduced to its first series. Comparing the
  majorizing measure functionals for `d` and for `ρ` needs probability measures for the Borel
  σ-algebras of two different topologies, and the book's claim that the quantities for `d` are
  bounded by those for `ρ` is immediate for `M` (restrict a `ρ`-Borel measure) but for `M̄` needs
  every `d`-Borel probability measure to extend to the `ρ`-Borel σ-algebra, which the book does not
  address. When `(T, ρ)` is compact, as assumed in
  `EmpiricalProcess.Maximal.MajorizingMeasureUltrametric`, the identity is a homeomorphism and
  the two σ-algebras agree.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

variable {ψ : ℝ → ℝ}

/-! ### The four quantities -/

section Quantities

variable (ψ) (T : Type*) [PseudoEMetricSpace T]

/-- `S(T, d, ψ)` (p. 166): the supremum of `E sup_{s,t} |X_s − X_t|` over separable processes
`X` (on probability spaces in `Type`) with `‖X_s − X_t‖_ψ ≤ d(s, t)`. -/
noncomputable def expectedSupBound : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : T → Ω → ℝ) (_ : ∀ t, AEMeasurable (X t) P)
    (_ : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) P ≤ edist s t)
    (D : Set T) (_ : D.Countable)
    (_ : (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) ≤ᵐ[P]
      fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ),
    ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂P

/-- `A(T, d, ψ)` (p. 166): the infimum over `ψ`-admissible sequences of the two generic chaining
series of Theorem 2.2.14. -/
noncomputable def admissibleInf : ℝ≥0∞ :=
  ⨅ (S : ℕ → Set T) (_ : IsAdmissibleSeq ψ S), (⨆ t, chainSum S t) + chainAvg ψ S

variable [MeasurableSpace T]

/-- `M(T, d, ψ)` (p. 166): the infimum over probability measures `μ` of the supremum over `t` of
the majorizing integral `∫₀^{D(t,T)} ψ⁻¹(1/μ(B(t, ε))) dε`. -/
noncomputable def majorizingInf : ℝ≥0∞ :=
  ⨅ μ : ProbabilityMeasure T, ⨆ t, majorizingIntegral ψ (μ : Measure T) t

/-- `M̄(T, d, ψ)` (p. 166): the supremum over probability measures `μ` of the `μ`-average of the
majorizing integral. -/
noncomputable def majorizingSup : ℝ≥0∞ :=
  ⨆ μ : ProbabilityMeasure T, ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂μ

end Quantities

/-! ### The three inequalities valid for every metric -/

theorem isYoung_id : IsYoung fun x : ℝ => x :=
  ⟨convexOn_id (convex_Ici 0), rfl, fun _ hx => hx, ⟨1, zero_le_one, one_ne_zero⟩⟩

/-- `φ(x) = x` and `ψ` satisfy the condition of Theorem 2.2.14 with `c = 1` when `ψ(1) > 0`. -/
theorem IsYoung.chainingCompatible_id (hψ : IsYoung ψ) (hψ1 : 0 < ψ 1) :
    ChainingCompatible (fun x : ℝ => x) ψ 1 := by
  intro x y hx hxy
  simp only [NNReal.coe_one, one_mul] at hxy ⊢
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hψx : 0 < ψ x := lt_of_lt_of_le hψ1 (hψ.monotoneOn (mem_Ici.2 zero_le_one)
    (mem_Ici.2 hx0.le) hx)
  have hconv := hψ.le_mul_self (t := x / y) (x := y) (div_nonneg hx0.le hy0.le)
    ((div_le_one hy0).2 hxy) hy0.le
  rw [div_mul_cancel₀ _ hy0.ne'] at hconv
  rw [div_le_div_iff₀ hx0 hψx]
  have : ψ x * y ≤ x / y * ψ y * y := by gcongr
  calc y * ψ x = ψ x * y := mul_comm _ _
    _ ≤ x / y * ψ y * y := this
    _ = ψ y * x := by field_simp

/-- **`S ≤ K A`** (proof of Proposition 2.2.23, p. 166, "by Theorem 2.2.14"): for a Young function
with `ψ(1) > 0` there is a constant `K` such that `S(T, d, ψ) ≤ K A(T, d, ψ)` for every semimetric
space. The proof applies Theorem 2.2.14 with `φ(x) = x`, for which `‖·‖_φ` is the `L₁`-norm.
Generalization: `T` is a pseudo-emetric space. -/
theorem IsYoung.exists_expectedSupBound_le_admissibleInf (hψ : IsYoung ψ) (hψ1 : 0 < ψ 1) :
    ∃ K : ℝ≥0, ∀ (T : Type*) [PseudoEMetricSpace T],
      expectedSupBound ψ T ≤ K * admissibleInf ψ T := by
  obtain ⟨K₁, hK₁⟩ := isYoung_id.exists_genericChaining hψ (hψ.chainingCompatible_id hψ1)
  obtain ⟨κ, hκ⟩ := isYoung_id.exists_lintegral_le
  refine ⟨κ * K₁ + 1, fun T _ => ?_⟩
  refine iSup_le fun Ω => iSup_le fun _ => iSup_le fun P => iSup_le fun _ => iSup_le fun X =>
    iSup_le fun hX => iSup_le fun hinc => iSup_le fun D => iSup_le fun hD => iSup_le fun hsep =>
      ?_
  have hK0 : ((κ * K₁ + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  simp only [admissibleInf, ENNReal.mul_iInf_of_ne hK0 ENNReal.coe_ne_top]
  refine le_iInf fun S => le_iInf fun hS => ?_
  by_cases hne : ∀ j, (S j).Nonempty
  · have hinc' : ∀ s t, orliczNorm ψ (fun ω => X s ω - X t ω) P ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist s t :=
      fun s t => by simpa using hinc s t
    have hmeas : AEMeasurable (fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) P :=
      AEMeasurable.biSup D hD fun s _ => AEMeasurable.biSup D hD fun t _ =>
        ((hX s).sub (hX t)).enorm
    calc ∫⁻ ω, ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ ∂P
        ≤ ∫⁻ ω, ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ ∂P := lintegral_mono_ae hsep
      _ ≤ κ * orliczNormENN (fun x : ℝ => x) (fun ω => ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ) P :=
          hκ P _ hmeas
      _ ≤ κ * orliczNormENN (fun x : ℝ => x) (fun ω => ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ) P := by
          gcongr
          exact isYoung_id.orliczNormENN_mono fun ω =>
            iSup₂_le fun s _ => iSup₂_le fun t _ => le_iSup_of_le s (le_iSup_of_le t le_rfl)
      _ ≤ κ * (K₁ * (1 : ℝ≥0) * ((⨆ t, chainSum S t) + chainAvg ψ S)) := by
          gcongr
          exact hK₁ P X hX 1 hinc' D hD hsep S hS hne
      _ ≤ ((κ * K₁ + 1 : ℝ≥0) : ℝ≥0∞) * ((⨆ t, chainSum S t) + chainAvg ψ S) := by
          rw [← mul_assoc, ENNReal.coe_one, mul_one]
          gcongr
          push_cast
          exact le_self_add
  · push Not at hne
    obtain ⟨j, hj⟩ := hne
    rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
    · simp
    have htop : chainSum S t₀ = ⊤ := by
      refine eq_top_iff.2 ((le_of_eq ?_).trans (ENNReal.le_tsum j))
      rw [hj, infEDist_empty, ENNReal.top_mul (by simp)]
    rw [show (⨆ t, chainSum S t) = ⊤ from eq_top_iff.2 (htop ▸ le_iSup _ t₀), top_add,
      ENNReal.mul_top (by simp)]
    exact le_top

/-- If `A(T, d, ψ) < ∞` on a nonempty space, then `ψ(4) ≥ 1`: otherwise `T₁` must be empty. -/
theorem one_le_of_admissibleInf_ne_top {T : Type*} [PseudoEMetricSpace T] [Nonempty T]
    (h : admissibleInf ψ T ≠ ⊤) : 1 ≤ ψ 4 := by
  by_contra hlt
  push Not at hlt
  refine h (eq_top_iff.2 (le_iInf fun S => le_iInf fun hS => ?_))
  have hS1 : S 1 = ∅ := by
    have h1 := hS.2 1 le_rfl
    rw [pow_one] at h1
    have hlt1 : ((S 1).encard : ℝ≥0∞) < 1 := lt_of_le_of_lt h1 (ENNReal.ofReal_lt_one.2 hlt)
    have : (S 1).encard < 1 := by exact_mod_cast hlt1
    exact Set.encard_eq_zero.1 (Order.lt_one_iff.1 this)
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have htop : chainSum S t₀ = ⊤ := by
    refine eq_top_iff.2 ((le_of_eq ?_).trans (ENNReal.le_tsum 1))
    rw [hS1, infEDist_empty, ENNReal.top_mul (by simp)]
  exact le_add_right (htop ▸ le_iSup (fun t => chainSum S t) t₀)

/-- **`A ≤ K M`** (proof of Proposition 2.2.23, p. 166, "by Theorem 2.2.20"): for a Young function
with `ψ(4) ≥ 1` there is a constant `K` with `A(T, d, ψ) ≤ K M(T, d, ψ)` for every nonempty
semimetric space with an opens-measurable σ-algebra. -/
theorem IsYoung.exists_admissibleInf_le_majorizingInf (hψ : IsYoung ψ) (hψ4 : 1 ≤ ψ 4) :
    ∃ K : ℝ≥0, ∀ (T : Type*) [PseudoEMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
      [Nonempty T], admissibleInf ψ T ≤ K * majorizingInf ψ T := by
  obtain ⟨K₀, hK₀⟩ := hψ.exists_admissible_le_majorizingIntegral hψ4
  refine ⟨K₀ + 1, fun T _ _ _ _ => ?_⟩
  rw [majorizingInf, ENNReal.mul_iInf_of_ne (by simp) ENNReal.coe_ne_top]
  refine le_iInf fun μ => ?_
  obtain ⟨S, hS, -, hsum⟩ := hK₀ (μ : Measure T)
  refine (iInf₂_le S hS).trans (hsum.trans ?_)
  gcongr
  exact_mod_cast le_self_add

/-- **`M ≤ 2 M̄`**: Problem 2.2.21 (p. 169) in the notation of p. 166. -/
theorem IsYoung.majorizingInf_le_two_mul_majorizingSup (hψ : IsYoung ψ) {T : Type*}
    [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T] :
    majorizingInf ψ T ≤ 2 * majorizingSup ψ T :=
  hψ.iInf_iSup_majorizingIntegral_le_two_mul_of_compactSpace

/-! ### Proposition 2.2.23 for `p`-concave metrics -/

/-- The result of Bednorz (2010) cited in the proof of Proposition 2.2.23 (p. 166): for a Young
function `ψ` with `ψ(2x) ≥ 2Cψ(x)` (`x ≥ 0`, some `C > 1`) and `p > 1` there is a constant `K` with
`M̄(T, d, ψ) ≤ K S(T, d, ψ)` for every compact metric space whose metric is `p`-concave
(`dᵖ` is a metric). [W. Bednorz, *Majorizing measures on metric spaces*, C. R. Math. Acad. Sci.
Paris 348 (2010).] This is the book's reading of the cited result, with `S` as defined on
p. 166 (`expectedSupBound`: separable real-valued processes on `T`, suprema over all of `T`); it
has not been checked against the paper, in particular whether the paper's `S` is taken over
finite index sets or over processes with values in `[−∞, ∞]`. It is used here as an explicit
hypothesis, true for such `ψ` and `p > 1` by the cited paper as the book states it. No example
of the hypothesis can be given here, since it is a statement about all compact `p`-concave
spaces. -/
def MajorizingSupLeExpectedSupBound (ψ : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ K : ℝ≥0, ∀ (T : Type) [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T],
    (∀ s t u : T, edist s t ^ p ≤ edist s u ^ p + edist u t ^ p) →
      majorizingSup ψ T ≤ K * expectedSupBound ψ T

/-- **Proposition 2.2.23** (p. 166), the `p`-concave case: let `ψ` be a Young function with
`ψ(1) > 0` and `p > 1` such that the cited result of Bednorz (2010)
(`MajorizingSupLeExpectedSupBound ψ p`) holds. There is a constant `K` such that for every
nonempty compact metric space `(T, d)` with `dᵖ` a metric and `A(T, d, ψ) < ∞`,

`S ≤ K A`, `A ≤ K M`, `M ≤ 2 M̄` and `M̄ ≤ K S`,

so that `S(T, d, ψ)`, `A(T, d, ψ)`, `M(T, d, ψ)` and `M̄(T, d, ψ)` are equivalent up to
multiplicative constants depending only on `ψ` and `p`. The book's growth condition
`ψ(2x) ≥ 2Cψ(x)` enters only through the cited result (it does not imply `ψ(1) > 0`, which is
assumed), and so does `p > 1`, which is assumed to match the range of the cited result. The
general (not `p`-concave) assertion, for a given compact ultrametric `ρ ≥ d`, is
`IsYoung.exists_majorizingMeasure_equivalence_of_ultrametric`. -/
theorem IsYoung.exists_majorizingMeasure_equivalence_of_pConcave (hψ : IsYoung ψ)
    (hψ1 : 0 < ψ 1) {p : ℝ} (_hp : 1 < p) (hB : MajorizingSupLeExpectedSupBound ψ p) :
    ∃ K : ℝ≥0, ∀ (T : Type) [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
      [Nonempty T], (∀ s t u : T, edist s t ^ p ≤ edist s u ^ p + edist u t ^ p) →
      admissibleInf ψ T ≠ ⊤ →
      expectedSupBound ψ T ≤ K * admissibleInf ψ T ∧
      admissibleInf ψ T ≤ K * majorizingInf ψ T ∧
      majorizingInf ψ T ≤ 2 * majorizingSup ψ T ∧
      majorizingSup ψ T ≤ K * expectedSupBound ψ T := by
  obtain ⟨K₁, hK₁⟩ := hψ.exists_expectedSupBound_le_admissibleInf hψ1
  obtain ⟨K₃, hK₃⟩ := hB
  by_cases hψ4 : 1 ≤ ψ 4
  · obtain ⟨K₂, hK₂⟩ := hψ.exists_admissibleInf_le_majorizingInf hψ4
    refine ⟨K₁ + K₂ + K₃, fun T _ _ _ _ _ hp _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · refine (hK₁ T).trans ?_
      gcongr
      exact_mod_cast (le_add_right le_rfl).trans (le_add_right le_rfl)
    · refine (hK₂ T).trans ?_
      gcongr
      exact_mod_cast (le_add_left le_rfl).trans (le_add_right le_rfl)
    · exact hψ.majorizingInf_le_two_mul_majorizingSup
    · refine (hK₃ T hp).trans ?_
      gcongr
      exact_mod_cast le_add_left le_rfl
  · exact ⟨0, fun T _ _ _ _ _ _ hA => absurd (one_le_of_admissibleInf_ne_top hA) hψ4⟩

/-- Non-vacuity of the hypotheses on `T` in Proposition 2.2.23: on a finite space with finite
distances and `|T| ≤ ψ(4)`, `A(T, d, ψ) < ∞` (take `T₀ = {t₀}` and `Tⱼ = T` for `j ≥ 1`). -/
theorem admissibleInf_ne_top_of_finite (hψ : IsYoung ψ) {T : Type*} [Fintype T]
    [PseudoEMetricSpace T] [Nonempty T] (hT : ∀ s t : T, edist s t ≠ ⊤)
    (hcard : (Fintype.card T : ℝ) ≤ ψ 4) : admissibleInf ψ T ≠ ⊤ := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  set S : ℕ → Set T := fun j => if j = 0 then {t₀} else univ with hS
  have hadm : IsAdmissibleSeq ψ S := by
    refine ⟨by simp [hS], fun j hj => ?_⟩
    have hj0 : j ≠ 0 := by omega
    simp only [hS, hj0, ite_false, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    have h4 : ψ 4 ≤ ψ (4 ^ j) := hψ.monotoneOn (mem_Ici.2 (by norm_num))
      (mem_Ici.2 (by positivity)) (le_self_pow₀ (by norm_num) hj0)
    rw [show ((Fintype.card T : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (Fintype.card T) by simp]
    exact ENNReal.ofReal_le_ofReal (hcard.trans h4)
  have hsum : ∀ t, chainSum S t ≤ edist t t₀ := by
    intro t
    rw [chainSum, tsum_eq_single 0 fun j hj => by
      simp [hS, hj, infEDist_zero_of_mem (mem_univ t)]]
    simp only [hS, ite_true, pow_zero, mul_one]
    exact infEDist_le_edist_of_mem (mem_singleton t₀)
  have hψ4 : 0 < ψ 4 := lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) hcard
  have havg : chainAvg ψ S ≠ ⊤ := by
    rw [chainAvg, tsum_eq_single 0 fun j hj => by
      simp [hS, hj, infEDist_zero_of_mem (mem_univ _)]]
    simp only [hS, zero_add, pow_one, ite_true, pow_zero, mul_one]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simpa using hψ4)) ?_
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun u _ => (lt_of_le_of_lt
      (infEDist_le_edist_of_mem (mem_singleton t₀)) (hT _ t₀).lt_top).ne
  refine ne_top_of_le_ne_top (b := (∑ t, edist t t₀) + chainAvg ψ S) ?_
    ((iInf₂_le S hadm).trans ?_)
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun t _ => hT t t₀, havg⟩
  · gcongr
    exact iSup_le fun t => (hsum t).trans (Finset.single_le_sum
      (f := fun t => edist t t₀) (fun _ _ => bot_le) (Finset.mem_univ t))

/-! ### Proposition 2.2.21 -/

/-- **Proposition 2.2.21** (p. 165), cited by the book from Ledoux and Talagrand (1991),
pp. 320–321 and (11.15) on p. 317, and Talagrand (2001): a separable zero-mean Gaussian process
`{X_t : t ∈ T}` with standard deviation semimetric `σ_X(s, t) = sd(X_s − X_t)` has almost all
sample paths uniformly `σ_X`-continuous and bounded if and only if some Borel probability measure
`μ` on `(T, σ_X)` satisfies

`lim_{δ ↓ 0} sup_t ∫₀^δ ψ₂⁻¹(1/μ(B(t, ε))) dε = 0`.

Here `ψ₂⁻¹(1/x) = √(log(1 + 1/x))`; the book's integrand `√(log(1/μ(B(t, ε))))` differs from it
by at most `√(log 2)` (as `μ(B) ≤ 1`), which changes `∫₀^δ` by at most `δ √(log 2)` and so does
not affect the condition. Separability is Doob's: a countable `D ⊆ T` such that almost surely
every `X_t` is the limit of `X_{tₙ}` along some sequence `tₙ ∈ D` converging to `t`. The process
lives on a probability space in `Type`; `T` is nonempty. Entered as an explicit hypothesis (the
book gives no proof); it is true by the cited theorem. -/
def GaussianContinuityMajorizingCriterion : Prop :=
  ∀ (T : Type) [PseudoMetricSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : T → Ω → ℝ),
    IsGaussianProcess X P → (∀ t, ∫ ω, X t ω ∂P = 0) →
    (∀ s t, dist s t = √(variance (fun ω => X s ω - X t ω) P)) →
    (∃ D : Set T, D.Countable ∧ ∀ᵐ ω ∂P, ∀ t, ∃ u : ℕ → T, (∀ n, u n ∈ D) ∧
      Tendsto u atTop (𝓝 t) ∧ Tendsto (fun n => X (u n) ω) atTop (𝓝 (X t ω))) →
    ((∀ᵐ ω ∂P, UniformContinuous (fun t => X t ω) ∧ BddAbove (range fun t => |X t ω|)) ↔
      ∃ μ : ProbabilityMeasure T, Tendsto (fun δ : ℝ => ⨆ t, ∫⁻ ε in Ioo 0 δ,
        youngInv (psiExp 2) ((μ : Measure T) (closedEBall t (ENNReal.ofReal ε)))⁻¹)
        (𝓝[>] 0) (𝓝 0))

end EmpiricalProcess
