/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Maximal.MajorizingMeasureEquivalence

/-!
# Proposition 2.2.23: passing to a larger (ultra)metric

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.2.6,
**Proposition 2.2.23** (p. 166, proof pp. 166–167), first assertion. For a Young function `ψ` and
a semimetric space `(T, d)` the book compares (p. 166)
`S(T, d, ψ)` (`expectedSupBound`), `M̄(T, d, ψ)` (`majorizingSup`), `M(T, d, ψ)`
(`majorizingInf`) and `A(T, d, ψ)` (`admissibleInf`). The first assertion of the proposition:
if `(T, d)` is compact and `A(T, d, ψ) < ∞`, there is a metric `ρ ≥ d` on `T` such that
`S(T, ρ, ψ)`, `M̄(T, ρ, ψ)`, `M(T, ρ, ψ)`, `A(T, ρ, ψ)`, `M(T, d, ψ)`, `M̄(T, d, ψ)` and
`A(T, d, ψ)` are equivalent up to multiplicative constants. The book's proof takes for `ρ` an
ultrametric with `A(T, ρ, ψ) ≲ A(T, d, ψ)`, constructed by W. Bednorz (2012), and applies to
`(T, ρ)` the `p`-concave case of the proposition, which rests on Bednorz (2010).

A second metric on the same set is represented by a type `U` with a bijection `e : U ≃ T` that
is `1`-Lipschitz, `d(e a, e b) ≤ ρ(a, b)` (for the book, `U = (T, ρ)` and `e` the identity).

## Main declarations

* `admissibleInf_le_of_lipschitzWith`, `expectedSupBound_le_of_lipschitzWith`,
  `majorizingInf_le_of_lipschitzWith`: **the comparisons of the proof (p. 167)**,
  `A(T, d, ψ) ≤ A(T, ρ, ψ)`, `S(T, d, ψ) ≤ S(T, ρ, ψ)` and `M(T, d, ψ) ≤ M(T, ρ, ψ)` for `d ≤ ρ`,
  for arbitrary pseudo-emetric spaces (for `M`, `e` measurable).
* `majorizingSup_le_of_lipschitzWith`: `M̄(T, d, ψ) ≤ M̄(T, ρ, ψ)` when in addition `e⁻¹` is
  measurable, so that every probability measure for `d` is one for `ρ`.
* `pConcave_of_ultrametric`: an ultrametric is `p`-concave for every `p > 0`.
* `IsYoung.exists_majorizingMeasure_equivalence_of_le_pConcave`: **Proposition 2.2.23, first
  assertion**, for a given compact `p`-concave metric `ρ ≥ d` with `A(T, ρ, ψ) ≤ K₀ A(T, d, ψ)`,
  under the cited result of Bednorz (2010) (`MajorizingSupLeExpectedSupBound`, an explicit
  hypothesis): all seven quantities lie between `A(T, d, ψ)/K` and `K A(T, d, ψ)`, with `K`
  depending only on `ψ`, `p` and `K₀`.
* `IsYoung.exists_majorizingMeasure_equivalence_of_ultrametric`: the same for a compact
  ultrametric `ρ ≥ d`, the case of the book's proof.
* `admissibleInf_le_of_fintype`, `edist_le_two_mul_admissibleInf`: an upper bound for `A` on a
  finite space and the lower bound `d(a, b) ≤ 2 A(T, d, ψ)`.
* `le_pConcave_hypotheses_threePoint`: non-vacuity of the hypotheses on the spaces, with
  `T = {0, 1, 3} ⊆ ℝ` (not an ultrametric) and an equilateral ultrametric triple `U`.

## Relation to the book

* **A gap in the proof: compactness of `(T, ρ)`.** The proof applies to `(T, ρ)` the two results
  that it uses for compact spaces: `M ≤ 2 M̄` (Problem 2.2.21, stated for compact metric spaces,
  `IsYoung.majorizingInf_le_two_mul_majorizingSup`) and `M̄ ≲ S` for `p`-concave metrics (cited
  from Bednorz (2010), entered here for compact spaces as in the `p`-concave case of the
  proposition). The proposition assumes `(T, d)` compact but says nothing about `(T, ρ)`, and a
  metric `ρ ≥ d` has a finer topology, in which `T` need not be compact (an ultrametric defined
  from a sequence of nested partitions of `[0, 1]` into half-open intervals makes those intervals
  open and closed, and `[0, 1]` is then not compact). The theorem here assumes `(T, ρ)` compact;
  compactness of `(T, d)` then follows and is not assumed.
  Compactness of `(T, ρ)` also settles the issue raised in the module docstring of
  `EmpiricalProcess.Maximal.MajorizingMeasureEquivalence`: a continuous bijection from a compact
  space onto a Hausdorff space is a homeomorphism, so `d` and `ρ` have the same Borel sets and
  `M̄(T, d, ψ) ≤ M̄(T, ρ, ψ)`.
* The existence of `ρ` (Bednorz (2012)) is not entered: the theorem takes `ρ` with
  `A(T, ρ, ψ) ≤ K₀ A(T, d, ψ)` as a hypothesis on the given space, so no claim about the cited
  construction (in particular about the compactness of the space it produces) is made.
* The growth condition of the proposition is printed `ψ(2x) ≥ 2Cψ(x)`, `x ≥ 0`, `C > 1`. It enters
  only through the cited results; the book's own steps need `ψ(1) > 0`, assumed here.
* The proposition's second assertion (`p`-concave `d`) is
  `IsYoung.exists_majorizingMeasure_equivalence_of_pConcave`. Its final assertion (exponential
  `ψ` and `A` with only the first series) is not formalized.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ψ : ℝ → ℝ}

/-! ### Comparisons for a `1`-Lipschitz bijection -/

section Compare

variable {T U : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace U]

theorem edist_le_of_lipschitzWith_one {e : U → T} (he : LipschitzWith 1 e) (a b : U) :
    edist (e a) (e b) ≤ edist a b := by
  simpa using he.edist_le_mul a b

theorem infEDist_image_le_of_lipschitzWith {e : U → T} (he : LipschitzWith 1 e) (a : U)
    (S : Set U) : infEDist (e a) (e '' S) ≤ infEDist a S :=
  le_infEDist.2 fun y hy =>
    (infEDist_le_edist_of_mem (mem_image_of_mem e hy)).trans (edist_le_of_lipschitzWith_one he a y)

/-- `A(T, d, ψ) ≤ A(T, ρ, ψ)` for `d ≤ ρ` (proof of Proposition 2.2.23, p. 167): a `ψ`-admissible
sequence for `ρ` is one for `d`, with smaller chaining series. -/
theorem admissibleInf_le_of_lipschitzWith (e : U ≃ T) (he : LipschitzWith 1 e) :
    admissibleInf ψ T ≤ admissibleInf ψ U := by
  refine le_iInf₂ fun S hS => ?_
  have hS' : IsAdmissibleSeq ψ (fun j => e '' S j) :=
    ⟨by rw [e.injective.encard_image]; exact hS.1,
      fun j hj => by rw [e.injective.encard_image]; exact hS.2 j hj⟩
  refine (iInf₂_le _ hS').trans (add_le_add ?_ ?_)
  · rw [← e.iSup_comp]
    refine iSup_mono fun a => ENNReal.tsum_le_tsum fun j => ?_
    gcongr
    exact infEDist_image_le_of_lipschitzWith he a (S j)
  · refine ENNReal.tsum_le_tsum fun j => ?_
    gcongr
    rw [← (Equiv.Set.image e (S (j + 1)) e.injective).tsum_eq]
    refine ENNReal.tsum_le_tsum fun u => ?_
    simp only [Equiv.Set.image_apply]
    gcongr
    exact infEDist_image_le_of_lipschitzWith he u (S j)

/-- `S(T, d, ψ) ≤ S(T, ρ, ψ)` for `d ≤ ρ` (proof of Proposition 2.2.23, p. 167): a process with
`‖X_s − X_t‖_ψ ≤ d(s, t)` also satisfies `‖X_s − X_t‖_ψ ≤ ρ(s, t)`. -/
theorem expectedSupBound_le_of_lipschitzWith (e : U ≃ T) (he : LipschitzWith 1 e) :
    expectedSupBound ψ T ≤ expectedSupBound ψ U := by
  refine iSup_le fun Ω => iSup_le fun mΩ => iSup_le fun P => iSup_le fun hP => iSup_le fun X =>
    iSup_le fun hXm => iSup_le fun hX => iSup_le fun D => iSup_le fun hD => iSup_le fun hsep => ?_
  have hall : ∀ ω, (⨆ a, ⨆ b, ‖X (e a) ω - X (e b) ω‖ₑ) = ⨆ s, ⨆ t, ‖X s ω - X t ω‖ₑ := by
    intro ω
    rw [← e.iSup_comp (g := fun s => ⨆ t, ‖X s ω - X t ω‖ₑ)]
    exact iSup_congr fun a => e.iSup_comp (g := fun t => ‖X (e a) ω - X t ω‖ₑ)
  have hD' : ∀ ω, (⨆ a ∈ e ⁻¹' D, ⨆ b ∈ e ⁻¹' D, ‖X (e a) ω - X (e b) ω‖ₑ) =
      ⨆ s ∈ D, ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ := by
    intro ω
    rw [← e.iSup_comp (g := fun s => ⨆ (_ : s ∈ D), ⨆ t ∈ D, ‖X s ω - X t ω‖ₑ)]
    refine iSup_congr fun a => iSup_congr fun _ => ?_
    exact e.iSup_comp (g := fun t => ⨆ (_ : t ∈ D), ‖X (e a) ω - X t ω‖ₑ)
  have hsepU : (fun ω => ⨆ a, ⨆ b, ‖X (e a) ω - X (e b) ω‖ₑ) ≤ᵐ[P]
      fun ω => ⨆ a ∈ e ⁻¹' D, ⨆ b ∈ e ⁻¹' D, ‖X (e a) ω - X (e b) ω‖ₑ := by
    filter_upwards [hsep] with ω hω
    rw [hall ω, hD' ω]
    exact hω
  have hXU : ∀ a b, orliczNorm ψ (fun ω => X (e a) ω - X (e b) ω) P ≤ edist a b :=
    fun a b => (hX (e a) (e b)).trans (edist_le_of_lipschitzWith_one he a b)
  refine le_trans (le_of_eq ?_) (le_iSup_of_le Ω <| le_iSup_of_le mΩ <| le_iSup_of_le P <|
    le_iSup_of_le hP <| le_iSup_of_le (fun a => X (e a)) <| le_iSup_of_le (fun a => hXm (e a)) <|
    le_iSup_of_le hXU <| le_iSup_of_le (e ⁻¹' D) <|
    le_iSup_of_le (hD.preimage e.injective) <| le_iSup_of_le hsepU le_rfl)
  exact lintegral_congr fun ω => (hall ω).symm

variable [MeasurableSpace T] [MeasurableSpace U]

/-- The majorizing integral does not increase when `μ` is pushed forward along a `1`-Lipschitz
bijection:
`∫₀^{D_d(e a, T)} ψ⁻¹(1/(e_* ν)(B_d(e a, ε))) dε ≤ ∫₀^{D_ρ(a, U)} ψ⁻¹(1/ν(B_ρ(a, ε))) dε`,
since `B_ρ(a, ε) ⊆ e⁻¹ B_d(e a, ε)` and `D_d(e a, T) ≤ D_ρ(a, U)`. -/
theorem majorizingIntegral_map_le_of_lipschitzWith (ψ : ℝ → ℝ) (e : U ≃ T)
    (he : LipschitzWith 1 e) (hm : Measurable e) (ν : Measure U) (a : U) :
    majorizingIntegral ψ (ν.map e) (e a) ≤ majorizingIntegral ψ ν a := by
  have hecc : eccDist (e a) ≤ eccDist a := by
    unfold eccDist
    rw [← e.iSup_comp]
    exact iSup_mono fun b => edist_le_of_lipschitzWith_one he a b
  have hsub : ∀ r, closedEBall a r ⊆ e ⁻¹' closedEBall (e a) r := fun r x hx =>
    mem_closedEBall.2 ((edist_le_of_lipschitzWith_one he x a).trans (mem_closedEBall.1 hx))
  unfold majorizingIntegral
  calc ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist (e a)},
        youngInv ψ ((ν.map e) (closedEBall (e a) (ENNReal.ofReal ε)))⁻¹
      ≤ ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε < eccDist (e a)},
        youngInv ψ (ν (closedEBall a (ENNReal.ofReal ε)))⁻¹ :=
        setLIntegral_mono' (measurableSet_setOf_pos_ofReal_lt _) fun ε _ =>
          youngInv_mono ψ (ENNReal.inv_le_inv.2 ((measure_mono (hsub _)).trans
            (Measure.le_map_apply hm.aemeasurable _)))
    _ ≤ _ := by
        refine lintegral_mono_set fun ε hε => ?_
        exact ⟨hε.1, hε.2.trans_le hecc⟩

/-- `M(T, d, ψ) ≤ M(T, ρ, ψ)` for `d ≤ ρ` (proof of Proposition 2.2.23, p. 167), for a measurable
`1`-Lipschitz bijection: push a probability measure for `ρ` forward to `d`. -/
theorem majorizingInf_le_of_lipschitzWith (e : U ≃ T) (he : LipschitzWith 1 e)
    (hm : Measurable e) : majorizingInf ψ T ≤ majorizingInf ψ U := by
  refine le_iInf fun ν => (iInf_le _ (ν.map e)).trans ?_
  rw [← e.iSup_comp]
  refine iSup_mono fun a => ?_
  rw [ProbabilityMeasure.toMeasure_map]
  exact majorizingIntegral_map_le_of_lipschitzWith ψ e he hm ν a

/-- `M̄(T, d, ψ) ≤ M̄(T, ρ, ψ)` for `d ≤ ρ` (proof of Proposition 2.2.23, p. 167), when `e` and
`e⁻¹` are measurable, so that the probability measures for `d` and for `ρ` correspond. -/
theorem majorizingSup_le_of_lipschitzWith (e : U ≃ T) (he : LipschitzWith 1 e)
    (hm : Measurable e) (hm' : Measurable e.symm) : majorizingSup ψ T ≤ majorizingSup ψ U := by
  let E : U ≃ᵐ T := ⟨e, hm, hm'⟩
  refine iSup_le fun μ => ?_
  let ν : ProbabilityMeasure U := μ.map e.symm
  have hνμ : (ν : Measure U).map e = (μ : Measure T) := by
    simp only [ν, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hm hm', e.self_comp_symm, Measure.map_id]
  refine le_trans ?_ (le_iSup _ ν)
  calc ∫⁻ t, majorizingIntegral ψ (μ : Measure T) t ∂(μ : Measure T)
      = ∫⁻ t, majorizingIntegral ψ ((ν : Measure U).map e) t ∂((ν : Measure U).map E) := by
        rw [show ((ν : Measure U).map E) = (ν : Measure U).map e from rfl, hνμ]
    _ = ∫⁻ a, majorizingIntegral ψ ((ν : Measure U).map e) (e a) ∂(ν : Measure U) :=
        lintegral_map_equiv _ E
    _ ≤ ∫⁻ a, majorizingIntegral ψ (ν : Measure U) a ∂(ν : Measure U) :=
        lintegral_mono fun a => majorizingIntegral_map_le_of_lipschitzWith ψ e he hm _ a

end Compare

/-- An ultrametric is `p`-concave for every `p > 0`: `ρ(a, b)ᵖ ≤ ρ(a, c)ᵖ + ρ(c, b)ᵖ`. -/
theorem pConcave_of_ultrametric {U : Type*} [PseudoEMetricSpace U]
    (hU : ∀ a b c : U, edist a b ≤ max (edist a c) (edist c b)) {p : ℝ} (hp : 0 < p)
    (a b c : U) : edist a b ^ p ≤ edist a c ^ p + edist c b ^ p := by
  refine (ENNReal.rpow_le_rpow (hU a b c) hp.le).trans ?_
  rcases le_total (edist a c) (edist c b) with h | h
  · rw [max_eq_right h]; exact le_add_self
  · rw [max_eq_left h]; exact le_self_add

/-! ### Proposition 2.2.23, first assertion -/

/-- `x ≤ B` for each factor, `1 ≤ B` ⟹ `2 x y z ≤ 2 B³`. -/
private theorem two_mul_mul_mul_le {x y z B : ℝ≥0} (hx : x ≤ B) (hy : y ≤ B) (hz : z ≤ B) :
    2 * x * y * z ≤ 2 * B ^ 3 := by
  rw [pow_three, ← mul_assoc, ← mul_assoc]
  gcongr

/-- **Proposition 2.2.23** (p. 166), first assertion, for a given larger `p`-concave metric
`ρ ≥ d`. Let `ψ` be a Young function with `ψ(1) > 0`, and `p` such that the cited result of
Bednorz (2010) (`MajorizingSupLeExpectedSupBound ψ p`) holds, and let `K₀ ≥ 0`. There is a
constant `K`, depending only on `ψ`, `p` and `K₀`, with the following property. Let `(T, d)` be a
nonempty metric space with `A(T, d, ψ) < ∞`, and `(U, ρ)` a compact metric space whose metric is
`p`-concave (`ρᵖ` satisfies the triangle inequality), with a bijection `e : U → T` such that
`d(e a, e b) ≤ ρ(a, b)` and `A(U, ρ, ψ) ≤ K₀ A(T, d, ψ)` (in the book, `U = T` and `ρ` the
ultrametric of Bednorz (2012); see `IsYoung.exists_majorizingMeasure_equivalence_of_ultrametric`).
Then each of `S(U, ρ, ψ)`, `M̄(U, ρ, ψ)`, `M(U, ρ, ψ)`, `A(U, ρ, ψ)`, `M(T, d, ψ)` and
`M̄(T, d, ψ)` lies between `A(T, d, ψ)/K` and `K A(T, d, ψ)`.

Deviations: the metric `ρ` is a hypothesis, not constructed, and only its `p`-concavity is used
(an ultrametric is `p`-concave for every `p > 0`); `(U, ρ)` is assumed compact, which the book's
proof uses without stating (see the module docstring); compactness of `(T, d)`, assumed in the
book, is not a hypothesis, since it follows (`T` is the continuous image of `U`); the growth
condition `ψ(2x) ≥ 2Cψ(x)` is replaced by `ψ(1) > 0` and the cited result (stated by the book
for `p > 1`). -/
theorem IsYoung.exists_majorizingMeasure_equivalence_of_le_pConcave (hψ : IsYoung ψ)
    (hψ1 : 0 < ψ 1) {p : ℝ} (hB : MajorizingSupLeExpectedSupBound ψ p) (K₀ : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (T U : Type) [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]
      [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] (e : U ≃ T),
      LipschitzWith 1 e → (∀ a b c : U, edist a b ^ p ≤ edist a c ^ p + edist c b ^ p) →
      admissibleInf ψ U ≤ K₀ * admissibleInf ψ T → admissibleInf ψ T ≠ ⊤ →
      ∀ Q ∈ ({expectedSupBound ψ U, majorizingSup ψ U, majorizingInf ψ U, admissibleInf ψ U,
        majorizingInf ψ T, majorizingSup ψ T} : Set ℝ≥0∞),
        admissibleInf ψ T ≤ K * Q ∧ Q ≤ K * admissibleInf ψ T := by
  obtain ⟨K₁, hK₁⟩ := hψ.exists_expectedSupBound_le_admissibleInf hψ1
  obtain ⟨K₃, hK₃⟩ := hB
  by_cases hψ4 : 1 ≤ ψ 4
  swap
  · exact ⟨0, fun T U _ _ _ _ _ _ _ _ e _ _ _ hA =>
      absurd (one_le_of_admissibleInf_ne_top hA) hψ4⟩
  obtain ⟨K₂, hK₂⟩ := hψ.exists_admissibleInf_le_majorizingInf hψ4
  set B : ℝ≥0 := 1 + K₀ + K₁ + K₂ + K₃ with hBdef
  have hB1 : (1 : ℝ≥0) ≤ B := le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  have hB0 : K₀ ≤ B := le_add_right (le_add_right (le_add_right le_add_self))
  have hB₁ : K₁ ≤ B := le_add_right (le_add_right le_add_self)
  have hB₂ : K₂ ≤ B := le_add_right le_add_self
  have hB₃ : K₃ ≤ B := le_add_self
  have hK2 : ∀ {x y z : ℝ≥0}, x ≤ B → y ≤ B → z ≤ B → ∀ {X Y : ℝ≥0∞},
      X ≤ 2 * x * y * z * Y → X ≤ ((2 * B ^ 3 : ℝ≥0) : ℝ≥0∞) * Y := by
    intro x y z hx hy hz X Y h
    refine h.trans ?_
    have h' : (2 : ℝ≥0∞) * x * y * z ≤ ((2 * B ^ 3 : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast two_mul_mul_mul_le hx hy hz
    gcongr
  have hK1 : ∀ {x y z : ℝ≥0}, x ≤ B → y ≤ B → z ≤ B → ∀ {X Y : ℝ≥0∞},
      X ≤ x * y * z * Y → X ≤ ((2 * B ^ 3 : ℝ≥0) : ℝ≥0∞) * Y := by
    intro x y z hx hy hz X Y h
    refine hK2 hx hy hz (h.trans ?_)
    calc (x : ℝ≥0∞) * y * z * Y ≤ 2 * (x * y * z * Y) := le_mul_of_one_le_left' one_le_two
      _ = 2 * x * y * z * Y := by ring
  refine ⟨2 * B ^ 3, fun T U _ _ _ _ _ _ _ _ e he hpc hAK hA => ?_⟩
  have : Nonempty U := ⟨e.symm (Classical.arbitrary T)⟩
  have : CompactSpace T := ⟨by
    rw [← image_univ_of_surjective e.surjective]
    exact isCompact_univ.image he.continuous⟩
  have hm : Measurable e := he.continuous.measurable
  have hm' : Measurable e.symm :=
    (he.continuous.homeoOfEquivCompactToT2 (f := e)).symm.continuous.measurable
  set a := admissibleInf ψ T
  have f1 : a ≤ admissibleInf ψ U := admissibleInf_le_of_lipschitzWith e he
  have f3 : expectedSupBound ψ U ≤ K₁ * admissibleInf ψ U := hK₁ U
  have f4 : admissibleInf ψ U ≤ K₂ * majorizingInf ψ U := hK₂ U
  have f5 : majorizingInf ψ U ≤ 2 * majorizingSup ψ U :=
    hψ.majorizingInf_le_two_mul_majorizingSup
  have f6 : majorizingSup ψ U ≤ K₃ * expectedSupBound ψ U := hK₃ U hpc
  have f7 : a ≤ K₂ * majorizingInf ψ T := hK₂ T
  have f8 : majorizingInf ψ T ≤ 2 * majorizingSup ψ T :=
    hψ.majorizingInf_le_two_mul_majorizingSup
  have f9 : majorizingInf ψ T ≤ majorizingInf ψ U := majorizingInf_le_of_lipschitzWith e he hm
  have f10 : majorizingSup ψ T ≤ majorizingSup ψ U :=
    majorizingSup_le_of_lipschitzWith e he hm hm'
  have uS : expectedSupBound ψ U ≤ K₁ * K₀ * 1 * a := by
    calc expectedSupBound ψ U ≤ K₁ * (K₀ * a) := f3.trans (by gcongr)
      _ = K₁ * K₀ * 1 * a := by ring
  have uMbar : majorizingSup ψ U ≤ K₃ * K₁ * K₀ * a := by
    calc majorizingSup ψ U ≤ K₃ * (K₁ * K₀ * 1 * a) := f6.trans (by gcongr)
      _ = K₃ * K₁ * K₀ * a := by ring
  have uM : majorizingInf ψ U ≤ 2 * K₃ * K₁ * K₀ * a := by
    calc majorizingInf ψ U ≤ 2 * (K₃ * K₁ * K₀ * a) := f5.trans (by gcongr)
      _ = 2 * K₃ * K₁ * K₀ * a := by ring
  have lM : a ≤ K₂ * 1 * 1 * majorizingInf ψ U := by
    calc a ≤ K₂ * majorizingInf ψ U := f1.trans f4
      _ = K₂ * 1 * 1 * majorizingInf ψ U := by ring
  have lMbar : a ≤ 2 * K₂ * 1 * 1 * majorizingSup ψ U := by
    calc a ≤ K₂ * (2 * majorizingSup ψ U) := (f1.trans f4).trans (by gcongr)
      _ = 2 * K₂ * 1 * 1 * majorizingSup ψ U := by ring
  have lS : a ≤ 2 * K₂ * K₃ * 1 * expectedSupBound ψ U := by
    calc a ≤ 2 * K₂ * 1 * 1 * (K₃ * expectedSupBound ψ U) := lMbar.trans (by gcongr)
      _ = 2 * K₂ * K₃ * 1 * expectedSupBound ψ U := by ring
  intro Q hQ
  simp only [mem_insert_iff, mem_singleton_iff] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hK2 hB₂ hB₃ hB1 lS, hK1 hB₁ hB0 hB1 uS⟩
  · exact ⟨hK2 hB₂ hB1 hB1 lMbar, hK1 hB₃ hB₁ hB0 uMbar⟩
  · exact ⟨hK1 hB₂ hB1 hB1 lM, hK2 hB₃ hB₁ hB0 uM⟩
  · refine ⟨hK1 hB1 hB1 hB1 (by simpa using f1), hK1 hB0 hB1 hB1 ?_⟩
    simpa using hAK
  · refine ⟨hK1 hB₂ hB1 hB1 (by simpa using f7), hK2 hB₃ hB₁ hB0 (f9.trans uM)⟩
  · refine ⟨hK2 hB₂ hB1 hB1 ?_, hK1 hB₃ hB₁ hB0 (f10.trans uMbar)⟩
    calc a ≤ K₂ * (2 * majorizingSup ψ T) := f7.trans (by gcongr)
      _ = 2 * K₂ * 1 * 1 * majorizingSup ψ T := by ring

/-- **Proposition 2.2.23** (p. 166), first assertion, for a given compact ultrametric `ρ ≥ d`,
as in the book's proof: the case of `IsYoung.exists_majorizingMeasure_equivalence_of_le_pConcave`
in which `ρ` is an ultrametric (`pConcave_of_ultrametric`). The hypotheses and the deviations
from the book are those of that theorem; `p > 0` makes the ultrametric `p`-concave. -/
theorem IsYoung.exists_majorizingMeasure_equivalence_of_ultrametric (hψ : IsYoung ψ)
    (hψ1 : 0 < ψ 1) {p : ℝ} (hp : 0 < p) (hB : MajorizingSupLeExpectedSupBound ψ p)
    (K₀ : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (T U : Type) [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty T]
      [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U] (e : U ≃ T),
      LipschitzWith 1 e → (∀ a b c : U, edist a b ≤ max (edist a c) (edist c b)) →
      admissibleInf ψ U ≤ K₀ * admissibleInf ψ T → admissibleInf ψ T ≠ ⊤ →
      ∀ Q ∈ ({expectedSupBound ψ U, majorizingSup ψ U, majorizingInf ψ U, admissibleInf ψ U,
        majorizingInf ψ T, majorizingSup ψ T} : Set ℝ≥0∞),
        admissibleInf ψ T ≤ K * Q ∧ Q ≤ K * admissibleInf ψ T := by
  obtain ⟨K, hK⟩ := hψ.exists_majorizingMeasure_equivalence_of_le_pConcave hψ1 hB K₀
  exact ⟨K, fun T U _ _ _ _ _ _ _ _ e he hU =>
    hK T U e he (pConcave_of_ultrametric hU hp)⟩

/-! ### Non-vacuity -/

/-- `A(T, d, ψ) ≤ sup_t d(t, t₀) + ψ(4)⁻¹ ∑_t d(t, t₀)` on a finite space with `|T| ≤ ψ(4)`
(take `T₀ = {t₀}` and `Tⱼ = T` for `j ≥ 1`). -/
theorem admissibleInf_le_of_fintype {T : Type*} [Fintype T] [PseudoEMetricSpace T] (t₀ : T)
    (hcard : (Fintype.card T : ℝ) ≤ ψ 4) (hψ : IsYoung ψ) :
    admissibleInf ψ T ≤ (⨆ t, edist t t₀) + (ENNReal.ofReal (ψ 4))⁻¹ * ∑ t, edist t t₀ := by
  classical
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
  refine (iInf₂_le S hadm).trans (add_le_add (iSup_mono hsum) ?_)
  rw [chainAvg, tsum_eq_single 0 fun j hj => by
    simp [hS, hj, infEDist_zero_of_mem (mem_univ _)]]
  simp only [hS, zero_add, pow_one, ite_true, pow_zero, mul_one]
  gcongr
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun t => infEDist t {t₀})).trans ?_
  rw [tsum_fintype]
  simp [infEDist_singleton]

/-- `d(a, b) ≤ 2 A(T, d, ψ)`: the first chaining series at `a` and `b` contains `d(a, t₀)` and
`d(b, t₀)` for the point `t₀` of `T₀`. -/
theorem edist_le_two_mul_admissibleInf {T : Type*} [PseudoEMetricSpace T] (a b : T) :
    edist a b ≤ 2 * admissibleInf ψ T := by
  rw [admissibleInf, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun S => ?_
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun hS => ?_
  obtain ⟨t₀, ht₀⟩ := Set.encard_eq_one.1 hS.1
  have hc : ∀ t, edist t t₀ ≤ (⨆ t, chainSum S t) + chainAvg ψ S := by
    intro t
    refine le_trans ?_ (le_add_right (le_iSup (fun t => chainSum S t) t))
    refine le_trans ?_ (ENNReal.le_tsum 0)
    simp [ht₀, infEDist_singleton]
  calc edist a b ≤ edist a t₀ + edist b t₀ := by
        rw [edist_comm b t₀]; exact edist_triangle _ _ _
    _ ≤ _ + _ := add_le_add (hc a) (hc b)
    _ = _ := by ring

/-- The three points `0, 1, 3` of the line. -/
noncomputable def threePointLine : Fin 3 → ℝ := ![0, 1, 3]

/-- Three points at mutual sup-distance `3` in `ℝ³`: `3` times the standard basis vectors. -/
noncomputable def threePointEquilateral : Fin 3 → (Fin 3 → ℝ) :=
  fun i k => if k = i then 3 else 0

theorem threePointLine_injective : Function.Injective threePointLine := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [threePointLine] at h)

theorem threePointEquilateral_injective : Function.Injective threePointEquilateral := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [threePointEquilateral] at this
  exact hij this

/-- The bijection `3 eᵢ ↦ xᵢ` from the equilateral triple onto `{0, 1, 3}`. -/
noncomputable def threePointEquiv : Set.range threePointEquilateral ≃ Set.range threePointLine :=
  (Equiv.ofInjective _ threePointEquilateral_injective).symm.trans
    (Equiv.ofInjective _ threePointLine_injective)

theorem threePointEquiv_apply (i : Fin 3) :
    threePointEquiv ⟨threePointEquilateral i, i, rfl⟩ = ⟨threePointLine i, i, rfl⟩ := by
  simp [threePointEquiv, Equiv.ofInjective_symm_apply]

theorem edist_threePointEquilateral (i j : Fin 3) :
    edist (threePointEquilateral i) (threePointEquilateral j) = if i = j then 0 else 3 := by
  split_ifs with hij
  · simp [hij]
  refine le_antisymm ((edist_pi_le_iff).2 fun k => ?_) ?_
  · simp only [threePointEquilateral, edist_dist, Real.dist_eq]
    split_ifs <;> norm_num
  · refine le_trans ?_ (edist_le_pi_edist _ _ i)
    simp [threePointEquilateral, hij, edist_dist]

theorem edist_threePointLine_mk (i j : Fin 3) :
    edist (⟨threePointLine i, i, rfl⟩ : Set.range threePointLine) ⟨threePointLine j, j, rfl⟩ =
      ENNReal.ofReal |threePointLine i - threePointLine j| := by
  rw [Subtype.edist_eq, edist_dist, Real.dist_eq]

theorem edist_threePointLine_le (i j : Fin 3) :
    edist (threePointLine i) (threePointLine j) ≤ 3 := by
  rw [edist_dist, Real.dist_eq]
  fin_cases i <;> fin_cases j <;> norm_num [threePointLine]

/-- **Non-vacuity** of the hypotheses on the spaces in
`IsYoung.exists_majorizingMeasure_equivalence_of_le_pConcave` and
`IsYoung.exists_majorizingMeasure_equivalence_of_ultrametric`, with `ψ = ψ₂`, in a case where `d`
is not itself an ultrametric: `T = {0, 1, 3} ⊆ ℝ` (not an ultrametric, as
`d(0, 3) > max(d(0, 1), d(1, 3))`), `U` the three points `3eᵢ` of `ℝ³` with the sup-distance
(`ρ(a, b) = 3` for `a ≠ b`, an ultrametric), and `e(3eᵢ) = xᵢ` for `(x₀, x₁, x₂) = (0, 1, 3)`,
which is `1`-Lipschitz; `A(T, d, ψ₂) < ∞` and `A(U, ρ, ψ₂) ≤ 3 A(T, d, ψ₂)`. (Both spaces are
finite, hence compact.) The remaining hypothesis, the cited result of Bednorz (2010), is a
statement about all compact `p`-concave spaces, of which no example can be given here. -/
theorem le_pConcave_hypotheses_threePoint :
    LipschitzWith 1 threePointEquiv ∧
      (∀ a b c : Set.range threePointEquilateral, edist a b ≤ max (edist a c) (edist c b)) ∧
      ¬ (∀ a b c : Set.range threePointLine, edist a b ≤ max (edist a c) (edist c b)) ∧
      admissibleInf (psiExp 2) (Set.range threePointEquilateral) ≤
        ((3 : ℝ≥0) : ℝ≥0∞) * admissibleInf (psiExp 2) (Set.range threePointLine) ∧
      admissibleInf (psiExp 2) (Set.range threePointLine) ≠ ⊤ := by
  classical
  have hψ4 : (9 : ℝ) ≤ psiExp 2 4 := by
    rw [psiExp, show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]
    linarith [Real.add_one_le_exp (16 : ℝ)]
  refine ⟨LipschitzWith.of_edist_le ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    rw [threePointEquiv_apply, threePointEquiv_apply, Subtype.edist_eq, Subtype.edist_eq]
    simp only [edist_threePointEquilateral]
    split_ifs with hij
    · simp [hij]
    · exact edist_threePointLine_le i j
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ⟨_, k, rfl⟩
    simp only [Subtype.edist_eq, edist_threePointEquilateral]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  · intro h
    have := h ⟨threePointLine 0, 0, rfl⟩ ⟨threePointLine 2, 2, rfl⟩ ⟨threePointLine 1, 1, rfl⟩
    rw [edist_threePointLine_mk, edist_threePointLine_mk, edist_threePointLine_mk] at this
    norm_num [threePointLine] at this
  · have : Fintype (Set.range threePointEquilateral) := Fintype.ofFinite _
    set u₀ : Set.range threePointEquilateral := ⟨threePointEquilateral 0, 0, rfl⟩
    have hcardU : Fintype.card (Set.range threePointEquilateral) = 3 := by
      rw [Fintype.card_congr (Equiv.ofInjective _ threePointEquilateral_injective).symm]
      simp
    have hU3 : ∀ t : Set.range threePointEquilateral, edist t u₀ ≤ 3 := by
      rintro ⟨_, i, rfl⟩
      simp only [u₀, Subtype.edist_eq, edist_threePointEquilateral]
      split_ifs <;> simp
    have hAU : admissibleInf (psiExp 2) (Set.range threePointEquilateral) ≤ 4 := by
      refine (admissibleInf_le_of_fintype u₀ (by rw [hcardU]; push_cast; linarith)
        (isYoung_psiExp one_le_two)).trans ?_
      have hsum : ∑ t, edist t u₀ ≤ 9 := by
        calc ∑ t, edist t u₀ ≤ ∑ _t : Set.range threePointEquilateral, (3 : ℝ≥0∞) :=
              Finset.sum_le_sum fun t _ => hU3 t
          _ = 9 := by rw [Finset.sum_const, Finset.card_univ, hcardU]; norm_num
      have h9 : (ENNReal.ofReal (psiExp 2 4))⁻¹ * ∑ t, edist t u₀ ≤ 1 := by
        have hpos : ENNReal.ofReal (psiExp 2 4) ≠ 0 := by
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
        rw [ENNReal.inv_mul_le_iff hpos ENNReal.ofReal_ne_top, mul_one]
        refine hsum.trans ?_
        rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num]
        exact ENNReal.ofReal_le_ofReal hψ4
      calc (⨆ t, edist t u₀) + (ENNReal.ofReal (psiExp 2 4))⁻¹ * ∑ t, edist t u₀
          ≤ 3 + 1 := add_le_add (iSup_le hU3) h9
        _ = 4 := by norm_num
    have hAT : (3 : ℝ≥0∞) ≤ 2 * admissibleInf (psiExp 2) (Set.range threePointLine) := by
      refine le_trans (le_of_eq ?_) (edist_le_two_mul_admissibleInf (ψ := psiExp 2)
        (⟨threePointLine 0, 0, rfl⟩ : Set.range threePointLine) ⟨threePointLine 2, 2, rfl⟩)
      rw [edist_threePointLine_mk]
      norm_num [threePointLine]
    refine hAU.trans ?_
    refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
    calc (2 : ℝ≥0∞) * 4 ≤ 3 * 3 := by norm_num
      _ ≤ 3 * (2 * admissibleInf (psiExp 2) (Set.range threePointLine)) := by gcongr
      _ = 2 * (((3 : ℝ≥0) : ℝ≥0∞) * admissibleInf (psiExp 2) (Set.range threePointLine)) := by
        push_cast; ring
  · have : Fintype (Set.range threePointLine) := Fintype.ofFinite _
    have : Nonempty (Set.range threePointLine) := ⟨⟨threePointLine 0, 0, rfl⟩⟩
    refine admissibleInf_ne_top_of_finite (isYoung_psiExp one_le_two)
      (fun s t => edist_ne_top s t) ?_
    rw [Fintype.card_congr (Equiv.ofInjective _ threePointLine_injective).symm]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith

end EmpiricalProcess
