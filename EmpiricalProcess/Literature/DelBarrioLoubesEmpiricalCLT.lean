/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesConjugatePotential
import EmpiricalProcess.Literature.DelBarrioLoubesMeasurableArgmax
import EmpiricalProcess.Literature.DelBarrioLoubesStability

/-!
# del Barrio and Loubes (2019): the CLT for `W₂²(Pₙ, Q)` with bounded supports

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 4.1 (p. 944): for i.i.d. `X₁, X₂, …` with law `P` on `ℝᵈ` and the empirical measure
`Pₙ` of `X₁, …, Xₙ`, if `P` and `Q` satisfy (3) and have finite moments of order `4 + δ`, then
`n Var W₂²(Pₙ, Q) → σ²(P, Q)` and `√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, with
`σ²(P, Q) = Var(‖X₁‖² − 2φ₀(X₁))` and `φ₀` an optimal transportation potential from `P` to `Q`;
Theorem 3.2 (p. 940) is the approximation `n Var Rₙ → 0`,
`Rₙ = W₂²(Pₙ, Q) − ∫ (‖x‖² − 2φ₀(x)) dPₙ(x)`.

This file proves the three statements for the transport cost itself, `empiricalQuadCost Q n x =
W₂²(Pₙ, Q)` (the infimum over couplings of `∫ ‖x − y‖² dπ`), when `P` satisfies (3) relative
to a **bounded** convex set `S` and `Q` is concentrated on a compact set `L` (no density of `Q`
is needed). Every hypothesis of the abstract Theorems 3.2 and 4.1
(`tendsto_mul_variance_remainder_of_compact`, `tendsto_mul_variance_of_compact`,
`tendstoInDistribution_sqrt_mul_sub_of_compact`) is derived:

* the dual representation `IsDualRep` of `W₂²(Pₙ, Q)` over the compact space `potSet L R y₀` of
  Lipschitz potentials (`isDualRep_empiricalQuadCost`), from Kantorovich duality for finitely
  supported laws and double conjugation
  (`exists_potDuality_of_finite_support`, `quadTransportCost_toReal_eq_potDualValue`);
* a measurable optimal selection `θ̂ₙ` (`exists_measurable_forall_le_of_compactSpace`, applied to
  the empirical dual objective);
* compactness of the potentials (Arzelà–Ascoli, `isCompact_potSet`), continuity in the uniform
  norm and the bounds;
* the population maximizer `θ₀` and the uniqueness of the population potential up to a constant
  on the interior of `S` (`exists_const_of_isMinOn_potSet`, Corollary 2.2 for the restricted
  problem, via Lemma 2.1), and the identification of `conjPot θ₀` with every optimal convex
  potential `φ₀` up to a constant (`exists_const_of_isQuadDualMinimizer_of_potSet`), so that the
  limit variance is the paper's `σ²(P, Q)`.

## Main declarations

* `empiricalQuadCost Q n x` — `W₂²(Pₙ, Q)` for the empirical measure `Pₙ` of `x 0, …, x (n-1)`.
* `tendstoInDistribution_sqrt_mul_empiricalQuadCost_sub` — **Theorem 4.1, CLT**.
* `tendsto_mul_variance_empiricalQuadCost` — **Theorem 4.1, variance limit**.
* `tendsto_mul_variance_remainder_empiricalQuadCost` — **Theorem 3.2**.
* `exists_isQuadDualMinimizer_convexOn` — an optimal potential `φ₀` convex on the whole space
  exists, so the three theorems (stated for every optimal `φ₀` convex on the interior of `S`)
  are not vacuous.

## Deviations from the paper

* **One-sample case.** Only the one-sample part of Theorem 4.1 is formalized here; the
  two-sample statement (empirical `Qₘ` of a second sample, `n/(n + m) → λ`) and Theorem 3.3
  (second claim) are in `EmpiricalProcess.Literature.DelBarrioLoubesTwoSampleCLT`.
* **Bounded supports** in place of moments of order `4 + δ`: `P` satisfies (3) relative to a
  bounded convex `S` (`PosDensityOnConvex`), and `Q` is concentrated on a compact `L`. `Q` need
  not satisfy (3) (the paper assumes it for both measures; only the uniqueness of the potential
  on the `P` side is used).
* **Observations in the interior of `S`.** The sample takes values in `interior S` (the variables
  are `interior S`-valued). Under (3), `P(interior S) = 1` (the boundary of a convex set is
  Lebesgue-null), so this is a modification on a null set.
* **Route.** The paper derives (10) from the almost sure convergence of potentials (Theorem 2.8)
  and uniform integrability. Here the stability condition is obtained by the argmax-consistency
  route on the compact space of potentials (`tendsto_avg_integral_incr_of_compact`), which needs
  neither Theorem 2.8 nor a strong law in `W₂`.
* `E` is any finite-dimensional real inner product space, `μH` any additive Haar measure.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The statistic and the dual functionals -/

section Defs

variable [MeasurableSpace E]

/-- The empirical quadratic transportation cost `W₂²(Pₙ, Q)`, with `Pₙ` the empirical measure of
`x 0, …, x (n-1)` (as a real number). -/
noncomputable def empiricalQuadCost {A : Set E} (Q : Measure E) (n : ℕ) (x : ℕ → A) : ℝ :=
  (quadTransportCost (empiricalMeasure fun i : Fin n => (x i : E)) Q).toReal

variable {L : Set E} [CompactSpace L] [Nonempty L] {R : ℝ≥0} {y₀ : L}

noncomputable instance : MeasurableSpace (potSet L R y₀) := borel _

instance : BorelSpace (potSet L R y₀) := ⟨rfl⟩

/-- The sample-side potential `a θ x = ‖x‖² − 2 conjPot θ x` on the sample space `A`. -/
noncomputable def samplePot {A : Set E} (θ : potSet L R y₀) (x : A) : ℝ :=
  ‖(x : E)‖ ^ 2 - 2 * conjPot θ.1 x

/-- The target-side constant `b θ = ∫ ‖y‖² dQ − 2 ∫ extPot θ dQ`. -/
noncomputable def targetConst (Q : Measure E) (θ : potSet L R y₀) : ℝ :=
  ∫ y, ‖y‖ ^ 2 ∂Q - 2 * ∫ y, extPot θ.1 y ∂Q

end Defs

/-! ### Continuity of the dual value and the population minimizer -/

section Population

variable [MeasurableSpace E] [BorelSpace E] {L : Set E} [CompactSpace L] [Nonempty L]
  {P Q : Measure E}

omit [InnerProductSpace ℝ E] [CompactSpace L] [Nonempty L] in
theorem abs_integral_extPot_sub_le [IsProbabilityMeasure Q] (hL : IsClosed L)
    (ψ ψ' : L →ᵇ ℝ) : |∫ y, extPot ψ y ∂Q - ∫ y, extPot ψ' y ∂Q| ≤ dist ψ ψ' := by
  rw [← integral_sub (integrable_extPot hL ψ) (integrable_extPot hL ψ'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist ψ ψ')
    (Eventually.of_forall fun y => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact abs_extPot_sub_le ψ ψ' y

theorem abs_integral_conjPot_sub_le [IsProbabilityMeasure P] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (ψ ψ' : L →ᵇ ℝ) :
    |∫ x, conjPot ψ x ∂P - ∫ x, conjPot ψ' x ∂P| ≤ dist ψ ψ' := by
  rw [← integral_sub (integrable_conjPot hPR ψ) (integrable_conjPot hPR ψ'),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist ψ ψ')
    (Eventually.of_forall fun y => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact abs_conjPot_sub_le ψ ψ' y

theorem abs_potDualValue_sub_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hL : IsClosed L) (ψ ψ' : L →ᵇ ℝ) :
    |potDualValue P Q ψ - potDualValue P Q ψ'| ≤ 2 * dist ψ ψ' := by
  have h1 := abs_integral_conjPot_sub_le hPR ψ ψ'
  have h2 := abs_integral_extPot_sub_le (Q := Q) hL ψ ψ'
  simp only [potDualValue, quadDualValue]
  rw [show ∫ x, conjPot ψ x ∂P + ∫ y, extPot ψ y ∂Q - (∫ x, conjPot ψ' x ∂P +
      ∫ y, extPot ψ' y ∂Q) = (∫ x, conjPot ψ x ∂P - ∫ x, conjPot ψ' x ∂P) +
      (∫ y, extPot ψ y ∂Q - ∫ y, extPot ψ' y ∂Q) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem continuous_potDualValue [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {R : ℝ}
    (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hL : IsClosed L) :
    Continuous fun ψ : L →ᵇ ℝ => potDualValue P Q ψ :=
  LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun ψ ψ' => by
    rw [Real.dist_eq]
    exact_mod_cast abs_potDualValue_sub_le hPR hL ψ ψ')

/-- A minimizer of the dual value over the compact space of potentials exists. -/
theorem exists_isMinOn_potDualValue [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ≥0} (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hL : IsClosed L) (y₀ : L) :
    ∃ θ₀ ∈ potSet L R y₀, ∀ θ ∈ potSet L R y₀, potDualValue P Q θ₀ ≤ potDualValue P Q θ := by
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  obtain ⟨θ₀, h₀, hmin⟩ := isCompact_potSet.exists_isMinOn ⟨0, zero_mem_potSet⟩
    (continuous_potDualValue (Q := Q) hPR' hL).continuousOn
  exact ⟨θ₀, h₀, fun θ hθ => hmin hθ⟩

/-- **An optimal potential convex on the whole space exists** (bounded supports): for `P`
concentrated on a ball and `Q` on a compact `L`, the conjugate of a minimizing potential is an
optimal transportation potential, convex on `E`. -/
theorem exists_isQuadDualMinimizer_convexOn [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ≥0} (hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQL : ∀ᵐ y ∂Q, y ∈ L) (hL : IsClosed L) :
    ∃ φ₀ ψ₀ : E → ℝ, IsQuadDualMinimizer P Q φ₀ ψ₀ ∧ ConvexOn ℝ Set.univ φ₀ := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨θ₀, -, hmin⟩ := exists_isMinOn_potDualValue (Q := Q) hPR hL y₀
  exact ⟨_, _, isQuadDualMinimizer_of_isMinOn_potSet (y₀ := y₀) hPR hQL hL hmin,
    convexOn_conjPot θ₀⟩

end Population

/-! ### The dual representation of `W₂²(Pₙ, Q)` -/

section Rep

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {L : Set E}
  [CompactSpace L] [Nonempty L] {R : ℝ≥0} {y₀ : L} {A : Set E} {Q : Measure E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem isProbabilityMeasure_empirical {n : ℕ} (hn : 0 < n) (x : ℕ → A) :
    IsProbabilityMeasure (empiricalMeasure fun i : Fin n => (x i : E)) :=
  isProbabilityMeasure_empiricalMeasure _ hn

omit [InnerProductSpace ℝ E] in
theorem empiricalMeasure_compl_range (n : ℕ) (x : ℕ → A) :
    (empiricalMeasure fun i : Fin n => (x i : E))
      (↑(Set.finite_range fun i : Fin n => (x i : E)).toFinset)ᶜ = 0 := by
  rw [empiricalMeasure, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  have : ∑ i : Fin n, Measure.dirac ((x i : E))
      (↑(Set.finite_range fun i : Fin n => (x i : E)).toFinset)ᶜ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl, Set.indicator_of_notMem]
    simp
  rw [this, smul_zero]

omit [SecondCountableTopology E] in
/-- The empirical dual objective is the dual value at the empirical measure. -/
theorem dualObj_samplePot_eq (Q : Measure E) {n : ℕ} (x : ℕ → A) (θ : potSet L R y₀) :
    dualObj samplePot (targetConst Q) n θ x =
      secondMoments (empiricalMeasure fun i : Fin n => (x i : E)) Q -
        2 * potDualValue (empiricalMeasure fun i : Fin n => (x i : E)) Q θ.1 := by
  have h1 : ∫ z, ‖z‖ ^ 2 ∂(empiricalMeasure fun i : Fin n => (x i : E)) =
      (n : ℝ)⁻¹ * ∑ j ∈ range n, ‖(x j : E)‖ ^ 2 := by
    rw [integral_empiricalMeasure (fun i : Fin n => (x i : E)) (f := fun z : E => ‖z‖ ^ 2)
      (continuous_norm.pow 2).measurable, Fin.sum_univ_eq_sum_range (fun j => ‖(x j : E)‖ ^ 2) n]
  have h2 : ∫ z, conjPot θ.1 z ∂(empiricalMeasure fun i : Fin n => (x i : E)) =
      (n : ℝ)⁻¹ * ∑ j ∈ range n, conjPot θ.1 (x j) := by
    rw [integral_empiricalMeasure (fun i : Fin n => (x i : E)) (f := conjPot θ.1)
      (continuous_conjPot θ.1).measurable, Fin.sum_univ_eq_sum_range (fun j => conjPot θ.1 (x j)) n]
  simp only [dualObj, samplePot, targetConst, secondMoments, potDualValue, quadDualValue]
  rw [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The dual representation of `W₂²(Pₙ, Q)`** (Kantorovich duality (2), p. 930, at the
empirical measure, in the form used in the proof of Theorem 3.2, p. 940): for observations in a
set `A` within the ball of radius `R` and `Q` concentrated on `L`, the empirical cost has a dual
representation over `potSet L R y₀` with any maximizer `θhat` of the empirical dual objective. -/
theorem isDualRep_empiricalQuadCost [IsProbabilityMeasure Q] (hQL : ∀ᵐ y ∂Q, y ∈ L)
    (hL : IsClosed L) (hA : ∀ x ∈ A, ‖x‖ ≤ R) {θhat : ℕ → (ℕ → A) → potSet L R y₀}
    (hθ : ∀ n x (θ : potSet L R y₀), dualObj samplePot (targetConst Q) n θ x ≤
      dualObj samplePot (targetConst Q) n (θhat n x) x) :
    IsDualRep (empiricalQuadCost Q) samplePot (targetConst Q) θhat := by
  have key : ∀ n, 0 < n → ∀ x : ℕ → A,
      (∀ θ : potSet L R y₀, dualObj samplePot (targetConst Q) n θ x ≤
        empiricalQuadCost Q n x) ∧
        ∃ θ : potSet L R y₀, empiricalQuadCost Q n x = dualObj samplePot (targetConst Q) n θ x := by
    intro n hn x
    have := isProbabilityMeasure_empirical hn x
    set F := (Set.finite_range fun i : Fin n => (x i : E)).toFinset with hF
    have hFc := empiricalMeasure_compl_range n x
    have hFR : ∀ z ∈ F, ‖z‖ ≤ R := by
      intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hA _ (x i).2
    obtain ⟨θ, hθm, π, hπ, hval⟩ := exists_potDuality_of_finite_support F hFc hFR hQL hL y₀
    have hPR : ∀ᵐ z ∂(empiricalMeasure fun i : Fin n => (x i : E)), ‖z‖ ≤ (R : ℝ) :=
      (ae_iff.2 hFc : ∀ᵐ z ∂_, z ∈ (F : Set E)).mono fun z hz => hFR z hz
    obtain ⟨hT, hle⟩ := quadTransportCost_toReal_eq_potDualValue hPR hQL hL hπ hval
    refine ⟨fun θ' => ?_, ⟨θ, hθm⟩, ?_⟩
    · rw [dualObj_samplePot_eq Q x θ']
      exact hle θ'.1
    · rw [dualObj_samplePot_eq Q x]
      exact hT
  refine ⟨fun n hn θ x => (key n hn x).1 θ, fun n hn x => ?_⟩
  obtain ⟨hle, θ, hθe⟩ := key n hn x
  exact le_antisymm (hθe.le.trans (hθ n x θ)) (hle _)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_samplePot_uncurry :
    Continuous fun p : potSet L R y₀ × A => samplePot p.1 p.2 := by
  have h := (continuous_conjPot_uncurry (L := L)).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd) :
      Continuous fun p : potSet L R y₀ × A => (((p.1 : L →ᵇ ℝ)), (p.2 : E)))
  exact ((continuous_subtypeVal.comp continuous_snd).norm.pow 2).sub (continuous_const.mul h)

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_samplePot_sub_le (θ θ' : potSet L R y₀) (y : A) :
    |samplePot θ y - samplePot θ' y| ≤ 2 * dist θ θ' := by
  have := abs_conjPot_sub_le θ.1 θ'.1 y
  simp only [samplePot]
  rw [show ‖(y : E)‖ ^ 2 - 2 * conjPot θ.1 y - (‖(y : E)‖ ^ 2 - 2 * conjPot θ'.1 y) =
    -2 * (conjPot θ.1 y - conjPot θ'.1 y) by ring, abs_mul, Subtype.dist_eq]
  norm_num
  linarith

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] [CompactSpace L] [Nonempty L] in
theorem continuous_targetConst [IsProbabilityMeasure Q] (hL : IsClosed L) :
    Continuous (targetConst (L := L) (R := R) (y₀ := y₀) Q) := by
  have : Continuous fun θ : potSet L R y₀ => ∫ y, extPot θ.1 y ∂Q :=
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun θ θ' => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul, Subtype.dist_eq]
      exact abs_integral_extPot_sub_le hL θ.1 θ'.1)
  exact continuous_const.sub (continuous_const.mul this)

omit [SecondCountableTopology E] in
/-- A measurable maximizer of the empirical dual objective (the paper's empirical optimal
potential `φₙ`, proof of Theorem 3.2, p. 940, chosen measurably). -/
theorem exists_measurable_dualObj_argmax [IsProbabilityMeasure Q] (hL : IsClosed L) :
    ∃ θhat : ℕ → (ℕ → A) → potSet L R y₀, (∀ n, Measurable (θhat n)) ∧
      ∀ n x (θ : potSet L R y₀), dualObj samplePot (targetConst Q) n θ x ≤
        dualObj samplePot (targetConst Q) n (θhat n x) x := by
  have hc : ∀ (n : ℕ) (x : ℕ → A),
      Continuous fun θ : potSet L R y₀ => dualObj samplePot (targetConst Q) n θ x := by
    intro n x
    have h : ∀ j, Continuous fun θ : potSet L R y₀ => samplePot θ (x j) := fun j =>
      (continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := A)).comp
        (continuous_id.prodMk (continuous_const (y := x j)))
    exact (continuous_const.mul (continuous_finsetSum (Finset.range n) fun j _ => h j)).add
      (continuous_targetConst hL)
  have hm : ∀ (n : ℕ) (θ : potSet L R y₀),
      Measurable fun x : ℕ → A => dualObj samplePot (targetConst Q) n θ x := by
    intro n θ
    have h : Measurable (samplePot θ : A → ℝ) :=
      ((continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := A)).comp
        ((continuous_const (y := θ)).prodMk continuous_id)).measurable
    exact (measurable_const.mul (Finset.measurable_sum (Finset.range n) fun j _ =>
      h.comp (measurable_pi_apply j))).add measurable_const
  choose θhat hθm hθ using fun n => exists_measurable_forall_le_of_compactSpace (hc n) (hm n)
  exact ⟨θhat, hθm, hθ⟩

end Rep

/-! ### The hypotheses of the abstract Theorems 3.2 and 4.1 -/

section Hyps

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- The integrability hypothesis `hint` of the abstract theorems, from measurability of the
selection and joint measurability and boundedness of the potentials. -/
theorem integrable_incr_of_bound {Θ 𝒳 Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → 𝒳}
    {a : Θ → 𝒳 → ℝ} {a₀ : 𝒳 → ℝ} {θhat : ℕ → (ℕ → 𝒳) → Θ} (hXm : ∀ i, Measurable (X i))
    (hθm : ∀ n, Measurable (θhat n)) (ham : Measurable (Function.uncurry a))
    (ha₀m : Measurable a₀) {K : ℝ} (haK : ∀ θ y, |a θ y| ≤ K) (ha₀K : ∀ y, |a₀ y| ≤ K)
    (n i : ℕ) :
    Integrable (fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω)) μ := by
  have hx : Measurable fun ω => fun j => X j ω := measurable_pi_iff.2 hXm
  have hz : Measurable fun ω => X (n + i) ω := hXm (n + i)
  have hu : Measurable fun ω => Function.update (fun j => X j ω) i (X (n + i) ω) :=
    (measurable_update' (a := i)).comp (hx.prodMk hz)
  have hp : ∀ {g : Ω → ℕ → 𝒳} {w : Ω → 𝒳}, Measurable g → Measurable w →
      Measurable fun ω => pdiff a a₀ (θhat n (g ω)) (w ω) := fun hg hw =>
    (ham.comp (((hθm n).comp hg).prodMk hw)).sub (ha₀m.comp hw)
  have hm : Measurable fun ω => incr a a₀ θhat n i (fun j => X j ω) (X (n + i) ω) :=
    (((hp hx (hXm i)).sub (hp hx hz)).pow_const 2).add
      (((hp hu hz).sub (hp hu (hXm i))).pow_const 2)
  have hpd : ∀ θ y, |pdiff a a₀ θ y| ≤ 2 * K := fun θ y => by
    simp only [pdiff]
    linarith [abs_sub (a θ y) (a₀ y), haK θ y, ha₀K y]
  have h1 : ∀ θ u v, (pdiff a a₀ θ u - pdiff a a₀ θ v) ^ 2 ≤ (4 * K) ^ 2 := fun θ u v => by
    have : |pdiff a a₀ θ u - pdiff a a₀ θ v| ≤ 4 * K := by
      linarith [abs_sub (pdiff a a₀ θ u) (pdiff a a₀ θ v), hpd θ u, hpd θ v]
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  refine integrable_of_abs_le hm (C := 2 * (4 * K) ^ 2) fun ω => ?_
  simp only [incr]
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  linarith [h1 (θhat n fun j => X j ω) (X i ω) (X (n + i) ω),
    h1 (θhat n (Function.update (fun j => X j ω) i (X (n + i) ω))) (X (n + i) ω) (X i ω)]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {L : Set E}
  [CompactSpace L] [Nonempty L] {R : ℝ≥0} {y₀ : L} {μH : Measure E} [μH.IsAddHaarMeasure]
  {S : Set E} {P Q : Measure E} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → interior S}

/-- **All hypotheses of the abstract Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)`**: for `P`
satisfying (3) relative to `S` within the ball of radius `R`, `Q` concentrated on `L`, and
observations in the interior of `S` with law `P`, there are a measurable optimal selection
`θhat`, a population minimizer `θ₀` and constants such that every hypothesis of
`tendstoInDistribution_sqrt_mul_sub_of_compact` holds with `a₀ = samplePot θ₀`, and
`samplePot θ₀` differs by a constant from `‖x‖² − 2φ₀(x)` on the interior of `S` for every
optimal `φ₀` convex there. -/
theorem empiricalQuadCost_hyps [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S) (hSR : ∀ x ∈ S, ‖x‖ ≤ R)
    (hQL : ∀ᵐ y ∂Q, y ∈ L)
    (hXm : ∀ i, Measurable (X i)) (hlaw : μ.map (fun ω => (X 0 ω : E)) = P) :
    ∃ (θhat : ℕ → (ℕ → interior S) → potSet L R y₀) (θ₀ : potSet L R y₀) (C K : ℝ),
      IsDualRep (empiricalQuadCost Q) samplePot (targetConst Q) θhat ∧
      (∀ n, Measurable (empiricalQuadCost (A := interior S) Q n)) ∧
      (∀ n x, |empiricalQuadCost (A := interior S) Q n x| ≤ C) ∧
      (∀ n, DependsOn (empiricalQuadCost (A := interior S) Q n) (range n : Set ℕ)) ∧
      Measurable (samplePot θ₀ : interior S → ℝ) ∧
      (∀ θ : potSet L R y₀, Measurable (samplePot θ : interior S → ℝ)) ∧
      (∀ (θ : potSet L R y₀) (y : interior S), |samplePot θ y| ≤ K) ∧
      (∀ y : interior S, |samplePot θ₀ y| ≤ K) ∧
      (∀ θ : potSet L R y₀, ∀ ε > 0, ∀ᶠ θ' in 𝓝 θ, ∀ y : interior S,
        |samplePot θ' y - samplePot θ y| ≤ ε) ∧
      UpperSemicontinuous (targetConst (L := L) (R := R) (y₀ := y₀) Q) ∧
      (∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ + targetConst Q θ ≤
        ∫ ω, samplePot θ₀ (X 0 ω) ∂μ + targetConst Q θ₀) ∧
      (∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ + targetConst Q θ =
        ∫ ω, samplePot θ₀ (X 0 ω) ∂μ + targetConst Q θ₀ →
        ∀ y z : interior S,
          pdiff samplePot (samplePot θ₀) θ y = pdiff samplePot (samplePot θ₀) θ z) ∧
      (∀ n, ∀ i < n, Integrable (fun ω =>
        incr samplePot (samplePot θ₀) θhat n i (fun j => X j ω) (X (n + i) ω)) μ) ∧
      (∀ φ₀ ψ₀ : E → ℝ, IsQuadDualMinimizer P Q φ₀ ψ₀ → ConvexOn ℝ (interior S) φ₀ →
        ∃ c, ∀ y : interior S, samplePot θ₀ y = ‖(y : E)‖ ^ 2 - 2 * φ₀ y + c) := by
  have hL : IsClosed L := (isCompact_iff_compactSpace.2 ‹_›).isClosed
  have hPR : ∀ᵐ x ∂P, ‖x‖ ≤ R :=
    (ae_iff.2 hP.measure_compl : ∀ᵐ x ∂P, x ∈ S).mono fun x hx => hSR x hx
  have hA : ∀ x ∈ interior S, ‖x‖ ≤ R := fun x hx => hSR x (interior_subset hx)
  obtain ⟨ρ, hρ0, hρ⟩ := exists_norm_le_of_compactSpace (L := L)
  set D := Metric.diam L with hD
  have hθnorm : ∀ θ : potSet L R y₀, ‖θ.1‖ ≤ R * D := fun θ => norm_le_of_mem_potSet θ.2
  set K : ℝ := (R : ℝ) ^ 2 + 2 * (ρ * R + R * D) with hK
  have haK : ∀ (θ : potSet L R y₀) (y : interior S), |samplePot θ y| ≤ K := by
    intro θ y
    have h1 := abs_conjPot_le hρ θ.1 y
    have hy := hA y y.2
    have h2 : ‖(y : E)‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    have h3 : ρ * ‖(y : E)‖ ≤ ρ * R := mul_le_mul_of_nonneg_left hy hρ0
    have h4 := hθnorm θ
    simp only [samplePot]
    calc |‖(y : E)‖ ^ 2 - 2 * conjPot θ.1 y| ≤ |‖(y : E)‖ ^ 2| + |2 * conjPot θ.1 y| :=
          abs_sub _ _
      _ = ‖(y : E)‖ ^ 2 + 2 * |conjPot θ.1 y| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ ≤ K := by rw [hK]; linarith
  set Kb : ℝ := ρ ^ 2 + 2 * (R * D) with hKb
  have hbK : ∀ θ : potSet L R y₀, |targetConst Q θ| ≤ Kb := by
    intro θ
    have h1 : |∫ y, ‖y‖ ^ 2 ∂Q| ≤ ρ ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ρ ^ 2) ?_).trans (by simp)
      filter_upwards [hQL] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hρ ⟨y, hy⟩) 2
    have h2 : |∫ y, extPot θ.1 y ∂Q| ≤ R * D := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := R * D)
        (Eventually.of_forall fun y => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]
      exact (abs_extPot_le θ.1 y).trans (hθnorm θ)
    simp only [targetConst]
    calc _ ≤ |∫ y, ‖y‖ ^ 2 ∂Q| + |2 * ∫ y, extPot θ.1 y ∂Q| := abs_sub _ _
      _ ≤ Kb := by rw [abs_mul, abs_two, hKb]; linarith
  obtain ⟨θhat, hθm, hθ⟩ := exists_measurable_dualObj_argmax (L := L) (R := R) (y₀ := y₀)
    (A := interior S) (Q := Q) hL
  have hrep := isDualRep_empiricalQuadCost hQL hL hA hθ
  obtain ⟨θ₀', h₀', hmin₀⟩ := exists_isMinOn_potDualValue (Q := Q) hPR hL y₀
  set θ₀ : potSet L R y₀ := ⟨θ₀', h₀'⟩ with hθ₀
  have hX0m : Measurable fun ω => (X 0 ω : E) := continuous_subtypeVal.measurable.comp (hXm 0)
  have hPR' : ∀ᵐ x ∂P, ‖x‖ ≤ (R : ℝ) := hPR
  have hDeq : ∀ θ : potSet L R y₀, ∫ ω, samplePot θ (X 0 ω) ∂μ + targetConst Q θ =
      secondMoments P Q - 2 * potDualValue P Q θ.1 := by
    intro θ
    have hg : Continuous fun x : E => ‖x‖ ^ 2 - 2 * conjPot θ.1 x :=
      (continuous_norm.pow 2).sub (continuous_const.mul (continuous_conjPot θ.1))
    have e1 : ∫ ω, samplePot θ (X 0 ω) ∂μ = ∫ x, (‖x‖ ^ 2 - 2 * conjPot θ.1 x) ∂P := by
      rw [← hlaw, integral_map hX0m.aemeasurable hg.aestronglyMeasurable]
      rfl
    have i1 := integrable_norm_sq_of_ae_le hPR'
    have i2 := integrable_conjPot hPR' θ.1
    have e2 : ∫ x, (‖x‖ ^ 2 - 2 * conjPot θ.1 x) ∂P =
        ∫ x, ‖x‖ ^ 2 ∂P - ∫ x, 2 * conjPot θ.1 x ∂P := integral_sub i1 (i2.const_mul 2)
    rw [e1, e2, integral_const_mul]
    simp only [targetConst, secondMoments, potDualValue, quadDualValue]
    ring
  have hajc := continuous_samplePot_uncurry (L := L) (R := R) (y₀ := y₀) (A := interior S)
  have hajm : Measurable (Function.uncurry
      (samplePot : potSet L R y₀ → interior S → ℝ)) := hajc.measurable
  have ham : ∀ θ : potSet L R y₀, Measurable (samplePot θ : interior S → ℝ) := fun θ =>
    (hajc.comp (continuous_const.prodMk continuous_id)).measurable
  have hb := continuous_targetConst (L := L) (R := R) (y₀ := y₀) (Q := Q) hL
  set c₀ := (quadTransportCost (0 : Measure E) Q).toReal with hc₀
  have hT0 : empiricalQuadCost (A := interior S) Q 0 = fun _ => c₀ := by
    funext x
    simp [empiricalQuadCost, empiricalMeasure_zero, hc₀]
  have hTeq : ∀ n, 0 < n → empiricalQuadCost (A := interior S) Q n =
      fun x => dualObj samplePot (targetConst Q) n (θhat n x) x := fun n hn =>
    funext fun x => hrep.eq n hn x
  refine ⟨θhat, θ₀, K + Kb + |c₀|, K, hrep, fun n => ?_, fun n x => ?_, fun n x y hxy => ?_,
    ham θ₀, ham, haK, haK θ₀, fun θ ε hε => ?_, hb.upperSemicontinuous, fun θ => ?_,
    fun θ hθeq y z => ?_, fun n i _ => integrable_incr_of_bound hXm hθm hajm (ham θ₀) haK
      (haK θ₀) n i, fun φ₀ ψ₀ hm hc => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hT0]
      exact measurable_const
    · rw [hTeq n hn]
      exact (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        hajm.comp ((hθm n).prodMk (measurable_pi_apply j)))).add (hb.measurable.comp (hθm n))
  · have hK0 : 0 ≤ K := by
      rw [hK]
      have := Metric.diam_nonneg (s := L)
      positivity
    have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hbK θ₀)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hT0]
      linarith [abs_nonneg c₀]
    · rw [hTeq n hn]
      simp only [dualObj]
      have h1 := abs_inv_mul_sum_le (fun y => haK (θhat n x) y) n x
      have h2 := hbK (θhat n x)
      exact (abs_add_le _ _).trans (by linarith [abs_nonneg c₀])
  · simp only [empiricalQuadCost]
    have : (fun i : Fin n => ((x i : interior S) : E)) =
        fun i : Fin n => ((y i : interior S) : E) :=
      funext fun i => by rw [hxy i (by simp)]
    rw [this]
  · refine Metric.eventually_nhds_iff.2 ⟨ε / 2, by positivity, fun θ' hθ' y => ?_⟩
    have := abs_samplePot_sub_le θ' θ y
    linarith [hθ'.le]
  · rw [hDeq, hDeq]
    linarith [hmin₀ θ.1 θ.2]
  · rw [hDeq, hDeq] at hθeq
    have hJ : potDualValue P Q θ.1 = potDualValue P Q θ₀' := by linarith
    have hminθ : ∀ θ' ∈ potSet L R y₀, potDualValue P Q θ.1 ≤ potDualValue P Q θ' :=
      fun θ' h => hJ ▸ hmin₀ θ' h
    obtain ⟨C, hC⟩ := exists_const_of_isMinOn_potSet hP hPR hL θ.2 h₀' hminθ hmin₀
    simp only [pdiff, samplePot, hθ₀]
    rw [hC y y.2, hC z z.2]
    ring
  · obtain ⟨C, hC⟩ := exists_const_of_isQuadDualMinimizer_of_potSet hP hPR hQL hL h₀' hmin₀
      hm hc
    refine ⟨2 * C, fun y => ?_⟩
    simp only [samplePot, hθ₀]
    rw [hC y y.2]
    ring

end Hyps

/-! ### Theorems 3.2 and 4.1 for `W₂²(Pₙ, Q)` -/

section Main

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μH : Measure E}
  [μH.IsAddHaarMeasure] {S : Set E} {P Q : Measure E} {L : Set E} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → interior S}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
theorem exists_nnreal_norm_le {F : Type*} [NormedAddCommGroup F] {s : Set F}
    (hs : Bornology.IsBounded s) : ∃ R : ℝ≥0, ∀ x ∈ s, ‖x‖ ≤ R := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  exact ⟨C.toNNReal, fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
theorem variance_eq_of_eq_add_const {f g : Ω → ℝ} [IsProbabilityMeasure μ]
    (hf : Measurable f) {c : ℝ} (h : ∀ ω, f ω = g ω + c) : Var[f; μ] = Var[g; μ] := by
  have hg : g = fun ω => f ω + -c := funext fun ω => by rw [h ω]; ring
  rw [hg, variance_add_const hf.aestronglyMeasurable]

/-- **Theorem 4.1** (p. 944), **CLT for the empirical quadratic transportation cost**, for
bounded supports: let `P` satisfy (3) relative to a bounded convex set `S` (`PosDensityOnConvex`
with respect to an additive Haar measure `μH`), let `Q` be concentrated on a compact nonempty `L`,
and let `X₀, X₁, …` be i.i.d. with law `P`, with values in the interior of `S`. For every
optimal transportation potential `φ₀` from `P` to `Q` (a minimizer `(φ₀, ψ₀)` of the dual
objective (1), p. 930) convex on the interior of `S`,
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²(P, Q))`, `σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`.
Such a `φ₀` exists (`exists_isQuadDualMinimizer_convexOn`). Compared with the paper: bounded
supports instead of moments of order `4 + δ`, and no density assumption on `Q`. -/
theorem tendstoInDistribution_sqrt_mul_empiricalQuadCost_sub [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hS : Bornology.IsBounded S) (hLc : IsCompact L) (hLne : L.Nonempty)
    (hQL : ∀ᵐ y ∂Q, y ∈ L) (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (fun ω => (X 0 ω : E)) = P)
    {φ₀ ψ₀ : E → ℝ} (hm : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0
      (Var[fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (empiricalQuadCost Q n (fun j => X j ω) -
          ∫ ω', empiricalQuadCost Q n (fun j => X j ω') ∂μ)) atTop Y (fun _ => μ) P' := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have : Nonempty L := hLne.to_subtype
  obtain ⟨R, hSR⟩ := exists_nnreal_norm_le hS
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ham, haK, ha₀K, hacont, hb, hmax, huniq,
    hint, hid⟩ := empiricalQuadCost_hyps (μ := μ) (R := R) (y₀ := ⟨hLne.some, hLne.some_mem⟩)
      hP hSR hQL hXm hlaw
  obtain ⟨c, hcid⟩ := hid φ₀ ψ₀ hm hc
  have hvar := variance_eq_of_eq_add_const (μ := μ) (ha₀m.comp (hXm 0))
    (g := fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω)) fun ω => hcid (X 0 ω)
  rw [← hvar] at hY
  exact tendstoInDistribution_sqrt_mul_sub_of_compact hXm hX hident hrep hTm hTC hTd ha₀m ham
    haK ha₀K hacont hb hmax huniq hint hY

/-- **Theorem 4.1** (p. 944), **variance limit**, for bounded supports (setting of
`tendstoInDistribution_sqrt_mul_empiricalQuadCost_sub`):
`n Var W₂²(Pₙ, Q) → σ²(P, Q) = Var(‖X₀‖² − 2φ₀(X₀))`. -/
theorem tendsto_mul_variance_empiricalQuadCost [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hS : Bornology.IsBounded S) (hLc : IsCompact L) (hLne : L.Nonempty)
    (hQL : ∀ᵐ y ∂Q, y ∈ L) (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (fun ω => (X 0 ω : E)) = P)
    {φ₀ ψ₀ : E → ℝ} (hm : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀) :
    Tendsto (fun n : ℕ => (n : ℝ) * Var[fun ω => empiricalQuadCost Q n (fun j => X j ω); μ])
      atTop (𝓝 (Var[fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω); μ])) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have : Nonempty L := hLne.to_subtype
  obtain ⟨R, hSR⟩ := exists_nnreal_norm_le hS
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ham, haK, ha₀K, hacont, hb, hmax, huniq,
    hint, hid⟩ := empiricalQuadCost_hyps (μ := μ) (R := R) (y₀ := ⟨hLne.some, hLne.some_mem⟩)
      hP hSR hQL hXm hlaw
  obtain ⟨c, hcid⟩ := hid φ₀ ψ₀ hm hc
  have hvar := variance_eq_of_eq_add_const (μ := μ) (ha₀m.comp (hXm 0))
    (g := fun ω => ‖(X 0 ω : E)‖ ^ 2 - 2 * φ₀ (X 0 ω)) fun ω => hcid (X 0 ω)
  rw [← hvar]
  exact tendsto_mul_variance_of_compact hXm hX hident hrep hTm hTC hTd ha₀m ham haK ha₀K hacont
    hb hmax huniq hint

/-- **Theorem 3.2** (p. 940) for bounded supports (setting of
`tendstoInDistribution_sqrt_mul_empiricalQuadCost_sub`): the remainder
`Rₙ = W₂²(Pₙ, Q) − n⁻¹ ∑_{i<n} (‖Xᵢ‖² − 2φ₀(Xᵢ))` satisfies `n Var Rₙ → 0`. -/
theorem tendsto_mul_variance_remainder_empiricalQuadCost [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hP : PosDensityOnConvex μH P S)
    (hS : Bornology.IsBounded S) (hLc : IsCompact L) (hLne : L.Nonempty)
    (hQL : ∀ᵐ y ∂Q, y ∈ L) (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hlaw : μ.map (fun ω => (X 0 ω : E)) = P)
    {φ₀ ψ₀ : E → ℝ} (hm : IsQuadDualMinimizer P Q φ₀ ψ₀) (hc : ConvexOn ℝ (interior S) φ₀) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ ω,
      (remainder (empiricalQuadCost Q) (fun y : interior S => ‖(y : E)‖ ^ 2 - 2 * φ₀ y) n
          (fun j => X j ω) -
        ∫ ω', remainder (empiricalQuadCost Q) (fun y : interior S => ‖(y : E)‖ ^ 2 - 2 * φ₀ y)
          n (fun j => X j ω') ∂μ) ^ 2 ∂μ) atTop (𝓝 0) := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  have : Nonempty L := hLne.to_subtype
  obtain ⟨R, hSR⟩ := exists_nnreal_norm_le hS
  obtain ⟨θhat, θ₀, C, K, hrep, hTm, hTC, hTd, ha₀m, ham, haK, ha₀K, hacont, hb, hmax, huniq,
    hint, hid⟩ := empiricalQuadCost_hyps (μ := μ) (R := R) (y₀ := ⟨hLne.some, hLne.some_mem⟩)
      hP hSR hQL hXm hlaw
  obtain ⟨c, hcid⟩ := hid φ₀ ψ₀ hm hc
  have h := tendsto_mul_variance_remainder_of_compact hXm hX hident hrep hTm hTC hTd ha₀m ham
    haK ha₀K hacont hb hmax huniq hint
  set a₁ : interior S → ℝ := fun y => ‖(y : E)‖ ^ 2 - 2 * φ₀ y with ha₁
  have hrem : ∀ n x, remainder (empiricalQuadCost Q) a₁ n x =
      remainder (empiricalQuadCost Q) (samplePot θ₀) n x + (n : ℝ)⁻¹ * n * c := by
    intro n x
    simp only [remainder, ha₁]
    have : ∑ j ∈ range n, (‖((x j : interior S) : E)‖ ^ 2 - 2 * φ₀ (x j)) =
        ∑ j ∈ range n, samplePot θ₀ (x j) - n * c := by
      rw [Finset.sum_congr rfl fun j _ => (show ‖((x j : interior S) : E)‖ ^ 2 - 2 * φ₀ (x j) =
        samplePot θ₀ (x j) - c by rw [hcid]; ring), Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [this]
    ring
  have hRm := measurable_remainder hTm ha₀m
  have hRi : ∀ n, Integrable (fun ω =>
      remainder (empiricalQuadCost Q) (samplePot θ₀) n (fun j => X j ω)) μ := fun n =>
    integrable_of_abs_le ((hRm n).comp (measurable_pi_iff.2 hXm))
      fun ω => abs_remainder_le hTC ha₀K n _
  convert h using 3 with n
  congr 1
  funext ω
  rw [hrem, integral_congr_ae (Eventually.of_forall fun ω' => hrem n (fun j => X j ω')),
    integral_add (hRi n) (integrable_const _), integral_const]
  simp

end Main

/-! ### Non-vacuity: uniform `P` on `[0, 1]` and a two-point target -/

section Example

open Set

/-- `x ↦ 1` if `x > 1/2` and `0` otherwise. -/
noncomputable def splitAtHalf (x : ℝ) : ℝ := if 1 / 2 < x then 1 else 0

theorem measurable_splitAtHalf : Measurable splitAtHalf :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The target law `Q = (δ₀ + δ₁)/2`, as the image of the uniform law on `[0, 1]` under
`splitAtHalf`. -/
noncomputable def twoPointSplitLaw : Measure ℝ := uniformIcc01.map splitAtHalf

instance : IsProbabilityMeasure twoPointSplitLaw := by
  unfold twoPointSplitLaw; infer_instance

theorem finite_zero_one : ({0, 1} : Set ℝ).Finite := (Set.finite_singleton 1).insert 0

theorem splitAtHalf_mem (x : ℝ) : splitAtHalf x ∈ ({0, 1} : Set ℝ) := by
  unfold splitAtHalf
  split_ifs <;> simp

theorem ae_mem_twoPointSplitLaw : ∀ᵐ y ∂twoPointSplitLaw, y ∈ ({0, 1} : Set ℝ) :=
  (ae_map_iff measurable_splitAtHalf.aemeasurable finite_zero_one.measurableSet).2
    (Eventually.of_forall splitAtHalf_mem)

/-- The optimal potential `φ₀(x) = max(0, x − 1/2)` from the uniform law to `twoPointSplitLaw`. -/
noncomputable def splitAtHalfPot (x : ℝ) : ℝ := max 0 (x - 1 / 2)

theorem splitAtHalfPot_add (x : ℝ) : splitAtHalfPot x + splitAtHalf x / 2 = x * splitAtHalf x := by
  unfold splitAtHalfPot splitAtHalf
  split_ifs with h
  · rw [max_eq_right (by linarith)]; ring
  · rw [max_eq_left (by linarith)]; ring

theorem convexOn_splitAtHalfPot : ConvexOn ℝ univ splitAtHalfPot :=
  (convexOn_const 0 convex_univ).sup ((convexOn_id convex_univ).add (convexOn_const _ convex_univ))

/-- `(max(0, x − 1/2), y/2)` minimizes the dual objective for the uniform law on `[0, 1]` and
`twoPointSplitLaw`: the coupling `(Id, splitAtHalf)_# P` attains its value. -/
theorem isQuadDualMinimizer_splitAtHalfPot :
    IsQuadDualMinimizer uniformIcc01 twoPointSplitLaw splitAtHalfPot (fun y => y / 2) := by
  set f : ℝ → ℝ × ℝ := fun x => (x, splitAtHalf x) with hf
  have hfm : Measurable f := measurable_id.prodMk measurable_splitAtHalf
  have hπ : IsCoupling (uniformIcc01.map f) uniformIcc01 twoPointSplitLaw := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map measurable_fst hfm]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hfm]
      rfl
  have hae : ∀ᵐ x ∂uniformIcc01, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hsplit : ∀ x, |splitAtHalf x| ≤ 1 := fun x => by
    unfold splitAtHalf; split_ifs <;> simp
  have hcont : Continuous fun z : ℝ × ℝ => ⟪z.1, z.2⟫ := continuous_fst.inner continuous_snd
  have hint : Integrable (fun z : ℝ × ℝ => ⟪z.1, z.2⟫) (uniformIcc01.map f) := by
    rw [integrable_map_measure hcont.aestronglyMeasurable hfm.aemeasurable]
    refine Integrable.of_bound (C := 1) ((hcont.measurable.comp hfm).aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    simp only [Function.comp_apply, hf, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      abs_mul]
    have h1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    nlinarith [abs_nonneg x, abs_nonneg (splitAtHalf x), hsplit x]
  have hφi : Integrable splitAtHalfPot uniformIcc01 := by
    refine Integrable.of_bound (C := 1)
      (((continuous_const (y := (0 : ℝ))).max (continuous_id.sub (continuous_const (y := 1 / 2)))).aestronglyMeasurable) ?_
    filter_upwards [hae] with x hx
    simp only [splitAtHalfPot, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> [exact (by linarith [le_max_left 0 (x - 1 / 2)]);
      exact max_le (by norm_num) (by linarith [hx.2])]
  have hψi : Integrable (fun y : ℝ => y / 2) twoPointSplitLaw := by
    refine Integrable.of_bound (C := 1) (by fun_prop) ?_
    filter_upwards [ae_mem_twoPointSplitLaw] with y hy
    rcases hy with rfl | rfl <;> norm_num
  have hfeas : IsQuadDualFeasible uniformIcc01 twoPointSplitLaw splitAtHalfPot
      (fun y => y / 2) := by
    refine ⟨hφi, hψi, univ, {0, 1}, by simp, ae_iff.1 ae_mem_twoPointSplitLaw, ?_⟩
    rintro x - y (rfl | rfl)
    · have hi : ⟪x, (0 : ℝ)⟫ = 0 := by simp
      rw [hi, zero_div, add_zero]
      exact le_max_left _ _
    · have hi : ⟪x, (1 : ℝ)⟫ = x := by simp
      rw [hi]
      linarith [le_max_right 0 (x - 1 / 2), show splitAtHalfPot x = max 0 (x - 1 / 2) from rfl]
  refine isQuadDualMinimizer_of_quadDualValue_eq hπ hint hfeas ?_
  have hψi' : Integrable (fun x => splitAtHalf x / 2) uniformIcc01 :=
    (integrable_map_measure (by fun_prop) measurable_splitAtHalf.aemeasurable).1 hψi
  rw [quadDualValue, integral_map hfm.aemeasurable hcont.aestronglyMeasurable,
    show ∫ y, y / 2 ∂twoPointSplitLaw = ∫ x, splitAtHalf x / 2 ∂uniformIcc01 from
      integral_map measurable_splitAtHalf.aemeasurable (by fun_prop),
    ← integral_add hφi hψi']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hf, RCLike.inner_apply, conj_trivial]
  rw [splitAtHalfPot_add, mul_comm]

/-- The uniform law on `(0, 1)` as a law on the subtype `interior [0, 1]`. -/
noncomputable def uniformIooLaw : Measure (interior (Icc (0 : ℝ) 1)) :=
  uniformIcc01.comap Subtype.val

theorem map_val_uniformIooLaw : uniformIooLaw.map Subtype.val = uniformIcc01 := by
  rw [uniformIooLaw, map_comap_subtypeVal isOpen_interior.measurableSet]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [interior_Icc, ae_iff]
  have : {x : ℝ | x ∉ Set.Ioo 0 1} ∩ Icc 0 1 ⊆ {0, 1} := by
    rintro x ⟨hx, hx'⟩
    simp only [mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at hx
    rcases hx with h | h
    · left; linarith [hx'.1]
    · right; show x = 1; linarith [hx'.2]
  rw [uniformIcc01, Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null this (finite_zero_one.measure_zero volume)

instance : IsProbabilityMeasure uniformIooLaw := by
  constructor
  have h := congrArg (fun ν : Measure ℝ => ν univ) map_val_uniformIooLaw
  simp only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    measure_univ] at h
  exact h

/-- The law of an i.i.d. sequence of uniform observations in `(0, 1)` (coordinates of the
infinite product). -/
noncomputable def iidUniformIooLaw : Measure (ℕ → interior (Icc (0 : ℝ) 1)) :=
  Measure.infinitePi fun _ => uniformIooLaw

instance : IsProbabilityMeasure iidUniformIooLaw := by
  unfold iidUniformIooLaw; infer_instance

theorem iidUniformIooLaw_hyps :
    (∀ i, Measurable fun ω : ℕ → interior (Icc (0 : ℝ) 1) => ω i) ∧
      iIndepFun (fun i (ω : ℕ → interior (Icc (0 : ℝ) 1)) => ω i) iidUniformIooLaw ∧
      (∀ i, IdentDistrib (fun ω : ℕ → interior (Icc (0 : ℝ) 1) => ω i) (fun ω => ω 0)
        iidUniformIooLaw iidUniformIooLaw) ∧
      iidUniformIooLaw.map (fun ω => ((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)) = uniformIcc01 := by
  refine ⟨fun i => measurable_pi_apply i, ?_, fun i => ⟨(measurable_pi_apply i).aemeasurable,
    (measurable_pi_apply 0).aemeasurable, ?_⟩, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ => uniformIooLaw) (X := fun _ x => x)
      fun _ => measurable_id
  · rw [iidUniformIooLaw, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · rw [show (fun ω : ℕ → interior (Icc (0 : ℝ) 1) => ((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)) =
        Subtype.val ∘ fun ω => ω 0 from rfl,
      ← Measure.map_map measurable_subtypeVal (measurable_pi_apply 0), iidUniformIooLaw,
      Measure.infinitePi_map_eval, map_val_uniformIooLaw]

/-- **Non-degeneracy of the example**: `σ² = Var(X₀² − 2 max(0, X₀ − 1/2)) > 0` for uniform
`X₀`. (Its value is `1/180`; positivity suffices here.) -/
theorem variance_splitAtHalf_pos :
    0 < Var[fun ω : ℕ → interior (Icc (0 : ℝ) 1) =>
      ‖((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)‖ ^ 2 - 2 * splitAtHalfPot (ω 0);
        iidUniformIooLaw] := by
  set g : ℝ → ℝ := fun x => ‖x‖ ^ 2 - 2 * splitAtHalfPot x with hg
  have hgc : Continuous g :=
    by unfold g splitAtHalfPot; fun_prop
  have hX0 : Measurable fun ω : ℕ → interior (Icc (0 : ℝ) 1) =>
      ((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ) :=
    measurable_subtypeVal.comp (measurable_pi_apply 0)
  set f := fun ω : ℕ → interior (Icc (0 : ℝ) 1) => g ((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)
    with hfdef
  have hfm : Measurable f := hgc.measurable.comp hX0
  have hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ 3 := by
    intro x hx
    simp only [hg, splitAtHalfPot, Real.norm_eq_abs, sq_abs]
    have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have h2 : max 0 (x - 1 / 2) ≤ 1 := max_le (by norm_num) (by linarith [hx.2])
    have h3 : 0 ≤ max 0 (x - 1 / 2) := le_max_left _ _
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hfb : ∀ ω, |f ω| ≤ 3 := fun ω => hgb _ (interior_subset (ω 0).2)
  refine lt_of_le_of_ne (variance_nonneg _ _) (fun h0 => ?_)
  rw [variance_eq_integral hfm.aemeasurable] at h0
  set m := ∫ ω, f ω ∂iidUniformIooLaw
  have hint : Integrable (fun ω => (f ω - m) ^ 2) iidUniformIooLaw :=
    integrable_of_abs_le ((hfm.sub measurable_const).pow_const 2) (C := (3 + |m|) ^ 2)
      fun ω => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have := abs_sub (f ω) m
        nlinarith [hfb ω, abs_nonneg (f ω - m), abs_nonneg m, sq_abs (f ω - m)]
  have hae : ∀ᵐ ω ∂iidUniformIooLaw, (f ω - m) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).1 h0.symm
  set U : Set ℝ := interior (Icc (0 : ℝ) 1) ∩ g ⁻¹' {m}ᶜ with hU
  have hUo : IsOpen U := isOpen_interior.inter (isOpen_compl_singleton.preimage hgc)
  have hUne : U.Nonempty := by
    by_cases hm : g (1 / 4) = m
    · refine ⟨1 / 2, by rw [interior_Icc]; norm_num, ?_⟩
      simp only [Set.mem_preimage, mem_compl_iff, mem_singleton_iff, ← hm, hg, splitAtHalfPot]
      norm_num
    · exact ⟨1 / 4, by rw [interior_Icc]; norm_num, hm⟩
  have hpos := posDensityOnConvex_uniformIcc01.pos_of_isOpen hUo inter_subset_left hUne
  have hlaw := iidUniformIooLaw_hyps.2.2.2
  rw [← hlaw, Measure.map_apply hX0 hUo.measurableSet] at hpos
  refine hpos.ne' (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae))
  simp only [Set.mem_preimage, hU, mem_inter_iff, mem_compl_iff, mem_singleton_iff] at hω
  simp only [mem_ofPred_eq, hfdef]
  intro h
  exact hω.2 (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h))

/-- **Non-vacuity of Theorem 4.1 (CLT)** with a non-degenerate limit and a non-affine statistic:
for i.i.d. uniform observations on `(0, 1)` and `Q = (δ₀ + δ₁)/2` (`twoPointSplitLaw`),
`√n (W₂²(Pₙ, Q) − E W₂²(Pₙ, Q)) ⇝ N(0, σ²)` with
`σ² = Var(X₀² − 2 max(0, X₀ − 1/2)) > 0` (`variance_splitAtHalf_pos`). -/
theorem tendstoInDistribution_empiricalQuadCost_twoPoint {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (Var[fun ω : ℕ → interior (Icc (0 : ℝ) 1) =>
      ‖((ω 0 : interior (Icc (0 : ℝ) 1)) : ℝ)‖ ^ 2 - 2 * splitAtHalfPot (ω 0);
        iidUniformIooLaw]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → interior (Icc (0 : ℝ) 1)) => Real.sqrt n *
        (empiricalQuadCost twoPointSplitLaw n (fun j => ω j) -
          ∫ ω', empiricalQuadCost twoPointSplitLaw n (fun j => ω' j) ∂iidUniformIooLaw))
      atTop Y (fun _ => iidUniformIooLaw) P' := by
  obtain ⟨hXm, hX, hident, hlaw⟩ := iidUniformIooLaw_hyps
  exact tendstoInDistribution_sqrt_mul_empiricalQuadCost_sub (μH := volume)
    posDensityOnConvex_uniformIcc01 (Metric.isBounded_Icc 0 1) finite_zero_one.isCompact
    (by simp) ae_mem_twoPointSplitLaw hXm hX hident hlaw isQuadDualMinimizer_splitAtHalfPot
    (convexOn_splitAtHalfPot.subset (subset_univ _) (convex_Icc 0 1).interior) hY

end Example

end EmpiricalProcess.DelBarrioLoubes
