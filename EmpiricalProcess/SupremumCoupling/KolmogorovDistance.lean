/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.RectExtended

/-!
# Gaussian approximation of suprema of empirical processes in Kolmogorov distance

Sources:

* [CCK14] V. Chernozhukov, D. Chetverikov and K. Kato (2014), Gaussian approximation of suprema
  of empirical processes, *Ann. Statist.* 42(4), 1564–1597.
* [CCK16] V. Chernozhukov, D. Chetverikov and K. Kato (2016), Empirical and multiplier bootstraps
  for suprema of empirical processes of increasing complexity, and related Gaussian couplings,
  *Stochastic Process. Appl.* 126, 3632–3651.
* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Locators: [CCK14] Theorem 2.1 (pp. 1569–1570), Remark 2.5 and Lemma 2.3 (p. 1573), Remark 4.1
(p. 1584); [CCK16] Theorem 2.1 (p. 3636), Remark 2.3 and Lemma 2.1 (p. 3637), Step 1 of the
proof of Theorem 2.1 (p. 3639); [CCK17] Proposition 2.1 (p. 2314).

## Setting

`ξ₁, …, ξₙ` are independent random elements of a measurable space `S` (not necessarily
identically distributed), `f : T → S → ℝ` is a class of functions indexed by an arbitrary set `T`,
and `c : T → ℝ` is a deterministic shift ([CCK16]'s functional `B`). The (centered, scaled)
empirical process is `𝔾ₙ t = n^{-1/2} ∑ᵢ (f_t(ξᵢ) − E f_t(ξᵢ))` (`centeredEmpProc`), and the
statistic is the shifted supremum `Z = sup_t (c t + 𝔾ₙ t)` (`shiftedSup`), as in [CCK16], (3).

## Main results

1. **Coupling to Kolmogorov distance** (`abs_measureReal_le_sub_le_of_coupling`, [CCK16],
   Lemma 2.1, p. 3637): if `P(|V − W| > r₁) ≤ r₂` and `P(|W − s| ≤ r₁) ≤ η` for all `s`, then
   `|P(V ≤ t) − P(W ≤ t)| ≤ η + r₂`.
2. **Discretization transfer** (`abs_measureReal_le_sub_le_of_lowerApprox`, the library's own):
   `Z ≥ Zₚ`, `Z' ≥ Zₚ'` on two probability spaces; if the excesses exceed `r` with
   probability at most `ρ₁`, `ρ₂`, the distribution functions of `Zₚ`, `Zₚ'` are within `κ`,
   and `Zₚ'` has increments `P(t − r < Zₚ' ≤ t) ≤ η`, then the distribution functions of `Z`, `Z'`
   are within `κ + η + max ρ₁ ρ₂`. Two-sided version `abs_measureReal_le_sub_le_of_approx`
   (no order, bound `κ + 2η + ρ₁ + ρ₂`).
3. **Deterministic net sandwich** (`shiftedNetMax_le_shiftedSup`, `shiftedSup_le_shiftedNetMax`;
   Step 1 of the proof of [CCK16], Theorem 2.1, p. 3639): for a finite net `τ : Fin p → T`, a
   projection `pr : T → Fin p` with `|c t − c (τ (pr t))| ≤ ε` and
   `|g t − g (τ (pr t))| ≤ d` for all `t`, the supremum is finite and
   `max_j (c + g)(τ j) ≤ sup_t (c + g) t ≤ max_j (c + g)(τ j) + ε + d`.
4. **Abstract approximation theorem** (`abs_shiftedSup_sub_le_of_orthant`): with `Xᵢ` the
   centered net evaluations `(f_{τ j}(ξᵢ) − E f_{τ j}(ξᵢ))_j` (`netEvalVec`), any comparison sum
   `S^Y` on the same space whose orthant probabilities are within `κ` of those of `S^X` and which
   has linear anti-concentration `L`, any process `G` on another probability space whose net
   marginal `(G(τ j))_j` has the law of `S^Y`, and moduli `D ≥ sup_t |𝔾ₙ t − 𝔾ₙ (τ (pr t))|`,
   `D' ≥ sup_t |G t − G (τ (pr t))|` with `E D, E D' ≤ φ`: for every `γ > 0` and `s`,
   `|P(sup_t (c + 𝔾ₙ) ≤ s) − Q(sup_t (c + G) ≤ s)| ≤ κ + L (ε + φ/γ) + γ`.
5. **Gaussian approximation of suprema, Kolmogorov form** (`abs_shiftedSup_sub_le_expMoment`,
   `abs_shiftedSup_sub_le_maxMoment`): item 4 with `κ` from [CCK17], Proposition 2.1 ((E.1), resp.
   (E.2) with `q ≥ 3`) applied to the net evaluations, and `L = (√2 + 2) √(log p) / √b` from
   Nazarov's inequality for the Gaussian net marginal. For (E.1):
   `|P(Z ≤ s) − Q(Z̃ ≤ s)| ≤ C₁(b) (B² log⁷(pn)/n)^{1/6}
     + (√2 + 2) √(log p) / √b · (ε + φ/γ) + γ`,
   where `Z̃ = sup_t (c t + G t)` and `G` is any process whose net marginal has the Gaussian law
   `N(0, n⁻¹ ∑ᵢ Cov Xᵢ)` (realized as the law of `S^Y`).
6. **Non-vacuity** (`radGaussCopy_shiftedSup_expMoment`, `radGaussCopy_shiftedSup_maxMoment`):
   Rademacher data against standard Gaussian vectors, the class of coordinate projections on
   `ℝᵖ` (the net is the whole class, so all discretization terms vanish): every hypothesis of
   item 5 (hence of item 4) holds, and
   `|P(maxⱼ S^X_j ≤ s) − P(maxⱼ S^Y_j ≤ s)| ≤ C₁(1) (4 log⁷(pn)/n)^{1/6}`
   for every `s` (and the (E.2) analogue), which tends to `0` when `log⁷(pn) = o(n)`. For an
   infinite class the discretization terms are nonzero and enter through `hD`, `hD'`; no witness
   with an infinite class or nonzero moduli is given. `radGaussCopy_shiftedSup_shift` exercises
   the shift part of the discretization path (`ε > 0`, projection `pr` not the identity, net a
   proper subset of the class). The hypotheses of items 1–2 hold trivially (for instance
   `V = W`, `Z = Zₚ`), with nontrivial conclusions whenever the inputs are small.

## Relation to [CCK14] and [CCK16] (deviations)

* **Kolmogorov distance, not a coupling.** [CCK14], Theorem 2.1, and [CCK16], Theorem 2.1,
  construct a random variable `Z̃ =ᵈ sup_t (c t + G_P t)` on the sample space with
  `P(|Z − Z̃| > …) ≤ …`, through Strassen's theorem ([CCK14], Lemma 4.1; [CCK16], Lemma 4.1).
  The results above are Kolmogorov-distance bounds of the kind that [CCK14], Remark 2.5 and
  Lemma 2.3, derive from the coupling and that [CCK16], Remark 2.3, calls for. They are proved
  directly, with the terms listed below in place of those papers' terms. Item 1 is the route
  from a coupling to such a statement. Coupling forms, with Strassen's theorem as an explicit
  hypothesis and a Lindeberg error term, are `SupremumCoupling.exists_shiftedSup_coupled_of_uniform`
  and `SupremumCoupling.exists_vmax_coupled_of_uniform`.
* **Anti-concentration on the net.** [CCK14], Lemma 2.3, and [CCK16], Remark 2.3, need
  anti-concentration of the supremum of the Gaussian process ([CCK16], Lemma 2.2). Here only the
  finite maximum over the net needs it, and Nazarov's inequality supplies it; the price is the
  factor `(√2 + 2) √(log p) / √b` (`p` the size of the net) in place of [CCK14], Lemma 2.3's
  factor `C (E Z̃ + √(1 ∨ log(σ̲/r₁)))`, whose constant `C` depends on `σ̲` and `σ̄`.
* **Discretization terms are explicit.** [CCK14], Theorem 2.1, bounds the discretization error
  by `φₙ(δ) = E‖𝔾ₙ‖_{F_δ} ∨ E‖G_P‖_{F_δ}` ((3), p. 1569) and Markov's inequality, and Lemma 2.2
  bounds `φₙ(δ)` by uniform entropy. Here the moduli `D`, `D'` and the bound `φ` are hypotheses
  (integrable majorants of the net-approximation errors), and Markov's inequality is applied in
  the proof. The entropy bounds ([CCK14], Lemma 2.2, Theorems 5.1–5.2; Dudley's inequality and the
  Borell–Sudakov–Tsirel'son inequality in Step 2 of [CCK16]) are not formalized here, so the
  VC-type corollaries ([CCK14], Corollary 2.2; [CCK16], Theorem 2.1 with `Kₙ`) are not derived.
* **Generality.** Independent, not necessarily identically distributed `ξᵢ` ([CCK14], [CCK16]:
  i.i.d.); any index set `T`, no pointwise measurability (A1) and no envelope; the process `G` is
  constrained only through the law of its net marginal and the modulus `D'`, so neither
  tightness nor pre-Gaussianity (A3) is assumed; the shift `c` as in [CCK16] (`c = 0` is
  [CCK14]); events of the empirical side need not be measurable (`measureReal` is the outer
  measure). The moment conditions are those of [CCK17], Proposition 2.1, imposed on the net
  evaluations: (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b`, (M.2) with `k = 1`, (E.1) or (E.2). The comparison
  vectors `Y`, `W` of [CCK17] must live on the data space `(Ω, P)` and be independent of the
  data, which in general means enlarging the space.
* **Rate.** The CLT term is [CCK17]'s `(B² log⁷(pn)/n)^{1/6}`; [CCK14]'s term
  `n^{-1/6} γ^{-1/3} H_n^{2/3}` is sharper in the power of the logarithm.
-/

namespace EmpiricalProcess
namespace SupremumGaussianApprox

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianComparisonMax
  HighDimCLTRate HighDimCLTRateApplications HighDimCLT HighDimRectExtended

/-! ### From a coupling to Kolmogorov distance -/

section Transfer

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'}

/-- **[CCK16], Lemma 2.1, p. 3637.** If `P(|V − W| > r₁) ≤ r₂` and `W` satisfies the
anti-concentration bound `P(|W − s| ≤ r₁) ≤ η` for every `s`, then for every `t`,
`|P(V ≤ t) − P(W ≤ t)| ≤ η + r₂`. Any finite measure; no measurability of `V`, `W` (events are
measured by `measureReal`, the outer measure), and `r₁, r₂ > 0` is not needed. [CCK16] states
the bound with the supremum over `s`, which is the case `η = sup_s P(|W − s| ≤ r₁)`. -/
theorem abs_measureReal_le_sub_le_of_coupling [IsFiniteMeasure P] {V W : Ω → ℝ}
    {r₁ r₂ η : ℝ} (hc : P.real {ω | r₁ < |V ω - W ω|} ≤ r₂)
    (hac : ∀ s, P.real {ω | |W ω - s| ≤ r₁} ≤ η) (t : ℝ) :
    |P.real {ω | V ω ≤ t} - P.real {ω | W ω ≤ t}| ≤ η + r₂ := by
  have h1 : {ω | V ω ≤ t} ⊆ ({ω | W ω ≤ t} ∪ {ω | |W ω - t| ≤ r₁})
      ∪ {ω | r₁ < |V ω - W ω|} := by
    intro ω (hω : V ω ≤ t)
    by_cases hW : W ω ≤ t
    · exact Or.inl (Or.inl hW)
    by_cases hr : |W ω - t| ≤ r₁
    · exact Or.inl (Or.inr hr)
    right
    have hW' := not_le.1 hW
    have hr' := not_le.1 hr
    rw [abs_of_pos (by linarith)] at hr'
    exact lt_abs.2 (Or.inr (show r₁ < -(V ω - W ω) by linarith))
  have h2 : {ω | W ω ≤ t} ⊆ ({ω | V ω ≤ t} ∪ {ω | |W ω - t| ≤ r₁})
      ∪ {ω | r₁ < |V ω - W ω|} := by
    intro ω (hω : W ω ≤ t)
    by_cases hV : V ω ≤ t
    · exact Or.inl (Or.inl hV)
    by_cases hr : |W ω - t| ≤ r₁
    · exact Or.inl (Or.inr hr)
    right
    have hV' := not_le.1 hV
    have hr' := not_le.1 hr
    rw [abs_of_nonpos (by linarith)] at hr'
    exact lt_abs.2 (Or.inl (show r₁ < V ω - W ω by linarith))
  have u1 : P.real {ω | V ω ≤ t} ≤ P.real {ω | W ω ≤ t} + P.real {ω | |W ω - t| ≤ r₁}
      + P.real {ω | r₁ < |V ω - W ω|} :=
    (measureReal_mono (μ := P) h1).trans ((measureReal_union_le _ _).trans
      (by linarith [measureReal_union_le (μ := P) {ω | W ω ≤ t} {ω | |W ω - t| ≤ r₁}]))
  have u2 : P.real {ω | W ω ≤ t} ≤ P.real {ω | V ω ≤ t} + P.real {ω | |W ω - t| ≤ r₁}
      + P.real {ω | r₁ < |V ω - W ω|} :=
    (measureReal_mono (μ := P) h2).trans ((measureReal_union_le _ _).trans
      (by linarith [measureReal_union_le (μ := P) {ω | V ω ≤ t} {ω | |W ω - t| ≤ r₁}]))
  have a := hac t
  rw [abs_le]
  constructor <;> linarith

/-- **Discretization transfer, one-sided** (the library's own; the structure of the
Kolmogorov-distance argument behind [CCK14], Remark 2.5, and [CCK16], Remark 2.3, run on a finite
net). Let `Zₚ ≤ Z` on `(Ω, P)` and `Zₚ' ≤ Z'` on `(Ω', Q)`, finite measures, with
`P(Z − Zₚ > r) ≤ ρ₁`, `Q(Z' − Zₚ' > r) ≤ ρ₂`, the distribution functions of `Zₚ` and `Zₚ'` within
`κ`, and the increments `Q(Zₚ' ≤ t) − Q(Zₚ' ≤ t − r) ≤ η`. Then for every `t`,
`|P(Z ≤ t) − Q(Z' ≤ t)| ≤ κ + η + max ρ₁ ρ₂`. Only `Zₚ'` needs anti-concentration; no
measurability is assumed. -/
theorem abs_measureReal_le_sub_le_of_lowerApprox [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Z Zp : Ω → ℝ} {Z' Zp' : Ω' → ℝ} {r ρ₁ ρ₂ κ η : ℝ}
    (hle : ∀ ω, Zp ω ≤ Z ω) (hle' : ∀ ω, Zp' ω ≤ Z' ω)
    (hd : P.real {ω | r < Z ω - Zp ω} ≤ ρ₁) (hd' : Q.real {ω | r < Z' ω - Zp' ω} ≤ ρ₂)
    (hκ : ∀ t, |P.real {ω | Zp ω ≤ t} - Q.real {ω | Zp' ω ≤ t}| ≤ κ)
    (hac : ∀ t, Q.real {ω | Zp' ω ≤ t} - Q.real {ω | Zp' ω ≤ t - r} ≤ η) (t : ℝ) :
    |P.real {ω | Z ω ≤ t} - Q.real {ω | Z' ω ≤ t}| ≤ κ + η + max ρ₁ ρ₂ := by
  have a1 : P.real {ω | Z ω ≤ t} ≤ P.real {ω | Zp ω ≤ t} :=
    measureReal_mono fun ω (h : Z ω ≤ t) => (hle ω).trans h
  have a4 : Q.real {ω | Z' ω ≤ t} ≤ Q.real {ω | Zp' ω ≤ t} :=
    measureReal_mono fun ω (h : Z' ω ≤ t) => (hle' ω).trans h
  have a2 : Q.real {ω | Zp' ω ≤ t - r} ≤ Q.real {ω | Z' ω ≤ t} + ρ₂ := by
    refine (measureReal_mono (s₂ := {ω | Z' ω ≤ t} ∪ {ω | r < Z' ω - Zp' ω}) ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
    intro ω (h : Zp' ω ≤ t - r)
    by_cases hz : Z' ω ≤ t
    · exact Or.inl hz
    · exact Or.inr (show r < Z' ω - Zp' ω by linarith [not_le.1 hz])
  have a3 : P.real {ω | Zp ω ≤ t - r} ≤ P.real {ω | Z ω ≤ t} + ρ₁ := by
    refine (measureReal_mono (s₂ := {ω | Z ω ≤ t} ∪ {ω | r < Z ω - Zp ω}) ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
    intro ω (h : Zp ω ≤ t - r)
    by_cases hz : Z ω ≤ t
    · exact Or.inl hz
    · exact Or.inr (show r < Z ω - Zp ω by linarith [not_le.1 hz])
  have k1 := abs_le.1 (hκ t)
  have k2 := abs_le.1 (hκ (t - r))
  have e := hac t
  have m1 := le_max_left ρ₁ ρ₂
  have m2 := le_max_right ρ₁ ρ₂
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- `{U ≤ a} ⊆ {V ≤ a + r} ∪ {|U − V| > r}`. -/
lemma subset_le_add_union_lt_abs {α : Type*} (U V : α → ℝ) (a r : ℝ) :
    {ω | U ω ≤ a} ⊆ {ω | V ω ≤ a + r} ∪ {ω | r < |U ω - V ω|} := by
  intro ω (h : U ω ≤ a)
  by_cases hv : V ω ≤ a + r
  · exact Or.inl hv
  · right
    have hv' := not_le.1 hv
    exact lt_abs.2 (Or.inr (show r < -(U ω - V ω) by linarith))

/-- `{U ≤ a} ⊆ {V ≤ a + r} ∪ {|V − U| > r}`. -/
lemma subset_le_add_union_lt_abs' {α : Type*} (U V : α → ℝ) (a r : ℝ) :
    {ω | U ω ≤ a} ⊆ {ω | V ω ≤ a + r} ∪ {ω | r < |V ω - U ω|} := by
  simpa only [abs_sub_comm] using subset_le_add_union_lt_abs U V a r

/-- **Discretization transfer, two-sided** (the library's own). As
`abs_measureReal_le_sub_le_of_lowerApprox` without the order `Zₚ ≤ Z`: if
`P(|Z − Zₚ| > r) ≤ ρ₁`, `Q(|Z' − Zₚ'| > r) ≤ ρ₂`, the distribution functions of `Zₚ`, `Zₚ'` are
within `κ` and `Q(Zₚ' ≤ t) − Q(Zₚ' ≤ t − r) ≤ η` for all `t`, then
`|P(Z ≤ t) − Q(Z' ≤ t)| ≤ κ + 2η + ρ₁ + ρ₂`. -/
theorem abs_measureReal_le_sub_le_of_approx [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Z Zp : Ω → ℝ} {Z' Zp' : Ω' → ℝ} {r ρ₁ ρ₂ κ η : ℝ}
    (hd : P.real {ω | r < |Z ω - Zp ω|} ≤ ρ₁) (hd' : Q.real {ω | r < |Z' ω - Zp' ω|} ≤ ρ₂)
    (hκ : ∀ t, |P.real {ω | Zp ω ≤ t} - Q.real {ω | Zp' ω ≤ t}| ≤ κ)
    (hac : ∀ t, Q.real {ω | Zp' ω ≤ t} - Q.real {ω | Zp' ω ≤ t - r} ≤ η) (t : ℝ) :
    |P.real {ω | Z ω ≤ t} - Q.real {ω | Z' ω ≤ t}| ≤ κ + 2 * η + ρ₁ + ρ₂ := by
  have b1 : P.real {ω | Z ω ≤ t} ≤ P.real {ω | Zp ω ≤ t + r} + ρ₁ :=
    (measureReal_mono (μ := P) (subset_le_add_union_lt_abs Z Zp t r)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have b2 : P.real {ω | Zp ω ≤ t - r} ≤ P.real {ω | Z ω ≤ t} + ρ₁ := by
    have := (measureReal_mono (μ := P) (subset_le_add_union_lt_abs' Zp Z (t - r) r)).trans
      (measureReal_union_le _ _)
    rw [sub_add_cancel] at this
    linarith
  have b3 : Q.real {ω | Zp' ω ≤ t - r} ≤ Q.real {ω | Z' ω ≤ t} + ρ₂ := by
    have := (measureReal_mono (μ := Q) (subset_le_add_union_lt_abs' Zp' Z' (t - r) r)).trans
      (measureReal_union_le _ _)
    rw [sub_add_cancel] at this
    linarith
  have b4 : Q.real {ω | Z' ω ≤ t} ≤ Q.real {ω | Zp' ω ≤ t + r} + ρ₂ :=
    (measureReal_mono (μ := Q) (subset_le_add_union_lt_abs Z' Zp' t r)).trans
      ((measureReal_union_le _ _).trans (by linarith))
  have k1 := abs_le.1 (hκ (t + r))
  have k2 := abs_le.1 (hκ (t - r))
  have e1 := hac (t + r)
  have e2 := hac t
  rw [add_sub_cancel_right] at e1
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **Markov's inequality in the form used for the discretization error**: if `D ≥ 0` is
integrable with `∫ D ≤ φ`, then `P(D > φ/γ) ≤ γ` for every `γ > 0` (also when `φ = 0`). -/
lemma measureReal_div_lt_le [IsFiniteMeasure P] {D : Ω → ℝ} (hD0 : ∀ ω, 0 ≤ D ω)
    (hDi : Integrable D P) {φ γ : ℝ} (hφ : ∫ ω, D ω ∂P ≤ φ) (hγ : 0 < γ) :
    P.real {ω | φ / γ < D ω} ≤ γ := by
  have hI0 : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg hD0
  rcases (hI0.trans hφ).lt_or_eq with hφ0 | hφ0
  · have hu : 0 < φ / γ := div_pos hφ0 hγ
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hD0) hDi (φ / γ)
    have hsub : P.real {ω | φ / γ < D ω} ≤ P.real {ω | φ / γ ≤ D ω} :=
      measureReal_mono fun ω (h : φ / γ < D ω) => h.le
    have : φ / γ * P.real {ω | φ / γ ≤ D ω} ≤ φ / γ * γ := by
      rw [div_mul_cancel₀ _ hγ.ne']; linarith
    exact hsub.trans (le_of_mul_le_mul_left this hu)
  · -- `φ = 0`: `D = 0` almost everywhere
    have hint : ∫ ω, D ω ∂P = 0 := le_antisymm (hφ0 ▸ hφ) hI0
    have hae : D =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg (fun ω => hD0 ω) hDi).1 hint
    have hnull : P {ω | φ / γ < D ω} = 0 := by
      refine measure_mono_null (fun ω (h : φ / γ < D ω) => ?_) (ae_iff.1 hae)
      show ¬ D ω = (0 : Ω → ℝ) ω
      rw [← hφ0, zero_div] at h
      exact h.ne'
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact hγ.le

end Transfer

/-! ### Suprema over a class and their net approximations -/

section Sup

variable {T : Type*} {p : ℕ}

/-- The **shifted supremum** `sup_t (c t + g t)` (a real supremum; `0` if unbounded, but the
results below derive boundedness). [CCK16], (3)–(5), with `c = B`. -/
noncomputable def shiftedSup (c g : T → ℝ) : ℝ := ⨆ t, c t + g t

/-- The **shifted maximum over a finite net** `max_j (c (τ j) + g (τ j))`. -/
noncomputable def shiftedNetMax [NeZero p] (c g : T → ℝ) (τ : Fin p → T) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => c (τ j) + g (τ j)

lemma shiftedNetMax_le_iff [NeZero p] (c g : T → ℝ) (τ : Fin p → T) (s : ℝ) :
    shiftedNetMax c g τ ≤ s ↔ ∀ j, g (τ j) ≤ s - c (τ j) := by
  unfold shiftedNetMax
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by constructor <;> intro h <;> linarith

/-- Pointwise bound behind the net sandwich. -/
lemma add_le_shiftedNetMax_add [NeZero p] {c g : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}
    {ε d : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (hg : ∀ t, |g t - g (τ (pr t))| ≤ d) (t : T) :
    c t + g t ≤ shiftedNetMax c g τ + ε + d := by
  have h1 := (abs_le.1 (hc t)).2
  have h2 := (abs_le.1 (hg t)).2
  have h3 : c (τ (pr t)) + g (τ (pr t)) ≤ shiftedNetMax c g τ :=
    Finset.le_sup' (fun j => c (τ j) + g (τ j)) (Finset.mem_univ (pr t))
  linarith

lemma bddAbove_range_add [NeZero p] {c g : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}
    {ε d : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (hg : ∀ t, |g t - g (τ (pr t))| ≤ d) :
    BddAbove (range fun t => c t + g t) :=
  ⟨shiftedNetMax c g τ + ε + d, by
    rintro _ ⟨t, rfl⟩; exact add_le_shiftedNetMax_add hc hg t⟩

/-- **Net sandwich, lower half** (Step 1 of the proof of [CCK16], Theorem 2.1, p. 3639): under
the approximation conditions of `shiftedSup_le_shiftedNetMax` the supremum is finite and
`max_j (c + g)(τ j) ≤ sup_t (c + g) t`. -/
lemma shiftedNetMax_le_shiftedSup [NeZero p] {c g : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}
    {ε d : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (hg : ∀ t, |g t - g (τ (pr t))| ≤ d) :
    shiftedNetMax c g τ ≤ shiftedSup c g :=
  Finset.sup'_le _ _ fun j _ => le_ciSup (bddAbove_range_add hc hg) (τ j)

/-- **Net sandwich, upper half** (Step 1 of the proof of [CCK16], Theorem 2.1, p. 3639): if
`pr : T → Fin p` sends every `t` to a net point with `|c t − c (τ (pr t))| ≤ ε` and
`|g t − g (τ (pr t))| ≤ d`, then `sup_t (c + g) t ≤ max_j (c + g)(τ j) + ε + d`. -/
lemma shiftedSup_le_shiftedNetMax [NeZero p] {c g : T → ℝ} {τ : Fin p → T} {pr : T → Fin p}
    {ε d : ℝ} (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε) (hg : ∀ t, |g t - g (τ (pr t))| ≤ d) :
    shiftedSup c g ≤ shiftedNetMax c g τ + ε + d := by
  have : Nonempty T := ⟨τ 0⟩
  exact ciSup_le (add_le_shiftedNetMax_add hc hg)

end Sup

/-! ### The empirical process and its net evaluations -/

section EmpiricalProcess

variable {Ω S T : Type*} [MeasurableSpace Ω] {n p : ℕ}

/-- The **centered, scaled empirical process** `𝔾ₙ t = n^{-1/2} ∑ᵢ (f_t(ξᵢ) − E f_t(ξᵢ))` of
independent (not necessarily identically distributed) `ξ₁, …, ξₙ` ([CCK14], p. 1564, and [CCK16],
p. 3633, for i.i.d. data, where `E f_t(ξᵢ) = P f_t`). -/
noncomputable def centeredEmpProc (P : Measure Ω) (ξ : Fin n → Ω → S) (f : T → S → ℝ) (t : T)
    (ω : Ω) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ i, (f t (ξ i ω) - ∫ ω', f t (ξ i ω') ∂P)

/-- The **centered net evaluations** `Xᵢ = (f_{τ j}(ξᵢ) − E f_{τ j}(ξᵢ))_{j ≤ p}`, the vectors of
the "discretized" empirical process ([CCK14], Remark 4.1, p. 1584). -/
noncomputable def netEvalVec (P : Measure Ω) (ξ : Fin n → Ω → S) (f : T → S → ℝ)
    (τ : Fin p → T) : Fin n → Ω → Fin p → ℝ :=
  fun i ω j => f (τ j) (ξ i ω) - ∫ ω', f (τ j) (ξ i ω') ∂P

lemma normSum_netEvalVec (P : Measure Ω) (ξ : Fin n → Ω → S) (f : T → S → ℝ) (τ : Fin p → T)
    (ω : Ω) (j : Fin p) :
    normSum (netEvalVec P ξ f τ) ω j = centeredEmpProc P ξ f (τ j) ω := by
  simp [normSum, netEvalVec, centeredEmpProc, Finset.sum_apply]

lemma measurable_netEvalVec [MeasurableSpace S] {P : Measure Ω} {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {τ : Fin p → T} (hξ : ∀ i, Measurable (ξ i))
    (hf : ∀ j, Measurable (f (τ j))) (i : Fin n) : Measurable (netEvalVec P ξ f τ i) :=
  Measurable.of_eval fun j => ((hf j).comp (hξ i)).sub_const _

lemma integral_netEvalVec [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Fin n → Ω → S} {f : T → S → ℝ} {τ : Fin p → T}
    (hfi : ∀ i j, Integrable (fun ω => f (τ j) (ξ i ω)) P) (i : Fin n) (j : Fin p) :
    ∫ ω, netEvalVec P ξ f τ i ω j ∂P = 0 := by
  simp only [netEvalVec]
  rw [integral_sub (hfi i j) (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self]

end EmpiricalProcess

/-! ### The abstract approximation theorem -/

section Main

variable {Ω Ω' S T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- **Abstract Gaussian approximation of the supremum of an empirical process, Kolmogorov form**
(the library's own; cf. [CCK14], Theorem 2.1 with Remark 2.5 and Lemma 2.3, pp. 1569–1573, and
[CCK16], Theorem 2.1 with Remark 2.3, pp. 3636–3637).

Data: the empirical process `𝔾ₙ = centeredEmpProc P ξ f` of `ξ₁, …, ξₙ`, a shift `c : T → ℝ`, a
net `τ : Fin p → T` with a projection `pr : T → Fin p`, `|c t − c (τ (pr t))| ≤ ε`; a comparison
vector sum `S^Y = normSum Y` on `(Ω, P)`; a process `G : Ω' → T → ℝ` on `(Ω', Q)` whose net
marginal `(G(τ j))_j` has the law of `S^Y`. Hypotheses:
* `hκ`: the orthant probabilities of `S^X` (`X = netEvalVec P ξ f τ`, so `S^X_j = 𝔾ₙ(τ j)`)
  and `S^Y` differ by at most `κ`;
* `hac`: linear anti-concentration `P(S^Y ≤ a + u) − P(S^Y ≤ a) ≤ L u` (`u ≥ 0`);
* moduli: `|𝔾ₙ t − 𝔾ₙ (τ (pr t))| ≤ D` and `|G t − G (τ (pr t))| ≤ D'` for all `t`, `D`, `D'`
  integrable with means at most `φ` (the role of `φₙ(δ)`, [CCK14], (3)).
Then for every `γ > 0` and `s`, with `Z = sup_t (c t + 𝔾ₙ t)` and `Z̃ = sup_t (c t + G t)`,
`|P(Z ≤ s) − Q(Z̃ ≤ s)| ≤ κ + L (ε + φ/γ) + γ`.
The discretization terms `D`, `D'`, `φ` are hypotheses; [CCK14]'s entropy bounds for them are
not derived, so this is neither [CCK14], Theorem 2.1, nor a coupling.
The suprema are finite (from the moduli); no measurability of `Z` or of `D` beyond integrability
is assumed; `G` need not be Gaussian or tight. -/
theorem abs_shiftedSup_sub_le_of_orthant [NeZero p] {ξ : Fin n → Ω → S} {f : T → S → ℝ}
    {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    {Y : Fin n → Ω → Fin p → ℝ} (hYm : Measurable (normSum Y))
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {κ : ℝ} (hκ : ∀ a : Fin p → ℝ,
      |P.real {ω | ∀ j, normSum (netEvalVec P ξ f τ) ω j ≤ a j}
        - P.real {ω | ∀ j, normSum Y ω j ≤ a j}| ≤ κ)
    {L : ℝ} (hac : ∀ (a : Fin p → ℝ) (u : ℝ), 0 ≤ u →
      P.real {ω | ∀ j, normSum Y ω j ≤ a j + u} - P.real {ω | ∀ j, normSum Y ω j ≤ a j}
        ≤ L * u)
    {D : Ω → ℝ} (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    (hDi : Integrable D P)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω') (hD'i : Integrable D' Q)
    {φ : ℝ} (hφ : ∫ ω, D ω ∂P ≤ φ) (hφ' : ∫ ω', D' ω' ∂Q ≤ φ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    |P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ≤ s}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s}| ≤ κ + L * (ε + φ / γ) + γ := by
  set 𝔾 : Ω → T → ℝ := fun ω t => centeredEmpProc P ξ f t ω with h𝔾
  set X := netEvalVec P ξ f τ with hX
  set V : Ω' → Fin p → ℝ := fun ω' j => G ω' (τ j) with hV
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => (abs_nonneg _).trans (hD ω (τ 0))
  have hD'0 : ∀ ω', 0 ≤ D' ω' := fun ω' => (abs_nonneg _).trans (hD' ω' (τ 0))
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc (τ 0))
  have hφ0 : 0 ≤ φ := (integral_nonneg hD0).trans hφ
  set r := ε + φ / γ with hr
  have hr0 : 0 ≤ r := add_nonneg hε (div_nonneg hφ0 hγ.le)
  -- orthant events
  have evP : ∀ t, {ω | shiftedNetMax c (𝔾 ω) τ ≤ t}
      = {ω | ∀ j, normSum X ω j ≤ t - c (τ j)} := fun t => by
    ext ω
    simp only [mem_ofPred_eq, shiftedNetMax_le_iff, hX, normSum_netEvalVec, h𝔾]
  have evQ : ∀ t, {ω' | shiftedNetMax c (G ω') τ ≤ t}
      = V ⁻¹' {x | ∀ j, x j ≤ t - c (τ j)} := fun t => by
    ext ω'
    simp only [mem_ofPred_eq, mem_preimage, shiftedNetMax_le_iff, hV]
  have lawQ : ∀ a : Fin p → ℝ, Q.real (V ⁻¹' {x | ∀ j, x j ≤ a j})
      = P.real {ω | ∀ j, normSum Y ω j ≤ a j} := fun a => by
    have hms : MeasurableSet {x : Fin p → ℝ | ∀ j, x j ≤ a j} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) measurable_const
    rw [← map_measureReal_apply_of_aemeasurable hGm hms, hGlaw,
      map_measureReal_apply_of_aemeasurable hYm.aemeasurable hms]
    rfl
  refine abs_measureReal_le_sub_le_of_lowerApprox (r := r) (ρ₁ := γ) (ρ₂ := γ)
    (Zp := fun ω => shiftedNetMax c (𝔾 ω) τ) (Zp' := fun ω' => shiftedNetMax c (G ω') τ)
    (fun ω => shiftedNetMax_le_shiftedSup hc (hD ω))
    (fun ω' => shiftedNetMax_le_shiftedSup hc (hD' ω')) ?_ ?_ ?_ ?_ s |>.trans
    (by rw [max_self])
  · refine le_trans (measureReal_mono ?_) (measureReal_div_lt_le hD0 hDi hφ hγ)
    intro ω h
    simp only [Set.mem_ofPred_eq] at h
    show φ / γ < D ω
    have := shiftedSup_le_shiftedNetMax hc (hD ω)
    linarith
  · refine le_trans (measureReal_mono ?_) (measureReal_div_lt_le hD'0 hD'i hφ' hγ)
    intro ω' h
    simp only [Set.mem_ofPred_eq] at h
    show φ / γ < D' ω'
    have := shiftedSup_le_shiftedNetMax hc (hD' ω')
    linarith
  · intro t
    have := hκ fun j => t - c (τ j)
    rwa [evP, evQ, lawQ]
  · intro t
    rw [evQ, evQ, lawQ, lawQ]
    have := hac (fun j => t - r - c (τ j)) r hr0
    have e : ∀ j, t - r - c (τ j) + r = t - c (τ j) := fun j => by ring
    simp only [e] at this
    exact this

/-- **Gaussian approximation of the supremum of an empirical process under (E.1), Kolmogorov
form** (cf. [CCK14], Theorem 2.1 with Remark 2.5 and Lemma 2.3, pp. 1569–1573; [CCK16],
Theorem 2.1 with Remark 2.3, pp. 3636–3637; the CLT term from [CCK17], Proposition 2.1, p. 2314).

`ξ₁, …, ξₙ` and the comparison vectors `Y`, `W` live on `(Ω, P)`, with all `3n` vectors
`Xᵢ = netEvalVec P ξ f τ i`, `Yᵢ`, `Wᵢ` independent, `Yᵢ` centered Gaussian with the covariance of
`Xᵢ`, `Wᵢ =ᵈ Yᵢ` ([CCK17]'s setting). The net evaluations satisfy (M.1) with `b`, (M.2)
(`k = 1`) and (E.1) with `B`, and `log p ≥ 1`. `G : Ω' → T → ℝ` is any process whose net
marginal has the law of `S^Y = n^{-1/2} ∑ᵢ Yᵢ`, the centered Gaussian law with covariance
`n⁻¹ ∑ᵢ Cov Xᵢ` (for i.i.d. data, the law of `(G_P f_{τ j})_j` in [CCK14]). With moduli `D`,
`D'` and `φ` as in `abs_shiftedSup_sub_le_of_orthant`, for every `γ > 0` and `s`,
`|P(sup_t (c + 𝔾ₙ) ≤ s) − Q(sup_t (c + G) ≤ s)|
  ≤ C₁(b) (B² log⁷(pn)/n)^{1/6} + (√2 + 2)/√b · √(log p) · (ε + φ/γ) + γ`,
`C₁ = rectCLTConstExp b`. The anti-concentration is Nazarov's inequality on the net.
The discretization terms `D`, `D'`, `φ` are hypotheses; [CCK14]'s entropy bounds for them are
not derived, so this is neither [CCK14], Theorem 2.1, nor a coupling. -/
theorem abs_shiftedSup_sub_le_expMoment [MeasurableSpace S] [NeZero p] {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hξ : ∀ i, Measurable (ξ i)) (hf : ∀ j, Measurable (f (τ j)))
    (hfi : ∀ i j, Integrable (fun ω => f (τ j) (ξ i ω)) P)
    {Y W : Fin n → Ω → Fin p → ℝ} (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![netEvalVec P ξ f τ, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P
      = ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P)
    {b : ℝ} (hb : 0 < b)
    (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, netEvalVec P ξ f τ i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |netEvalVec P ξ f τ i ω j| ^ 3 ∂P ≤ B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|netEvalVec P ξ f τ i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|netEvalVec P ξ f τ i ω j| / B) ∂P ≤ 2)
    (hp : 1 ≤ Real.log p)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ} (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    (hDi : Integrable D P)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω') (hD'i : Integrable D' Q)
    {φ : ℝ} (hφ : ∫ ω, D ω ∂P ≤ φ) (hφ' : ∫ ω', D' ω' ∂Q ≤ φ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    |P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ≤ s}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s}|
      ≤ rectCLTConstExp b * (B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (√2 + 2) / √b * √(Real.log p) * (ε + φ / γ) + γ := by
  have hX := measurable_netEvalVec (P := P) hξ hf
  have hX1 := integral_netEvalVec hfi
  obtain ⟨hGY, hvarY⟩ := hasGaussianLaw_normSum_and_variance hind hG hY1 hYY
  refine abs_shiftedSup_sub_le_of_orthant hc (measurable_normSum hY) hGm hGlaw (fun a => ?_)
    (fun a u hu => ?_) hD hDi hD' hD'i hφ hφ' hγ s
  · have h := abs_rect_sub_le_extRect_of_expMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB
      hM2 hE1i hE1 hp (fun _ => ⊥) (fun j => (a j : EReal))
    have e : ∀ U : Ω → Fin p → ℝ,
        U ⁻¹' extRect (fun _ => ⊥) (fun j => (a j : EReal)) = {ω | ∀ j, U ω j ≤ a j} :=
      fun U => by ext ω; simp [extRect]
    rwa [e, e] at h
  · exact hac_of_hasGaussianLaw hGY hb (fun j => by rw [hvarY]; exact hM1 j) hp a hu

/-- **Gaussian approximation of the supremum of an empirical process under (E.2), Kolmogorov
form.** As `abs_shiftedSup_sub_le_expMoment` with (E.2) (`E (‖Xᵢ‖/B)^q ≤ 2`, `q ≥ 3`) in place of
(E.1); the CLT term is [CCK17], Proposition 2.1 (E.2):
`|P(sup_t (c + 𝔾ₙ) ≤ s) − Q(sup_t (c + G) ≤ s)|
  ≤ C₂(b, q) ((B² log⁷(pn)/n)^{1/6} + (B² log³(pn)/n^{1-2/q})^{1/3})
    + (√2 + 2)/√b · √(log p) · (ε + φ/γ) + γ`. Here `‖Xᵢ‖ = maxⱼ |f_{τ j}(ξᵢ) − E f_{τ j}(ξᵢ)|`,
which is at most `F(ξᵢ) + E F(ξᵢ)` for an envelope `F` of the net.
The discretization terms `D`, `D'`, `φ` are hypotheses; [CCK14]'s entropy bounds for them are
not derived, so this is neither [CCK14], Theorem 2.1, nor a coupling. -/
theorem abs_shiftedSup_sub_le_maxMoment [MeasurableSpace S] [NeZero p] {ξ : Fin n → Ω → S}
    {f : T → S → ℝ} {c : T → ℝ} {τ : Fin p → T} {pr : T → Fin p} {ε : ℝ}
    (hc : ∀ t, |c t - c (τ (pr t))| ≤ ε)
    (hξ : ∀ i, Measurable (ξ i)) (hf : ∀ j, Measurable (f (τ j)))
    (hfi : ∀ i j, Integrable (fun ω => f (τ j) (ξ i ω)) P)
    {Y W : Fin n → Ω → Fin p → ℝ} (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![netEvalVec P ξ f τ, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P
      = ∫ ω, netEvalVec P ξ f τ i ω j * netEvalVec P ξ f τ i ω k ∂P)
    {b : ℝ} (hb : 0 < b)
    (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, netEvalVec P ξ f τ i ω j ^ 2 ∂P)
    {B : ℝ} (hB : 0 < B)
    (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |netEvalVec P ξ f τ i ω j| ^ 3 ∂P ≤ B)
    {q : ℝ} (hq : 3 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖netEvalVec P ξ f τ i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖netEvalVec P ξ f τ i ω‖ / B) ^ q ∂P ≤ 2)
    (hp : 1 ≤ Real.log p)
    {G : Ω' → T → ℝ} (hGm : AEMeasurable (fun ω' j => G ω' (τ j)) Q)
    (hGlaw : Q.map (fun ω' j => G ω' (τ j)) = P.map (normSum Y))
    {D : Ω → ℝ} (hD : ∀ ω t, |centeredEmpProc P ξ f t ω - centeredEmpProc P ξ f (τ (pr t)) ω| ≤ D ω)
    (hDi : Integrable D P)
    {D' : Ω' → ℝ} (hD' : ∀ ω' t, |G ω' t - G ω' (τ (pr t))| ≤ D' ω') (hD'i : Integrable D' Q)
    {φ : ℝ} (hφ : ∫ ω, D ω ∂P ≤ φ) (hφ' : ∫ ω', D' ω' ∂Q ≤ φ) {γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    |P.real {ω | shiftedSup c (fun t => centeredEmpProc P ξ f t ω) ≤ s}
      - Q.real {ω' | shiftedSup c (G ω') ≤ s}|
      ≤ rectCLTConstPoly b q * ((B ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + (B ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / q)) ^ (1 / 3 : ℝ))
        + (√2 + 2) / √b * √(Real.log p) * (ε + φ / γ) + γ := by
  have hX := measurable_netEvalVec (P := P) hξ hf
  have hX1 := integral_netEvalVec hfi
  obtain ⟨hGY, hvarY⟩ := hasGaussianLaw_normSum_and_variance hind hG hY1 hYY
  refine abs_shiftedSup_sub_le_of_orthant hc (measurable_normSum hY) hGm hGlaw (fun a => ?_)
    (fun a u hu => ?_) hD hDi hD' hD'i hφ hφ' hγ s
  · have h := abs_rect_sub_le_extRect_of_polyMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hB
      hM2 hq hE2i hE2 hp (fun _ => ⊥) (fun j => (a j : EReal))
    have e : ∀ U : Ω → Fin p → ℝ,
        U ⁻¹' extRect (fun _ => ⊥) (fun j => (a j : EReal)) = {ω | ∀ j, U ω j ≤ a j} :=
      fun U => by ext ω; simp [extRect]
    rwa [e, e] at h
  · exact hac_of_hasGaussianLaw hGY hb (fun j => by rw [hvarY]; exact hM1 j) hp a hu

end Main

/-! ### Non-vacuity -/

section Example

/-- In the Rademacher/Gaussian witness, the coordinates of the data are integrable and the
centered net evaluations of the coordinate projections are the data themselves. -/
lemma radGaussCopy_netEval (n p : ℕ) (hn : 0 < n) :
    (∀ i j, Integrable (fun ω => radGaussCopyVec n p 0 i ω j) (radGaussCopyMeasure n p)) ∧
    netEvalVec (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
      (fun (t : Fin p) (x : Fin p → ℝ) => x t) id = radGaussCopyVec n p 0 := by
  obtain ⟨hX, -, -, -, -, -, -, hX1, -⟩ := radGaussCopy_hypotheses n p hn
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  refine ⟨fun i j => Integrable.of_bound (by have := hX i; fun_prop) 1 ?_, ?_⟩
  · filter_upwards [hb i] with ω hω
    exact (norm_le_pi_norm (radGaussCopyVec n p 0 i ω) j).trans hω
  · funext i ω j
    simp only [netEvalVec, id]
    rw [hX1 i j, sub_zero]

/-- **Non-vacuity of `abs_shiftedSup_sub_le_expMoment`.** Rademacher data `ξᵢ ∈ {±1}ᵖ` against
standard Gaussian `Yᵢ`, `Wᵢ` (all `3n` vectors independent), the class of coordinate projections
`f_t(x) = x_t`, `t ∈ T = Fin p`, no shift, and the net equal to the whole class (`ε = 0`,
`D = D' = 0`, `φ = 0`); the process `G` is `S^Y` itself. Every hypothesis of
`abs_shiftedSup_sub_le_expMoment` holds (with `b = 1`, `B = 2`), and letting `γ → 0`,
`|P(maxⱼ S^X_j ≤ s) − P(maxⱼ S^Y_j ≤ s)| ≤ C₁(1) (4 log⁷(pn)/n)^{1/6}` for every `s`, which is
`< 1` once `log⁷(pn)/n` is small. The discretization terms vanish here; for an infinite class
they are the hypotheses `hD`, `hD'`. -/
theorem radGaussCopy_shiftedSup_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (s : ℝ) :
    |(radGaussCopyMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
          (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ≤ s}
      - (radGaussCopyMeasure n p).real
        {ω | shiftedSup (0 : Fin p → ℝ) (fun t => normSum (radGaussCopyVec n p 1) ω t) ≤ s}|
      ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  set Y := radGaussCopyVec n p 1
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  have hb : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hcoord : ∀ i j, ∀ᵐ ω ∂P, |X i ω j| ≤ 1 := fun i j => by
    filter_upwards [hb i] with ω hω
    have := norm_le_pi_norm (X i ω) j
    rw [Real.norm_eq_abs] at this
    linarith
  obtain ⟨hfi, hXeq⟩ := radGaussCopy_netEval n p hn
  have hbd : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hcoord i j] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hbd i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  have key : ∀ γ : ℝ, 0 < γ → |P.real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc P X (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ≤ s}
      - P.real {ω | shiftedSup (0 : Fin p → ℝ) (fun t => normSum Y ω t) ≤ s}|
      ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) + γ := by
    intro γ hγ
    have h := abs_shiftedSup_sub_le_expMoment (P := P) (Q := P) (ξ := X)
      (f := fun (t : Fin p) (x : Fin p → ℝ) => x t) (c := 0) (τ := id) (pr := id) (ε := 0)
      (fun t => by simp) hX (fun j => measurable_pi_apply j) hfi hY hW
      (by rw [hXeq]; exact hind) hG hlawW hY1 (by rw [hXeq]; exact hYY) one_pos
      (by rw [hXeq]; exact hM1) (B := 2) (by norm_num)
      (by rw [hXeq]; exact fun j => (hL j).trans (by norm_num))
      (by rw [hXeq]; exact hE1i) (by rw [hXeq]; exact hE1) hp
      (G := fun ω t => normSum Y ω t) (measurable_normSum hY).aemeasurable rfl
      (D := 0) (fun ω t => by simp) (integrable_zero _ _ _)
      (D' := 0) (fun ω t => by simp) (integrable_zero _ _ _)
      (φ := 0) (by simp) (by simp) hγ s
    simpa using h
  refine le_of_forall_pos_lt_add fun γ hγ => ?_
  exact (key (γ / 2) (by positivity)).trans_lt (by linarith)

/-- **Non-vacuity of `abs_shiftedSup_sub_le_maxMoment`.** The witness of
`radGaussCopy_shiftedSup_expMoment` with (E.2) in place of (E.1) (`B = 2`, `q = 3`;
`‖Xᵢ‖ ≤ 1` a.s.): letting `γ → 0`,
`|P(maxⱼ S^X_j ≤ s) − P(maxⱼ S^Y_j ≤ s)|
  ≤ C₂(1, 3) ((4 log⁷(pn)/n)^{1/6} + (4 log³(pn)/n^{1/3})^{1/3})` for every `s`. -/
theorem radGaussCopy_shiftedSup_maxMoment (n p : ℕ) [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    (s : ℝ) :
    |(radGaussCopyMeasure n p).real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
          (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ≤ s}
      - (radGaussCopyMeasure n p).real
        {ω | shiftedSup (0 : Fin p → ℝ) (fun t => normSum (radGaussCopyVec n p 1) ω t) ≤ s}|
      ≤ rectCLTConstPoly 1 3 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  set Y := radGaussCopyVec n p 1
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hfi, hXeq⟩ := radGaussCopy_netEval n p hn
  have hb : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂P, ‖(‖X i ω‖ / 2) ^ (3 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖X i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  have hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / 2) ^ (3 : ℝ)) P := fun i =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i)
  have hE2 : ∀ i, ∫ ω, (‖X i ω‖ / 2) ^ (3 : ℝ) ∂P ≤ 2 := fun i => by
    have h := norm_integral_le_of_norm_le_const (hbd i)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))
  have key : ∀ γ : ℝ, 0 < γ → |P.real {ω | shiftedSup (0 : Fin p → ℝ)
        (fun t => centeredEmpProc P X (fun (t : Fin p) (x : Fin p → ℝ) => x t) t ω) ≤ s}
      - P.real {ω | shiftedSup (0 : Fin p → ℝ) (fun t => normSum Y ω t) ≤ s}|
      ≤ rectCLTConstPoly 1 3 * ((2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (2 ^ 2 * Real.log (p * n) ^ 3 / (n : ℝ) ^ (1 - 2 / (3 : ℝ))) ^ (1 / 3 : ℝ)) + γ := by
    intro γ hγ
    have h := abs_shiftedSup_sub_le_maxMoment (P := P) (Q := P) (ξ := X)
      (f := fun (t : Fin p) (x : Fin p → ℝ) => x t) (c := 0) (τ := id) (pr := id) (ε := 0)
      (fun t => by simp) hX (fun j => measurable_pi_apply j) hfi hY hW
      (by rw [hXeq]; exact hind) hG hlawW hY1 (by rw [hXeq]; exact hYY) one_pos
      (by rw [hXeq]; exact hM1) (B := 2) (by norm_num)
      (by rw [hXeq]; exact fun j => (hL j).trans (by norm_num)) (le_refl (3 : ℝ))
      (by rw [hXeq]; exact hE2i) (by rw [hXeq]; exact hE2) hp
      (G := fun ω t => normSum Y ω t) (measurable_normSum hY).aemeasurable rfl
      (D := 0) (fun ω t => by simp) (integrable_zero _ _ _)
      (D' := 0) (fun ω t => by simp) (integrable_zero _ _ _)
      (φ := 0) (by simp) (by simp) hγ s
    simpa using h
  refine le_of_forall_pos_lt_add fun γ hγ => ?_
  exact (key (γ / 2) (by positivity)).trans_lt (by linarith)

/-- **Non-vacuity of the discretization path** (`ε > 0`, non-identity projection). In the
witness of `radGaussCopy_shiftedSup_expMoment`, index the coordinate projections twice,
`T = Fin p × Bool`, `f_{(j, β)}(x) = x_j`, with shift `c (j, true) = 0`, `c (j, false) = ε`
(`ε ≥ 0`), net `τ j = (j, true)` and projection `pr (j, β) = j`. Then `|c t − c (τ (pr t))| ≤ ε`
with equality off the net, the moduli vanish, and `abs_shiftedSup_sub_le_expMoment` gives, after
`γ → 0`, `|P(Z ≤ s) − P(Z̃ ≤ s)| ≤ C₁(1) (4 log⁷(pn)/n)^{1/6} + (√2 + 2) √(log p) ε`, where
`Z = max_{(j, β)} (c (j, β) + S^X_j)` and `Z̃` is the same with `S^Y`. -/
theorem radGaussCopy_shiftedSup_shift (n p : ℕ) [NeZero p] (hn : 0 < n) (hp : 1 ≤ Real.log p)
    {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    |(radGaussCopyMeasure n p).real {ω | shiftedSup (fun t : Fin p × Bool => if t.2 then 0 else ε)
        (fun t => centeredEmpProc (radGaussCopyMeasure n p) (radGaussCopyVec n p 0)
          (fun (t : Fin p × Bool) (x : Fin p → ℝ) => x t.1) t ω) ≤ s}
      - (radGaussCopyMeasure n p).real
        {ω | shiftedSup (fun t : Fin p × Bool => if t.2 then 0 else ε)
          (fun t => normSum (radGaussCopyVec n p 1) ω t.1) ≤ s}|
      ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (√2 + 2) / √1 * √(Real.log p) * ε := by
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  set Y := radGaussCopyVec n p 1
  set c : Fin p × Bool → ℝ := fun t => if t.2 then 0 else ε
  set f : Fin p × Bool → (Fin p → ℝ) → ℝ := fun t x => x t.1
  set τ : Fin p → Fin p × Bool := fun j => (j, true)
  obtain ⟨hX, hY, hW, hind, hG, hlawW, -, hX1, hY1, hYY, hM1, hL⟩ :=
    radGaussCopy_hypotheses n p hn
  obtain ⟨hfi, -⟩ := radGaussCopy_netEval n p hn
  have hXeq : netEvalVec P X f τ = X := by
    funext i ω j
    simp only [netEvalVec, f, τ]
    rw [hX1 i j, sub_zero]
  have hb : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hb i] with ω hω
    have := norm_le_pi_norm (X i ω) j
    rw [Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hbd i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  have hc : ∀ t, |c t - c (τ (Prod.fst t))| ≤ ε := fun t => by
    rcases t with ⟨j, _ | _⟩ <;> simp [c, τ, abs_of_nonneg hε, hε]
  have hcen : ∀ ω (t : Fin p × Bool), centeredEmpProc P X f t ω
      = centeredEmpProc P X f (τ (Prod.fst t)) ω := fun ω t => rfl
  have key : ∀ γ : ℝ, 0 < γ → |P.real {ω | shiftedSup c
        (fun t => centeredEmpProc P X f t ω) ≤ s}
      - P.real {ω | shiftedSup c (fun t => normSum Y ω t.1) ≤ s}|
      ≤ rectCLTConstExp 1 * (2 ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
        + (√2 + 2) / √1 * √(Real.log p) * ε + (√2 + 2) / √1 * √(Real.log p) * 0 / γ + γ := by
    intro γ hγ
    have h := abs_shiftedSup_sub_le_expMoment (P := P) (Q := P) (ξ := X) (f := f) (c := c)
      (τ := τ) (pr := Prod.fst) hc hX (fun j => measurable_pi_apply j) hfi hY hW
      (by rw [hXeq]; exact hind) hG hlawW hY1 (by rw [hXeq]; exact hYY) one_pos
      (by rw [hXeq]; exact hM1) (B := 2) (by norm_num)
      (by rw [hXeq]; exact fun j => (hL j).trans (by norm_num))
      (by rw [hXeq]; exact hE1i) (by rw [hXeq]; exact hE1) hp
      (G := fun ω t => normSum Y ω t.1) (measurable_normSum hY).aemeasurable rfl
      (D := 0) (fun ω t => by rw [hcen]; simp) (integrable_zero _ _ _)
      (D' := 0) (fun ω t => by simp [τ]) (integrable_zero _ _ _)
      (φ := 0) (by simp) (by simp) hγ s
    simpa [mul_add] using h
  refine le_of_forall_pos_lt_add fun γ hγ => ?_
  have := key (γ / 2) (by positivity)
  simp only [mul_zero, zero_div, add_zero] at this
  exact this.trans_lt (by linarith)

end Example

end SupremumGaussianApprox
end EmpiricalProcess
