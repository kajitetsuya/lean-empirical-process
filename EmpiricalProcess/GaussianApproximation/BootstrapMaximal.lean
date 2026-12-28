/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.GaussianApproximation.Bootstrap

/-!
# Maximal inequalities for the bootstrap in high dimensions ([CCK17], §4, Appendix E)

Continuation of `EmpiricalProcess.GaussianApproximation.Bootstrap`. Source:

* [CCK17] V. Chernozhukov, D. Chetverikov and K. Kato (2017), Central limit theorems and bootstrap
  in high dimensions, *Ann. Probab.* 45(4), 2309–2352.

Cited by [CCK17] for Lemmas E.1–E.2 (not used here): [CCK15] Chernozhukov, Chetverikov and Kato
(2015), *Probab. Theory Related Fields* 162, 47–70 (Lemma 8 = Lemma E.1); R. Adamczak (2008),
*Electron. J. Probab.* 13, 1000–1034 (Theorem 4 = Lemma E.2(i)); R. Adamczak (2010),
*J. Theoret. Probab.* 23, 85–108 (Theorem 2 = Lemma E.2(ii)).

Locators checked against a local copy of [CCK17]: (M.1), (M.2) (`k = 1, 2`), (E.1), (E.2),
p. 2314; `ρ^{MB}_n`, `Σ̂`, `Σ`, p. 2318; Remark 4.1 (`Δ_{n,r}`), `D_n^{(1)}(α)`,
`D_{n,q}^{(2)}(α)`, p. 2319; Corollary 4.2, p. 2320; Theorem 4.2 and Proposition 4.3 (with
`log(1/α) ≤ K log(pn)` and `D_n^{(1)}` of (9)), pp. 2321–2322; Lemmas E.1–E.5, pp. 2339–2340
(E.1: `E Z ≤ K(σ √log p + √(E M²) log p)`, Lemma 8 of [CCK15]; E.2: Adamczak-type
`P(Z ≥ (1 + η) E Z + t) ≤ e^{−t²/(3σ²)} + 3 e^{−(t/(K‖M‖_{ψ_β}))^β}` and the Fuk–Nagaev-type
`… + K' E[M^s]/t^s`; E.3–E.4: their analogues for nonnegative summands; E.5: a Bousquet-type
bound for bounded nonnegative summands); proof of Lemma E.4, pp. 2340–2341; proof of
Proposition 4.1, (40), cases (E.1) and (E.2), pp. 2343–2344; proof of Proposition 4.3, (41),
pp. 2347–2349.

## Main results

1. **Truncated maximal inequality** (`measure_exists_trunc_dev_le`): for independent `Xᵢ`, a
   finite family `φ_j`, a truncation set `S` with `|φ_j| ≤ K` on `S` and an envelope `H` off
   `S`, `P(∃ j, |n⁻¹ ∑ᵢ (φ_j(Xᵢ) − Eφ_j(Xᵢ))| > t + u + β, n⁻¹ ∑ᵢ H(Xᵢ) 1{Xᵢ ∉ S} ≤ u)
   ≤ |J| · 2 e^{−nt²/(2(v + Kt))}` (Bernstein on the truncated part plus a union bound).
   Specialized to `Δ̂ = max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ Δ^{(1)} + (Δ^{(2)})²` with `S = {‖x‖ ≤ s}`
   (`measure_empCov_dev_trunc_le`), the only remaining random term is the exceedance sum
   `W_s = ∑ᵢ ‖Xᵢ‖ 1{‖Xᵢ‖ > s}` (`exceedSum`).
2. **The exceedance sum**: under (E.1), a Chernoff bound
   `P(W_s ≥ T) ≤ e^{−T/(2B)} (1 + 2p e^{−s/(2B)})ⁿ` (`measureReal_le_exceedSum_le_chernoff`);
   under (E.2),
   `P(W_s > r) ≤ (2n(B/s)^q)² + 2n(B/r)^q` (`measure_lt_exceedSum_le_of_rpow`, by pairwise
   independence). Truncation biases: `truncBias_le_of_exp`, `truncBias_le_of_rpow`.
3. **High-probability bounds on `Δ̂`** (`one_sub_le_measureReal_empCov_dev_of_expMoment`,
   `one_sub_le_measureReal_empCov_dev_of_polyMoment`): `P(Δ̂ ≤ Δₙ(α)) ≥ 1 − α` with the explicit
   levels `covDevLevelExp n p B α` under (E.1) + (M.2, `k = 2`) and `covDevLevelPoly n p B q α`
   under (E.2) + (M.2, `k = 2`). No moment or tail condition on the products `XᵢⱼXᵢₖ` is assumed.
   Combined with Proposition 2.1 (E.1), `multiplierBootstrap_rect_prod_of_expMoment` is the version
   of `HighDimBootstrap.multiplierBootstrap_rect_prod_of_expMoment` with its Bernstein condition on
   the products replaced by the `k = 2` part of (M.2).
   Under (40), `covDevLevelExp ≤ 3600 (B² log(pn) log²(1/α)/n)^{1/2}` (`covDevLevelExp_le`).
4. **[CCK17], Corollary 4.2** for hyperrectangles: explicit forms
   (`multiplierBootstrap_rect_gaussian_le_of_expMoment`,
   `multiplierBootstrap_rect_gaussian_le_of_polyMoment`) and the paper's forms: for `α ∈ (0, e⁻¹)`,
   with probability at least `1 − α`, `ρ^{MB}_n(A^{re}) ≤ C(b) D_n^{(1)}(α)` under (E.1)
   (`multiplierBootstrap_rect_of_expMoment`) and
   `ρ^{MB}_n(A^{re}) ≤ C(b, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))` under (E.2)
   (`multiplierBootstrap_rect_of_polyMoment`, any `q > 0`), `C = multBootConstExp b`,
   `multBootConstPoly b q`.
5. **Toward Proposition 4.3** (`empBootstrap_rect_gaussian_le_of_expMoment`): on the event of item 3
   (probability `≥ 1 − α`), if `Δₙ^{E1}(α) ≤ b/2`, then `Σ̂ⱼⱼ ≥ b/2` and the empirical bootstrap
   error is bounded by Theorem 4.2 (`abs_empBootstrap_sub_gaussian_le`, with `b/2` and any
   `L ≥ L̂ₙ`) plus the multiplier error. Proposition 4.3 in the paper's form is in
   `EmpiricalProcess.GaussianApproximation.BootstrapEmpirical` (`empBootstrap_rect_of_expMoment`,
   `empBootstrap_rect_of_polyMoment`).
6. **Non-vacuity** (`radGaussCopy_multiplierBootstrap_of_expMoment`,
   `radGaussCopy_multiplierBootstrap_of_polyMoment`): Rademacher data (`Σ = B = I`, `b = 1`,
   `Bₙ = 2`, `q = 4`) satisfy every hypothesis of item 4, for all `n ≥ 1`, `log p ≥ 1`,
   `α ∈ (0, e⁻¹)`.

## Deviations and conventions (the library's own)

* **Lemmas E.1–E.2 are not formalized; they are replaced, not assumed.** [CCK17] bound
  `E Δ^{(1)}_{n,r}` by Lemma E.1 (symmetrization) and its deviation by Lemma E.2 (Adamczak's
  inequality with `β = 1/2` under (E.1); a Fuk–Nagaev-type inequality with `s = q/2` under
  (E.2)). Here no expectation bound is used: the summands are truncated at `‖Xᵢ‖ ≤ s`, the
  bounded part is handled by Bernstein's inequality (van der Vaart and Wellner, Lemma 2.2.10,
  proved in `EmpiricalProcess.Maximal.Bernstein`) and a union bound over the `p² + p` entries,
  and the exceedance sum `W_s` by a Chernoff bound (E.1) or by pairwise independence and Markov's
  inequality (E.2). With `s = 2B log(2pn)` (E.1) or `s = B(4n/√α)^{1/q}` (E.2) this gives the same
  rates as [CCK17]: the level is `≲ (B² log(pn) log²(1/α)/n)^{1/2}` under (40) for (E.1), and
  `≲ (B² log(pn) log²(1/α)/n)^{1/2} + B² log(pn)/(α^{2/q} n^{1-2/q})` for (E.2). No literature
  result enters as a hypothesis.
* **Hypotheses.** Only the `k = 2` part of (M.2) is used for Corollary 4.2 (`k = 1` is not
  needed). Under (E.2) it is stated as a bound on lower integrals,
  `n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ Bₙ²`, so no integrability of `Xᵢⱼ⁴` is assumed (the paper's (M.2)
  presupposes it); under (E.1) it is stated with Bochner integrals, the integrability of `Xᵢⱼ⁴`
  being derived from (E.1). The explicit-level results under (E.2) need `q ≥ 2` (the proof of
  Proposition 4.1, case (E.2), applies Lemma E.2(ii) with `s = q/2 ≥ 1`); the paper-form
  `multiplierBootstrap_rect_of_polyMoment` covers [CCK17]'s full range `q > 0`, the case `q < 2`
  being trivial (`D_{n,q}^{(2)}(α) ≥ 1` when `Bₙ ≥ 1`, `log(pn) ≥ 1`, `α ≤ 1`, `n ≥ 1`).
  The paper-form corollaries assume `Bₙ ≥ 1` (as [CCK17], p. 2314) and `log p ≥ 1`, i.e.
  `p ≥ 3` (as [CCK17], p. 2312, which also assumes `n ≥ 4`; here `n ≥ 1` suffices). The explicit
  forms need only `Bₙ > 0`, `log(2p) ≥ 1` and `0 < α ≤ 1`. As in [CCK17], `α < e⁻¹` and (40)
  reduce the claim to the case `Bₙ² log⁵(pn) log²(1/α) ≤ n` (otherwise `D_n^{(1)}(α) ≥ 1` and
  the bound is trivial).
* **Constants** (`covDevLevelExp`, `covDevLevelPoly`, `truncLevelPoly`, `envLevelPoly`, `3600`,
  `multBootConstExp b = max(1, c (172800/b)^{1/3})`, `multBootConstPoly b q = max(1,
  c (19200(5 + q)/b)^{1/3})` with `c = stepC₂/2 + stepC₁ + 2`) are the library's own; [CCK17]
  assert constants depending only on `b` (and `q`).
* **Statements** are as in `GaussianApproximation.Bootstrap`: closed rectangles with finite
  endpoints, the measurable event `{Δ̂ ≤ Δₙ(α)}` in place of the intersection over rectangles, `P_e`
  the law of the multipliers with the data fixed, and `B` any matrix with `BBᵀ = Σ` (so
  `Bη =ᵈ S^Y`). For endpoints in `[−∞, ∞]` (on the same event `G`) see
  `EmpiricalProcess.GaussianApproximation.RectExtended`
  (`multiplierBootstrap_rect_extRect_of_expMoment`,
  `multiplierBootstrap_rect_extRect_of_polyMoment`).

## Not formalized

* Lemmas E.1–E.5 themselves (the expectation bound of Lemma 8 of [CCK15], Adamczak's and the
  Fuk–Nagaev-type deviation inequalities, Lemma E.5); they are not needed for Corollary 4.2.
* **Proposition 4.3 in the paper's form.** Continued in
  `EmpiricalProcess.GaussianApproximation.BootstrapEmpirical` (`empBootstrap_rect_of_expMoment`,
  `empBootstrap_rect_of_polyMoment`).
* Proposition 4.1 for simple convex sets: the explicit form for polytope sandwiches with sparse
  facets is in `EmpiricalProcess.GaussianApproximation.CLTConvex`
  (`multiplierBootstrap_polySet_of_expMoment`, `multiplierBootstrap_polySet_of_polyMoment`), and the
  paper form in `EmpiricalProcess.GaussianApproximation.BootstrapConvex`
  (`multiplierBootstrap_simpleConvex_of_expMoment`,
  `multiplierBootstrap_simpleConvex_of_polyMoment`); Corollary 4.1 and Remark 4.2 are in
  `EmpiricalProcess.GaussianApproximation.BootstrapAlmostSure`; Proposition 4.2 is not formalized
  beyond its second case (`HighDimFacetBootstrap.multStat_thin_polySet_sub_le`).
-/

namespace EmpiricalProcess
namespace HighDimBootstrapMaximal

open MeasureTheory ProbabilityTheory Real Set GaussianComparison GaussianComparisonMax HighDimCLT
  HighDimCLTRate HighDimCLTRateApplications NazarovCorollaries HighDimBootstrap
open HighDimCLTKeyLemma (abs_coord_le_norm)
open scoped ENNReal NNReal Matrix Nat

/-! ### Truncated Bernstein inequality for a finite family of means -/

section Truncation

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Bernstein's moment condition from a bound and a second moment: if `|Yᵢ| ≤ K` a.s. and
`n⁻¹ ∑ᵢ E Yᵢ² ≤ v`, then `n⁻¹ ∑ᵢ E|Yᵢ|^m ≤ m! K^{m-2} v / 2` for `m ≥ 2`. -/
lemma bernsteinMoment_of_bounded_of_sq {Y : Fin n → Ω → ℝ} {K v : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v)
    (hbd : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ K)
    (h2 : ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal v) (m : ℕ) (hm : 2 ≤ m) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ENNReal.ofReal (m ! * K ^ (m - 2) * v / 2) := by
  have hi : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (K ^ (m - 2)) * ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂P :=
    fun i => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hbd i] with ω hω
      have e : ‖Y i ω‖ₑ ^ m = ‖Y i ω‖ₑ ^ (m - 2) * ‖Y i ω‖ₑ ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      rw [e]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hω _)
  have hf : (1 : ℝ) ≤ m ! / 2 := by
    have : (2 : ℝ) ≤ m ! := by
      have := Nat.factorial_le hm
      exact_mod_cast this
    linarith
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ m ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ i, ENNReal.ofReal (K ^ (m - 2)) * ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂P := by
        gcongr with i; exact hi i
    _ = ENNReal.ofReal (K ^ (m - 2)) * (((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂P) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ ENNReal.ofReal (K ^ (m - 2)) * ENNReal.ofReal v := by gcongr
    _ = ENNReal.ofReal (K ^ (m - 2) * v) := (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 ≤ K ^ (m - 2) * v := by positivity
        calc K ^ (m - 2) * v = 1 * (K ^ (m - 2) * v) := (one_mul _).symm
          _ ≤ m ! / 2 * (K ^ (m - 2) * v) := by gcongr
          _ = _ := by ring

/-- **Truncated Bernstein inequality for a finite family of means** (the library's replacement
for the maximal inequalities [CCK17], Lemmas E.1–E.2, p. 2339). Let `X₁, …, Xₙ` be independent
random vectors in `ℝᵖ`, `(g_j)_{j ∈ J}` a finite family of measurable functions with `g_j(Xᵢ)`
integrable, `S` a measurable truncation set on which `|g_j| ≤ K`, and `H` an envelope with
`|g_j| ≤ H` off `S`. If `n⁻¹ ∑ᵢ E g_j(Xᵢ)² ≤ v` and the truncation bias
`n⁻¹ ∑ᵢ E[|g_j(Xᵢ)| 1{Xᵢ ∉ S}] ≤ β` for all `j`, then for `t > 0` and every `u`,
`P(∃ j, |n⁻¹ ∑ᵢ (g_j(Xᵢ) − E g_j(Xᵢ))| > t + u + β, and n⁻¹ ∑ᵢ H(Xᵢ) 1{Xᵢ ∉ S} ≤ u)
  ≤ |J| · 2 exp(−n t²/(2(v + K t)))`.
Consequently `P(∃ j, |…| > t + u + β) ≤ |J| · 2 exp(−n t²/(2(v + K t)))
  + P(n⁻¹ ∑ᵢ H(Xᵢ) 1{Xᵢ ∉ S} > u)`; the event on the right is left to the caller.
Proof: split `g_j = g_j 1_S + g_j 1_{Sᶜ}`; Bernstein's inequality (van der Vaart and Wellner,
Lemma 2.2.10) for the bounded part and a union bound over `J`. -/
theorem measure_exists_trunc_dev_le [IsProbabilityMeasure P] (hn : 0 < n) {J : Type*} [Fintype J]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (g : J → (Fin p → ℝ) → ℝ) (hf : ∀ j, Measurable (g j))
    (hfi : ∀ j i, Integrable (fun ω => g j (X i ω)) P)
    {S : Set (Fin p → ℝ)} (hS : MeasurableSet S) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ j, ∀ x ∈ S, |g j x| ≤ K) (H : (Fin p → ℝ) → ℝ) (hH : ∀ j, ∀ x ∉ S, |g j x| ≤ H x)
    {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖g j (X i ω)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal v)
    {β : ℝ} (hβ : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, Sᶜ.indicator (fun x => |g j x|) (X i ω) ∂P ≤ β)
    {t u : ℝ} (ht : 0 < t) :
    P {ω | (∃ j, t + u + β < |(n : ℝ)⁻¹ * ∑ i, (g j (X i ω) - ∫ ω', g j (X i ω') ∂P)|)
        ∧ (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator H (X i ω) ≤ u}
      ≤ ENNReal.ofReal (Fintype.card J * (2 * exp (-(1 / 2) * (n * t ^ 2 / (v + K * t))))) := by
  set c := 2 * exp (-(1 / 2) * (n * t ^ 2 / (v + K * t))) with hc
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- the truncated variables
  set Y : J → Fin n → Ω → ℝ := fun j i ω => S.indicator (g j) (X i ω) with hYdef
  have hYm : ∀ j i, Measurable (Y j i) := fun j i =>
    ((hf j).indicator hS).comp (hX i)
  have hYbd : ∀ j i ω, |Y j i ω| ≤ K := fun j i ω => by
    simp only [Y, Set.indicator]
    split_ifs with h
    · exact hfK j _ h
    · simpa using hK
  have hYi : ∀ j i, Integrable (Y j i) P := fun j i =>
    Integrable.of_bound (hYm j i).aestronglyMeasurable K (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hYbd j i ω)
  set A : J → Set Ω := fun j =>
    {ω | t < |(n : ℝ)⁻¹ * ∑ i, (Y j i ω - ∫ ω', Y j i ω' ∂P)|}
  have hA : ∀ j, P (A j) ≤ ENNReal.ofReal c := fun j => by
    refine measure_lt_abs_mean_sub_le hn (hind.comp (fun _ x => S.indicator (g j) x)
      fun _ => (hf j).indicator hS) (hYm j) (fun m hm => ?_) ht
    refine bernsteinMoment_of_bounded_of_sq hK hv0 (fun i => ae_of_all _ (hYbd j i))
      ((le_trans ?_ (hv j))) m hm
    gcongr with i ω
    simp only [Y, Set.indicator]
    split_ifs <;> simp
  have hsub : {ω | (∃ j, t + u + β < |(n : ℝ)⁻¹ * ∑ i, (g j (X i ω) - ∫ ω', g j (X i ω') ∂P)|)
      ∧ (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator H (X i ω) ≤ u} ⊆ ⋃ j, A j := by
    intro ω hω
    obtain ⟨⟨j, hj⟩, h2⟩ := hω
    by_contra hcon
    simp only [mem_iUnion, not_exists] at hcon
    have h1 : |(n : ℝ)⁻¹ * ∑ i, (Y j i ω - ∫ ω', Y j i ω' ∂P)| ≤ t := by
      have := hcon j; simpa [A] using this
    -- decomposition `g = Y + g 1_{Sᶜ}`
    have hsplit : ∀ i ω', g j (X i ω') = Y j i ω' + Sᶜ.indicator (g j) (X i ω') := fun i ω' => by
      simp only [Y]; exact (Set.indicator_self_add_compl_apply S (g j) _).symm
    have hZi : ∀ i, Integrable (fun ω' => Sᶜ.indicator (g j) (X i ω')) P := fun i => by
      have e : (fun ω' => Sᶜ.indicator (g j) (X i ω'))
          = (X i ⁻¹' Sᶜ).indicator (fun ω' => g j (X i ω')) := by
        funext ω'; rfl
      rw [e]; exact (hfi j i).indicator ((hX i) hS.compl)
    have hint : ∀ i, ∫ ω', g j (X i ω') ∂P
        = ∫ ω', Y j i ω' ∂P + ∫ ω', Sᶜ.indicator (g j) (X i ω') ∂P := fun i => by
      rw [← integral_add (hYi j i) (hZi i)]
      exact integral_congr_ae (ae_of_all _ fun ω' => hsplit i ω')
    have hZabs : ∀ x, |Sᶜ.indicator (g j) x| = Sᶜ.indicator (fun x => |g j x|) x := fun x => by
      simp only [Set.indicator]; split_ifs <;> simp
    have hZH : ∀ x, |Sᶜ.indicator (g j) x| ≤ Sᶜ.indicator H x := fun x => by
      simp only [Set.indicator]; split_ifs with h
      · exact hH j x h
      · simp
    have hbias : |(n : ℝ)⁻¹ * ∑ i, ∫ ω', Sᶜ.indicator (g j) (X i ω') ∂P| ≤ β := by
      refine le_trans ?_ (hβ j)
      rw [abs_mul, abs_inv, Nat.abs_cast]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      exact integral_congr_ae (ae_of_all _ fun ω' => hZabs _)
    have hrand : |(n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (g j) (X i ω)| ≤ u := by
      refine le_trans ?_ h2
      rw [abs_mul, abs_inv, Nat.abs_cast]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hZH _)
    have heq : (n : ℝ)⁻¹ * ∑ i, (g j (X i ω) - ∫ ω', g j (X i ω') ∂P)
        = (n : ℝ)⁻¹ * ∑ i, (Y j i ω - ∫ ω', Y j i ω' ∂P)
          + (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (g j) (X i ω)
          - (n : ℝ)⁻¹ * ∑ i, ∫ ω', Sᶜ.indicator (g j) (X i ω') ∂P := by
      rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hint i, hsplit i ω]; ring
    rw [heq] at hj
    have := abs_sub (((n : ℝ)⁻¹ * ∑ i, (Y j i ω - ∫ ω', Y j i ω' ∂P))
      + (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (g j) (X i ω))
      ((n : ℝ)⁻¹ * ∑ i, ∫ ω', Sᶜ.indicator (g j) (X i ω') ∂P)
    have := abs_add_le ((n : ℝ)⁻¹ * ∑ i, (Y j i ω - ∫ ω', Y j i ω' ∂P))
      ((n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (g j) (X i ω))
    linarith
  have hc0 : 0 ≤ c := by positivity
  calc _ ≤ P (⋃ j, A j) := measure_mono hsub
    _ ≤ ∑ j, P (A j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : J, ENNReal.ofReal c := by gcongr with j; exact hA j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp

end Truncation

/-! ### Deviation of the empirical covariance under truncation -/

section CovDev

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exceedance sum `W_s = ∑ᵢ ‖Xᵢ‖ 1{‖Xᵢ‖ > s}` (sup norm on `ℝᵖ`). -/
noncomputable def exceedSum (X : Fin n → Ω → Fin p → ℝ) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ i, {x : Fin p → ℝ | s < ‖x‖}.indicator (fun x => ‖x‖) (X i ω)

lemma compl_setOf_norm_le (s : ℝ) : {x : Fin p → ℝ | ‖x‖ ≤ s}ᶜ = {x | s < ‖x‖} := by
  ext x; simp [not_le]

omit [MeasurableSpace Ω] in
lemma exceedSum_nonneg (X : Fin n → Ω → Fin p → ℝ) (s : ℝ) (ω : Ω) : 0 ≤ exceedSum X s ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun x _ => norm_nonneg x) _

lemma measurable_exceedSum {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (s : ℝ) :
    Measurable (exceedSum X s) := by
  have hS : MeasurableSet {x : Fin p → ℝ | s < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  exact Finset.measurable_sum _ fun i _ =>
    (continuous_norm.measurable.indicator hS).comp (hX i)

/-- **Deviation of the empirical covariance under truncation** (the library's form of
[CCK17], proof of Proposition 4.1, pp. 2343–2344, with
`Δ_{n,r} ≤ Δ^{(1)}_{n,r} + (Δ^{(2)}_{n,r})²`). Let `X₁, …, Xₙ` be independent centered random
vectors in `ℝᵖ` and `s ≥ 0` a truncation level. Suppose `n⁻¹ ∑ᵢ E(XᵢⱼXᵢₖ)² ≤ v₁`,
`n⁻¹ ∑ᵢ E Xᵢⱼ² ≤ v₂`, and the truncation biases satisfy
`n⁻¹ ∑ᵢ E[|XᵢⱼXᵢₖ| 1{‖Xᵢ‖ > s}] ≤ β₁`, `n⁻¹ ∑ᵢ E[|Xᵢⱼ| 1{‖Xᵢ‖ > s}] ≤ β₂`. Then for `t₁, t₂ > 0`
and every `T`,
`P(max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| > (t₁ + T²/n + β₁) + (t₂ + T/n + β₂)²)
  ≤ 2p² e^{−n t₁²/(2(v₁ + s² t₁))} + 2p e^{−n t₂²/(2(v₂ + s t₂))} + P(W_s > T)`,
where `W_s = ∑ᵢ ‖Xᵢ‖ 1{‖Xᵢ‖ > s}` (`exceedSum`). -/
theorem measure_empCov_dev_trunc_le (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (hi1 : ∀ i j, Integrable (fun ω => X i ω j) P)
    (hi2 : ∀ i j k, Integrable (fun ω => X i ω j * X i ω k) P)
    {s : ℝ} (hs : 0 ≤ s) {v₁ v₂ : ℝ} (hv₁0 : 0 ≤ v₁) (hv₂0 : 0 ≤ v₂)
    (hv₁ : ∀ j k, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal v₁)
    (hv₂ : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal v₂)
    {β₁ β₂ : ℝ}
    (hβ₁ : ∀ j k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j * x k|) (X i ω) ∂P ≤ β₁)
    (hβ₂ : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j|) (X i ω) ∂P ≤ β₂)
    {t₁ t₂ T : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    P {ω | ∃ j k, (t₁ + T ^ 2 / n + β₁) + (t₂ + T / n + β₂) ^ 2
        < |empCov (fun i => X i ω) j k - popCov P X j k|}
      ≤ ENNReal.ofReal (p ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (v₁ + s ^ 2 * t₁)))))
        + ENNReal.ofReal (p * (2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (v₂ + s * t₂)))))
        + P {ω | T < exceedSum X s ω} := by
  set S : Set (Fin p → ℝ) := {x | ‖x‖ ≤ s} with hSdef
  have hS : MeasurableSet S := measurableSet_le continuous_norm.measurable measurable_const
  have hSc : Sᶜ = {x : Fin p → ℝ | s < ‖x‖} := compl_setOf_norm_le s
  set c₁ := t₁ + T ^ 2 / n + β₁
  set c₂ := t₂ + T / n + β₂
  set E₁ : Set Ω := {ω | (∃ jk : Fin p × Fin p, t₁ + T ^ 2 / n + β₁ < |(n : ℝ)⁻¹ * ∑ i,
      ((fun x : Fin p → ℝ => x jk.1 * x jk.2) (X i ω)
        - ∫ ω', (fun x : Fin p → ℝ => x jk.1 * x jk.2) (X i ω') ∂P)|)
      ∧ (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (fun x => ‖x‖ ^ 2) (X i ω) ≤ T ^ 2 / n}
  have hE₁ : P E₁ ≤ ENNReal.ofReal (p ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2
      / (v₁ + s ^ 2 * t₁))))) := by
    have h := measure_exists_trunc_dev_le hn hX hind
      (fun (jk : Fin p × Fin p) (x : Fin p → ℝ) => x jk.1 * x jk.2) (fun _ => by fun_prop)
      (fun jk i => hi2 i jk.1 jk.2) hS (sq_nonneg s)
      (fun jk x hx => by
        rw [abs_mul, sq]
        exact mul_le_mul ((abs_coord_le_norm x _).trans hx) ((abs_coord_le_norm x _).trans hx)
          (abs_nonneg _) hs)
      (fun x => ‖x‖ ^ 2)
      (fun jk x _ => by
        rw [abs_mul, sq]
        exact mul_le_mul (abs_coord_le_norm x _) (abs_coord_le_norm x _) (abs_nonneg _)
          (norm_nonneg _))
      hv₁0 (fun jk => hv₁ jk.1 jk.2) (β := β₁) (fun jk => by rw [hSc]; exact hβ₁ jk.1 jk.2)
      (u := T ^ 2 / n) ht₁
    refine h.trans (le_of_eq ?_)
    congr 1
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  set E₂ : Set Ω := {ω | (∃ j : Fin p, t₂ + T / n + β₂ < |(n : ℝ)⁻¹ * ∑ i,
      ((fun x : Fin p → ℝ => x j) (X i ω) - ∫ ω', (fun x : Fin p → ℝ => x j) (X i ω') ∂P)|)
      ∧ (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (fun x => ‖x‖) (X i ω) ≤ T / n}
  have hE₂ : P E₂ ≤ ENNReal.ofReal (p * (2 * exp (-(1 / 2) * (n * t₂ ^ 2
      / (v₂ + s * t₂))))) := by
    have h := measure_exists_trunc_dev_le hn hX hind
      (fun (j : Fin p) (x : Fin p → ℝ) => x j) (fun _ => by fun_prop)
      (fun j i => hi1 i j) hS hs (fun j x hx => (abs_coord_le_norm x j).trans hx)
      (fun x => ‖x‖) (fun j x _ => abs_coord_le_norm x j)
      hv₂0 hv₂ (β := β₂) (fun j => by rw [hSc]; exact hβ₂ j) (u := T / n) ht₂
    refine h.trans (le_of_eq ?_)
    simp only [Fintype.card_fin]
  set U : Set Ω := {ω | T < exceedSum X s ω}
  have hsub : {ω | ∃ j k, c₁ + c₂ ^ 2 < |empCov (fun i => X i ω) j k - popCov P X j k|}
      ⊆ E₁ ∪ E₂ ∪ U := by
    intro ω hω
    obtain ⟨j, k, hjk⟩ := hω
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hE₁', hE₂'⟩, hU'⟩ := hcon
    have hW : exceedSum X s ω ≤ T := by simpa [U] using hU'
    set a : Fin n → ℝ := fun i => Sᶜ.indicator (fun x => ‖x‖) (X i ω)
    have ha0 : ∀ i, 0 ≤ a i := fun i => Set.indicator_nonneg (fun x _ => norm_nonneg x) _
    have hsumW : ∑ i, a i = exceedSum X s ω := by
      simp only [a, exceedSum, hSc]
    have henv₂ : (n : ℝ)⁻¹ * ∑ i, a i ≤ T / n := by
      rw [hsumW, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hW (by positivity)
    have henv₁ : (n : ℝ)⁻¹ * ∑ i, Sᶜ.indicator (fun x => ‖x‖ ^ 2) (X i ω) ≤ T ^ 2 / n := by
      have e : ∀ i, Sᶜ.indicator (fun x => ‖x‖ ^ 2) (X i ω) = a i ^ 2 := fun i => by
        simp only [a, Set.indicator]; split_ifs <;> simp
      simp only [e]
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => ha0 i
        _ ≤ T ^ 2 := by
            rw [hsumW]; exact pow_le_pow_left₀ (exceedSum_nonneg X s ω) hW 2
    have h1 : |(n : ℝ)⁻¹ * ∑ i, X i ω j * X i ω k - popCov P X j k| ≤ c₁ := by
      by_contra h
      apply hE₁'
      refine ⟨⟨(j, k), ?_⟩, henv₁⟩
      have e : (n : ℝ)⁻¹ * ∑ i, (X i ω j * X i ω k - ∫ ω', X i ω' j * X i ω' k ∂P)
          = (n : ℝ)⁻¹ * ∑ i, X i ω j * X i ω k - popCov P X j k := by
        rw [popCov, Finset.sum_sub_distrib, mul_sub]
      simp only
      rw [e]; exact not_le.1 h
    have h2 : ∀ l, |dataMean (fun i => X i ω) l| ≤ c₂ := fun l => by
      by_contra h
      apply hE₂'
      refine ⟨⟨l, ?_⟩, henv₂⟩
      have e : (n : ℝ)⁻¹ * ∑ i, (X i ω l - ∫ ω', X i ω' l ∂P)
          = dataMean (fun i => X i ω) l := by
        simp [h0, dataMean]
      simp only
      rw [e]; exact not_le.1 h
    have hc₂ : 0 ≤ c₂ := (abs_nonneg _).trans (h2 j)
    have h3 := abs_empCov_sub_le (fun i => X i ω) (popCov P X) j k
    have h4 : |dataMean (fun i => X i ω) j| * |dataMean (fun i => X i ω) k| ≤ c₂ ^ 2 := by
      rw [sq]; exact mul_le_mul (h2 j) (h2 k) (abs_nonneg _) hc₂
    linarith
  calc _ ≤ P (E₁ ∪ E₂ ∪ U) := measure_mono hsub
    _ ≤ P E₁ + P E₂ + P U :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ _ := by gcongr

end CovDev

/-! ### Moment consequences of (E.1) and (M.2) -/

section Moments

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `|x|^m ≤ m! B^m e^{|x|/B}` (`B > 0`). -/
lemma abs_pow_le_factorial_mul_exp {B : ℝ} (hB : 0 < B) (x : ℝ) (m : ℕ) :
    |x| ^ m ≤ m ! * B ^ m * rexp (|x| / B) := by
  have h := Real.pow_div_factorial_le_exp (|x| / B) (div_nonneg (abs_nonneg _) hB.le) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  nlinarith [pow_pos hB m]

/-- Under an exponential moment bound, every power of `|V|` is integrable. -/
lemma integrable_abs_pow_of_exp {V : Ω → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : 0 < B) (hi : Integrable (fun ω => rexp (|V ω| / B)) P) (m : ℕ) :
    Integrable (fun ω => |V ω| ^ m) P := by
  refine (hi.const_mul (m ! * B ^ m)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact abs_pow_le_factorial_mul_exp hB _ m

/-- Products of square-integrable coordinates are integrable. -/
lemma integrable_mul_of_sq {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hV2 : Integrable (fun ω => |V ω| ^ 2) P) (hW2 : Integrable (fun ω => |W ω| ^ 2) P) :
    Integrable (fun ω => V ω * W ω) P := by
  refine (hV2.add hW2).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  show |V ω| * |W ω| ≤ |V ω| ^ 2 + |W ω| ^ 2
  nlinarith [sq_nonneg (|V ω| - |W ω|), abs_nonneg (V ω), abs_nonneg (W ω)]

/-- **Variance of the products from (M.2) with `k = 2`**: if `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ V` for all `j`,
then `n⁻¹ ∑ᵢ E(XᵢⱼXᵢₖ)² ≤ V` (from `(ab)² ≤ (a⁴ + b⁴)/2`; [CCK17], p. 2343). -/
lemma lintegral_mul_sq_le_of_fourth {X : Fin n → Ω → Fin p → ℝ}
    (hi4 : ∀ i j, Integrable (fun ω => X i ω j ^ 4) P) {V : ℝ}
    (hM : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ V) (j k : Fin p) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hi : ∀ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal ((∫ ω, X i ω j ^ 4 ∂P + ∫ ω, X i ω k ^ 4 ∂P) / 2) := fun i => by
    have hint : Integrable (fun ω => (X i ω j ^ 4 + X i ω k ^ 4) / 2) P :=
      ((hi4 i j).add (hi4 i k)).div_const 2
    rw [← integral_add (hi4 i j) (hi4 i k), ← integral_div,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by positivity)]
    refine lintegral_mono fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sq_abs, mul_pow]
    nlinarith [sq_nonneg (X i ω j ^ 2 - X i ω k ^ 2)]
  have hnn : ∀ i, 0 ≤ (∫ ω, X i ω j ^ 4 ∂P + ∫ ω, X i ω k ^ 4 ∂P) / 2 := fun i => by
    have h1 : 0 ≤ ∫ ω, X i ω j ^ 4 ∂P := integral_nonneg fun ω => by positivity
    have h2 : 0 ≤ ∫ ω, X i ω k ^ 4 ∂P := integral_nonneg fun ω => by positivity
    positivity
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ i, ENNReal.ofReal
          ((∫ ω, X i ω j ^ 4 ∂P + ∫ ω, X i ω k ^ 4 ∂P) / 2) := by gcongr with i; exact hi i
    _ = ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, (∫ ω, X i ω j ^ 4 ∂P + ∫ ω, X i ω k ^ 4 ∂P) / 2) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i,
          ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal V := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (n : ℝ)⁻¹ * ∑ i, (∫ ω, X i ω j ^ 4 ∂P + ∫ ω, X i ω k ^ 4 ∂P) / 2
            = ((n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P
              + (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω k ^ 4 ∂P) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
        rw [e]
        linarith [hM j, hM k]

/-- **Variance of the products from (M.2) with `k = 2`, `lintegral` form**: if
`n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ V` (as lower integrals, so no integrability is presupposed), then
`n⁻¹ ∑ᵢ E(XᵢⱼXᵢₖ)² ≤ V`. -/
lemma lintegral_mul_sq_le_of_lintegral_fourth {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) {V : ℝ}
    (hM : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal V)
    (j k : Fin p) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal V := by
  have hpt : ∀ x y : ℝ, ‖x * y‖ₑ ^ 2 ≤ 2⁻¹ * (‖x‖ₑ ^ 4 + ‖y‖ₑ ^ 4) := fun x y => by
    have e : ∀ z : ℝ, ‖z‖ₑ ^ 4 = ENNReal.ofReal (z ^ 4) := fun z => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        Even.pow_abs (show Even 4 by decide)]
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), e, e,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sq_abs, mul_pow]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have hi : ∀ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P
      ≤ 2⁻¹ * (∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P + ∫⁻ ω, ‖X i ω k‖ₑ ^ 4 ∂P) := fun i => by
    rw [← lintegral_add_left (by have := hX i; fun_prop), ← lintegral_const_mul' _ _
      (by simp)]
    exact lintegral_mono fun ω => hpt _ _
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j * X i ω k‖ₑ ^ 2 ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ i, 2⁻¹ * (∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P + ∫⁻ ω, ‖X i ω k‖ₑ ^ 4 ∂P) := by
        gcongr with i; exact hi i
    _ = 2⁻¹ * (((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P
        + ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω k‖ₑ ^ 4 ∂P) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ 2⁻¹ * (ENNReal.ofReal V + ENNReal.ofReal V) := by gcongr <;> exact hM _
    _ = ENNReal.ofReal V := by
        rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The `k = 2` part of (M.2) in `lintegral` form from its Bochner form (with `Xᵢⱼ⁴`
integrable). -/
lemma lintegral_fourth_le_of_integral {X : Fin n → Ω → Fin p → ℝ}
    (hi4 : ∀ i j, Integrable (fun ω => X i ω j ^ 4) P) {V : ℝ}
    (hM : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ V) (j : Fin p) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hi : ∀ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P = ENNReal.ofReal (∫ ω, X i ω j ^ 4 ∂P) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hi4 i j) (ae_of_all _ fun ω => by positivity)]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      Even.pow_abs (show Even 4 by decide)]
  simp only [hi]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => by positivity,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn', ← ENNReal.ofReal_mul
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hM j)

/-- `|μ(s) − ν(t)| ≤ 1` for probability measures. -/
lemma abs_measureReal_sub_measureReal_le_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (s : Set α) (t : Set β) : |μ.real s - ν.real t| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := s),
    measureReal_le_one (μ := μ) (s := s), measureReal_nonneg (μ := ν) (s := t),
    measureReal_le_one (μ := ν) (s := t)]

end Moments

/-! ### The exceedance sum and the truncation bias under (E.1) -/

section ExpCase

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On `{‖x‖ > s}`, `e^{‖x‖/(2B)} ≤ e^{−s/(2B)} e^{‖x‖/B}`. -/
lemma exp_half_le_of_lt {B s : ℝ} (hB : 0 < B) {x : ℝ} (hx : s < x) :
    rexp (x / (2 * B)) ≤ rexp (-(s / (2 * B))) * rexp (x / B) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have : s / (2 * B) ≤ x / (2 * B) := div_le_div_of_nonneg_right hx.le (by positivity)
  have e : x / B = 2 * (x / (2 * B)) := by field_simp
  linarith

/-- **Chernoff bound for the exceedance sum under (E.1)**: if `E e^{|Xᵢⱼ|/B} ≤ 2` for all `i, j`
and the `Xᵢ` are independent, then for all `s, T`,
`P(W_s ≥ T) ≤ e^{−T/(2B)} (1 + 2p e^{−s/(2B)})ⁿ`, `W_s = ∑ᵢ ‖Xᵢ‖ 1{‖Xᵢ‖ > s}` (the library's
own; it replaces the `ψ_{1/2}` part of [CCK17], Lemma E.2(i), p. 2339). -/
theorem measureReal_le_exceedSum_le_chernoff [NeZero p] {X : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {B : ℝ} (hB : 0 < B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2) (s T : ℝ) :
    P.real {ω | T ≤ exceedSum X s ω}
      ≤ rexp (-(T / (2 * B))) * (1 + 2 * p * rexp (-(s / (2 * B)))) ^ n := by
  set A : Set (Fin p → ℝ) := {x | s < ‖x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  set V : Fin n → Ω → ℝ := fun i ω => A.indicator (fun x => ‖x‖) (X i ω)
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (continuous_norm.measurable.indicator hA).comp (hX i)
  have hindV : iIndepFun V P := hind.comp (fun _ x => A.indicator (fun x => ‖x‖) x)
    fun _ => continuous_norm.measurable.indicator hA
  set c := rexp (-(s / (2 * B)))
  have hpt : ∀ x : Fin p → ℝ, rexp (1 / (2 * B) * A.indicator (fun x => ‖x‖) x)
      ≤ 1 + c * ∑ j, rexp (|x j| / B) := fun x => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have h1 := exp_half_le_of_lt hB (show s < ‖x‖ from hx)
      have h2 := exp_norm_div_le_sum hB x
      have hc : 0 ≤ c := (Real.exp_pos _).le
      rw [show 1 / (2 * B) * ‖x‖ = ‖x‖ / (2 * B) by ring]
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
    · rw [Set.indicator_of_notMem hx, mul_zero, Real.exp_zero]
      have : 0 ≤ c * ∑ j, rexp (|x j| / B) := by positivity
      linarith
  have hRint : ∀ i, Integrable (fun ω => 1 + c * ∑ j, rexp (|X i ω j| / B)) P := fun i =>
    (integrable_const 1).add ((integrable_finsetSum Finset.univ fun j _ => hE1i i j).const_mul c)
  have hVint : ∀ i, Integrable (fun ω => rexp (1 / (2 * B) * V i ω)) P := fun i =>
    (hRint i).mono' (by have := hVm i; fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt (X i ω))
  have hmgf : ∀ i, mgf (V i) P (1 / (2 * B)) ≤ 1 + 2 * p * c := fun i => by
    calc mgf (V i) P (1 / (2 * B)) = ∫ ω, rexp (1 / (2 * B) * V i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + c * ∑ j, rexp (|X i ω j| / B)) ∂P :=
          integral_mono (hVint i) (hRint i) fun ω => hpt (X i ω)
      _ = 1 + c * ∑ j, ∫ ω, rexp (|X i ω j| / B) ∂P := by
          rw [integral_add (integrable_const 1)
            ((integrable_finsetSum Finset.univ fun j _ => hE1i i j).const_mul c), integral_const_mul,
            integral_finsetSum _ fun j _ => hE1i i j]
          simp
      _ ≤ 1 + c * ∑ _j : Fin p, (2 : ℝ) := by
          gcongr with j
          exact hE1 i j
      _ = 1 + 2 * p * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum : ∀ ω, exceedSum X s ω = (∑ i, V i) ω := fun ω => by
    simp only [exceedSum, V, A, Finset.sum_apply]
  have hint : Integrable (fun ω => rexp (1 / (2 * B) * (∑ i, V i) ω)) P :=
    hindV.integrable_exp_mul_sum hVm fun i _ => hVint i
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i, V i) T
    (by positivity : (0 : ℝ) ≤ 1 / (2 * B)) hint
  rw [hindV.mgf_sum hVm] at hch
  have hset : {ω | T ≤ exceedSum X s ω} = {ω | T ≤ (∑ i, V i) ω} := by
    ext ω; simp only [mem_ofPred_eq, hsum]
  rw [hset]
  refine hch.trans ?_
  have he : rexp (-(1 / (2 * B)) * T) = rexp (-(T / (2 * B))) := by ring_nf
  rw [he]
  gcongr
  calc ∏ i, mgf (V i) P (1 / (2 * B)) ≤ ∏ _i : Fin n, (1 + 2 * p * c) :=
        Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => hmgf i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [IsProbabilityMeasure P] in
/-- The truncation bias under (E.1): if `0 ≤ f(x) ≤ κ e^{‖x‖/(2B)}` whenever `‖x‖ > s`, then
`n⁻¹ ∑ᵢ E[f(Xᵢ) 1{‖Xᵢ‖ > s}] ≤ 2pκ e^{−s/(2B)}`. -/
lemma truncBias_le_of_exp [NeZero p] (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ} {B : ℝ}
    (hB : 0 < B) (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2) {s κ : ℝ} (hκ : 0 ≤ κ)
    {f : (Fin p → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x : Fin p → ℝ, s < ‖x‖ → f x ≤ κ * rexp (‖x‖ / (2 * B))) :
    (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator f (X i ω) ∂P
      ≤ 2 * p * κ * rexp (-(s / (2 * B))) := by
  refine inv_mul_sum_le_of_forall_le hn fun i => ?_
  set c := rexp (-(s / (2 * B)))
  have hpt : ∀ x : Fin p → ℝ, {x : Fin p → ℝ | s < ‖x‖}.indicator f x
      ≤ κ * c * ∑ j, rexp (|x j| / B) := fun x => by
    by_cases hx : s < ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin p → ℝ | s < ‖x‖} from hx)]
      have h1 := exp_half_le_of_lt hB hx
      have h2 := exp_norm_div_le_sum hB x
      have hc : 0 ≤ c := (Real.exp_pos _).le
      calc f x ≤ κ * rexp (‖x‖ / (2 * B)) := hf x hx
        _ ≤ κ * (c * rexp (‖x‖ / B)) := by gcongr
        _ ≤ κ * (c * ∑ j, rexp (|x j| / B)) := by gcongr
        _ = _ := by ring
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin p → ℝ | s < ‖x‖} from hx)]
      positivity
  have hRint : Integrable (fun ω => κ * c * ∑ j, rexp (|X i ω j| / B)) P :=
    (integrable_finsetSum Finset.univ fun j _ => hE1i i j).const_mul _
  calc ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator f (X i ω) ∂P
      ≤ ∫ ω, κ * c * ∑ j, rexp (|X i ω j| / B) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun x _ => hf0 x) _)
          hRint (ae_of_all _ fun ω => hpt (X i ω))
    _ = κ * c * ∑ j, ∫ ω, rexp (|X i ω j| / B) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hE1i i j]
    _ ≤ κ * c * ∑ _j : Fin p, (2 : ℝ) := by
        gcongr with j
        exact hE1 i j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `x² ≤ 8B² e^{x/(2B)}` for `x ≥ 0`, `B > 0`. -/
lemma sq_le_mul_exp_half {B : ℝ} (hB : 0 < B) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 8 * B ^ 2 * rexp (x / (2 * B)) := by
  have h := Real.pow_div_factorial_le_exp (x / (2 * B)) (by positivity) 2
  have e : x ^ 2 = 8 * B ^ 2 * ((x / (2 * B)) ^ 2 / (2 ! : ℕ)) := by
    simp [Nat.factorial]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `x ≤ 2B e^{x/(2B)}` for `B > 0`. -/
lemma le_mul_exp_half {B : ℝ} (hB : 0 < B) (x : ℝ) : x ≤ 2 * B * rexp (x / (2 * B)) := by
  have h := Real.add_one_le_exp (x / (2 * B))
  have e : x = 2 * B * (x / (2 * B)) := by field_simp
  calc x = 2 * B * (x / (2 * B)) := e
    _ ≤ 2 * B * rexp (x / (2 * B)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

end ExpCase

/-! ### High-probability bound on `Δ̂` under (E.1) -/

section CovDevE1

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The explicit deviation level of `Δ̂ = max_{j,k} |Σ̂ⱼₖ − Σⱼₖ|` under (E.1) and (M.2) at
confidence `1 − α` (the library's own): with the truncation level `s = 2B log(2pn)` and
`T = 2B(1 + log(4/α))`,
`Δₙ^{E1}(α) = (t₁ + T²/n + 8B²/n) + (t₂ + T/n + 2B/n)²`, where
`t₁ = bernsteinLevel n s² B² (log(8p²/α))` and `t₂ = bernsteinLevel n s (4B²) (log(8p/α))`.
Under [CCK17]'s normalization (40) this is `≲ (B² log(pn) log²(1/α)/n)^{1/2}`
(`covDevLevelExp_le`). -/
noncomputable def covDevLevelExp (n p : ℕ) (B α : ℝ) : ℝ :=
  (bernsteinLevel n ((2 * B * Real.log (2 * p * n)) ^ 2) (B ^ 2) (Real.log (8 * p ^ 2 / α))
      + (2 * B * (1 + Real.log (4 / α))) ^ 2 / n + 8 * B ^ 2 / n)
    + (bernsteinLevel n (2 * B * Real.log (2 * p * n)) (4 * B ^ 2) (Real.log (8 * p / α))
      + 2 * B * (1 + Real.log (4 / α)) / n + 2 * B / n) ^ 2

/-- `(1 + 1/n)ⁿ ≤ e`. -/
lemma one_add_inv_pow_le_exp_one (n : ℕ) : (1 + (n : ℝ)⁻¹) ^ n ≤ rexp 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  calc (1 + (n : ℝ)⁻¹) ^ n ≤ rexp ((n : ℝ)⁻¹) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (n : ℝ)⁻¹]) n
    _ = rexp 1 := by rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hn']

/-- **The event `{Δ̂ ≤ Δₙ^{E1}(α)}` has probability at least `1 − α` under (E.1) and (M.2)**
(the library's form of [CCK17], proof of Proposition 4.1, case (E.1), pp. 2343–2344, which
uses Lemmas E.1–E.2). Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with
(E.1) `E e^{|Xᵢⱼ|/B} ≤ 2` and the `k = 2` part of (M.2), `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ B²`. Then for
`0 < α ≤ 1`, `P(max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ covDevLevelExp n p B α) ≥ 1 − α`.
No product-moment condition is assumed: the products `XᵢⱼXᵢₖ` are truncated at
`‖Xᵢ‖ ≤ s = 2B log(2pn)` (`measure_empCov_dev_trunc_le`) and the exceedance sum is controlled by
a Chernoff bound (`measureReal_le_exceedSum_le_chernoff`). -/
theorem one_sub_le_measureReal_empCov_dev_of_expMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0) {B : ℝ} (hB : 0 < B)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / B)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / B) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ B ^ 2)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | ∀ j k,
      |empCov (fun i => X i ω) j k - popCov P X j k| ≤ covDevLevelExp n p B α} := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hpn : (1 : ℝ) < 2 * p * n := by nlinarith
  set L := Real.log (2 * p * n) with hL
  have hL0 : 0 < L := Real.log_pos hpn
  set s := 2 * B * L with hs
  have hs0 : 0 < s := by positivity
  set T := 2 * B * (1 + Real.log (4 / α)) with hT
  set ℓ₁ := Real.log (8 * p ^ 2 / α)
  set ℓ₂ := Real.log (8 * p / α)
  have hℓ₁ : 0 < ℓ₁ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  have hℓ₂ : 0 < ℓ₂ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  set t₁ := bernsteinLevel n (s ^ 2) (B ^ 2) ℓ₁
  set t₂ := bernsteinLevel n s (4 * B ^ 2) ℓ₂
  have ht₁ : 0 < t₁ :=
    bernsteinLevel_pos hn (sq_nonneg s) (by positivity : (0 : ℝ) < B ^ 2) hℓ₁
  have ht₂ : 0 < t₂ :=
    bernsteinLevel_pos hn hs0.le (by positivity : (0 : ℝ) < 4 * B ^ 2) hℓ₂
  -- moment facts
  have hpow : ∀ i j m, Integrable (fun ω => |X i ω j| ^ m) P := fun i j m =>
    integrable_abs_pow_of_exp (by have := hX i; fun_prop) hB (hE1i i j) m
  have hi1 : ∀ i j, Integrable (fun ω => X i ω j) P := fun i j =>
    (hpow i j 1).mono' (by have := hX i; fun_prop) (ae_of_all _ fun ω => by simp)
  have hi2 : ∀ i j k, Integrable (fun ω => X i ω j * X i ω k) P := fun i j k =>
    integrable_mul_of_sq (by have := hX i; fun_prop) (by have := hX i; fun_prop)
      (hpow i j 2) (hpow i k 2)
  have hi4 : ∀ i j, Integrable (fun ω => X i ω j ^ 4) P := fun i j => by
    have := hpow i j 4
    simpa only [Even.pow_abs (show Even 4 by decide)] using this
  have hv₂ : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (4 * B ^ 2) :=
    fun j => (bernsteinMoment_of_expMoment hB (fun i => hE1i i j) (fun i => hE1 i j) 2
      le_rfl).trans_eq (by norm_num)
  have hc : rexp (-(s / (2 * B))) = (2 * (p : ℝ) * n)⁻¹ := by
    rw [show s / (2 * B) = L by rw [hs]; field_simp, Real.exp_neg, Real.exp_log (by linarith)]
  have hβ₁ : ∀ j k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j * x k|) (X i ω) ∂P ≤ 8 * B ^ 2 / n := fun j k => by
    refine (truncBias_le_of_exp hn hB hE1i hE1 (κ := 8 * B ^ 2) (by positivity)
      (fun x => abs_nonneg _) fun x hx => ?_).trans (le_of_eq ?_)
    · calc |x j * x k| ≤ ‖x‖ ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (abs_coord_le_norm x _) (abs_coord_le_norm x _) (abs_nonneg _)
              (norm_nonneg _)
        _ ≤ _ := sq_le_mul_exp_half hB (norm_nonneg x)
    · rw [hc]; field_simp
  have hβ₂ : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j|) (X i ω) ∂P ≤ 2 * B / n := fun j => by
    refine (truncBias_le_of_exp hn hB hE1i hE1 (κ := 2 * B) (by positivity)
      (fun x => abs_nonneg _) fun x hx => ?_).trans (le_of_eq ?_)
    · exact (abs_coord_le_norm x j).trans (le_mul_exp_half hB _)
    · rw [hc]; field_simp
  have hmain := measure_empCov_dev_trunc_le hn hX hind h0 hi1 hi2 hs0.le
    (sq_nonneg B) (by positivity : (0 : ℝ) ≤ 4 * B ^ 2)
    (lintegral_mul_sq_le_of_fourth hi4 hM22) hv₂ hβ₁ hβ₂ ht₁ ht₂ (T := T)
  -- the three probabilities
  have hb₁ : (p : ℝ) ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (B ^ 2 + s ^ 2 * t₁)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn (sq_nonneg s) (by positivity : 0 < B ^ 2) hℓ₁.le
    have hx : rexp (-ℓ₁) = α / (8 * p ^ 2) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [mul_comm (s ^ 2) t₁] at h ⊢
    calc _ ≤ (p : ℝ) ^ 2 * (2 * (α / (8 * p ^ 2))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have hb₂ : (p : ℝ) * (2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (4 * B ^ 2 + s * t₂)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn hs0.le (by positivity : 0 < 4 * B ^ 2) hℓ₂.le
    have hx : rexp (-ℓ₂) = α / (8 * p) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [mul_comm s t₂] at h ⊢
    calc _ ≤ (p : ℝ) * (2 * (α / (8 * p))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have hb₃ : P.real {ω | T < exceedSum X s ω} ≤ α / 4 := by
    have h := measureReal_le_exceedSum_le_chernoff hX hind hB hE1i hE1 s T
    have h1 : 2 * (p : ℝ) * rexp (-(s / (2 * B))) = (n : ℝ)⁻¹ := by
      rw [hc]; field_simp
    have h2 : rexp (-(T / (2 * B))) = rexp (-1) * (α / 4) := by
      rw [show T / (2 * B) = 1 + Real.log (4 / α) by rw [hT]; field_simp, neg_add,
        Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div]
    rw [h1, h2] at h
    calc P.real {ω | T < exceedSum X s ω} ≤ P.real {ω | T ≤ exceedSum X s ω} :=
          measureReal_mono (fun ω hω => show T ≤ exceedSum X s ω from le_of_lt hω)
      _ ≤ _ := h
      _ ≤ rexp (-1) * (α / 4) * rexp 1 := by gcongr; exact one_add_inv_pow_le_exp_one n
      _ = α / 4 := by rw [mul_comm, ← mul_assoc, ← Real.exp_add]; simp
  set bad := {ω | ∃ j k, (t₁ + T ^ 2 / n + 8 * B ^ 2 / n) + (t₂ + T / n + 2 * B / n) ^ 2
      < |empCov (fun i => X i ω) j k - popCov P X j k|}
  have hmeas : MeasurableSet bad := by
    have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
    have hcont : ∀ j k, Continuous fun x : Fin n → Fin p → ℝ =>
        |empCov x j k - popCov P X j k| := fun j k => by
      unfold empCov centeredData dataMean; fun_prop
    simp only [bad, ofPred_exists]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const ((hcont j k).measurable.comp hXv)
  have hbadR : P.real bad ≤ 3 * α / 4 := by
    have hU : P {ω | T < exceedSum X s ω} ≤ ENNReal.ofReal (α / 4) := by
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hb₃
    have hle : P bad ≤ ENNReal.ofReal (3 * α / 4) := by
      refine hmain.trans ?_
      calc _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) :=
            add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hb₁) (ENNReal.ofReal_le_ofReal hb₂))
              hU
        _ = ENNReal.ofReal (3 * α / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hgood : {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k|
      ≤ covDevLevelExp n p B α} = badᶜ := by
    ext ω; simp [bad, covDevLevelExp, t₁, t₂, ℓ₁, ℓ₂, s, T, L]
  rw [hgood, probReal_compl_eq_one_sub hmeas]
  linarith

end CovDevE1

/-! ### Corollary 4.2 under (E.1) -/

section Cor42E1

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [IsProbabilityMeasure P] [DecidableEq κ] in
/-- `∑ₖ Bⱼₖ² ≥ b` from (M.1) when `BBᵀ = Σ`. -/
lemma le_sum_sq_of_popCov {X : Fin n → Ω → Fin p → ℝ} (B : Matrix (Fin p) κ ℝ)
    (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k) {b : ℝ}
    (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P) (j : Fin p) :
    b ≤ ∑ k, B j k ^ 2 := by
  have e : ∑ k, B j k ^ 2 = (B * B.transpose) j j := by
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, sq]
  rw [e, hB, popCov]
  simpa only [sq] using hM1 j

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.1), explicit level.** Let `X₁, …, Xₙ` be
independent centered random vectors in `ℝᵖ` with (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, the `k = 2` part
of (M.2) `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²`, and (E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2`; let `B` be any matrix with
`BBᵀ = Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]` (so `Bη =ᵈ S^Y`), and `log(2p) ≥ 1`. Then for `0 < α ≤ 1` there is
a measurable event `G` with `P(G) ≥ 1 − α` on which, for every rectangle `[a, c]`,
`|P_e(S^{eX} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ compRate b Δₙ^{E1}(α) (log(2p))`, with
`Δₙ^{E1}(α) = covDevLevelExp n p Bₙ α`. Unlike
`HighDimBootstrap.multiplierBootstrap_rect_gaussian_le`, no tail condition on the products
`XᵢⱼXᵢₖ` is assumed. -/
theorem multiplierBootstrap_rect_gaussian_le_of_expMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 0 < Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hlog : 1 ≤ Real.log (2 * p)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ compRate b (covDevLevelExp n p Bn α) (Real.log (2 * p)) :=
  ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev_of_expMoment hn hX hind h0 hBn hE1i hE1 hM22 hα hα1,
    fun _ hω a c => abs_multStat_twoSided_sub_le _ B hb (le_sum_sq_of_popCov B hB hM1)
      (fun j k => by rw [hB]; exact hω j k) hlog a c⟩

/-- Elementary consequences of `r A⁵ b ≤ 1` (`r ≥ 0`, `A, b ≥ 1`), used under (40). -/
lemma bounds_of_mul_pow_five_mul_le_one {r A b : ℝ} (hr0 : 0 ≤ r) (hA1 : 1 ≤ A) (hb : 1 ≤ b)
    (hkey : r * A ^ 5 * b ≤ 1) :
    r * A ^ 5 ≤ 1 ∧ r * A ^ 3 ≤ 1 ∧ r * b ≤ r * A * b ∧ r * A * b ≤ 1 ∧ r * r ≤ r * A * b ∧
      r * b ≤ 1 := by
  have hA0 : 0 ≤ A := by linarith
  have h5 : A ≤ A ^ 5 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 5 := pow_le_pow_right₀ hA1 (by norm_num)
  have h35 : A ^ 3 ≤ A ^ 5 := pow_le_pow_right₀ hA1 (by norm_num)
  have hA5 : 0 ≤ r * A ^ 5 := by positivity
  have e1 : r * A ^ 5 ≤ 1 := (le_mul_of_one_le_right hA5 hb).trans hkey
  have e2 : r * A ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left h35 hr0).trans e1
  have e3 : r * b ≤ r * A * b := by
    have : r * 1 ≤ r * A := mul_le_mul_of_nonneg_left hA1 hr0
    nlinarith
  have e4 : r * A * b ≤ 1 := by
    have : r * A ≤ r * A ^ 5 := mul_le_mul_of_nonneg_left h5 hr0
    have : r * A * b ≤ r * A ^ 5 * b := mul_le_mul_of_nonneg_right this (by linarith)
    linarith
  have e6 : r * b ≤ 1 := e3.trans e4
  have hr1 : r ≤ 1 := by
    have : r * 1 ≤ r * b := mul_le_mul_of_nonneg_left hb hr0
    linarith
  have e5 : r * r ≤ r * A * b := by
    have : r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0
    have : r * 1 ≤ r * b := mul_le_mul_of_nonneg_left hb hr0
    linarith
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- Logarithmic bookkeeping for `covDevLevelExp_le` (`p, n ≥ 1`, `a = log(pn) ≥ 1`,
`b = log(1/α) ≥ 1`). -/
lemma log_mul_div_alpha_bounds {p n α : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hα : 0 < α)
    (ha : 1 ≤ Real.log (p * n)) (hb : 1 ≤ Real.log (1 / α)) :
    Real.log (8 * p ^ 2 / α) ≤ 6 * Real.log (p * n) * Real.log (1 / α)
      ∧ 0 ≤ Real.log (8 * p ^ 2 / α)
      ∧ Real.log (8 * p / α) ≤ 5 * Real.log (p * n) * Real.log (1 / α)
      ∧ 0 ≤ Real.log (8 * p / α)
      ∧ 1 + Real.log (4 / α) ≤ 4 * Real.log (1 / α) ∧ 0 ≤ 1 + Real.log (4 / α)
      ∧ Real.log (2 * p * n) ≤ 2 * Real.log (p * n) ∧ 0 ≤ Real.log (2 * p * n) := by
  set a := Real.log (p * n)
  set b := Real.log (1 / α)
  have hp0 : 0 < p := by linarith
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlp : Real.log p ≤ a := Real.log_le_log hp0 (by nlinarith)
  have hlp0 : 0 ≤ Real.log p := Real.log_nonneg hp
  have hb' : b = -Real.log α := by simp only [b, one_div, Real.log_inv]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hab1 : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have hab2 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have hab3 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have e1 : Real.log (8 * p ^ 2 / α) = Real.log 8 + 2 * Real.log p + b := by
    rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hb']; push_cast; ring
  have e2 : Real.log (8 * p / α) = Real.log 8 + Real.log p + b := by
    rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by norm_num) (by positivity), hb']
    ring
  have e3 : Real.log (4 / α) = Real.log 4 + b := by
    rw [Real.log_div (by norm_num) hα.ne', hb']; ring
  have e4 : Real.log (2 * p * n) = Real.log 2 + a := by
    rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, h8]; linarith
  · rw [e1, h8]; linarith
  · rw [e2, h8]; linarith
  · rw [e2, h8]; linarith
  · rw [e3, h4]; linarith
  · rw [e3, h4]; linarith
  · rw [e4]; linarith
  · rw [e4]; linarith

/-- **The level under [CCK17]'s normalization (40)** (proof of Proposition 4.1, p. 2343): if
`n ≥ 1`, `Bₙ ≥ 1`, `log(pn) ≥ 1`, `log(1/α) ≥ 1` and `Bₙ² log⁵(pn) log²(1/α) ≤ n`, then
`Δₙ^{E1}(α) ≤ 3600 (Bₙ² log(pn) log²(1/α)/n)^{1/2}` (the library's own constant). -/
lemma covDevLevelExp_le (hn : 0 < n) [NeZero p] {Bn α : ℝ} (hB : 1 ≤ Bn) (hα : 0 < α)
    (ha : 1 ≤ Real.log (p * n)) (hb : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    covDevLevelExp n p Bn α
      ≤ 3600 * √(Bn ^ 2 * Real.log (p * n) * Real.log (1 / α) ^ 2 / n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  obtain ⟨hℓ₁, hℓ₁0, hℓ₂, hℓ₂0, hl4, hl40, hL, hL0⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb
  unfold covDevLevelExp bernsteinLevel
  generalize Real.log (8 * p ^ 2 / α) = ℓ₁ at *
  generalize Real.log (8 * p / α) = ℓ₂ at *
  generalize 1 + Real.log (4 / α) = lam at *
  generalize Real.log (2 * p * n) = L at *
  generalize Real.log (p * n) = a at *
  generalize Real.log (1 / α) = b at *
  generalize (n : ℝ) = N at *
  set τ := Bn ^ 2 / N with hτ
  have hτ0 : 0 < τ := by positivity
  set r := √τ with hr
  set A := √a with hA
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_sqrt.2 ha
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hA2 : A ^ 2 = a := Real.sq_sqrt (by linarith)
  have hkey : r * A ^ 5 * b ≤ 1 := by
    have e : (r * A ^ 5 * b) ^ 2 = τ * a ^ 5 * b ^ 2 := by
      rw [mul_pow, mul_pow, hr2, ← pow_mul, show 5 * 2 = 2 * 5 by rfl, pow_mul, hA2]
    have h : (r * A ^ 5 * b) ^ 2 ≤ 1 := by
      rw [e, hτ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hn0]; linarith
    have h0 : 0 ≤ r * A ^ 5 * b := by have : (0 : ℝ) ≤ b := by linarith
                                      positivity
    exact (abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h)).trans' (le_abs_self _)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := bounds_of_mul_pow_five_mul_le_one hr0 hA1 hb hkey
  set T0 := r * A * b with hT0
  have hT0e : √(Bn ^ 2 * a * b ^ 2 / N) = T0 := by
    rw [hT0, show Bn ^ 2 * a * b ^ 2 / N = (r * A * b) ^ 2 by
      rw [mul_pow, mul_pow, hr2, hA2, hτ]; ring]
    exact Real.sqrt_sq (by have : (0 : ℝ) ≤ b := by linarith
                           positivity)
  rw [hT0e]
  have hT00 : 0 ≤ T0 := by have : (0 : ℝ) ≤ b := by linarith
                           positivity
  have hb0 : (0 : ℝ) ≤ b := by linarith
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hBn : Bn / N ≤ τ := by
    rw [hτ]; refine div_le_div_of_nonneg_right ?_ hn0.le
    calc Bn = Bn * 1 := (mul_one _).symm
      _ ≤ Bn * Bn := mul_le_mul_of_nonneg_left hB (by linarith)
      _ = Bn ^ 2 := (sq Bn).symm
  have hsq : ∀ {x c : ℝ}, 0 ≤ c → x ≤ (c * T0) ^ 2 → √x ≤ c * T0 := fun {x c} hc h =>
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
  have hT2 : ∀ c : ℝ, (c * T0) ^ 2 = c ^ 2 * τ * a * b ^ 2 := fun c => by
    rw [hT0, mul_pow, mul_pow, mul_pow, hr2, hA2]; ring
  -- the product part
  have hP1 : √(2 * Bn ^ 2 * ℓ₁ / N) ≤ 4 * T0 := by
    refine hsq (by norm_num) ?_
    rw [hT2, show 2 * Bn ^ 2 * ℓ₁ / N = 2 * τ * ℓ₁ by rw [hτ]; ring]
    have hbb : b ≤ b ^ 2 := le_self_pow₀ hb (by norm_num)
    have : ℓ₁ ≤ 6 * a * b ^ 2 := hℓ₁.trans (by
      rw [mul_assoc, mul_assoc]; gcongr)
    have h0 : 0 ≤ τ * a * b ^ 2 := by positivity
    calc 2 * τ * ℓ₁ ≤ 2 * τ * (6 * a * b ^ 2) := by gcongr
      _ = 12 * (τ * a * b ^ 2) := by ring
      _ ≤ 4 ^ 2 * (τ * a * b ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hP2 : 2 * (2 * Bn * L) ^ 2 * ℓ₁ / N ≤ 192 * T0 := by
    have e : 2 * (2 * Bn * L) ^ 2 * ℓ₁ / N = 8 * τ * L ^ 2 * ℓ₁ := by rw [hτ]; ring
    rw [e]
    have h1 : L ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have h2 : 8 * τ * L ^ 2 * ℓ₁ ≤ 8 * τ * (2 * a) ^ 2 * (6 * a * b) := by gcongr
    have h3 : 8 * τ * (2 * a) ^ 2 * (6 * a * b) = 192 * T0 * (r * A ^ 5) := by
      rw [hT0, ← hr2, ← hA2]; ring
    have h4 : 192 * T0 * (r * A ^ 5) ≤ 192 * T0 * 1 := by gcongr
    linarith
  have hP3 : (2 * Bn * lam) ^ 2 / N ≤ 64 * T0 := by
    have e : (2 * Bn * lam) ^ 2 / N = 4 * τ * lam ^ 2 := by rw [hτ]; ring
    rw [e]
    have h1 : lam ^ 2 ≤ (4 * b) ^ 2 := pow_le_pow_left₀ hl40 hl4 2
    have h2 : 4 * τ * (4 * b) ^ 2 = 64 * (r * b) * (r * b) := by rw [← hr2]; ring
    have h3 : (r * b) * (r * b) ≤ T0 * 1 := mul_le_mul f3 f6 (by positivity) hT00
    have : 4 * τ * lam ^ 2 ≤ 4 * τ * (4 * b) ^ 2 := by gcongr
    linarith
  have hP4 : 8 * Bn ^ 2 / N ≤ 8 * T0 := by
    have e : 8 * Bn ^ 2 / N = 8 * (r * r) := by rw [← sq, hr2, hτ]; ring
    rw [e]; linarith
  -- the coordinate part
  have hQ1 : √(2 * (4 * Bn ^ 2) * ℓ₂ / N) ≤ 7 * T0 := by
    refine hsq (by norm_num) ?_
    rw [hT2, show 2 * (4 * Bn ^ 2) * ℓ₂ / N = 8 * τ * ℓ₂ by rw [hτ]; ring]
    have hbb : b ≤ b ^ 2 := le_self_pow₀ hb (by norm_num)
    have : ℓ₂ ≤ 5 * a * b ^ 2 := hℓ₂.trans (by
      rw [mul_assoc, mul_assoc]; gcongr)
    have h0 : 0 ≤ τ * a * b ^ 2 := by positivity
    calc 8 * τ * ℓ₂ ≤ 8 * τ * (5 * a * b ^ 2) := by gcongr
      _ = 40 * (τ * a * b ^ 2) := by ring
      _ ≤ 7 ^ 2 * (τ * a * b ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hQ2 : 2 * (2 * Bn * L) * ℓ₂ / N ≤ 40 * T0 := by
    have e : 2 * (2 * Bn * L) * ℓ₂ / N = 4 * (Bn / N) * L * ℓ₂ := by ring
    rw [e]
    have h2 : 4 * (Bn / N) * L * ℓ₂ ≤ 4 * τ * (2 * a) * (5 * a * b) := by gcongr
    have h3 : 4 * τ * (2 * a) * (5 * a * b) = 40 * T0 * (r * A ^ 3) := by
      rw [hT0, ← hr2, ← hA2]; ring
    have h4 : 40 * T0 * (r * A ^ 3) ≤ 40 * T0 * 1 := by gcongr
    linarith
  have hQ3 : 2 * Bn * lam / N ≤ 8 * T0 := by
    have e : 2 * Bn * lam / N = 2 * (Bn / N) * lam := by ring
    rw [e]
    have h1 : 2 * (Bn / N) * lam ≤ 2 * τ * (4 * b) := by gcongr
    have h2 : 2 * τ * (4 * b) = 8 * (r * b) * r := by rw [← hr2]; ring
    have hr1 : r ≤ 1 := by
      have : r * 1 ≤ r * b := mul_le_mul_of_nonneg_left hb hr0
      linarith
    have h3 : (r * b) * r ≤ T0 * 1 := mul_le_mul f3 hr1 hr0 hT00
    linarith
  have hQ4 : 2 * Bn / N ≤ 2 * T0 := by
    have h : Bn / N ≤ r * r := by rw [← sq, hr2]; exact hBn
    have e : 2 * Bn / N = 2 * (Bn / N) := by ring
    rw [e]; linarith
  set c := √(2 * (4 * Bn ^ 2) * ℓ₂ / N) + 2 * (2 * Bn * L) * ℓ₂ / N + 2 * Bn * lam / N
    + 2 * Bn / N
  have hc : c ≤ 57 * T0 := by linarith
  have hc0 : 0 ≤ c := by
    have : 0 ≤ √(2 * (4 * Bn ^ 2) * ℓ₂ / N) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * (2 * Bn * L) * ℓ₂ / N := by positivity
    have : 0 ≤ 2 * Bn * lam / N := by positivity
    have : 0 ≤ 2 * Bn / N := by positivity
    linarith
  have hc2 : c ^ 2 ≤ 3249 * T0 := by
    calc c ^ 2 ≤ (57 * T0) ^ 2 := pow_le_pow_left₀ hc0 hc 2
      _ = 3249 * T0 * T0 := by ring
      _ ≤ 3249 * T0 * 1 := by gcongr
      _ = _ := by ring
  linarith

/-- [CCK17]'s rate `D_n^{(1)}(α) = (Bₙ² log⁵(pn) log²(1/α)/n)^{1/6}` (p. 2319). -/
noncomputable def bootRateExp (n p : ℕ) (Bn α : ℝ) : ℝ :=
  (Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 / n) ^ (1 / 6 : ℝ)

/-- The constant of Corollary 4.2 under (E.1) (the library's own explicit function of `b`). -/
noncomputable def multBootConstExp (b : ℝ) : ℝ :=
  max 1 ((stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ))

lemma compRateConst_nonneg : 0 ≤ stepC₂ / 2 + stepC₁ + 2 := by
  have := stepC₁_nonneg; have := stepC₂_nonneg; positivity

/-- `((√(2ℓ) + 2)/√b)² ≤ 12ℓ/b` for `ℓ ≥ 1`, `b > 0`. -/
lemma compRate_factor_le {b ℓ : ℝ} (hb : 0 < b) (hℓ : 1 ≤ ℓ) :
    ((√(2 * ℓ) + 2) / √b) ^ 2 ≤ 12 * ℓ / b := by
  rw [div_pow, Real.sq_sqrt hb.le]
  refine div_le_div_of_nonneg_right ?_ hb.le
  set y := √ℓ with hy
  have hy1 : 1 ≤ y := Real.one_le_sqrt.2 hℓ
  have hy2 : y ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have h2 : √(2 * ℓ) = √2 * y := Real.sqrt_mul (by norm_num) ℓ
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2, ← hy2]
  have e : (√2 * y + 2) ^ 2 = √2 ^ 2 * y ^ 2 + 4 * √2 * y + 4 := by ring
  rw [e, hs22]
  have h3 : 4 * √2 * y ≤ 6 * y ^ 2 := by
    have : 4 * √2 * y ≤ 4 * (3 / 2) * y := by gcongr
    nlinarith
  nlinarith

/-- **From the level to the rate** under (40): `compRate b Δₙ^{E1}(α) (log 2p)
≤ c (172800/b)^{1/3} D_n^{(1)}(α)`, with `c = stepC₂/2 + stepC₁ + 2`. -/
lemma compRate_covDevLevelExp_le (hn : 0 < n) [NeZero p] {b Bn α : ℝ} (hb : 0 < b)
    (hB : 1 ≤ Bn) (hα : 0 < α) (hp : 1 ≤ Real.log p) (hb' : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    compRate b (covDevLevelExp n p Bn α) (Real.log (2 * p))
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (172800 / b) ^ (1 / 3 : ℝ) * bootRateExp n p Bn α := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlpn : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have ha : 1 ≤ Real.log (p * n) := hp.trans hlpn
  set a := Real.log (p * n)
  set b'' := Real.log (1 / α)
  set ℓ := Real.log (2 * p)
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓ : ℓ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0.ne'
  have hℓ1 : 1 ≤ ℓ := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hℓa : ℓ ≤ 2 * a := by linarith
  -- nonnegativity of the level
  obtain ⟨-, hℓ₁0, -, hℓ₂0, -, hl40, -, hL0⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb'
  set Δ := covDevLevelExp n p Bn α with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, covDevLevelExp, bernsteinLevel]
    have : 0 ≤ √(2 * Bn ^ 2 * Real.log (8 * p ^ 2 / α) / n) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * (2 * Bn * Real.log (2 * p * n)) ^ 2 * Real.log (8 * p ^ 2 / α) / n := by
      positivity
    have : 0 ≤ (2 * Bn * (1 + Real.log (4 / α))) ^ 2 / n := by positivity
    have : 0 ≤ 8 * Bn ^ 2 / n := by positivity
    have : 0 ≤ (bernsteinLevel n (2 * Bn * Real.log (2 * p * n)) (4 * Bn ^ 2)
      (Real.log (8 * p / α)) + 2 * Bn * (1 + Real.log (4 / α)) / n + 2 * Bn / n) ^ 2 :=
      sq_nonneg _
    linarith
  have hΔle := covDevLevelExp_le hn hB hα ha hb' h40
  set x := Bn ^ 2 * a ^ 5 * b'' ^ 2 / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hT : a ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n) = √x := by
    rw [hx, show Bn ^ 2 * a ^ 5 * b'' ^ 2 / n = (a ^ 2) ^ 2 * (Bn ^ 2 * a * b'' ^ 2 / n) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hinner : ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ ≤ 172800 / b * √x := by
    have hf := compRate_factor_le hb hℓ1
    have hT0 : 0 ≤ √(Bn ^ 2 * a * b'' ^ 2 / n) := Real.sqrt_nonneg _
    calc ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ
        ≤ 12 * ℓ / b * (3600 * √(Bn ^ 2 * a * b'' ^ 2 / n)) * ℓ := by gcongr
      _ = 43200 / b * ℓ ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n) := by ring
      _ ≤ 43200 / b * (2 * a) ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n) := by
          gcongr
      _ = 172800 / b * (a ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n)) := by ring
      _ = 172800 / b * √x := by rw [hT]
  have hD : bootRateExp n p Bn α = x ^ (1 / 6 : ℝ) := rfl
  have hroot : (172800 / b * √x) ^ (1 / 3 : ℝ) = (172800 / b) ^ (1 / 3 : ℝ) *
      bootRateExp n p Bn α := by
    rw [hD, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx0]
    norm_num
  have hK0 : 0 ≤ ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ := by positivity
  calc compRate b Δ ℓ
      = (stepC₂ / 2 + stepC₁ + 2) * (((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ) ^ (1 / 3 : ℝ) := rfl
    _ ≤ (stepC₂ / 2 + stepC₁ + 2) * (172800 / b * √x) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK0 hinner (by norm_num))
          compRateConst_nonneg
    _ = _ := by rw [hroot]; ring

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.1), in the paper's form.** Let `X₁, …, Xₙ` be
independent centered random vectors in `ℝᵖ` satisfying (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, the `k = 2`
part of (M.2) `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₙ²` and (E.1) `E e^{|Xᵢⱼ|/Bₙ} ≤ 2`, with `Bₙ ≥ 1` and
`log p ≥ 1`; let `B` be any matrix with `BBᵀ = Σ = n⁻¹ ∑ᵢ E[XᵢXᵢᵀ]` (so that `Bη =ᵈ S^Y`). Then
for every `α ∈ (0, e⁻¹)` there is a measurable event `G` with `P(G) ≥ 1 − α` on which, for every
rectangle `[a, c]` (closed rectangles with finite endpoints, target `Bη`),
`|P_e(S^{eX} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ C(b) D_n^{(1)}(α)`,
`D_n^{(1)}(α) = (Bₙ² log⁵(pn) log²(1/α)/n)^{1/6}`, `C(b) = multBootConstExp b`. That is,
`ρ^{MB}_n(A^{re}) ≤ C D_n^{(1)}(α)` with probability at least `1 − α`. The `k = 1` part of (M.2)
is not used. For endpoints in `[−∞, ∞]` see
`HighDimRectExtended.multiplierBootstrap_rect_extRect_of_expMoment`. -/
theorem multiplierBootstrap_rect_of_expMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 1 ≤ Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ multBootConstExp b * bootRateExp n p Bn α := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hb' : 1 ≤ Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
    have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
    rw [Real.log_exp] at this
    linarith
  have hlog : 1 ≤ Real.log (2 * p) :=
    hp.trans (Real.log_le_log hp0 (by linarith))
  have hC1 : 1 ≤ multBootConstExp b := le_max_left _ _
  by_cases h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n
  · obtain ⟨G, hGm, hPG, hGb⟩ :=
      multiplierBootstrap_rect_gaussian_le_of_expMoment hn hX hind h0 B hB hb
      hM1 (by linarith : (0 : ℝ) < Bn) hE1i hE1 hM22 hlog hα hα1
    refine ⟨G, hGm, hPG, fun ω hω a c => (hGb ω hω a c).trans ?_⟩
    refine (compRate_covDevLevelExp_le hn hb hBn hα hp hb' h40).trans ?_
    have ha0 : 0 ≤ Real.log (p * n) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
      exact Real.log_nonneg (by nlinarith)
    have hD : 0 ≤ bootRateExp n p Bn α := Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
      (sq_nonneg _) (pow_nonneg ha0 5)) (sq_nonneg _)) hn0.le) _
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD
  · refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ a c => ?_⟩
    have hD : 1 ≤ bootRateExp n p Bn α := by
      unfold bootRateExp
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hn0]; linarith [not_le.1 h40]
    have h1 : |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [measureReal_nonneg (μ := gaussPi (Fin n))
          (s := {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j
            ∧ multStat (fun i => X i ω) e j ≤ c j}),
          measureReal_le_one (μ := gaussPi κ)
            (s := {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j})]
      · linarith [measureReal_nonneg (μ := gaussPi κ)
          (s := {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}),
          measureReal_le_one (μ := gaussPi (Fin n))
            (s := {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j
              ∧ multStat (fun i => X i ω) e j ≤ c j})]
    calc _ ≤ 1 := h1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := mul_le_mul hC1 hD zero_le_one (by linarith)

/-- **[CCK17], Proposition 2.1 (E.1) + Corollary 4.2 (E.1) for hyperrectangles, without a
product condition.** The setting of `HighDimBootstrap.multiplierBootstrap_rect_prod_of_expMoment`
(`X₁, …, Xₙ, Y₁, …, Yₙ, W₁, …, Wₙ` independent, `Xᵢ` centered, `Yᵢ` centered Gaussian with the
covariance of `Xᵢ`, `Wᵢ =ᵈ Yᵢ`; (M.1), the `k = 1` part of (M.2), (E.1), `log p ≥ 1`, and `B` any
matrix with `BBᵀ = Σ`), with that theorem's Bernstein condition on the products `XᵢⱼXᵢₖ`
replaced by the `k = 2` part of (M.2), `n⁻¹ ∑ᵢ E Xᵢⱼ⁴ ≤ Bₘ²`. Then for `0 < α ≤ 1` there is a
measurable event `G` with `P(G) ≥ 1 − α` on which, for all rectangles,
`|P(S^X ∈ [a, c]) − P_e(S^{eX} ∈ [a, c])|
  ≤ C₁(b) (Bₘ² log⁷(pn)/n)^{1/6} + compRate b Δₙ^{E1}(α) (log(2p))`,
`Δₙ^{E1}(α) = covDevLevelExp n p Bₘ α`. -/
theorem multiplierBootstrap_rect_prod_of_expMoment [NeZero p] (hn : 0 < n)
    {X Y W : Fin n → Ω → Fin p → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun k : Fin 3 × Fin n => ![X, Y, W] k.1 k.2) P)
    (hG : ∀ i, HasGaussianLaw (Y i) P) (hlawW : ∀ i, P.map (W i) = P.map (Y i))
    (hX1 : ∀ i j, ∫ ω, X i ω j ∂P = 0) (hY1 : ∀ i j, ∫ ω, Y i ω j ∂P = 0)
    (hYY : ∀ i j k, ∫ ω, Y i ω j * Y i ω k ∂P = ∫ ω, X i ω j * X i ω k ∂P)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bm : ℝ} (hBm : 0 < Bm) (hM2 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, |X i ω j| ^ 3 ∂P ≤ Bm)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bm ^ 2)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bm)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bm) ∂P ≤ 2) (hp : 1 ≤ Real.log p)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |P.real {ω' | ∀ j, a j ≤ normSum X ω' j ∧ normSum X ω' j ≤ c j}
        - (gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}|
        ≤ rectCLTConstExp b * (Bm ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ)
          + compRate b (covDevLevelExp n p Bm α) (Real.log (2 * p)) := by
  have hindX : iIndepFun X P :=
    hind.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hindY := iIndepFun_Y_of_vecXYW hind
  have hBY : ∀ j k, (B * B.transpose) j k = (n : ℝ)⁻¹ * ∑ i, ∫ ω, Y i ω j * Y i ω k ∂P :=
    fun j k => by rw [hB, popCov]; simp only [hYY]
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hlog : 1 ≤ Real.log (2 * p) := hp.trans (Real.log_le_log hp' (by linarith))
  obtain ⟨G, hGm, hPG, hGb⟩ :=
      multiplierBootstrap_rect_gaussian_le_of_expMoment hn hX hindX hX1 B hB hb
    hM1 hBm hE1i hE1 hM22 hlog hα hα1
  refine ⟨G, hGm, hPG, fun ω hω a c => ?_⟩
  have h1 : |P.real {ω' | ∀ j, a j ≤ normSum X ω' j ∧ normSum X ω' j ≤ c j}
      - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
      ≤ rectCLTConstExp b * (Bm ^ 2 * Real.log (p * n) ^ 7 / n) ^ (1 / 6 : ℝ) := by
    rw [← measureReal_normSum_rect_eq hY hindY hG hY1 B hBY a c]
    exact abs_rect_sub_le_of_expMoment hX hY hW hind hG hlawW hX1 hY1 hYY hb hM1 hBm hM2 hE1i hE1
      hp a c
  have h2 := hGb ω hω a c
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

end Cor42E1

/-! ### The exceedance sum and the truncation bias under (E.2) -/

section PolyCase

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov's inequality in the form of (E.2): if `E (‖V‖/B)^q ≤ 2` (`B, q, s > 0`), then
`P(‖V‖ > s) ≤ 2 (B/s)^q`. -/
lemma measure_lt_norm_le_of_rpow {V : Ω → Fin p → ℝ} {B q s : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hs : 0 < s) (hi : Integrable (fun ω => (‖V ω‖ / B) ^ q) P)
    (h2 : ∫ ω, (‖V ω‖ / B) ^ q ∂P ≤ 2) :
    P {ω | s < ‖V ω‖} ≤ ENNReal.ofReal (2 * (B / s) ^ q) := by
  have hsB : 0 < (s / B) ^ q := Real.rpow_pos_of_pos (by positivity) q
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => Real.rpow_nonneg (by positivity) q) hi ((s / B) ^ q)
  have hsub : {ω | s < ‖V ω‖} ⊆ {ω | (s / B) ^ q ≤ (‖V ω‖ / B) ^ q} := fun ω hω =>
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (le_of_lt hω) hB.le) hq.le
  have hR : P.real {ω | (s / B) ^ q ≤ (‖V ω‖ / B) ^ q} ≤ 2 * (B / s) ^ q := by
    have e : (B / s) ^ q = ((s / B) ^ q)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [e, ← div_eq_mul_inv, le_div_iff₀ hsB]
    linarith
  calc P {ω | s < ‖V ω‖} ≤ P {ω | (s / B) ^ q ≤ (‖V ω‖ / B) ^ q} := measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (s / B) ^ q ≤ (‖V ω‖ / B) ^ q}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hR

/-- **The exceedance sum under (E.2)** (the library's replacement for the Fuk–Nagaev part of
[CCK17], Lemma E.2(ii), p. 2339): for independent `Xᵢ` with `E (‖Xᵢ‖/B)^q ≤ 2` and
`0 < s`, `0 < r`, `P(W_s > r) ≤ (2n (B/s)^q)² + 2n (B/r)^q`. Indeed `W_s > r` forces either two
indices with `‖Xᵢ‖ > s` (pairwise independence) or one index with `‖Xᵢ‖ > r`. -/
theorem measure_lt_exceedSum_le_of_rpow {X : Fin n → Ω → Fin p → ℝ}
    (hind : iIndepFun X P) {B q : ℝ} (hB : 0 < B) (hq : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    P {ω | r < exceedSum X s ω}
      ≤ ENNReal.ofReal ((2 * n * (B / s) ^ q) ^ 2 + 2 * n * (B / r) ^ q) := by
  set S : Set (Fin p → ℝ) := {x | s < ‖x‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  set A : Fin n → Set Ω := fun i => X i ⁻¹' S
  set R : Fin n → Set Ω := fun i => {ω | r < ‖X i ω‖}
  have hsub : {ω | r < exceedSum X s ω}
      ⊆ (⋃ i, ⋃ i' ∈ Finset.univ.erase i, A i ∩ A i') ∪ ⋃ i, R i := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_inter_iff, Finset.mem_erase,
      Finset.mem_univ, and_true] at hcon
    obtain ⟨h2, h1⟩ := hcon
    have hR' : ∀ i, ‖X i ω‖ ≤ r := fun i => by have := h1 i; simpa [R] using this
    have hle : exceedSum X s ω ≤ r := by
      by_cases hex : ∃ i, s < ‖X i ω‖
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [exceedSum, Finset.sum_eq_single i₀]
        · calc S.indicator (fun x => ‖x‖) (X i₀ ω) ≤ ‖X i₀ ω‖ := by
                simp only [S, Set.indicator]; split_ifs <;> simp
            _ ≤ r := hR' i₀
        · intro i _ hi
          rw [Set.indicator_of_notMem]
          intro hmem
          exact h2 i₀ i hi ⟨hi₀, hmem⟩
        · simp
      · simp only [not_exists, not_lt] at hex
        rw [exceedSum, Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem
          (show X i ω ∉ S from not_lt.2 (hex i)) _]
        exact hr.le
    exact absurd hω (not_lt.2 hle)
  have hA : ∀ i, P (A i) ≤ ENNReal.ofReal (2 * (B / s) ^ q) := fun i =>
    measure_lt_norm_le_of_rpow hB hq hs (hE2i i) (hE2 i)
  have hRi : ∀ i, P (R i) ≤ ENNReal.ofReal (2 * (B / r) ^ q) := fun i =>
    measure_lt_norm_le_of_rpow hB hq hr (hE2i i) (hE2 i)
  have hpair : ∀ i, ∀ i' ∈ Finset.univ.erase i, P (A i ∩ A i') = P (A i) * P (A i') :=
    fun i i' hi' => (hind.indepFun (Finset.ne_of_mem_erase hi').symm).measure_inter_preimage_eq_mul
      _ _ hS hS
  set a := ENNReal.ofReal (2 * (B / s) ^ q)
  have hsum : ∑ i, P (A i) ≤ n * a := by
    calc ∑ i, P (A i) ≤ ∑ _i : Fin n, a := Finset.sum_le_sum fun i _ => hA i
      _ = n * a := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : P (⋃ i, ⋃ i' ∈ Finset.univ.erase i, A i ∩ A i') ≤ (n * a) ^ 2 := by
    calc _ ≤ ∑ i, P (⋃ i' ∈ Finset.univ.erase i, A i ∩ A i') := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ∑ i' ∈ Finset.univ.erase i, P (A i ∩ A i') :=
          Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
      _ = ∑ i, ∑ i' ∈ Finset.univ.erase i, P (A i) * P (A i') :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' hi' => hpair i i' hi'
      _ ≤ ∑ i, ∑ i', P (A i) * P (A i') :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = (∑ i, P (A i)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (n * a) ^ 2 := by gcongr
  have h2 : P (⋃ i, R i) ≤ n * ENNReal.ofReal (2 * (B / r) ^ q) := by
    calc _ ≤ ∑ i, P (R i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * (B / r) ^ q) := Finset.sum_le_sum fun i _ => hRi i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfin : (n * a) ^ 2 + n * ENNReal.ofReal (2 * (B / r) ^ q)
      = ENNReal.ofReal ((2 * n * (B / s) ^ q) ^ 2 + 2 * n * (B / r) ^ q) := by
    have h0 : 0 ≤ (B / s) ^ q := Real.rpow_nonneg (by positivity) q
    have h0' : 0 ≤ (B / r) ^ q := Real.rpow_nonneg (by positivity) q
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity),
      show 2 * (n : ℝ) * (B / s) ^ q = n * (2 * (B / s) ^ q) by ring,
      show 2 * (n : ℝ) * (B / r) ^ q = n * (2 * (B / r) ^ q) by ring,
      ENNReal.ofReal_mul (p := (n : ℝ)) (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (p := (n : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc _ ≤ P ((⋃ i, ⋃ i' ∈ Finset.univ.erase i, A i ∩ A i') ∪ ⋃ i, R i) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ (n * a) ^ 2 + n * ENNReal.ofReal (2 * (B / r) ^ q) := add_le_add h1 h2
    _ = _ := hfin

/-- Pointwise: if `0 < s < ‖x‖`, `B > 0` and `m ≤ q`, then
`‖x‖^m ≤ B^m (B/s)^{q-m} (‖x‖/B)^q`. -/
lemma norm_rpow_le_of_lt {B s q m : ℝ} (hB : 0 < B) (hs : 0 < s) (hmq : m ≤ q)
    {x : Fin p → ℝ} (hx : s < ‖x‖) :
    ‖x‖ ^ m ≤ B ^ m * (B / s) ^ (q - m) * (‖x‖ / B) ^ q := by
  have hxpos : 0 < ‖x‖ := hs.trans hx
  set u := ‖x‖ / B
  set v := s / B
  have hv : 0 < v := by positivity
  have hvu : v ≤ u := div_le_div_of_nonneg_right hx.le hB.le
  have hu : 0 < u := hv.trans_le hvu
  have e1 : ‖x‖ = B * u := by simp only [u]; field_simp
  have e2 : u ^ m = u ^ q * u ^ (m - q) := by
    rw [← Real.rpow_add hu]; ring_nf
  have e3 : (B / s) ^ (q - m) = v ^ (m - q) := by
    rw [show m - q = -(q - m) by ring, Real.rpow_neg hv.le, ← Real.inv_rpow hv.le]
    simp only [v, inv_div]
  have h4 : u ^ (m - q) ≤ v ^ (m - q) := Real.rpow_le_rpow_of_nonpos hv hvu (by linarith)
  rw [e1, Real.mul_rpow hB.le hu.le, e2, e3]
  have : 0 ≤ u ^ q := Real.rpow_nonneg hu.le q
  have : 0 ≤ B ^ m := Real.rpow_nonneg hB.le m
  calc B ^ m * (u ^ q * u ^ (m - q)) ≤ B ^ m * (u ^ q * v ^ (m - q)) := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
/-- The truncation bias under (E.2): if `0 ≤ f(x) ≤ κ (‖x‖/B)^q` whenever `‖x‖ > s`, then
`n⁻¹ ∑ᵢ E[f(Xᵢ) 1{‖Xᵢ‖ > s}] ≤ 2κ`. -/
lemma truncBias_le_of_rpow (hn : 0 < n) {X : Fin n → Ω → Fin p → ℝ} {B q : ℝ} (hB : 0 < B)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2) {s κ : ℝ} (hκ : 0 ≤ κ)
    {f : (Fin p → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x : Fin p → ℝ, s < ‖x‖ → f x ≤ κ * (‖x‖ / B) ^ q) :
    (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator f (X i ω) ∂P ≤ 2 * κ := by
  refine inv_mul_sum_le_of_forall_le hn fun i => ?_
  have hpt : ∀ x : Fin p → ℝ, {x : Fin p → ℝ | s < ‖x‖}.indicator f x
      ≤ κ * (‖x‖ / B) ^ q := fun x => by
    by_cases hx : s < ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin p → ℝ | s < ‖x‖} from hx)]; exact hf x hx
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin p → ℝ | s < ‖x‖} from hx)]
      have : 0 ≤ (‖x‖ / B) ^ q := Real.rpow_nonneg (by positivity) q
      positivity
  calc ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator f (X i ω) ∂P
      ≤ ∫ ω, κ * (‖X i ω‖ / B) ^ q ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun x _ => hf0 x) _)
          ((hE2i i).const_mul κ) (ae_of_all _ fun ω => hpt (X i ω))
    _ = κ * ∫ ω, (‖X i ω‖ / B) ^ q ∂P := integral_const_mul _ _
    _ ≤ κ * 2 := by gcongr; exact hE2 i
    _ = 2 * κ := by ring

end PolyCase

/-! ### High-probability bound on `Δ̂` under (E.2) -/

section CovDevE2

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The truncation level `s = B (4n/√α)^{1/q}` under (E.2) (the library's own choice). -/
noncomputable def truncLevelPoly (n : ℕ) (B q α : ℝ) : ℝ := B * (4 * n / √α) ^ (1 / q)

/-- The envelope level `r = B (8n/α)^{1/q}` under (E.2) (the library's own choice). -/
noncomputable def envLevelPoly (n : ℕ) (B q α : ℝ) : ℝ := B * (8 * n / α) ^ (1 / q)

/-- The explicit deviation level of `Δ̂` under (E.2) and (M.2) at confidence `1 − α` (the
library's own): with `s = truncLevelPoly n B q α`, `r = envLevelPoly n B q α`,
`Δₙ^{E2}(α) = (t₁ + r²/n + 2B²(B/s)^{q-2}) + (t₂ + r/n + 2B(B/s)^{q-1})²`, where
`t₁ = bernsteinLevel n s² B² (log(8p²/α))`, `t₂ = bernsteinLevel n s (3B²) (log(8p/α))`. -/
noncomputable def covDevLevelPoly (n p : ℕ) (B q α : ℝ) : ℝ :=
  (bernsteinLevel n (truncLevelPoly n B q α ^ 2) (B ^ 2) (Real.log (8 * p ^ 2 / α))
      + envLevelPoly n B q α ^ 2 / n + 2 * (B ^ 2 * (B / truncLevelPoly n B q α) ^ (q - 2)))
    + (bernsteinLevel n (truncLevelPoly n B q α) (3 * B ^ 2) (Real.log (8 * p / α))
      + envLevelPoly n B q α / n + 2 * (B * (B / truncLevelPoly n B q α) ^ (q - 1))) ^ 2

/-- `(B/(B y^{1/q}))^q = y⁻¹` for `B, y > 0`, `q ≠ 0`. -/
lemma div_mul_rpow_inv_rpow {B y q : ℝ} (hB : 0 < B) (hy : 0 < y) (hq : q ≠ 0) :
    (B / (B * y ^ (1 / q))) ^ q = y⁻¹ := by
  rw [div_mul_cancel_left₀ hB.ne', Real.inv_rpow (by positivity), one_div,
    Real.rpow_inv_rpow hy.le hq]

/-- `u² ≤ 1 + u^q` for `u ≥ 0`, `q ≥ 2`. -/
lemma sq_le_one_add_rpow {u q : ℝ} (hu : 0 ≤ u) (hq : 2 ≤ q) : u ^ 2 ≤ 1 + u ^ q := by
  rcases le_or_gt u 1 with h | h
  · have : u ^ 2 ≤ 1 := pow_le_one₀ hu h
    have : 0 ≤ u ^ q := Real.rpow_nonneg hu q
    linarith
  · have : u ^ (2 : ℝ) ≤ u ^ q := Real.rpow_le_rpow_of_exponent_le h.le hq
    rw [Real.rpow_two] at this
    linarith

/-- The coordinate second moments under (E.2): `n⁻¹ ∑ᵢ E Xᵢⱼ² ≤ 3B²` (for `q ≥ 2`). -/
lemma lintegral_sq_le_of_rpow {X : Fin n → Ω → Fin p → ℝ} {B q : ℝ} (hB : 0 < B) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2) (j : Fin p) :
    ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (3 * B ^ 2) := by
  have hi : ∀ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (3 * B ^ 2) := fun i => by
    have hint : Integrable (fun ω => B ^ 2 * (1 + (‖X i ω‖ / B) ^ q)) P :=
      ((integrable_const 1).add (hE2i i)).const_mul _
    have hpt : ∀ ω, ‖X i ω j‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2 * (1 + (‖X i ω‖ / B) ^ q)) :=
      fun ω => by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |X i ω j| ^ 2 ≤ ‖X i ω‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ _) 2
        have h2 : ‖X i ω‖ ^ 2 = B ^ 2 * (‖X i ω‖ / B) ^ 2 := by field_simp
        have h3 := sq_le_one_add_rpow (div_nonneg (norm_nonneg (X i ω)) hB.le) hq
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2 * (1 + (‖X i ω‖ / B) ^ q)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ ω, B ^ 2 * (1 + (‖X i ω‖ / B) ^ q) ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => by
            have : 0 ≤ (‖X i ω‖ / B) ^ q := Real.rpow_nonneg (by positivity) q
            positivity)).symm
      _ ≤ ENNReal.ofReal (3 * B ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add (integrable_const 1) (hE2i i)]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          have := hE2 i
          nlinarith [sq_nonneg B]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 2 ∂P
      ≤ ((n : ℝ≥0∞))⁻¹ * ∑ _i : Fin n, ENNReal.ofReal (3 * B ^ 2) := by gcongr with i; exact hi i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.inv_mul_cancel_left (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)]

/-- **The event `{Δ̂ ≤ Δₙ^{E2}(α)}` has probability at least `1 − α` under (E.2) and (M.2)**
(the library's form of [CCK17], proof of Proposition 4.1, case (E.2), p. 2344, which uses
Lemmas E.1 and E.2(ii)). Let `X₁, …, Xₙ` be independent centered random vectors in `ℝᵖ` with
(E.2) `E (maxⱼ |Xᵢⱼ|/B)^q ≤ 2` for some `q ≥ 2` and the `k = 2` part of (M.2),
`n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ B²` (lower integrals). Then for `0 < α ≤ 1`,
`P(max_{j,k} |Σ̂ⱼₖ − Σⱼₖ| ≤ covDevLevelPoly n p B q α) ≥ 1 − α`. -/
theorem one_sub_le_measureReal_empCov_dev_of_polyMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0) {B q : ℝ} (hB : 0 < B) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / B) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / B) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (B ^ 2))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ P.real {ω | ∀ j k,
      |empCov (fun i => X i ω) j k - popCov P X j k| ≤ covDevLevelPoly n p B q α} := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hq0 : 0 < q := by linarith
  set s := truncLevelPoly n B q α with hs
  set r := envLevelPoly n B q α with hr
  have hsα : 0 < √α := Real.sqrt_pos.2 hα
  have hs0 : 0 < s := by rw [hs, truncLevelPoly]; positivity
  have hr0 : 0 < r := by rw [hr, envLevelPoly]; positivity
  have hBs : (B / s) ^ q = √α / (4 * n) := by
    rw [hs, truncLevelPoly, div_mul_rpow_inv_rpow hB (by positivity) hq0.ne', inv_div]
  have hBr : (B / r) ^ q = α / (8 * n) := by
    rw [hr, envLevelPoly, div_mul_rpow_inv_rpow hB (by positivity) hq0.ne', inv_div]
  set ℓ₁ := Real.log (8 * p ^ 2 / α)
  set ℓ₂ := Real.log (8 * p / α)
  have hℓ₁ : 0 < ℓ₁ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  have hℓ₂ : 0 < ℓ₂ := Real.log_pos (by rw [lt_div_iff₀ hα]; nlinarith)
  set t₁ := bernsteinLevel n (s ^ 2) (B ^ 2) ℓ₁
  set t₂ := bernsteinLevel n s (3 * B ^ 2) ℓ₂
  have ht₁ : 0 < t₁ :=
    bernsteinLevel_pos hn (sq_nonneg s) (by positivity : (0 : ℝ) < B ^ 2) hℓ₁
  have ht₂ : 0 < t₂ :=
    bernsteinLevel_pos hn hs0.le (by positivity : (0 : ℝ) < 3 * B ^ 2) hℓ₂
  -- moment facts
  have hsq : ∀ i j, Integrable (fun ω => |X i ω j| ^ 2) P := fun i j =>
    (((integrable_const 1).add (hE2i i)).const_mul (B ^ 2)).mono' (by have := hX i; fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : |X i ω j| ^ 2 ≤ ‖X i ω‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm _ _) 2
        have h2 : ‖X i ω‖ ^ 2 = B ^ 2 * (‖X i ω‖ / B) ^ 2 := by field_simp
        have h3 := sq_le_one_add_rpow (div_nonneg (norm_nonneg (X i ω)) hB.le) hq
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have hi1 : ∀ i j, Integrable (fun ω => X i ω j) P := fun i j =>
    ((integrable_const 1).add (hsq i j)).mono' (by have := hX i; fun_prop)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        show |X i ω j| ≤ 1 + |X i ω j| ^ 2
        nlinarith [abs_nonneg (X i ω j), sq_nonneg (|X i ω j| - 1)])
  have hi2 : ∀ i j k, Integrable (fun ω => X i ω j * X i ω k) P := fun i j k =>
    integrable_mul_of_sq (by have := hX i; fun_prop) (by have := hX i; fun_prop)
      (hsq i j) (hsq i k)
  have hβ₁ : ∀ j k, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j * x k|) (X i ω) ∂P ≤ 2 * (B ^ 2 * (B / s) ^ (q - 2)) := fun j k => by
    refine truncBias_le_of_rpow hn hB hE2i hE2 (by positivity) (fun x => abs_nonneg _)
      fun x hx => ?_
    have h := norm_rpow_le_of_lt (m := 2) hB hs0 hq hx
    rw [Real.rpow_two, Real.rpow_two] at h
    calc |x j * x k| ≤ ‖x‖ ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (abs_coord_le_norm x _) (abs_coord_le_norm x _) (abs_nonneg _)
            (norm_nonneg _)
      _ ≤ _ := h
  have hβ₂ : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, {x : Fin p → ℝ | s < ‖x‖}.indicator
      (fun x => |x j|) (X i ω) ∂P ≤ 2 * (B * (B / s) ^ (q - 1)) := fun j => by
    refine truncBias_le_of_rpow hn hB hE2i hE2 (by positivity) (fun x => abs_nonneg _)
      fun x hx => ?_
    have h := norm_rpow_le_of_lt hB hs0 (by linarith : (1 : ℝ) ≤ q) hx
    rw [Real.rpow_one, Real.rpow_one] at h
    exact (abs_coord_le_norm x j).trans h
  have hmain := measure_empCov_dev_trunc_le hn hX hind h0 hi1 hi2 hs0.le
    (sq_nonneg B) (by positivity : (0 : ℝ) ≤ 3 * B ^ 2)
    (lintegral_mul_sq_le_of_lintegral_fourth hX hM22) (lintegral_sq_le_of_rpow hB hq hE2i hE2)
    hβ₁ hβ₂ ht₁ ht₂ (T := r)
  have hb₁ : (p : ℝ) ^ 2 * (2 * exp (-(1 / 2) * (n * t₁ ^ 2 / (B ^ 2 + s ^ 2 * t₁)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn (sq_nonneg s) (by positivity : 0 < B ^ 2) hℓ₁.le
    have hx : rexp (-ℓ₁) = α / (8 * p ^ 2) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [mul_comm (s ^ 2) t₁] at h ⊢
    calc _ ≤ (p : ℝ) ^ 2 * (2 * (α / (8 * p ^ 2))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have hb₂ : (p : ℝ) * (2 * exp (-(1 / 2) * (n * t₂ ^ 2 / (3 * B ^ 2 + s * t₂)))) ≤ α / 4 := by
    have h := exp_bernstein_le hn hs0.le (by positivity : 0 < 3 * B ^ 2) hℓ₂.le
    have hx : rexp (-ℓ₂) = α / (8 * p) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [mul_comm s t₂] at h ⊢
    calc _ ≤ (p : ℝ) * (2 * (α / (8 * p))) := by rw [← hx]; gcongr
      _ = α / 4 := by field_simp; ring
  have hU : P {ω | r < exceedSum X s ω} ≤ ENNReal.ofReal (α / 2) := by
    refine (measure_lt_exceedSum_le_of_rpow hind hB hq0 hE2i hE2 hs0 hr0).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hBs, hBr]
    field_simp
    rw [Real.sq_sqrt hα.le]
    ring
  set bad := {ω | ∃ j k, (t₁ + r ^ 2 / n + 2 * (B ^ 2 * (B / s) ^ (q - 2)))
      + (t₂ + r / n + 2 * (B * (B / s) ^ (q - 1))) ^ 2
      < |empCov (fun i => X i ω) j k - popCov P X j k|}
  have hmeas : MeasurableSet bad := by
    have hXv : Measurable fun ω (i : Fin n) => X i ω := Measurable.of_eval hX
    have hcont : ∀ j k, Continuous fun x : Fin n → Fin p → ℝ =>
        |empCov x j k - popCov P X j k| := fun j k => by
      unfold empCov centeredData dataMean; fun_prop
    simp only [bad, ofPred_exists]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
      measurableSet_lt measurable_const ((hcont j k).measurable.comp hXv)
  have hbadR : P.real bad ≤ α := by
    have hle : P bad ≤ ENNReal.ofReal α := by
      refine hmain.trans ?_
      calc _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 2) :=
            add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hb₁) (ENNReal.ofReal_le_ofReal hb₂))
              hU
        _ = ENNReal.ofReal α := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hα.le hle
  have hgood : {ω | ∀ j k, |empCov (fun i => X i ω) j k - popCov P X j k|
      ≤ covDevLevelPoly n p B q α} = badᶜ := by
    ext ω; simp [bad, covDevLevelPoly, t₁, t₂, ℓ₁, ℓ₂, s, r]
  rw [hgood, probReal_compl_eq_one_sub hmeas]
  linarith

end CovDevE2

/-! ### Corollary 4.2 under (E.2) -/

section Cor42E2

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.2), explicit level.** As
`multiplierBootstrap_rect_gaussian_le_of_expMoment`, with (E.1) replaced by (E.2)
`E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` for some `q ≥ 2` and (M.2) with `k = 2` in lower-integral form
`n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ Bₙ²`: for `0 < α ≤ 1`, on a
measurable event of probability at least `1 − α`, for every rectangle,
`|P_e(S^{eX} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ compRate b Δₙ^{E2}(α) (log(2p))`,
`Δₙ^{E2}(α) = covDevLevelPoly n p Bₙ q α`. -/
theorem multiplierBootstrap_rect_gaussian_le_of_polyMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn q : ℝ} (hBn : 0 < Bn) (hq : 2 ≤ q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    (hlog : 1 ≤ Real.log (2 * p)) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ compRate b (covDevLevelPoly n p Bn q α) (Real.log (2 * p)) :=
  ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev_of_polyMoment hn hX hind h0 hBn hq hE2i hE2 hM22 hα hα1,
    fun _ hω a c => abs_multStat_twoSided_sub_le _ B hb (le_sum_sq_of_popCov B hB hM1)
      (fun j k => by rw [hB]; exact hω j k) hlog a c⟩

/-- Algebraic core of `compRate_covDevLevelPoly_le` (abstract variables; `g = M²/(N A⁴)` plays the role of
`α^{-2/q} n^{2/q-1}`). -/
lemma covDevLevelPoly_le_aux {N B a b q s r A M ℓ₁ ℓ₂ β₁ β₂ : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 0 ≤ q) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hs : s ^ 2 ≤ 4 * B ^ 2 * M ^ 2 / A ^ 2)
    (hr : r ^ 2 ≤ 9 * B ^ 2 * M ^ 2 / A ^ 4) (hβ₁ : β₁ ≤ M ^ 2 / (N * A ^ 4))
    (hβ₂ : β₂ ^ 2 ≤ β₁) (hAb : A ^ 2 * b ≤ q)
    (hℓ₁ : ℓ₁ ≤ 6 * a * b) (hℓ₁' : ℓ₁ ≤ 3 + 2 * a + b) (hℓ₁0 : 0 ≤ ℓ₁)
    (hℓ₂ : ℓ₂ ≤ 5 * a * b) (hℓ₂' : ℓ₂ ≤ 3 + a + b) (hℓ₂0 : 0 ≤ ℓ₂)
    (h40 : B ^ 2 * a ^ 5 * b ^ 2 ≤ N) :
    (√(2 * B ^ 2 * ℓ₁ / N) + 2 * s ^ 2 * ℓ₁ / N + r ^ 2 / N + 2 * (B ^ 2 * β₁))
      + (√(2 * (3 * B ^ 2) * ℓ₂ / N) + 2 * s * ℓ₂ / N + r / N + 2 * (B * β₂)) ^ 2
      ≤ 124 * √(B ^ 2 * a * b ^ 2 / N) + 400 * (5 + q) * (B ^ 2 * a * (M ^ 2 / (N * A ^ 4))) := by
  have hN0 : 0 < N := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  set g := M ^ 2 / (N * A ^ 4) with hg
  have hg0 : 0 ≤ g := by positivity
  set τ₂ := B ^ 2 * a * g with hτ₂
  -- the Gaussian part `T₀`
  set τ := B ^ 2 / N with hτ
  have hτ0 : 0 < τ := by positivity
  set ρ := √τ
  set Aa := √a
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hAa1 : 1 ≤ Aa := Real.one_le_sqrt.2 ha
  have hρ2 : ρ ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hAa2 : Aa ^ 2 = a := Real.sq_sqrt ha0
  have hkey : ρ * Aa ^ 5 * b ≤ 1 := by
    have e : (ρ * Aa ^ 5 * b) ^ 2 = τ * a ^ 5 * b ^ 2 := by
      rw [mul_pow, mul_pow, hρ2, ← pow_mul, show 5 * 2 = 2 * 5 by rfl, pow_mul, hAa2]
    have h : (ρ * Aa ^ 5 * b) ^ 2 ≤ 1 := by
      rw [e, hτ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hN0]; linarith
    exact (abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h)).trans' (le_abs_self _)
  obtain ⟨-, f2, f3, f4, -, f6⟩ := bounds_of_mul_pow_five_mul_le_one hρ0 hAa1 hb hkey
  set T0 := ρ * Aa * b with hT0
  have hT0e : √(B ^ 2 * a * b ^ 2 / N) = T0 := by
    rw [hT0, show B ^ 2 * a * b ^ 2 / N = (ρ * Aa * b) ^ 2 by
      rw [mul_pow, mul_pow, hρ2, hAa2, hτ]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hT0e]
  have hT00 : 0 ≤ T0 := by positivity
  have hT2 : ∀ c : ℝ, (c * T0) ^ 2 = c ^ 2 * (τ * a * b ^ 2) := fun c => by
    rw [hT0, mul_pow, mul_pow, mul_pow, hρ2, hAa2]
  have hbb : b ≤ b ^ 2 := le_self_pow₀ hb (by norm_num)
  have hsq : ∀ {x c : ℝ}, 0 ≤ c → x ≤ (c * T0) ^ 2 → √x ≤ c * T0 := fun {x c} hc h =>
    (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
  -- `A² ℓ ≤ (5 + q) a`
  have hA2 : A ^ 2 ≤ 1 := pow_le_one₀ hA0.le hA1
  have hAℓ₁ : A ^ 2 * ℓ₁ ≤ (5 + q) * a := by
    have : A ^ 2 * ℓ₁ ≤ A ^ 2 * (3 + 2 * a) + A ^ 2 * b := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hℓ₁' (by positivity)
    have : A ^ 2 * (3 + 2 * a) ≤ 1 * (3 + 2 * a) := mul_le_mul_of_nonneg_right hA2 (by linarith)
    have : q ≤ q * a := le_mul_of_one_le_right hq ha
    linarith
  have hAℓ₂ : A ^ 2 * ℓ₂ ≤ (5 + q) * a := by
    have : A ^ 2 * ℓ₂ ≤ A ^ 2 * (3 + a) + A ^ 2 * b := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hℓ₂' (by positivity)
    have : A ^ 2 * (3 + a) ≤ 1 * (3 + a) := mul_le_mul_of_nonneg_right hA2 (by linarith)
    have : q ≤ q * a := le_mul_of_one_le_right hq ha
    linarith
  -- `s² / N ≤ 4 B² g A²`
  have hsN : s ^ 2 / N ≤ 4 * B ^ 2 * g * A ^ 2 := by
    rw [div_le_iff₀ hN0]
    calc s ^ 2 ≤ 4 * B ^ 2 * M ^ 2 / A ^ 2 := hs
      _ = 4 * B ^ 2 * g * A ^ 2 * N := by rw [hg]; field_simp
  have hrN : r ^ 2 / N ≤ 9 * B ^ 2 * g := by
    rw [div_le_iff₀ hN0]
    calc r ^ 2 ≤ 9 * B ^ 2 * M ^ 2 / A ^ 4 := hr
      _ = 9 * B ^ 2 * g * N := by rw [hg]; field_simp
  have hBg : B ^ 2 * g ≤ τ₂ := by
    rw [hτ₂]
    calc B ^ 2 * g = B ^ 2 * 1 * g := by ring
      _ ≤ B ^ 2 * a * g := by gcongr
  have hab : a * b ≤ N := by
    have h1 : a ≤ a ^ 5 := le_self_pow₀ ha (by norm_num)
    have h2 : a * b ≤ a ^ 5 * b ^ 2 := mul_le_mul h1 hbb hb0 (by positivity)
    have h3 : a ^ 5 * b ^ 2 ≤ B ^ 2 * a ^ 5 * b ^ 2 := by
      have : 1 ≤ B ^ 2 := one_le_pow₀ hB
      rw [mul_assoc (B ^ 2)]
      exact le_mul_of_one_le_left (by positivity) this
    linarith
  -- the product part
  have hP1 : √(2 * B ^ 2 * ℓ₁ / N) ≤ 4 * T0 := by
    refine hsq (by norm_num) ?_
    rw [hT2, show 2 * B ^ 2 * ℓ₁ / N = 2 * τ * ℓ₁ by rw [hτ]; ring]
    have : ℓ₁ ≤ 6 * a * b ^ 2 := hℓ₁.trans (by rw [mul_assoc, mul_assoc]; gcongr)
    have h0 : 0 ≤ τ * a * b ^ 2 := by positivity
    calc 2 * τ * ℓ₁ ≤ 2 * τ * (6 * a * b ^ 2) := by gcongr
      _ = 12 * (τ * a * b ^ 2) := by ring
      _ ≤ 4 ^ 2 * (τ * a * b ^ 2) := by gcongr; norm_num
  have hP2 : 2 * s ^ 2 * ℓ₁ / N ≤ 8 * (5 + q) * τ₂ := by
    have e : 2 * s ^ 2 * ℓ₁ / N = 2 * (s ^ 2 / N) * ℓ₁ := by ring
    rw [e]
    calc 2 * (s ^ 2 / N) * ℓ₁ ≤ 2 * (4 * B ^ 2 * g * A ^ 2) * ℓ₁ := by gcongr
      _ = 8 * (B ^ 2 * g) * (A ^ 2 * ℓ₁) := by ring
      _ ≤ 8 * (B ^ 2 * g) * ((5 + q) * a) := by gcongr
      _ = 8 * (5 + q) * τ₂ := by rw [hτ₂]; ring
  have hP3 : r ^ 2 / N ≤ 9 * τ₂ := by linarith
  have hP4 : 2 * (B ^ 2 * β₁) ≤ 2 * τ₂ := by
    have : B ^ 2 * β₁ ≤ B ^ 2 * g := mul_le_mul_of_nonneg_left hβ₁ (sq_nonneg B)
    linarith
  -- the coordinate part
  set w := √(2 * (3 * B ^ 2) * ℓ₂ / N)
  set x := 2 * s * ℓ₂ / N
  set y := r / N
  set z := 2 * (B * β₂)
  have hw : w ^ 2 ≤ 30 * T0 := by
    rw [Real.sq_sqrt (by positivity), show 2 * (3 * B ^ 2) * ℓ₂ / N = 6 * τ * ℓ₂ by rw [hτ]; ring]
    have h1 : 6 * τ * ℓ₂ ≤ 6 * τ * (5 * a * b) := by gcongr
    have h2 : 6 * τ * (5 * a * b) = 30 * T0 * (ρ * Aa) := by
      rw [hT0, ← hρ2, ← hAa2]; ring
    have h3 : ρ * Aa ≤ 1 := by
      have : ρ * Aa * 1 ≤ ρ * Aa * b := mul_le_mul_of_nonneg_left hb (by positivity)
      linarith
    have h4 : 30 * T0 * (ρ * Aa) ≤ 30 * T0 * 1 := by gcongr
    linarith
  have hx : x ^ 2 ≤ 80 * (5 + q) * τ₂ := by
    have e : x ^ 2 = 4 * (s ^ 2 / N) * ℓ₂ * (ℓ₂ / N) := by simp only [x]; ring
    have hℓN : ℓ₂ / N ≤ 5 := by
      rw [div_le_iff₀ hN0]
      have : 5 * a * b ≤ 5 * N := by linarith
      linarith
    rw [e]
    calc 4 * (s ^ 2 / N) * ℓ₂ * (ℓ₂ / N) ≤ 4 * (4 * B ^ 2 * g * A ^ 2) * ℓ₂ * 5 := by gcongr
      _ = 80 * (B ^ 2 * g) * (A ^ 2 * ℓ₂) := by ring
      _ ≤ 80 * (B ^ 2 * g) * ((5 + q) * a) := by gcongr
      _ = 80 * (5 + q) * τ₂ := by rw [hτ₂]; ring
  have hy : y ^ 2 ≤ 9 * τ₂ := by
    have : y ^ 2 ≤ r ^ 2 / N := by
      simp only [y]
      rw [div_pow, sq N]
      exact div_le_div_of_nonneg_left (sq_nonneg r) hN0 (le_mul_of_one_le_right hN0.le hN)
    linarith
  have hz : z ^ 2 ≤ 4 * τ₂ := by
    have e : z ^ 2 = 4 * (B ^ 2 * β₂ ^ 2) := by simp only [z]; ring
    have : B ^ 2 * β₂ ^ 2 ≤ B ^ 2 * g := mul_le_mul_of_nonneg_left (hβ₂.trans hβ₁) (sq_nonneg B)
    linarith
  have hsum4 : (w + x + y + z) ^ 2 ≤ 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
    have e : 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) - (w + x + y + z) ^ 2
        = (w - x) ^ 2 + (w - y) ^ 2 + (w - z) ^ 2 + (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 := by
      ring
    have : 0 ≤ (w - x) ^ 2 + (w - y) ^ 2 + (w - z) ^ 2 + (x - y) ^ 2 + (x - z) ^ 2
      + (y - z) ^ 2 := by positivity
    linarith
  have hτ₂0 : 0 ≤ τ₂ := by positivity
  set K := (5 + q) * τ₂ with hK
  have hK1 : 5 * τ₂ ≤ K := mul_le_mul_of_nonneg_right (by linarith only [hq]) hτ₂0
  rw [show 400 * (5 + q) * (B ^ 2 * a * (M ^ 2 / (N * A ^ 4))) = 400 * K by rw [hK]; ring]
  have hP2' : 2 * s ^ 2 * ℓ₁ / N ≤ 8 * K := hP2.trans_eq (by rw [hK]; ring)
  have hx' : x ^ 2 ≤ 80 * K := hx.trans_eq (by rw [hK]; ring)
  have hcoord : (w + x + y + z) ^ 2 ≤ 4 * (30 * T0 + 80 * K + 9 * τ₂ + 4 * τ₂) :=
    hsum4.trans (by linarith only [hw, hx', hy, hz])
  linarith only [hP1, hP2', hP3, hP4, hcoord, hK1, hτ₂0]

/-- Additive logarithmic bounds: `log(8p²/α) ≤ 3 + 2 log(pn) + log(1/α)` and
`log(8p/α) ≤ 3 + log(pn) + log(1/α)` (`p, n ≥ 1`, `α > 0`). -/
lemma log_mul_div_alpha_bounds_add {p n α : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hα : 0 < α) :
    Real.log (8 * p ^ 2 / α) ≤ 3 + 2 * Real.log (p * n) + Real.log (1 / α)
      ∧ Real.log (8 * p / α) ≤ 3 + Real.log (p * n) + Real.log (1 / α) := by
  have hp0 : 0 < p := by linarith
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlp : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have hb' : Real.log (1 / α) = -Real.log α := by simp only [one_div, Real.log_inv]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  constructor
  · rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hb', h8]; push_cast; linarith
  · rw [Real.log_div (by positivity) hα.ne', Real.log_mul (by norm_num) (by positivity), hb',
      h8]; linarith

/-- The rpow bookkeeping for (E.2): with `N = n ≥ 1`, `M = N^{1/q}`, `A = α^{1/(2q)}`,
`s = truncLevelPoly n B q α`, `r = envLevelPoly n B q α` (`B > 0`, `q ≥ 2`, `0 < α ≤ 1`). -/
lemma truncLevelPoly_facts {n : ℕ} (hn : 0 < n) {B q α : ℝ} (hB : 0 < B) (hq : 2 ≤ q)
    (hα : 0 < α) (hα1 : α ≤ 1) :
    truncLevelPoly n B q α ^ 2 ≤ 4 * B ^ 2 * ((n : ℝ) ^ (1 / q)) ^ 2 / (α ^ (1 / (2 * q))) ^ 2
      ∧ envLevelPoly n B q α ^ 2 ≤ 9 * B ^ 2 * ((n : ℝ) ^ (1 / q)) ^ 2 / (α ^ (1 / (2 * q))) ^ 4
      ∧ (B / truncLevelPoly n B q α) ^ (q - 2)
          ≤ ((n : ℝ) ^ (1 / q)) ^ 2 / (n * (α ^ (1 / (2 * q))) ^ 4)
      ∧ ((B / truncLevelPoly n B q α) ^ (q - 1)) ^ 2 ≤ (B / truncLevelPoly n B q α) ^ (q - 2)
      ∧ (α ^ (1 / (2 * q))) ^ 2 * Real.log (1 / α) ≤ q
      ∧ 0 < α ^ (1 / (2 * q)) ∧ α ^ (1 / (2 * q)) ≤ 1
      ∧ α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)
          = (n : ℝ) * (α ^ (1 / (2 * q))) ^ 4 / ((n : ℝ) ^ (1 / q)) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  set N : ℝ := (n : ℝ) with hN
  set M := N ^ (1 / q) with hM
  set A := α ^ (1 / (2 * q)) with hA
  have hM0 : 0 < M := Real.rpow_pos_of_pos hN0 _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hα _
  have hA1 : A ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
  have hApow : ∀ k : ℕ, A ^ k = α ^ ((k : ℝ) / (2 * q)) := fun k => by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]; ring_nf
  have hA2 : A ^ 2 = α ^ (1 / q) := by
    rw [hApow]; congr 1; push_cast; field_simp
  have hA4 : A ^ 4 = α ^ (2 / q) := by
    rw [hApow]; congr 1; push_cast; field_simp; ring
  have hM2 : M ^ 2 = N ^ (2 / q) := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have hsqA : (√α) ^ (1 / q) = A := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le, hA]; congr 1; field_simp
  have h4 : (4 : ℝ) ^ (1 / q) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / q) ≤ 4 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith)
      _ = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h8 : (8 : ℝ) ^ (1 / q) ≤ 3 := by
    calc (8 : ℝ) ^ (1 / q) ≤ 8 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            rw [div_le_div_iff₀ hq0 (by norm_num)]; linarith)
      _ = √8 := (Real.sqrt_eq_rpow 8).symm
      _ ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / q) := Real.one_le_rpow (by norm_num) (by positivity)
  have hs : truncLevelPoly n B q α = B * ((4 : ℝ) ^ (1 / q) * M / A) := by
    rw [truncLevelPoly, Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
      Real.mul_rpow (by norm_num) hN0.le, hsqA]
  have hr : envLevelPoly n B q α = B * ((8 : ℝ) ^ (1 / q) * M / A ^ 2) := by
    rw [envLevelPoly, Real.div_rpow (by positivity) hα.le, Real.mul_rpow (by norm_num) hN0.le, hA2]
  have hM1 : 1 ≤ M := Real.one_le_rpow hN1 (by positivity)
  have hsB : B ≤ truncLevelPoly n B q α := by
    rw [hs]
    have : 1 ≤ (4 : ℝ) ^ (1 / q) * M / A := by
      rw [le_div_iff₀ hA0]; nlinarith
    nlinarith
  set s := truncLevelPoly n B q α
  have hs0 : 0 < s := by linarith
  have hBs0 : 0 < B / s := by positivity
  have hBs1 : B / s ≤ 1 := (div_le_one hs0).2 hsB
  have hBsq : (B / s) ^ q = √α / (4 * N) := by
    simp only [s]
    rw [truncLevelPoly, div_mul_rpow_inv_rpow hB (by positivity) hq0.ne', inv_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, hA0, hA1, ?_⟩
  · rw [hs, mul_pow, div_pow, mul_pow]
    have : ((4 : ℝ) ^ (1 / q)) ^ 2 ≤ 4 := by nlinarith
    rw [show 4 * B ^ 2 * M ^ 2 / A ^ 2 = B ^ 2 * (4 * M ^ 2 / A ^ 2) by ring]
    gcongr
  · rw [hr, mul_pow, div_pow, mul_pow, ← pow_mul]
    have h80 : (0 : ℝ) ≤ (8 : ℝ) ^ (1 / q) := by positivity
    have : ((8 : ℝ) ^ (1 / q)) ^ 2 ≤ 9 := by nlinarith
    rw [show 9 * B ^ 2 * M ^ 2 / A ^ 4 = B ^ 2 * (9 * M ^ 2 / A ^ (2 * 2)) by ring]
    gcongr
  · have e : (B / s) ^ (q - 2) = (B / s) ^ q * (s / B) ^ 2 := by
      rw [Real.rpow_sub hBs0, Real.rpow_two, div_eq_mul_inv, ← inv_pow, inv_div]
    rw [e, hBsq]
    have hsB' : s / B ≤ 2 * M / A := by
      rw [div_le_iff₀ hB]
      calc s = B * ((4 : ℝ) ^ (1 / q) * M / A) := hs
        _ ≤ B * (2 * M / A) := by gcongr
        _ = 2 * M / A * B := by ring
    have hsα : √α ≤ 1 := Real.sqrt_le_one.2 hα1
    have hA42 : A ^ 4 ≤ A ^ 2 := pow_le_pow_of_le_one hA0.le hA1 (by norm_num)
    calc √α / (4 * N) * (s / B) ^ 2 ≤ 1 / (4 * N) * (2 * M / A) ^ 2 := by
          gcongr
      _ = M ^ 2 / (N * A ^ 2) := by field_simp; ring
      _ ≤ M ^ 2 / (N * A ^ 4) := by gcongr
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hBs0.le]
    exact Real.rpow_le_rpow_of_exponent_ge hBs0 hBs1 (by push_cast; linarith)
  · rw [hA2]
    set A1 := α ^ (1 / q) with hA1def
    have hA10 : 0 < A1 := Real.rpow_pos_of_pos hα _
    have hαA : α = A1 ^ q := by
      rw [hA1def, one_div, Real.rpow_inv_rpow hα.le hq0.ne']
    have hlog : Real.log (1 / α) = q * Real.log (1 / A1) := by
      rw [hαA, one_div, Real.log_inv, Real.log_rpow hA10, one_div, Real.log_inv]; ring
    have h1 : Real.log (1 / A1) ≤ 1 / A1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [hlog]
    have : A1 * Real.log (1 / A1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hA10.le
      rw [mul_sub, mul_one_div_cancel hA10.ne', mul_one] at this
      linarith
    nlinarith
  · rw [← hA4, Real.rpow_sub hN0, Real.rpow_one, ← hM2]
    field_simp

/-- [CCK17]'s rate `D_{n,q}^{(2)}(α) = (Bₙ² log³(pn)/(α^{2/q} n^{1-2/q}))^{1/3}` (p. 2319). -/
noncomputable def bootRatePoly (n p : ℕ) (Bn q α : ℝ) : ℝ :=
  (Bn ^ 2 * Real.log (p * n) ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q))) ^ (1 / 3 : ℝ)

/-- The constant of Corollary 4.2 under (E.2) (the library's own explicit function of `b`
and `q`). -/
noncomputable def multBootConstPoly (b q : ℝ) : ℝ :=
  max 1 ((stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ))

/-- `((x)^{1/6})³ = √x` for `x ≥ 0`. -/
lemma rpow_sixth_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 6 : ℝ)) ^ 3 = √x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]; norm_num

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
lemma rpow_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- `(x³)^{1/3} = x` for `x ≥ 0`. -/
lemma pow_three_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **From the level to the rate under (E.2)**, under (40): `compRate b Δₙ^{E2}(α) (log 2p)
≤ c (19200(5 + q)/b)^{1/3} (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`. -/
lemma compRate_covDevLevelPoly_le (hn : 0 < n) [NeZero p] {b Bn q α : ℝ} (hb : 0 < b)
    (hB : 1 ≤ Bn) (hq : 2 ≤ q) (hα : 0 < α) (hα1 : α ≤ 1) (hp : 1 ≤ Real.log p)
    (hb' : 1 ≤ Real.log (1 / α))
    (h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n) :
    compRate b (covDevLevelPoly n p Bn q α) (Real.log (2 * p))
      ≤ (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b) ^ (1 / 3 : ℝ)
        * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlpn : Real.log p ≤ Real.log (p * n) := Real.log_le_log hp0 (by nlinarith)
  have ha : 1 ≤ Real.log (p * n) := hp.trans hlpn
  obtain ⟨hs2, hr2, hβ₁, hβ₂, hAb, hA0, hA1, hαn⟩ :=
    truncLevelPoly_facts (B := Bn) hn (by linarith) hq hα hα1
  obtain ⟨hℓ₁, hℓ₁0, hℓ₂, hℓ₂0, -, -, -, -⟩ := log_mul_div_alpha_bounds hp1 hn1 hα ha hb'
  obtain ⟨hℓ₁', hℓ₂'⟩ := log_mul_div_alpha_bounds_add hp1 hn1 hα
  set a := Real.log (p * n)
  set b'' := Real.log (1 / α)
  set ℓ := Real.log (2 * p)
  set M := (n : ℝ) ^ (1 / q)
  set A := α ^ (1 / (2 * q))
  set s := truncLevelPoly n Bn q α
  set r := envLevelPoly n Bn q α
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓ : ℓ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0.ne'
  have hℓ1 : 1 ≤ ℓ := by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hℓa : ℓ ≤ 2 * a := by linarith
  have hsB : 0 < s := by
    simp only [s, truncLevelPoly]
    have : 0 < √α := Real.sqrt_pos.2 hα
    positivity
  have hr0 : 0 ≤ r := by simp only [r, envLevelPoly]; positivity
  have hΔle : covDevLevelPoly n p Bn q α
      ≤ 124 * √(Bn ^ 2 * a * b'' ^ 2 / n) + 400 * (5 + q) * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4))) :=
    by
    unfold covDevLevelPoly bernsteinLevel
    exact covDevLevelPoly_le_aux hn1 hB ha hb' (by linarith) hA0 hA1 hs2 hr2 hβ₁ hβ₂ hAb
      hℓ₁ hℓ₁' hℓ₁0 hℓ₂ hℓ₂' hℓ₂0 h40
  set Δ := covDevLevelPoly n p Bn q α with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, covDevLevelPoly, bernsteinLevel]
    have : 0 ≤ √(2 * Bn ^ 2 * Real.log (8 * p ^ 2 / α) / n) := Real.sqrt_nonneg _
    have : 0 ≤ 2 * s ^ 2 * Real.log (8 * p ^ 2 / α) / n := by positivity
    have : 0 ≤ r ^ 2 / n := by positivity
    have : 0 ≤ 2 * (Bn ^ 2 * (Bn / s) ^ (q - 2)) := by
      have := Real.rpow_nonneg (show 0 ≤ Bn / s by positivity) (q - 2)
      positivity
    have : 0 ≤ (bernsteinLevel n s (3 * Bn ^ 2) (Real.log (8 * p / α)) + r / n
      + 2 * (Bn * (Bn / s) ^ (q - 1))) ^ 2 := sq_nonneg _
    linarith
  -- the two rates
  set x := Bn ^ 2 * a ^ 5 * b'' ^ 2 / n with hx
  have hx0 : 0 ≤ x := by positivity
  set y := Bn ^ 2 * a ^ 3 / (α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q)) with hy
  have hy0 : 0 ≤ y := by
    have : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
    have : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos hn0 _
    positivity
  set D1 := bootRateExp n p Bn α
  set D2 := bootRatePoly n p Bn q α
  have hD1 : D1 = x ^ (1 / 6 : ℝ) := rfl
  have hD2 : D2 = y ^ (1 / 3 : ℝ) := rfl
  have hD10 : 0 ≤ D1 := by rw [hD1]; exact Real.rpow_nonneg hx0 _
  have hD20 : 0 ≤ D2 := by rw [hD2]; exact Real.rpow_nonneg hy0 _
  have hT : a ^ 2 * √(Bn ^ 2 * a * b'' ^ 2 / n) = D1 ^ 3 := by
    rw [hD1, rpow_sixth_pow_three hx0, hx,
      show Bn ^ 2 * a ^ 5 * b'' ^ 2 / n = (a ^ 2) ^ 2 * (Bn ^ 2 * a * b'' ^ 2 / n) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hτ : a ^ 2 * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4))) = D2 ^ 3 := by
    rw [hD2, rpow_third_pow_three hy0, hy, hαn]
    have : 0 < A := hA0
    have : 0 < M := Real.rpow_pos_of_pos hn0 _
    field_simp
  have hK0 : 0 ≤ 19200 * (5 + q) / b := by
    have : 0 ≤ 5 + q := by linarith
    positivity
  have hinner : ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ ≤ 19200 * (5 + q) / b * (D1 + D2) ^ 3 := by
    have hf := compRate_factor_le hb hℓ1
    have hT0 : 0 ≤ √(Bn ^ 2 * a * b'' ^ 2 / n) := Real.sqrt_nonneg _
    have hτ0 : 0 ≤ Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4)) := by
      have : 0 < A := hA0
      positivity
    have hcube : D1 ^ 3 + D2 ^ 3 ≤ (D1 + D2) ^ 3 := by
      have e : (D1 + D2) ^ 3 = D1 ^ 3 + D2 ^ 3 + 3 * (D1 * D2) * (D1 + D2) := by ring
      have : 0 ≤ 3 * (D1 * D2) * (D1 + D2) := by positivity
      linarith
    calc ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ ≤ 12 * ℓ / b * Δ * ℓ := by gcongr
      _ = 12 / b * ℓ ^ 2 * Δ := by ring
      _ ≤ 12 / b * (2 * a) ^ 2 * Δ := by gcongr
      _ = 48 / b * (a ^ 2 * Δ) := by ring
      _ ≤ 48 / b * (a ^ 2 * (124 * √(Bn ^ 2 * a * b'' ^ 2 / n)
            + 400 * (5 + q) * (Bn ^ 2 * a * (M ^ 2 / (n * A ^ 4))))) := by gcongr
      _ = 48 / b * (124 * D1 ^ 3 + 400 * (5 + q) * D2 ^ 3) := by
          rw [← hT, ← hτ]; ring
      _ ≤ 48 / b * (400 * (5 + q) * D1 ^ 3 + 400 * (5 + q) * D2 ^ 3) := by
          have h3 : 0 ≤ D1 ^ 3 := by positivity
          have h4 : (124 : ℝ) ≤ 400 * (5 + q) := by linarith
          have := mul_le_mul_of_nonneg_right h4 h3
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 19200 * (5 + q) / b * (D1 ^ 3 + D2 ^ 3) := by ring
      _ ≤ _ := by gcongr
  have hroot : (19200 * (5 + q) / b * (D1 + D2) ^ 3) ^ (1 / 3 : ℝ)
      = (19200 * (5 + q) / b) ^ (1 / 3 : ℝ) * (D1 + D2) := by
    rw [Real.mul_rpow hK0 (by positivity), pow_three_rpow_third (by positivity)]
  have hK0' : 0 ≤ ((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ := by positivity
  calc compRate b Δ ℓ
      = (stepC₂ / 2 + stepC₁ + 2) * (((√(2 * ℓ) + 2) / √b) ^ 2 * Δ * ℓ) ^ (1 / 3 : ℝ) := rfl
    _ ≤ (stepC₂ / 2 + stepC₁ + 2) * (19200 * (5 + q) / b * (D1 + D2) ^ 3) ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK0' hinner (by norm_num))
          compRateConst_nonneg
    _ = _ := by rw [hroot]; ring

/-- **[CCK17], Corollary 4.2, p. 2320, under (E.2), in the paper's form.** Let `X₁, …, Xₙ` be
independent centered random vectors in `ℝᵖ` satisfying (M.1) `n⁻¹ ∑ᵢ E Xᵢⱼ² ≥ b > 0`, the `k = 2`
part of (M.2) `n⁻¹ ∑ᵢ ∫⁻ ‖Xᵢⱼ‖ₑ⁴ ≤ Bₙ²` (lower integrals) and (E.2)
`E (maxⱼ |Xᵢⱼ|/Bₙ)^q ≤ 2` with `q > 0`, `Bₙ ≥ 1`, `log p ≥ 1`; let `B` be any matrix with
`BBᵀ = Σ`. Then for every `α ∈ (0, e⁻¹)` there is a measurable event `G` with
`P(G) ≥ 1 − α` on which, for every rectangle `[a, c]` (closed rectangles with finite endpoints,
target `Bη`),
`|P_e(S^{eX} ∈ [a, c]) − P(Bη ∈ [a, c])| ≤ C(b, q) (D_n^{(1)}(α) + D_{n,q}^{(2)}(α))`,
`C(b, q) = multBootConstPoly b q`. For endpoints in `[−∞, ∞]` see
`HighDimRectExtended.multiplierBootstrap_rect_extRect_of_polyMoment`. -/
theorem multiplierBootstrap_rect_of_polyMoment [NeZero p] (hn : 0 < n)
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn q : ℝ} (hBn : 1 ≤ Bn) (hq0 : 0 < q)
    (hE2i : ∀ i, Integrable (fun ω => (‖X i ω‖ / Bn) ^ q) P)
    (hE2 : ∀ i, ∫ ω, (‖X i ω‖ / Bn) ^ q ∂P ≤ 2)
    (hM22 : ∀ j, ((n : ℝ≥0∞))⁻¹ * ∑ i, ∫⁻ ω, ‖X i ω j‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (Bn ^ 2))
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G, ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ multBootConstPoly b q * (bootRateExp n p Bn α + bootRatePoly n p Bn q α) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα1 : α ≤ 1 := hαe.le.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hb' : 1 ≤ Real.log (1 / α) := by
    rw [one_div, Real.log_inv]
    have := (Real.log_lt_log_iff hα (Real.exp_pos _)).2 hαe
    rw [Real.log_exp] at this
    linarith
  have hlog : 1 ≤ Real.log (2 * p) := hp.trans (Real.log_le_log hp0 (by linarith))
  have hC1 : 1 ≤ multBootConstPoly b q := le_max_left _ _
  have ha0 : 0 ≤ Real.log (p * n) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
    exact Real.log_nonneg (by nlinarith)
  have hD10 : 0 ≤ bootRateExp n p Bn α := Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg
    (sq_nonneg _) (pow_nonneg ha0 5)) (sq_nonneg _)) hn0.le) _
  have hD20 : 0 ≤ bootRatePoly n p Bn q α := by
    have : 0 < α ^ (2 / q) := Real.rpow_pos_of_pos hα _
    have : 0 < (n : ℝ) ^ (1 - 2 / q) := Real.rpow_pos_of_pos hn0 _
    exact Real.rpow_nonneg (by positivity) _
  by_cases hq : 2 ≤ q
  swap
  · -- `q < 2`: then `D_{n,q}^{(2)}(α) ≥ 1` and the claim is trivial
    refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ a c => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha1 : 1 ≤ Real.log (p * n) :=
      hp.trans (Real.log_le_log hp0 (by nlinarith))
    have hden1 : α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) ≤ 1 := by
      have h1 : α ^ (2 / q) ≤ 1 := Real.rpow_le_one hα.le hα1 (by positivity)
      have h2 : (n : ℝ) ^ (1 - 2 / q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
        rw [sub_nonpos, le_div_iff₀ hq0]; linarith)
      have h3 : 0 ≤ (n : ℝ) ^ (1 - 2 / q) := Real.rpow_nonneg hn0.le _
      nlinarith
    have hden0 : 0 < α ^ (2 / q) * (n : ℝ) ^ (1 - 2 / q) :=
      mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hn0 _)
    have hD2 : 1 ≤ bootRatePoly n p Bn q α := by
      unfold bootRatePoly
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hden0]
      have : 1 ≤ Bn ^ 2 * Real.log (p * n) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBn) (one_le_pow₀ ha1)
      linarith
    calc _ ≤ 1 := abs_measureReal_sub_measureReal_le_one _ _ _ _
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := mul_le_mul hC1 (by linarith) zero_le_one (by linarith)
  by_cases h40 : Bn ^ 2 * Real.log (p * n) ^ 5 * Real.log (1 / α) ^ 2 ≤ n
  · obtain ⟨G, hGm, hPG, hGb⟩ :=
      multiplierBootstrap_rect_gaussian_le_of_polyMoment hn hX hind h0 B hB hb
      hM1 (by linarith : (0 : ℝ) < Bn) hq hE2i hE2 hM22 hlog hα hα1
    refine ⟨G, hGm, hPG, fun ω hω a c => (hGb ω hω a c).trans ?_⟩
    refine (compRate_covDevLevelPoly_le hn hb hBn hq hα hα1 hp hb' h40).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · refine ⟨univ, MeasurableSet.univ, by rw [probReal_univ]; linarith, fun ω _ a c => ?_⟩
    have hD : 1 ≤ bootRateExp n p Bn α := by
      unfold bootRateExp
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ hn0]; linarith [not_le.1 h40]
    have h1 : |(gaussPi (Fin n)).real
          {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j ∧ multStat (fun i => X i ω) e j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [measureReal_nonneg (μ := gaussPi (Fin n))
          (s := {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j
            ∧ multStat (fun i => X i ω) e j ≤ c j}),
          measureReal_le_one (μ := gaussPi κ)
            (s := {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j})]
      · linarith [measureReal_nonneg (μ := gaussPi κ)
          (s := {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}),
          measureReal_le_one (μ := gaussPi (Fin n))
            (s := {e | ∀ j, a j ≤ multStat (fun i => X i ω) e j
              ∧ multStat (fun i => X i ω) e j ≤ c j})]
    calc _ ≤ 1 := h1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := mul_le_mul hC1 (by linarith) zero_le_one (by linarith)

end Cor42E2

/-! ### Toward Proposition 4.3: the empirical bootstrap on the covariance event -/

section EmpBootstrapE1

variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **[CCK17], Proposition 4.3, p. 2322, partial: the empirical bootstrap on the covariance
event under (E.1).** In the setting of `multiplierBootstrap_rect_gaussian_le_of_expMoment`, suppose
in addition `Δₙ^{E1}(α) ≤ b/2` and `log p ≥ 1`. Then there is a measurable event `G` with
`P(G) ≥ 1 − α` such that at every `ω ∈ G` the empirical variances satisfy
`Σ̂ⱼⱼ ≥ b/2` (as in [CCK17], proof of Proposition 4.3, p. 2347) and, for every `L` with
`L̂ₙ(ω) = maxⱼ n⁻¹ ∑ᵢ |Xᵢⱼ − X̄ⱼ|³ ≤ L` and every rectangle `[a, c]`,
`|P*(S^{X*} ∈ [a, c]) − P(Bη ∈ [a, c])|` is at most the Theorem 4.2 bound of
`HighDimBootstrap.abs_empBootstrap_sub_gaussian_le` with `b/2` and `L`, plus
`compRate b Δₙ^{E1}(α) (log(2p))`. Proposition 4.3 in the paper's form is
`HighDimBootstrap.empBootstrap_rect_of_expMoment`. -/
theorem empBootstrap_rect_gaussian_le_of_expMoment [NeZero n] [NeZero p]
    {X : Fin n → Ω → Fin p → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h0 : ∀ i j, ∫ ω, X i ω j ∂P = 0)
    (B : Matrix (Fin p) κ ℝ) (hB : ∀ j k, (B * B.transpose) j k = popCov P X j k)
    {b : ℝ} (hb : 0 < b) (hM1 : ∀ j, b ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 2 ∂P)
    {Bn : ℝ} (hBn : 0 < Bn)
    (hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / Bn)) P)
    (hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / Bn) ∂P ≤ 2)
    (hM22 : ∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, X i ω j ^ 4 ∂P ≤ Bn ^ 2)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hsmall : covDevLevelExp n p Bn α ≤ b / 2) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1 - α ≤ P.real G ∧ ∀ ω ∈ G,
      (∀ j, b / 2 ≤ empCov (fun i => X i ω) j j) ∧
      ∀ L : ℝ, (∀ j, (n : ℝ)⁻¹ * ∑ i, |centeredData (fun i => X i ω) i j| ^ 3 ≤ L) →
      ∀ a c : Fin p → ℝ,
      |(ebMeasure (fun i => X i ω)).real
          {ω' | ∀ j, a j ≤ normSum (ebVec 0) ω' j ∧ normSum (ebVec 0) ω' j ≤ c j}
        - (gaussPi κ).real {y | ∀ j, a j ≤ (B *ᵥ y) j ∧ (B *ᵥ y) j ≤ c j}|
        ≤ 5 * (8 * keyConst ((√2 + 2) / √(b / 2))) ^ 2
          * ((((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 7 / n) ^ (1 / 6 : ℝ)
            + tailSum (ebMeasure (fun i => X i ω)) (ebVec 0) (ebVec 1) (ebVec 1)
                (8 * keyConst ((√2 + 2) / √(b / 2))
                * (((1 + 12 * √3) * L) ^ 2 * Real.log p ^ 4 / n) ^ (1 / 6 : ℝ))⁻¹
              / ((1 + 12 * √3) * L))
          + compRate b (covDevLevelExp n p Bn α) (Real.log (2 * p)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hlog : 1 ≤ Real.log (2 * p) := hp.trans (Real.log_le_log hp0 (by linarith))
  refine ⟨_, measurableSet_empCov_dev_le hX _,
    one_sub_le_measureReal_empCov_dev_of_expMoment hn hX hind h0 hBn hE1i hE1 hM22 hα hα1,
    fun ω hω => ?_⟩
  have hdiag : ∀ j, b / 2 ≤ empCov (fun i => X i ω) j j := fun j => by
    have h1 := hω j j
    have h2 : b ≤ popCov P X j j := by
      rw [popCov]; simpa only [sq] using hM1 j
    have := (abs_le.1 h1).1
    linarith
  refine ⟨hdiag, fun L hL a c => ?_⟩
  exact abs_empBootstrap_sub_gaussian_le (fun i => X i ω) (by positivity) hdiag hL hp B hb
    (le_sum_sq_of_popCov B hB hM1) (fun j k => by rw [hB]; exact hω j k) hlog a c

end EmpBootstrapE1

/-! ### Non-vacuity -/

section Example

/-- The Rademacher data of `radGaussCopyMeasure` satisfy the hypotheses shared by
`multiplierBootstrap_rect_of_expMoment` and `multiplierBootstrap_rect_of_polyMoment` with `B = I`,
`b = 1`, `Bₙ = 2`: measurability, independence, centring, `BBᵀ = Σ`, (M.1), `|Xᵢⱼ| ≤ 1` a.s.,
integrable `Xᵢⱼ⁴` and the `k = 2` part of (M.2). -/
lemma radGaussCopy_multiplierBootstrap_hypotheses (n p : ℕ) (hn : 0 < n) :
    (∀ i, Measurable (radGaussCopyVec n p 0 i))
      ∧ iIndepFun (radGaussCopyVec n p 0) (radGaussCopyMeasure n p)
      ∧ (∀ i j, ∫ ω, radGaussCopyVec n p 0 i ω j ∂radGaussCopyMeasure n p = 0)
      ∧ (∀ j k, ((1 : Matrix (Fin p) (Fin p) ℝ) * (1 : Matrix (Fin p) (Fin p) ℝ).transpose) j k
          = popCov (radGaussCopyMeasure n p) (radGaussCopyVec n p 0) j k)
      ∧ (∀ j, (1 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i, ∫ ω, radGaussCopyVec n p 0 i ω j ^ 2
          ∂radGaussCopyMeasure n p)
      ∧ (∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1)
      ∧ (∀ i j, Integrable (fun ω => radGaussCopyVec n p 0 i ω j ^ 4) (radGaussCopyMeasure n p))
      ∧ (∀ j, (n : ℝ)⁻¹ * ∑ i, ∫ ω, radGaussCopyVec n p 0 i ω j ^ 4 ∂radGaussCopyMeasure n p
          ≤ 2 ^ 2) := by
  obtain ⟨hX, -, -, hind, -, -, -, hX1, -, -, hM1, -⟩ := radGaussCopy_hypotheses n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have mp := measurePreserving_radGaussCopyVec n p
  have hindX : iIndepFun X P :=
    hind.precomp (g := fun i : Fin n => ((0 : Fin 3), i)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hbd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 1 := fun i =>
    (mp 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbdj : ∀ i j, ∀ᵐ ω ∂P, ‖X i ω j ^ 4‖ ≤ 1 := fun i j => by
    filter_upwards [hbd i] with ω hω
    have := (abs_coord_le_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) this
  have hi4 : ∀ i j, Integrable (fun ω => X i ω j ^ 4) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hbdj i j)
  have rmean : ∫ t, t ∂rademacherReal = 0 := by rw [integral_rademacherReal]; ring
  have rvar : ∫ t, t ^ 2 ∂rademacherReal = 1 := by rw [integral_rademacherReal]; ring
  have hXX : ∀ i j k, ∫ ω, X i ω j * X i ω k ∂P = if j = k then 1 else 0 := fun i j k => by
    have := integral_map (μ := P) (mp 0 i).measurable.aemeasurable
      (f := fun x : Fin p → ℝ => x j * x k) (by fun_prop)
    rw [(mp 0 i).map_eq, radGaussCopyLaw_zero, integral_coord_mul_pi _ rmean rvar] at this
    exact this.symm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨hX, hindX, hX1, fun j k => ?_, hM1, hbd, hi4, fun j => ?_⟩
  · rw [popCov]
    simp only [hXX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]
    split_ifs <;> field_simp
  · refine (inv_mul_sum_le_of_forall_le hn fun i => ?_)
    have h := norm_integral_le_of_norm_le_const (hbdj i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (by norm_num))

/-- The Rademacher design satisfies (E.2) with `Bₙ = 2`, `q = 4` (`‖Xᵢ‖ ≤ 1` a.s.). -/
lemma radGaussCopy_polyMoment_four (n p : ℕ) :
    (∀ i, Integrable (fun ω => (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (4 : ℝ))
      (radGaussCopyMeasure n p)) ∧
    (∀ i, ∫ ω, (‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (4 : ℝ) ∂radGaussCopyMeasure n p ≤ 2) := by
  have hX := fun i => (measurePreserving_radGaussCopyVec n p 0 i).measurable
  have hb : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p, ‖radGaussCopyVec n p 0 i ω‖ ≤ 1 := fun i =>
    (measurePreserving_radGaussCopyVec n p 0 i).quasiMeasurePreserving.ae
      (p := fun x => ‖x‖ ≤ 1) (by rw [radGaussCopyLaw_zero]; exact ae_norm_le_one_rademacher_pi)
  have hbd : ∀ i, ∀ᵐ ω ∂radGaussCopyMeasure n p,
      ‖(‖radGaussCopyVec n p 0 i ω‖ / 2) ^ (4 : ℝ)‖ ≤ 1 := fun i => by
    filter_upwards [hb i] with ω hω
    have h0 : 0 ≤ ‖radGaussCopyVec n p 0 i ω‖ / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_one h0 (by linarith) (by norm_num)
  refine ⟨fun i => Integrable.of_bound (by have := hX i; fun_prop) _ (hbd i), fun i => ?_⟩
  have h := norm_integral_le_of_norm_le_const (hbd i)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by norm_num))

/-- **Non-vacuity of `multiplierBootstrap_rect_of_expMoment`** ([CCK17], Corollary 4.2 under (E.1)):
for Rademacher data (`Σ = B = I`, `b = 1`, `Bₙ = 2`), for `n ≥ 1`, `log p ≥ 1` and
`α ∈ (0, e⁻¹)`, on a measurable event of probability at least `1 − α`, for all rectangles,
`|P_e(S^{eX} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1) D_n^{(1)}(α)`. -/
theorem radGaussCopy_multiplierBootstrap_of_expMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radGaussCopyVec n p 0 i ω) e j
          ∧ multStat (fun i => radGaussCopyVec n p 0 i ω) e j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ multBootConstExp 1 * bootRateExp n p 2 α := by
  obtain ⟨hX, hind, hX1, hB, hM1, hbd, -, hM22⟩ :=
      radGaussCopy_multiplierBootstrap_hypotheses n p hn
  set P := radGaussCopyMeasure n p
  set X := radGaussCopyVec n p 0
  have hexp : ∀ i j, ∀ᵐ ω ∂P, ‖rexp (|X i ω j| / 2)‖ ≤ rexp (1 / 2) := fun i j => by
    filter_upwards [hbd i] with ω hω
    have := (abs_coord_le_norm (X i ω) j).trans hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hE1i : ∀ i j, Integrable (fun ω => rexp (|X i ω j| / 2)) P := fun i j =>
    Integrable.of_bound (by have := hX i; fun_prop) _ (hexp i j)
  have hE1 : ∀ i j, ∫ ω, rexp (|X i ω j| / 2) ∂P ≤ 2 := fun i j => by
    have h := norm_integral_le_of_norm_le_const (hexp i j)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans exp_half_le_two)
  exact multiplierBootstrap_rect_of_expMoment hn hX hind hX1 (1 : Matrix (Fin p) (Fin p) ℝ) hB
      one_pos hM1
    (by norm_num : (1 : ℝ) ≤ 2) hE1i hE1 hM22 hp hα hαe

/-- **Non-vacuity of `multiplierBootstrap_rect_of_polyMoment`** ([CCK17], Corollary 4.2 under
(E.2)): for Rademacher data with `Bₙ = 2`, `q = 4`, for `n ≥ 1`, `log p ≥ 1` and `α ∈ (0, e⁻¹)`, on
a measurable event of probability at least `1 − α`, for all rectangles,
`|P_e(S^{eX} ∈ [a, c]) − P(η ∈ [a, c])| ≤ C(1, 4) (D_n^{(1)}(α) + D_{n,4}^{(2)}(α))`. -/
theorem radGaussCopy_multiplierBootstrap_of_polyMoment (n p : ℕ) [NeZero p] (hn : 0 < n)
    (hp : 1 ≤ Real.log p) {α : ℝ} (hα : 0 < α) (hαe : α < rexp (-1)) :
    ∃ G, MeasurableSet G ∧ 1 - α ≤ (radGaussCopyMeasure n p).real G ∧ ∀ ω ∈ G,
      ∀ a c : Fin p → ℝ,
      |(gaussPi (Fin n)).real {e | ∀ j, a j ≤ multStat (fun i => radGaussCopyVec n p 0 i ω) e j
          ∧ multStat (fun i => radGaussCopyVec n p 0 i ω) e j ≤ c j}
        - (gaussPi (Fin p)).real {y | ∀ j, a j ≤ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j
          ∧ ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ y) j ≤ c j}|
        ≤ multBootConstPoly 1 4 * (bootRateExp n p 2 α + bootRatePoly n p 2 4 α) := by
  obtain ⟨hX, hind, hX1, hB, hM1, -, hi4, hM22⟩ :=
      radGaussCopy_multiplierBootstrap_hypotheses n p hn
  obtain ⟨hE2i, hE2⟩ := radGaussCopy_polyMoment_four n p
  exact multiplierBootstrap_rect_of_polyMoment hn hX hind hX1 (1 : Matrix (Fin p) (Fin p) ℝ) hB
      one_pos hM1
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 4) hE2i hE2
    (lintegral_fourth_le_of_integral hi4 hM22) hp hα hαe

end Example

end HighDimBootstrapMaximal
end EmpiricalProcess
