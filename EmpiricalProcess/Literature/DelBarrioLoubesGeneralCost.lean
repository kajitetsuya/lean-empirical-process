/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DelBarrioLoubesDuality
import EmpiricalProcess.Literature.DelBarrioLoubesUniqueness

/-!
# del Barrio and Loubes (2019), Theorem 4.3 for a general cost without a no-ties condition

E. del Barrio and J.-M. Loubes, *Central limit theorems for empirical transportation cost in
general dimension*, Ann. Probab. 47 (2019), 926–951.

Theorem 4.3 (p. 948): for a finitely supported `P = ∑ᵢ pᵢ δ_{xᵢ}` and `Q` satisfying condition
(3), `√n (W₂²(Pₙ, Q) − W₂²(P, Q)) ⇝ N(0, σ²(P, Q))`. The general-cost version in
`EmpiricalProcess.Literature.DelBarrioLoubesFinite` assumes that `Q` puts no mass on the ties of
the cost (`NoTies`); that condition enters only through Kantorovich duality, applied at the
weights `p` and at weights `q` near `p`. Both have all coordinates positive, so the duality
without `NoTies` of `EmpiricalProcess.Literature.DelBarrioLoubesDuality` (positive weights)
applies instead. This file restates the argument with that duality and removes `NoTies`.

## Main declarations

* `exists_pos_abs_semiDiscreteCost_sub_le_general` — the deterministic core without `NoTies`:
  if the optimal potential `g₀` of `p` is unique up to an additive constant, then
  `q ↦ 𝒯_c(q, Q)` is differentiable at `p` along the simplex with gradient `g₀`.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general` — **Theorem 4.3 for a general
  measurable integrable cost, without `NoTies`**:
  `√n (𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q)) ⇝ N(0, Var g₀(X₀))`, given uniqueness of the optimal potential
  up to constants.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_of_isPreconnected` — the same with the
  uniqueness discharged: `Q` concentrated on an open preconnected set on which the costs are
  continuous and every nonempty open subset of which has positive `Q`-mass.
* `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq_general` — **Theorem 4.3** for the
  quadratic cost under (3) and a finite second moment, with atoms that need not be distinct.
* `dirac_twoPoint_optimalPotential`, `tendstoInDistribution_dirac_twoPoint` — non-vacuity with
  ties: `Q = δ₀`, atoms `0, 1`, weights `p₀, 1 − p₀`, quadratic cost. All of `Q` sits on a tie
  (`not_noTies_dirac_twoPoint`), the optimal potential is unique up to constants with
  `g₀ 0 − g₀ 1 = −1`, and the limit is `N(0, p₀ (1 − p₀))`, nondegenerate for `0 < p₀ < 1`.

## Deviations

* The cost is any measurable `Q`-integrable function on any measurable space; no assumption on
  ties or densities is made. Uniqueness of the optimal potential up to constants remains a
  hypothesis in the general theorem (`huniq`); it cannot be dropped in general (see
  `not_exists_const_twoBlock` in `EmpiricalProcess.Literature.DelBarrioLoubesUniqueness`).
* The deterministic core is stated for probability vectors `q` near `p`; nonnegativity of `q` is
  not assumed, since it follows from `|qᵢ − pᵢ| < δ ≤ minᵢ pᵢ / 2`.
* For the quadratic cost the atoms `xᵢ` need not be distinct. With repeated atoms the transport
  cost does not depend on how the mass of a repeated atom is split among its indices (a remark,
  not formalized), but the statement keeps the index set `ι` as the sample space of `P`, as in
  the paper's proof.
* The paper's proof (pp. 948–949) uses (3) and a finite fourth moment of `Q`; here, for the
  quadratic cost, (3) and a finite second moment suffice.
-/

namespace EmpiricalProcess.DelBarrioLoubes

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {ι 𝒴 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒴] {Q : Measure 𝒴}
  {c : ι → 𝒴 → ℝ} {p : ι → ℝ}

/-! ### Differentiability of the transport cost in the weights, without `NoTies` -/

/-- **Differentiability of the transport cost in the weights without `NoTies`** (the
deterministic core of the proof of Theorem 4.3, pp. 948–949, for a general cost): if all
`pᵢ > 0` and the optimal potential `g₀` for `p` is unique up to an additive constant, then for
every `ε > 0` there is `δ > 0` with
`|𝒯_c(q, Q) − 𝒯_c(p, Q) − ∑ᵢ (qᵢ − pᵢ) g₀ᵢ| ≤ ε ∑ᵢ |qᵢ − pᵢ|` for all `q` summing to one with
`|qᵢ − pᵢ| < δ`. The duality is the one without ties (all weights involved are positive). -/
theorem exists_pos_abs_semiDiscreteCost_sub_le_general [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {g₀ : ι → ℝ}
    (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ι → ℝ, ∑ i, q i = 1 → (∀ i, |q i - p i| < δ) →
      |semiDiscreteCost Q q c - semiDiscreteCost Q p c - ∑ i, (q i - p i) * g₀ i| ≤
        ε * ∑ i, |q i - p i| := by
  set i₀ : ι := Classical.arbitrary ι
  set gs : ι → ℝ := g₀ - (fun _ => g₀ i₀ : ι → ℝ) with hgs
  have hgs0 : gs i₀ = 0 := by simp [gs]
  have hgsmax : IsMaxOn (semiDiscreteDual p c Q) Set.univ gs := by
    intro g hg
    show semiDiscreteDual p c Q g ≤ semiDiscreteDual p c Q gs
    rw [hgs, semiDiscreteDual_sub_const hp1 hcm hci]
    exact hg₀ hg
  have huniq' : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → g i₀ = 0 → g = gs := by
    intro g hg h0
    obtain ⟨C, hC⟩ := huniq g hg
    have hC0 : C = - g₀ i₀ := by have := hC i₀; linarith
    funext i
    rw [hC i, hC0]
    simp only [gs, Pi.sub_apply]
    ring
  obtain ⟨k, -, hk⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) p
  set m := univ.inf' univ_nonempty p / 2 with hmdef
  have hm : 0 < m := by rw [hmdef, hk]; exact half_pos (hp k)
  have hpm2 : ∀ i, 2 * m ≤ p i := fun i => by
    rw [hmdef]
    linarith [inf'_le p (mem_univ i)]
  have hpm : ∀ i, m ≤ p i := fun i => by linarith [hpm2 i]
  set B := dualBound c Q m
  have hB : 0 ≤ B := by
    simpa using sub_le_dualBound hcm hci hm hpm hp1 (g := 0) le_rfl i₀ i₀
  set K := Metric.closedBall (0 : ι → ℝ) B ∩ {g | g i₀ = 0}
  have hmemK : ∀ q : ι → ℝ, (∀ i, m ≤ q i) → ∑ i, q i = 1 → ∀ g,
      semiDiscreteDual q c Q 0 ≤ semiDiscreteDual q c Q g → g i₀ = 0 → g ∈ K := by
    intro q hq hq1 g hg h0
    refine ⟨?_, h0⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    intro l
    have h1 := sub_le_dualBound hcm hci hm hq hq1 hg i₀ l
    have h2 := sub_le_dualBound hcm hci hm hq hq1 hg l i₀
    rw [h0] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hgsK : gs ∈ K := hmemK p hpm hp1 gs (hgsmax (Set.mem_univ 0)) hgs0
  set S := K ∩ {g | ε ≤ ‖g - gs‖}
  have hS : IsCompact S :=
    ((isCompact_closedBall 0 B).inter_right
      (isClosed_eq (continuous_apply i₀) continuous_const)).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨η, hη, hηS⟩ : ∃ η > 0, ∀ g ∈ S,
      η ≤ semiDiscreteDual p c Q gs - semiDiscreteDual p c Q g := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun g hg => by rw [he] at hg; exact hg.elim⟩
    obtain ⟨g₁, hg₁S, hg₁⟩ := hS.exists_isMinOn hne
      ((continuous_const.sub (continuous_semiDiscreteDual hcm hci p)).continuousOn)
    refine ⟨semiDiscreteDual p c Q gs - semiDiscreteDual p c Q g₁, ?_, fun g hg => hg₁ hg⟩
    have hle : semiDiscreteDual p c Q g₁ ≤ semiDiscreteDual p c Q gs := hgsmax (Set.mem_univ g₁)
    rcases hle.lt_or_eq with hlt | heq
    · linarith
    · exfalso
      have hmax : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₁ := fun g hg => by
        show semiDiscreteDual p c Q g ≤ semiDiscreteDual p c Q g₁
        rw [heq]
        exact hgsmax hg
      have h1 := huniq' g₁ hmax hg₁S.1.2
      have h2 : ε ≤ ‖g₁ - gs‖ := hg₁S.2
      rw [h1, sub_self, norm_zero] at h2
      linarith
  set kc : ℝ := (Fintype.card ι : ℝ)
  have hA : 0 ≤ kc * B := mul_nonneg (Nat.cast_nonneg _) hB
  set δ := min m (η / (2 * (kc * B + 1)))
  have hδ : 0 < δ := lt_min hm (div_pos hη (by linarith))
  refine ⟨δ, hδ, fun q hq1 hqp => ?_⟩
  have hqm : ∀ i, m ≤ q i := fun i => by
    have h1 := (abs_lt.1 (hqp i)).1
    have h3 : δ ≤ m := min_le_left _ _
    linarith [hpm2 i]
  have hqpos : ∀ i, 0 < q i := fun i => hm.trans_le (hqm i)
  obtain ⟨gq, hgq0, hgqmax⟩ := exists_isMaxOn_semiDiscreteDual hcm hci hqpos hq1 i₀
  have hgqK : gq ∈ K := hmemK q hqm hq1 gq (hgqmax (Set.mem_univ 0)) hgq0
  have hpert : ∀ g ∈ K, |∑ i, (q i - p i) * g i| < η / 2 := by
    intro g hg
    have hgB : ∀ i, |g i| ≤ B := fun i => by
      have h := hg.1
      rw [mem_closedBall_zero_iff] at h
      have := norm_le_pi_norm g i
      rw [Real.norm_eq_abs] at this
      linarith
    calc |∑ i, (q i - p i) * g i| ≤ ∑ i, |q i - p i| * |g i| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ _i : ι, δ * B := sum_le_sum fun i _ =>
          mul_le_mul (hqp i).le (hgB i) (abs_nonneg _) hδ.le
      _ = kc * B * δ := by simp only [sum_const, card_univ, nsmul_eq_mul, kc]; ring
      _ ≤ kc * B * (η / (2 * (kc * B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA
      _ = η / 2 * (kc * B / (kc * B + 1)) := by
          field_simp
      _ < η / 2 * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).2 (by linarith))
          (half_pos hη)
      _ = η / 2 := mul_one _
  have hclose : ‖gq - gs‖ < ε := by
    by_contra hge
    push Not at hge
    have h1 := hηS gq ⟨hgqK, hge⟩
    have h2 : semiDiscreteDual q c Q gs ≤ semiDiscreteDual q c Q gq := hgqmax (Set.mem_univ gs)
    have h3 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gq
    have h4 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gs
    have h5 := abs_lt.1 (hpert gq hgqK)
    have h6 := abs_lt.1 (hpert gs hgsK)
    linarith [h5.1, h5.2, h6.1, h6.2]
  have hWq := semiDiscreteCost_eq_semiDiscreteDual hcm hci hqpos hq1 hgqmax
  have hWp := semiDiscreteCost_eq_semiDiscreteDual hcm hci hp hp1 hgsmax
  have hlow : semiDiscreteDual q c Q gs ≤ semiDiscreteDual q c Q gq := hgqmax (Set.mem_univ gs)
  have hup : semiDiscreteDual p c Q gq ≤ semiDiscreteDual p c Q gs := hgsmax (Set.mem_univ gq)
  have hlin : ∑ i, (q i - p i) * gs i = ∑ i, (q i - p i) * g₀ i :=
    sum_sub_mul_sub_const hq1 hp1 g₀ (g₀ i₀)
  have hdiff : |∑ i, (q i - p i) * gq i - ∑ i, (q i - p i) * gs i| ≤ ε * ∑ i, |q i - p i| := by
    rw [← sum_sub_distrib]
    calc |∑ i, ((q i - p i) * gq i - (q i - p i) * gs i)|
        ≤ ∑ i, |q i - p i| * |gq i - gs i| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
      _ ≤ ∑ i, |q i - p i| * ε := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (by
            have := norm_le_pi_norm (gq - gs) i
            simp only [Pi.sub_apply, Real.norm_eq_abs] at this
            linarith) (abs_nonneg _)
      _ = ε * ∑ i, |q i - p i| := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => mul_comm _ _
  have e1 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gq
  have e2 := semiDiscreteDual_sub_semiDiscreteDual (c := c) (Q := Q) q p gs
  have hnn : 0 ≤ ε * ∑ i, |q i - p i| := mul_nonneg hε.le (sum_nonneg fun i _ => abs_nonneg _)
  rw [hWq, hWp, ← hlin, abs_le]
  have := abs_le.1 hdiff
  constructor <;> linarith [this.1, this.2]

/-! ### The central limit theorem without `NoTies` -/

section Probability

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ι}

omit [Nonempty ι] in
/-- The atom probabilities of a random index sum to one. -/
theorem sum_eq_one_of_measureReal_preimage (hX0 : Measurable (X 0))
    (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i) : ∑ i, p i = 1 := by
  calc ∑ i, p i = ∑ i, μ.real (X 0 ⁻¹' {i}) := sum_congr rfl fun i _ => (hlaw i).symm
    _ = μ.real (X 0 ⁻¹' ↑(univ : Finset ι)) :=
        sum_measureReal_preimage_singleton _ fun i _ => hX0 (measurableSet_singleton i)
    _ = 1 := by simp

/-- **Theorem 4.3** (p. 948) for a general cost, **without `NoTies`**. Let
`P = ∑ᵢ pᵢ δ_{xᵢ}` with all `pᵢ > 0`, let `X₀, X₁, …` be i.i.d. with `P(X₀ = i) = pᵢ`, and let
`p̂ₙ` be the empirical frequencies. If the costs `c i = c(xᵢ, ·)` are measurable and
`Q`-integrable and the optimal potential `g₀` of `p` is unique up to an additive constant, then
`√n (𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q)) ⇝ N(0, Var g₀(X₀))`. No assumption on ties (`NoTies`) or on a
density of `Q` is made; the paper assumes (3) and a finite fourth moment, for the quadratic
cost. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general [IsProbabilityMeasure Q]
    (hcm : ∀ i, Measurable (c i)) (hci : ∀ i, Integrable (c i) Q)
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    (huniq : ∀ g, IsMaxOn (semiDiscreteDual p c Q) Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c - semiDiscreteCost Q p c))
      atTop Y (fun _ => μ) P' := by
  have hp1 : ∑ i, p i = 1 := sum_eq_one_of_measureReal_preimage (hXm 0) hlaw
  -- the linear term and the classical CLT
  let ξ : ℕ → Ω → ℝ := fun k ω => g₀ (X k ω)
  have hg₀m : Measurable g₀ := measurable_of_countable g₀
  have hg₀H : ∀ i, |g₀ i| ≤ ∑ i, |g₀ i| := fun i =>
    single_le_sum (f := fun i => |g₀ i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hξ2 : MemLp (ξ 0) 2 μ := MemLp.of_bound (hg₀m.comp (hXm 0)).aestronglyMeasurable
    (∑ i, |g₀ i|) (Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg₀H (X 0 ω))
  have hξind : iIndepFun ξ μ := iIndepFun.comp hX (fun _ => g₀) fun _ => hg₀m
  have hξid : ∀ k, IdentDistrib (ξ k) (ξ 0) μ μ := fun k => (hident k).comp hg₀m
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := ξ) hY hξ2 hξind hξid
  have hindi : ∀ i, Integrable (fun ω => ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω)) μ :=
    fun i => integrable_of_abs_le
      ((measurable_of_countable (({i} : Set ι).indicator (1 : ι → ℝ))).comp (hXm 0))
      fun ω => abs_singleton_indicator_le_one _ _
  have hE : ∫ ω, ξ 0 ω ∂μ = ∑ i, p i * g₀ i := by
    have : (fun ω => ξ 0 ω) =
        fun ω => ∑ i, ({i} : Set ι).indicator (1 : ι → ℝ) (X 0 ω) * g₀ i :=
      funext fun ω => (sum_indicator_mul g₀ (X 0 ω)).symm
    rw [this, integral_finsetSum _ fun i _ => (hindi i).mul_const _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_indicator_comp hXm i, hlaw i]
  have hlin : ∀ (n : ℕ) (ω : Ω),
      Real.sqrt n * ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i =
        (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ) := by
    intro n ω
    have h1 : ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i =
        empiricalMean g₀ n (fun j => X j ω) - ∑ i, p i * g₀ i := by
      rw [← sum_empiricalFreq_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1, hE, empiricalMean]
    calc Real.sqrt n * ((n : ℝ)⁻¹ * ∑ j ∈ range n, g₀ (X j ω) - ∑ i, p i * g₀ i)
        = (Real.sqrt n * (n : ℝ)⁻¹) * ∑ j ∈ range n, g₀ (X j ω) -
            Real.sqrt n * ∑ i, p i * g₀ i := by ring
      _ = (Real.sqrt n)⁻¹ * ∑ j ∈ range n, g₀ (X j ω) -
            ((Real.sqrt n)⁻¹ * n) * ∑ i, p i * g₀ i := by
          rw [sqrt_mul_inv, ← sqrt_eq_inv_sqrt_mul]
      _ = _ := by ring
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y hclt ?_ fun n =>
    (measurable_const.mul ((measurable_comp_empiricalFreq hXm
      (fun q => semiDiscreteCost Q q c) n).sub measurable_const)).aemeasurable
  -- the remainder
  set D : ℕ → Ω → ℝ := fun n ω => semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c -
    semiDiscreteCost Q p c - ∑ i, (empiricalFreq n (fun j => X j ω) i - p i) * g₀ i with hD
  have hfun : ((fun (n : ℕ) ω => Real.sqrt n *
      (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c - semiDiscreteCost Q p c)) -
      fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ k ∈ range n, ξ k ω - n * ∫ ω', ξ 0 ω' ∂μ)) =
      fun (n : ℕ) ω => Real.sqrt n * D n ω := by
    funext n ω
    simp only [Pi.sub_apply, hD]
    rw [← hlin n ω]
    ring
  rw [hfun, tendstoInMeasure_iff_dist]
  intro η hη
  have key : Tendsto (fun n : ℕ => μ.real {ω | η ≤ dist (Real.sqrt n * D n ω)
      ((0 : Ω → ℝ) ω)}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
    set k : ℝ := (Fintype.card ι : ℝ)
    have hk : 1 ≤ k := by
      simp only [k]
      exact_mod_cast Fintype.card_pos
    set ε := min 1 (a * η ^ 2 / (4 * k ^ 2))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    obtain ⟨δ, hδ, hδq⟩ :=
      exists_pos_abs_semiDiscreteCost_sub_le_general hcm hci hp hp1 hg₀ huniq hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * k / (a * δ ^ 2))
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn0 : 0 < n := (Nat.zero_le N).trans_lt hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    set Δ : Ω → ι → ℝ := fun ω i => empiricalFreq n (fun j => X j ω) i - p i with hΔ
    set S : Ω → ℝ := fun ω => ∑ i, Δ ω i ^ 2 with hS
    have hS0 : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun i _ => sq_nonneg _
    have hSm : Measurable S :=
      measurable_comp_empiricalFreq hXm (fun q => ∑ i, (q i - p i) ^ 2) n
    have hΔb : ∀ ω i, |Δ ω i| ≤ 1 + |p i| := fun ω i =>
      (abs_sub _ _).trans (add_le_add_left (abs_empiricalFreq_le _ _ _) _)
    have hSi : Integrable S μ := by
      refine integrable_of_abs_le hSm (C := ∑ i, (1 + |p i|) ^ 2) fun ω => ?_
      rw [abs_of_nonneg (hS0 ω)]
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΔb ω i) 2
    have hES : ∫ ω, S ω ∂μ ≤ k * (n : ℝ)⁻¹ := by
      have hint : ∀ i, Integrable (fun ω => Δ ω i ^ 2) μ := fun i =>
        integrable_of_abs_le ((measurable_comp_empiricalFreq hXm
          (fun q => (q i - p i) ^ 2) n)) (C := (1 + |p i|) ^ 2) fun ω => by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hΔb ω i) 2
      rw [hS, integral_finsetSum _ fun i _ => hint i]
      calc ∑ i, ∫ ω, Δ ω i ^ 2 ∂μ ≤ ∑ _i : ι, (n : ℝ)⁻¹ := sum_le_sum fun i _ =>
            integral_sq_empiricalFreq_sub_le hXm hX hident hlaw i hn0
        _ = k * (n : ℝ)⁻¹ := by simp [k]
    -- the two bad events
    have hsub : {ω | η ≤ dist (Real.sqrt n * D n ω) ((0 : Ω → ℝ) ω)} ⊆
        {ω | δ ^ 2 ≤ S ω} ∪ {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero] at hω
      by_cases hgood : ∀ i, |Δ ω i| < δ
      · right
        have hq := hδq (empiricalFreq n fun j => X j ω) (sum_empiricalFreq hn0 _) hgood
        have h1 : η ≤ Real.sqrt n * (ε * ∑ i, |Δ ω i|) := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
          exact hω.trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
        have h2 := pow_le_pow_left₀ hη.le h1 2
        have h3 : (∑ i, |Δ ω i|) ^ 2 ≤ k * S ω := by
          have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |Δ ω i|)
          simpa [k, sq_abs] using this
        simp only [Set.mem_ofPred_eq]
        rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le] at h2
        have h4 : 0 ≤ (n : ℝ) * ε ^ 2 := by positivity
        calc η ^ 2 ≤ n * (ε ^ 2 * (∑ i, |Δ ω i|) ^ 2) := by linarith
          _ ≤ n * (ε ^ 2 * (k * S ω)) := by gcongr
          _ = n * ε ^ 2 * k * S ω := by ring
      · left
        push Not at hgood
        obtain ⟨i, hi⟩ := hgood
        simp only [Set.mem_ofPred_eq]
        calc δ ^ 2 ≤ |Δ ω i| ^ 2 := pow_le_pow_left₀ hδ.le hi 2
          _ = Δ ω i ^ 2 := sq_abs _
          _ ≤ S ω := single_le_sum (f := fun i => Δ ω i ^ 2) (fun i _ => sq_nonneg _)
              (mem_univ i)
    have hb1 : μ.real {ω | δ ^ 2 ≤ S ω} < a / 2 := by
      have h1 := measureReal_le_integral_div hS0 hSi (pow_pos hδ 2)
      have h2 : (∫ ω, S ω ∂μ) / δ ^ 2 ≤ k * (n : ℝ)⁻¹ / δ ^ 2 :=
        div_le_div_of_nonneg_right hES (sq_nonneg _)
      have hnN : 2 * k / (a * δ ^ 2) < n := hN.trans (by exact_mod_cast hn)
      rw [div_lt_iff₀ (by positivity)] at hnN
      have h3 : k * (n : ℝ)⁻¹ / δ ^ 2 < a / 2 := by
        rw [div_lt_iff₀ (by positivity), ← div_eq_mul_inv, div_lt_iff₀ hnR]
        nlinarith
      linarith
    have hb2 : μ.real {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} < a / 2 := by
      have hF0 : ∀ ω, 0 ≤ (n * ε ^ 2 * k) * S ω := fun ω =>
        mul_nonneg (by positivity) (hS0 ω)
      have h1 := measureReal_le_integral_div hF0 (hSi.const_mul _) (pow_pos hη 2)
      rw [integral_const_mul] at h1
      have h2 : (n * ε ^ 2 * k) * ∫ ω, S ω ∂μ ≤ ε ^ 2 * k ^ 2 := by
        calc (n * ε ^ 2 * k) * ∫ ω, S ω ∂μ ≤ (n * ε ^ 2 * k) * (k * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hES (by positivity)
          _ = ε ^ 2 * k ^ 2 := by field_simp
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ a * η ^ 2 / (4 * k ^ 2) := min_le_right _ _
      have h3 : ε ^ 2 * k ^ 2 ≤ a / 4 * η ^ 2 := by
        have : ε ^ 2 ≤ ε := by nlinarith
        rw [le_div_iff₀ (by positivity)] at hε2
        nlinarith
      have h4 : (n * ε ^ 2 * k) * (∫ ω, S ω ∂μ) / η ^ 2 ≤ a / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc μ.real {ω | η ≤ dist (Real.sqrt n * D n ω) ((0 : Ω → ℝ) ω)}
        ≤ μ.real ({ω | δ ^ 2 ≤ S ω} ∪ {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω}) :=
          measureReal_mono hsub
      _ ≤ μ.real {ω | δ ^ 2 ≤ S ω} + μ.real {ω | η ^ 2 ≤ (n * ε ^ 2 * k) * S ω} :=
          measureReal_union_le _ _
      _ < a := by linarith
  have := ENNReal.tendsto_ofReal key
  rw [ENNReal.ofReal_zero] at this
  exact this.congr fun n => ofReal_measureReal

/-- **Theorem 4.3 for a general cost on a connected support, without `NoTies`**: let all
`pᵢ > 0`, let `Q` be concentrated on an open preconnected set `A` on which every cost `c i` is
continuous, and let `Q` charge every nonempty open subset of `A`. Then for any optimal potential
`g₀`, `√n (𝒯_c(p̂ₙ, Q) − 𝒯_c(p, Q)) ⇝ N(0, Var g₀(X₀))`. The uniqueness of the optimal potential
up to constants (Proposition 4.2, p. 945, last assertion) is
`exists_const_of_isMaxOn_of_isPreconnected`. Non-vacuity: the uniform law on `[0, 1]` with two
distinct atoms, as in `tendstoInDistribution_twoPoint_of_posDensity`; no separate example with
repeated atoms or ties is given. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_of_isPreconnected
    [TopologicalSpace 𝒴] [IsProbabilityMeasure Q] (hcm : ∀ i, Measurable (c i))
    (hci : ∀ i, Integrable (c i) Q) {A : Set 𝒴} (hAo : IsOpen A) (hAc : IsPreconnected A)
    (hcA : ∀ i, ContinuousOn (c i) A) (hQA : Q Aᶜ = 0)
    (hpos : ∀ U, IsOpen U → U ⊆ A → U.Nonempty → 0 < Q U) (hp : ∀ i, 0 < p i)
    (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p c Q) Set.univ g₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); μ]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) c - semiDiscreteCost Q p c))
      atTop Y (fun _ => μ) P' :=
  tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general hcm hci hp hXm hX hident hlaw hg₀
    (fun _ hg => exists_const_of_isMaxOn_of_isPreconnected hcm hci hp
      (sum_eq_one_of_measureReal_preimage (hXm 0) hlaw) hAo hAc hcA hQA hpos hg₀ hg) hY

end Probability

/-! ### The quadratic cost with atoms that need not be distinct -/

section Quadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} {S : Set E}
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ι}

/-- **Theorem 4.3** (p. 948) for the quadratic cost under the paper's condition (3) and a finite
second moment, **with atoms that need not be distinct**: for `P = ∑ᵢ pᵢ δ_{xᵢ}` with all
`pᵢ > 0`, i.i.d. `X₀, X₁, …` with `P(X₀ = i) = pᵢ` and an optimal potential `g₀`,
`√n (W₂²(P̂ₙ, Q) − W₂²(P, Q)) ⇝ N(0, Var g₀(X₀))`, where `W₂²(q, Q)` is the semi-discrete
quadratic transport cost. Compared with `tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq`
the injectivity of `x`, used there only to exclude ties, is dropped. The paper assumes a finite
fourth moment of `Q`. Non-vacuity: `tendstoInDistribution_twoPoint_of_posDensity` (uniform law
on `[0, 1]`, two distinct atoms); no separate example with repeated atoms is given. -/
theorem tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_sq_general (μ : Measure E)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure Q] (hQ : PosDensityOnConvex μ Q S)
    (h2 : Integrable (fun y => ‖y‖ ^ 2) Q) {x : ι → E}
    (hp : ∀ i, 0 < p i) (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hlaw : ∀ i, P.real (X 0 ⁻¹' {i}) = p i)
    {g₀ : ι → ℝ} (hg₀ : IsMaxOn (semiDiscreteDual p (fun i y => ‖x i - y‖ ^ 2) Q) Set.univ g₀)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (Var[fun ω => g₀ (X 0 ω); P]).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost Q (empiricalFreq n fun j => X j ω) (fun i y => ‖x i - y‖ ^ 2) -
          semiDiscreteCost Q p (fun i y => ‖x i - y‖ ^ 2)))
      atTop Y (fun _ => P) P' :=
  tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general
    (fun _ => ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    (fun i => integrable_norm_sub_sq h2 (x i)) hp hXm hX hident hlaw hg₀
    (fun _ hg => exists_const_of_isMaxOn_sq μ hQ h2 hp
      (sum_eq_one_of_measureReal_preimage (hXm 0) hlaw) hg₀ hg) hY

end Quadratic

/-! ### Non-vacuity with ties: all the mass of `Q` on a tie -/

section DiracExample

theorem semiDiscreteDual_dirac_twoPoint (p₀ : ℝ) (g : Fin 2 → ℝ) :
    semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)) g =
      p₀ * g 0 + (1 - p₀) * g 1 + cMin twoPointCost g 0 := by
  simp only [semiDiscreteDual, integral_dirac, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- For `Q = δ₀`, atoms `0, 1` with weights `p₀, 1 − p₀` (`0 < p₀ < 1`) and the quadratic cost,
the optimal potential exists, satisfies `g₀ 0 − g₀ 1 = −1`, and is unique up to an additive
constant, although `NoTies` fails (`not_noTies_dirac_twoPoint`). -/
theorem dirac_twoPoint_optimalPotential {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1) :
    ∃ g₀ : Fin 2 → ℝ,
      IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ))) Set.univ
        g₀ ∧
      g₀ 0 - g₀ 1 = -1 ∧
      ∀ g, IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)))
          Set.univ g → ∃ C : ℝ, ∀ i, g i = g₀ i + C := by
  have hle : ∀ g : Fin 2 → ℝ,
      semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)) g ≤
        p₀ * g 0 + (1 - p₀) * g 1 - g 0 ∧
      semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)) g ≤
        p₀ * g 0 + (1 - p₀) * g 1 + 1 - g 1 := by
    intro g
    rw [semiDiscreteDual_dirac_twoPoint]
    have e0 := cMin_le twoPointCost g 0 0
    have e1 := cMin_le twoPointCost g 0 1
    simp only [twoPointCost, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e0 e1
    constructor <;> linarith
  have hat : semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)) ![-1, 0] =
      1 - p₀ := by
    rw [semiDiscreteDual_dirac_twoPoint]
    have hc : cMin twoPointCost ![-1, 0] 0 = 1 := by
      refine le_antisymm ?_ (le_cMin_iff.2 fun j => ?_)
      · have := cMin_le twoPointCost ![-1, 0] 0 0
        simpa [twoPointCost] using this
      · fin_cases j <;> simp [twoPointCost]
    rw [hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hmax : IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)))
      Set.univ ![-1, 0] := isMaxOn_iff.2 fun g _ => by
    rw [hat]
    obtain ⟨e0, e1⟩ := hle g
    rcases le_total (g 0 - g 1) (-1) with hd | hd
    · nlinarith
    · nlinarith
  have key : ∀ g, IsMaxOn (semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)))
      Set.univ g → g 0 - g 1 = -1 := by
    intro g hg
    have hge : 1 - p₀ ≤ semiDiscreteDual ![p₀, 1 - p₀] twoPointCost (Measure.dirac (0 : ℝ)) g := by
      have := hg (Set.mem_univ ![-1, 0])
      simp only [Set.mem_ofPred_eq] at this
      linarith
    obtain ⟨e0, e1⟩ := hle g
    have b1 : g 0 - g 1 + 1 ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos (sub_pos.2 h1) hc
      nlinarith
    have b2 : 0 ≤ g 0 - g 1 + 1 := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg h0 hc
      nlinarith
    linarith
  refine ⟨![-1, 0], hmax, by simp, fun g hg => ⟨g 1, ?_⟩⟩
  have := key g hg
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linarith
  · simp

/-- **Theorem 4.3 without `NoTies`, non-vacuity**: for i.i.d. `X₀, X₁, …` with
`P(X₀ = 0) = p₀ ∈ (0, 1)`, `P(X₀ = 1) = 1 − p₀`, atoms `0, 1`, `Q = δ₀` and the quadratic cost,
`√n (𝒯(p̂ₙ, δ₀) − 𝒯(p, δ₀)) ⇝ N(0, p₀ (1 − p₀))`. All the mass of `Q` lies on a tie of the cost
(`not_noTies_dirac_twoPoint`), so the version with `NoTies` does not apply, and the limit is
nondegenerate. -/
theorem tendstoInDistribution_dirac_twoPoint {p₀ : ℝ} (h0 : 0 < p₀) (h1 : p₀ < 1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Fin 2} (hXm : ∀ j, Measurable (X j)) (hX : iIndepFun X μ)
    (hident : ∀ j, IdentDistrib (X j) (X 0) μ μ)
    (hlaw : ∀ i, μ.real (X 0 ⁻¹' {i}) = (![p₀, 1 - p₀] : Fin 2 → ℝ) i)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 (p₀ * (1 - p₀)).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n *
        (semiDiscreteCost (Measure.dirac (0 : ℝ)) (empiricalFreq n fun j => X j ω)
            twoPointCost -
          semiDiscreteCost (Measure.dirac (0 : ℝ)) ![p₀, 1 - p₀] twoPointCost))
      atTop Y (fun _ => μ) P' := by
  obtain ⟨g₀, hg₀, hdiff, huniq⟩ := dirac_twoPoint_optimalPotential h0 h1
  have hp : ∀ i, 0 < (![p₀, 1 - p₀] : Fin 2 → ℝ) i := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h0, by linarith⟩
  have hvar : Var[fun ω => g₀ (X 0 ω); μ] = p₀ * (1 - p₀) := by
    rw [variance_comp_fin_two (hXm 0) (by simpa using hlaw 0) g₀, hdiff]
    ring
  rw [← hvar] at hY
  exact tendstoInDistribution_sqrt_mul_semiDiscreteCost_sub_general measurable_twoPointCost
    integrable_twoPointCost_dirac hp hXm hX hident hlaw hg₀ huniq hY

end DiracExample

end EmpiricalProcess.DelBarrioLoubes
