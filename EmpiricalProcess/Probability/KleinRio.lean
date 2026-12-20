/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.KleinRioEntropy

/-!
# The lower tail of Klein and Rio (Theorem 2.15.11)

van der Vaart and Wellner (2023), §2.15.2, Theorem 2.15.11 and its proof (printed pp. 369–374),
with Problems 2.15.3, 2.15.5 and 2.15.10.

## Main results

* `measureReal_iSup_empProc_le_sub_le`: **Theorem 2.15.11**. For a countable class `F` of
  measurable functions with `|f − Pf| ≤ b` (`b > 0`; book: `b = 1`), `Var f ≤ σ²` on `F` and
  `w > 0` with `w ≥ σ² + 2b n^{−1/2} E sup_F 𝔾ₙ f` (book: `w = w_n`), for every `t ≥ 0`,
  `Pⁿ(sup_F 𝔾ₙ f ≤ E sup_F 𝔾ₙ f − t) ≤ exp(−(nw/(9b²)) h(1 + 3bt/(√n w)))`.
* `integral_exp_iSup_empProc_le`: the underlying Laplace transform bound
  `E e^{θ(EZ − Z)} ≤ exp((nw/b²) φ(θb/√n))`, `Z = sup_F 𝔾ₙ f`, `φ(λ) = (e^{3λ} − 1 − 3λ)/9`
  (p. 373, "this bound on the cumulant generating function");
  `ClassHyp.integral_exp_le`: the same for a finite class in the normalization of the book's
  proof (`|gₖ| ≤ 1`, `P gₖ = 0`, `T = maxₖ ∑ᵢ gₖ(Xᵢ)`, `v = 2ET + ns²`).
* `measureReal_iSup_empProc_le_sub_le_bernstein`: the Bernstein form
  `exp(−½t²/(w + bt/√n))`, from (2.15.6); `measureReal_iSup_abs_empProc_le_sub_le`: the lower
  tail of `‖𝔾ₙ‖_F` (via `F ∪ (−F)`; not stated in the book).
* `classHyp_fairCoin`: non-vacuity (a Rademacher function under a fair coin satisfies the hypotheses
  of the finite step with `s² = 1`).

## The proof and its deviations from the book

The entropy step (2.15.14)–(2.15.19) is `ClassHyp.entropy_minS_le` in
`EmpiricalProcess.Probability.KleinRioEntropy`, following the book. The remaining steps differ
as follows (all are the library's own).

* *Derivative of `F(λ) = E S_λ`.* The book partitions `[0, ∞)` into intervals on which the
  minimizer in `S_λ` is constant (analyticity) and differentiates there. Here the minimizer is
  frozen at `λ`: `G_λ(z) = E e^{−e_{k̂_λ}(z)}` satisfies `F ≤ G_λ`, `F(λ) = G_λ(λ)` and is
  differentiable at `λ` (`ClassHyp.exists_hasDerivAt_frozen`), which bounds the lower right Dini
  derivative of `F` at `λ`; that is all the comparison argument uses.
* *Problems 2.15.8–2.15.9 (not used here; they are formalized in
  `EmpiricalProcess.Probability.KleinRioIntegrals`).* Instead of solving the differential
  inequality `λ(log F)' − (1 − γ) log F ≤ ns²(ν − 1)e^λ(e^{−λ} − 1 + λ)` with the integrals `I`, `J`
  of Problems 2.15.8–2.15.9 and their numerical bounds, `log F` is compared with the explicit
  supersolution `B(λ) = ET(2φ(λ) − λ) + ns²(φ(λ) − ψ(λ))` on `(0, 9/20]`
  (`log_integral_minS_le_superSol`, comparison lemma `nonpos_of_dini`). The supersolution
  inequalities (`supersol_mean`, `supersol_var` in `KleinRioNumerics`) are proved by polynomial
  certificates. `9/20` replaces the book's `λ₀ ≈ 0.46` (where `γ(λ₀) = 1`).
* *The patch for larger `λ`.* As in the book, for `λ ≥ 3/5` the trivial bound `log F ≤ 0` gives
  `log E e^{λ(ET − T)} ≤ λET + ns²ψ(λ) ≤ vφ(λ)`, and on `[9/20, 3/5]` the convexity of the
  cumulant generating function (`log_integral_exp_convex`) interpolates; the book's `λ₁ ≈ 0.53`
  and `λ₂` are replaced by the explicit points `9/20` and `3/5` (`chord_le_phi`).
* *Reduction to finite classes.* As in the book; the countable case follows by dominated
  convergence of the Laplace transforms over initial segments of an enumeration.
* *Generality.* A general range bound `b > 0` and any `w ≥ w_n` (the bound increases with `w`);
  the variance bound `σ²` is any upper bound for `sup_F Var f`.

## Not formalized

The book's analytic-partition argument (the proof above does not use it, nor Problems
2.15.8–2.15.9, which are in `EmpiricalProcess.Probability.KleinRioIntegrals`), and the
Boucheron–Lugosi–Massart lower bound for sums of nonnegative variables (p. 371, cited only).
-/

namespace EmpiricalProcess.KleinRio

open MeasureTheory ProbabilityTheory Real Set Filter Topology EntropyMethod TalagrandProof

/-! ### Two real-analysis tools -/

/-- A Dini-type bound from a differentiable upper function: if `Θ ≤ Θₓ` to the right of `x`,
`Θ(x) = Θₓ(x)` and `Θₓ` has derivative `θ'` at `x`, then `liminf_{z↓x} slope Θ x z ≤ θ'`. -/
theorem frequently_slope_lt_of_le {Θ Θx : ℝ → ℝ} {x θ' : ℝ} (hle : ∀ z, x < z → Θ z ≤ Θx z)
    (heq : Θ x = Θx x) (hd : HasDerivAt Θx θ' x) (r : ℝ) (hr : θ' < r) :
    ∃ᶠ z in 𝓝[>] x, slope Θ x z < r := by
  have h := hd.hasDerivWithinAt.liminf_right_slope_le hr
  refine (h.and_eventually self_mem_nhdsWithin).mono fun z ⟨h1, hz⟩ => lt_of_le_of_lt ?_ h1
  have hz' : 0 < z - x := sub_pos.2 hz
  rw [slope_def_field, slope_def_field, heq]
  exact div_le_div_of_nonneg_right (by linarith [hle z hz]) hz'.le

/-- The comparison argument: let `Θ` be continuous on `(0, a₀]`, with
`liminf_{z↓x} slope Θ x z ≤ θ'(x)` for `x ∈ (0, a₀)`, `θ'(x) < 0` wherever `Θ(x) > 0`, and
`Θ` arbitrarily small at points arbitrarily close to `0`. Then `Θ ≤ 0` on `(0, a₀]`. -/
theorem nonpos_of_dini {Θ θ' : ℝ → ℝ} {a0 : ℝ} (hcont : ContinuousOn Θ (Ioc 0 a0))
    (hdini : ∀ x ∈ Ioo 0 a0, ∀ r, θ' x < r → ∃ᶠ z in 𝓝[>] x, slope Θ x z < r)
    (hneg : ∀ x ∈ Ioo 0 a0, 0 < Θ x → θ' x < 0)
    (hsmall : ∀ c, 0 < c → ∀ x0, 0 < x0 → ∃ ε ∈ Ioo 0 x0, Θ ε ≤ c) :
    ∀ x ∈ Ioc 0 a0, Θ x ≤ 0 := by
  intro x0 hx0
  refine le_of_forall_pos_le_add fun c hc => ?_
  rw [zero_add]
  obtain ⟨ε, hε, hεc⟩ := hsmall c hc x0 hx0.1
  have hsub : Icc ε x0 ⊆ Ioc 0 a0 := fun z hz => ⟨hε.1.trans_le hz.1, hz.2.trans hx0.2⟩
  have := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := Θ) (f' := θ') (a := ε)
    (b := x0) (hcont.mono hsub) (fun z hz => hdini z ⟨hε.1.trans_le hz.1, hz.2.trans_le hx0.2⟩)
    (B := fun _ => c) (B' := fun _ => 0) hεc continuousOn_const
    (fun z _ => hasDerivWithinAt_const _ _ _)
    (fun z hz hΘ => hneg z ⟨hε.1.trans_le hz.1, hz.2.trans_le hx0.2⟩ (hΘ ▸ hc))
    (right_mem_Icc.2 hε.2.le)
  exact this

/-- Convexity of the cumulant generating function, in the form used for the patch on
`[9/20, 3/5]` (p. 373): for a bounded measurable `X`, `t ∈ [0, 1]`,
`log E e^{(ta + (1 − t)b)X} ≤ t log E e^{aX} + (1 − t) log E e^{bX}`. -/
theorem log_integral_exp_convex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : IsBoundedMeasurable X) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (a b : ℝ) :
    log (∫ ω, exp ((t * a + (1 - t) * b) * X ω) ∂μ) ≤
      t * log (∫ ω, exp (a * X ω) ∂μ) + (1 - t) * log (∫ ω, exp (b * X ω) ∂μ) := by
  have hint : ∀ s : ℝ, Integrable (fun ω => exp (s * X ω)) μ := fun s =>
    ((IsBoundedMeasurable.const s).mul hX).exp.integrable
  have hpos : ∀ s : ℝ, 0 < ∫ ω, exp (s * X ω) ∂μ := fun s => by
    have := mgf_pos (X := X) (μ := μ) (t := s) (hint s)
    exact this
  set La := log (∫ ω, exp (a * X ω) ∂μ)
  set Lb := log (∫ ω, exp (b * X ω) ∂μ)
  have hpt : ∀ ω, exp ((t * a + (1 - t) * b) * X ω - (t * La + (1 - t) * Lb)) ≤
      t * exp (a * X ω - La) + (1 - t) * exp (b * X ω - Lb) := fun ω => by
    have hc := convexOn_exp.2 (mem_univ (a * X ω - La)) (mem_univ (b * X ω - Lb)) ht0
      (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
    simp only [smul_eq_mul] at hc
    convert hc using 2; ring
  have h1 : ∫ ω, exp ((t * a + (1 - t) * b) * X ω - (t * La + (1 - t) * Lb)) ∂μ ≤ 1 := by
    have hR : ∫ ω, (t * exp (a * X ω - La) + (1 - t) * exp (b * X ω - Lb)) ∂μ = 1 := by
      simp_rw [exp_sub]
      rw [integral_add (((hint a).div_const _).const_mul _) (((hint b).div_const _).const_mul _),
        integral_const_mul, integral_const_mul, integral_div, integral_div, exp_log (hpos a),
        exp_log (hpos b), div_self (hpos a).ne', div_self (hpos b).ne']
      ring
    refine (integral_mono ?_ ?_ hpt).trans hR.le
    · simp_rw [exp_sub]; exact (hint _).div_const _
    · simp_rw [exp_sub]
      exact (((hint a).div_const _).const_mul _).add (((hint b).div_const _).const_mul _)
  simp_rw [exp_sub] at h1
  rw [integral_div, div_le_one (exp_pos _)] at h1
  have := log_le_log (hpos _) h1
  rwa [log_exp] at this

/-! ### The explicit supersolution -/

/-- The supersolution `B(λ) = m(2φ(λ) − λ) + v(φ(λ) − ψ(λ))`, `m = ET`, `v = ns²`; the bound
`log E S_λ ≤ B(λ)` is equivalent to `log E e^{−λ(T − ET)} ≤ (2m + v)φ(λ)` up to Bennett's bound
(proof of Theorem 2.15.11). -/
noncomputable def superSol (m v l : ℝ) : ℝ := m * (2 * kleinRioPhi l - l) + v * (kleinRioPhi l -
    kleinRioPsi l)

/-- The derivative of `superSol`. -/
noncomputable def superSolDeriv (m v l : ℝ) : ℝ :=
  m * (2 * ((exp (3 * l) - 1) / 3) - 1) + v * ((exp (3 * l) - 1) / 3 - (exp l - 1))

theorem hasDerivAt_phi (l : ℝ) : HasDerivAt kleinRioPhi ((exp (3 * l) - 1) / 3) l := by
  have h := ((((hasDerivAt_id' l).const_mul 3).exp.sub_const 1).sub
    ((hasDerivAt_id' l).const_mul 3)).div_const 9
  unfold kleinRioPhi
  convert h using 1; ring_nf

theorem hasDerivAt_psi (l : ℝ) : HasDerivAt kleinRioPsi (exp l - 1) l := by
  have h := ((hasDerivAt_exp l).sub_const 1).sub (hasDerivAt_id' l)
  unfold kleinRioPsi
  convert h using 1

theorem hasDerivAt_superSol (m v l : ℝ) :
    HasDerivAt (superSol m v) (superSolDeriv m v l) l := by
  have h := ((((hasDerivAt_phi l).const_mul 2).sub (hasDerivAt_id' l)).const_mul m).add
    (((hasDerivAt_phi l).sub (hasDerivAt_psi l)).const_mul v)
  unfold superSol superSolDeriv
  convert h using 1

/-- The supersolution property: for `m, v ≥ 0` and `0 < λ ≤ 9/20`,
`λB'(λ) − (1 − γ(λ))B(λ) ≥ v(ν(λ) − 1)N(λ)` (`supersol_mean`, `supersol_var`). -/
theorem superSol_le {m v l : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hl0 : 0 ≤ l) (hl1 : l ≤ 9 / 20) :
    v * ((nuCosh l - 1) * entropyKernel l) ≤ l * superSolDeriv m v l - (1 - gamNu l) * superSol m
        v l := by
  have h1 := mul_le_mul_of_nonneg_left (supersol_mean hl0 hl1) hm
  have h2 := mul_le_mul_of_nonneg_left (supersol_var hl0 hl1) hv
  unfold superSol superSolDeriv
  nlinarith [h1, h2]

/-- `B(ε) ≥ −mε` for `ε ≥ 0`. -/
theorem neg_mul_le_superSol {m v ε : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) (hε : 0 ≤ ε) :
    -(m * ε) ≤ superSol m v ε := by
  unfold superSol
  have h1 := phi_nonneg ε
  have h2 := psi_le_phi hε
  nlinarith [mul_nonneg hm h1, mul_nonneg hv (sub_nonneg.2 h2)]

/-! ### The finite class -/

section Finite

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K n : ℕ}
  {P : Measure 𝒳} [IsProbabilityMeasure P] {g : Fin (K + 1) → 𝒳 → ℝ} {s2 : ℝ}

/-- `T = maxₖ ∑ᵢ gₖ(Xᵢ)` (p. 371). -/
noncomputable def supSum (g : Fin (K + 1) → 𝒳 → ℝ) (y : Fin n → 𝒳) : ℝ :=
  ⨆ k, ∑ i, g k (y i)

namespace ClassHyp

variable (hg : ClassHyp P g s2)
include hg

omit hg [MeasurableSpace 𝒳] [IsProbabilityMeasure P] in
theorem sum_le_supSum (k : Fin (K + 1)) (y : Fin n → 𝒳) : ∑ i, g k (y i) ≤ supSum g y :=
  le_ciSup (Finite.bddAbove_range fun k => ∑ i, g k (y i)) k

omit [IsProbabilityMeasure P] in
theorem abs_sum_le (k : Fin (K + 1)) (y : Fin n → 𝒳) : |∑ i, g k (y i)| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |g k (y i)| ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hg.abs_le_one k _
    _ = n := by simp

omit [IsProbabilityMeasure P] in
theorem abs_supSum_le (y : Fin n → 𝒳) : |supSum g y| ≤ n :=
  abs_iSup_le fun k => hg.abs_sum_le k y

omit [IsProbabilityMeasure P] in
theorem measurable_supSum : Measurable (supSum (n := n) g) :=
  Measurable.iSup fun k =>
    Finset.measurable_sum _ fun i _ => (hg.meas k).comp (measurable_pi_apply i)

omit [IsProbabilityMeasure P] in
theorem isBoundedMeasurable_supSum : IsBoundedMeasurable (supSum (n := n) g) :=
  ⟨hg.measurable_supSum, n, hg.abs_supSum_le⟩

omit [IsProbabilityMeasure P] in
theorem s2_nonneg : 0 ≤ s2 :=
  (integral_nonneg fun x => sq_nonneg (g 0 x)).trans (hg.integral_sq_le 0)

/-- `ET ≥ 0` (as `T ≥ ∑ᵢ g₀(Xᵢ)` and `P g₀ = 0`). -/
theorem integral_supSum_nonneg :
    0 ≤ ∫ y, supSum g y ∂Measure.pi (fun _ : Fin n => P) := by
  have hsum : ∫ y, ∑ i, g 0 (y i) ∂Measure.pi (fun _ : Fin n => P) = 0 := by
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_comp_eval (μ := fun _ : Fin n => P) (hg.meas 0).aestronglyMeasurable]
      exact hg.integral_eq_zero 0
    · exact IsBoundedMeasurable.integrable
        (⟨(hg.meas 0).comp (measurable_pi_apply i), 1, fun _ => hg.abs_le_one 0 _⟩ :
          IsBoundedMeasurable fun y : Fin n → 𝒳 => g 0 (y i))
  rw [← hsum]
  refine integral_mono ?_ hg.isBoundedMeasurable_supSum.integrable (sum_le_supSum (g := g) 0)
  exact IsBoundedMeasurable.integrable (IsBoundedMeasurable.sum Finset.univ fun i _ =>
    (⟨(hg.meas 0).comp (measurable_pi_apply i), 1, fun _ => hg.abs_le_one 0 _⟩ :
      IsBoundedMeasurable fun y : Fin n → 𝒳 => g 0 (y i)))

omit hg [IsProbabilityMeasure P] in
theorem expo_khat_eq_iSup (l : ℝ) (y : Fin n → 𝒳) :
    minExponent P g l (minIdx P g l y) y = ⨆ k, minExponent P g l k y :=
  le_antisymm (le_ciSup (Finite.bddAbove_range fun k => minExponent P g l k y) _)
    (ciSup_le fun k => expo_le_khat (P := P) (g := g) l k y)

theorem continuous_lap (k : Fin (K + 1)) : Continuous fun z => laplaceNeg P g z k :=
  continuous_iff_continuousAt.2 fun z => (hg.hasDerivAt_lap k z).continuousAt

theorem continuous_minS (y : Fin n → 𝒳) : Continuous fun z => minS P g z y := by
  have e : (fun z => minS P g z y) =
      fun z => exp (-(Finset.univ.sup' Finset.univ_nonempty fun k => minExponent P g z k y)) := by
    funext z; unfold minS; rw [expo_khat_eq_iSup (P := P) (g := g), Finset.sup'_univ_eq_ciSup]
  rw [e]
  have hc : Continuous fun z => Finset.univ.sup' Finset.univ_nonempty fun k => minExponent P g z k
      y :=
    Continuous.finset_sup'_apply (f := fun k z => minExponent P g z k y) _ fun k _ =>
      (continuous_id.mul continuous_const).add
        (continuous_const.mul ((hg.continuous_lap k).log fun z => (hg.lap_pos z k).ne'))
  exact Real.continuous_exp.comp hc.neg

/-- `λ ↦ E S_λ` is continuous. -/
theorem continuous_integral_minS :
    Continuous fun z => ∫ y, minS P g z y ∂Measure.pi (fun _ : Fin n => P) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  refine continuousAt_of_dominated (bound := fun _ => exp (2 * n * (|z0| + 1)))
    (Filter.Eventually.of_forall fun z => (hg.measurable_minS z).aestronglyMeasurable) ?_
    (integrable_const _) (Filter.Eventually.of_forall fun y => (hg.continuous_minS y).continuousAt)
  filter_upwards [Metric.ball_mem_nhds z0 one_pos] with z hz
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_pos (minS_pos (P := P) (g := g) z y)]
  refine (hg.minS_mem z y).2.trans (exp_le_exp.2 ?_)
  have : |z| ≤ |z0| + 1 := by
    have := abs_sub_abs_le_abs_sub z z0
    rw [Metric.mem_ball, Real.dist_eq] at hz
    linarith
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  exact mul_le_mul_of_nonneg_left this hn

theorem integral_minS_pos (z : ℝ) : 0 < ∫ y, minS P g z y ∂Measure.pi (fun _ : Fin n => P) :=
  (exp_pos _).trans_le (integral_mem_Icc (hg.measurable_minS z) (hg.minS_mem z)).1

/-- `S_λ ≤ e^{−λT}` (as `Mₖ ≥ 1`). -/
theorem minS_le_exp_supSum (z : ℝ) (y : Fin n → 𝒳) : minS P g z y ≤ exp (-(z * supSum g y)) := by
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => ∑ i, g k (y i))
  refine (minS_le (P := P) (g := g) z k y).trans (exp_le_exp.2 ?_)
  unfold minExponent supSum
  rw [← hk]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hg.log_lap_nonneg z k)
  linarith

/-- `e^{−λT} ≤ S_λ e^{ns²ψ(λ)}` for `λ ≥ 0` (`e^{−λT} ≤ E S_λ maxₖ Mₖ(λ)ⁿ` and Bennett's bound,
p. 373). -/
theorem exp_supSum_le {z : ℝ} (hz : 0 ≤ z) (y : Fin n → 𝒳) :
    exp (-(z * supSum g y)) ≤ minS P g z y * exp (n * s2 * kleinRioPsi z) := by
  have h1 : exp (-(z * supSum g y)) ≤ exp (z * -∑ i, g (minIdx P g z y) (y i)) :=
    exp_le_exp.2 (by nlinarith [sum_le_supSum (g := g) (minIdx P g z y) y])
  have h2 : exp (z * -∑ i, g (minIdx P g z y) (y i)) =
      minS P g z y * exp (n * log (laplaceNeg P g z (minIdx P g z y))) := by
    unfold minS; rw [← exp_add]; unfold minExponent; ring_nf
  have h3 : exp (n * log (laplaceNeg P g z (minIdx P g z y))) ≤ exp (n * s2 * kleinRioPsi z) := by
    refine exp_le_exp.2 ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.log_lap_le_psi hz _) (Nat.cast_nonneg n)
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (minS_pos (P := P) (g := g) z y).le)

/-- `E e^{−λT} ≤ E e^{−λ∑ᵢ g₀(Xᵢ)} = M₀(λ)ⁿ ≤ e^{ns²ψ(λ)}` for `λ ≥ 0`. -/
theorem integral_exp_supSum_le_trivial {z : ℝ} (hz : 0 ≤ z) :
    ∫ y, exp (-(z * supSum g y)) ∂Measure.pi (fun _ : Fin n => P) ≤ exp (n * s2 * kleinRioPsi z)
        := by
  have hb : IsBoundedMeasurable fun y : Fin n → 𝒳 => exp (-(z * supSum g y)) :=
    ((IsBoundedMeasurable.const z).mul hg.isBoundedMeasurable_supSum).neg.exp
  have hb0 : IsBoundedMeasurable fun y : Fin n → 𝒳 => exp (-(z * ∑ i, g 0 (y i))) :=
    ((IsBoundedMeasurable.const z).mul (IsBoundedMeasurable.sum Finset.univ fun i _ =>
      (⟨(hg.meas 0).comp (measurable_pi_apply i), 1, fun _ => hg.abs_le_one 0 _⟩ :
        IsBoundedMeasurable fun y : Fin n → 𝒳 => g 0 (y i)))).neg.exp
  have hpt : ∀ y : Fin n → 𝒳, exp (-(z * supSum g y)) ≤ exp (-(z * ∑ i, g 0 (y i))) :=
    fun y => exp_le_exp.2 (by nlinarith [sum_le_supSum (g := g) 0 y])
  have hprod : ∫ y, exp (-(z * ∑ i, g 0 (y i))) ∂Measure.pi (fun _ : Fin n => P) =
      laplaceNeg P g z 0 ^ n := by
    have e : ∀ y : Fin n → 𝒳, exp (-(z * ∑ i, g 0 (y i))) = ∏ i, exp (-(z * g 0 (y i))) :=
      fun y => by rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [e]
    rw [integral_fintype_prod_eq_pow (fun x => exp (-(z * g 0 x))), Fintype.card_fin]
    rfl
  have hM : laplaceNeg P g z 0 ≤ exp (s2 * kleinRioPsi z) := by
    rw [← exp_log (hg.lap_pos z 0)]; exact exp_le_exp.2 (hg.log_lap_le_psi hz 0)
  calc ∫ y, exp (-(z * supSum g y)) ∂Measure.pi (fun _ : Fin n => P)
      ≤ ∫ y, exp (-(z * ∑ i, g 0 (y i))) ∂Measure.pi (fun _ : Fin n => P) :=
        integral_mono hb.integrable hb0.integrable hpt
    _ = laplaceNeg P g z 0 ^ n := hprod
    _ ≤ exp (s2 * kleinRioPsi z) ^ n := pow_le_pow_left₀ (hg.lap_pos z 0).le hM n
    _ = exp (n * s2 * kleinRioPsi z) := by rw [← Real.exp_natCast_mul]; ring_nf

omit hg [IsProbabilityMeasure P] in
/-- `E e^{λ(ET − T)} = e^{λET} E e^{−λT}`. -/
theorem integral_exp_sub_eq (z : ℝ) :
    ∫ y, exp (z * ((∫ y', supSum g y' ∂Measure.pi (fun _ : Fin n => P)) - supSum g y))
      ∂Measure.pi (fun _ : Fin n => P) =
      exp (z * ∫ y', supSum g y' ∂Measure.pi (fun _ : Fin n => P)) *
        ∫ y, exp (-(z * supSum g y)) ∂Measure.pi (fun _ : Fin n => P) := by
  rw [← integral_const_mul]
  congr 1; funext y; rw [← exp_add]; ring_nf

/-- The comparison step of the proof of **Theorem 2.15.11** (p. 372): for `0 < λ ≤ 9/20`,
`log E S_λ ≤ B(λ) = ET(2φ(λ) − λ) + ns²(φ(λ) − ψ(λ))`. The book solves the differential
inequality `λF'/F − (1 − γ) log F ≤ ns²(ν − 1)N` exactly (Problems 2.15.8–2.15.9); here the
explicit supersolution `B` is compared with `log F` instead. -/
theorem log_integral_minS_le_superSol {x : ℝ} (hx : x ∈ Ioc 0 (9 / 20)) :
    log (∫ y, minS P g x y ∂Measure.pi (fun _ : Fin n => P)) ≤
      superSol (∫ y, supSum g y ∂Measure.pi (fun _ : Fin n => P)) (n * s2) x := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  set m := ∫ y, supSum g y ∂μ with hm
  set v := (n : ℝ) * s2 with hv
  have hm0 : 0 ≤ m := hg.integral_supSum_nonneg
  have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg n) hg.s2_nonneg
  set F : ℝ → ℝ := fun z => ∫ y, minS P g z y ∂μ with hF
  have hFpos : ∀ z, 0 < F z := fun z => hg.integral_minS_pos z
  set Θ : ℝ → ℝ := fun z => (log (F z) - superSol m v z) / z with hΘ
  choose D hD hDid using fun z : ℝ => hg.exists_hasDerivAt_frozen (n := n) z
  set θ' : ℝ → ℝ := fun z =>
    ((D z / F z - superSolDeriv m v z) * z - (log (F z) - superSol m v z)) / z ^ 2 with hθ'
  have hBc : Continuous (superSol m v) :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_superSol m v z).continuousAt
  have hcont : ContinuousOn Θ (Ioc 0 (9 / 20)) :=
    ContinuousOn.div (((hg.continuous_integral_minS (n := n)).log fun z =>
      (hFpos z).ne').sub hBc).continuousOn continuousOn_id fun z hz => hz.1.ne'
  have hdini : ∀ z ∈ Ioo 0 (9 / 20), ∀ r, θ' z < r → ∃ᶠ w in 𝓝[>] z, slope Θ z w < r := by
    intro z hz r hr
    have h1 : HasDerivAt (fun w => log (frozenLaplace n P g z w)) (D z / frozenLaplace n P g z z)
        z :=
      (hD z).log (hFpos z).ne'
    have h2 := (h1.sub (hasDerivAt_superSol m v z)).div (hasDerivAt_id' z) hz.1.ne'
    rw [frozen_self (P := P) (g := g)] at h2
    refine frequently_slope_lt_of_le (Θ := Θ) (x := z)
      (Θx := fun w => (log (frozenLaplace n P g z w) - superSol m v w) / w) (fun w hw => ?_) rfl
          ?_ r hr
    · exact div_le_div_of_nonneg_right (sub_le_sub_right (log_le_log (hFpos w)
        (hg.integral_minS_le_frozen z w)) _) (hz.1.trans hw).le
    · convert h2 using 1
      simp only [hθ', mul_one]
      rfl
  have hneg : ∀ z ∈ Ioo 0 (9 / 20), 0 < Θ z → θ' z < 0 := by
    intro z hz hpos
    have hz0 := hz.1
    have hγ1 := gam_le_one hz0.le hz.2.le
    have hγ0 := gam_pos hz0
    have hν1 := one_le_nu hz0.le
    have hN0 : 0 ≤ entropyKernel z := by
      unfold entropyKernel; exact one_sub_exp_add_mul_exp_nonneg z
    set A := ∫ y, minS P g z y * log (minS P g z y) ∂μ with hA
    set C := ∫ y, minS P g z y * entRatio P g z (minIdx P g z y) ∂μ with hCdef
    have hent : (1 - gamNu z) * (A - F z * log (F z)) ≤ n * nuCosh z * C - gamNu z * A :=
      hg.entropy_minS_le (n := n) hz0 hγ1
    have hDz : z * D z = A - n * C := hDid z
    have bS := hg.isBoundedMeasurable_minS (n := n) z
    have bc := hg.isBoundedMeasurable_cfun_khat (n := n) z
    have hC : C ≤ s2 * entropyKernel z * F z := by
      calc C ≤ ∫ y, s2 * entropyKernel z * minS P g z y ∂μ :=
            integral_mono (bS.mul bc).integrable (bS.integrable.const_mul _) fun y => by
              have := mul_le_mul_of_nonneg_left (hg.cfun_le hz0.le (minIdx P g z y))
                (minS_pos (P := P) (g := g) z y).le
              simp only; linarith
        _ = s2 * entropyKernel z * F z := integral_const_mul _ _
    have hC0 : 0 ≤ C := integral_nonneg fun y =>
      mul_nonneg (minS_pos (P := P) (g := g) z y).le (hg.cfun_nonneg z _)
    have hxD : z * D z ≤ (1 - gamNu z) * (F z * log (F z)) + v * ((nuCosh z - 1) * entropyKernel
        z) * F z := by
      have h3 : (n : ℝ) * (nuCosh z - 1) * C ≤ (n : ℝ) * (nuCosh z - 1) * (s2 * entropyKernel z *
          F z) :=
        mul_le_mul_of_nonneg_left hC (mul_nonneg (Nat.cast_nonneg n) (by linarith))
      rw [hDz, hv]
      nlinarith
    have hss := superSol_le hm0 hv0 hz0.le hz.2.le
    have hdiv : z * (D z / F z) ≤ (1 - gamNu z) * log (F z) + v * ((nuCosh z - 1) * entropyKernel
        z) := by
      rw [← mul_div_assoc, div_le_iff₀ (hFpos z)]
      nlinarith
    have hΛ : 0 < log (F z) - superSol m v z := by
      have := hpos; simp only [hΘ] at this; exact (div_pos_iff_of_pos_right hz0).1 this
    simp only [hθ']
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    nlinarith [mul_pos hγ0 hΛ]
  have hsmall : ∀ c, 0 < c → ∀ x0, 0 < x0 → ∃ ε ∈ Ioo 0 x0, Θ ε ≤ c := by
    intro c hc x0 hx0
    have hH := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := supSum g) (a := -n) (b := n)
      hg.measurable_supSum.aemeasurable
      (Filter.Eventually.of_forall fun y => abs_le.1 (hg.abs_supSum_le y))
    set Kc : ℝ := (((‖(n : ℝ) - -(n : ℝ)‖₊ / 2) ^ 2 : NNReal) : ℝ) with hKc
    have hKc0 : 0 ≤ Kc := NNReal.coe_nonneg _
    set ε := min (x0 / 2) (c / (Kc + 1)) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hεx : ε < x0 := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨ε, ⟨hε0, hεx⟩, ?_⟩
    -- `log F ε ≤ −εm + Kc ε²/2`
    have hmgf : mgf (fun y => supSum g y - m) μ (-ε) ≤ exp (Kc * (-ε) ^ 2 / 2) := hH.mgf_le (-ε)
    have hFle : F ε ≤ ∫ y, exp (-(ε * supSum g y)) ∂μ :=
      integral_mono (hg.isBoundedMeasurable_minS ε).integrable
        ((IsBoundedMeasurable.const ε).mul hg.isBoundedMeasurable_supSum).neg.exp.integrable
        fun y => hg.minS_le_exp_supSum ε y
    have hsplit : ∫ y, exp (-(ε * supSum g y)) ∂μ =
        exp (-(ε * m)) * mgf (fun y => supSum g y - m) μ (-ε) := by
      unfold mgf
      rw [← integral_const_mul]
      congr 1; funext y; rw [← exp_add]; ring_nf
    have hlog : log (F ε) ≤ -(ε * m) + Kc * ε ^ 2 / 2 := by
      have h1 : F ε ≤ exp (-(ε * m)) * exp (Kc * (-ε) ^ 2 / 2) := by
        rw [hsplit] at hFle
        exact hFle.trans (mul_le_mul_of_nonneg_left hmgf (exp_pos _).le)
      rw [← exp_add] at h1
      have := log_le_log (hFpos ε) h1
      rw [log_exp] at this
      nlinarith
    have hB := neg_mul_le_superSol hm0 hv0 hε0.le (m := m) (v := v)
    simp only [hΘ]
    rw [div_le_iff₀ hε0]
    have hKε : Kc * ε ≤ c := by
      have h1 : ε ≤ c / (Kc + 1) := min_le_right _ _
      have h2 : Kc * ε ≤ Kc * (c / (Kc + 1)) := mul_le_mul_of_nonneg_left h1 hKc0
      have h3 : Kc * (c / (Kc + 1)) ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hKε hε0.le]
  have key := nonpos_of_dini hcont hdini hneg hsmall x hx
  simp only [hΘ] at key
  have := (div_nonpos_iff.1 key)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hx.1]
  · linarith

/-- The Laplace transform bound for `0 < λ ≤ 9/20`:
`log E e^{λ(ET − T)} ≤ (2ET + ns²)φ(λ)` (p. 373). -/
theorem log_integral_exp_le_small {x : ℝ} (hx : x ∈ Ioc 0 (9 / 20)) :
    log (∫ y, exp (x * ((∫ y', supSum g y' ∂Measure.pi (fun _ : Fin n => P)) - supSum g y))
      ∂Measure.pi (fun _ : Fin n => P)) ≤
      (2 * ∫ y, supSum g y ∂Measure.pi (fun _ : Fin n => P) + n * s2) * kleinRioPhi x := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  set m := ∫ y, supSum g y ∂μ with hm
  have hB := hg.log_integral_minS_le_superSol hx (n := n)
  have hle : ∫ y, exp (-(x * supSum g y)) ∂μ ≤
      (∫ y, minS P g x y ∂μ) * exp (n * s2 * kleinRioPsi x) := by
    rw [← integral_mul_const]
    exact integral_mono
      ((IsBoundedMeasurable.const x).mul hg.isBoundedMeasurable_supSum).neg.exp.integrable
      ((hg.isBoundedMeasurable_minS x).integrable.mul_const _) fun y => hg.exp_supSum_le hx.1.le y
  have hpos : 0 < ∫ y, exp (-(x * supSum g y)) ∂μ := by
    have := mgf_pos (X := fun y => -supSum g y) (μ := μ) (t := x)
      (((IsBoundedMeasurable.const x).mul hg.isBoundedMeasurable_supSum.neg).exp.integrable)
    unfold mgf at this; simpa only [mul_neg] using this
  rw [integral_exp_sub_eq (P := P) (g := g) x, log_mul (exp_pos _).ne' hpos.ne', log_exp]
  have h2 := log_le_log hpos hle
  rw [log_mul (hg.integral_minS_pos x).ne' (exp_pos _).ne', log_exp] at h2
  unfold superSol at hB
  nlinarith

/-- The trivial Laplace transform bound for `λ ≥ 0` (p. 373, with `log F(λ) ≤ 0`):
`log E e^{λ(ET − T)} ≤ λET + ns²ψ(λ)`. -/
theorem log_integral_exp_le_trivial {x : ℝ} (hx : 0 ≤ x) :
    log (∫ y, exp (x * ((∫ y', supSum g y' ∂Measure.pi (fun _ : Fin n => P)) - supSum g y))
      ∂Measure.pi (fun _ : Fin n => P)) ≤
      x * (∫ y, supSum g y ∂Measure.pi (fun _ : Fin n => P)) + n * s2 * kleinRioPsi x := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  have hpos : 0 < ∫ y, exp (-(x * supSum g y)) ∂μ := by
    have := mgf_pos (X := fun y => -supSum g y) (μ := μ) (t := x)
      (((IsBoundedMeasurable.const x).mul hg.isBoundedMeasurable_supSum.neg).exp.integrable)
    unfold mgf at this; simpa only [mul_neg] using this
  rw [integral_exp_sub_eq (P := P) (g := g) x, log_mul (exp_pos _).ne' hpos.ne', log_exp]
  have h := log_le_log hpos (hg.integral_exp_supSum_le_trivial hx (n := n))
  rw [log_exp] at h
  linarith

/-- **Theorem 2.15.11** for a finite class, in Laplace transform form (p. 373): under
`ClassHyp` (`|gₖ| ≤ 1`, `P gₖ = 0`, `P gₖ² ≤ s²`), with `T = maxₖ ∑ᵢ gₖ(Xᵢ)` and
`v = 2ET + ns²`, for every `λ ≥ 0`, `E e^{λ(ET − T)} ≤ exp(v(e^{3λ} − 1 − 3λ)/9)`. -/
theorem integral_exp_le {x : ℝ} (hx : 0 ≤ x) :
    ∫ y, exp (x * ((∫ y', supSum g y' ∂Measure.pi (fun _ : Fin n => P)) - supSum g y))
      ∂Measure.pi (fun _ : Fin n => P) ≤
      exp ((2 * ∫ y, supSum g y ∂Measure.pi (fun _ : Fin n => P) + n * s2) * kleinRioPhi x) := by
  set μ := Measure.pi (fun _ : Fin n => P) with hμ
  set m := ∫ y, supSum g y ∂μ with hm
  set v := (n : ℝ) * s2 with hv
  have hm0 : 0 ≤ m := hg.integral_supSum_nonneg
  have hv0 : 0 ≤ v := mul_nonneg (Nat.cast_nonneg n) hg.s2_nonneg
  have bX : IsBoundedMeasurable fun y : Fin n → 𝒳 => m - supSum g y :=
    (IsBoundedMeasurable.const m).sub hg.isBoundedMeasurable_supSum
  have hpos : ∀ z, 0 < ∫ y, exp (z * (m - supSum g y)) ∂μ := fun z =>
    mgf_pos (X := fun y => m - supSum g y) (μ := μ) (t := z)
      ((IsBoundedMeasurable.const z).mul bX).exp.integrable
  suffices h : log (∫ y, exp (x * (m - supSum g y)) ∂μ) ≤ (2 * m + v) * kleinRioPhi x by
    rw [← exp_log (hpos x)]; exact exp_le_exp.2 h
  rcases hx.eq_or_lt with rfl | hx0
  · simp [kleinRioPhi]
  have htriv := fun z (hz : 0 ≤ z) => hg.log_integral_exp_le_trivial hz (n := n)
  rcases le_or_gt x (9 / 20) with hxa | hxa
  · exact hg.log_integral_exp_le_small ⟨hx0, hxa⟩
  rcases le_or_gt x (3 / 5) with hxb | hxb
  · -- the patch: convexity between `9/20` and `3/5`
    set t := (3 / 5 - x) / (3 / 20) with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by norm_num)]; linarith
    have hxt : t * (9 / 20) + (1 - t) * (3 / 5) = x := by rw [ht]; field_simp; ring
    have hc := log_integral_exp_convex (μ := μ) bX ht0 ht1 (9 / 20) (3 / 5)
    rw [hxt] at hc
    have ha := hg.log_integral_exp_le_small (n := n) (x := 9 / 20) ⟨by norm_num, le_rfl⟩
    have hb := htriv (3 / 5) (by norm_num)
    have hψ := psi_three_fifths_le
    have hch := chord_le_phi hxa.le
    have hb' : log (∫ y, exp (3 / 5 * (m - supSum g y)) ∂μ) ≤ (2 * m + v) * (3 / 10) := by
      have := mul_le_mul_of_nonneg_left hψ hv0
      nlinarith
    have h1t : 0 ≤ 1 - t := by linarith
    have e1 : (3 / 5 - x) / (3 / 20) = t := rfl
    have e2 : (x - 9 / 20) / (3 / 20) = 1 - t := by rw [ht]; field_simp; ring
    rw [e1, e2] at hch
    calc log (∫ y, exp (x * (m - supSum g y)) ∂μ)
        ≤ t * log (∫ y, exp (9 / 20 * (m - supSum g y)) ∂μ) +
          (1 - t) * log (∫ y, exp (3 / 5 * (m - supSum g y)) ∂μ) := hc
      _ ≤ t * ((2 * m + v) * kleinRioPhi (9 / 20)) + (1 - t) * ((2 * m + v) * (3 / 10)) :=
          add_le_add (mul_le_mul_of_nonneg_left ha ht0) (mul_le_mul_of_nonneg_left hb' h1t)
      _ = (2 * m + v) * (t * kleinRioPhi (9 / 20) + (1 - t) * (3 / 10)) := by ring
      _ ≤ (2 * m + v) * kleinRioPhi x := mul_le_mul_of_nonneg_left hch (by positivity)
  · have h1 := htriv x hx
    have h2 := half_le_phi hxb.le
    have h3 := psi_le_phi hx
    have := mul_le_mul_of_nonneg_left h3 hv0
    nlinarith

end ClassHyp

end Finite


/-! ### Theorem 2.15.11 for the empirical process -/

section EmpProc

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P] {n : ℕ}

omit [IsProbabilityMeasure P] in
/-- `|𝔾ₙ f| ≤ √n b` when `|f − Pf| ≤ b`. -/
theorem abs_empProc_le_of_abs_sub_le {f : 𝒳 → ℝ} {b : ℝ} (hf : ∀ x, |f x - ∫ z, f z ∂P| ≤ b)
    (y : Fin n → 𝒳) : |empProc P f y| ≤ √n * b := by
  have h1 := empProc_le_of_sub_le (P := P) (fun x => (le_abs_self _).trans (hf x)) y
  have h2 := empProc_le_of_sub_le (P := P) (f := fun x => -f x) (b := b) (fun x => by
    rw [integral_neg]; have := neg_abs_le (f x - ∫ z, f z ∂P); have := hf x; linarith) y
  rw [empProc_neg] at h2
  rw [abs_le]; constructor <;> linarith

omit [IsProbabilityMeasure P] in
/-- A function with `|f − Pf| ≤ b` is bounded: `|f| ≤ |Pf| + b`. -/
theorem abs_le_of_abs_sub_le {f : 𝒳 → ℝ} {b : ℝ} (hf : ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (x : 𝒳) :
    |f x| ≤ |∫ z, f z ∂P| + b := by
  have := abs_sub_abs_le_abs_sub (f x) (∫ z, f z ∂P)
  linarith [hf x]

/-- **Theorem 2.15.11** for a finite class, in Laplace transform form on the scale of `𝔾ₙ`: for
measurable `f₀, …, f_K` with `|fₖ − Pfₖ| ≤ b` (`b > 0`), `Var fₖ ≤ σ²`, `n ≥ 1`, `Z = maxₖ 𝔾ₙfₖ`
and `V ≥ (n/b²)(σ² + 2b n^{−1/2} EZ)`, for every `θ ≥ 0`,
`E e^{θ(EZ − Z)} ≤ exp(V φ(θb/√n))`, `φ(λ) = (e^{3λ} − 1 − 3λ)/9`. -/
theorem integral_exp_iSup_empProc_finite {K : ℕ} {f : Fin (K + 1) → 𝒳 → ℝ}
    (hfm : ∀ k, Measurable (f k)) {b σ2 V : ℝ} (hb : 0 < b)
    (hFb : ∀ k x, |f k x - ∫ z, f k z ∂P| ≤ b) (hvar : ∀ k, variance (f k) P ≤ σ2) (hn : 0 < n)
    (hV : n / b ^ 2 * (σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ k, empProc P (f k) y) ∂Measure.pi (fun _ : Fin n => P)) ≤ V)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ y, exp (θ * ((∫ y', (⨆ k, empProc P (f k) y') ∂Measure.pi (fun _ : Fin n => P)) -
      ⨆ k, empProc P (f k) y)) ∂Measure.pi (fun _ : Fin n => P) ≤
      exp (V * kleinRioPhi (θ * b / √n)) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  set g : Fin (K + 1) → 𝒳 → ℝ := fun k x => (f k x - ∫ z, f k z ∂P) / b with hg
  have hfi : ∀ k, Integrable (f k) P := fun k =>
    integrable_of_measurable_abs_le (hfm k) (abs_le_of_abs_sub_le (hFb k))
  have hgm : ∀ k, Measurable (g k) := fun k => ((hfm k).sub measurable_const).div_const b
  have hcls : ClassHyp P g (σ2 / b ^ 2) := by
    refine ⟨hgm, fun k x => ?_, fun k => ?_, fun k => ?_⟩
    · simp only [hg, abs_div, abs_of_pos hb]; rw [div_le_one hb]; exact hFb k x
    · simp only [hg]
      rw [integral_div, integral_sub (hfi k) (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self, zero_div]
    · simp only [hg, div_pow]
      rw [integral_div, ← variance_eq_integral (hfm k).aemeasurable]
      exact div_le_div_of_nonneg_right (hvar k) (by positivity)
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ k, empProc P (f k) y with hZ
  have hsum : ∀ k (y : Fin n → 𝒳), ∑ i, g k (y i) = √n / b * empProc P (f k) y := fun k y => by
    simp only [hg, empProc, ← Finset.sum_div]
    field_simp
  have hT : ∀ y : Fin n → 𝒳, supSum g y = √n / b * Z y := fun y => by
    simp only [supSum, hsum, hZ]
    rw [Real.mul_iSup_of_nonneg (by positivity)]
  have hET : ∫ y, supSum g y ∂μ = √n / b * ∫ y, Z y ∂μ := by
    simp_rw [hT]; rw [integral_const_mul]
  have h : ∫ y, exp (θ * b / √n * ((∫ y', supSum g y' ∂μ) - supSum g y)) ∂μ ≤
      exp ((2 * ∫ y, supSum g y ∂μ + n * (σ2 / b ^ 2)) * kleinRioPhi (θ * b / √n)) :=
    hcls.integral_exp_le (n := n) (by positivity)
  have e1 : ∀ y : Fin n → 𝒳, θ * b / √n * ((∫ y', supSum g y' ∂μ) - supSum g y) =
      θ * ((∫ y', Z y' ∂μ) - Z y) := fun y => by
    rw [hET, hT]; field_simp
  simp_rw [e1] at h
  refine h.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (phi_nonneg _)))
  rw [hET]
  refine le_trans (le_of_eq ?_) hV
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  field_simp
  linear_combination (2 * b * ∫ y, Z y ∂μ) * hss

/-- **Theorem 2.15.11** in Laplace transform form for a countable class: for a countable class
`F` of measurable functions with `|f − Pf| ≤ b` (`b > 0`), `Var f ≤ σ²` on `F`, `n ≥ 1`,
`Z = sup_F 𝔾ₙ f` and `w ≥ 0` with `w ≥ σ² + 2b n^{−1/2} EZ`, for every `θ ≥ 0`,
`E e^{θ(EZ − Z)} ≤ exp((nw/b²) φ(θb/√n))`. The passage from finite to countable classes is by
dominated convergence of the Laplace transforms over initial segments of an enumeration of `F`
(the book: "it suffices to prove the theorem for a finite collection"). -/
theorem integral_exp_iSup_empProc_le (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hn : 0 < n) (hw : 0 ≤ w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂Measure.pi (fun _ : Fin n => P) ≤ w)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ y, exp (θ * ((∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y')
      ∂Measure.pi (fun _ : Fin n => P)) - ⨆ g : F, empProc P (g : 𝒳 → ℝ) y))
      ∂Measure.pi (fun _ : Fin n => P) ≤ exp (n * w / b ^ 2 * kleinRioPhi (θ * b / √n)) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hZ
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hR : 0 ≤ n * w / b ^ 2 * kleinRioPhi (θ * b / √n) := mul_nonneg (by positivity) (phi_nonneg
      _)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have h0 : Z = fun _ => 0 := funext fun y => by simp [hZ]
    have h1 : ∀ y : Fin n → 𝒳,
        (⨆ g : (∅ : Set (𝒳 → ℝ)), empProc P (g : 𝒳 → ℝ) y) = 0 := fun y => by simp
    rw [h0]
    simp only [h1, integral_zero, sub_zero, mul_zero, exp_zero, integral_const, probReal_univ,
      one_smul]
    exact one_le_exp hR
  obtain ⟨e, he⟩ := hF.exists_eq_range hFne
  have heF : ∀ j, e j ∈ F := fun j => he ▸ mem_range_self j
  have : Nonempty F := hFne.to_subtype
  have : Countable F := hF.to_subtype
  have hbnd : ∀ f ∈ F, ∀ y : Fin n → 𝒳, |empProc P f y| ≤ √n * b := fun f hf y =>
    abs_empProc_le_of_abs_sub_le (hFb f hf) y
  have hbdd : ∀ y, BddAbove (range fun g : F => empProc P (g : 𝒳 → ℝ) y) := fun y =>
    ⟨√n * b, by rintro _ ⟨g, rfl⟩; exact (le_abs_self _).trans (hbnd g g.2 y)⟩
  have hbddN : ∀ y, BddAbove (range fun j => empProc P (e j) y) := fun y =>
    ⟨√n * b, by rintro _ ⟨j, rfl⟩; exact (le_abs_self _).trans (hbnd _ (heF j) y)⟩
  have hZe : ∀ y, Z y = ⨆ j, empProc P (e j) y := fun y => by
    apply le_antisymm
    · refine ciSup_le fun g => ?_
      obtain ⟨j, hj⟩ : (g : 𝒳 → ℝ) ∈ range e := he ▸ g.2
      rw [← hj]; exact le_ciSup (hbddN y) j
    · exact ciSup_le fun j => le_ciSup (hbdd y) ⟨e j, heF j⟩
  have hZb : ∀ y, |Z y| ≤ √n * b := fun y => by
    rw [abs_le]; constructor
    · obtain ⟨g⟩ := (inferInstance : Nonempty F)
      exact (neg_le_of_abs_le (hbnd g g.2 y)).trans (le_ciSup (hbdd y) g)
    · exact ciSup_le fun g => (le_abs_self _).trans (hbnd g g.2 y)
  have hZm : Measurable Z :=
    Measurable.iSup fun g : F => measurable_empProc P (hFm g g.2) n
  -- initial segments
  set Zk : ℕ → (Fin n → 𝒳) → ℝ := fun k y => ⨆ j : Fin (k + 1), empProc P (e j) y with hZk
  have hZk_le : ∀ k y, Zk k y ≤ Z y := fun k y => by
    rw [hZe]; exact ciSup_le fun j => le_ciSup (hbddN y) (j : ℕ)
  have hZk_mono : ∀ y, Monotone fun k => Zk k y := fun y k l hkl =>
    ciSup_le fun j => (le_ciSup (Finite.bddAbove_range fun j : Fin (l + 1) => empProc P (e j) y)
      (Fin.castLE (by omega) j) : _)
  have hZk_tend : ∀ y, Tendsto (fun k => Zk k y) atTop (𝓝 (Z y)) := fun y => by
    have h1 := tendsto_atTop_ciSup (hZk_mono y) ⟨Z y, by rintro _ ⟨k, rfl⟩; exact hZk_le k y⟩
    convert h1 using 2
    apply le_antisymm
    · rw [hZe]
      refine ciSup_le fun j => ?_
      calc empProc P (e j) y ≤ Zk j y :=
            le_ciSup (Finite.bddAbove_range fun i : Fin (j + 1) => empProc P (e i) y)
              (Fin.last j)
        _ ≤ _ := le_ciSup (f := fun k => Zk k y) ⟨Z y, by rintro _ ⟨k, rfl⟩; exact hZk_le k y⟩ j
    · exact ciSup_le fun k => hZk_le k y
  have hZkb : ∀ k y, |Zk k y| ≤ √n * b := fun k y => abs_iSup_le fun j => hbnd _ (heF j) y
  have hZkm : ∀ k, Measurable (Zk k) := fun k =>
    Measurable.iSup fun j : Fin (k + 1) => measurable_empProc P (hFm _ (heF j)) n
  have hZki : ∀ k, Integrable (Zk k) μ := fun k =>
    integrable_of_measurable_abs_le (hZkm k) (hZkb k)
  have hZi : Integrable Z μ := integrable_of_measurable_abs_le hZm hZb
  -- `E Zₖ → E Z`
  have hmk : Tendsto (fun k => ∫ y, Zk k y ∂μ) atTop (𝓝 (∫ y, Z y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => √n * b)
      (fun k => (hZkm k).aestronglyMeasurable) (integrable_const _)
      (fun k => Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hZkb k y)
      (Filter.Eventually.of_forall hZk_tend)
  have hmk_le : ∀ k, ∫ y, Zk k y ∂μ ≤ ∫ y, Z y ∂μ := fun k =>
    integral_mono (hZki k) hZi (hZk_le k)
  -- the finite bounds
  have hfin : ∀ k, ∫ y, exp (θ * ((∫ y', Zk k y' ∂μ) - Zk k y)) ∂μ ≤
      exp (n * w / b ^ 2 * kleinRioPhi (θ * b / √n)) := fun k => by
    refine integral_exp_iSup_empProc_finite (P := P) (n := n) (f := fun j : Fin (k + 1) => e j)
      (fun j => hFm _ (heF j)) hb (fun j => hFb _ (heF j)) (fun j => hvar _ (heF j)) hn ?_ hθ
    have hk : (∫ y, (⨆ j : Fin (k + 1), empProc P (e j) y) ∂Measure.pi fun _ : Fin n => P) ≤
        ∫ y, Z y ∂μ := hmk_le k
    have hw' : σ2 + 2 * b * (√n)⁻¹ * ∫ y, Z y ∂μ ≤ w := hwn
    have hc : (0 : ℝ) ≤ 2 * b * (√n)⁻¹ := by positivity
    have hnb : (0 : ℝ) ≤ n / b ^ 2 := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hk hc)) hnb)
      (le_trans (mul_le_mul_of_nonneg_left hw' hnb) (le_of_eq (by ring)))
  -- the limit
  have hlim : Tendsto (fun k => ∫ y, exp (θ * ((∫ y', Zk k y' ∂μ) - Zk k y)) ∂μ) atTop
      (𝓝 (∫ y, exp (θ * ((∫ y', Z y' ∂μ) - Z y)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => exp (θ * (2 * (√n * b))))
      (fun k => ((measurable_const.sub (hZkm k)).const_mul θ).exp.aestronglyMeasurable)
      (integrable_const _) (fun k => Filter.Eventually.of_forall fun y => ?_)
      (Filter.Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ)
      have h1 := hZkb k y
      have h2 : |∫ y', Zk k y' ∂μ| ≤ √n * b := by
        have := norm_integral_le_of_norm_le_const (μ := μ) (C := √n * b) (f := Zk k)
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hZkb k y)
        rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
      have := abs_sub (∫ y', Zk k y' ∂μ) (Zk k y)
      linarith [le_abs_self ((∫ y', Zk k y' ∂μ) - Zk k y)]
    · exact (Real.continuous_exp.tendsto _).comp ((hmk.sub (hZk_tend y)).const_mul θ)
  exact le_of_tendsto' hlim hfin

/-- **Theorem 2.15.11** (lower tail, p. 369): for a countable class `F` of measurable functions
with `|f − Pf| ≤ b` (`b > 0`; book: `b = 1`), `Var f ≤ σ²` on `F`, and `w > 0` with
`w ≥ σ² + 2b n^{−1/2} E sup_F 𝔾ₙ f` (book: `w = w_n` with `σ² = σ²_F`), for every `t ≥ 0`,
`Pⁿ(sup_F 𝔾ₙ f ≤ E sup_F 𝔾ₙ f − t) ≤ exp(−(nw/(9b²)) h(1 + 3bt/(√n w)))`, `h` as in (2.15.4).
For `b = 1` and `w = w_n` this is the book's statement. The proof follows the book's entropy
method (`KleinRioEntropy`), but replaces the integrals of Problems 2.15.8–2.15.9 by an explicit
supersolution (`log_integral_minS_le_superSol`). -/
theorem measureReal_iSup_empProc_le_sub_le (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w t : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂Measure.pi (fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real
      {y | (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ≤
        (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂Measure.pi (fun _ : Fin n => P)) - t} ≤
      exp (-(n * w / (9 * b ^ 2)) * Talagrand.bennettH (1 + 3 * b * t / (√n * w))) := by
  classical
  set μ := Measure.pi fun _ : Fin n => P with hμ
  set Z : (Fin n → 𝒳) → ℝ := fun y => ⨆ g : F, empProc P (g : 𝒳 → ℝ) y with hZ
  set m := ∫ y, Z y ∂μ with hm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_mul, zero_div, neg_zero, exp_zero]
    exact measureReal_le_one
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsn2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  -- `Z` is bounded and measurable
  have hZm : Measurable Z := by
    have : Countable F := hF.to_subtype
    exact Measurable.iSup fun g : F => measurable_empProc P (hFm g g.2) n
  have hZb : ∀ y, |Z y| ≤ √n * b := fun y => by
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp [hZ]; positivity
    have : Nonempty F := hFne.to_subtype
    have hbnd : ∀ f ∈ F, |empProc P f y| ≤ √n * b := fun f hf => abs_empProc_le_of_abs_sub_le (hFb
        f hf) y
    rw [abs_le]; constructor
    · obtain ⟨g⟩ := (inferInstance : Nonempty F)
      exact (neg_le_of_abs_le (hbnd g g.2)).trans (le_ciSup ⟨√n * b, by
        rintro _ ⟨g, rfl⟩; exact (le_abs_self _).trans (hbnd g g.2)⟩ g)
    · exact ciSup_le fun g => (le_abs_self _).trans (hbnd g g.2)
  -- the Chernoff step with `X = (√n/(3b))(EZ − Z)` and `v' = nw/(9b²)`
  set X : (Fin n → 𝒳) → ℝ := fun y => √n / (3 * b) * (m - Z y) with hX
  have hXb : IsBoundedMeasurable X :=
    (IsBoundedMeasurable.const _).mul ((IsBoundedMeasurable.const m).sub ⟨hZm, _, hZb⟩)
  have hint : ∀ θ, Integrable (fun y => exp (θ * X y)) μ := fun θ =>
    ((IsBoundedMeasurable.const θ).mul hXb).exp.integrable
  have hmgf : ∀ θ, 0 ≤ θ → mgf X μ θ ≤ exp (n * w / (9 * b ^ 2) * (exp θ - 1 - θ)) := by
    intro θ hθ
    have h := integral_exp_iSup_empProc_le (P := P) F hF hFm hb hFb hvar hn hw.le hwn
      (θ := θ * √n / (3 * b)) (by positivity)
    unfold mgf
    have e1 : ∀ y, θ * X y = θ * √n / (3 * b) * (m - Z y) := fun y => by simp only [hX]; ring
    simp_rw [e1]
    refine h.trans (exp_le_exp.2 (le_of_eq ?_))
    have e2 : θ * √n / (3 * b) * b / √n = θ / 3 := by field_simp
    rw [e2, kleinRioPhi]
    field_simp
  have hτ : 0 ≤ √n / (3 * b) * t := by positivity
  have key := measureReal_ge_le_of_mgf_le hint (by positivity) hmgf hτ
  have hset : {y | Z y ≤ m - t} = {y | √n / (3 * b) * t ≤ X y} := by
    ext y
    simp only [mem_ofPred_eq, hX]
    rw [mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < √n / (3 * b))]
    constructor <;> intro hy <;> linarith
  rw [hset]
  have e : √(n : ℝ) / (3 * b) * t / (n * w / (9 * b ^ 2)) = 3 * b * t / (√n * w) := by
    obtain ⟨s, hs⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ hsn
    have hns : (n : ℝ) = s ^ 2 := by rw [hs, hsn2]
    rw [← hs, hns]
    field_simp
    ring
  rw [e] at key
  exact key

/-- **Theorem 2.15.11** in Bernstein form, from `h(1 + 3y) ≥ 9h₀(y)` (2.15.6): under the
hypotheses of `measureReal_iSup_empProc_le_sub_le` with `n ≥ 1`,
`Pⁿ(sup_F 𝔾ₙ f ≤ E sup_F 𝔾ₙ f − t) ≤ exp(−½ t²/(w + bt/√n))`. -/
theorem measureReal_iSup_empProc_le_sub_le_bernstein (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w t : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hn : 0 < n) (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ∂Measure.pi (fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real
      {y | (⨆ g : F, empProc P (g : 𝒳 → ℝ) y) ≤
        (∫ y', (⨆ g : F, empProc P (g : 𝒳 → ℝ) y') ∂Measure.pi (fun _ : Fin n => P)) - t} ≤
      exp (-(1 / 2) * t ^ 2 / (w + b * t / √n)) := by
  refine (measureReal_iSup_empProc_le_sub_le F hF hFm hb hFb hvar hw hwn ht).trans
    (exp_le_exp.2 ?_)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set y := b * t / (√n * w) with hy
  have hy0 : 0 ≤ y := by positivity
  have e : 3 * b * t / (√n * w) = 3 * y := by rw [hy]; ring
  rw [e]
  have h1 := Talagrand.nine_mul_bennettH1_le hy0
  have h2 := Talagrand.bennettH0_le_bennettH1 hy0
  have hc : 0 ≤ n * w / (9 * b ^ 2) := by positivity
  have h3 : -(n * w / (9 * b ^ 2)) * Talagrand.bennettH (1 + 3 * y) ≤
      -(n * w / (9 * b ^ 2)) * (9 * Talagrand.bennettH0 y) := by nlinarith
  refine h3.trans (le_of_eq ?_)
  unfold Talagrand.bennettH0
  rw [hy]
  obtain ⟨s, hs⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ hsn
  have hns : (n : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← hs, hns]
  field_simp

/-- **Theorem 2.15.11** for the norm `‖𝔾ₙ‖_F = sup_F |𝔾ₙ f|` (via `F ∪ (−F)`, as in the
second assertion of Theorem 2.15.5; the book states the lower tail for `sup_F 𝔾ₙ f` only):
under the hypotheses of `measureReal_iSup_empProc_le_sub_le` with
`w ≥ σ² + 2b n^{−1/2} E‖𝔾ₙ‖_F`,
`Pⁿ(‖𝔾ₙ‖_F ≤ E‖𝔾ₙ‖_F − t) ≤ exp(−(nw/(9b²)) h(1 + 3bt/(√n w)))`. -/
theorem measureReal_iSup_abs_empProc_le_sub_le (F : Set (𝒳 → ℝ)) (hF : F.Countable)
    (hFm : ∀ f ∈ F, Measurable f) {b σ2 w t : ℝ} (hb : 0 < b)
    (hFb : ∀ f ∈ F, ∀ x, |f x - ∫ z, f z ∂P| ≤ b) (hvar : ∀ f ∈ F, variance f P ≤ σ2)
    (hw : 0 < w)
    (hwn : σ2 + 2 * b * (√n)⁻¹ *
      ∫ y, (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ∂Measure.pi (fun _ : Fin n => P) ≤ w)
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real
      {y | (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y|) ≤
        (∫ y', (⨆ f : F, |empProc P (f : 𝒳 → ℝ) y'|) ∂Measure.pi (fun _ : Fin n => P)) - t} ≤
      exp (-(n * w / (9 * b ^ 2)) * Talagrand.bennettH (1 + 3 * b * t / (√n * w))) := by
  classical
  set G := F ∪ (fun f x => -f x) '' F with hG
  have hZ' : ∀ y : Fin n → 𝒳, (⨆ g : G, empProc P (g : 𝒳 → ℝ) y) =
      ⨆ f : F, |empProc P (f : 𝒳 → ℝ) y| := iSup_union_neg_eq hFb
  have hGc : G.Countable := hF.union (hF.image _)
  have hGm : ∀ g ∈ G, Measurable g := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hFm g hg
    · exact (hFm f hf).neg
  have hGb : ∀ g ∈ G, ∀ x, |g x - ∫ z, g z ∂P| ≤ b := by
    rintro g (hg | ⟨f, hf, rfl⟩) x
    · exact hFb g hg x
    · simp only; rw [integral_neg, ← abs_neg]; convert hFb f hf x using 2; ring
  have hGv : ∀ g ∈ G, variance g P ≤ σ2 := by
    rintro g (hg | ⟨f, hf, rfl⟩)
    · exact hvar g hg
    · rw [variance_fun_neg]; exact hvar f hf
  have := measureReal_iSup_empProc_le_sub_le (P := P) (n := n) G hGc hGm hb hGb hGv hw
    (by simp only [hZ']; exact hwn) ht
  simpa only [hZ'] using this

end EmpProc

/-! ### Non-vacuity -/

section Example

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

theorem integral_fairCoin (f : Bool → ℝ) : ∫ b, f b ∂fairCoin = (f true + f false) / 2 := by
  rw [fairCoin, integral_add_measure
    ((Integrable.of_finite (μ := Measure.dirac true)).smul_measure (by simp))
    ((Integrable.of_finite (μ := Measure.dirac false)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The hypotheses of the finite-class step are satisfiable with nondegenerate variance: the
Rademacher function `b ↦ ±1` under the fair coin satisfies `ClassHyp` with `s² = 1`
(`P g = 0`, `P g² = 1`). -/
theorem classHyp_fairCoin :
    ClassHyp fairCoin (fun (_ : Fin 1) (b : Bool) => if b then (1 : ℝ) else -1) 1 where
  meas _ := measurable_of_finite _
  abs_le_one _ b := by cases b <;> simp
  integral_eq_zero _ := by rw [integral_fairCoin]; norm_num
  integral_sq_le _ := by rw [integral_fairCoin]; norm_num

/-- The finite-class Laplace transform bound applied to the Rademacher example (non-vacuity of
`ClassHyp.integral_exp_le`). -/
example (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y, exp (x * ((∫ y', supSum (fun (_ : Fin 1) (b : Bool) => if b then (1 : ℝ) else -1) y'
      ∂Measure.pi (fun _ : Fin n => fairCoin)) -
        supSum (fun (_ : Fin 1) (b : Bool) => if b then (1 : ℝ) else -1) y))
      ∂Measure.pi (fun _ : Fin n => fairCoin) ≤
      exp ((2 * ∫ y, supSum (fun (_ : Fin 1) (b : Bool) => if b then (1 : ℝ) else -1) y
        ∂Measure.pi (fun _ : Fin n => fairCoin) + n * 1) * kleinRioPhi x) :=
  classHyp_fairCoin.integral_exp_le hx

/-- Non-vacuity of **Theorem 2.15.11** (`measureReal_iSup_empProc_le_sub_le`): it applies to the
class `{f}`, `f(b) = ±1`, under the fair coin, with `b = 1`, `σ² = 1` and
`w = max(1, σ² + 2n^{−1/2} E sup 𝔾ₙ f)`. -/
example (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let f : Bool → ℝ := fun b => if b then 1 else -1
    let w : ℝ := max 1 (1 + 2 * 1 * (√n)⁻¹ * ∫ y, (⨆ g : ({f} : Set (Bool → ℝ)),
      empProc fairCoin (g : Bool → ℝ) y) ∂Measure.pi (fun _ : Fin n => fairCoin))
    (Measure.pi fun _ : Fin n => fairCoin).real
      {y | (⨆ g : ({f} : Set (Bool → ℝ)), empProc fairCoin (g : Bool → ℝ) y) ≤
        (∫ y', (⨆ g : ({f} : Set (Bool → ℝ)), empProc fairCoin (g : Bool → ℝ) y')
          ∂Measure.pi (fun _ : Fin n => fairCoin)) - t} ≤
      exp (-(n * w / (9 * 1 ^ 2)) * Talagrand.bennettH (1 + 3 * 1 * t / (√n * w))) := by
  intro f w
  have hf0 : ∫ b, f b ∂fairCoin = 0 := by rw [integral_fairCoin]; norm_num [f]
  refine measureReal_iSup_empProc_le_sub_le _ (Set.countable_singleton f)
    (fun g hg => by rw [hg]; exact measurable_of_finite _) one_pos (fun g hg x => ?_)
    (fun g hg => ?_) (lt_of_lt_of_le one_pos (le_max_left _ _)) (le_max_right _ _) ht
  · rw [hg, hf0, sub_zero]; cases x <;> simp [f]
  · rw [hg]
    refine (variance_le_expectation_sq (measurable_of_finite f).aestronglyMeasurable).trans ?_
    rw [integral_fairCoin]; norm_num [f]

end Example

end EmpiricalProcess.KleinRio
