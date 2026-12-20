/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.QuasiHadamardRiskDirectional
import Mathlib.Topology.UniformSpace.Dini

/-!
# Quasi-Hadamard derivative of risk functionals with a compact Kusuoka family

V. Krätschmer, A. Schied and H. Zähle, *Quasi-Hadamard differentiability of general risk
functionals and its application*, Statistics & Risk Modeling 32 (2015), 25–47 (KSZ15).
Encodings as in `Literature/QuasiHadamardRiskDirectional.lean`: `distortionFunctional ν g b F =
∫ (g(F(x)) − b(x)) dν(x)`, increments `weightedEmbedOf w e`, `h ↦ w e(h)`, along a bounded
measurable evaluation `e` (`IsBoundedEval`), and the one-sided directional derivative
`concaveDirDeriv g a v = g′(a+) v⁺ − g′(a−) v⁻`.

## The source

KSZ15, Theorem 2.4 (p. 28): for a law-invariant coherent risk measure `ρ` with compact Kusuoka
set `𝒢_ρ` (Theorem 2.2, p. 27), under Assumptions 2.1 and 2.3, `R_ρ = sup_{g ∈ 𝒢_ρ} R_g` is
quasi-Hadamard differentiable at `F₀` with derivative (7)
`v ↦ lim_{ε ↓ 0} sup_{g ∈ 𝒢_ρ(F₀, ε)} ∫ g′(F₀(x)) v(x) dx`, `𝒢_ρ(F₀, ε) = {g | R_ρ(F₀) − ε ≤
R_g(F₀)}`, and, under an extra integrability condition, (8)
`v ↦ sup_{g ∈ 𝒢_ρ(F₀)} ∫ g′(F₀(x)) v(x) dx` over the maximizers. The proof (Section 4.3,
pp. 36–41) writes `R_ρ = S_ρ ∘ T_ρ` with `T_ρ(F) = (R_g(F))_{g ∈ 𝒢_ρ} ∈ ℓ^∞(𝒢_ρ)` and
`S_ρ(x) = sup_g x_g`, cites the Hadamard directional derivative of `S_ρ` from W. Römisch,
*Delta method, infinite dimensional* (Encyclopedia of Statistical Sciences, 2004),
Proposition 1, and proves the quasi-Hadamard differentiability of `T_ρ` into `ℓ^∞(𝒢_ρ)`,
i.e. the uniformity over `𝒢_ρ` of the convergence of the difference quotients (Steps 1–4).

## Main declarations

* `epsActiveSup x w ε = sup {w_i | sup x − ε ≤ x_i}` and `supDirDeriv x w = inf_{ε > 0}` of it,
  the limit as `ε ↓ 0` (`tendsto_epsActiveSup`).
* `tendsto_quot_iSup` (**Danskin's theorem for the supremum map on `ℓ^∞(ι)`**, the statement
  cited from Römisch, proved here): if `(y_n − x)/t_n → w` uniformly on `ι` (`t_n ↓ 0`, `x`
  bounded above, `w` bounded), then `(sup y_n − sup x)/t_n → supDirDeriv x w`. No topology on
  `ι`. `abs_supDirDeriv_sub_le`: the derivative is `1`-Lipschitz in `w` for the sup-norm.
* `supDirDeriv_eq_sSup_argmax`: on a compact `ι`, for `x` and `w` upper semicontinuous, the set
  of maximizers of `x` is nonempty and `supDirDeriv x w = sup_{argmax x} w` (from (7) to (8)).
* `QuasiHadamardDirDiff.iSup`: the supremum of a family of functionals whose difference
  quotients converge uniformly in the index is quasi-Hadamard directionally differentiable
  with derivative `h ↦ supDirDeriv (φ_i(θ))_i (φ′_i(h))_i` (Danskin and the chain rule).
* `tendstoUniformly_quot_concaveDirDeriv`: for a compact family of concave distortions with
  `i ↦ g_i(u)` and `i ↦ g_i′(a±)` continuous, the scalar difference quotients at `a ∈ (0, 1]`
  converge uniformly in `i` (Dini's theorem); `tendstoUniformly_quot_distortionFunctional_concave`
  lifts this to the distortion functionals by dominated convergence along index sequences.
* `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval` (**KSZ15, Theorem 2.4, (7)**)
  and `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax` (**(8)**), for a
  compact family `(g_i)_{i ∈ ι}`.
* Non-vacuity: `quasiHadamardDirDiff_iSup_polyMixDistortion_uniformCDF`: the family
  `g_c = (1 − c)(2u − u²) + c(7u/3 − 2u² + 2u³/3)`, `c ∈ [0, 1]`, at the uniform distribution
  function, where every index is active, with the non-linear derivative
  `h ↦ max(7h/16, 15h/32)` along `h · 1_{(0, 1/4]}` (`polyMix_deriv_not_linear`). Since `g_c`
  is affine in `c`, the supremum over the infinite family is carried by the two endpoints
  `c ∈ {0, 1}`: the example checks every hypothesis of the infinite-family theorem, but its
  derivative coincides with that of the two-element family (`QuasiHadamardDirDiff.finset_sup'`).
  A witness whose supremum is not carried by finitely many fixed indices (a family nonlinear in
  `c` with directions in at least two dimensions) is not formalized.

## Generality relative to the source, and deviations

* The Danskin theorem is proved for an arbitrary index set; KSZ15 cite it from Römisch (2004),
  of which no copy was consulted. Formula (7) is `supDirDeriv`; the step from (7) to (8) uses
  the upper semicontinuity of both `g ↦ R_g(F₀)` and `g ↦ ∫ g′(F₀) v` on the compact `𝒢_ρ`
  (`supDirDeriv_eq_sSup_argmax`). For a general compact index set the second cannot be
  dropped: with `ι = [0, 1]`, `x_i = −i`, `w = 1_{(0,1]}`, (7) gives `1` and (8) gives `0`. In
  KSZ15's setting it is their Lemma 4.1 (i), p. 35; the (8) theorem here obtains the analogue
  (continuity of `i ↦ ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν`) from the continuity of the
  one-sided derivatives in `i` and dominated convergence.
* The Kusuoka family is an arbitrary nonempty compact space `ι` with `i ↦ g_i(u)` continuous
  for each `u ∈ [0, 1]` (implied by compactness in the uniform metric, KSZ15, Theorem 2.2 (i));
  the Kusuoka representation itself (KSZ15, Theorem 2.2, cited there from Belomestny and
  Krätschmer (2012) and Krätschmer and Zähle (2011)) and Assumption 2.1 are not formalized: the
  functional is `sup_i R_{g_i}` for the given family. The domination `|w| distortionSlope g_i γ ∘
  F ≤ Φ` with one integrable `Φ` stands for Assumption 2.3 (b) combined with Theorem 2.2 (ii)
  (`g ≤ g_ρ`, so `distortionSlope g γ a ≤ g_ρ(γ a)/(γ a)`).
* **KSZ15's Assumption 2.3 (a)** (`F₀` piecewise `C¹` with positive derivative) **is replaced**
  by: for a.e. `x` with `w(x) ≠ 0`, `i ↦ g_i′(F(x)+)` and `i ↦ g_i′(F(x)−)` are continuous.
  Neither condition implies the other. The replacement allows flat or discontinuous `F`, any
  measure space and weight, increments with jumps (bounded measurable evaluations; KSZ15 need
  `v ∈ C_{ϕ,F₀}` for the quantile argument of Step 2), arbitrary tangent sets, and no
  differentiability of the `g_i` (one-sided derivatives replace `g′`). It holds (argument not
  formalized) when, for a.e. `x` with `w(x) ≠ 0`, `F(x) < 1` and every `g_i` is differentiable
  at `F(x)`: `g′(a+)` is a supremum and `g′(a−)` an infimum of difference quotients continuous
  in `i`, so they are lower and upper semicontinuous and coincide. It excludes families whose
  kinks move continuously across a set of levels of positive measure, e.g.
  `g_c(u) = min(u/c, 1)`, `c ∈ [α, β]`, which
  KSZ15 cover through the change of variables `t = F₀(x)` and the uniform convergence of the
  quantile difference quotients. Such families (including `min(u/c, 1)` itself) are covered by
  the general theorems of `Literature/QuasiHadamardRiskLevelSet.lean`, by another route, under a
  level-set condition (`ν {F = s, w ≠ 0} = 0` for `s ∈ (0, 1]`) implied by Assumption 2.3 (a);
  the formal witness there uses a mixture of the mean and `min(u/c, 1)`. In particular
  Assumption 2.3 (a) does not imply the replacement: each concave `g` has countably many kinks,
  so for each single `g` the set of `x` with `F₀(x)` a kink is null, but for an uncountable
  family the union of the kink sets may have positive measure (the example above, with `F₀`
  uniform).
* In (7), `sup_i R_{g_i}(F) < ∞` is a hypothesis (KSZ15: `ρ` is finite); in (8) it follows from
  the domination `|g_i ∘ F − b| ≤ Ψ`, which is the analogue of KSZ15's
  `∫_{−∞}^0 g_ρ(δ F₀(x)) dx < ∞` and gives the continuity of `i ↦ R_{g_i}(F)`
  (KSZ15, Theorem 2.2 (v)); `ι` is then also assumed first countable.
* Source misprints: KSZ15, p. 36, states that `T_ρ` is
  quasi-Hadamard differentiable "tangentially to `D_{ϕ,F₀}⟨D_{ϕ,F₀}⟩`" while (23) defines the
  derivative only for `v ∈ C_{ϕ,F₀}` and the proof (p. 37) takes `v ∈ C_{ϕ,F₀}`; the tangent
  space should read `C_{ϕ,F₀}`. KSZ15, p. 37, "By Assumption 2.3 (b), there exist `r ∈ ℕ₀` and
  `a₀ < ⋯ < a_{r+1}` such that `F₀` is continuously differentiable with strictly positive
  derivative on `(a_{i−1}, a_i)`" should cite Assumption 2.3 (a). A missing cross-reference:
  p. 37 derives (8) from (7) citing Theorem 2.2 (i), (v); the step also uses the continuity of
  `g ↦ ∫ g′(F₀(x)) v(x) dx` on `𝒢_ρ`, which is Lemma 4.1 (i), p. 35, not cited there.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set
section Danskin

variable {ι : Type*}

/-- The supremum of `w` over the `ε`-active indices `{i | sup_j x_j − ε ≤ x_i}` of `x`. -/
noncomputable def epsActiveSup (x w : ι → ℝ) (ε : ℝ) : ℝ :=
  sSup (w '' {i | (⨆ j, x j) - ε ≤ x i})

/-- The directional derivative of the supremum map at `x` in the direction `w`:
`inf_{ε > 0} sup {w_i | sup_j x_j − ε ≤ x_i}`, the limit as `ε ↓ 0` of `epsActiveSup x w ε`
(`tendsto_epsActiveSup`). -/
noncomputable def supDirDeriv (x w : ι → ℝ) : ℝ :=
  ⨅ ε : Ioi (0 : ℝ), epsActiveSup x w ε

variable [Nonempty ι] {x w w' : ι → ℝ} {M ε : ℝ}

theorem nonempty_epsActive (hε : 0 < ε) :
    {i | (⨆ j, x j) - ε ≤ x i}.Nonempty := by
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ j, x j) hε)
  exact ⟨i, hi.le⟩

omit [Nonempty ι] in
theorem bddAbove_image_of_abs_le (hw : ∀ i, |w i| ≤ M) (s : Set ι) : BddAbove (w '' s) :=
  ⟨M, by rintro _ ⟨i, -, rfl⟩; exact (le_abs_self _).trans (hw i)⟩

omit [Nonempty ι] in
theorem le_epsActiveSup (hw : ∀ i, |w i| ≤ M) {i : ι} (hi : (⨆ j, x j) - ε ≤ x i) :
    w i ≤ epsActiveSup x w ε :=
  le_csSup (bddAbove_image_of_abs_le hw _) ⟨i, hi, rfl⟩

theorem epsActiveSup_le {c : ℝ} (hε : 0 < ε)
    (h : ∀ i, (⨆ j, x j) - ε ≤ x i → w i ≤ c) : epsActiveSup x w ε ≤ c :=
  csSup_le ((nonempty_epsActive hε).image w) (by rintro _ ⟨i, hi, rfl⟩; exact h i hi)

theorem neg_le_epsActiveSup (hw : ∀ i, |w i| ≤ M) (hε : 0 < ε) :
    -M ≤ epsActiveSup x w ε := by
  obtain ⟨i, hi⟩ := nonempty_epsActive (x := x) hε
  exact (neg_le_of_abs_le (hw i)).trans (le_epsActiveSup hw hi)

theorem epsActiveSup_mono (hw : ∀ i, |w i| ≤ M) {ε ε' : ℝ}
    (hε : 0 < ε) (hεε' : ε ≤ ε') : epsActiveSup x w ε ≤ epsActiveSup x w ε' :=
  epsActiveSup_le hε fun _ hi => le_epsActiveSup hw (by linarith)

theorem bddBelow_range_epsActiveSup (hw : ∀ i, |w i| ≤ M) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => epsActiveSup x w ε) :=
  ⟨-M, by rintro _ ⟨ε, rfl⟩; exact neg_le_epsActiveSup hw ε.2⟩

theorem supDirDeriv_le_epsActiveSup (hw : ∀ i, |w i| ≤ M)
    (hε : 0 < ε) : supDirDeriv x w ≤ epsActiveSup x w ε :=
  ciInf_le (bddBelow_range_epsActiveSup hw) ⟨ε, hε⟩

theorem neg_le_supDirDeriv (hw : ∀ i, |w i| ≤ M) :
    -M ≤ supDirDeriv x w :=
  le_ciInf fun ε => neg_le_epsActiveSup hw ε.2

omit [Nonempty ι] in
theorem exists_epsActiveSup_lt {η : ℝ}
    (hη : 0 < η) : ∃ ε, 0 < ε ∧ epsActiveSup x w ε < supDirDeriv x w + η := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  obtain ⟨ε, hε⟩ := exists_lt_of_ciInf_lt (f := fun ε : Ioi (0 : ℝ) => epsActiveSup x w ε)
    (lt_add_of_pos_right (supDirDeriv x w) hη)
  exact ⟨ε, ε.2, hε⟩

/-- Formula (7) of Krätschmer, Schied and Zähle (2015): `supDirDeriv x w` is the limit as
`ε ↓ 0` of the suprema of `w` over the `ε`-active indices. -/
theorem tendsto_epsActiveSup (hw : ∀ i, |w i| ≤ M) :
    Tendsto (epsActiveSup x w) (𝓝[>] 0) (𝓝 (supDirDeriv x w)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le (supDirDeriv_le_epsActiveSup hw hε)
  · obtain ⟨ε₀, hε₀, hlt⟩ := exists_epsActiveSup_lt (sub_pos.2 ha)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₀] with ε hε hε'
    exact (epsActiveSup_mono hw hε hε'.2.le).trans_lt (by linarith)

/-- The derivative of the supremum map is `1`-Lipschitz in the direction for the sup-norm. -/
theorem supDirDeriv_le_add (hw : ∀ i, |w i| ≤ M)
    {M' η : ℝ} (hw' : ∀ i, |w' i| ≤ M') (h : ∀ i, w i ≤ w' i + η) :
    supDirDeriv x w ≤ supDirDeriv x w' + η := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun ε => ?_
  rw [sub_le_iff_le_add]
  refine (supDirDeriv_le_epsActiveSup hw ε.2).trans (epsActiveSup_le ε.2 fun i hi => ?_)
  exact (h i).trans (by linarith [le_epsActiveSup (x := x) hw' hi])

theorem abs_supDirDeriv_sub_le (hw : ∀ i, |w i| ≤ M)
    {M' η : ℝ} (hw' : ∀ i, |w' i| ≤ M') (h : ∀ i, |w i - w' i| ≤ η) :
    |supDirDeriv x w - supDirDeriv x w'| ≤ η := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [supDirDeriv_le_add (x := x) hw hw' fun i => by linarith [(abs_le.1 (h i)).2]]
  · linarith [supDirDeriv_le_add (x := x) hw' hw fun i => by linarith [(abs_le.1 (h i)).1]]

/-- **Danskin's theorem for the supremum map on `ℓ^∞(ι)`**, in sequential form: if
`(y_n − x)/t_n → w` uniformly on `ι`, with `t_n > 0`, `t_n → 0`, `x` bounded above and `w`
bounded, then `(sup y_n − sup x)/t_n → supDirDeriv x w`. No topology or compactness on `ι`. -/
theorem tendsto_quot_iSup (hx : BddAbove (range x)) (hw : ∀ i, |w i| ≤ M) {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) {y : ℕ → ι → ℝ}
    (hy : TendstoUniformly (fun n i => (t n)⁻¹ * (y n i - x i)) w atTop) :
    Tendsto (fun n => (t n)⁻¹ * ((⨆ i, y n i) - ⨆ i, x i)) atTop (𝓝 (supDirDeriv x w)) := by
  set S := ⨆ i, x i
  set D := supDirDeriv x w
  have hM : 0 ≤ M := (abs_nonneg _).trans (hw (Classical.arbitrary ι))
  have hxS : ∀ i, x i ≤ S := fun i => le_ciSup hx i
  -- the two-sided bounds on `y n i` from the uniform convergence
  have hbd : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i,
      x i + t n * (w i - η) ≤ y n i ∧ y n i ≤ x i + t n * (w i + η) := by
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.1 hy η hη] with n hn i
    have h1 := hn i
    rw [Real.dist_eq, abs_lt] at h1
    have htn := ht n
    have e : y n i = x i + t n * ((t n)⁻¹ * (y n i - x i)) := by field_simp; ring
    constructor
    · rw [e]; nlinarith
    · rw [e]; nlinarith
  have hbddy : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, BddAbove (range (y n)) := by
    intro η hη
    filter_upwards [hbd η hη] with n hn
    exact ⟨S + t n * (M + η), by
      rintro _ ⟨i, rfl⟩
      have := (hn i).2
      have h2 : w i ≤ M := (le_abs_self _).trans (hw i)
      nlinarith [hxS i, ht n]⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower bound
    set η := (D - a) / 3 with hηdef
    have hη : 0 < η := by rw [hηdef]; linarith
    filter_upwards [hbd η hη, hbddy η hη] with n hn hyb
    have hε : 0 < t n * η := mul_pos (ht n) hη
    have hE := supDirDeriv_le_epsActiveSup (x := x) hw hε
    obtain ⟨_, ⟨i, hi, rfl⟩, hwi⟩ := exists_lt_of_lt_csSup
      ((nonempty_epsActive hε).image w) (sub_lt_self (epsActiveSup x w (t n * η)) hη)
    have hyi : y n i ≤ ⨆ j, y n j := le_ciSup hyb i
    have h1 := (hn i).1
    have key : t n * (w i - 2 * η) ≤ (⨆ j, y n j) - S := by
      simp only [mem_ofPred_eq] at hi
      nlinarith
    have : w i - 2 * η ≤ (t n)⁻¹ * ((⨆ j, y n j) - S) := by
      rw [le_inv_mul_iff₀ (ht n)]; linarith
    linarith
  · -- upper bound
    set η := (a - D) / 3 with hηdef
    have hη : 0 < η := by rw [hηdef]; linarith
    obtain ⟨ε, hε, hlt⟩ := exists_epsActiveSup_lt hη
    have hsmall : ∀ᶠ n in atTop, t n * (2 * M + 1) < ε := by
      have := (ht0.mul_const (2 * M + 1)).eventually (gt_mem_nhds (by simpa using hε))
      exact this
    filter_upwards [hbd η hη, hsmall] with n hn hsm
    have hE := neg_le_epsActiveSup (x := x) hw hε
    have hall : ∀ i, y n i ≤ S + t n * (epsActiveSup x w ε + η) := by
      intro i
      have h2 := (hn i).2
      by_cases hi : S - ε ≤ x i
      · have := le_epsActiveSup (x := x) hw hi
        nlinarith [hxS i, ht n]
      · push Not at hi
        have h3 : w i ≤ M := (le_abs_self _).trans (hw i)
        nlinarith [ht n]
    have hsup : (⨆ j, y n j) ≤ S + t n * (epsActiveSup x w ε + η) := ciSup_le hall
    have : (t n)⁻¹ * ((⨆ j, y n j) - S) ≤ epsActiveSup x w ε + η := by
      rw [inv_mul_le_iff₀ (ht n)]; linarith
    linarith


omit [Nonempty ι] in
/-- Uniform convergence on `ι` of real functions follows from convergence along every sequence of
indices. -/
theorem tendstoUniformly_of_forall_seq {F : ℕ → ι → ℝ} {f : ι → ℝ}
    (h : ∀ j : ℕ → ι, Tendsto (fun n => F n (j n) - f (j n)) atTop (𝓝 0)) :
    TendstoUniformly F f atTop := by
  classical
  refine Metric.tendstoUniformly_iff.2 fun η hη => ?_
  by_contra hne
  rw [not_eventually] at hne
  simp only [not_forall, not_lt] at hne
  have hne' := hne
  let j : ℕ → ι := fun n => if hn : ∃ i, η ≤ dist (f i) (F n i) then hn.choose else
    (hne.exists.choose_spec).choose
  have hj : ∃ᶠ n in atTop, η ≤ dist (f (j n)) (F n (j n)) := hne'.mono fun n hn => by
    simp only [j, hn, ↓reduceDIte]
    exact hn.choose_spec
  have hlim := (h j).eventually (Metric.ball_mem_nhds 0 hη)
  obtain ⟨n, h1, h2⟩ := (hj.and_eventually hlim).exists
  simp only [Real.dist_eq, sub_zero] at h2
  rw [Real.dist_eq, abs_sub_comm] at h1
  linarith

/-- **Formula (8) from (7)**: on a compact space, for `x` and `w` upper semicontinuous (and `w`
bounded), the maximizers of `x` form a nonempty set and the limit over the `ε`-active sets is the
supremum of `w` over the maximizers. -/
theorem supDirDeriv_eq_sSup_argmax [TopologicalSpace ι] [CompactSpace ι]
    (hx : UpperSemicontinuous x) (hwu : UpperSemicontinuous w) (hw : ∀ i, |w i| ≤ M) :
    {i | ∀ j, x j ≤ x i}.Nonempty ∧
      supDirDeriv x w = sSup (w '' {i | ∀ j, x j ≤ x i}) := by
  obtain ⟨a, -, ha⟩ := UpperSemicontinuousOn.exists_isMaxOn (f := x) univ_nonempty
    isCompact_univ (hx.upperSemicontinuousOn univ)
  have hxa : ∀ j, x j ≤ x a := fun j => ha (mem_univ j)
  have hbdd : BddAbove (range x) := ⟨x a, by rintro _ ⟨j, rfl⟩; exact hxa j⟩
  set S := ⨆ j, x j
  have hA : {i | ∀ j, x j ≤ x i}.Nonempty := ⟨a, hxa⟩
  have hAS : ∀ i ∈ {i | ∀ j, x j ≤ x i}, x i = S := fun i hi =>
    le_antisymm (le_ciSup hbdd i) (ciSup_le hi)
  refine ⟨hA, le_antisymm ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    set s := sSup (w '' {i | ∀ j, x j ≤ x i})
    set c := (s + supDirDeriv x w) / 2 with hc
    let K : ℕ → Set ι := fun n => {i | S - 1 / ((n : ℝ) + 1) ≤ x i} ∩ {i | c ≤ w i}
    have hKn : ∀ n, (K n).Nonempty := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt' : c < epsActiveSup x w (1 / ((n : ℝ) + 1)) :=
        (by rw [hc]; linarith : c < supDirDeriv x w).trans_le (supDirDeriv_le_epsActiveSup hw hε)
      obtain ⟨_, ⟨i, hi, rfl⟩, hwi⟩ := exists_lt_of_lt_csSup
        ((nonempty_epsActive (x := x) hε).image w) hlt'
      exact ⟨i, hi, hwi.le⟩
    have hKc : ∀ n, IsClosed (K n) := fun n =>
      (hx.isClosed_preimage _).inter (hwu.isClosed_preimage c)
    have hKd : ∀ n, K (n + 1) ⊆ K n := by
      intro n i hi
      obtain ⟨h1, h2⟩ := hi
      refine ⟨?_, h2⟩
      simp only [mem_ofPred_eq] at h1 ⊢
      push_cast at h1
      have : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    obtain ⟨i, hi⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKd hKn
      (hKc 0).isCompact hKc
    rw [mem_iInter] at hi
    have hxi : S ≤ x i := by
      by_contra hlt2
      push Not at hlt2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt2)
      linarith [(hi n).1.out]
    have hiA : i ∈ {i | ∀ j, x j ≤ x i} := fun j => (le_ciSup hbdd j).trans hxi
    have : w i ≤ s := le_csSup (bddAbove_image_of_abs_le hw _) ⟨i, hiA, rfl⟩
    have h0 : c ≤ w i := (hi 0).2
    rw [hc] at h0
    linarith
  · refine le_ciInf fun ε => csSup_le (hA.image w) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact le_epsActiveSup hw (by rw [hAS i hi]; linarith [ε.2.out])

end Danskin

section QuasiHadamardSup

variable {V E₀ ι : Type*} [Nonempty ι] [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] {φ : ι → V → ℝ} {φ' : ι → E₀ → ℝ} {Vφ : Set V} {θ : V}
  {j : E₀ →ₗ[ℝ] V} {C₀ : Set E₀}

/-- **The supremum of an infinite family of quasi-Hadamard directionally differentiable
functionals** (Danskin's theorem combined with the chain rule): if the difference quotients of
the family converge uniformly over the index set, `x ↦ ⨆ i, φ_i(x)` is quasi-Hadamard
directionally differentiable at `θ` with derivative
`h ↦ lim_{ε ↓ 0} sup {φ′_i(h) | φ_i(θ) ≥ sup_k φ_k(θ) − ε}` (`supDirDeriv`, `tendsto_epsActiveSup`).
Hypotheses: `i ↦ φ_i(θ)` bounded above; for `h ∈ C₀`, `i ↦ φ′_i(h)` bounded and
`h ↦ (φ′_i(h))_i` continuous on `C₀` for the sup-norm over `i`; and for all admissible sequences
`(t_n, h_n → h₀ ∈ C₀)`, `(φ_i(θ + t_n j(h_n)) − φ_i(θ))/t_n → φ′_i(h₀)` uniformly in `i`, i.e. the
map `x ↦ (φ_i(x))_i` into `ℓ^∞(ι)` is quasi-Hadamard directionally differentiable. No topology
on `ι` is needed. -/
theorem QuasiHadamardDirDiff.iSup (hbdd : BddAbove (range fun i => φ i θ))
    (hφ'bdd : ∀ h ∈ C₀, ∃ M, ∀ i, |φ' i h| ≤ M)
    (hcont : ∀ h₀ ∈ C₀, TendstoUniformly (fun h i => φ' i h) (fun i => φ' i h₀) (𝓝[C₀] h₀))
    (hφ : ∀ (t : ℕ → ℝ) (h : ℕ → E₀) (h₀ : E₀), h₀ ∈ C₀ → (∀ n, 0 < t n) →
      Tendsto t atTop (𝓝 0) → Tendsto h atTop (𝓝 h₀) → (∀ n, θ + t n • j (h n) ∈ Vφ) →
      TendstoUniformly (fun n i => (t n)⁻¹ * (φ i (θ + t n • j (h n)) - φ i θ))
        (fun i => φ' i h₀) atTop) :
    QuasiHadamardDirDiff (fun v => ⨆ i, φ i v) Vφ θ j C₀
      (fun h => supDirDeriv (fun i => φ i θ) (fun i => φ' i h)) := by
  refine ⟨fun h₀ h₀C => ?_, fun t h h₀ h₀C ht ht0 hh hdom => ?_⟩
  · obtain ⟨M₀, hM₀⟩ := hφ'bdd h₀ h₀C
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 (hcont h₀ h₀C) (η / 2) (half_pos hη),
      self_mem_nhdsWithin] with h hh' hhC
    obtain ⟨M, hM⟩ := hφ'bdd h hhC
    rw [Real.dist_eq]
    refine (abs_supDirDeriv_sub_le hM hM₀ fun i => ?_).trans_lt (half_lt_self hη)
    have := hh' i
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  · obtain ⟨M, hM⟩ := hφ'bdd h₀ h₀C
    simpa only [smul_eq_mul] using
      tendsto_quot_iSup hbdd hM ht ht0 (hφ t h h₀ h₀C ht ht0 hh hdom)

end QuasiHadamardSup


section UniformOneSided

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {g : ι → ℝ → ℝ} {a : ℝ}

theorem slope_le_distortionRightDeriv {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (ha : 0 < a) (ha1 : a < 1) {y : ℝ} (hy : a < y) (hy1 : y ≤ 1) :
    slope g a y ≤ distortionRightDeriv g a := by
  have hanti := hg.slope_anti ⟨ha.le, ha1.le⟩
  refine ge_of_tendsto (tendsto_slope_distortionRightDeriv hg ha ha1) ?_
  filter_upwards [Ioo_mem_nhdsGT hy] with y' hy'
  exact hanti ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ne_of_gt hy'.1⟩
    ⟨⟨by linarith, hy1⟩, ne_of_gt hy⟩ hy'.2.le

theorem distortionLeftDeriv_le_slope {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (ha : 0 < a) (ha1 : a ≤ 1) {y : ℝ} (hy : y < a)
    (hy0 : 0 ≤ y) : distortionLeftDeriv g a ≤ slope g a y := by
  have hanti := hg.slope_anti ⟨ha.le, ha1⟩
  refine le_of_tendsto (tendsto_slope_distortionLeftDeriv hg hm ha ha1) ?_
  filter_upwards [Ioo_mem_nhdsLT hy] with y' hy'
  exact hanti ⟨⟨hy0, by linarith⟩, ne_of_lt hy⟩
    ⟨⟨by linarith [hy'.1], by linarith [hy'.2]⟩, ne_of_lt hy'.2⟩ hy'.1.le

/-- **Uniform right slopes** (Dini): on a compact family of concave functions on `[0, 1]` with
`i ↦ g_i(u)` continuous for every `u ∈ [0, 1]` and `i ↦ g_i′(a+)` continuous, the right slopes
at `a ∈ (0, 1)` converge to `g_i′(a+)` uniformly in `i`. -/
theorem exists_forall_abs_slope_sub_distortionRightDeriv_le
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (ha : 0 < a) (hR : Continuous fun i => distortionRightDeriv (g i) a) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y, a < y → y < a + δ → y ≤ 1 → ∀ i,
      |slope (g i) a y - distortionRightDeriv (g i) a| ≤ η := by
  rcases lt_or_ge a 1 with ha1 | ha1
  swap
  · exact ⟨1, one_pos, fun y hy _ hy1 => absurd (hy.trans_le hy1) (not_lt.2 ha1)⟩
  set y : ℕ → ℝ := fun k => a + (1 - a) / ((k : ℝ) + 2) with hydef
  have hpos : ∀ k : ℕ, 0 < (1 - a) / ((k : ℝ) + 2) := fun k => div_pos (by linarith)
    (by positivity)
  have hy1 : ∀ k : ℕ, y k ≤ 1 := fun k => by
    have : (1 - a) / ((k : ℝ) + 2) ≤ 1 - a :=
      div_le_self (by linarith) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [hydef]; linarith
  have hmono : Monotone fun (k : ℕ) (i : ι) => slope (g i) a (y k) := by
    intro k l hkl i
    have hanti := (hg i).slope_anti ⟨ha.le, ha1.le⟩
    have hle : y l ≤ y k := by
      simp only [hydef, add_le_add_iff_left]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by have : (k : ℝ) ≤ l := Nat.cast_le.2 hkl; linarith)
    exact hanti ⟨⟨by linarith [hpos l], hy1 l⟩, ne_of_gt (by linarith [hpos l])⟩
      ⟨⟨by linarith [hpos k], hy1 k⟩, ne_of_gt (by linarith [hpos k])⟩ hle
  have hcont : ∀ k : ℕ, Continuous fun i => slope (g i) a (y k) := by
    intro k
    simp only [slope_def_field]
    exact ((hgc _ ⟨by linarith [hpos k], hy1 k⟩).sub (hgc a ⟨ha.le, ha1.le⟩)).div_const _
  have hlim : ∀ i, Tendsto (fun k => slope (g i) a (y k)) atTop
      (𝓝 (distortionRightDeriv (g i) a)) := by
    intro i
    refine (tendsto_slope_distortionRightDeriv (hg i) ha ha1).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
    · simpa [hydef] using tendsto_const_nhds.add (tendsto_const_div_natCast_add_two (1 - a))
    · show a < y k
      linarith [hpos k]
  have hD := Monotone.tendstoUniformly_of_forall_tendsto hcont hmono hR hlim
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.1 hD η hη).exists
  refine ⟨(1 - a) / ((K : ℝ) + 2), hpos K, fun z hz hzK hz1 i => ?_⟩
  have h1 : slope (g i) a (y K) ≤ slope (g i) a z :=
    (hg i).slope_anti ⟨ha.le, ha1.le⟩ ⟨⟨by linarith, hz1⟩, ne_of_gt hz⟩
      ⟨⟨by linarith [hpos K], hy1 K⟩, ne_of_gt (by linarith [hpos K])⟩
      (by simp only [hydef]; linarith)
  have h2 := slope_le_distortionRightDeriv (hg i) ha ha1 hz hz1
  have h3 := hK i
  rw [Real.dist_eq, abs_lt] at h3
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform left slopes** (Dini): the analogue of
`exists_forall_abs_slope_sub_distortionRightDeriv_le` for left slopes at `a ∈ (0, 1]`. -/
theorem exists_forall_abs_slope_sub_distortionLeftDeriv_le
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (ha : 0 < a) (ha1 : a ≤ 1) (hL : Continuous fun i => distortionLeftDeriv (g i) a) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ y, a - δ < y → y < a → 0 ≤ y → ∀ i,
      |slope (g i) a y - distortionLeftDeriv (g i) a| ≤ η := by
  set y : ℕ → ℝ := fun k => a - a / ((k : ℝ) + 2) with hydef
  have hpos : ∀ k : ℕ, 0 < a / ((k : ℝ) + 2) := fun k => div_pos ha (by positivity)
  have hy0 : ∀ k : ℕ, 0 ≤ y k := fun k => by
    have : a / ((k : ℝ) + 2) ≤ a :=
      div_le_self ha.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    simp only [hydef]; linarith
  have hanti : Antitone fun (k : ℕ) (i : ι) => slope (g i) a (y k) := by
    intro k l hkl i
    have hsl := (hg i).slope_anti ⟨ha.le, ha1⟩
    have hle : y k ≤ y l := by
      simp only [hydef, sub_le_sub_iff_left]
      exact div_le_div_of_nonneg_left ha.le (by positivity)
        (by have : (k : ℝ) ≤ l := Nat.cast_le.2 hkl; linarith)
    exact hsl ⟨⟨hy0 k, by linarith [hpos k]⟩, ne_of_lt (by linarith [hpos k])⟩
      ⟨⟨hy0 l, by linarith [hpos l]⟩, ne_of_lt (by linarith [hpos l])⟩ hle
  have hcont : ∀ k : ℕ, Continuous fun i => slope (g i) a (y k) := by
    intro k
    simp only [slope_def_field]
    exact ((hgc _ ⟨hy0 k, by linarith [hpos k]⟩).sub (hgc a ⟨ha.le, ha1⟩)).div_const _
  have hlim : ∀ i, Tendsto (fun k => slope (g i) a (y k)) atTop
      (𝓝 (distortionLeftDeriv (g i) a)) := by
    intro i
    refine (tendsto_slope_distortionLeftDeriv (hg i) (hm i) ha ha1).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩)
    · simpa [hydef] using tendsto_const_nhds.sub (tendsto_const_div_natCast_add_two a)
    · show y k < a
      linarith [hpos k]
  have hD := Antitone.tendstoUniformly_of_forall_tendsto hcont hanti hL hlim
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.1 hD η hη).exists
  refine ⟨a / ((K : ℝ) + 2), hpos K, fun z hzK hz hz0 i => ?_⟩
  have h1 : slope (g i) a z ≤ slope (g i) a (y K) :=
    (hg i).slope_anti ⟨ha.le, ha1⟩ ⟨⟨hy0 K, by linarith [hpos K]⟩, ne_of_lt (by linarith [hpos K])⟩
      ⟨⟨hz0, by linarith⟩, ne_of_lt hz⟩ (by simp only [hydef]; linarith)
  have h2 := distortionLeftDeriv_le_slope (hg i) (hm i) ha ha1 hz hz0
  have h3 := hK i
  rw [Real.dist_eq, abs_lt] at h3
  rw [abs_le]
  constructor <;> linarith

theorem abs_concaveDirDeriv_sub_le {g : ℝ → ℝ} {B v v' : ℝ}
    (hR : |distortionRightDeriv g a| ≤ B) (hL : |distortionLeftDeriv g a| ≤ B) :
    |concaveDirDeriv g a v - concaveDirDeriv g a v'| ≤ 2 * B * |v - v'| := by
  have h1 : |max v 0 - max v' 0| ≤ |v - v'| := abs_max_sub_max_le_abs v v' 0
  have h2 : |min v 0 - min v' 0| ≤ |v - v'| :=
    (abs_min_sub_min_le_max v 0 v' 0).trans (by simp)
  have : concaveDirDeriv g a v - concaveDirDeriv g a v' =
      distortionRightDeriv g a * (max v 0 - max v' 0) +
        distortionLeftDeriv g a * (min v 0 - min v' 0) := by
    simp only [concaveDirDeriv]; ring
  rw [this]
  calc _ ≤ |distortionRightDeriv g a * (max v 0 - max v' 0)| +
        |distortionLeftDeriv g a * (min v 0 - min v' 0)| := abs_add_le _ _
    _ ≤ B * |v - v'| + B * |v - v'| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hR h1 (abs_nonneg _) ((abs_nonneg _).trans hR))
          (mul_le_mul hL h2 (abs_nonneg _) ((abs_nonneg _).trans hR))
    _ = 2 * B * |v - v'| := by ring

/-- **Uniform directional difference quotients** for a compact family of concave distortions:
if `g_i` is concave and nondecreasing on `[0, 1]`, `i ↦ g_i(u)` is continuous for each
`u ∈ [0, 1]` and `i ↦ g_i′(a±)` are continuous at the point `a ∈ (0, 1]`, then
`(g_i(a + t_n v_n) − g_i(a))/t_n → concaveDirDeriv g_i a v₀` uniformly in `i`, for `t_n > 0`,
`t_n → 0`, `v_n → v₀` with `a + t_n v_n ∈ [0, 1]`. -/
theorem tendstoUniformly_quot_concaveDirDeriv [Nonempty ι] (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i))
    (hm : ∀ i, MonotoneOn (g i) (Icc 0 1)) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (ha : 0 < a) (ha1 : a ≤ 1) (hR : Continuous fun i => distortionRightDeriv (g i) a)
    (hL : Continuous fun i => distortionLeftDeriv (g i) a) {t v : ℕ → ℝ} {v₀ : ℝ}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 v₀))
    (hdom : ∀ n, a + t n * v n ∈ Icc (0 : ℝ) 1) :
    TendstoUniformly (fun n i => (t n)⁻¹ * (g i (a + t n * v n) - g i a))
      (fun i => concaveDirDeriv (g i) a v₀) atTop := by
  obtain ⟨BR, hBR⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  obtain ⟨BL, hBL⟩ := isCompact_univ.exists_bound_of_continuousOn hL.continuousOn
  set B := max BR BL
  have hRB : ∀ i, |distortionRightDeriv (g i) a| ≤ B := fun i =>
    (hBR i (mem_univ i)).trans (le_max_left _ _)
  have hLB : ∀ i, |distortionLeftDeriv (g i) a| ≤ B := fun i =>
    (hBL i (mem_univ i)).trans (le_max_right _ _)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hRB (Classical.arbitrary ι))
  have hq : ∀ n i, (t n)⁻¹ * (g i (a + t n * v n) - g i a) =
      v n * slope (g i) a (a + t n * v n) := by
    intro n i
    rcases eq_or_ne (v n) 0 with h0 | h0
    · simp [h0]
    rw [slope_def_field, add_sub_cancel_left]
    field_simp [(ht n).ne', h0]
  refine Metric.tendstoUniformly_iff.2 fun η hη => ?_
  set η' := η / (2 * (|v₀| + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨δR, hδR, hRu⟩ :=
    exists_forall_abs_slope_sub_distortionRightDeriv_le hg hgc ha hR hη'
  obtain ⟨δL, hδL, hLu⟩ :=
    exists_forall_abs_slope_sub_distortionLeftDeriv_le hg hm hgc ha ha1 hL hη'
  have htv : Tendsto (fun n => t n * v n) atTop (𝓝 0) := by simpa using ht0.mul hv
  have hρ : 0 < min 1 (η / (2 * (4 * B + 1))) := lt_min one_pos (by positivity)
  filter_upwards [htv.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδL) hδR),
    (Metric.tendsto_nhds.1 hv) _ hρ] with n hn hvn i
  rw [Real.dist_eq] at hvn
  have hvn1 : |v n - v₀| < 1 := hvn.trans_le (min_le_left _ _)
  have hvn2 : |v n - v₀| < η / (2 * (4 * B + 1)) := hvn.trans_le (min_le_right _ _)
  have hvb : |v n| ≤ |v₀| + 1 := by
    have := abs_sub_abs_le_abs_sub (v n) v₀
    linarith
  rw [Real.dist_eq, hq, abs_sub_comm]
  have hfirst : |v n * slope (g i) a (a + t n * v n) - concaveDirDeriv (g i) a (v n)| ≤ η / 2 := by
    rcases lt_trichotomy (v n) 0 with hneg | hzero | hpos
    · rw [concaveDirDeriv_of_nonpos hneg.le, mul_comm (distortionLeftDeriv _ _), ← mul_sub,
        abs_mul]
      have htvn : t n * v n < 0 := mul_neg_of_pos_of_neg (ht n) hneg
      have := hLu (a + t n * v n) (by linarith [hn.1]) (by linarith) (hdom n).1 i
      calc |v n| * |slope (g i) a (a + t n * v n) - distortionLeftDeriv (g i) a|
          ≤ (|v₀| + 1) * η' := mul_le_mul hvb this (abs_nonneg _) (by positivity)
        _ = η / 2 := by rw [hη'def]; field_simp
    · simp [hzero, concaveDirDeriv_zero]
      positivity
    · rw [concaveDirDeriv_of_nonneg hpos.le, mul_comm (distortionRightDeriv _ _), ← mul_sub,
        abs_mul]
      have htvn : 0 < t n * v n := mul_pos (ht n) hpos
      have := hRu (a + t n * v n) (by linarith) (by linarith [hn.2]) (hdom n).2 i
      calc |v n| * |slope (g i) a (a + t n * v n) - distortionRightDeriv (g i) a|
          ≤ (|v₀| + 1) * η' := mul_le_mul hvb this (abs_nonneg _) (by positivity)
        _ = η / 2 := by rw [hη'def]; field_simp
  have hsecond : |concaveDirDeriv (g i) a (v n) - concaveDirDeriv (g i) a v₀| < η / 2 := by
    refine (abs_concaveDirDeriv_sub_le (hRB i) (hLB i)).trans_lt ?_
    calc 2 * B * |v n - v₀| ≤ (4 * B + 1) * |v n - v₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (4 * B + 1) * (η / (2 * (4 * B + 1))) :=
          mul_lt_mul_of_pos_left hvn2 (by linarith)
      _ = η / 2 := by field_simp
  calc |v n * slope (g i) a (a + t n * v n) - concaveDirDeriv (g i) a v₀|
      ≤ |v n * slope (g i) a (a + t n * v n) - concaveDirDeriv (g i) a (v n)| +
        |concaveDirDeriv (g i) a (v n) - concaveDirDeriv (g i) a v₀| := abs_sub_le _ _ _
    _ < η := by linarith

end UniformOneSided


section CompactFamily

variable {α E₀ ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {ν : Measure α} {e : E₀ →ₗ[ℝ] (α → ℝ)} {g : ι → ℝ → ℝ} {γ : ℝ} {w F b Φ : α → ℝ}

/-- Integrability of the derivative integrand `x ↦ concaveDirDeriv g (F x) (w x e(h)(x))`. -/
theorem integrable_concaveDirDeriv {g : ℝ → ℝ} (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : Integrable (fun x => |w x| * distortionSlope g γ (F x)) ν) (h : E₀) :
    Integrable (fun x => concaveDirDeriv g (F x) (w x * e h x)) ν := by
  refine Integrable.mono' ((hint.div_const (1 - γ)).mul_const ‖h‖)
    (aestronglyMeasurable_concaveDirDeriv he hg hm hF01 hFm hw hw0 h) ?_
  filter_upwards [abs_concaveDirDeriv_le_distortionSlope he hg hm hγ0 hγ1 hF01 hw0 h] with x hx
  rw [Real.norm_eq_abs]
  exact hx

/-- Lipschitz dependence of the derivative integrand on the direction:
`|concaveDirDeriv g (F x) (w e(h)) − concaveDirDeriv g (F x) (w e(h₀))|
≤ 2 |w x| distortionSlope g γ (F x) ‖h − h₀‖/(1 − γ)` a.e. -/
theorem abs_concaveDirDeriv_sub_le_distortionSlope {g : ℝ → ℝ} (he : IsBoundedEval ν e)
    (hg : ConcaveOn ℝ (Icc 0 1) g) (hm : MonotoneOn g (Icc 0 1)) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0) (h h₀ : E₀) :
    ∀ᵐ x ∂ν, |concaveDirDeriv g (F x) (w x * e h x) - concaveDirDeriv g (F x) (w x * e h₀ x)| ≤
      2 * (|w x| * distortionSlope g γ (F x) / (1 - γ)) * ‖h - h₀‖ := by
  filter_upwards [hF01, hw0] with x hx hx0
  rcases eq_or_ne (w x) 0 with hwx | hwx
  · simp [hwx, concaveDirDeriv_zero]
  have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
  refine (abs_concaveDirDeriv_sub_le (abs_distortionRightDeriv_le hg hm hγ0 hγ1 hFpos hx.2)
    (abs_distortionLeftDeriv_le hg hm hγ0 hγ1 hFpos hx.2)).trans ?_
  have hS : 0 ≤ distortionSlope g γ (F x) / (1 - γ) :=
    div_nonneg (distortionSlope_nonneg hm (mul_pos hγ0 hFpos) (by nlinarith [hx.2]))
      (by linarith)
  rw [← mul_sub, abs_mul]
  calc 2 * (distortionSlope g γ (F x) / (1 - γ)) * (|w x| * |e h x - e h₀ x|)
      ≤ 2 * (distortionSlope g γ (F x) / (1 - γ)) * (|w x| * ‖h - h₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.abs_sub_le h h₀ x)
          (abs_nonneg _)) (by positivity)
    _ = 2 * (|w x| * distortionSlope g γ (F x) / (1 - γ)) * ‖h - h₀‖ := by ring

variable [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]

/-- **Uniform convergence over a compact family of the difference quotients of concave
distortion functionals** (the analogue of Krätschmer, Schied and Zähle (2015), (24)–(25),
Section 4.3, pp. 37–41, by a different route): under the hypotheses of
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval`, along every admissible sequence
`(t_n, h_n → h₀)`, `(R_{g_i}(F + t_n w e(h_n)) − R_{g_i}(F))/t_n →
∫ concaveDirDeriv g_i (F x) (w e(h₀)(x)) dν` uniformly in `i`. -/
theorem tendstoUniformly_quot_distortionFunctional_concave (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hRL : ∀ᵐ x ∂ν, w x ≠ 0 → Continuous (fun i => distortionRightDeriv (g i) (F x)) ∧
      Continuous (fun i => distortionLeftDeriv (g i) (F x)))
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν) {t : ℕ → ℝ} {h : ℕ → E₀} {h₀ : E₀}
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 h₀))
    (hG : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1) :
    TendstoUniformly (fun n i => (t n)⁻¹ * (distortionFunctional ν (g i) b
        (F + t n • weightedEmbedOf w e (h n)) - distortionFunctional ν (g i) b F))
      (fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h₀ x) ∂ν) atTop := by
  refine tendstoUniformly_of_forall_seq fun j => ?_
  have hG' : ∀ᵐ x ∂ν, ∀ n, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := ae_all_iff.2 hG
  have hΦj : ∀ᵐ x ∂ν, ∀ n, |w x| * distortionSlope (g (j n)) γ (F x) ≤ Φ x :=
    ae_all_iff.2 fun n => hΦb (j n)
  set Q : ℕ → α → ℝ := fun n x =>
    (t n)⁻¹ * (g (j n) (F x + t n * (w x * e (h n) x)) - g (j n) (F x)) with hQ
  set D : ℕ → α → ℝ := fun n x => concaveDirDeriv (g (j n)) (F x) (w x * e h₀ x) with hD
  have hQm : ∀ n, AEStronglyMeasurable (Q n) ν := fun n =>
    aestronglyMeasurable_quot_concave_eval he (hm _) hF01 hFm hw (hG n)
  have hQb : ∀ n, ∀ᵐ x ∂ν, |Q n x| ≤ |w x| * distortionSlope (g (j n)) γ (F x) *
      ‖h n‖ / (1 - γ) := fun n => by
    filter_upwards [hF01, hw0, hG n] with x hx hx0 hxG
    refine (abs_quot_le_distortionSlope (hg _) (hm _) hγ0 hγ1 hx hx0 (ht n).ne' hxG).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left (he.abs_le (h n) x)
      (abs_mul_distortionSlope_nonneg (hm _) hγ0 hγ1 hx hx0)
  have hQi : ∀ n, Integrable (Q n) ν := fun n =>
    Integrable.mono' (((hint (j n)).mul_const ‖h n‖).div_const (1 - γ)) (hQm n)
      ((hQb n).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx)
  have hDi : ∀ n, Integrable (D n) ν := fun n =>
    integrable_concaveDirDeriv he (hg _) (hm _) hγ0 hγ1 hF01 hFm hw hw0 (hint _) h₀
  have hrw : ∀ n, (t n)⁻¹ * (distortionFunctional ν (g (j n)) b
      (F + t n • weightedEmbedOf w e (h n)) - distortionFunctional ν (g (j n)) b F) -
      ∫ x, D n x ∂ν = ∫ x, (Q n x - D n x) ∂ν := by
    intro n
    rw [integral_sub (hQi n) (hDi n)]
    congr 1
    simpa only [smul_eq_mul] using inv_smul_distortionFunctional_sub_concave_eval he (hg _)
      (hm _) hγ0 hγ1 hF01 hFm hw hw0 (hint _) (hF _) (ht n).ne' (hG n)
  refine (show Tendsto (fun n => ∫ x, (Q n x - D n x) ∂ν) atTop (𝓝 0) from ?_).congr
    fun n => (hrw n).symm
  rw [show (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂ν by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * ((‖h₀‖ + 1) * Φ x / (1 - γ)))
    (Eventually.of_forall fun n => (hQm n).sub
      (aestronglyMeasurable_concaveDirDeriv he (hg _) (hm _) hF01 hFm hw hw0 h₀)) ?_
    (((hΦ.const_mul _).div_const _).const_mul 2) ?_
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (lt_add_one ‖h₀‖))] with n hn
    filter_upwards [hQb n, hΦj, hF01, hw0, abs_concaveDirDeriv_le_distortionSlope he (hg (j n))
      (hm (j n)) hγ0 hγ1 hF01 hw0 h₀] with x hQx hΦx hx hx0 hDx
    have hnn := abs_mul_distortionSlope_nonneg (hm (j n)) hγ0 hγ1 hx hx0 (γ := γ)
    have h1γ : 0 < 1 - γ := by linarith
    have hS := hΦx n
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    have e1 : |Q n x| ≤ (‖h₀‖ + 1) * Φ x / (1 - γ) := by
      refine hQx.trans (div_le_div_of_nonneg_right ?_ h1γ.le)
      rw [mul_comm (‖h₀‖ + 1)]
      exact mul_le_mul hS hn.le (norm_nonneg _) (hnn.trans hS)
    have e2 : |D n x| ≤ (‖h₀‖ + 1) * Φ x / (1 - γ) := by
      refine hDx.trans ?_
      rw [div_mul_eq_mul_div, mul_comm (‖h₀‖ + 1)]
      refine div_le_div_of_nonneg_right ?_ h1γ.le
      rw [mul_div_assoc] at *
      exact mul_le_mul hS (by linarith [norm_nonneg h₀]) (norm_nonneg _) (hnn.trans hS)
    linarith
  · filter_upwards [hF01, hw0, hG', hRL] with x hx hx0 hxG hxRL
    rcases eq_or_ne (w x) 0 with hwx | hwx
    · simp only [hQ, hD, hwx, zero_mul, mul_zero, add_zero, sub_self, concaveDirDeriv_zero]
      exact tendsto_const_nhds
    have hFpos : 0 < F x := lt_of_le_of_ne hx.1 fun h => hwx (hx0 h.symm)
    have hU := tendstoUniformly_quot_concaveDirDeriv hg hm hgc hFpos hx.2 (hxRL hwx).1
      (hxRL hwx).2 ht ht0 ((((he.continuous_apply x).tendsto h₀).comp hh).const_mul (w x)) hxG
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Metric.tendstoUniformly_iff.1 hU η hη] with n hn
    have := hn (j n)
    rw [Real.dist_eq] at this ⊢
    rw [sub_zero, abs_sub_comm]
    exact this

/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.4, formula (7), for a compact family of
concave distortions** (p. 28; the Kusuoka set `𝒢_ρ` of Theorem 2.2 is compact for the uniform
metric). Let `ι` be a nonempty compact space and `g_i`, `i ∈ ι`, concave and nondecreasing on
`[0, 1]` with `i ↦ g_i(u)` continuous for each `u ∈ [0, 1]` (implied by uniform-metric
compactness of `{g_i}`). Assume, with one `γ ∈ (0, 1)`: `F` a.e. strongly measurable with
values in `[0, 1]`, `w` a.e. strongly measurable, `w = 0` a.e. on `{F = 0}`; each
`|w| · distortionSlope g_i γ ∘ F` integrable and dominated by one integrable `Φ` (KSZ15,
Assumption 2.3 (b) together with Theorem 2.2 (ii)); each `g_i ∘ F − b` integrable and
`i ↦ R_{g_i}(F)` bounded above; and, for a.e. `x` with `w(x) ≠ 0`, the one-sided derivatives
`i ↦ g_i′(F(x)±)` continuous on `ι` (this replaces KSZ15, Assumption 2.3 (a); see the module
docstring for the comparison). Then `G ↦ sup_i R_{g_i}(G)` is quasi-Hadamard directionally
differentiable at `F` along `w e` (any bounded measurable evaluation `e`, any tangent set `C₀`),
with derivative
`h ↦ lim_{ε ↓ 0} sup {∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν | R_{g_i}(F) ≥ sup R − ε}`,
which under Assumption 2.6 (a) for all `g_i` is KSZ15, (7). -/
theorem quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hRL : ∀ᵐ x ∂ν, w x ≠ 0 → Continuous (fun i => distortionRightDeriv (g i) (F x)) ∧
      Continuous (fun i => distortionLeftDeriv (g i) (F x)))
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν)
    (hbdd : BddAbove (range fun i => distortionFunctional ν (g i) b F)) {Vφ : Set (α → ℝ)}
    (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    QuasiHadamardDirDiff (fun G => ⨆ i, distortionFunctional ν (g i) b G) Vφ F
      (weightedEmbedOf w e) C₀
      (fun h => supDirDeriv (fun i => distortionFunctional ν (g i) b F)
        (fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hbound : ∀ (h : E₀) i, |∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν| ≤
      ∫ x, Φ x / (1 - γ) * ‖h‖ ∂ν := by
    intro h i
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hΦ.div_const _).mul_const _) ?_
    filter_upwards [abs_concaveDirDeriv_le_distortionSlope he (hg i) (hm i) hγ0 hγ1 hF01 hw0 h,
      hΦb i] with x hx hΦx
    rw [Real.norm_eq_abs]
    refine hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1γ.le)
      (norm_nonneg _))
    rw [mul_div_assoc] at *
    exact hΦx
  refine QuasiHadamardDirDiff.iSup hbdd (fun h _ => ⟨_, hbound h⟩) (fun h₀ _ => ?_)
    (fun t h h₀ _ ht ht0 hh hdom => ?_)
  · refine Metric.tendstoUniformly_iff.2 fun η hη => ?_
    set K := ∫ x, 2 * (Φ x / (1 - γ)) ∂ν
    have hK : Tendsto (fun h : E₀ => K * ‖h - h₀‖) (𝓝[C₀] h₀) (𝓝 0) := by
      have : Tendsto (fun h : E₀ => ‖h - h₀‖) (𝓝 h₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
      simpa using (this.const_mul K).mono_left nhdsWithin_le_nhds
    filter_upwards [hK.eventually (gt_mem_nhds hη)] with h hh i
    rw [Real.dist_eq, ← integral_sub (integrable_concaveDirDeriv he (hg i) (hm i) hγ0 hγ1 hF01
      hFm hw hw0 (hint i) h₀) (integrable_concaveDirDeriv he (hg i) (hm i) hγ0 hγ1 hF01 hFm hw
      hw0 (hint i) h), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      (((hΦ.div_const (1 - γ)).const_mul 2).mul_const ‖h - h₀‖)
      ?_).trans_lt ?_
    · filter_upwards [abs_concaveDirDeriv_sub_le_distortionSlope he (hg i) (hm i) hγ0 hγ1 hF01
        hw0 h h₀, hΦb i] with x hx hΦx
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hΦx h1γ.le) zero_le_two) (norm_nonneg _))
    · rw [integral_mul_const]
      linarith
  · have hG : ∀ n, ∀ᵐ x ∂ν, F x + t n * (w x * e (h n) x) ∈ Icc (0 : ℝ) 1 := fun n => by
      simpa [weightedEmbedOf_apply] using hV _ (hdom n)
    exact tendstoUniformly_quot_distortionFunctional_concave he hg hm hγ0 hγ1 hgc hF01 hFm hw
      hw0 hint hΦ hΦb hRL hF ht ht0 hh hG


/-- **Krätschmer, Schied and Zähle (2015), Theorem 2.4, formula (8), for a compact family of
concave distortions** (p. 28). Under the hypotheses of
`quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval` with `ι` also first countable (as
for a family compact in the uniform metric), and with `|g_i ∘ F − b| ≤ Ψ` a.e. for all `i` and an
integrable `Ψ` (the analogue of KSZ15's extra condition `∫_{−∞}^0 g_ρ(δ F₀(x)) dx < ∞`, which
gives the continuity of `g ↦ R_g(F₀)`, KSZ15, Theorem 2.2 (v)), the set `𝒢(F)` of maximizing
indices `{i | R_{g_k}(F) ≤ R_{g_i}(F) ∀ k}` is nonempty and the derivative is
`h ↦ sup_{i ∈ 𝒢(F)} ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν`. Under Assumption 2.6 (a) for
all `g_i` this is KSZ15, (8). The bound `R_{g_i}(F) ≤ sup` needs no separate hypothesis. The
continuity of `i ↦ ∫ concaveDirDeriv g_i (F x) (w e(h)(x)) dν` (the analogue of KSZ15,
Lemma 4.1 (i), p. 35) is derived from the continuity of the one-sided derivatives in `i`. -/
theorem quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax
    [FirstCountableTopology ι] {Ψ : α → ℝ} (he : IsBoundedEval ν e)
    (hg : ∀ i, ConcaveOn ℝ (Icc 0 1) (g i)) (hm : ∀ i, MonotoneOn (g i) (Icc 0 1))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hgc : ∀ u ∈ Icc (0 : ℝ) 1, Continuous fun i => g i u)
    (hF01 : ∀ᵐ x ∂ν, F x ∈ Icc (0 : ℝ) 1) (hFm : AEStronglyMeasurable F ν)
    (hw : AEStronglyMeasurable w ν) (hw0 : ∀ᵐ x ∂ν, F x = 0 → w x = 0)
    (hint : ∀ i, Integrable (fun x => |w x| * distortionSlope (g i) γ (F x)) ν)
    (hΦ : Integrable Φ ν) (hΦb : ∀ i, ∀ᵐ x ∂ν, |w x| * distortionSlope (g i) γ (F x) ≤ Φ x)
    (hRL : ∀ᵐ x ∂ν, w x ≠ 0 → Continuous (fun i => distortionRightDeriv (g i) (F x)) ∧
      Continuous (fun i => distortionLeftDeriv (g i) (F x)))
    (hF : ∀ i, Integrable (fun x => g i (F x) - b x) ν)
    (hΨ : Integrable Ψ ν) (hΨb : ∀ i, ∀ᵐ x ∂ν, |g i (F x) - b x| ≤ Ψ x)
    {Vφ : Set (α → ℝ)} (hV : ∀ G ∈ Vφ, ∀ᵐ x ∂ν, G x ∈ Icc (0 : ℝ) 1) (C₀ : Set E₀) :
    {i | ∀ k, distortionFunctional ν (g k) b F ≤ distortionFunctional ν (g i) b F}.Nonempty ∧
    QuasiHadamardDirDiff (fun G => ⨆ i, distortionFunctional ν (g i) b G) Vφ F
      (weightedEmbedOf w e) C₀
      (fun h => sSup ((fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν) ''
        {i | ∀ k, distortionFunctional ν (g k) b F ≤ distortionFunctional ν (g i) b F})) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hRc : Continuous fun i => distortionFunctional ν (g i) b F := by
    refine continuous_of_dominated (bound := Ψ) (fun i => (hF i).aestronglyMeasurable)
      (fun i => (hΨb i).mono fun x hx => by rw [Real.norm_eq_abs]; exact hx) hΨ ?_
    filter_upwards [hF01] with x hx
    exact (hgc _ hx).sub continuous_const
  have hDc : ∀ h : E₀, Continuous fun i => ∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν := by
    intro h
    refine continuous_of_dominated (bound := fun x => Φ x / (1 - γ) * ‖h‖)
      (fun i => aestronglyMeasurable_concaveDirDeriv he (hg i) (hm i) hF01 hFm hw hw0 h)
      (fun i => ?_) ((hΦ.div_const _).mul_const _) ?_
    · filter_upwards [abs_concaveDirDeriv_le_distortionSlope he (hg i) (hm i) hγ0 hγ1 hF01 hw0 h,
        hΦb i] with x hx hΦx
      rw [Real.norm_eq_abs]
      refine hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ h1γ.le)
        (norm_nonneg _))
      rw [mul_div_assoc] at *
      exact hΦx
    · filter_upwards [hRL] with x hx
      rcases eq_or_ne (w x) 0 with hwx | hwx
      · simp only [hwx, zero_mul, concaveDirDeriv_zero]
        exact continuous_const
      simp only [concaveDirDeriv]
      exact ((hx hwx).1.mul continuous_const).add ((hx hwx).2.mul continuous_const)
  have hbd : ∀ h : E₀, ∃ M, ∀ i, |∫ x, concaveDirDeriv (g i) (F x) (w x * e h x) ∂ν| ≤ M :=
    fun h => by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hDc h).continuousOn
      exact ⟨M, fun i => hM i (mem_univ i)⟩
  have hbdd : BddAbove (range fun i => distortionFunctional ν (g i) b F) :=
    isCompact_range hRc |>.bddAbove
  have key := quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval he hg hm hγ0 hγ1 hgc
    hF01 hFm hw hw0 hint hΦ hΦb hRL hF hbdd hV C₀
  refine ⟨(supDirDeriv_eq_sSup_argmax hRc.upperSemicontinuous (hDc 0).upperSemicontinuous
    (hbd 0).choose_spec).1, ?_⟩
  convert key using 1
  funext h
  exact ((supDirDeriv_eq_sSup_argmax hRc.upperSemicontinuous (hDc h).upperSemicontinuous
    (hbd h).choose_spec).2).symm

end CompactFamily


section Witness

/-- The concave distortion `2u − u²` (`= 1 − (1 − u)²`). -/
noncomputable def quadDistortion (u : ℝ) : ℝ := 2 * u - u ^ 2

/-- The concave distortion `7u/3 − 2u² + 2u³/3`, with the same integral `2/3` over `[0, 1]` as
`quadDistortion` but a different derivative. -/
noncomputable def cubicDistortion (u : ℝ) : ℝ := 7 / 3 * u - 2 * u ^ 2 + 2 / 3 * u ^ 3

/-- The mixtures `(1 − c)(2u − u²) + c(7u/3 − 2u² + 2u³/3)`, `c ∈ [0, 1]`: a compact (in the
uniform metric) family of smooth concave distortions. -/
noncomputable def polyMixDistortion (c u : ℝ) : ℝ :=
  (1 - c) * quadDistortion u + c * cubicDistortion u

/-- The derivative of `polyMixDistortion c`. -/
noncomputable def polyMixDeriv (c u : ℝ) : ℝ :=
  (1 - c) * (2 - 2 * u) + c * (7 / 3 - 4 * u + 2 * u ^ 2)

theorem hasDerivAt_polyMixDistortion (c u : ℝ) :
    HasDerivAt (polyMixDistortion c) (polyMixDeriv c u) u := by
  have hq : HasDerivAt quadDistortion (2 - 2 * u) u :=
    (((hasDerivAt_id' u).const_mul 2).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
  have hc : HasDerivAt cubicDistortion (7 / 3 - 4 * u + 2 * u ^ 2) u :=
    ((((hasDerivAt_id' u).const_mul (7 / 3)).sub ((hasDerivAt_pow 2 u).const_mul 2)).add
      ((hasDerivAt_pow 3 u).const_mul (2 / 3))).congr_deriv (by norm_num; ring)
  exact (hq.const_mul (1 - c)).add (hc.const_mul c)

theorem continuous_polyMixDistortion : Continuous fun p : ℝ × ℝ => polyMixDistortion p.1 p.2 := by
  unfold polyMixDistortion quadDistortion cubicDistortion
  fun_prop

private lemma continuous_polyMixDistortion_right (c : ℝ) : Continuous (polyMixDistortion c) := by
  unfold polyMixDistortion quadDistortion cubicDistortion
  fun_prop

theorem polyMixDistortion_zero (c : ℝ) : polyMixDistortion c 0 = 0 := by
  simp [polyMixDistortion, quadDistortion, cubicDistortion]

theorem polyMixDistortion_one (c : ℝ) : polyMixDistortion c 1 = 1 := by
  simp [polyMixDistortion, quadDistortion, cubicDistortion]; ring

theorem concaveOn_polyMixDistortion {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Icc 0 1) (polyMixDistortion c) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul, polyMixDistortion, quadDistortion, cubicDistortion]
  have key : (1 - c) * (2 * (a * x + (1 - a) * y) - (a * x + (1 - a) * y) ^ 2) +
      c * (7 / 3 * (a * x + (1 - a) * y) - 2 * (a * x + (1 - a) * y) ^ 2 +
        2 / 3 * (a * x + (1 - a) * y) ^ 3) -
      (a * ((1 - c) * (2 * x - x ^ 2) + c * (7 / 3 * x - 2 * x ^ 2 + 2 / 3 * x ^ 3)) +
        (1 - a) * ((1 - c) * (2 * y - y ^ 2) + c * (7 / 3 * y - 2 * y ^ 2 + 2 / 3 * y ^ 3))) =
      a * (1 - a) * (x - y) ^ 2 * ((1 - c) + c * (2 / 3) * (3 - (1 + a) * x - (2 - a) * y)) := by
    ring
  have h3 : 0 ≤ 3 - (1 + a) * x - (2 - a) * y := by nlinarith [hx.2, hy.2, hx.1, hy.1]
  have hpos : 0 ≤ a * (1 - a) * (x - y) ^ 2 * ((1 - c) + c * (2 / 3) *
      (3 - (1 + a) * x - (2 - a) * y)) := by
    have : 0 ≤ (1 - c) + c * (2 / 3) * (3 - (1 + a) * x - (2 - a) * y) := by
      nlinarith [hc.1, hc.2]
    exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) this
  linarith

theorem monotoneOn_polyMixDistortion {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (polyMixDistortion c) (Icc 0 1) := by
  intro u hu v hv huv
  simp only [polyMixDistortion, quadDistortion, cubicDistortion]
  have hq : 0 ≤ (v - u) * (2 - u - v) := mul_nonneg (by linarith) (by linarith [hu.2, hv.2])
  have hQ : 0 ≤ (u - 1) ^ 2 + (u - 1) * (v - 1) + (v - 1) ^ 2 := by
    nlinarith [sq_nonneg (u - v), sq_nonneg (u - 1), sq_nonneg (v - 1)]
  have hcu : 0 ≤ (v - u) * (2 / 3 * ((u - 1) ^ 2 + (u - 1) * (v - 1) + (v - 1) ^ 2) + 1 / 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hc.2) hq, mul_nonneg hc.1 hcu]

theorem polyMixDistortion_mem_Icc {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : polyMixDistortion c u ∈ Icc (0 : ℝ) 1 := by
  have h0 := monotoneOn_polyMixDistortion hc ⟨le_rfl, zero_le_one⟩ hu hu.1
  have h1 := monotoneOn_polyMixDistortion hc hu ⟨zero_le_one, le_rfl⟩ hu.2
  rw [polyMixDistortion_zero] at h0
  rw [polyMixDistortion_one] at h1
  exact ⟨h0, h1⟩

/-- On `(0, 1)` both one-sided derivatives of `polyMixDistortion c` equal `polyMixDeriv c`. -/
theorem distortionRightDeriv_polyMixDistortion (c : ℝ) {a : ℝ} (ha1 : a < 1) :
    distortionRightDeriv (polyMixDistortion c) a = polyMixDeriv c a :=
  (hasDerivAt_polyMixDistortion c a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc ha1 a (left_mem_Icc.2 ha1.le))

theorem distortionLeftDeriv_polyMixDistortion (c : ℝ) {a : ℝ} (ha : 0 < a) :
    distortionLeftDeriv (polyMixDistortion c) a = polyMixDeriv c a :=
  (hasDerivAt_polyMixDistortion c a).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc ha a (right_mem_Icc.2 ha.le))

/-- The bounded evaluation `h ↦ h · 1_{(−∞, 1/4]}` on `E₀ = ℝ`. -/
noncomputable def quarterEval : ℝ →ₗ[ℝ] (ℝ → ℝ) where
  toFun h x := h * (Iic (1 / 4 : ℝ)).indicator (fun _ => 1) x
  map_add' h h' := by funext x; simp [add_mul]
  map_smul' c h := by funext x; simp [mul_assoc]

theorem quarterEval_apply (h x : ℝ) :
    quarterEval h x = h * (Iic (1 / 4 : ℝ)).indicator (fun _ => 1) x := rfl

theorem isBoundedEval_quarterEval : IsBoundedEval volume quarterEval where
  abs_le h x := by
    rw [quarterEval_apply, abs_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    by_cases hx : x ∈ Iic (1 / 4 : ℝ)
    · rw [indicator_of_mem hx, abs_one]
    · rw [indicator_of_notMem hx, abs_zero]; exact zero_le_one
  aestronglyMeasurable h :=
    (measurable_const.mul (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable

theorem continuous_uniformCDF : Continuous uniformCDF :=
  continuous_const.max (continuous_id.min continuous_const)

theorem uniformCDF_of_nonpos {x : ℝ} (hx : x ≤ 0) : uniformCDF x = 0 := by
  simp only [uniformCDF]
  exact max_eq_left (min_le_of_left_le hx)

theorem uniformCDF_of_one_le {x : ℝ} (hx : 1 ≤ x) : uniformCDF x = 1 := by
  simp only [uniformCDF, min_eq_right hx]
  exact max_eq_right zero_le_one

theorem unitIntervalWeight_eq_zero_of_uniformCDF_eq_zero (x : ℝ) :
    uniformCDF x = 0 → unitIntervalWeight x = 0 := by
  intro hx
  refine indicator_of_notMem (fun hmem => ?_) _
  rw [uniformCDF_of_mem ⟨hmem.1.le, hmem.2.le⟩] at hx
  exact hmem.1.ne' hx

/-- For continuous `g` with `g(0) = 0`, `g(1) = 1`, the function `g ∘ F − 1_{[0,∞)}` vanishes
off `[0, 1]` at the uniform distribution function. -/
theorem comp_uniformCDF_sub_eq_indicator {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 1) (t : ℝ) :
    g (uniformCDF t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t =
      (Icc (0 : ℝ) 1).indicator (fun t => g t - 1) t := by
  rcases lt_or_ge t 0 with h0 | h0
  · rw [indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => (not_le.2 h0) h.1),
      uniformCDF_of_nonpos h0.le, hg0,
      indicator_of_notMem (show t ∉ Ici (0 : ℝ) from fun h => (not_le.2 h0) h), sub_zero]
  · rcases le_or_gt t 1 with h1 | h1
    · rw [indicator_of_mem (show t ∈ Icc (0 : ℝ) 1 from ⟨h0, h1⟩),
        indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0), uniformCDF_of_mem ⟨h0, h1⟩]
    · rw [indicator_of_notMem (show t ∉ Icc (0 : ℝ) 1 from fun h => (not_le.2 h1) h.2),
        uniformCDF_of_one_le h1.le, hg1,
        indicator_of_mem (show t ∈ Ici (0 : ℝ) from h0), sub_self]

theorem integrable_comp_uniformCDF_sub {g : ℝ → ℝ} (hgc : Continuous g) (hg0 : g 0 = 0)
    (hg1 : g 1 = 1) :
    Integrable fun t => g (uniformCDF t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t := by
  have hc : IntegrableOn (fun t => g t - 1) (Icc 0 1) :=
    (hgc.sub continuous_const).continuousOn.integrableOn_Icc
  exact (hc.integrable_indicator measurableSet_Icc).congr
    (Eventually.of_forall fun t => (comp_uniformCDF_sub_eq_indicator hg0 hg1 t).symm)

/-- All mixtures have the same risk at the uniform distribution function, since
`∫_0^1 (cubicDistortion − quadDistortion) = ∫_0^1 (u/3 − u² + 2u³/3) du = 0`. -/
theorem distortionOfCDF_polyMixDistortion_uniformCDF (c : ℝ) :
    distortionOfCDF (polyMixDistortion c) uniformCDF =
      distortionOfCDF (polyMixDistortion 0) uniformCDF := by
  set f : ℝ → ℝ → ℝ := fun c t =>
    polyMixDistortion c (uniformCDF t) - (Ici (0 : ℝ)).indicator (fun _ => 1) t with hf
  have hcont : ∀ c, Continuous (polyMixDistortion c) := fun c =>
    continuous_polyMixDistortion_right c
  have hI : ∀ c, Integrable (f c) := fun c =>
    integrable_comp_uniformCDF_sub (hcont c) (polyMixDistortion_zero c) (polyMixDistortion_one c)
  have hsplit : ∀ t, f c t = f 0 t + c * (f 1 t - f 0 t) := by
    intro t; simp only [hf, polyMixDistortion]; ring
  have heq : ∀ t, f 1 t - f 0 t =
      (Icc (0 : ℝ) 1).indicator (fun t => t / 3 - t ^ 2 + 2 / 3 * t ^ 3) t := by
    intro t
    simp only [hf]
    rw [comp_uniformCDF_sub_eq_indicator (polyMixDistortion_zero 1) (polyMixDistortion_one 1),
      comp_uniformCDF_sub_eq_indicator (polyMixDistortion_zero 0) (polyMixDistortion_one 0)]
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht]
      simp only [polyMixDistortion, quadDistortion, cubicDistortion]
      ring
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, sub_zero]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 / 6 - t ^ 3 / 3 + t ^ 4 / 6)
      (x / 3 - x ^ 2 + 2 / 3 * x ^ 3) x := by
    intro x _
    exact ((((hasDerivAt_pow 2 x).div_const 6).sub ((hasDerivAt_pow 3 x).div_const 3)).add
      ((hasDerivAt_pow 4 x).div_const 6)).congr_deriv (by push_cast; ring)
  have hdiff : ∫ t, (f 1 t - f 0 t) = 0 := by
    rw [integral_congr_ae (Eventually.of_forall heq), integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => x / 3 - x ^ 2 + 2 / 3 * x ^ 3).intervalIntegrable
          0 1)]
    norm_num
  show ∫ t, f c t = ∫ t, f 0 t
  rw [integral_congr_ae (Eventually.of_forall hsplit),
    integral_add (hI 0) (((hI 1).sub (hI 0)).const_mul c :
      Integrable fun a => c * (f 1 a - f 0 a)), integral_const_mul, hdiff, mul_zero, add_zero]

end Witness


section WitnessFamily

theorem distortionSlope_polyMixDistortion (c : ℝ) {γ a : ℝ} (h : γ * a ≠ 0) :
    distortionSlope (polyMixDistortion c) γ a =
      (1 - c) * (2 - γ * a) + c * (7 / 3 - 2 * (γ * a) + 2 / 3 * (γ * a) ^ 2) := by
  rw [distortionSlope, polyMixDistortion_zero, sub_zero, div_eq_iff h]
  simp only [polyMixDistortion, quadDistortion, cubicDistortion]
  ring

/-- The domination `|w| · distortionSlope g_c (1/2) ∘ F ≤ 3 w` at the uniform distribution
function, uniformly in `c ∈ [0, 1]`. -/
theorem abs_unitIntervalWeight_mul_distortionSlope_polyMix_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (x : ℝ) : |unitIntervalWeight x| * distortionSlope (polyMixDistortion c) (1 / 2)
      (uniformCDF x) ≤ 3 * unitIntervalWeight x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hw : unitIntervalWeight x = 1 := indicator_of_mem hx _
    rw [hw, abs_one, one_mul, mul_one, uniformCDF_of_mem ⟨hx.1.le, hx.2.le⟩,
      distortionSlope_polyMixDistortion c (by linarith [hx.1] : (1 / 2 : ℝ) * x ≠ 0)]
    have h1 : 0 ≤ 1 / 2 * x := by linarith [hx.1]
    have h2 : 1 / 2 * x ≤ 1 := by linarith [hx.2]
    nlinarith [hc.1, hc.2, mul_nonneg h1 h1]
  · have hw : unitIntervalWeight x = 0 := indicator_of_notMem hx _
    simp [hw]

theorem integrable_unitIntervalWeight : Integrable unitIntervalWeight :=
  (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Ioo

theorem measurable_unitIntervalWeight : Measurable unitIntervalWeight :=
  measurable_const.indicator measurableSet_Ioo

theorem continuous_polyMixDistortion_left (u : ℝ) :
    Continuous fun c : unitInterval => polyMixDistortion c u :=
  by unfold polyMixDistortion; fun_prop

theorem integrable_abs_unitIntervalWeight_mul_distortionSlope_polyMix {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    Integrable fun x => |unitIntervalWeight x| *
      distortionSlope (polyMixDistortion c) (1 / 2) (uniformCDF x) := by
  have hcont : Continuous (polyMixDistortion c) :=
    continuous_polyMixDistortion_right c
  have hmeas : Measurable fun x =>
      distortionSlope (polyMixDistortion c) (1 / 2) (uniformCDF x) := by
    unfold distortionSlope
    exact ((hcont.comp (continuous_const.mul continuous_uniformCDF)).sub
      continuous_const).measurable.div (continuous_const.mul continuous_uniformCDF).measurable
  refine Integrable.mono' (integrable_unitIntervalWeight.const_mul 3)
    ((continuous_abs.measurable.comp measurable_unitIntervalWeight).mul hmeas).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ |unitIntervalWeight x| *
      distortionSlope (polyMixDistortion c) (1 / 2) (uniformCDF x) :=
    abs_mul_distortionSlope_nonneg (monotoneOn_polyMixDistortion hc) (by norm_num) (by norm_num)
      (uniformCDF_mem x) (unitIntervalWeight_eq_zero_of_uniformCDF_eq_zero x)
      (w := unitIntervalWeight) (F := uniformCDF)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact abs_unitIntervalWeight_mul_distortionSlope_polyMix_le hc x

/-- The derivative of `distortionOfCDF (polyMixDistortion c)` at the uniform distribution
function along `w · quarterEval` is `h ↦ g_c(1/4) h`. -/
theorem integral_concaveDirDeriv_polyMix_quarterEval (c h : ℝ) :
    ∫ x, concaveDirDeriv (polyMixDistortion c) (uniformCDF x)
      (unitIntervalWeight x * quarterEval h x) = polyMixDistortion c (1 / 4) * h := by
  have hpt : ∀ x, concaveDirDeriv (polyMixDistortion c) (uniformCDF x)
      (unitIntervalWeight x * quarterEval h x) =
      (Ioc (0 : ℝ) (1 / 4)).indicator (polyMixDeriv c) x * h := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hw : unitIntervalWeight x = 1 := indicator_of_mem hx _
      rw [hw, one_mul, uniformCDF_of_mem ⟨hx.1.le, hx.2.le⟩,
        concaveDirDeriv_of_hasDerivAt hx.1 hx.2 (hasDerivAt_polyMixDistortion c x),
        quarterEval_apply]
      by_cases hq : x ≤ 1 / 4
      · rw [indicator_of_mem (show x ∈ Iic (1 / 4 : ℝ) from hq),
          indicator_of_mem (show x ∈ Ioc (0 : ℝ) (1 / 4) from ⟨hx.1, hq⟩)]
        ring
      · rw [indicator_of_notMem (show x ∉ Iic (1 / 4 : ℝ) from hq),
          indicator_of_notMem (show x ∉ Ioc (0 : ℝ) (1 / 4) from fun h => hq h.2)]
        ring
    · have hw : unitIntervalWeight x = 0 := indicator_of_notMem hx _
      rw [hw, zero_mul, concaveDirDeriv_zero,
        indicator_of_notMem (show x ∉ Ioc (0 : ℝ) (1 / 4) from fun h =>
          hx ⟨h.1, by linarith [h.2]⟩), zero_mul]
  have hd : ∀ x ∈ uIcc (0 : ℝ) (1 / 4), HasDerivAt (polyMixDistortion c) (polyMixDeriv c x) x :=
    fun x _ => hasDerivAt_polyMixDistortion c x
  have hcd : Continuous (polyMixDeriv c) := by unfold polyMixDeriv; fun_prop
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_mul_const,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcd.intervalIntegrable _ _),
    polyMixDistortion_zero, sub_zero]

theorem polyMixDistortion_quarter (c : ℝ) :
    polyMixDistortion c (1 / 4) = (1 - c) * (7 / 16) + c * (15 / 32) := by
  simp only [polyMixDistortion, quadDistortion, cubicDistortion]
  norm_num

/-- **Non-vacuity of `quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax`**
(KSZ15, Theorem 2.4, (8)) with an infinite family whose indices are all active: the Kusuoka-type
family `g_c = (1 − c)(2u − u²) + c(7u/3 − 2u² + 2u³/3)`, `c ∈ [0, 1]`, of concave distortions
(compact in the uniform metric), at the uniform distribution function on `[0, 1]`, where all
`R_{g_c}(F)` coincide (`distortionOfCDF_polyMixDistortion_uniformCDF`). With the weight
`1_{(0,1)}`, `γ = 1/2` and increments `h · 1_{(−∞, 1/4]}`, `h ∈ ℝ`, the risk functional
`G ↦ sup_c R_{g_c}(G)` has the quasi-Hadamard directional derivative
`h ↦ sup_c g_c(1/4) h = max(7h/16, 15h/32)`, which is not linear
(`max (7/16) (15/32) + max (−7/16) (−15/32) = 1/32`). Every hypothesis is discharged. Since
`g_c` is affine in `c`, the supremum is attained at `c ∈ {0, 1}` for every `h`, so the derivative
is that of the two-element family `{g_0, g_1}`; the example does not exercise a supremum that
needs infinitely many indices. -/
theorem quasiHadamardDirDiff_iSup_polyMixDistortion_uniformCDF :
    QuasiHadamardDirDiff (fun G => ⨆ c : unitInterval, distortionOfCDF (polyMixDistortion c) G)
      {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1} uniformCDF
      (weightedEmbedOf unitIntervalWeight quarterEval) univ
      (fun h => max (7 / 16 * h) (15 / 32 * h)) := by
  have hc : ∀ c : unitInterval, (c : ℝ) ∈ Icc (0 : ℝ) 1 := fun c => c.2
  obtain ⟨-, key⟩ := quasiHadamardDirDiff_iSup_distortionFunctional_concave_eval_argmax
    (ι := unitInterval) (g := fun c => polyMixDistortion c) (γ := 1 / 2)
    (Φ := fun x => 3 * unitIntervalWeight x)
    (Ψ := fun x => (Icc (0 : ℝ) 1).indicator (fun _ => 1) x)
    (b := fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t)
    (Vφ := {G : ℝ → ℝ | ∀ x, G x ∈ Icc (0 : ℝ) 1})
    isBoundedEval_quarterEval (fun c => concaveOn_polyMixDistortion (hc c))
    (fun c => monotoneOn_polyMixDistortion (hc c)) (by norm_num) (by norm_num)
    (fun u _ => continuous_polyMixDistortion_left u)
    (Eventually.of_forall uniformCDF_mem) continuous_uniformCDF.aestronglyMeasurable
    measurable_unitIntervalWeight.aestronglyMeasurable
    (Eventually.of_forall unitIntervalWeight_eq_zero_of_uniformCDF_eq_zero)
    (fun c => integrable_abs_unitIntervalWeight_mul_distortionSlope_polyMix (hc c))
    (integrable_unitIntervalWeight.const_mul 3)
    (fun c => Eventually.of_forall
      (abs_unitIntervalWeight_mul_distortionSlope_polyMix_le (hc c)))
    (Eventually.of_forall fun x hx => by
      have hx' : x ∈ Ioo (0 : ℝ) 1 := by
        by_contra h
        exact hx (indicator_of_notMem h _)
      have hF : uniformCDF x = x := uniformCDF_of_mem ⟨hx'.1.le, hx'.2.le⟩
      simp only [hF, distortionRightDeriv_polyMixDistortion _ hx'.2,
        distortionLeftDeriv_polyMixDistortion _ hx'.1]
      constructor <;> · unfold polyMixDeriv; fun_prop)
    (fun c => integrable_comp_uniformCDF_sub
      (continuous_polyMixDistortion_right c)
      (polyMixDistortion_zero c) (polyMixDistortion_one c))
    ((integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc)
    (fun c => Eventually.of_forall fun x => by
      rw [comp_uniformCDF_sub_eq_indicator (polyMixDistortion_zero c) (polyMixDistortion_one c)]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have := polyMixDistortion_mem_Icc (hc c) hx
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, abs_zero])
    (fun G hG => Eventually.of_forall hG) univ
  convert key using 2 with G h
  · rfl
  · have hA : {i : unitInterval | ∀ k : unitInterval,
        distortionFunctional volume (polyMixDistortion k) (fun t => (Ici (0 : ℝ)).indicator
          (fun _ => 1) t) uniformCDF ≤ distortionFunctional volume (polyMixDistortion i)
          (fun t => (Ici (0 : ℝ)).indicator (fun _ => 1) t) uniformCDF} = univ := by
      refine eq_univ_of_forall fun i k => ?_
      have h1 := distortionOfCDF_polyMixDistortion_uniformCDF k
      have h2 := distortionOfCDF_polyMixDistortion_uniformCDF i
      unfold distortionOfCDF at h1 h2
      rw [h1, h2]
    rw [hA, image_univ]
    simp only [integral_concaveDirDeriv_polyMix_quarterEval, polyMixDistortion_quarter]
    have hbd : BddAbove (range fun c : unitInterval =>
        ((1 - (c : ℝ)) * (7 / 16) + c * (15 / 32)) * h) := by
      refine ⟨max (7 / 16 * h) (15 / 32 * h), ?_⟩
      rintro _ ⟨c, rfl⟩
      have := hc c
      nlinarith [le_max_left (7 / 16 * h) (15 / 32 * h), le_max_right (7 / 16 * h) (15 / 32 * h),
        this.1, this.2]
    refine le_antisymm (max_le ?_ ?_) (csSup_le (range_nonempty _) ?_)
    · refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨0, rfl⟩)
      simp
    · refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨1, rfl⟩)
      simp
    · rintro _ ⟨c, rfl⟩
      have := hc c
      nlinarith [le_max_left (7 / 16 * h) (15 / 32 * h), le_max_right (7 / 16 * h) (15 / 32 * h),
        this.1, this.2]

/-- The derivative of the witness is not linear. -/
theorem polyMix_deriv_not_linear :
    max (7 / 16 * (1 : ℝ)) (15 / 32 * 1) + max (7 / 16 * (-1 : ℝ)) (15 / 32 * (-1)) = 1 / 32 := by
  norm_num

end WitnessFamily

end EmpiricalProcess
