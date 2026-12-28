/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Independence.ZeroOne
import EmpiricalProcess.Statistics.ArgmaxChernoffLaw

/-!
# No atoms for the argmax of Brownian motion with drift; Example 3.2.14 in final form

van der Vaart and Wellner (2023), §3.2.3, Example 3.2.14 (monotone densities, pp. 403–405). The
book passes from `P(n^{1/3}(f̂ₙ(t) − f(t)) < x) = P(ĥₙ < 0)` and `ĥₙ ⇝ ĥ` to
`P(ĥₙ < 0) → P(ĥ < 0)`, which needs `P(ĥ = 0) = 0`, and then identifies the limit as
`|4f′(t)f(t)|^{1/3} argmax_h {ℤ(h) − h²}` by Problem 3.2.5. Both steps are proved here.

## Main declarations

* `ae_forall_exists_lt_sub`: a two-sided Brownian motion with variance parameter `v > 0`,
  continuous at `m`, almost surely satisfies `X(m + h) − X(m) > Ch` for arbitrarily small
  `h > 0`, for every `C` (Kolmogorov's 0-1 law for the independent increments over
  `[4^{−k−1}, 4^{−k}]` and Brownian scaling).
* `measure_argmax_eq_zero`: **the point of maximum of a two-sided Brownian motion plus a
  deterministic drift `q` has no atom at `m`** whenever `q(m + h) ≥ q(m) − Ch` for small
  `h > 0`; no measurability of the maximizer is needed.
* `measure_chernoff_eq_zero`: Chernoff's distribution has no atoms.
* `exists_chernoff`, `exists_argmax_affine_drift`: the hypotheses of Problem 3.2.5
  (`map_argmax_eq_map_rescale`) are met, for every `a, b > 0` and `c ∈ ℝ`.
* `MonotoneDensity.tendsto_measure_grenander_lt_chernoff`: **Example 3.2.14 in final form**: for
  an estimator satisfying the switching relation,
  `P*(n^{1/3}(f̂ₙ(t) − p(t)) < x) → P(|4p′(t)p(t)|^{1/3} ĝ < x)` for every `x`, with `ĝ` the
  point of maximum of `ℤ(g) − g²` for any standard two-sided Brownian motion `ℤ`.

## Compared with the book

* The premise `P(ĥ = 0) = 0` of `MonotoneDensity.tendsto_measure_grenander_lt`, used tacitly
  in the book (p. 404), is proved, by a local argument at the point (the book would get it from
  a density of Chernoff's distribution, which is not formalized).
* The switching relation (Lemma 4.1 of van der Laan and van der Vaart (2006), cited by the book
  on p. 403) is a hypothesis here; it is proved for the Grenander estimator in
  `Statistics/ArgmaxGrenander.lean`, which gives Example 3.2.14 with no hypothesis on the
  estimator (`MonotoneDensity.tendsto_measure_grenanderEstimator_lt_chernoff`).

## Not formalized

* Nothing for Example 3.2.14 beyond the above. The greatest convex minorant, the switching
  relation of Example 3.2.15 and its final form are in
  `Statistics/ArgmaxCurrentStatusSwitching.lean`
  (`CurrentStatus.tendsto_measure_gcmEstimator_lt_chernoff`).
-/

namespace EmpiricalProcess

namespace BrownianArgmax

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

section Atoms

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Telescoping over `[k, N)`. -/
private theorem sum_Ico_sub_succ (f : ℕ → ℝ) {k N : ℕ} (h : k ≤ N) :
    ∑ j ∈ Finset.Ico k N, (f j - f (j + 1)) = f k - f N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hkN ih => rw [Finset.sum_Ico_succ_top hkN, ih]; ring

/-- For `ρ > 0`, the centered normal law with variance `vρ²` gives `(−∞, Mρ]` the same mass as
the centered normal law with variance `v` gives `(−∞, M]`. -/
private theorem gaussianReal_Iic_mul_eq {v ρ : ℝ} (hv : 0 ≤ v) (hρ : 0 < ρ) (M : ℝ) :
    gaussianReal 0 (v * ρ ^ 2).toNNReal (Iic (M * ρ)) = gaussianReal 0 v.toNNReal (Iic M) := by
  have h : gaussianReal 0 (v * ρ ^ 2).toNNReal =
      (gaussianReal 0 v.toNNReal).map (fun x => ρ * x) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (by positivity : 0 ≤ v * ρ ^ 2)]
    ring
  rw [h, Measure.map_apply (by fun_prop : Measurable fun x : ℝ => ρ * x) measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iic]
  rw [mul_comm M ρ]
  exact mul_le_mul_iff_of_pos_left hρ

/-- A nondegenerate centered normal law gives `(−∞, M]` mass `< 1`. -/
private theorem gaussianReal_Iic_lt_one {v : ℝ≥0} (hv : v ≠ 0) (M : ℝ) :
    gaussianReal 0 v (Iic M) < 1 := by
  have hpos : gaussianReal 0 v (Ioi M) ≠ 0 := fun h0 =>
    by simpa [Real.volume_Ioi] using gaussianReal_absolutelyContinuous' 0 hv h0
  have hc : (Iic M)ᶜ = Ioi M := compl_Iic
  have h1 : gaussianReal 0 v (Iic M) = 1 - gaussianReal 0 v (Ioi M) := by
    rw [← hc, prob_compl_eq_one_sub measurableSet_Iic, ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  rw [h1]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos

/-- **Brownian motion is not dominated by a linear function near a point.** Let `X` be a
two-sided Brownian motion with variance parameter `v > 0`, continuous at a point `m` almost
surely. For every `C ∈ ℝ`, almost surely, for every `δ > 0` there is `h ∈ (0, δ)` with
`X(m + h) − X(m) > Ch`.

The proof: with `t_k = 4^{−k}`, the increments `D_k = Y(t_k) − Y(t_{k+1})` of
`Y(u) = X(m + u) − X(m)` are independent (uncorrelated jointly Gaussian), and
`Y(t_k) = Σ_{j ≥ k} D_j` almost surely. The event `{Y(t_k) ≤ M 2^{−k}` eventually`}` is a tail
event of `(D_k)`, so by Kolmogorov's 0-1 law it has probability `0` or `1`; by scaling its
probability is at most `P(N(0, v) ≤ M) < 1`. -/
theorem ae_forall_exists_lt_sub {X : ℝ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) (m : ℝ)
    (hc : ∀ᵐ ω ∂P, ContinuousAt (fun t => X t ω) m) (C : ℝ) :
    ∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ → ∃ h ∈ Ioo 0 δ, C * h < X (m + h) ω - X m ω := by
  have hP := hX.isGaussianProcess.isProbabilityMeasure
  -- the increment process `Y`
  have hYg : IsCenteredGaussianProcess (fun u ω => X (m + u) ω - X m ω)
      (twoSidedBrownianCov v) P := by
    have h := isCenteredGaussianProcess_affine hX m zero_le_one 1
    simpa only [one_pow, one_mul] using h
  set Y : ℝ → Ω → ℝ := fun u ω => X (m + u) ω - X m ω with hY
  have hYe : ∀ u ω, Y u ω = X (m + u) ω - X m ω := fun u ω => rfl
  set ρ : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hρ
  have hρpos : ∀ k, 0 < ρ k := fun k => by positivity
  have hρle : ∀ k, ρ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  set t : ℕ → ℝ := fun k => ρ k ^ 2 with ht
  have htpos : ∀ k, 0 < t k := fun k => by positivity
  have hanti : Antitone t := by
    intro a b hab
    simp only [ht, hρ, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- the increments
  set D₀ : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin 2, ![(1 : ℝ), -1] i * Y (![t k, t (k + 1)] i) ω
  set Cd : ℕ → ℕ → ℝ := fun j k => ∑ i : Fin 2, ∑ l : Fin 2, ![(1 : ℝ), -1] i *
    ![(1 : ℝ), -1] l * twoSidedBrownianCov v (![t j, t (j + 1)] i) (![t k, t (k + 1)] l)
  have hD₀ : IsCenteredGaussianProcess D₀ Cd P :=
    hYg.linComb (fun _ => ![(1 : ℝ), -1]) (fun k => ![t k, t (k + 1)]) fun _ _ => rfl
  have hD₀e : ∀ k ω, D₀ k ω = Y (t k) ω - Y (t (k + 1)) ω := fun k ω => by
    simp [D₀, Fin.sum_univ_two]; ring
  have hcov0 : ∀ j k, j ≠ k → Cd j k = 0 := by
    have hK : ∀ a b, 0 ≤ a → 0 ≤ b → twoSidedBrownianCov v a b = v * min a b := by
      intro a b ha hb
      simp [twoSidedBrownianCov, min_eq_right ha, min_eq_left hb]
    intro j k hjk
    simp only [Cd, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hK _ _ (htpos _).le (htpos _).le, hK _ _ (htpos _).le (htpos _).le,
      hK _ _ (htpos _).le (htpos _).le, hK _ _ (htpos _).le (htpos _).le]
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [min_eq_right (hanti h.le), min_eq_right (hanti (by omega : j ≤ k + 1)),
        min_eq_right (hanti (by omega : j + 1 ≤ k)),
        min_eq_right (hanti (by omega : j + 1 ≤ k + 1))]
      ring
    · rw [min_eq_left (hanti h.le), min_eq_left (hanti (by omega : k + 1 ≤ j)),
        min_eq_left (hanti (by omega : k ≤ j + 1)),
        min_eq_left (hanti (by omega : k + 1 ≤ j + 1))]
      ring
  -- measurable versions
  have hD₀m : ∀ k, AEMeasurable (D₀ k) P := fun k => hD₀.isGaussianProcess.aemeasurable k
  set D : ℕ → Ω → ℝ := fun k => (hD₀m k).mk _ with hDdef
  have hDm : ∀ k, Measurable (D k) := fun k => (hD₀m k).measurable_mk
  have hDae : ∀ k, D₀ k =ᵐ[P] D k := fun k => (hD₀m k).ae_eq_mk
  have hD : IsCenteredGaussianProcess D Cd P := hD₀.congr hDae
  have hind : iIndepFun D P := by
    have h := hD.isGaussianProcess.comp_right (fun p : (Σ _ : ℕ, Unit) => p.1)
    have h2 := IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ : ℕ => Unit)
      (X := fun k _ => D k) h (fun k _ => (hDm k).aemeasurable)
      (fun j k hjk _ _ => by rw [hD.covariance_eq]; exact hcov0 j k hjk)
    have h3 := h2.comp (fun _ f => f ()) (fun _ => measurable_pi_apply ())
    exact h3
  set s : ℕ → MeasurableSpace Ω := fun k => MeasurableSpace.comap (D k) inferInstance
  have hs_le : ∀ k, s k ≤ ‹MeasurableSpace Ω› := fun k => (hDm k).comap_le
  have hsind : iIndep s P := (iIndepFun_iff_iIndep _ _ _).1 hind
  -- the tail event
  set M : ℝ := |C| + 1 with hM
  set G : Set Ω := {ω | ∀ᶠ k in atTop, ∀ᶠ N in atTop,
    ∑ j ∈ Finset.Ico k N, D j ω ≤ M * ρ k} with hG
  have htail : MeasurableSet[limsup s atTop] G := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    set mn : MeasurableSpace Ω := ⨆ i, ⨆ (_ : i ≥ n), s i
    have hDn : ∀ j, n ≤ j → Measurable[mn] (D j) := fun j hj =>
      (comap_measurable (D j)).mono (le_iSup₂ (f := fun i (_ : i ≥ n) => s i) j hj) le_rfl
    have hGe : G = ⋃ K : ℕ, ⋂ k : ℕ, ⋃ N₀ : ℕ, ⋂ N : ℕ,
        {ω | max K n ≤ k → N₀ ≤ N → ∑ j ∈ Finset.Ico k N, D j ω ≤ M * ρ k} := by
      ext ω
      simp only [hG, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨K, hK⟩
        refine ⟨K, fun k => ?_⟩
        by_cases hk : max K n ≤ k
        · obtain ⟨N₀, hN₀⟩ := hK k (le_of_max_le_left hk)
          exact ⟨N₀, fun N _ hN => hN₀ N hN⟩
        · exact ⟨0, fun N h => absurd h hk⟩
      · rintro ⟨K, hK⟩
        refine ⟨max K n, fun k hk => ?_⟩
        obtain ⟨N₀, hN₀⟩ := hK k
        exact ⟨N₀, fun N hN => hN₀ N hk hN⟩
    rw [hGe]
    refine MeasurableSet.iUnion fun K => MeasurableSet.iInter fun k => MeasurableSet.iUnion
      fun N₀ => MeasurableSet.iInter fun N => ?_
    by_cases hk : max K n ≤ k
    · by_cases hN : N₀ ≤ N
      · simp only [hk, hN, true_implies]
        refine measurableSet_le (Finset.measurable_sum _ fun j hj => hDn j ?_) measurable_const
        exact (le_of_max_le_right hk).trans (Finset.mem_Ico.1 hj).1
      · simp only [hN, false_implies, imp_true_iff]
        exact MeasurableSet.univ
    · simp only [hk, false_implies]
      exact MeasurableSet.univ
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hsind htail
  -- the good event: increments are versions and `Y(t_N) → 0`
  have hgood : ∀ᵐ ω ∂P, (∀ j, D₀ j ω = D j ω) ∧
      ∀ k, Tendsto (fun N => ∑ j ∈ Finset.Ico k N, D j ω) atTop (𝓝 (Y (t k) ω)) := by
    filter_upwards [ae_all_iff.2 hDae, hc] with ω hω hcω
    refine ⟨hω, fun k => ?_⟩
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow 2
      simpa [ht, hρ] using this
    have hYt : Tendsto (fun N => Y (t N) ω) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => m + t N) atTop (𝓝 m) := by
        simpa using (tendsto_const_nhds (x := m)).add ht0
      have h2 := (hcω.tendsto.comp h1).sub_const (X m ω)
      simpa [hYe, sub_self] using h2
    have hlim : Tendsto (fun N => Y (t k) ω - Y (t N) ω) atTop (𝓝 (Y (t k) ω)) := by
      simpa using (tendsto_const_nhds (x := Y (t k) ω)).sub hYt
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hN
    rw [← sum_Ico_sub_succ (fun j => Y (t j) ω) hN]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hω j, hD₀e]
  -- `P(G) < 1`
  set γ : ℝ≥0∞ := gaussianReal 0 v.toNNReal (Iic M) with hγ
  have hγ1 : γ < 1 := gaussianReal_Iic_lt_one (by simpa using hv) M
  have hB : ∀ k, P {ω | Y (t k) ω ≤ M * ρ k} = γ := by
    intro k
    have hYk := hYg.isGaussianProcess.hasGaussianLaw_eval (t k)
    have hmap := hYk.map_eq_gaussianReal
    rw [hYg.integral_eq_zero, variance_eq_of_twoSidedBrownian hYg, abs_of_pos (htpos k)] at hmap
    have : P {ω | Y (t k) ω ≤ M * ρ k} = (P.map (Y (t k))) (Iic (M * ρ k)) := by
      rw [Measure.map_apply_of_aemeasurable hYk.aemeasurable measurableSet_Iic]
      rfl
    rw [this, hmap, gaussianReal_Iic_mul_eq hv.le (hρpos k)]
  have hGle : P G ≤ γ := by
    have hsub : G ≤ᵐ[P] {ω | ∀ᶠ k in atTop, Y (t k) ω ≤ M * ρ k} := by
      filter_upwards [hgood] with ω hω hGω
      exact hGω.mono fun k hk => le_of_tendsto (hω.2 k) hk
    refine (measure_mono_ae hsub).trans ?_
    have heq : {ω | ∀ᶠ k in atTop, Y (t k) ω ≤ M * ρ k} =
        ⋃ K, {ω | ∀ k, K ≤ k → Y (t k) ω ≤ M * ρ k} := by
      ext ω; simp [eventually_atTop]
    rw [heq, Monotone.measure_iUnion]
    · refine iSup_le fun K => ?_
      rw [← hB K]
      exact measure_mono fun ω hω => hω K le_rfl
    · intro K K' hKK' ω hω k hk
      exact hω k (hKK'.trans hk)
  have hG0 : P G = 0 := by
    rcases h01 with h | h
    · exact h
    · exact absurd (h ▸ hGle) (not_le.2 hγ1)
  -- conclusion
  have hnotG : ∀ᵐ ω ∂P, ω ∉ G := measure_eq_zero_iff_ae_notMem.1 hG0
  filter_upwards [hnotG, hgood] with ω hωG hω δ hδ
  have hfreq : ∃ᶠ k in atTop, M * ρ k ≤ Y (t k) ω := by
    have h1 : ∃ᶠ k in atTop, ¬ ∀ᶠ N in atTop, ∑ j ∈ Finset.Ico k N, D j ω ≤ M * ρ k := by
      exact Filter.not_eventually.1 hωG
    refine h1.mono fun k hk => ?_
    by_contra hlt
    push Not at hlt
    exact hk ((hω.2 k).eventually (ge_mem_nhds hlt) |>.mono fun N hN => hN)
  have ht0 : ∀ᶠ k in atTop, t k < δ := by
    have : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow 2
      simpa [ht, hρ] using this
    exact this.eventually (gt_mem_nhds hδ)
  obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually ht0).exists
  refine ⟨t k, ⟨htpos k, hk2⟩, ?_⟩
  rw [← hYe]
  have h1 : C * t k ≤ |C| * ρ k := by
    have : t k ≤ ρ k := by
      simp only [ht]
      nlinarith [hρpos k, hρle k]
    calc C * t k ≤ |C| * t k := mul_le_mul_of_nonneg_right (le_abs_self C) (htpos k).le
      _ ≤ |C| * ρ k := mul_le_mul_of_nonneg_left this (abs_nonneg C)
  have h2 : |C| * ρ k < M * ρ k := by
    rw [hM]; nlinarith [hρpos k]
  linarith

/-- **The point of maximum of a two-sided Brownian motion with drift has no atoms** at points
where the drift is not too steep to the right. Let `X` be a two-sided Brownian motion with
variance parameter `v > 0`, continuous at `m` almost surely, and let `q` satisfy
`q(m + h) ≥ q(m) − Ch` for `h ∈ (0, δ)` (e.g. `q` right-differentiable at `m`, or a
polynomial). If `ĝ` is almost surely a point of maximum of `X + q`, then `P(ĝ = m) = 0`. No
measurability of `ĝ` is needed. -/
theorem measure_argmax_eq_zero {X : ℝ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : IsCenteredGaussianProcess X (twoSidedBrownianCov v) P) {q : ℝ → ℝ} {m C δ : ℝ}
    (hδ : 0 < δ) (hq : ∀ h ∈ Ioo 0 δ, q m - C * h ≤ q (m + h))
    (hc : ∀ᵐ ω ∂P, ContinuousAt (fun t => X t ω) m) {g : Ω → ℝ}
    (hmax : ∀ᵐ ω ∂P, ∀ t, X t ω + q t ≤ X (g ω) ω + q (g ω)) :
    P {ω | g ω = m} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_forall_exists_lt_sub hv hX m hc C, hmax] with ω h1 h2 heq
  obtain ⟨h, hh, hlt⟩ := h1 δ hδ
  have h3 := h2 (m + h)
  have h4 := hq h hh
  rw [heq] at h3
  linarith

end Atoms

section Examples

/-- **Chernoff's distribution: existence.** There are a standard two-sided Brownian motion `ℤ`
(every path continuous) and a measurable `ĝ` that is almost surely a point of maximum of
`g ↦ ℤ(g) − g²`. -/
theorem exists_chernoff :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (gg : Ω → ℝ),
      IsProbabilityMeasure P ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P ∧
      (∀ ω, Continuous fun g => Z g ω) ∧ Measurable gg ∧
      ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2 := by
  obtain ⟨Ω, _, P, G, sl, hP, -, hGc, -, hG, hsl, hmax⟩ :=
    exists_twoSidedBrownianMotion_argmax 1 1 zero_le_one one_pos
  refine ⟨Ω, inferInstance, P, G, sl, hP, hG, hGc, hsl, ?_⟩
  filter_upwards [hmax] with ω hω g
  by_cases hg : g = sl ω
  · rw [hg]
  · have := hω g hg
    simp only [one_mul] at this
    exact this.le

/-- **The hypotheses of Problem 3.2.5 can be met** for all `a, b > 0` and `c ∈ ℝ`: there are a
standard two-sided Brownian motion `ℤ` (every path continuous) and a measurable `ĥ` that is
almost surely a point of maximum of `h ↦ aℤ(h) − bh² − ch`. -/
theorem exists_argmax_affine_drift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ → Ω → ℝ) (hh : Ω → ℝ),
      IsProbabilityMeasure P ∧ IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P ∧
      (∀ ω, Continuous fun h => Z h ω) ∧ Measurable hh ∧
      ∀ᵐ ω ∂P, ∀ h, a * Z h ω - b * h ^ 2 - c * h ≤ a * Z (hh ω) ω - b * hh ω ^ 2 - c * hh ω := by
  obtain ⟨Ω, _, P, G, hP, hGm, hGc, hG0, hGg, hG⟩ := exists_twoSidedBrownianMotion 1 zero_le_one
  set F : Ω → ℝ → ℝ := fun ω h => a * G h ω - b * h ^ 2 - c * h with hF
  have hFc : ∀ ω, Continuous (F ω) := fun ω =>
    ((continuous_const.mul (hGc ω)).sub (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul continuous_id)
  have hex : ∀ ω, ∃ x, ∀ h, F ω h ≤ F ω x := by
    intro ω
    obtain ⟨M, hM⟩ := hGg ω
    have hM0 : 0 ≤ M := by simpa [hG0] using hM 0
    obtain ⟨x, hx⟩ := exists_forall_sub_mul_sq_le (f := fun h => a * G h ω - c * h)
      ((continuous_const.mul (hGc ω)).sub (continuous_const.mul continuous_id))
      (by simp [hG0]) hb (M := a * M + |c|) (fun s => by
        calc |a * G s ω - c * s| ≤ |a * G s ω| + |c * s| := abs_sub _ _
          _ = a * |G s ω| + |c| * |s| := by rw [abs_mul, abs_mul, abs_of_pos ha]
          _ ≤ a * (M * (1 + |s|)) + |c| * (1 + |s|) := by
              gcongr
              · exact hM s
              · linarith [abs_nonneg s]
          _ = (a * M + |c|) * (1 + |s|) := by ring)
    exact ⟨x, fun h => by have := hx h; simp only [hF]; linarith⟩
  -- uniqueness through Proposition A.2.25 for the Gaussian process `aℤ`
  have haG : IsCenteredGaussianProcess (fun u ω => a * G u ω) (twoSidedBrownianCov (a ^ 2)) P := by
    have h := isCenteredGaussianProcess_affine hG 0 zero_le_one a
    simpa only [zero_add, one_mul, hG0, sub_zero, mul_one] using h
  have huniq := GaussianArgmax.ae_eq_of_isMax_add' haG.isGaussianProcess
    (fun h => -(b * h ^ 2) - c * h) (ae_of_all _ fun ω => by
      simpa only [hF, sub_eq_add_neg, add_assoc] using hFc ω)
    (fun s t hst => by
      rw [haG.variance_sub, twoSidedBrownianCov_incr]
      exact mul_ne_zero (by positivity) (abs_ne_zero.2 (sub_ne_zero.2 hst)))
  obtain ⟨hl, hlm, hlmax⟩ := ArgmaxMaximizer.exists_measurable_isMax (P := P) (Z := F)
    (fun h => (((hGm h).const_mul a).sub_const _).sub_const _ |>.aemeasurable)
    (ae_of_all _ hFc) (ae_of_all _ hex) (by
      filter_upwards [huniq] with ω hω x y hx hy
      exact hω x y (fun t => by have := hx t; simp only [hF] at this; linarith)
        (fun t => by have := hy t; simp only [hF] at this; linarith))
  exact ⟨Ω, inferInstance, P, G, hl, hP, hG, hGc, hlm, hlmax⟩

/-- **Chernoff's distribution has no atoms**: for any standard two-sided Brownian motion `ℤ`
with almost surely continuous paths and any `ĝ` that is almost surely a point of maximum of
`g ↦ ℤ(g) − g²`, `P(ĝ = m) = 0` for every `m ∈ ℝ`. -/
theorem measure_chernoff_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ → Ω → ℝ} (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P)
    (hZc : ∀ᵐ ω ∂P, Continuous fun g => Z g ω) {gg : Ω → ℝ}
    (hmax : ∀ᵐ ω ∂P, ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) (m : ℝ) :
    P {ω | gg ω = m} = 0 := by
  refine measure_argmax_eq_zero one_pos hZ (q := fun g => -g ^ 2) (C := 2 * |m| + 1)
    one_pos (fun h hh => ?_) (hZc.mono fun ω h => h.continuousAt) ?_
  · have h1 := neg_abs_le m
    have h2 : h ^ 2 ≤ h := by nlinarith [hh.1, hh.2]
    have h3 : m * h ≤ |m| * h := mul_le_mul_of_nonneg_right (le_abs_self m) hh.1.le
    nlinarith [h3, h2]
  · filter_upwards [hmax] with ω hω g
    simpa only [sub_eq_add_neg] using hω g

end Examples

end BrownianArgmax

namespace MonotoneDensity

open MeasureTheory ProbabilityTheory Filter Topology Set WindowEstimator IntervalIndicators
open scoped ENNReal NNReal

variable {p : ℝ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]

/-- `−d · (√p/(−d/2))^{2/3} = (4p|d|)^{1/3}` for `d < 0`, `p > 0`. -/
private theorem neg_mul_rpow_two_thirds_eq {d q : ℝ} (hd : d < 0) (hq : 0 < q) :
    -d * (1 * √q / (-d / 2)) ^ (2 / 3 : ℝ) = (4 * q * |d|) ^ (1 / 3 : ℝ) := by
  have he : 0 < -d := neg_pos.2 hd
  set y := 1 * √q / (-d / 2) with hy
  have hy0 : 0 < y := by positivity
  have h1 : 0 ≤ -d * y ^ (2 / 3 : ℝ) := by positivity
  have h2 : 0 ≤ (4 * q * |d|) ^ (1 / 3 : ℝ) := by positivity
  refine (pow_left_inj₀ h1 h2 (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
  rw [mul_pow, ← Real.rpow_natCast (y ^ (2 / 3 : ℝ)), ← Real.rpow_mul hy0.le,
    ← Real.rpow_natCast ((4 * q * |d|) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by positivity)]
  norm_num
  rw [hy, abs_of_neg hd, div_pow, one_mul, Real.sq_sqrt hq.le]
  field_simp
  ring

/-- **Example 3.2.14, final form** (van der Vaart and Wellner (2023), pp. 403–405): for an
estimator `f̂ₙ` satisfying the switching relation (hypothesis `hswitch`, as in
`tendsto_measure_grenander_lt`), at every `x ∈ ℝ`,
`P*(n^{1/3}(f̂ₙ(t) − p(t)) < x) → P(|4p′(t)p(t)|^{1/3} ĝ < x)`, where `ĝ` is the point of maximum
of `g ↦ ℤ(g) − g²` for a standard two-sided Brownian motion `ℤ`, on any probability space (the
law does not depend on the choice: `BrownianArgmax.map_argmax_eq_map_argmax`). This is the book's
`n^{1/3}(f̂ₙ(t) − f(t)) ⇝ |4f′(t)f(t)|^{1/3} argmax_h {ℤ(h) − h²}`, as convergence of the
distribution functions at every point (the limit law has no atoms:
`BrownianArgmax.measure_chernoff_eq_zero`).

**Compared with `tendsto_measure_grenander_lt`**: the premise `P(ĥ = 0) = 0` is discharged
(`BrownianArgmax.measure_argmax_eq_zero`), and the limit is identified through Problem 3.2.5
(`BrownianArgmax.map_argmax_eq_map_rescale`, applied with `c = x` of either sign; the book
states the problem for `c > 0` only). The switching relation remains a hypothesis here; for the
Grenander estimator it is proved in `grenanderEstimator_lt_iff`
(`tendsto_measure_grenanderEstimator_lt_chernoff`).

**Non-vacuity**: all hypotheses hold for the standard exponential law at `t = 1` with the
Grenander estimator (`tendsto_measure_grenanderEstimator_lt_chernoff_exponential` in
`Statistics/ArgmaxGrenander.lean`); the limit data `(ℤ, ĝ)` exist by
`BrownianArgmax.exists_chernoff`. -/
theorem tendsto_measure_grenander_lt_chernoff (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hP : P = volume.withDensity fun x => ENNReal.ofReal (p x)) (hanti : AntitoneOn p (Ici 0))
    {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt p d t) (hd0 : d < 0) (x : ℝ)
    {sn : ∀ n, (Fin n → ℝ) → ℝ} (hsn : ∀ n y, sn n y ∈ Ici (0 : ℝ))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
      {y | ∃ s ∈ Ici (0 : ℝ), (n : ℝ)⁻¹ * ∑ i, halfLine (sn n y) (y i) -
          (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * sn n y + ε / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 <
        (n : ℝ)⁻¹ * ∑ i, halfLine s (y i) - (p t + x / (n : ℝ) ^ (1 / 3 : ℝ)) * s}) atTop
        (𝓝 0))
    {fhat : ∀ n, (Fin n → ℝ) → ℝ}
    (hswitch : ∀ n y, fhat n y < p t + x / (n : ℝ) ^ (1 / 3 : ℝ) ↔ sn n y < t)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} {Z : ℝ → Ω'' → ℝ}
    (hZ : IsCenteredGaussianProcess Z (twoSidedBrownianCov 1) P'')
    (hZc : ∀ᵐ ω ∂P'', Continuous fun g => Z g ω) {gg : Ω'' → ℝ} (hgm : Measurable gg)
    (hmax' : ∀ᵐ ω ∂P'', ∀ g, Z g ω - g ^ 2 ≤ Z (gg ω) ω - gg ω ^ 2) :
    Tendsto (fun n : ℕ => Measure.pi (fun _ : Fin n => P)
        {y | (n : ℝ) ^ (1 / 3 : ℝ) * (fhat n y - p t) < x}) atTop
      (𝓝 (P'' {ω | (4 * p t * |d|) ^ (1 / 3 : ℝ) * gg ω < x})) := by
  obtain ⟨Ω', m, P', G, hl, hP', hc, hG, hlm, hmax, -, hlim⟩ :=
    tendsto_measure_grenander_lt hpm hp0 hP hanti ht hd hd0 x hsn hnear hswitch
  have hpt : 0 < p t := pos_of_hasDerivAt_neg hp0 hd hd0
  -- `P(ĥ = 0) = 0`
  have h0 : P' {ω | hl ω = 0} = 0 := by
    refine BrownianArgmax.measure_argmax_eq_zero hpt hG
      (q := fun h => 1 / 2 * d * h ^ 2 - x * h) (m := 0) (C := |d| / 2 + |x|) one_pos
      (fun h hh => ?_) (ae_of_all _ fun ω => (hc ω).continuousAt) hmax
    have h2 : h ^ 2 ≤ h := by nlinarith [hh.1, hh.2]
    have h3 := neg_abs_le d
    have h4 := le_abs_self x
    simp only [zero_add]
    nlinarith [hh.1, abs_nonneg d, abs_nonneg x]
  -- identify the limit through Problem 3.2.5
  have hlaw := BrownianArgmax.map_argmax_eq_map_rescale (v := p t) hpt hG
    (ae_of_all _ fun ω => hc ω) hZ hZc (a := 1) (b := -d / 2) (c := x) one_pos
    (by linarith) hlm (by
      filter_upwards [hmax] with ω hω h
      have := hω h
      linarith) hgm hmax'
  have hf : Measurable fun ω => (1 * √(p t) / (-d / 2)) ^ (2 / 3 : ℝ) * gg ω -
      x / (2 * (-d / 2)) := (measurable_const.mul hgm).sub_const _
  have hlt : P' {ω | hl ω < 0} = P'' {ω | (4 * p t * |d|) ^ (1 / 3 : ℝ) * gg ω < x} := by
    have e1 : P' {ω | hl ω < 0} = (P'.map hl) (Iio 0) := by
      rw [Measure.map_apply hlm measurableSet_Iio]; rfl
    rw [e1, hlaw, Measure.map_apply hf measurableSet_Iio]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iio, mem_ofPred_eq]
    rw [← neg_mul_rpow_two_thirds_eq hd0 hpt]
    have he : 0 < -d := neg_pos.2 hd0
    have e2 : x / (2 * (-d / 2)) = x / -d := by ring_nf
    rw [e2, sub_neg, lt_div_iff₀ he]
    constructor <;> intro h <;> linarith
  rw [← hlt]
  exact hlim h0

end MonotoneDensity

end EmpiricalProcess
