/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.FangSantosDerivEstimator

/-!
# Fang and Santos (2019): the derivative estimator (28) with a data-driven threshold

Z. Fang and A. Santos, *Inference on directionally differentiable functions*, Rev. Econ. Stud.
86 (2019), 377–412, Example 2.2 (cont.), display (28) and the choice of `κ_n` (p. 392);
Supplementary Appendix, §S.4.2, Lemma S.4.4 (p. 30).

## Setting

The estimator (28) of the directional derivative (15) in the interval outcome regression decides
the regime of `τ_{b₀'Z_i}` by the pre-test `|T_i| ≤ κ_n`, `T_i = r_n b̂_n'Z_i/‖Z_i‖`
(`intervalRegDerivEst`). `Literature/FangSantosDerivEstimator.lean` proves Assumption 4 for a
deterministic threshold with `κ_n → ∞`, `κ_n/r_n → 0`. The paper suggests the data-driven
threshold the conditional `1 − α_n` quantile of `‖G*_{b,n}‖` for some `α_n ↓ 0` (p. 392).
Here the threshold `κ̂_n(ω)` is an arbitrary random variable (no measurability) with

* `κ̂_n → ∞` in outer probability: `P*(κ̂_n ≤ C) → 0` for every `C`;
* `κ̂_n/r_n → 0` in outer probability: `P*(κ̂_n > τ r_n) → 0` for every `τ > 0`.

## Main results

* `derivEstConsistent_intervalRegDerivEst_of_random`: **(28) with a data-driven threshold
  satisfies Assumption 4**, under the hypotheses of `derivEstConsistent_intervalRegDerivEst`
  with the two conditions above in place of `κ_n → ∞`, `κ_n/r_n → 0` (and `r_n → ∞`).
* `tendsto_measure_dBL_intervalRegDerivEst_bootstrap_of_random`: the bootstrap of p. 392 with
  the data-driven threshold (Theorem 3.2), given bootstrap consistency for `(G_b, G_ψ)`.
* `intervalRegMisclassWeight_mono`: the misclassification weight is monotone in the band.
* Non-vacuity: `derivEstConsistent_intervalRegDerivEst_of_random_example` (the kink design of
  `derivEstConsistent_intervalRegDerivEst_example`, with the random threshold
  `κ̂_n(x) = (n + 1)(1 + 1/(1 + x²))`).

## Not formalized

* That the paper's quantile choice satisfies the two conditions. They are not automatic: `κ̂_n →
  ∞` needs the norm of the bootstrap limit `G_b` to have unbounded support, and `κ̂_n/√n → 0`
  needs `α_n` to decrease slowly relative to the accuracy of the bootstrap (for `α_n` below the
  smallest atom `n^{-n}` of the Efron bootstrap law, the quantile is the largest resampled
  value). The paper asks only for some `α_n ↓ 0`, which is consistent with this. Sufficient
  conditions (unbounded support of the limit, `α_n r_n² → ∞`, conditionally bounded second
  moments) are proved in `Literature/FangSantosQuantileThreshold.lean`.

## Literature inputs

None.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set Metric ProbabilityTheory Finset
open ZEstimator (linfEval evalContSubmodule linfEval_apply_of_mem norm_linfEval_le)
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The misclassification weight `‖z‖ |d| 1{0 < |b₀'z| ≤ δ‖z‖}` is monotone in the band `δ`. -/
theorem intervalRegMisclassWeight_mono (b₀ : F) {δ δ' : ℝ} (hδ : δ ≤ δ') (z : F) (d : ℝ) :
    intervalRegMisclassWeight b₀ δ z d ≤ intervalRegMisclassWeight b₀ δ' z d := by
  unfold intervalRegMisclassWeight
  have h0 : 0 ≤ ‖z‖ * |d| := by positivity
  have hle : δ * ‖z‖ ≤ δ' * ‖z‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg z)
  split_ifs with h1 h2 <;> try simp
  · exact absurd ⟨h1.1, h1.2.trans hle⟩ h2
  · positivity

/-- **Example 2.2 (cont.), the derivative estimator (28) with a data-driven threshold satisfies
Assumption 4** (Fang and Santos (2019), p. 392; Lemma S.4.4, Supplementary Appendix p. 30;
Assumption 4, display (23), p. 389). As `derivEstConsistent_intervalRegDerivEst`, with the
deterministic `κ_n` replaced by a random threshold `κ̂_n(ω)` such that `κ̂_n → ∞` and
`κ̂_n/r_n → 0` in outer probability, and `r_n → ∞`. No measurability of `κ̂_n` is assumed.
The proof is that of `derivEstConsistent_intervalRegDerivEst`: on `{κ̂_n > M}` the pre-test
misclassifies only in the band `0 < |b₀'Z_i| ≤ ((κ̂_n + M)/r_n)‖Z_i‖`, which on
`{κ̂_n ≤ τ r_n}` lies inside the deterministic band of width `2τ` once `M/r_n ≤ τ`, and the
expected weight of that band is small for small `τ`. -/
theorem derivEstConsistent_intervalRegDerivEst_of_random {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ} (hzf : Measurable zf)
    (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} {b₀ : F} (hb₀ : b₀ ∈ interior B) {r : ℕ → ℝ} {κh : ℕ → Ω → ℝ}
    {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hrinf : Tendsto r atTop atTop)
    (hκ : ∀ C : ℝ, Tendsto (fun n => P {ω | κh n ω ≤ C}) atTop (𝓝 0))
    (hκr : ∀ τ : ℝ, 0 < τ → Tendsto (fun n => P {ω | τ * r n < κh n ω}) atTop (𝓝 0)) :
    DerivEstConsistent (fun _ : ℕ => P)
      (fun n ω h => intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
        (fun i => yuf (X i ω)) B n (κh n ω) (r n) (bh n ω) h)
      (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀)
      ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) := by
  intro K hK hKD ε hε η hη
  have hZ0 : Measurable fun ω => zf (X 0 ω) := hzf.comp (hX 0)
  have hYl0 : Measurable fun ω => ylf (X 0 ω) := hylf.comp (hX 0)
  have hYu0 : Measurable fun ω => yuf (X 0 ω) := hyuf.comp (hX 0)
  -- a bound on the directions
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R := max R0 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  -- equicontinuity of the `ℓ^∞` components at `b₀`
  have hKc : ∀ k ∈ K, ContinuousWithinAt (fun b => linfEval ℝ B b k.2) B b₀ := fun k hk =>
    (Submodule.mem_prod.1 (hKD hk)).2
  have hev := eventually_forall_abs_linfEval_sub_lt hK hKc (by positivity : 0 < ε / 4)
  rw [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hb₀)] at hev
  obtain ⟨ρ, hρ, hρK⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min 1 (ε / 8) with hδdef
  have hδ0 : 0 < δ := by positivity
  refine ⟨δ, hδ0, ?_⟩
  set η' := η / 6 with hη'def
  have hη' : 0 < η' := by positivity
  -- (1) `b̂_n` is close to `b₀`
  obtain ⟨M1, hM1⟩ := hO η' hη'
  have E1 : ∀ᶠ n in atTop, P {ω | ρ ≤ ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η' := by
    filter_upwards [hM1, hrinf.eventually_gt_atTop (max (M1 / ρ) 0)] with n hn hrn
    refine le_trans (measure_mono ?_) hn
    intro ω hω
    change ρ ≤ _ at hω
    show M1 < r n * ‖bh n ω - b₀‖
    have h1 : M1 / ρ < r n := (le_max_left _ _).trans_lt hrn
    have h0 : 0 < r n := (le_max_right _ _).trans_lt hrn
    rw [div_lt_iff₀ hρ] at h1
    nlinarith
  -- (2) `r_n(b̂_n − b₀) = O_P(1)`
  obtain ⟨M0, hM0⟩ := hO η' hη'
  set M := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have E2 : ∀ᶠ n in atTop, P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η' :=
    hM0.mono fun n hn =>
      le_trans (measure_mono (by
        intro ω h
        simp only [Set.mem_ofPred_eq] at h ⊢
        exact (le_max_left M0 0).trans_lt h)) hn
  -- (3) a deterministic band whose expected misclassification weight is small
  set t := ε / (8 * R) with htdef
  have ht : 0 < t := by positivity
  have hEw := tendsto_integral_intervalRegMisclassWeight hZ0 hYl0 hYu0 hw b₀
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := ((tendsto_order.1 (hEw.div_const t)).2 η' (by rw [zero_div]; exact hη')).exists
  set τ := 1 / ((k : ℝ) + 1) / 2 with hτdef
  have hτ : 0 < τ := by positivity
  have hwk : Measurable fun x =>
      intervalRegMisclassWeight b₀ (1 / ((k : ℝ) + 1)) (zf x) (yuf x - ylf x) :=
    measurable_intervalRegMisclassWeight hzf hylf hyuf b₀ _
  have E3 : ∀ n : ℕ, P {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      intervalRegMisclassWeight b₀ (1 / ((k : ℝ) + 1)) (zf (X i ω))
        (yuf (X i ω) - ylf (X i ω))} ≤ ENNReal.ofReal η' := fun n => by
    refine (measure_lt_avg_le hid hwk (fun x => intervalRegMisclassWeight_nonneg _ _ _ _)
      (Integrable.mono' hw (hwk.comp (hX 0)).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)) n ht).trans (ENNReal.ofReal_le_ofReal hk.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalRegMisclassWeight_nonneg _ _ _ _)]
    simp only [intervalRegMisclassWeight, intervalRegEnvelope]
    have h0 : 0 ≤ ‖zf (X 0 ω)‖ * |yuf (X 0 ω) - ylf (X 0 ω)| := by positivity
    have h1 : 0 ≤ ‖zf (X 0 ω)‖ * |ylf (X 0 ω)| := by positivity
    split_ifs <;> nlinarith
  -- (4) the threshold exceeds `M` and is below `τ r_n`
  have E5 : ∀ᶠ n in atTop, P {ω | κh n ω ≤ M} ≤ ENNReal.ofReal η' :=
    (tendsto_order.1 (hκ M)).2 _ (ENNReal.ofReal_pos.2 hη') |>.mono fun n hn => hn.le
  have E6 : ∀ᶠ n in atTop, P {ω | τ * r n < κh n ω} ≤ ENNReal.ofReal η' :=
    (tendsto_order.1 (hκr τ hτ)).2 _ (ENNReal.ofReal_pos.2 hη') |>.mono fun n hn => hn.le
  -- (5) uniform law of large numbers for the integrand of (15)
  have E4 := eventually_measure_exists_lt_abs_avg_sub_le hX hind hid
    (g := fun v x => intervalRegDerivIntegrand zf ylf yuf b₀ v x)
    (fun v => measurable_intervalRegDerivIntegrand hzf hylf hyuf b₀ v)
    (fun v => integrable_intervalRegDerivIntegrand hZ0.aestronglyMeasurable
      hYl0.aestronglyMeasurable hYu0.aestronglyMeasurable hw b₀ v)
    (measurable_intervalRegEnvelope hzf hylf hyuf) (fun x => intervalRegEnvelope_nonneg x) hw
    (fun v u x => ?lip) R (by positivity : 0 < ε / 4) hη'
  case lip =>
    unfold intervalRegDerivIntegrand intervalRegEnvelope
    have hd := abs_maxZeroDeriv_sub_le (inner ℝ b₀ (zf x)) (inner ℝ v (zf x))
      (inner ℝ u (zf x))
    have hvu : |inner ℝ v (zf x) - inner ℝ u (zf x)| ≤ ‖v - u‖ * ‖zf x‖ := by
      rw [← inner_sub_left]; exact abs_real_inner_le_norm _ _
    have e1 : inner ℝ v (zf x) * ylf x + maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ v (zf x)) *
        (yuf x - ylf x) - (inner ℝ u (zf x) * ylf x +
          maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ u (zf x)) * (yuf x - ylf x)) =
        (inner ℝ v (zf x) - inner ℝ u (zf x)) * ylf x +
          (maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ v (zf x)) -
            maxZeroDeriv (inner ℝ b₀ (zf x)) (inner ℝ u (zf x))) * (yuf x - ylf x) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ |ylf x| := abs_nonneg _
    have h0' : 0 ≤ |yuf x - ylf x| := abs_nonneg _
    calc _ ≤ (‖v - u‖ * ‖zf x‖) * |ylf x| + (‖v - u‖ * ‖zf x‖) * |yuf x - ylf x| :=
          add_le_add (mul_le_mul_of_nonneg_right hvu h0)
            (mul_le_mul_of_nonneg_right (hd.trans hvu) h0')
      _ = _ := by ring
  filter_upwards [E1, E2, E4, E5, E6, hrinf.eventually_gt_atTop (max (M / τ) 0)] with n h1 h2 h4
    h5 h6 hrn
  have hrn0 : 0 < r n := (le_max_right _ _).trans_lt hrn
  have hMr : M ≤ τ * r n := by
    have := (le_max_left (M / τ) 0).trans_lt hrn
    rw [div_lt_iff₀ hτ] at this
    linarith
  calc P {ω | ∃ h ∈ thickening δ K, ε < dist (intervalRegDerivEst (fun i => zf (X i ω))
        (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) B n (κh n ω) (r n) (bh n ω) h)
        (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
          (fun ω => yuf (X 0 ω)) B b₀ h)}
      ≤ P ({ω | ρ ≤ ‖bh n ω - b₀‖} ∪ {ω | M < r n * ‖bh n ω - b₀‖} ∪
          {ω | t < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
            (1 / ((k : ℝ) + 1)) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω))} ∪
          {ω | ∃ v ∈ closedBall (0 : F) R, ε / 4 < |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            intervalRegDerivIntegrand zf ylf yuf b₀ v (X i ω) -
              ∫ ω, intervalRegDerivIntegrand zf ylf yuf b₀ v (X 0 ω) ∂P|} ∪
          {ω | κh n ω ≤ M} ∪ {ω | τ * r n < κh n ω}) := by
        refine measure_mono fun ω ⟨h, hh, hlt⟩ => ?_
        by_contra hnot
        simp only [Set.mem_union, mem_ofPred_eq, not_or, not_le, not_lt, not_exists, not_and]
          at hnot
        obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hnot
        obtain ⟨k', hk', hhk⟩ := mem_thickening_iff.1 hh
        have hhk' : ‖h - k'‖ < δ := by rw [← dist_eq_norm]; exact hhk
        have hh1 : ‖h.1‖ ≤ R := by
          have := norm_sub_norm_le h k'
          have := norm_fst_le h
          have := hR0 k' hk'
          have : R0 ≤ max R0 0 := le_max_left _ _
          have : δ ≤ 1 := min_le_left _ _
          linarith
        have hh2 : ‖h.2 - k'.2‖ < δ :=
          lt_of_le_of_lt (by rw [← Prod.snd_sub]; exact norm_snd_le _) hhk'
        -- the `h_ψ` part
        have hT1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B b₀ h.2| ≤ ε / 2 := by
          have hk2 := hρK (by rw [dist_eq_norm]; exact n1) k' hk'
          have hδ8 : δ ≤ ε / 8 := min_le_right _ _
          have a1 : |linfEval ℝ B (bh n ω) h.2 - linfEval ℝ B (bh n ω) k'.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt hh2
          have a2 : |linfEval ℝ B b₀ k'.2 - linfEval ℝ B b₀ h.2| < δ := by
            rw [← map_sub]; exact (abs_linfEval_le _ _).trans_lt (by rwa [norm_sub_rev])
          rw [abs_lt] at a1 a2 hk2
          rw [abs_le]; constructor <;> linarith
        -- the pre-test part
        have hT2 := abs_intervalRegDerivEst_sub_avg_le (fun i => zf (X i ω))
          (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) (B := B) n hrn0 hM n5 n2 h
        have hband : (κh n ω + M) / r n ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_iff₀ hrn0]
          have : 1 / ((k : ℝ) + 1) = 2 * τ := by rw [hτdef]; ring
          rw [this]
          linarith
        have hT2' : |(intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κh n ω) (r n) (bh n ω) h -
              linfEval ℝ B (bh n ω) h.2) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              intervalRegDerivIntegrand zf ylf yuf b₀ h.1 (X i ω)| ≤ ε / 4 := by
          refine hT2.trans ?_
          have hmono : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
                ((κh n ω + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)) ≤
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
                (1 / ((k : ℝ) + 1)) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
              intervalRegMisclassWeight_mono b₀ hband _ _) (inv_nonneg.2 n.cast_nonneg)
          have hw0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
              ((κh n ω + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)) :=
            mul_nonneg (inv_nonneg.2 n.cast_nonneg)
              (sum_nonneg fun i _ => intervalRegMisclassWeight_nonneg _ _ _ _)
          calc 2 * ‖h.1‖ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intervalRegMisclassWeight b₀
                ((κh n ω + M) / r n) (zf (X i ω)) (yuf (X i ω) - ylf (X i ω)))
              ≤ 2 * R * t := by
                gcongr
                exact hmono.trans n3
            _ = ε / 4 := by rw [htdef]; field_simp; ring
        -- the law of large numbers part
        have hT3 := n4 h.1 (mem_closedBall_zero_iff.2 hh1)
        have hfin : |intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω))
            (fun i => yuf (X i ω)) B n (κh n ω) (r n) (bh n ω) h -
            intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ h| ≤ ε := by
          have e : intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
              (fun ω => yuf (X 0 ω)) B b₀ h = linfEval ℝ B b₀ h.2 +
                ∫ ω, intervalRegDerivIntegrand zf ylf yuf b₀ h.1 (X 0 ω) ∂P := rfl
          rw [e]
          rw [abs_le] at hT1 hT2' hT3 ⊢
          constructor <;> linarith
        rw [Real.dist_eq] at hlt
        linarith
    _ ≤ ENNReal.ofReal η' + ENNReal.ofReal η' + ENNReal.ofReal η' + ENNReal.ofReal η' +
          ENNReal.ofReal η' + ENNReal.ofReal η' :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add ((measure_union_le _ _).trans (add_le_add h1 h2)) (E3 n))) h4)) h5))
          h6)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [hη'def]
        ring

/-- **Example 2.2 (cont.), the bootstrap with the estimator (28) and a data-driven threshold**
(Fang and Santos (2019), p. 392; Theorem 3.2): as
`tendsto_measure_dBL_intervalRegDerivEst_bootstrap`, with the threshold `κ̂_n(ω)` of
`derivEstConsistent_intervalRegDerivEst_of_random`. Bootstrap consistency for `(G_b, G_ψ)` is the
hypothesis `hboot` (see `Literature/FangSantosDonskerBootstrap.lean` for estimators linear in a
Donsker empirical process). No non-vacuity example is given: one would need a bootstrap law
`ξ_n` and draws `𝔾*_n` satisfying `hboot`, i.e. a bootstrap central limit theorem in
`ℝ^{d_z} × ℓ^∞(B)`; the derivative-estimator hypotheses are witnessed by
`derivEstConsistent_intervalRegDerivEst_of_random_example`. -/
theorem tendsto_measure_dBL_intervalRegDerivEst_bootstrap_of_random {Ω 𝒳 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {zf : 𝒳 → F} {ylf yuf : 𝒳 → ℝ}
    (hzf : Measurable zf) (hylf : Measurable ylf) (hyuf : Measurable yuf) {X : ℕ → Ω → 𝒳}
    (hX : ∀ i, Measurable (X i)) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hw : Integrable (fun ω => intervalRegEnvelope zf ylf yuf (X 0 ω)) P)
    {B : Set F} [MeasurableSpace (F × LInf B)] [BorelSpace (F × LInf B)] {b₀ : F}
    (hb₀ : b₀ ∈ interior B) {r : ℕ → ℝ} {κh : ℕ → Ω → ℝ} {bh : ℕ → Ω → F}
    (hO : ∀ η : ℝ, 0 < η → ∃ M : ℝ, ∀ᶠ n in atTop,
      P {ω | M < r n * ‖bh n ω - b₀‖} ≤ ENNReal.ofReal η)
    (hrinf : Tendsto r atTop atTop)
    (hκ : ∀ C : ℝ, Tendsto (fun n => P {ω | κh n ω ≤ C}) atTop (𝓝 0))
    (hκr : ∀ τ : ℝ, 0 < τ → Tendsto (fun n => P {ω | τ * r n < κh n ω}) atTop (𝓝 0))
    {W : ℕ → Type*} [∀ n, MeasurableSpace (W n)] {ξ : ∀ n, Measure (W n)}
    [∀ n, IsProbabilityMeasure (ξ n)] {Gs : ∀ n, Ω → W n → F × LInf B}
    {L : Measure (F × LInf B)} [IsProbabilityMeasure L]
    (hGm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (Gs n ω) (ξ n))
    (hφm : ∀ᶠ n in atTop, ∀ ω, AEMeasurable (fun w => intervalRegDerivEst (fun i => zf (X i ω))
      (fun i => ylf (X i ω)) (fun i => yuf (X i ω)) B n (κh n ω) (r n) (bh n ω) (Gs n ω w))
      (ξ n))
    (hcpt : ∀ η : ℝ, 0 < η → ∃ K, IsCompact K ∧
      K ⊆ ((⊤ : Submodule ℝ F).prod (evalContSubmodule (linfEval ℝ B) B b₀) :
        Set (F × LInf B)) ∧ L Kᶜ ≤ ENNReal.ofReal η)
    (hboot : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ε < dBL ((ξ n).map (Gs n ω)) L}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε < dBL ((ξ n).map fun w =>
      intervalRegDerivEst (fun i => zf (X i ω)) (fun i => ylf (X i ω)) (fun i => yuf (X i ω))
        B n (κh n ω) (r n) (bh n ω) (Gs n ω w))
      (L.map (intervalRegFullDeriv P (fun ω => zf (X 0 ω)) (fun ω => ylf (X 0 ω))
        (fun ω => yuf (X 0 ω)) B b₀))}) atTop (𝓝 0) :=
  tendsto_measure_dBL_derivBootstrap_weights (μ := fun _ : ℕ => P)
    (continuous_intervalRegFullDeriv (hzf.comp (hX 0)).aestronglyMeasurable
      (hylf.comp (hX 0)).aestronglyMeasurable (hyuf.comp (hX 0)).aestronglyMeasurable hw B b₀)
    hGm hφm hcpt hboot
    (derivEstConsistent_intervalRegDerivEst_of_random hzf hylf hyuf hX hind hid hw hb₀ hO hrinf
      hκ hκr)

/-- **Non-vacuity of `derivEstConsistent_intervalRegDerivEst_of_random`**: the kink design of
`derivEstConsistent_intervalRegDerivEst_example` (`F = ℝ`, `Z = 1`, `Y_l = 0`, `Y_u = 1`,
`b₀ = 0`, `B = [−1, 1]`, `b̂_n = x/(n + 1)²` with `x ∼ N(0, 1)`, `r_n = (n + 1)²`), with the
random threshold `κ̂_n(x) = (n + 1)(1 + 1/(1 + x²))`, which lies in `[n + 1, 2(n + 1)]`. -/
theorem derivEstConsistent_intervalRegDerivEst_of_random_example :
    DerivEstConsistent (fun _ : ℕ => gaussianReal 0 1)
      (fun n x h => intervalRegDerivEst (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
        (Icc (-1 : ℝ) 1) n (((n : ℝ) + 1) * (1 + 1 / (1 + x ^ 2))) (((n : ℝ) + 1) ^ 2)
        (x / ((n : ℝ) + 1) ^ 2) h)
      (intervalRegFullDeriv (gaussianReal 0 1) (fun _ : ℝ => (1 : ℝ)) (fun _ => 0)
        (fun _ => 1) (Icc (-1 : ℝ) 1) 0)
      ((⊤ : Submodule ℝ ℝ).prod (evalContSubmodule (linfEval ℝ (Icc (-1 : ℝ) 1))
        (Icc (-1 : ℝ) 1) 0) : Set (ℝ × LInf (Icc (-1 : ℝ) 1))) := by
  have hb : ∀ (n : ℕ) (x : ℝ), (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * (1 + 1 / (1 + x ^ 2)) ∧
      ((n : ℝ) + 1) * (1 + 1 / (1 + x ^ 2)) ≤ 2 * ((n : ℝ) + 1) := by
    intro n x
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h0 : 0 ≤ 1 / (1 + x ^ 2) := by positivity
    have h1 : 1 / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    constructor <;> nlinarith
  have hinf : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h := derivEstConsistent_intervalRegDerivEst_of_random (P := gaussianReal 0 1)
    (zf := fun _ : Unit => (1 : ℝ)) (ylf := fun _ => 0) (yuf := fun _ => 1)
    (X := fun _ (_ : ℝ) => ()) measurable_const measurable_const measurable_const
    (fun _ => measurable_const) (fun _ _ _ => indepFun_const_left () _)
    (fun _ => IdentDistrib.refl aemeasurable_const) (integrable_const _)
    (B := Icc (-1 : ℝ) 1) (b₀ := 0) (by rw [interior_Icc]; constructor <;> norm_num)
    (r := fun n : ℕ => ((n : ℝ) + 1) ^ 2)
    (κh := fun n x => ((n : ℝ) + 1) * (1 + 1 / (1 + x ^ 2)))
    (bh := fun n x => x / ((n : ℝ) + 1) ^ 2) (fun η hη => ?_)
    (tendsto_pow_atTop two_ne_zero |>.comp hinf) (fun C => ?_) (fun τ hτ => ?_)
  · exact h
  · obtain ⟨K, hK, hLK⟩ := exists_isCompact_measure_compl_le_ofReal (gaussianReal 0 1) η hη
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨M, Eventually.of_forall fun n => (measure_mono fun x hx => ?_).trans hLK⟩
    intro hxK
    have hx : M < ((n : ℝ) + 1) ^ 2 * ‖x / ((n : ℝ) + 1) ^ 2 - 0‖ := hx
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [sub_zero, norm_div, Real.norm_of_nonneg hpos.le, mul_div_cancel₀ _ hpos.ne'] at hx
    exact absurd (hM x hxK) (not_le.2 hx)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinf.eventually_gt_atTop C] with n hn
    symm
    refine Eq.trans (congrArg (fun s => gaussianReal 0 1 s) ?_) (measure_empty (μ := gaussianReal 0 1))
    exact eq_empty_of_forall_notMem fun x hx => by simp only [Set.mem_ofPred_eq] at hx; linarith [(hb n x).1]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinf.eventually_gt_atTop (2 / τ)] with n hn
    symm
    refine Eq.trans (congrArg (fun s => gaussianReal 0 1 s) ?_) (measure_empty (μ := gaussianReal 0 1))
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : 2 < τ * ((n : ℝ) + 1) := by rwa [div_lt_iff₀ hτ, mul_comm] at hn
    have := (hb n x).2
    nlinarith

end EmpiricalProcess
