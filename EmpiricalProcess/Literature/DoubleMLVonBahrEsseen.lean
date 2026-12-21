/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.DoubleMLRates
import EmpiricalProcess.VC.MaureyLp

/-!
# The von Bahr–Esseen inequality and the rate of the weak law in Theorem 3.2

V. Chernozhukov, D. Chetverikov, M. Demirer, E. Duflo, C. Hansen, W. Newey and J. Robins,
*Double/debiased machine learning for treatment and structural parameters*, Econometrics
Journal 21 (2018), C1–C68.

The proof of Theorem 3.2 (p. C58, step (A.25)) bounds the deviation of a sample mean with only
`q/2 ∈ (1, 2)` moments by the von Bahr–Esseen inequality: for independent mean-zero
`X₁, …, Xₙ` and `1 ≤ p ≤ 2`, `E|∑ᵢ Xᵢ|^p ≤ (2 − n⁻¹) ∑ᵢ E|Xᵢ|^p`, as quoted in the paper from
DasGupta (2008, p. 650). This file proves the inequality with a different,
explicit constant and derives the rate `O_P(n^{1/p − 1})` of the weak law used in (A.25).

## Main statements

* `integral_abs_sum_rpow_le`: **the von Bahr–Esseen inequality** (constant form): for
  independent, mean-zero `Xᵢ ∈ L^p`, `1 ≤ p ≤ 2`,
  `E|∑_{i ∈ s} Xᵢ|^p ≤ C_p ∑_{i ∈ s} E|Xᵢ|^p` with `C_p = p² + K_p` (`vonBahrEsseenConst`).
* `isBigOInProbability_mean_sub_integral_of_rpow`: **the step (A.25)** (p. C58): for an i.i.d.
  sample from `Pₙ` and `fₙ` with `Pₙ |fₙ − Pₙ fₙ|^p ≤ B`, `1 ≤ p ≤ 2`,
  `n⁻¹ ∑ᵢ fₙ(Wᵢ) − Pₙ fₙ = O_P(n^{1/p − 1})`. With `p = q/2` this is the paper's
  `I_{kjl,2} = O_P(N^{2/q − 1})`.
* Non-vacuity: `integral_abs_sum_rpow_le_signLaw` (Rademacher signs).

## Deviations from the paper

* The constant is `C_p = p² + K_p`, `K_p = (2p + 1)^p + p (2p)^{p−1}` (the library's constant
  of the second-order bound `abs_add_rpow_le_of_le_two`), not the sharp `2 − n⁻¹`; the proof is
  the elementary one by induction on the number of summands, using
  `|t + b|^p ≤ |t|^p + p |t|^{p−2} t b + C_p |b|^p` and the vanishing of the cross term by
  independence and centring. Only the order `n^{1/p − 1}` matters for (A.25).
* (A.25) is stated with the centred moment `Pₙ |fₙ − Pₙ fₙ|^p`; the paper's bound on the
  uncentred moment `Pₙ |ψ_j ψ_l|^{q/2} ≤ c₁^q` implies a uniform bound on it; this step is
  formalized in `isBigOInProbability_foldMean_score_mul_sub`
  (`EmpiricalProcess.Literature.DoubleMLVectorRates`), with the bound
  `4 (1 + c₁^q + (1 + c₁^q)^{q/2})` for any exponent `1 ≤ p ≤ min(q/2, 2)`.

## Related files

The full rate `σ̂² = σ² + O_P(ϱ_N)` of Theorem 3.2 (including the bound (A.26)–(A.27) on
`I_{kjl,1}` and the case `q ≥ 4`) is in `EmpiricalProcess.Literature.DoubleMLVectorRates`.
-/

namespace EmpiricalProcess.DoubleML

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- The constant `C_p = p² + K_p` of the von Bahr–Esseen inequality as proved here. -/
noncomputable def vonBahrEsseenConst (p : ℝ) : ℝ := p ^ 2 + rpowIncrConst p

theorem one_le_vonBahrEsseenConst {p : ℝ} (hp : 1 ≤ p) : 1 ≤ vonBahrEsseenConst p := by
  unfold vonBahrEsseenConst
  have := one_le_rpowIncrConst hp
  nlinarith [sq_nonneg p]

/-- `||t|^{p−2} t| ≤ 1 + |t|^p` for `p ≥ 1`. -/
theorem abs_abs_rpow_sub_two_mul_le {p : ℝ} (hp : 1 ≤ p) (t : ℝ) :
    |(|t| ^ (p - 2) * t)| ≤ 1 + |t| ^ p := by
  have h0 : 0 ≤ |t| ^ p := Real.rpow_nonneg (abs_nonneg t) p
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, abs_zero]; positivity
  have ht0 : 0 < |t| := abs_pos.2 ht
  have heq : |(|t| ^ (p - 2) * t)| = |t| ^ (p - 1) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht0, Real.rpow_one]
  rw [heq]
  rcases le_total |t| 1 with h1 | h1
  · have : |t| ^ (p - 1) ≤ 1 := Real.rpow_le_one (abs_nonneg t) h1 (by linarith)
    linarith
  · have : |t| ^ (p - 1) ≤ |t| ^ p := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    linarith

section VonBahrEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- A function in `L^p`, `p > 0`, has integrable `|f|^p`. -/
theorem integrable_abs_rpow_of_memLp {f : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun ω => |f ω| ^ p) μ := by
  have h := hf.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  simpa only [Real.norm_eq_abs] using h

/-- **The von Bahr–Esseen inequality** (as quoted from DasGupta 2008, p. 650, with constant
`2 − n⁻¹`, in the proof of Theorem 3.2, p. C58), here with the constant
`C_p = p² + K_p`: if `(Xᵢ)` are independent, mean-zero and in `L^p` with `1 ≤ p ≤ 2`, then
for every finite set `s`, `E|∑_{i ∈ s} Xᵢ|^p ≤ C_p ∑_{i ∈ s} E|Xᵢ|^p`. The paper's constant
is `2 − n⁻¹`; any constant independent of `n` suffices for (A.25). -/
theorem integral_abs_sum_rpow_le {ι : Type*} {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hmem : ∀ i, MemLp (X i) (ENNReal.ofReal p) μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (s : Finset ι) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ p ∂μ ≤ vonBahrEsseenConst p * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ := by
  classical
  have hp0 : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, X i ω with hSdef
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hX i
    have hSmem : MemLp S (ENNReal.ofReal p) μ := memLp_finsetSum s fun i _ => hmem i
    have hSint : Integrable (fun ω => |S ω| ^ p) μ := integrable_abs_rpow_of_memLp hp0 hSmem
    have hXint : Integrable (fun ω => |X a ω| ^ p) μ := integrable_abs_rpow_of_memLp hp0 (hmem a)
    have hind' : IndepFun S (X a) μ := by
      have h := hind.indepFun_finsetSum_of_notMem hX ha
      have he : (∑ j ∈ s, X j) = S := by funext ω; simp [hSdef, Finset.sum_apply]
      rwa [he] at h
    set g : Ω → ℝ := fun ω => |S ω| ^ (p - 2) * S ω with hgdef
    have hgm : Measurable g := ((continuous_abs.measurable.comp hSm).pow_const _).mul hSm
    have hgint : Integrable g μ :=
      Integrable.mono' ((integrable_const 1).add hSint) hgm.aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_abs_rpow_sub_two_mul_le hp (S ω))
    have hindg : IndepFun g (X a) μ :=
      hind'.comp (φ := fun t : ℝ => |t| ^ (p - 2) * t) (ψ := id)
        ((continuous_abs.measurable.pow_const (p - 2)).mul measurable_id) measurable_id
    have hXa : Integrable (X a) μ := (hmem a).integrable (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
    have hgX : Integrable (fun ω => g ω * X a ω) μ := hindg.integrable_mul hgint hXa
    have hcross : ∫ ω, g ω * X a ω ∂μ = 0 := by
      rw [hindg.integral_fun_mul_eq_mul_integral hgm.aestronglyMeasurable
        (hX a).aestronglyMeasurable, hmean a, mul_zero]
    have hpt : ∀ ω, |∑ i ∈ insert a s, X i ω| ^ p ≤
        |S ω| ^ p + p * (g ω * X a ω) + vonBahrEsseenConst p * |X a ω| ^ p := by
      intro ω
      rw [Finset.sum_insert ha, add_comm (X a ω)]
      have h := abs_add_rpow_le_of_le_two hp hp2 (S ω) (X a ω)
      simp only [hgdef, vonBahrEsseenConst]
      linarith [h, show p * (|S ω| ^ (p - 2) * S ω) * X a ω =
        p * (|S ω| ^ (p - 2) * S ω * X a ω) by ring]
    have hLint : Integrable (fun ω => |∑ i ∈ insert a s, X i ω| ^ p) μ :=
      integrable_abs_rpow_of_memLp hp0 (memLp_finsetSum _ fun i _ => hmem i)
    have hRint : Integrable (fun ω => |S ω| ^ p + p * (g ω * X a ω) +
        vonBahrEsseenConst p * |X a ω| ^ p) μ :=
      (hSint.add (hgX.const_mul p)).add (hXint.const_mul _)
    calc ∫ ω, |∑ i ∈ insert a s, X i ω| ^ p ∂μ
        ≤ ∫ ω, (|S ω| ^ p + p * (g ω * X a ω) + vonBahrEsseenConst p * |X a ω| ^ p) ∂μ :=
          integral_mono hLint hRint hpt
      _ = ∫ ω, |S ω| ^ p ∂μ + p * ∫ ω, g ω * X a ω ∂μ +
            vonBahrEsseenConst p * ∫ ω, |X a ω| ^ p ∂μ := by
          have h1 : Integrable (fun ω => |S ω| ^ p + p * (g ω * X a ω)) μ :=
            hSint.add (hgX.const_mul p)
          have h2 : Integrable (fun ω => vonBahrEsseenConst p * |X a ω| ^ p) μ :=
            hXint.const_mul _
          have h3 : Integrable (fun ω => p * (g ω * X a ω)) μ := hgX.const_mul p
          rw [integral_add h1 h2, integral_add hSint h3, integral_const_mul, integral_const_mul]
      _ ≤ vonBahrEsseenConst p * ∑ i ∈ s, ∫ ω, |X i ω| ^ p ∂μ +
            vonBahrEsseenConst p * ∫ ω, |X a ω| ^ p ∂μ := by
          rw [hcross, mul_zero, add_zero]
          exact add_le_add ih le_rfl
      _ = vonBahrEsseenConst p * ∑ i ∈ insert a s, ∫ ω, |X i ω| ^ p ∂μ := by
          rw [Finset.sum_insert ha]; ring

end VonBahrEsseen

/-! ### The rate of the weak law, step (A.25) -/

section WeakLawRate

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The `p`-th moment of a centred sample mean under the product law:
`Pⁿ |n⁻¹ ∑ᵢ f(yᵢ) − P f|^p ≤ C_p n^{1−p} P |f − P f|^p` for `1 ≤ p ≤ 2`, `n ≥ 1`. -/
theorem integral_abs_mean_sub_rpow_le (P : Measure 𝒳) [IsProbabilityMeasure P] {f : 𝒳 → ℝ}
    (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hmem : MemLp f (ENNReal.ofReal p) P) {n : ℕ} (hn : n ≠ 0) :
    ∫ y, |(n : ℝ)⁻¹ * ∑ i, f (y i) - ∫ x, f x ∂P| ^ p ∂(Measure.pi fun _ : Fin n => P) ≤
      vonBahrEsseenConst p * (n : ℝ) ^ (1 - p) * ∫ x, |f x - ∫ x, f x ∂P| ^ p ∂P := by
  set c := ∫ x, f x ∂P with hc
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  have hp0 : 0 < p := by linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  set Y : Fin n → (Fin n → 𝒳) → ℝ := fun i y => f (y i) - c with hY
  have hYm : ∀ i, Measurable (Y i) := fun i => (hf.comp (measurable_pi_apply i)).sub_const c
  have hind : iIndepFun Y Pn :=
    iIndepFun_pi (X := fun (_ : Fin n) (x : 𝒳) => f x - c) fun _ => (hf.sub_const c).aemeasurable
  have hmp := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => P) i
  have hfc : MemLp (fun x => f x - c) (ENNReal.ofReal p) P := hmem.sub (memLp_const c)
  have hYmem : ∀ i, MemLp (Y i) (ENNReal.ofReal p) Pn := fun i =>
    hfc.comp_measurePreserving (hmp i)
  have hcomp : ∀ i (g : 𝒳 → ℝ), AEStronglyMeasurable g P →
      ∫ y, g (y i) ∂Pn = ∫ x, g x ∂P := fun i g hg => by
    rw [← (hmp i).map_eq] at hg
    rw [← integral_map (measurable_pi_apply i).aemeasurable hg, (hmp i).map_eq]
  have hYmean : ∀ i, ∫ y, Y i y ∂Pn = 0 := fun i => by
    rw [hcomp i (fun x => f x - c) (hf.sub_const c).aestronglyMeasurable,
      integral_sub (hmem.integrable (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)) (integrable_const c)]
    simp [hc]
  have hYmom : ∀ i, ∫ y, |Y i y| ^ p ∂Pn = ∫ x, |f x - c| ^ p ∂P := fun i =>
    hcomp i (fun x => |f x - c| ^ p)
      ((continuous_abs.measurable.comp (hf.sub_const c)).pow_const p).aestronglyMeasurable
  have hvbe := integral_abs_sum_rpow_le hYm hind hp hp2 hYmem hYmean Finset.univ
  simp only [hYmom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvbe
  have heq : ∀ y : Fin n → 𝒳, |(n : ℝ)⁻¹ * ∑ i, f (y i) - c| ^ p =
      (n : ℝ) ^ (-p) * |∑ i, Y i y| ^ p := fun y => by
    have : (n : ℝ)⁻¹ * ∑ i, f (y i) - c = (n : ℝ)⁻¹ * ∑ i, Y i y := by
      simp only [hY, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv,
      abs_of_pos hn', Real.inv_rpow hn'.le, Real.rpow_neg hn'.le]
  simp_rw [heq]
  rw [integral_const_mul]
  have hnp : (n : ℝ) ^ (-p) * (n : ℝ) = (n : ℝ) ^ (1 - p) := by
    rw [show (1 - p) = 1 + -p by ring, Real.rpow_add hn', Real.rpow_one, mul_comm]
  calc (n : ℝ) ^ (-p) * ∫ y, |∑ i, Y i y| ^ p ∂Pn
      ≤ (n : ℝ) ^ (-p) * (vonBahrEsseenConst p * ((n : ℝ) * ∫ x, |f x - c| ^ p ∂P)) :=
        mul_le_mul_of_nonneg_left hvbe (Real.rpow_nonneg hn'.le _)
    _ = vonBahrEsseenConst p * ((n : ℝ) ^ (-p) * (n : ℝ)) * ∫ x, |f x - c| ^ p ∂P := by ring
    _ = _ := by rw [hnp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The rate of the weak law, step (A.25)** (proof of Theorem 3.2, p. C58), along a sequence
of laws: if the sample `Sₙ` has law `(Pₙ)ⁿ`, `fₙ ∈ L^p(Pₙ)` with `1 ≤ p ≤ 2` and
`Pₙ |fₙ − Pₙ fₙ|^p ≤ B`, then `n⁻¹ ∑ᵢ fₙ(Sₙᵢ) − Pₙ fₙ = O_P(n^{1/p − 1})`. The paper applies
this with `p = q/2 ∈ (1, 2)` and `fₙ = ψ_j ψ_l(·; θ₀, η₀)`, giving `I_{kjl,2} = O_P(N^{2/q−1})`;
the proof is the von Bahr–Esseen inequality (`integral_abs_sum_rpow_le`) and Markov's
inequality. -/
theorem isBigOInProbability_mean_sub_integral_of_rpow (P : ℕ → Measure 𝒳)
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω → Fin n → 𝒳}
    (hS : ∀ n, Measurable (S n)) (hlaw : ∀ n, μ.map (S n) = Measure.pi fun _ => P n)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ n, Measurable (f n)) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hmem : ∀ n, MemLp (f n) (ENNReal.ofReal p) (P n)) {B : ℝ}
    (hB : ∀ n, ∫ x, |f n x - ∫ y, f n y ∂(P n)| ^ p ∂(P n) ≤ B) :
    IsBigOInProbability μ (fun n ω => (n : ℝ)⁻¹ * ∑ i, f n (S n ω i) - ∫ x, f n x ∂(P n))
      (fun n => (n : ℝ) ^ (1 / p - 1)) := by
  have hp0 : 0 < p := by linarith
  set C := vonBahrEsseenConst p with hC
  have hC1 : 1 ≤ C := one_le_vonBahrEsseenConst hp
  intro δ hδ
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (C * (|B| + 1) / M ^ p)) atTop (𝓝 0) := by
    have : Tendsto (fun M : ℝ => C * (|B| + 1) / M ^ p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp0)
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨M, hM, hMpos⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim δ hδ).and (eventually_gt_atTop 0)).exists
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  set m : (Fin n → 𝒳) → ℝ := fun y => (n : ℝ)⁻¹ * ∑ i, f n (y i) - ∫ x, f n x ∂(P n) with hm
  have hmm : Measurable m :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      (hf n).comp (measurable_pi_apply i))).sub_const _
  set r := (n : ℝ) ^ (1 / p - 1) with hr
  have hrpos : 0 < r := Real.rpow_pos_of_pos hn' _
  have hε : 0 < (M * r) ^ p := Real.rpow_pos_of_pos (mul_pos hMpos hrpos) p
  set Pn := Measure.pi fun _ : Fin n => P n with hPn
  have hint : Integrable (fun y => |m y| ^ p) Pn := by
    refine integrable_abs_rpow_of_memLp hp0 ?_
    have hmp := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => P n) i
    refine ((memLp_finsetSum Finset.univ fun i _ =>
      (hmem n).comp_measurePreserving (hmp i)).const_mul _).sub (memLp_const _)
  have hmom := integral_abs_mean_sub_rpow_le (P n) (hf n) hp hp2 (hmem n) hn
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := Pn)
    (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (m y)) p) hint ((M * r) ^ p)
  -- `(M r)^p = M^p n^{1 − p}`
  have hMr : (M * r) ^ p = M ^ p * (n : ℝ) ^ (1 - p) := by
    rw [Real.mul_rpow hMpos.le hrpos.le, hr, ← Real.rpow_mul hn'.le]
    congr 2
    field_simp
  set q := Pn.real {y | (M * r) ^ p ≤ |m y| ^ p} with hq
  have hprob : q ≤ C * (|B| + 1) / M ^ p := by
    have hMp : 0 < M ^ p := Real.rpow_pos_of_pos hMpos p
    have hnp : 0 < (n : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos hn' _
    rw [le_div_iff₀ hMp]
    have h1 : (M * r) ^ p * q ≤ C * (n : ℝ) ^ (1 - p) * (|B| + 1) :=
      hmarkov.trans (hmom.trans (mul_le_mul_of_nonneg_left
        ((hB n).trans (by linarith [le_abs_self B])) (by positivity)))
    rw [hMr] at h1
    have h2 : M ^ p * (n : ℝ) ^ (1 - p) * q = (n : ℝ) ^ (1 - p) * (q * M ^ p) := by ring
    have h3 : C * (n : ℝ) ^ (1 - p) * (|B| + 1) = (n : ℝ) ^ (1 - p) * (C * (|B| + 1)) := by
      ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_left h1 hnp
  calc μ {ω | M * r < |m (S n ω)|}
      ≤ (μ.map (S n)) {y | M * r < |m y|} :=
        Measure.le_map_apply (hS n).aemeasurable {y | M * r < |m y|}
    _ = Pn {y | M * r < |m y|} := by rw [hlaw n]
    _ ≤ Pn {y | (M * r) ^ p ≤ |m y| ^ p} := by
        refine measure_mono fun y hy => ?_
        simp only [Set.mem_ofPred_eq] at hy ⊢
        exact Real.rpow_le_rpow (mul_pos hMpos hrpos).le hy.le hp0.le
    _ = ENNReal.ofReal q := by
        rw [hq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (C * (|B| + 1) / M ^ p) := ENNReal.ofReal_le_ofReal hprob
    _ ≤ δ := hM

end WeakLawRate

/-! ### Non-vacuity -/

section Example

/-- The clipping `x ↦ max (−1) (min 1 x)`, the identity on the support of `signLaw`. -/
noncomputable def clipOne (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem abs_clipOne_le (x : ℝ) : |clipOne x| ≤ 1 := by
  unfold clipOne
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem measurable_clipOne : Measurable clipOne :=
  measurable_const.max (measurable_const.min measurable_id)

/-- **Non-vacuity of the von Bahr–Esseen inequality**: for `n` independent symmetric signs
(the coordinates of the product of two-point laws `(δ₁ + δ₋₁)/2`, clipped to `[−1, 1]` so that
the bound holds everywhere) and `p = 3/2`, `E|∑ᵢ εᵢ|^{3/2} ≤ C_{3/2} n`. (Remark: for an
i.i.d. sample from the same law the hypotheses of
`isBigOInProbability_mean_sub_integral_of_rpow` hold with `fₙ = clipOne`, `p = 3/2`, `B = 1`,
giving a sample mean `O_P(n^{-1/3})`; that instance is not stated separately.) -/
theorem integral_abs_sum_rpow_le_signLaw (n : ℕ) :
    ∫ y, |∑ i, clipOne (y i)| ^ (3 / 2 : ℝ) ∂(Measure.pi fun _ : Fin n => signLaw) ≤
      vonBahrEsseenConst (3 / 2) * n := by
  have hm := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => signLaw) i
  have hcomp : ∀ i (g : ℝ → ℝ), Measurable g →
      ∫ y, g (y i) ∂(Measure.pi fun _ : Fin n => signLaw) = ∫ x, g x ∂signLaw :=
    fun i g hg => by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable,
        (hm i).map_eq]
  have hmem0 : MemLp clipOne (ENNReal.ofReal (3 / 2)) signLaw :=
    MemLp.of_bound measurable_clipOne.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_clipOne_le x)
  have h := integral_abs_sum_rpow_le (μ := Measure.pi fun _ : Fin n => signLaw)
    (X := fun i y => clipOne (y i)) (fun i => measurable_clipOne.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun (_ : Fin n) => clipOne) fun _ => measurable_clipOne.aemeasurable)
    (by norm_num) (by norm_num) (fun i => hmem0.comp_measurePreserving (hm i))
    (fun i => by
      rw [hcomp i clipOne measurable_clipOne, integral_signLaw]
      norm_num [clipOne])
    Finset.univ
  have hmom : ∀ i : Fin n, ∫ y, |clipOne (y i)| ^ (3 / 2 : ℝ)
      ∂(Measure.pi fun _ : Fin n => signLaw) = 1 := fun i => by
    rw [hcomp i (fun x => |clipOne x| ^ (3 / 2 : ℝ))
        ((continuous_abs.measurable.comp measurable_clipOne).pow_const _),
      integral_signLaw]
    norm_num [clipOne]
  simpa [hmom] using h

end Example

end EmpiricalProcess.DoubleML
