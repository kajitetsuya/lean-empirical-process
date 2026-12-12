/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Weak.MomentConvergence
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Moments of weakly convergent Gaussian nets

van der Vaart and Wellner (2023), Example 1.11.5, p. 68: if `Xα ⇝ X` in `ℝ^k` and every `Xα`
has a multivariate Gaussian distribution, then `E ‖Xα‖^p → E ‖X‖^p` for every `p > 0` and every
norm on `ℝ^k`. The book's reason: a Gaussian net converges weakly only if the nets of means and
covariances converge, so `limsup E* ‖Xα‖^p < ∞` for every `p > 0`, and Example 1.11.4 applies.

Here `ℝ^k` with an arbitrary norm is any finite-dimensional real normed space `E`, and "has a
multivariate Gaussian distribution" is Mathlib's `IsGaussian` for the law of `Xα`. The proof
uses only the boundedness half of the book's reason, in a quantitative form: weak convergence
makes `P(‖Xα‖ < R) > 1/2` eventually for some `R`; for a real Gaussian law `N(m, v)` with
`P(|Y| ≤ R) > 1/2` one has `|m| ≤ R` (symmetry about `m`) and `√v ≤ 2R` (the density is at most
`1/√(2πv)`), hence `E |Y|^p ≤ R^p E (2|Z| + 1)^p` with `Z` standard normal. Applied to the
coordinate functionals of a basis this bounds `E ‖Xα‖^(q+1)` eventually, and Theorem 1.11.3 (i)
with `unifIntegrable_of_abs_le_rpow` (as in Example 1.11.4) gives the convergence. The means and
covariances themselves are not shown to converge.

## Main declarations

* `abs_mean_le_of_gaussianReal`, `sqrt_var_le_of_gaussianReal`: location and scale bounds for a
  real Gaussian law that puts mass more than `1/2` on `[-R, R]`.
* `lintegral_rpow_gaussianReal_le`: the resulting moment bound.
* `tendsto_lintegral_norm_rpow_of_isGaussian`: Example 1.11.5.
-/

namespace EmpiricalProcess

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

section RealGaussian

private theorem gaussianReal_Iio_eq_Ioi (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v (Iio m) = gaussianReal m v (Ioi m) := by
  have h := gaussianReal_map_const_sub (μ := m) (v := v) (2 * m)
  rw [show 2 * m - m = m by ring] at h
  conv_lhs => rw [← h]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext x
  simp only [mem_preimage, mem_Iio, mem_Ioi]
  constructor <;> intro hx <;> linarith

private theorem two_mul_gaussianReal_Iio_le (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v (Iio m) * 2 ≤ 1 := by
  have hd : Disjoint (Iio m) (Ioi m) := Set.disjoint_left.2 fun x hx hx' =>
    lt_asymm (mem_Iio.1 hx) (mem_Ioi.1 hx')
  have h := measure_union hd measurableSet_Ioi (μ := gaussianReal m v)
  rw [← gaussianReal_Iio_eq_Ioi] at h
  calc gaussianReal m v (Iio m) * 2 = gaussianReal m v (Iio m ∪ Ioi m) := by rw [h, mul_two]
    _ ≤ 1 := prob_le_one

/-- **Location bound for a real Gaussian law**: if `N(m, v)` puts mass more than `1/2` on
`[-R, R]`, then `|m| ≤ R`, since `N(m, v)` gives mass at most `1/2` to each side of `m`. -/
theorem abs_mean_le_of_gaussianReal {m R : ℝ} {v : ℝ≥0}
    (h : 1 / 2 < gaussianReal m v (Icc (-R) R)) : |m| ≤ R := by
  rw [ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)] at h
  by_contra hm
  rw [not_le, lt_abs] at hm
  rcases hm with hm | hm
  · have hsub : Icc (-R) R ⊆ Iio m := fun x hx => lt_of_le_of_lt hx.2 hm
    have := (mul_le_mul_of_nonneg_right (measure_mono (μ := gaussianReal m v) hsub) zero_le).trans
      (two_mul_gaussianReal_Iio_le m v)
    exact absurd h (not_lt.2 this)
  · have hsub : Icc (-R) R ⊆ Ioi m := fun x hx => by
      simp only [mem_Ioi]; linarith [hx.1]
    have := (mul_le_mul_of_nonneg_right (measure_mono (μ := gaussianReal m v) hsub) zero_le).trans
      ((gaussianReal_Iio_eq_Ioi m v) ▸ two_mul_gaussianReal_Iio_le m v)
    exact absurd h (not_lt.2 this)

/-- **Scale bound for a real Gaussian law**: if `N(m, v)` puts mass more than `1/2` on
`[-R, R]`, then `√v ≤ 2R`, since its density is at most `1/√(2πv)`. -/
theorem sqrt_var_le_of_gaussianReal {m R : ℝ} {v : ℝ≥0}
    (h : 1 / 2 < gaussianReal m v (Icc (-R) R)) : √(v : ℝ) ≤ 2 * R := by
  have hR : 0 ≤ R := by
    by_contra hR
    rw [Icc_eq_empty (by linarith), measure_empty] at h
    exact absurd h (not_lt.2 zero_le)
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [NNReal.coe_zero, Real.sqrt_zero]; linarith
  set c : ℝ := (√(2 * Real.pi * v))⁻¹ with hc
  have hpdf : ∀ x, gaussianPDF m v x ≤ ENNReal.ofReal c := fun x => by
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have : Real.exp (-(x - m) ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) (by positivity))
    have hc0 : 0 ≤ c := by positivity
    nlinarith
  have hle : gaussianReal m v (Icc (-R) R) ≤ ENNReal.ofReal (c * (2 * R)) := by
    rw [gaussianReal_apply m hv]
    calc ∫⁻ x in Icc (-R) R, gaussianPDF m v x
        ≤ ∫⁻ _ in Icc (-R) R, ENNReal.ofReal c := lintegral_mono fun x => hpdf x
      _ = ENNReal.ofReal c * ENNReal.ofReal (2 * R) := by
          rw [setLIntegral_const, Real.volume_Icc]
          ring_nf
      _ = ENNReal.ofReal (c * (2 * R)) := (ENNReal.ofReal_mul (by positivity)).symm
  have h2 : (1 : ℝ) / 2 < c * (2 * R) := by
    have := h.trans_le hle
    rw [← ENNReal.ofReal_toReal (a := 1 / 2) (by simp)] at this
    have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by simp)).1 this
    simpa using h'
  have hs : √(2 * Real.pi * v) = √(2 * Real.pi) * √(v : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hpi : 2 ≤ √(2 * Real.pi) :=
    calc (2 : ℝ) = √4 := h4.symm
      _ ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  have hvpos : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hspos : 0 < √(2 * Real.pi * v) := by rw [hs]; positivity
  have h3 : √(2 * Real.pi * v) < 4 * R := by
    have hcs : c * √(2 * Real.pi * v) = 1 := inv_mul_cancel₀ hspos.ne'
    nlinarith [mul_lt_mul_of_pos_right h2 hspos]
  rw [hs] at h3
  nlinarith

private theorem gaussianReal_eq_map (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => √(v : ℝ) * z + m) = gaussianReal m v := by
  have hcomp : (fun z => √(v : ℝ) * z + m) = (fun y => y + m) ∘ (fun z => √(v : ℝ) * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · ring
  · ext
    simp

/-- The constant `E (2|Z| + 1)^p` for a standard normal `Z`. -/
private noncomputable def gaussConst (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((2 * |z| + 1) ^ p) ∂gaussianReal 0 1

private theorem gaussConst_ne_top {p : ℝ} (hp : 0 < p) : gaussConst p ≠ ∞ := by
  have hm : MemLp (fun z : ℝ => 2 * |z| + 1) (ENNReal.ofReal p) (gaussianReal 0 1) := by
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    exact (h.norm.const_mul 2).add (memLp_const 1)
  have hi := hm.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  have hi' : Integrable (fun z : ℝ => (2 * |z| + 1) ^ p) (gaussianReal 0 1) := by
    refine hi.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  exact hi'.lintegral_lt_top.ne

/-- **Moment bound for a real Gaussian law**: if `N(m, v)` puts mass more than `1/2` on
`[-R, R]`, then `E |Y|^p ≤ R^p E (2|Z| + 1)^p` with `Z` standard normal. -/
theorem lintegral_rpow_gaussianReal_le {m R p : ℝ} {v : ℝ≥0} (hp : 0 < p)
    (h : 1 / 2 < gaussianReal m v (Icc (-R) R)) :
    ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂gaussianReal m v ≤
      ENNReal.ofReal (R ^ p) * ∫⁻ z, ENNReal.ofReal ((2 * |z| + 1) ^ p) ∂gaussianReal 0 1 := by
  have hm := abs_mean_le_of_gaussianReal h
  have hs := sqrt_var_le_of_gaussianReal h
  have hR : 0 ≤ R := (abs_nonneg m).trans hm
  rw [← gaussianReal_eq_map m v, lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR _),
    ← Real.mul_rpow hR (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le)
  calc |√(v : ℝ) * z + m| ≤ √(v : ℝ) * |z| + |m| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 2 * R * |z| + R := by gcongr
    _ = R * (2 * |z| + 1) := by ring

end RealGaussian

section Multivariate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinate functionals of the standard basis of a finite-dimensional space. -/
private noncomputable def coordL (j : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord j)

private theorem norm_le_sum_coordL (x : E) :
    ‖x‖ ≤ (∑ j, ‖Module.finBasis ℝ E j‖) * ∑ j, |coordL j x| := by
  set b := Module.finBasis ℝ E
  have hx : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
  calc ‖x‖ = ‖∑ j, b.repr x j • b j‖ := by rw [← hx]
    _ ≤ ∑ j, ‖b.repr x j • b j‖ := norm_sum_le _ _
    _ = ∑ j, |coordL j x| * ‖b j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        rfl
    _ ≤ ∑ j, |coordL j x| * ∑ k, ‖b k‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.single_le_sum (fun k _ => norm_nonneg (b k)) (Finset.mem_univ j)
    _ = (∑ k, ‖b k‖) * ∑ j, |coordL j x| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem norm_rpow_le_sum (x : E) {p : ℝ} (hp : 1 ≤ p) :
    ‖x‖ ^ p ≤ (∑ j, ‖Module.finBasis ℝ E j‖) ^ p *
      ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) ^ (p - 1) *
        ∑ j, |coordL j x| ^ p := by
  have hB : 0 ≤ ∑ j, ‖Module.finBasis ℝ E j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hS : 0 ≤ ∑ j, |coordL (E := E) j x| := Finset.sum_nonneg fun j _ => abs_nonneg _
  calc ‖x‖ ^ p ≤ ((∑ j, ‖Module.finBasis ℝ E j‖) * ∑ j, |coordL j x|) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_le_sum_coordL x) (by linarith)
    _ = (∑ j, ‖Module.finBasis ℝ E j‖) ^ p * (∑ j, |coordL j x|) ^ p := Real.mul_rpow hB hS
    _ ≤ (∑ j, ‖Module.finBasis ℝ E j‖) ^ p *
        (((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) ^ (p - 1) *
          ∑ j, |coordL j x| ^ p) := by
        gcongr
        exact Real.rpow_sum_le_const_mul_sum_rpow _ _ hp
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_radius (L : Measure E) [IsProbabilityMeasure L] :
    ∃ R : ℝ, L {x | R ≤ ‖x‖} < 1 / 2 := by
  have hF : ∀ n : ℕ, MeasurableSet {x : E | (n : ℝ) ≤ ‖x‖} := fun n =>
    measurableSet_le measurable_const measurable_norm
  have ht := tendsto_measure_iInter_atTop (μ := L) (fun n => (hF n).nullMeasurableSet)
    (fun n m hnm x hx => show (n : ℝ) ≤ ‖x‖ from le_trans (by exact_mod_cast hnm) hx)
    ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {x : E | (n : ℝ) ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt ‖x‖
  rw [hempty, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))).exists
  exact ⟨n, hn⟩

/-- **Example 1.11.5** (p. 68): if `Xα ⇝ L` in a finite-dimensional real normed space and every
`Xα` is measurable with a Gaussian law, then `E ‖Xα‖^q → ∫ ‖x‖^q dL(x)` for every `q > 0`
(`[0, ∞]`-valued). Every norm on `ℝ^k` is covered, since `E` carries an arbitrary norm. -/
theorem tendsto_lintegral_norm_rpow_of_isGaussian {X : ∀ i, Ω i → E} {L : Measure E}
    [IsProbabilityMeasure L] (hXm : ∀ i, Measurable (X i))
    (hG : ∀ i, IsGaussian ((μ i).map (X i))) (hX : WeakConv μ X l L) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ q) ∂μ i) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (‖x‖ ^ q) ∂L)) := by
  set p : ℝ := q + 1 with hpdef
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  -- eventual tightness
  obtain ⟨R0, hR0⟩ := exists_radius L
  have hF : IsClosed {x : E | R0 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hev : ∀ᶠ i in l, 1 / 2 < μ i {ω | ‖X i ω‖ < R0} := by
    filter_upwards [eventually_lt_of_limsup_lt ((hX.limsup_measure_le_of_isClosed hF).trans_lt
      hR0)] with i hi
    have hA : MeasurableSet {ω | ‖X i ω‖ < R0} :=
      measurableSet_lt (hXm i).norm measurable_const
    have hc : {ω | ‖X i ω‖ < R0}ᶜ = {ω | R0 ≤ ‖X i ω‖} := by
      ext ω; simp
    by_contra hle
    rw [not_lt] at hle
    have hsum := measure_add_measure_compl (μ := μ i) hA
    rw [hc, measure_univ] at hsum
    have := ENNReal.add_lt_add_of_le_of_lt (by simp) hle hi
    rw [hsum, ENNReal.add_halves] at this
    exact lt_irrefl _ this
  -- the moment bound
  set K1 : ℝ := (∑ j, ‖Module.finBasis ℝ E j‖) ^ p *
    ((Finset.univ : Finset (Fin (Module.finrank ℝ E))).card : ℝ) ^ (p - 1)
  have hK1 : 0 ≤ K1 := by positivity
  set Kg := ∫⁻ z, ENNReal.ofReal ((2 * |z| + 1) ^ p) ∂gaussianReal 0 1
  set C : ℝ≥0∞ := ∑ j, ENNReal.ofReal K1 * (ENNReal.ofReal ((‖coordL (E := E) j‖ * R0) ^ p) * Kg)
  have hC : C ≠ ∞ := by
    refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gaussConst_ne_top hp0))
  have hbound : ∀ᶠ i in l, ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ p) ∂μ i ≤ C := by
    filter_upwards [hev] with i hi
    have hmeas : ∀ j, Measurable fun ω => coordL (E := E) j (X i ω) := fun j =>
      (coordL j).continuous.measurable.comp (hXm i)
    have hmeas' : ∀ j, Measurable fun ω =>
        ENNReal.ofReal (|coordL (E := E) j (X i ω)| ^ p) := fun j =>
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hmeas j)).pow_const p)
    calc ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ p) ∂μ i
        ≤ ∫⁻ ω, ∑ j, ENNReal.ofReal K1 * ENNReal.ofReal (|coordL j (X i ω)| ^ p) ∂μ i := by
          refine lintegral_mono fun ω => ?_
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
            (fun j _ => Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul hK1]
          refine ENNReal.ofReal_le_ofReal ?_
          exact norm_rpow_le_sum (X i ω) hp1
      _ = ∑ j, ENNReal.ofReal K1 * ∫⁻ ω, ENNReal.ofReal (|coordL j (X i ω)| ^ p) ∂μ i := by
          rw [lintegral_finsetSum _ fun j _ => (hmeas' j).const_mul _]
          exact Finset.sum_congr rfl fun j _ => lintegral_const_mul _ (hmeas' j)
      _ ≤ C := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ zero_le
          set ν := (μ i).map fun ω => coordL (E := E) j (X i ω)
          have hν : ν = ((μ i).map (X i)).map (coordL j) := by
            rw [Measure.map_map (coordL j).continuous.measurable (hXm i)]
            rfl
          obtain ⟨m, v, hmv⟩ : ∃ m v, ν = gaussianReal m v :=
            ⟨_, _, hν.trans ((hG i).map_eq_gaussianReal (coordL j))⟩
          have hmass : 1 / 2 < gaussianReal m v
              (Icc (-(‖coordL (E := E) j‖ * R0)) (‖coordL (E := E) j‖ * R0)) := by
            rw [← hmv, Measure.map_apply (hmeas j) measurableSet_Icc]
            refine hi.trans_le (measure_mono fun ω hω => ?_)
            simp only [mem_ofPred_eq] at hω
            simp only [mem_preimage, mem_Icc]
            have h1 : |coordL (E := E) j (X i ω)| ≤ ‖coordL (E := E) j‖ * R0 := by
              rw [← Real.norm_eq_abs]
              exact ((coordL j).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hω.le (norm_nonneg _))
            exact abs_le.1 h1
          calc ∫⁻ ω, ENNReal.ofReal (|coordL j (X i ω)| ^ p) ∂μ i
              = ∫⁻ y, ENNReal.ofReal (|y| ^ p) ∂ν := by
                rw [lintegral_map (by fun_prop) (hmeas j)]
            _ ≤ _ := by rw [hmv]; exact lintegral_rpow_gaussianReal_le hp0 hmass
  -- uniform integrability and conclusion
  have hmo : ∀ i (r : ℝ), outerLIntegral (μ i) (fun ω => ENNReal.ofReal (‖X i ω‖ ^ r)) =
      ∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ r) ∂μ i := fun i r =>
    outerLIntegral_of_measurable (ENNReal.measurable_ofReal.comp ((hXm i).norm.pow_const r))
  have hlim : limsup (fun i => outerLIntegral (μ i) fun ω =>
      ENNReal.ofReal (|‖X i ω‖| ^ p)) l ≠ ∞ := by
    simp only [abs_norm, hmo]
    exact ne_top_of_le_ne_top hC (limsup_le_of_le (by isBoundedDefault) hbound)
  have hUI := unifIntegrable_of_abs_le_rpow (Y := fun i ω => ‖X i ω‖ ^ q)
    (V := fun i ω => ‖X i ω‖) hq (by linarith)
    (fun i ω => by rw [abs_norm, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]) hlim
  have hXm' : WeakConv μ X l (L.map id) := by rwa [Measure.map_id]
  have h := tendsto_outerLIntegral_of_unifIntegrable (f := fun x : E => ‖x‖ ^ q) (D0 := univ)
    (fun x => Real.rpow_nonneg (norm_nonneg x) q)
    (fun x _ => (continuous_norm.rpow_const fun _ => Or.inr hq.le).continuousAt)
    measurable_id (fun _ => mem_univ _) hXm' hUI
  simpa only [hmo, id] using h

end Multivariate

end EmpiricalProcess
