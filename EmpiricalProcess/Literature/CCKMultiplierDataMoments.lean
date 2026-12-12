/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Literature.CCKMinimalShiftCoupling
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Proper data-side second moments for the CCK multiplier process

The actual Gaussian multiplier vector is independent of the original data.
Proper product integrability and finite Minkowski control the centered
process uniformly over the whole class, as used for CCK (2016),
Theorem 2.2, p. 3637. No real-integral value substitutes for integrability.
-/

namespace EmpiricalProcess.CCKMultiplierDataMoments

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology CCKModuli CCKBootstrap
  CCKMultiplierCoupling GaussianComparison CCKJointApproximation CCKMinimalShiftCover
  SupremumGaussianApprox
open scoped ENNReal NNReal unitInterval

private theorem integral_sq_le_of_norm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 P) {b : ℝ} (hb : 0 ≤ b)
    (hNorm : eLpNorm X 2 P ≤ ENNReal.ofReal b) : (∫ ω, X ω ^ 2 ∂P) ≤ b ^ 2 := by
  rw [eLpNorm_two_eq_ofReal_sqrt hX] at hNorm
  have hRoot : √(∫ ω, X ω ^ 2 ∂P) ≤ b :=
    (ENNReal.ofReal_le_ofReal_iff hb).1 hNorm
  have hSq := Real.sq_sqrt (integral_nonneg (μ := P) fun ω => sq_nonneg (X ω))
  have hs0 := Real.sqrt_nonneg (∫ ω, X ω ^ 2 ∂P)
  nlinarith

private theorem norm_two_le_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 P) {b : ℝ} (hb : 0 ≤ b)
    (hInt : (∫ ω, X ω ^ 2 ∂P) ≤ b ^ 2) : eLpNorm X 2 P ≤ ENNReal.ofReal b := by
  rw [eLpNorm_two_eq_ofReal_sqrt hX]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left hb).2 hInt)

private theorem multiplier_product_two {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} {F : S → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 μ) {b : ℝ} (hb : 0 ≤ b)
    (hFb : eLpNorm F 2 μ ≤ ENNReal.ofReal b) (i j : Fin n) :
    MemLp (fun ye : (Fin n → S) × (Fin n → ℝ) => |ye.2 i| * F (ye.1 j)) 2
        ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))) ∧
      eLpNorm (fun ye : (Fin n → S) × (Fin n → ℝ) => |ye.2 i| * F (ye.1 j)) 2
        ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))) ≤ ENNReal.ofReal b := by
  let PY := Measure.pi fun _ : Fin n => μ
  let PE := gaussPi (Fin n)
  have hY := measurePreserving_eval (μ := fun _ : Fin n => μ) j
  have hE := measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) i
  have hFY : MemLp (fun y => F (y j)) 2 PY := hF2.comp_measurePreserving hY
  have hEI : MemLp (fun e => e i) 2 PE := (memLp_id_gaussianReal 2).comp_measurePreserving hE
  have hProd := hFY.integrable_sq.mul_prod hEI.integrable_sq
  let U : (Fin n → S) × (Fin n → ℝ) → ℝ := fun ye => |ye.2 i| * F (ye.1 j)
  have hEm : Measurable (fun ye : (Fin n → S) × (Fin n → ℝ) => ye.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hFmPair : Measurable (fun ye : (Fin n → S) × (Fin n → ℝ) => F (ye.1 j)) :=
    hFm.comp ((measurable_pi_apply j).comp measurable_fst)
  have hU : Measurable U := (continuous_abs.measurable.comp hEm).mul hFmPair
  have hU2 : Integrable (fun ye => U ye ^ 2) (PY.prod PE) := by
    convert hProd using 1
    funext ye
    dsimp [U]
    rw [mul_pow, sq_abs]
    ring
  have hMem : MemLp U 2 (PY.prod PE) :=
    (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).2 hU2
  have hFYval : (∫ y, F (y j) ^ 2 ∂PY) = ∫ x, F x ^ 2 ∂μ := by
    rw [← hY.map_eq, integral_map (measurable_pi_apply j).aemeasurable
      (hFm.pow_const 2).aestronglyMeasurable]
  have hEIval : (∫ e, e i ^ 2 ∂PE) = 1 := by
    rw [← CCKUnboundedEnvelope.integral_sq_gaussianReal_zero_one, ← hE.map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  have hVal : (∫ ye, U ye ^ 2 ∂PY.prod PE) ≤ b ^ 2 := by
    have hEq : (fun ye => U ye ^ 2) = fun ye => F (ye.1 j) ^ 2 * ye.2 i ^ 2 := by
      funext ye
      dsimp [U]
      rw [mul_pow, sq_abs]
      ring
    have hp : (∫ ye : (Fin n → S) × (Fin n → ℝ),
        F (ye.1 j) ^ 2 * ye.2 i ^ 2 ∂PY.prod PE) =
        (∫ y, F (y j) ^ 2 ∂PY) * (∫ e, e i ^ 2 ∂PE) :=
      integral_prod_mul (μ := PY) (ν := PE) (fun y => F (y j) ^ 2) (fun e => e i ^ 2)
    rw [hEq, hp, hFYval, hEIval, mul_one]
    exact integral_sq_le_of_norm_two hF2 hb hFb
  exact ⟨hMem, norm_two_le_of_integral_sq hMem hb hVal⟩

private theorem norm_two_sum_bound {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : Measure Ω) (f : J → Ω → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ j, eLpNorm (f j) 2 P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => ∑ j, f j ω) 2 P ≤ ENNReal.ofReal (Fintype.card J * B) := by
  classical
  calc _ ≤ ∑ j, eLpNorm (f j) 2 P := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := P) (s := Finset.univ) (f := f) one_le_two)
    _ ≤ ∑ _j : J, ENNReal.ofReal B := Finset.sum_le_sum fun j _ => hf j
    _ = ENNReal.ofReal (Fintype.card J * B) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private theorem multiplier_envelope_two {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {F : S → ℝ}
    (hFm : Measurable F) (hF2 : MemLp F 2 μ) {b : ℝ} (hb : 0 ≤ b)
    (hFb : eLpNorm F 2 μ ≤ ENNReal.ofReal b) :
    let A := fun ye : (Fin n → S) × (Fin n → ℝ) => (√(n : ℝ))⁻¹ *
      (∑ i, |ye.2 i| * F (ye.1 i) + (n : ℝ)⁻¹ * ∑ i, ∑ j, |ye.2 i| * F (ye.1 j))
    MemLp A 2 ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))) ∧
      eLpNorm A 2 ((Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))) ≤
        ENNReal.ofReal (2 * b * √(n : ℝ)) := by
  classical
  let P := (Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))
  let U := fun i j (ye : (Fin n → S) × (Fin n → ℝ)) => |ye.2 i| * F (ye.1 j)
  have hU := fun (i j : Fin n) => multiplier_product_two μ hFm hF2 hb hFb i j
  let S1 := fun ye => ∑ i, U i i ye
  let S2 := fun ye => ∑ i, ∑ j, U i j ye
  have hS1 : MemLp S1 2 P := memLp_finsetSum Finset.univ fun i _ => (hU i i).1
  have hRows : ∀ i, MemLp (fun ye => ∑ j, U i j ye) 2 P := fun i =>
    memLp_finsetSum Finset.univ fun j _ => (hU i j).1
  have hS2 : MemLp S2 2 P := memLp_finsetSum Finset.univ fun i _ => hRows i
  have h1 : eLpNorm S1 2 P ≤ ENNReal.ofReal ((n : ℝ) * b) := by
    simpa only [Fintype.card_fin] using
      norm_two_sum_bound P (fun i => U i i) hb (fun i => (hU i i).2)
  have h2 : eLpNorm S2 2 P ≤ ENNReal.ofReal ((n : ℝ) ^ 2 * b) := by
    have hr : ∀ i, eLpNorm (fun ye => ∑ j, U i j ye) 2 P ≤
        ENNReal.ofReal ((n : ℝ) * b) := fun i => by
      simpa only [Fintype.card_fin] using norm_two_sum_bound P (U i) hb (fun j => (hU i j).2)
    have h := norm_two_sum_bound P (fun i ye => ∑ j, U i j ye) (by positivity) hr
    simpa only [Fintype.card_fin, ← mul_assoc, ← pow_two] using h
  have hScale (c : ℝ) (hc : 0 ≤ c) (f : ((Fin n → S) × (Fin n → ℝ)) → ℝ) :
      eLpNorm (fun ye => c * f ye) 2 P = ENNReal.ofReal c * eLpNorm f 2 P := by
    change eLpNorm (c • f) 2 P = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hHalf : eLpNorm (fun ye => (n : ℝ)⁻¹ * S2 ye) 2 P ≤
      ENNReal.ofReal ((n : ℝ) * b) := by
    rw [hScale _ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hn0.ne']
  have hInner := eLpNorm_add_le (μ := P) (f := S1)
    (g := fun ye => (n : ℝ)⁻¹ * S2 ye) one_le_two
  have hInner' : eLpNorm (fun ye => S1 ye + (n : ℝ)⁻¹ * S2 ye) 2 P ≤
      ENNReal.ofReal (2 * n * b) := by
    refine hInner.trans ((add_le_add h1 hHalf).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hMem := (hS1.add (hS2.const_mul (n : ℝ)⁻¹)).const_mul (√(n : ℝ))⁻¹
  refine ⟨hMem, ?_⟩
  rw [hScale _ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hInner' (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hss := Real.mul_self_sqrt hn0.le
  field_simp [hsn.ne']
  nlinarith


section FullData

variable {S : Type*} [MeasurableSpace S] {T : Type*}

omit [MeasurableSpace S] in
private theorem jointApproximation_enlarge {f : T → S → ℝ} {c : T → ℝ}
    (ha : HasJointApproximation f c) {m : ℕ} (centers : Fin m → T) :
    ∃ D : Set T, D.Countable ∧ range centers ⊆ D ∧ ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)) := by
  obtain ⟨D, hD, ha⟩ := ha
  refine ⟨D ∪ range centers, hD.union (finite_range centers).countable, subset_union_right, ?_⟩
  intro t
  obtain ⟨a, hf, hc⟩ := ha t
  exact ⟨fun k => ⟨a k, Or.inl (a k).2⟩, hf, hc⟩

private theorem shiftedSup_eq_subtype [Nonempty T] {D : Set T} {c U : T → ℝ}
    (hb : BddAbove (range fun t => c t + U t))
    (ha : ∀ t, ∃ a : ℕ → D,
      Tendsto (fun k => c (a k) + U (a k)) atTop (𝓝 (c t + U t))) :
    shiftedSup c U = shiftedSup (fun d : D => c d) (fun d : D => U d) := by
  have : Nonempty D := ⟨(ha (Classical.arbitrary T)).choose 0⟩
  have hD : BddAbove (range fun d : D => c d + U d) := hb.mono (by
    rintro _ ⟨d, rfl⟩
    exact mem_range_self d.1)
  unfold shiftedSup
  apply le_antisymm
  · refine ciSup_le fun t => ?_
    obtain ⟨a, ht⟩ := ha t
    exact le_of_tendsto' ht fun k => le_ciSup hD (a k)
  · exact ciSup_le fun d => le_ciSup hb d.1

private theorem abs_shift_le_of_net [Nonempty T] {c : T → ℝ} {m : ℕ}
    (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η) (t : T) :
    |c t| ≤ (∑ j, |c (centers j)|) + η := by
  obtain ⟨j, hj⟩ := hcenters t
  have hsum : |c (centers j)| ≤ ∑ j, |c (centers j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c (centers j))) (Finset.mem_univ j)
  calc |c t| = |(c t - c (centers j)) + c (centers j)| := by congr 1; ring
    _ ≤ |c t - c (centers j)| + |c (centers j)| := abs_add_le _ _
    _ ≤ _ := by linarith

omit [MeasurableSpace S] in
private theorem abs_empMean_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (t : T) :
    |(n : ℝ)⁻¹ * ∑ k, f t (y k)| ≤ (n : ℝ)⁻¹ * ∑ k, F (y k) := by
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hfF t (y k))

omit [MeasurableSpace S] in
private theorem abs_multiplier_le_envelope {n : ℕ} {f : T → S → ℝ} {F : S → ℝ}
    (hfF : ∀ t x, |f t x| ≤ F x) (y : Fin n → S) (e : Fin n → ℝ) (t : T) :
    |multiplierProc y f t e| ≤ (√(n : ℝ))⁻¹ *
      ∑ i, |e i| * (F (y i) + (n : ℝ)⁻¹ * ∑ k, F (y k)) := by
  rw [multiplierProc, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(n : ℝ))⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (hfF t (y i)) (abs_empMean_le_envelope hfF y t))) (abs_nonneg _)

omit [MeasurableSpace S] in
private theorem multiplierSup_eq_subtype [Nonempty T] {D : Set T}
    {f : T → S → ℝ} {F : S → ℝ} (hfF : ∀ t x, |f t x| ≤ F x) {c : T → ℝ}
    {m : ℕ} (centers : Fin m → T) {η : ℝ} (hcenters : ∀ t, ∃ j, |c t - c (centers j)| ≤ η)
    (ha : ∀ t, ∃ a : ℕ → D,
      (∀ x, Tendsto (fun k => f (a k) x) atTop (𝓝 (f t x))) ∧
        Tendsto (fun k => c (a k)) atTop (𝓝 (c t)))
    {n : ℕ} (y : Fin n → S) (e : Fin n → ℝ) :
    shiftedSup c (fun t => multiplierProc y f t e) =
      shiftedSup (fun d : D => c d) (fun d : D => multiplierProc y (fun d : D => f d) d e) := by
  apply shiftedSup_eq_subtype
  · refine ⟨(∑ j, |c (centers j)|) + η + (√(n : ℝ))⁻¹ *
      ∑ i, |e i| * (F (y i) + (n : ℝ)⁻¹ * ∑ k, F (y k)), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := (le_abs_self (c t)).trans (abs_shift_le_of_net centers hcenters t)
    have h2 := (le_abs_self _).trans (abs_multiplier_le_envelope hfF y e t)
    linarith
  · intro t
    obtain ⟨a, hf, hc⟩ := ha t
    refine ⟨a, hc.add ?_⟩
    unfold multiplierProc
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul ((hf (y i)).sub (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun k _ => hf (y k)))))

private theorem abs_shiftedSup_sub_le [Nonempty T] {c x : T → ℝ}
    (hc : BddAbove (range c)) {a : ℝ} (ha : ∀ t, |x t| ≤ a) :
    |shiftedSup c x - ⨆ t, c t| ≤ a := by
  have hUpper : ∀ t, c t ≤ ⨆ t, c t := fun t => le_ciSup hc t
  have hBdd : BddAbove (range fun t => c t + x t) := by
    refine ⟨(⨆ t, c t) + a, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := (le_abs_self (x t)).trans (ha t)
    linarith [hUpper t]
  have hZ : shiftedSup c x ≤ (⨆ t, c t) + a := by
    apply ciSup_le
    intro t
    have h := (le_abs_self (x t)).trans (ha t)
    linarith [hUpper t]
  have hC : (⨆ t, c t) ≤ shiftedSup c x + a := by
    apply ciSup_le
    intro t
    have hz := le_ciSup hBdd t
    have hx := (neg_le_abs (x t)).trans (ha t)
    change c t + x t ≤ shiftedSup c x at hz
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩


/-- Proper L2 control for the ACTUAL full centered Gaussian multiplier
supremum in CCK (2016), Theorem 2.2, p. 3637. Independence of the Gaussian
vector and original data supplies proper product-square integrability;
finite Minkowski gives the bound2b sqrt(n). Source(A) gives a pointwise
countable reduction and measurable full statistic. The existing interval
seed is retained; this is a moment bound, not a supplied coupling premise.
Finite native strict shift count bounds the shift before subtracting suprema. -/
theorem multiplier_shiftedSup_memLp_two [Nonempty T] [StandardBorelSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {f : T → S → ℝ} (hfm : ∀ t, Measurable (f t))
    {F : S → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hfF : ∀ t x, |f t x| ≤ F x) (hF2 : MemLp F 2 μ)
    {b : ℝ} (hb : 0 ≤ b) (hFb : eLpNorm F 2 μ ≤ ENNReal.ofReal b)
    {c : T → ℝ} (ha : HasJointApproximation f c) {η : ℝ}
    (hfinite : shiftCoveringNumber c η ≠ ⊤) :
    Measurable (fun ye : (Fin n → S) × (Fin n → ℝ) =>
      shiftedSup c (fun t => multiplierProc ye.1 f t ye.2)) ∧
      MemLp (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I =>
        shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - ⨆ t, c t) 2
          (multiplierSpace μ n) ∧
      eLpNorm (fun ω : ((Fin n → S) × (Fin n → ℝ)) × I =>
        shiftedSup c (fun t => multiplierProc ω.1.1 f t ω.1.2) - ⨆ t, c t) 2
          (multiplierSpace μ n) ≤ ENNReal.ofReal (2 * b * √(n : ℝ)) := by
  classical
  let P := (Measure.pi fun _ : Fin n => μ).prod (gaussPi (Fin n))
  let Z := fun ye : (Fin n → S) × (Fin n → ℝ) =>
    shiftedSup c (fun t => multiplierProc ye.1 f t ye.2)
  let c0 : ℝ := ⨆ t, c t
  let A := fun ye : (Fin n → S) × (Fin n → ℝ) => (√(n : ℝ))⁻¹ *
    (∑ i, |ye.2 i| * F (ye.1 i) + (n : ℝ)⁻¹ * ∑ i, ∑ k, |ye.2 i| * F (ye.1 k))
  obtain ⟨centers, hcS⟩ := exists_strictShiftCover_toNat c η hfinite
  have hc : ∀ t, ∃ j, |c t - c (centers j)| ≤ η := fun t =>
    ⟨(hcS t).choose, (hcS t).choose_spec.le⟩
  obtain ⟨D, hD, _, happ⟩ := jointApproximation_enlarge ha centers
  have : Countable D := hD.to_subtype
  have hEq : Z = fun ye => shiftedSup (fun d : D => c d)
      (fun d : D => multiplierProc ye.1 (fun d : D => f d) d ye.2) := by
    funext ye
    exact multiplierSup_eq_subtype hfF centers hc happ ye.1 ye.2
  have hZm : Measurable Z := by
    rw [hEq]
    exact measurable_multiplierSup (fun d : D => hfm d) (fun d : D => c d)
  obtain ⟨hAmem, hAnorm⟩ := multiplier_envelope_two μ hn hFm hF2 hb hFb
  have hA0 : ∀ ye, 0 ≤ A ye := by
    intro ye
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hF0 _)
    · apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (abs_nonneg _) (hF0 _)
  have hProc : ∀ ye t, |multiplierProc ye.1 f t ye.2| ≤ A ye := by
    intro ye t
    refine (abs_multiplier_le_envelope hfF ye.1 ye.2 t).trans_eq ?_
    dsimp [A]
    congr 1
    calc (∑ i, |ye.2 i| * (F (ye.1 i) + (n : ℝ)⁻¹ * ∑ k, F (ye.1 k))) =
          ∑ i, (|ye.2 i| * F (ye.1 i) + (n : ℝ)⁻¹ * ∑ k, |ye.2 i| * F (ye.1 k)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.mul_sum]
            ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hcB : BddAbove (range c) := by
    refine ⟨(∑ j, |c (centers j)|) + η, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (le_abs_self _).trans (abs_shift_le_of_net centers hc t)
  have hBound : ∀ ye, |Z ye - c0| ≤ A ye := fun ye =>
    abs_shiftedSup_sub_le hcB (hProc ye)
  have hZmem : MemLp (fun ye => Z ye - c0) 2 P :=
    hAmem.of_le (hZm.sub measurable_const).aestronglyMeasurable (ae_of_all _ fun ye => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hBound ye).trans (le_abs_self _))
  have hZnorm : eLpNorm (fun ye => Z ye - c0) 2 P ≤
      ENNReal.ofReal (2 * b * √(n : ℝ)) :=
    (eLpNorm_mono (hZm.sub measurable_const).aestronglyMeasurable (fun ye => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hBound ye).trans (le_abs_self _))).trans hAnorm
  have hFst : MeasurePreserving
      (Prod.fst : ((Fin n → S) × (Fin n → ℝ)) × I → (Fin n → S) × (Fin n → ℝ))
      (multiplierSpace μ n) P := by
    refine ⟨measurable_fst, ?_⟩
    change (P.prod (volume : Measure I)).map Prod.fst = P
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hLift := hZmem.comp_measurePreserving hFst
  have hNormLift := eLpNorm_comp_measurePreserving (p := 2)
    (g := fun ye : (Fin n → S) × (Fin n → ℝ) => Z ye - c0)
    ((hZm.sub (measurable_const : Measurable
      (fun _ye : (Fin n → S) × (Fin n → ℝ) => c0))).aestronglyMeasurable) hFst
  exact ⟨hZm, hLift, hNormLift.trans_le hZnorm⟩

end FullData

end

end EmpiricalProcess.CCKMultiplierDataMoments
