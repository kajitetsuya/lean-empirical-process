/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.L2BracketingSmallVariance
import EmpiricalProcess.Literature.CubeRootNumericalHessian
import EmpiricalProcess.Literature.CubeRootKernelSecantEnvelope
import EmpiricalProcess.Literature.CubeRootKernelSourceMean

/-!
# Source-bandwidth local kernel classes

Cattaneo, Jansson and Nagasawa (2020), online appendix, Lemma MS(i), pp. 17–18.
Finite parameter nets and the global secant envelope produce actual P-specific
brackets. A single measurable full-measure event repairs the entire parameter
class simultaneously. The event intersects only countably many grid centers.
-/

namespace EmpiricalProcess.CubeRoot

open MeasureTheory ProbabilityTheory Filter Topology Set Real Metric
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_sum_basis_sub_le {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (x y : Fin d → ℝ) {ε : ℝ} (hxy : ∀ i, |x i - y i| ≤ ε) :
    ‖(∑ i, x i • b i) - ∑ i, y i • b i‖ ≤ d * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin d, ‖x i • b i - y i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one]
      exact hxy i
    _ = _ := by simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- Polynomial internal-coordinate nets for Euclidean parameter balls.
The centers need only be in the containing coordinate box; the conditional
index law is valid at every such center. This elementary net is the parameter
cover used for Theorem 2.7.17 of van der Vaart–Wellner (2023), p. 246. -/
theorem exists_kernel_parameter_net {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ S : Finset E, (S.card : ℝ) ≤ (2 * R * (d + 1) / ε + 2) ^ d ∧
      ∀ θ : E, ‖θ‖ ≤ R → ∃ a ∈ S, ‖θ - a‖ ≤ ε := by
  classical
  let A : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ R}
  let lift : (Fin d → ℝ) → E := fun x ↦ ∑ i, x i • b i
  have he : 0 < ε / (d + 1) := by positivity
  obtain ⟨S, hS, hnet⟩ := exists_net_of_subset_box hR
    (A := A) (fun x hx i ↦ hx i) he
  refine ⟨S.image (fun x : A ↦ lift x), ?_, ?_⟩
  · apply (Nat.cast_le.mpr Finset.card_image_le).trans
    have heq : 2 * R / (ε / (d + 1)) + 2 = 2 * R * (d + 1) / ε + 2 := by
      field_simp
    simpa only [heq] using hS
  · intro θ hθ
    have ht : (fun i ↦ ⟪b i, θ⟫) ∈ A := by
      intro i
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [b.orthonormal.norm_eq_one i, one_mul]
        exact hθ)
    obtain ⟨a, ha, hta⟩ := hnet ⟨_, ht⟩
    refine ⟨lift a, Finset.mem_image_of_mem _ ha, ?_⟩
    have hc : ∀ i, |⟪b i, θ⟫ - (a : Fin d → ℝ) i| ≤ ε / (d + 1) := by
      intro i
      change dist (fun i ↦ ⟪b i, θ⟫) (a : Fin d → ℝ) ≤ ε / (d + 1) at hta
      simpa only [Real.dist_eq] using (dist_pi_le_iff he.le).mp hta i
    have hh := norm_sum_basis_sub_le b (fun i ↦ ⟪b i, θ⟫) a hc
    rw [b.sum_repr'] at hh
    refine hh.trans ?_
    have hp : (d : ℝ) ≤ d + 1 := by linarith
    have hm := mul_le_mul_of_nonneg_right hp he.le
    calc
      (d : ℝ) * (ε / (d + 1)) ≤ (d + 1) * (ε / (d + 1)) := hm
      _ = ε := by field_simp

/-- One event for a countable collection of scaled-index grid centers.
It is not an intersection over the original uncountable parameter class. -/
def kernelSecantGridEvent {ι : Type*} (G : ℝ → ℝ≥0∞) (h : ι → ℝ) (a : ι → E) :
    Set (Bool × ℝ × E) := {z | ∀ i, G ((z.2.1 + ⟪z.2.2, a i⟫) / h i) ≠ ∞}

/-- The countable-grid repair event is measurable under the actual index map.
Cattaneo–Jansson–Nagasawa (2020), Condition K(iii), supplement pp. 15 and 18. -/
theorem measurableSet_kernelSecantGridEvent {ι : Type*} [Countable ι]
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (h : ι → ℝ) (a : ι → E) :
    MeasurableSet (kernelSecantGridEvent G h a) := by
  rw [show kernelSecantGridEvent G h a = ⋂ i, {z : Bool × ℝ × E |
    G ((z.2.1 + ⟪z.2.2, a i⟫) / h i) ≠ ∞} by
      ext z
      simp only [kernelSecantGridEvent, mem_ofPred_eq, mem_iInter]]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_eq_fun (hG.comp (by fun_prop)) measurable_const).compl

/-- The actual conditional-density identity pulls back the secant exceptional
set at every countable grid center, giving one common full-measure event.
No null-set union over all real parameters is taken. -/
theorem ae_kernelSecantGridEvent {ι : Type*} [Countable ι]
    {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (h : ι → ℝ) (hp : ∀ i, 0 < h i) (a : ι → E) :
    ∀ᵐ z ∂P, z ∈ kernelSecantGridEvent G h a := by
  exact ae_all_iff.mpr fun i ↦ ae_kernel_secant_ne_top hd hB hfB hG hG2 (a i) (hp i)

/-- After h*sqrt(h) normalization, a center half-width has L2 size at most
(delta/h) times a fixed proper moment constant. Its bracket ENDPOINT GAP
has twice this size. This is the normalization in the n*h^3 route of
Cattaneo–Jansson–Nagasawa (2020), supplement Lemma MS(i), pp. 17–18. -/
theorem eLpNorm_normalized_kernelSecantWidth_le
    {P : Measure (Bool × ℝ × E)} {f : E → ℝ → ℝ}
    (hd : HasMsCondDensity P f) {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    (a : E) {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ) (u w : E) :
    eLpNorm ((h * Real.sqrt h) • kernelSecantWidth G h a δ u w) 2 P ≤
      ENNReal.ofReal (δ / h * Real.sqrt (B * (‖u‖ * ‖w‖) ^ 2 *
        (∫ s, (G s).toReal ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P))) := by
  let C : ℝ := B * (‖u‖ * ‖w‖) ^ 2 * (∫ s, (G s).toReal ^ 2) *
    (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg _))
      (integral_nonneg fun s ↦ sq_nonneg _)) (integral_nonneg fun z ↦ by positivity)
  have hi : 0 ≤ C * δ ^ 2 / h ^ 5 := by positivity
  have hb := eLpNorm_kernelSecantWidth_le hd hB hfB hx6 hG hG2 a hh δ u w
  have hr : B * δ ^ 2 * (‖u‖ * ‖w‖) ^ 2 * (∫ s, (G s).toReal ^ 2) *
      (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P) / h ^ 5 = C * δ ^ 2 / h ^ 5 := by
    dsimp only [C]
    ring
  rw [hr] at hb
  have hs : (h * Real.sqrt h) * Real.sqrt (C * δ ^ 2 / h ^ 5) ≤
      δ / h * Real.sqrt C := by
    have he : ((h * Real.sqrt h) * Real.sqrt (C * δ ^ 2 / h ^ 5)) ^ 2 =
        (δ / h * Real.sqrt C) ^ 2 := by
      simp only [mul_pow, div_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hi,
        Real.sq_sqrt hC]
      field_simp [hh.ne']
    have hl : 0 ≤ (h * Real.sqrt h) * Real.sqrt (C * δ ^ 2 / h ^ 5) := by positivity
    have hr : 0 ≤ δ / h * Real.sqrt C := by positivity
    nlinarith only [he, hl, hr]
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : 0 ≤ h * Real.sqrt h)]
  refine (mul_le_mul_of_nonneg_left hb zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ h * Real.sqrt h)]
  exact ENNReal.ofReal_le_ofReal hs

/-- Actual dyadic P-specific brackets for the normalized local kernel-entry
class, on one derived common full-measure event. No bracketing conclusion or
countable generator is supplied as a premise. This is the parameter-net step
in Cattaneo–Jansson–Nagasawa (2020), supplement Lemma MS(i), pp. 17–18. -/
theorem exists_kernel_local_dyadic_brackets
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (θ0 u w : E) {h R : ℝ} (hh : 0 < h) (hR : 0 < R) :
    let M := Real.sqrt (B * (‖u‖ * ‖w‖) ^ 2 *
      (∫ s, (G s).toReal ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P))
    let δ := 4 * R * (M + 1) / h
    ∃ A : Set (Bool × ℝ × E), MeasurableSet A ∧ (∀ᵐ z ∂P, z ∈ A) ∧
      (∀ z ∈ A, G ((z.2.1 + ⟪z.2.2, θ0⟫) / h) ≠ ∞) ∧
      ∀ k : ℕ, ∃ N : ℕ,
        l2BracketingNumber P (ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ k))
          (range fun θ : closedBall θ0 R ↦ A.indicator (fun z ↦
            (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
              kernelHessianEntry Kd h θ0 u w z))) ≤ N ∧
          (N : ℝ) ≤ (8 * (d + 1) / (1 / 2 : ℝ) ^ k + 2) ^ d := by
  classical
  intro M δ
  let q : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hq : ∀ k, 0 < q k := fun k ↦ by dsimp only [q]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hex := fun k ↦ exists_kernel_parameter_net b hR.le
    (show 0 < R * q k / 4 by positivity)
  choose S hScard hSnet using hex
  let J := Option (Σ k : ℕ, {a : E // a ∈ S k})
  let c : J → E := fun j ↦ j.elim θ0 (fun p ↦ θ0 + p.2.1)
  let A := kernelSecantGridEvent G (fun _ : J ↦ h) c
  have hAm : MeasurableSet A := measurableSet_kernelSecantGridEvent hG _ _
  have hAe : ∀ᵐ z ∂P, z ∈ A := ae_kernelSecantGridEvent hd hB hfB hG hG2
    (fun _ : J ↦ h) (fun _ ↦ hh) c
  have hentrym : ∀ θ, Measurable (kernelHessianEntry Kd h (θ : E) u w) := by
    intro θ
    unfold kernelHessianEntry
    exact (measurable_msKernelWeight hKm h θ).mul (by fun_prop)
  have hentry2 : ∀ θ, MemLp (kernelHessianEntry Kd h (θ : E) u w) 2 P := fun θ ↦
    (memLp_msKernelWeight_mul_and_le hd hB hfB
      (integrable_feature_norm_pow_of_six hx6 (by decide : 4 ≤ 6)) hKm hK2 hh θ u w).1
  let g : E → (Bool × ℝ × E) → ℝ := fun a z ↦
    (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ0 + a) u w z -
      kernelHessianEntry Kd h θ0 u w z)
  have hgm : ∀ a, Measurable (g a) := fun a ↦
    ((hentrym (θ0 + a)).sub (hentrym θ0)).const_mul _
  have hg2 : ∀ a, MemLp (g a) 2 P := fun a ↦
    ((hentry2 (θ0 + a)).sub (hentry2 θ0)).const_mul _
  refine ⟨A, hAm, hAe, (fun z hz ↦ hz none), ?_⟩
  intro k
  let ε := R * q k / 4
  let W : E → (Bool × ℝ × E) → ℝ := fun a ↦
    (h * Real.sqrt h) • kernelSecantWidth G h (θ0 + a) ε u w
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hWm : ∀ a, Measurable (W a) := by
    intro a
    change Measurable (fun z : Bool × ℝ × E ↦ (h * Real.sqrt h) *
      (ε / h ^ 3 * ((G ((z.2.1 + ⟪z.2.2, θ0 + a⟫) / h)).toReal * ‖z.2.2‖ ^ 3) *
        (‖u‖ * ‖w‖)))
    fun_prop
  have hW2 : ∀ a, MemLp (W a) 2 P := fun a ↦
    ((memLp_kernelSecantWidth_and_integral_sq_le hd hB hfB hx6 hG hG2
      (θ0 + a) hh ε u w).1).const_smul _
  have hW0 : ∀ a z, 0 ≤ W a z := by
    intro a z
    dsimp only [W, Pi.smul_apply, smul_eq_mul, kernelSecantWidth, kernelSecantEnvelope]
    positivity
  have hsize : ∀ a, 2 * eLpNorm (W a) 2 P < ENNReal.ofReal (δ * q k) := by
    intro a
    have hn := eLpNorm_normalized_kernelSecantWidth_le hd hB hfB hx6 hG hG2
      (θ0 + a) hh hε.le u w
    change eLpNorm (W a) 2 P ≤ ENNReal.ofReal (ε / h * M) at hn
    refine (mul_le_mul_of_nonneg_left hn zero_le).trans_lt ?_
    have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδ (hq k))).mpr
    have hslack : 2 * (ε / h * M) ≤ δ * q k / 8 := by
      calc
        _ ≤ 2 * (ε / h * (M + 1)) := by gcongr; exact le_add_of_nonneg_right zero_le_one
        _ = _ := by dsimp only [ε, δ]; field_simp; ring
    nlinarith [mul_pos hδ (hq k)]
  have hc : ∀ θ : closedBall θ0 R, ∃ a ∈ S k, ∀ z ∈ A,
      |(h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
        kernelHessianEntry Kd h θ0 u w z) - g a z| ≤ W a z := by
    intro θ
    have hθ : ‖(θ : E) - θ0‖ ≤ R := by
      simpa only [mem_closedBall, dist_eq_norm] using θ.property
    obtain ⟨a, ha, hdist⟩ := hSnet k ((θ : E) - θ0) hθ
    refine ⟨a, ha, ?_⟩
    intro z hz
    have hfin : G ((z.2.1 + ⟪z.2.2, θ0 + a⟫) / h) ≠ ∞ :=
      hz (some ⟨k, ⟨a, ha⟩⟩)
    have hab := abs_kernelHessianEntry_sub_le_of_secant_finite hsec hh
      (θ0 + a) (θ : E) u w z hfin (by convert hdist using 1; congr 1; abel)
    have he : (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
        kernelHessianEntry Kd h θ0 u w z) - g a z =
        (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
          kernelHessianEntry Kd h (θ0 + a) u w z) := by dsimp only [g]; ring
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h * Real.sqrt h)]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  refine ⟨(S k).card, ?_, ?_⟩
  · exact l2BracketingNumber_indicator_le_of_center_widths P _ g W hAm (S k)
      hgm hWm (fun a _ ↦ hg2 a) (fun a _ ↦ hW2 a)
      (fun a _ z _ ↦ hW0 a z) hc (fun a _ ↦ hsize a)
  · convert hScard k using 1
    congr 2
    field_simp [hR.ne', (hq k).ne']; ring

/-- The h*sqrt(h)-normalized kernel increments on a local parameter ball,
repaired on ONE measurable event before taking the class supremum. -/
noncomputable def normalizedKernelEntryClass (Kd : ℝ → ℝ) (h : ℝ) (θ0 : E)
    (R : ℝ) (u w : E) (A : Set (Bool × ℝ × E)) : Set ((Bool × ℝ × E) → ℝ) :=
  range fun θ : closedBall θ0 R ↦ A.indicator (fun z ↦
    (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
      kernelHessianEntry Kd h θ0 u w z))

/-- A common measurable envelope for the repaired WHOLE local kernel class.
It uses only the fixed true-center secant envelope. -/
noncomputable def normalizedKernelEntryEnvelope (G : ℝ → ℝ≥0∞) (h : ℝ) (θ0 : E)
    (R : ℝ) (u w : E) (A : Set (Bool × ℝ × E)) : (Bool × ℝ × E) → ℝ :=
  A.indicator ((h * Real.sqrt h) • kernelSecantWidth G h θ0 R u w)

/-- Actual P-specific normalized local-kernel geometry: proper measurable
pointwise envelope, common-null repair and strict polynomial L2 brackets.
CJN (2020), supplement Lemma MS(i), pp. 17–18. The polynomial covers are
DERIVED from Euclidean grids and the secant moment, not assumed entropy. -/
theorem exists_normalizedKernelEntryClass_geometry
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (θ0 u w : E) {h R : ℝ} (hh : 0 < h) (hR : 0 < R) :
    let M := Real.sqrt (B * (‖u‖ * ‖w‖) ^ 2 *
      (∫ s, (G s).toReal ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P))
    let δ := 4 * R * (M + 1) / h
    ∃ A : Set (Bool × ℝ × E), MeasurableSet A ∧ (∀ᵐ z ∂P, z ∈ A) ∧
      Measurable (normalizedKernelEntryEnvelope G h θ0 R u w A) ∧
      eLpNorm (normalizedKernelEntryEnvelope G h θ0 R u w A) 2 P ≤ ENNReal.ofReal δ ∧
      (∀ g ∈ normalizedKernelEntryClass Kd h θ0 R u w A,
        Measurable g ∧ ∀ z, |g z| ≤ normalizedKernelEntryEnvelope G h θ0 R u w A z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∃ N : ℕ,
        l2BracketingNumber P (ENNReal.ofReal (δ * t))
          (normalizedKernelEntryClass Kd h θ0 R u w A) ≤ N ∧
          (N : ℝ) ≤ (128 * (d + 1) / t + 2) ^ d := by
  classical
  intro M δ
  obtain ⟨A, hAm, hAe, hanchor, hdy⟩ := exists_kernel_local_dyadic_brackets
    hd hB hfB hx6 hKm hK2 hsec hG hG2 b θ0 u w hh hR
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have henvm : Measurable (normalizedKernelEntryEnvelope G h θ0 R u w A) := by
    apply Measurable.indicator _ hAm
    change Measurable (fun z : Bool × ℝ × E ↦ (h * Real.sqrt h) *
      (R / h ^ 3 * ((G ((z.2.1 + ⟪z.2.2, θ0⟫) / h)).toReal * ‖z.2.2‖ ^ 3) *
        (‖u‖ * ‖w‖)))
    fun_prop
  have henv2 : eLpNorm (normalizedKernelEntryEnvelope G h θ0 R u w A) 2 P ≤
      ENNReal.ofReal δ := by
    refine (eLpNorm_indicator_le _ hAm.nullMeasurableSet).trans ?_
    have hn := eLpNorm_normalized_kernelSecantWidth_le hd hB hfB hx6 hG hG2 θ0 hh hR.le u w
    refine hn.trans (ENNReal.ofReal_le_ofReal ?_)
    change R / h * M ≤ δ
    dsimp only [δ]
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]
    nlinarith
  have hclass : ∀ g ∈ normalizedKernelEntryClass Kd h θ0 R u w A,
      Measurable g ∧ ∀ z, |g z| ≤ normalizedKernelEntryEnvelope G h θ0 R u w A z := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨?_, ?_⟩
    · apply Measurable.indicator _ hAm
      refine Measurable.const_mul ?_ _
      unfold kernelHessianEntry
      exact ((measurable_msKernelWeight hKm _ _).mul (by fun_prop)).sub
        ((measurable_msKernelWeight hKm _ _).mul (by fun_prop))
    · intro z
      by_cases hz : z ∈ A
      · simp only [indicator_of_mem hz, normalizedKernelEntryEnvelope,
          Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ h * Real.sqrt h)]
        have hθ : ‖(θ : E) - θ0‖ ≤ R := by
          simpa only [mem_closedBall, dist_eq_norm] using θ.property
        exact mul_le_mul_of_nonneg_left
          (abs_kernelHessianEntry_sub_le_of_secant_finite hsec hh θ0 (θ : E) u w z
            (hanchor z hz) hθ) (by positivity)
      · simp only [normalizedKernelEntryEnvelope, indicator_of_notMem hz, abs_zero, le_refl]
  refine ⟨A, hAm, hAe, henvm, henv2, hclass, ?_⟩
  have ht := scaled_polynomial_covers_of_dyadic P
    (normalizedKernelEntryClass Kd h θ0 R u w A) hδ
    (by positivity : 0 ≤ (8 : ℝ) * (d + 1)) d hdy
  simpa only [show (16 : ℝ) * (8 * (d + 1)) = 128 * (d + 1) by ring] using ht

/-- The actual normalized moving-kernel class has vanishing outer expected
empirical-process norm when r*h diverges. Its common repair, pointwise proper
envelope and polynomial brackets are all derived from primitive density,
sixth feature moment and global secant hypotheses. This is the maximal step
in CJN (2020), supplement Lemma MS(i), pp. 17–18, using the proved195 bound. -/
theorem exists_normalizedKernelEntryClass_outer_mean_tendsto_zero
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (θ0 u w : E)
    {h r : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hr : ∀ n, 0 < r n)
    (hrh : Tendsto (fun n ↦ r n * h n) atTop atTop) {C : ℝ} (hC : 0 < C) :
    ∃ A : ℕ → Set (Bool × ℝ × E),
      (∀ n, MeasurableSet (A n)) ∧ (∀ n, ∀ᵐ z ∂P, z ∈ A n) ∧
      Tendsto (fun n ↦ outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
        (empProcSup P (normalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w (A n))))
          atTop (𝓝 0) := by
  classical
  let M := Real.sqrt (B * (‖u‖ * ‖w‖) ^ 2 *
    (∫ s, (G s).toReal ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 6 ∂P))
  let δ : ℕ → ℝ := fun n ↦ 4 * (C / r n) * (M + 1) / h n
  have hδ : ∀ n, 0 < δ n := by
    intro n
    have hrn := hr n
    have hhn := hh n
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    dsimp only [δ]
    positivity
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (4 * C * (M + 1)) / (r n * h n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrh
    refine ht.congr (fun n ↦ ?_)
    dsimp only [δ]
    field_simp
  have hex := fun n ↦ exists_normalizedKernelEntryClass_geometry
    hd hB hfB hx6 hKm hK2 hsec hG hG2 b θ0 u w (hh n) (div_pos hC (hr n))
  choose A hAm hAe hUm hU2 hF hc using hex
  refine ⟨A, hAm, hAe, ?_⟩
  apply tendsto_outerLIntegral_empProcSup_of_polynomial_l2_covers P
    (fun n ↦ normalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w (A n))
    (fun n ↦ normalizedKernelEntryEnvelope G (h n) θ0 (C / r n) u w (A n)) hUm
    (Eventually.of_forall hδ) hδ0 (Eventually.of_forall hU2) hF
    (by positivity : 0 ≤ (128 : ℝ) * (d + 1)) d (Eventually.of_forall hc)

/-- The actual, unrepaired normalized local kernel-increment class. -/
noncomputable def rawNormalizedKernelEntryClass (Kd : ℝ → ℝ) (h : ℝ) (θ0 : E)
    (R : ℝ) (u w : E) : Set ((Bool × ℝ × E) → ℝ) :=
  range fun θ : closedBall θ0 R ↦ (fun z ↦
    (h * Real.sqrt h) * (kernelHessianEntry Kd h (θ : E) u w z -
      kernelHessianEntry Kd h θ0 u w z))

/-- The derived maximal bound applies to the ACTUAL unrepaired kernel class.
One common full-measure sample event transfers its whole supremum; no
uncountable null union, separability premise or equality of outer laws is used. -/
theorem tendsto_outer_mean_rawNormalizedKernelEntryClass
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (θ0 u w : E)
    {h r : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hr : ∀ n, 0 < r n)
    (hrh : Tendsto (fun n ↦ r n * h n) atTop atTop) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n ↦ outerLIntegral (Measure.pi fun _ : Fin n ↦ P)
      (empProcSup P (rawNormalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w)))
        atTop (𝓝 0) := by
  obtain ⟨A, hAm, hAe, ht⟩ := exists_normalizedKernelEntryClass_outer_mean_tendsto_zero
    hd hB hfB hx6 hKm hK2 hsec hG hG2 b θ0 u w hh hr hrh hC
  refine ht.congr (fun n ↦ ?_)
  have he : normalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w (A n) =
      (fun f ↦ (A n).indicator f) ''
        rawNormalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w := by
    rw [rawNormalizedKernelEntryClass, ← Set.range_comp]
    rfl
  rw [he]
  exact outerLIntegral_empProcSup_indicator_image_eq P (hAe n) n _

/-- The actual sample-average kernel entry minus its proper population mean. -/
noncomputable def kernelEntryDeviation (P : Measure (Bool × ℝ × E)) (Kd : ℝ → ℝ)
    (h : ℝ) (θ u w : E) {n : ℕ} (x : Fin n → Bool × ℝ × E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, kernelHessianEntry Kd h θ u w (x i) -
    ∫ z, kernelHessianEntry Kd h θ u w z ∂P

omit [BorelSpace E] in
private theorem empProc_normalizedKernelEntry_eq
    {P : Measure (Bool × ℝ × E)} {Kd : ℝ → ℝ} {h : ℝ} {θ θ0 u w : E}
    (hi : Integrable (kernelHessianEntry Kd h θ u w) P)
    (hi0 : Integrable (kernelHessianEntry Kd h θ0 u w) P)
    {n : ℕ} (x : Fin n → Bool × ℝ × E) :
    empProc P (fun z ↦ (h * Real.sqrt h) * (kernelHessianEntry Kd h θ u w z -
      kernelHessianEntry Kd h θ0 u w z)) x =
        (Real.sqrt n * (h * Real.sqrt h)) *
          (kernelEntryDeviation P Kd h θ u w x - kernelEntryDeviation P Kd h θ0 u w x) := by
  rw [empProc_eq_sqrt_mul, integral_const_mul, integral_sub hi hi0]
  have hs : (∑ i : Fin n, (h * Real.sqrt h) *
      (kernelHessianEntry Kd h θ u w (x i) - kernelHessianEntry Kd h θ0 u w (x i))) =
      (h * Real.sqrt h) * ((∑ i : Fin n, kernelHessianEntry Kd h θ u w (x i)) -
        ∑ i : Fin n, kernelHessianEntry Kd h θ0 u w (x i)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hs]
  dsimp only [kernelEntryDeviation]
  ring

/-- Uniform centered local kernel noise vanishes for the ACTUAL iid sample
under the source n*h^3 and r*h conditions. The kernel maximal bound and its
polynomial entropy have been derived, and outer-law transfer is only used in
the sound upper direction. CJN (2020), supplement Lemma MS(i), pp. 17–18. -/
theorem tendsto_measure_local_kernelEntryDeviation
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f : E → ℝ → ℝ} (hd : HasMsCondDensity P f) {B : ℝ}
    (hB : 0 ≤ B) (hfB : ∀ v t, f v t ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (θ0 u w : E)
    {h r : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hr : ∀ n, 0 < r n)
    (hrh : Tendsto (fun n ↦ r n * h n) atTop atTop)
    (hnh : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 3) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ∃ θ : E, ‖θ - θ0‖ ≤ C / r n ∧
      ε < |kernelEntryDeviation P Kd (h n) θ u w (fun i : Fin n ↦ X i ω) -
        kernelEntryDeviation P Kd (h n) θ0 u w (fun i : Fin n ↦ X i ω)|}) atTop (𝓝 0) := by
  let F := fun n ↦ rawNormalizedKernelEntryClass Kd (h n) θ0 (C / r n) u w
  let T := fun n ω ↦ empProcSup P (F n) (fun i : Fin n ↦ X i ω)
  have hrow := tendsto_outer_mean_rawNormalizedKernelEntryClass
    hd hB hfB hx6 hKm hK2 hsec hG hG2 b θ0 u w hh hr hrh hC
  have hT : Tendsto (fun n ↦ outerLIntegral μ (T n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrow
      (Eventually.of_forall fun n ↦ zero_le)
    exact Eventually.of_forall fun n ↦ outerLIntegral_comp_sample_le hX (hlawn n) _
  have hlim : Tendsto (fun n ↦ outerLIntegral μ (T n) / ENNReal.ofReal ε) atTop (𝓝 0) := by
    simpa only [ENNReal.zero_div] using
      ENNReal.Tendsto.div_const hT (Or.inr (ENNReal.ofReal_pos.mpr hε).ne')
  have hmem : ∀ n θ, MemLp (kernelHessianEntry Kd (h n) θ u w) 2 P := fun n θ ↦
    (memLp_msKernelWeight_mul_and_le hd hB hfB
      (integrable_feature_norm_pow_of_six hx6 (by decide : 4 ≤ 6)) hKm hK2 (hh n) θ u w).1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ zero_le)
  filter_upwards [hnh.eventually_ge_atTop 1] with n hn
  refine (measure_mono (fun ω hω ↦ ?_)).trans
    (measure_lt_le_outerLIntegral_div μ (T n) (ENNReal.ofReal_pos.mpr hε).ne'
      ENNReal.ofReal_ne_top)
  obtain ⟨θ, hθ, hbad⟩ := hω
  let x : Fin n → Bool × ℝ × E := fun i ↦ X i ω
  let D := kernelEntryDeviation P Kd (h n) θ u w x - kernelEntryDeviation P Kd (h n) θ0 u w x
  let a : ℝ := Real.sqrt n * (h n * Real.sqrt (h n))
  have ha0 : 0 ≤ a := by
    have hhn := hh n
    dsimp only [a]
    positivity
  have ha2 : a ^ 2 = (n : ℝ) * h n ^ 3 := by
    dsimp only [a]
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (hh n).le]
    ring
  have ha : 1 ≤ a := by nlinarith
  let g := fun z ↦ (h n * Real.sqrt (h n)) * (kernelHessianEntry Kd (h n) θ u w z -
    kernelHessianEntry Kd (h n) θ0 u w z)
  have hg : g ∈ F n := by
    refine ⟨⟨θ, ?_⟩, rfl⟩
    simpa only [mem_closedBall, dist_eq_norm] using hθ
  have he : empProc P g x = a * D :=
    empProc_normalizedKernelEntry_eq ((hmem n θ).integrable one_le_two)
      ((hmem n θ0).integrable one_le_two) x
  have hb : ε < |empProc P g x| := by
    rw [he, abs_mul, abs_of_nonneg ha0]
    exact hbad.trans_le (le_mul_of_one_le_left (abs_nonneg D) ha)
  have hen : ENNReal.ofReal ε < ENNReal.ofReal |empProc P g x| :=
    (ENNReal.ofReal_lt_ofReal_iff (hε.trans hb)).mpr hb
  exact hen.trans_le (le_iSup_of_le g (le_iSup_of_le hg le_rfl))

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_sample_mean_at_rate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V : ℕ → Ω → E → ℝ) (M : ℕ → E → ℝ) (θ0 : E) (H : ℝ)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (θhat : ℕ → Ω → E)
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ ↦ μ)
      (fun n ω ↦ r n * ‖θhat n ω - θ0‖))
    (hzero : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      μ {ω | ε < |V n ω θ0 - M n θ0|}) atTop (𝓝 0))
    (hlocal : ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      μ {ω | ∃ θ : E, ‖θ - θ0‖ ≤ C / r n ∧ ε <
        |(V n ω θ - M n θ) - (V n ω θ0 - M n θ0)|}) atTop (𝓝 0))
    (hmean : ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ θ : E, ‖θ - θ0‖ ≤ C / r n → |M n θ - H| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | ε < |V n ω (θhat n ω) - H|}) atTop (𝓝 0) := by
  apply MEstimators.tendsto_of_forall_eventually_le
  intro e he
  have he3 : 0 < e / 3 := by positivity
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K, hK⟩ := hrate (e / 3) he3
  let C := max K 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKC : K ≤ C := le_max_left _ _
  have hl := MEstimators.eventually_le_ofReal_of_tendsto (hlocal C hC (ε / 3) hε3) he3
  have hz := MEstimators.eventually_le_ofReal_of_tendsto (hzero (ε / 3) hε3) he3
  filter_upwards [hK, hl, hz, hmean C hC (ε / 3) hε3] with n hn hl hz hm
  have hsub : {ω | ε < |V n ω (θhat n ω) - H|} ⊆
      {ω | K < |r n * ‖θhat n ω - θ0‖|} ∪
        {ω | ∃ θ : E, ‖θ - θ0‖ ≤ C / r n ∧ ε / 3 <
          |(V n ω θ - M n θ) - (V n ω θ0 - M n θ0)|} ∪
        {ω | ε / 3 < |V n ω θ0 - M n θ0|} := by
    intro ω hω
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hc
    obtain ⟨⟨hkr, hloc⟩, hz⟩ := hc
    have hball : ‖θhat n ω - θ0‖ ≤ C / r n := by
      rw [abs_of_nonneg (mul_nonneg (hr n).le (norm_nonneg _))] at hkr
      apply (le_div_iff₀ (hr n)).mpr
      nlinarith
    have hmθ := hm (θhat n ω) hball
    have hlθ := hloc (θhat n ω) hball
    have h1 := abs_sub_le (V n ω (θhat n ω)) (M n (θhat n ω)) H
    have h2 := abs_sub_le (V n ω (θhat n ω) - M n (θhat n ω))
      (V n ω θ0 - M n θ0) 0
    simp only [sub_zero] at h2
    change ε < |V n ω (θhat n ω) - H| at hω
    linarith
  calc
    μ {ω | ε < |V n ω (θhat n ω) - H|} ≤ _ := measure_mono hsub
    _ ≤ μ {ω | K < |r n * ‖θhat n ω - θ0‖|} +
        μ {ω | ∃ θ : E, ‖θ - θ0‖ ≤ C / r n ∧ ε / 3 <
          |(V n ω θ - M n θ) - (V n ω θ0 - M n θ0)|} +
        μ {ω | ε / 3 < |V n ω θ0 - M n θ0|} := by
      exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) + ENNReal.ofReal (e / 3) := by
      gcongr
    _ = ENNReal.ofReal e := by
      rw [← ENNReal.ofReal_add he3.le he3.le,
        ← ENNReal.ofReal_add (by positivity) he3.le]
      congr 1
      ring

/-- An actual kernel-entry sample mean at a cube-root-rate estimator converges
under the source n*h^3 regime. The maximal/local-noise and moving-population
conclusions are derived from primitive laws, moments and SF=1 boundary data.
The estimator rate is an intermediate premise, discharged by the active
measurable sample client. CJN (2020), supplement Lemma MS(i), pp. 17–18. -/
theorem tendsto_measure_sample_kernelEntry_of_source_rate
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f m : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {B L Bκ : ℝ}
    (hd : HasMsCondDensity P f) (hB : 0 ≤ B) (hfB : ∀ v t, |f v t| ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    (hκ : HasSignedIndexDensity P (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun v t ↦ m v t * f v t))
    (hmm : Measurable (Function.uncurry m)) (hfm : Measurable (Function.uncurry f))
    (hκB : ∀ v t, |m v t * f v t| ≤ Bκ) (hL : 0 ≤ L)
    (hm0 : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), m v (-⟪v, θ0⟫) = 0)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hfcont : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK : Integrable Kd)
    (hKu : Integrable fun s ↦ s * Kd s) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    (hK1 : ∫ s, s * Kd s = -1)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {h r : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hr : ∀ n, 0 < r n) (hrh : Tendsto (fun n ↦ r n * h n) atTop atTop)
    (hnh : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 3) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ ↦ μ)
      (fun n ω ↦ r n * ‖θhat n ω - θ0‖)) (u w : E) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ {ω | ε < |(n : ℝ)⁻¹ * ∑ i : Fin n,
      kernelHessianEntry Kd (h n) (θhat n ω) u w (X i ω) -
        (∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫)
          ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2))|}) atTop (𝓝 0) := by
  let V := fun (n : ℕ) (ω : Ω) (θ : E) ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
    kernelHessianEntry Kd (h n) θ u w (X i ω)
  let M := fun (n : ℕ) (θ : E) ↦ ∫ z, kernelHessianEntry Kd (h n) θ u w z ∂P
  let H := ∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫)
    ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2)
  have hfupper : ∀ v t, f v t ≤ B := fun v t ↦ (le_abs_self _).trans (hfB v t)
  apply tendsto_sample_mean_at_rate μ V M θ0 H hr θhat hrate _ _ _ hε
  · intro ε hε
    apply MEstimators.tendsto_of_forall_eventually_le
    intro e he
    let Cv := B * (∫ s, Kd s ^ 2) * (∫ z : Bool × ℝ × E, ‖z.2.2‖ ^ 4 ∂P) *
      (‖u‖ * ‖w‖) ^ 2
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hnh.eventually_ge_atTop (Cv / (e * ε ^ 2))] with n hn hnH
    have hm := measure_abs_sampleAvg_msKernelWeight_sub_ge_le hd hB hfupper
      (integrable_feature_norm_pow_of_six hx6 (by decide : 4 ≤ 6)) hKm hK2
      (hh n) θ0 u w hX hlawn hε hn
    change μ {ω | ε ≤ |V n ω θ0 - M n θ0|} ≤
      ENNReal.ofReal (Cv / ((n : ℝ) * h n ^ 3 * ε ^ 2)) at hm
    refine (measure_mono (fun ω (hω : ε < |V n ω θ0 - M n θ0|) ↦
      show ε ≤ |V n ω θ0 - M n θ0| from hω.le)).trans (hm.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hhn := hh n
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hCv : Cv ≤ ((n : ℝ) * h n ^ 3) * (e * ε ^ 2) :=
      (div_le_iff₀ (by positivity : 0 < e * ε ^ 2)).mp hnH
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) * h n ^ 3 * ε ^ 2)).mpr
    nlinarith only [hCv]
  · intro C hC ε hε
    exact tendsto_measure_local_kernelEntryDeviation hd hB hfupper hx6 hKm hK2 hsec hG hG2
      b θ0 u w hh hr hrh hnh hX hlawn hC hε
  · intro C hC ε hε
    have hRh : Tendsto (fun n ↦ (C / r n) / h n) atTop (𝓝 0) := by
      simpa only [div_div] using (tendsto_const_nhds (x := C)).div_atTop hrh
    exact eventually_uniform_integral_kernelEntry_mean_of_boundary_product hd hB hfB hx6
      hκ hmm hfm hκB hL hm0 hderiv hfcont hinc hKm hK hKu hK1 hh hh0
      (fun n ↦ (div_pos hC (hr n)).le) hRh u w hε

/-- Proper boundary-product Hessian entries. The response slope bound is
derived from its primitive center increment bound; no moment conclusion is
assumed. The constant-in-index target is defined by the actual Bochner integral. -/
theorem indexHess_boundary_product_apply [FiniteDimensional ℝ E]
    (Q : Measure E) [IsProbabilityMeasure Q]
    {m f : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {L B : ℝ}
    (hdm : Measurable dm) (hfm : Measurable (Function.uncurry f)) (hL : 0 ≤ L)
    (hfB : ∀ v t, |f v t| ≤ B)
    (hderiv : ∀ᵐ v ∂Q, HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂Q, ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    (hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q) (u w : E) :
    indexHess Q (fun v (_ : ℝ) ↦ dm v * f v (-⟪v, θ0⟫)) θ0 u w =
      ∫ v, (-dm v * f v (-⟪v, θ0⟫)) * (⟪v, u⟫ * ⟪v, w⟫) ∂Q := by
  have hf0m : Measurable (fun v : E ↦ f v (-⟪v, θ0⟫)) :=
    hfm.comp (measurable_id.prodMk ((continuous_id.inner continuous_const).measurable.neg))
  have hkm : Measurable (Function.uncurry (fun v (_ : ℝ) ↦ dm v * f v (-⟪v, θ0⟫))) :=
    (hdm.mul hf0m).comp measurable_fst
  have hb : ∀ᵐ v ∂Q, ∀ t : ℝ, |t + ⟪v, θ0⟫| < 1 * ‖v‖ →
      |dm v * f v (-⟪v, θ0⟫)| ≤ L * B := by
    filter_upwards [hderiv, hinc] with v hv hi t ht
    have hdmv : |dm v| ≤ L := by
      simpa only [Real.norm_eq_abs, sub_neg_eq_add] using
        hv.le_of_lip' hL (Eventually.of_forall fun t ↦ by
          simpa only [Real.norm_eq_abs, sub_neg_eq_add] using hi t)
    rw [abs_mul]
    exact mul_le_mul hdmv (hfB v _) (abs_nonneg _) hL
  rw [indexHess_apply_of_bound (by norm_num : (0 : ℝ) < 1) hkm hQ2 hb u w,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

/-- Source-rate consistency in FULL operator norm of the actual empirical
maximum-score kernel Hessian. Primitive SF=1 product boundary regularity,
proper sixth moments and the extended global secant condition yield the mean
and local empirical-process steps. No desired consistency/entropy/moment
conclusion is an input. The estimator rate is discharged in the active client.
CJN (2020), supplement Lemma MS(i), pp. 16–18; the leading minus is retained. -/
theorem tendstoOuterProb_msKernelHess_of_source_rate [FiniteDimensional ℝ E]
    {P : Measure (Bool × ℝ × E)} [IsProbabilityMeasure P]
    {f m : E → ℝ → ℝ} {dm : E → ℝ} {θ0 : E} {B L Bκ : ℝ}
    (hd : HasMsCondDensity P f) (hB : 0 ≤ B) (hfB : ∀ v t, |f v t| ≤ B)
    (hx6 : Integrable (fun z : Bool × ℝ × E ↦ ‖z.2.2‖ ^ 6) P)
    (hκ : HasSignedIndexDensity P (fun z ↦ boolSign z.1)
      (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun v t ↦ m v t * f v t))
    (hmm : Measurable (Function.uncurry m)) (hfm : Measurable (Function.uncurry f))
    (hdm : Measurable dm) (hκB : ∀ v t, |m v t * f v t| ≤ Bκ) (hL : 0 ≤ L)
    (hm0 : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2), m v (-⟪v, θ0⟫) = 0)
    (hderiv : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      HasDerivAt (m v) (dm v) (-⟪v, θ0⟫))
    (hfcont : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ContinuousAt (f v) (-⟪v, θ0⟫))
    (hinc : ∀ᵐ v ∂(P.map fun z : Bool × ℝ × E ↦ z.2.2),
      ∀ t, |m v t - m v (-⟪v, θ0⟫)| ≤ L * |t + ⟪v, θ0⟫|)
    {Kd : ℝ → ℝ} (hKm : Measurable Kd) (hK : Integrable Kd)
    (hKu : Integrable fun s ↦ s * Kd s) (hK2 : Integrable fun s ↦ Kd s ^ 2)
    (hK1 : ∫ s, s * Kd s = -1)
    {G : ℝ → ℝ≥0∞} (hsec : HasKernelSecantEnvelope Kd G)
    (hG : Measurable G) (hG2 : (∫⁻ s, G s ^ 2 ∂volume) ≠ ∞)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {h r : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hr : ∀ n, 0 < r n) (hrh : Tendsto (fun n ↦ r n * h n) atTop atTop)
    (hnh : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 3) atTop atTop)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Bool × ℝ × E} (hX : ∀ i, Measurable (X i))
    (hlawn : ∀ n, μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ ↦ P)
    {θhat : ℕ → Ω → E}
    (hrate : MEstimators.BoundedOuterProb (fun _ : ℕ ↦ μ)
      (fun n ω ↦ r n * ‖θhat n ω - θ0‖)) :
    TendstoOuterProb μ (fun n ω ↦ msKernelHess Kd (h n) (θhat n ω)
      (fun i : Fin n ↦ X i ω)) atTop
        (fun _ ↦ -indexHess (P.map fun z : Bool × ℝ × E ↦ z.2.2)
          (fun v (_ : ℝ) ↦ dm v * f v (-⟪v, θ0⟫)) θ0) := by
  let Q := P.map fun z : Bool × ℝ × E ↦ z.2.2
  have hx2m : Measurable fun z : Bool × ℝ × E ↦ z.2.2 := measurable_snd.comp measurable_snd
  have hQ2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) Q :=
    (integrable_map_measure ((measurable_id.norm.pow_const 2).aestronglyMeasurable)
      hx2m.aemeasurable).mpr (integrable_feature_norm_pow_of_six hx6 (by decide : 2 ≤ 6))
  apply tendstoOuterProb_bilin_of_entries b
  intro k l ε hε
  have ht := tendsto_measure_sample_kernelEntry_of_source_rate hd hB hfB hx6 hκ hmm hfm
    hκB hL hm0 hderiv hfcont hinc hKm hK hKu hK2 hK1 hsec hG hG2 b
    hh hh0 hr hrh hnh hX hlawn hrate (b k) (b l) hε
  have hi := indexHess_boundary_product_apply Q hdm hfm hL hfB hderiv hinc hQ2 (b k) (b l)
  refine ht.congr (fun n ↦ congrArg μ ?_)
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [msKernelHess_apply]
  simp only [_root_.neg_apply]
  rw [hi]
  change ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, kernelHessianEntry Kd (h n) (θhat n ω)
    (b k) (b l) (X i ω) - _| ↔ ε < |-((n : ℝ)⁻¹ * ∑ i : Fin n,
      kernelHessianEntry Kd (h n) (θhat n ω) (b k) (b l) (X i ω)) - -_|
  have he : ∀ a c : ℝ, -a - -c = -(a - c) := by intros; ring
  rw [he, abs_neg]

end EmpiricalProcess.CubeRoot
