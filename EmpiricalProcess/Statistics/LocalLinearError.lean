/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Probability.LipschitzNets

/-!
# Local linearization for independent deterministic scales and sample sizes

A uniform outer-mean version of the local remainder step of van der Vaart and
Wellner (2023), Theorem 3.2.22, pp. 411–412. The scale may be signed and the
directions may range over an arbitrary bounded subset. The local Lipschitz
condition holds on one common full-measure set.
-/

namespace EmpiricalProcess
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

/-- Difference quotient minus the derivative, as in VW (2023), Theorem 3.2.22,
pp. 411–412, with a separate scale. -/
noncomputable def localLinearError (g : E → Z → ℝ) (D : Z → E →L[ℝ] ℝ)
    (b : E) (t : ℝ) (h : E) (z : Z) : ℝ :=
  (g (b + t • h) z - g b z) / t - D z h

omit [MeasurableSpace Z] in
private theorem linearError_lip {g : E → Z → ℝ} {D : Z → E →L[ℝ] ℝ} {b : E}
    {z : Z} {ρ L : ℝ} (hr : 0 < ρ) (hL : 0 ≤ L)
    (hl : ∀ u ∈ Metric.ball b ρ, ∀ v ∈ Metric.ball b ρ, |g u z - g v z| ≤ L * ‖u - v‖)
    (hd : HasFDerivAt (fun u => g u z) (D z) b)
    {t R : ℝ} (ht : |t| * R < ρ) (ht0 : t ≠ 0)
    {u v : E} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |localLinearError g D b t u z - localLinearError g D b t v z| ≤
      dist u v * (2 * L) := by
  have hD := hd.le_of_lip' hL (eventually_of_mem (Metric.ball_mem_nhds b hr) fun x hx => by
    rw [Real.norm_eq_abs]
    exact hl x hx b (Metric.mem_ball_self hr))
  have hh (x : E) (hx : ‖x‖ ≤ R) : b + t • x ∈ Metric.ball b ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg t)).trans_lt ht
  have h := hl _ (hh u hu) _ (hh v hv)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  have h1 : |(g (b + t • u) z - g (b + t • v) z) / t| ≤ L * ‖u - v‖ := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr ht0)]
    exact h.trans_eq (by ring)
  have h2 := ((D z).le_opNorm (u - v)).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rw [Real.norm_eq_abs] at h2
  unfold localLinearError
  rw [sub_sub_sub_comm, ← sub_div, sub_sub_sub_cancel_right, ← map_sub, dist_eq_norm]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

omit [MeasurableSpace Z] in
private theorem linearError_small {g : E → Z → ℝ} {D : Z → E →L[ℝ] ℝ} {b : E}
    {z : Z} (hd : HasFDerivAt (fun u => g u z) (D z) b)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ᶠ n in atTop, t n ≠ 0)
    {R ε : ℝ} (hr : 0 < R) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ h : E, ‖h‖ ≤ R → |localLinearError g D b (t n) h z| ≤ ε := by
  obtain ⟨r, hr', h⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound (div_pos hε hr))
  have hv : Tendsto (fun n => |t n| * R) atTop (𝓝 0) := by simpa using ht.abs.mul_const R
  filter_upwards [hv.eventually (gt_mem_nhds hr'), ht0] with n hn hn0
  intro u hu
  have hm : ‖t n • u‖ ≤ |t n| * R := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have he := h (show dist (t n • u) 0 < r by rw [dist_zero_right]; exact hm.trans_lt hn)
  rw [map_smul, smul_eq_mul, Real.norm_eq_abs] at he
  unfold localLinearError
  rw [div_sub' hn0, abs_div, div_le_iff₀ (abs_pos.mpr hn0)]
  exact he.trans ((mul_le_mul_of_nonneg_left hm (div_pos hε hr).le).trans_eq
    (by field_simp))

/-- Uniform outer L¹ convergence of the centered empirical remainder in VW (2023),
Theorem 3.2.22 and Example 3.2.25, pp. 411–413, with fixed derivative. Only square integrability of the Lipschitz constant
is needed. Each finite sample has product law. No independence between rows is needed. -/
theorem tendsto_outerLIntegral_empProcSup_localLinearError [FiniteDimensional ℝ E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {m : ℕ → ℕ} {X : ∀ n, Ω n → Fin (m n) → Z}
    (hX : ∀ n, MeasurePreserving (X n) (μ n) (Measure.pi fun _ => P))
    (hm : ∀ᶠ n in atTop, 0 < m n)
    {g : E → Z → ℝ} {D : Z → E →L[ℝ] ℝ} {b : E}
    (hg : ∀ u, Measurable (g u)) (hD : ∀ u, Measurable fun z => D z u)
    {M : Z → ℝ} (hM : MemLp M 2 P) (hMm : Measurable M) {ρ : ℝ} (hr : 0 < ρ)
    (hl : ∀ᵐ z ∂P, ∀ u ∈ Metric.ball b ρ, ∀ v ∈ Metric.ball b ρ,
      |g u z - g v z| ≤ M z * ‖u - v‖)
    (hd : ∀ᵐ z ∂P, HasFDerivAt (fun u => g u z) (D z) b)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ᶠ n in atTop, t n ≠ 0)
    {K : Set E} (hK : Bornology.IsBounded K) :
    Tendsto (fun n => outerLIntegral (μ n)
      (empProcSup P (localLinearError g D b (t n) '' K) ∘ X n)) atTop (𝓝 0) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK.exists_norm_le
  let R := |R₀| + 1
  have hR : 0 < R := by unfold R; positivity
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let A := {w : Fin d → ℝ | ‖e.symm w‖ ≤ R}
  have : Nonempty A := ⟨⟨0, by simpa [A] using hR.le⟩⟩
  have box : ∀ w ∈ A, ∀ i, |w i| ≤ ‖e.toContinuousLinearMap‖ * R := by
    intro w hw i
    rw [← Real.norm_eq_abs]
    refine (norm_le_pi_norm w i).trans ?_
    have he := e.toContinuousLinearMap.le_opNorm (e.symm w)
    change ‖e (e.symm w)‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm w‖ at he
    rw [e.apply_symm_apply] at he
    exact he.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp (hl.and hd))
  let ok (n : ℕ) := |t n| * R < ρ ∧ t n ≠ 0
  have hok : ∀ᶠ n in atTop, ok n := by
    have hv : Tendsto (fun n => |t n| * R) atTop (𝓝 0) := by simpa using ht.abs.mul_const R
    exact (hv.eventually (gt_mem_nhds hr)).and ht0
  let F (n : ℕ) (h : E) := if ok n then
    Nᶜ.indicator (localLinearError g D b (t n) h) else (0 : Z → ℝ)
  have fm : ∀ n h, Measurable (F n h) := by
    intro n h
    unfold F
    split
    · exact ((((hg _).sub (hg _)).div_const _).sub (hD _)).indicator hNm.compl
    · exact measurable_const
  have lip (n : ℕ) (u v : E) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (z : Z) :
      |F n u z - F n v z| ≤ dist u v * (2 * |M z|) := by
    by_cases hn : ok n
    · by_cases hz : z ∈ Nᶜ
      · have hh := not_not.mp (mt (@hN z) hz)
        simp only [F, ite_eq_left hn, indicator_of_mem hz]
        exact linearError_lip hr (abs_nonneg (M z)) (fun a ha c hc =>
          (hh.1 a ha c hc).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
          hh.2 hn.1 hn.2 hu hv
      · simp [F, hn, hz]; positivity
    · simp [F, hn]; positivity
  let f (n : ℕ) (w : A) := F n (e.symm w)
  have hf : ∀ n w, Measurable (f n w) := fun n w => fm n _
  have hb : ∀ n w z, |f n w z| ≤ R * (2 * |M z|) := by
    intro n w z
    have hz : F n 0 z = 0 := by
      by_cases h : ok n <;> simp [F, h, localLinearError]
    have hh := lip n _ 0 w.property (by simpa using hR.le) z
    rw [hz, sub_zero, dist_zero_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right w.property (by positivity))
  have hli : ∀ n u v z, |f n u z - f n v z| ≤ dist u v * (‖e.symm.toContinuousLinearMap‖ * (2 * |M z|)) := by
    intro n u v z
    refine (lip n _ _ u.property v.property z).trans ?_
    rw [← mul_assoc (dist u v), mul_comm (dist u v) ‖e.symm.toContinuousLinearMap‖]
    exact mul_le_mul_of_nonneg_right (e.symm.lipschitzWith.dist_le_mul u v)
      (by positivity : (0 : ℝ) ≤ 2 * |M z|)
  have hz : ∀ z ε, 0 < ε → ∀ᶠ n in atTop, ∀ w, |f n w z| ≤ ε := by
    intro z ε he
    by_cases h : z ∈ Nᶜ
    · have hh := not_not.mp (mt (@hN z) h)
      filter_upwards [hok, linearError_small hh.2 ht ht0 hR he] with n hn hs
      intro w
      simpa only [f, F, ite_eq_left hn, indicator_of_mem h] using hs _ w.property
    · filter_upwards [hok] with n hn
      intro w
      simp [f, F, hn, h, he.le]
  have hc := tendsto_outerLIntegral_empProcSup_of_lipschitz_nets f hf
    ((hM.abs.const_mul 2).const_mul R) ((hM.abs.const_mul 2).const_mul ‖e.symm.toContinuousLinearMap‖)
    (((continuous_abs.measurable.comp hMm).const_mul 2).const_mul _)
    (fun z => by dsimp; positivity) hb hli hz (A := 2 * (‖e.toContinuousLinearMap‖ * R)) (by positivity) d
    (fun _ h => exists_net_of_subset_box (by positivity) box h) hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hok] with n hn
  refine (outerLIntegral_comp_le (hX n).measurable _).trans ?_
  rw [(hX n).map_eq, ← outerLIntegral_empProcSup_indicator_image_eq P
    (A := Nᶜ) (by simpa [ae_iff] using hN0)]
  apply outerLIntegral_mono
  intro x
  refine iSup_le fun a => iSup_le fun ha => le_iSup_of_le a (le_iSup_of_le ?_ le_rfl)
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := ha
  have hw : e u ∈ A := by
    change ‖e.symm (e u)‖ ≤ R
    rw [e.symm_apply_apply]
    exact (hR₀ u hu).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨⟨e u, hw⟩, by simp [f, F, hn]⟩

end EmpiricalProcess
