/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliEntropy
import EmpiricalProcess.Donsker.IndependentProcesses
import EmpiricalProcess.Donsker.RandomEntropyCountable
import EmpiricalProcess.Maximal.VCLemma

/-!
# A maximal inequality for nonnegative bounded functions

* `lintegral_iSup_sum_le_of_partition`: for independent variables with a common law, and nonnegative functions `h t`
  bounded by `M` with means at most `δ`, suppose that at every sample the index set splits into `N` cells on which the
  sums of the absolute differences are at most `D`. Then the expected supremum of the sums is at most
  `2 n δ + 8 M (1 + log (2 N)) + 4 E D`. There is no square root, because for nonnegative bounded functions the second
  moments are controlled by the sums themselves.
-/

open MeasureTheory ProbabilityTheory Set EmpiricalProcess
open scoped ENNReal

namespace DependentEmpiricalProcess

variable {S : Type*} {mS : MeasurableSpace S} {T : Type*}

/-- The average over the signs, at a fixed sample. -/
theorem sum_sup_abs_rademacher_le_of_partition [Nonempty T] {n N : ℕ} {v : T → Fin n → ℝ} {M z D : ℝ} (hM : 0 < M)
    (hz0 : 0 ≤ z) (h0 : ∀ t i, 0 ≤ v t i) (h1 : ∀ t i, v t i ≤ M) (hz : ∀ t, ∑ i, v t i ≤ z) (c : T → Fin N)
    (hc : ∀ s t, c s = c t → ∑ i, |v s i - v t i| ≤ D) :
    ∫⁻ e, ⨆ t, ‖∑ i, boolSign (e i) * v t i‖ₑ ∂rademacherMeasure n ≤
      ENNReal.ofReal (√((M * z + M ^ 2) * (2 * Real.log (2 * N))) + D) := by
  classical
  have hN : 0 < N := (c (Classical.arbitrary T)).pos
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hD : 0 ≤ D := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans
    (hc (Classical.arbitrary T) (Classical.arbitrary T) rfl)
  obtain ⟨r, hr⟩ : ∃ r : Fin N → T, ∀ t, c (r (c t)) = c t := ⟨Function.invFun c, fun t => Function.invFun_eq ⟨t, rfl⟩⟩
  set V : Finset (Fin n → ℝ) := Finset.univ.image fun u => v (r u) with hV
  have hVne : V.Nonempty := Finset.univ_nonempty.image _
  have hVN : V.card ≤ N := Finset.card_image_le.trans (by simp)
  set σ := √(M * z + M ^ 2) with hσ
  have hσ0 : 0 < M * z + M ^ 2 := by positivity
  have hσp : 0 < σ := Real.sqrt_pos.2 hσ0
  have hmax := sum_sup_abs_rademacher_le V hVne hσp fun w hw => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hw
    rw [hσ, Real.sq_sqrt hσ0.le]
    calc ∑ i, v (r u) i ^ 2 ≤ ∑ i, M * v (r u) i := Finset.sum_le_sum fun i _ => by
          rw [sq]; exact mul_le_mul_of_nonneg_right (h1 _ _) (h0 _ _)
      _ ≤ M * z := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hz _) hM.le
      _ ≤ _ := by linarith [sq_nonneg M]
  have hsgn : ∀ b, |boolSign b| = 1 := fun b => by cases b <;> simp [boolSign]
  have hpt : ∀ e : Fin n → Bool, ⨆ t, ‖∑ i, boolSign (e i) * v t i‖ₑ ≤
      ENNReal.ofReal (V.sup' hVne (fun w => |∑ i, boolSign (e i) * w i|) + D) := fun e => by
    refine iSup_le fun t => ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem : v (r (c t)) ∈ V := Finset.mem_image.2 ⟨c t, Finset.mem_univ _, rfl⟩
    have h2 : |∑ i, boolSign (e i) * v (r (c t)) i| ≤ V.sup' hVne (fun w => |∑ i, boolSign (e i) * w i|) :=
      Finset.le_sup' (fun w : Fin n → ℝ => |∑ i, boolSign (e i) * w i|) hmem
    have h3 : |∑ i, boolSign (e i) * (v t i - v (r (c t)) i)| ≤ D :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
        rw [abs_mul, hsgn, one_mul]))).trans (hc _ _ (hr t).symm)
    have h4 : ∑ i, boolSign (e i) * v t i =
        ∑ i, boolSign (e i) * v (r (c t)) i + ∑ i, boolSign (e i) * (v t i - v (r (c t)) i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4]
    exact (abs_add_le _ _).trans (add_le_add h2 h3)
  have hm0 : ∀ e : Fin n → Bool, 0 ≤ V.sup' hVne (fun w => |∑ i, boolSign (e i) * w i|) := fun e =>
    (abs_nonneg _).trans (Finset.le_sup' (fun w : Fin n → ℝ => |∑ i, boolSign (e i) * w i|) hVne.choose_spec)
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_rademacherMeasure_eq_inv_mul_sum]
  have h5 : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hpow, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h5, ← ENNReal.ofReal_sum_of_nonneg fun e _ => add_nonneg (hm0 e) hD, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : ((2 : ℝ) ^ n)⁻¹ * ∑ _e : Fin n → Bool, D = D := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  rw [Finset.sum_add_distrib, mul_add, h6]
  refine add_le_add (hmax.trans ?_) le_rfl
  rw [Real.sqrt_mul hσ0.le]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hσp.le
  have h7 : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have h8 : (V.card : ℝ) ≤ N := by exact_mod_cast hVN
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) zero_le_two

/-- **Centering and symmetrization**, for nonnegative functions of independent variables whose distributions may differ. -/
theorem lintegral_iSup_sum_le_symm [Countable T] {n : ℕ} {P : Fin n → Measure S} [∀ i, IsProbabilityMeasure (P i)]
    {h : T → S → ℝ} (hm : ∀ t, Measurable (h t)) (hint : ∀ i t, Integrable (h t) (P i)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i t, ∫ x, h t x ∂P i ≤ δ) :
    ∫⁻ x, ⨆ t, ENNReal.ofReal (∑ i, h t (x i)) ∂Measure.pi P ≤ ENNReal.ofReal (n * δ) +
      2 * ∫⁻ x, ∫⁻ e, indepSignedSup (fun _ x t => h t x) (x, e) ∂rademacherMeasure n ∂Measure.pi P := by
  set g : Fin n → S → T → ℝ := fun _ x t => h t x
  -- centering
  have hcen : ∀ x, (⨆ t, ENNReal.ofReal (∑ i, h t (x i))) ≤ ENNReal.ofReal (n * δ) + indepCenteredSup P g x := fun x => iSup_le fun t => by
    have h2 : ∑ i, h t (x i) ≤ n * δ + |∑ i, (h t (x i) - ∫ y, h t y ∂P i)| := by
      have h3 := le_abs_self (∑ i, (h t (x i) - ∫ y, h t y ∂P i))
      have h4 : ∑ i, ∫ y, h t y ∂P i ≤ n * δ := (Finset.sum_le_sum fun i _ => hδ i t).trans (by simp)
      rw [Finset.sum_sub_distrib] at h3 ⊢
      linarith
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← Real.eNorm_eq_ofReal_abs]
    exact add_le_add le_rfl (le_iSup (fun t => ‖∑ i, (h t (x i) - ∫ y, h t y ∂P i)‖ₑ) t)
  have hsm : Measurable (indepSignedSup g) := by
    refine measurable_from_prod_countable_left fun e => ?_
    have h1 : ∀ t, Measurable fun x : Fin n → S => ∑ i, boolSign (e i) * h t (x i) := fun t =>
      Finset.measurable_fun_sum _ fun i _ => ((hm t).comp (measurable_pi_apply i)).const_mul _
    exact Measurable.iSup fun t => (h1 t).eNorm
  have hE : Measurable (indepCenteredSup P g) := by
    have h1 : ∀ t, Measurable fun x : Fin n → S => ∑ i, (h t (x i) - ∫ y, h t y ∂P i) := fun t =>
      Finset.measurable_fun_sum _ fun i _ => ((hm t).comp (measurable_pi_apply i)).sub measurable_const
    exact Measurable.iSup fun t => (h1 t).eNorm
  have hsymm : ∫⁻ x, indepCenteredSup P g x ∂Measure.pi P ≤ 2 * ∫⁻ x, ∫⁻ e, indepSignedSup g (x, e) ∂rademacherMeasure n ∂Measure.pi P := by
    have h2 := outerLIntegral_indepCenteredSup_le P (g := g) (fun _ t => hm t) hint
    rwa [outerLIntegral_of_measurable hE, outerLIntegral_of_measurable hsm, lintegral_prod _ hsm.aemeasurable] at h2
  refine (lintegral_mono hcen).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add le_rfl hsymm

/-- **A maximal inequality for nonnegative bounded functions**, over a sample of independent variables,
whose distributions may differ. -/
theorem lintegral_iSup_sum_le_of_partition [Countable T] {n N : ℕ} {P : Fin n → Measure S} [∀ i, IsProbabilityMeasure (P i)]
    {h : T → S → ℝ} (hm : ∀ t, Measurable (h t)) {M δ L : ℝ} (hM : 0 < M) (h0 : ∀ t x, 0 ≤ h t x)
    (h1 : ∀ t x, h t x ≤ M) (hδ0 : 0 ≤ δ) (hδ : ∀ i t, ∫ x, h t x ∂P i ≤ δ) (hL : 1 + Real.log (2 * N) ≤ L)
    {D : (Fin n → S) → ℝ} (hDm : Measurable D)
    (hc : ∀ x, ∃ c : T → Fin N, ∀ s t, c s = c t → ∑ i, |h s (x i) - h t (x i)| ≤ D x) :
    ∫⁻ x, ⨆ t, ENNReal.ofReal (∑ i, h t (x i)) ∂Measure.pi P ≤
      ENNReal.ofReal (2 * (n * δ) + 8 * (M * L)) + 4 * ∫⁻ x, ENNReal.ofReal (D x) ∂Measure.pi P := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  set Pn := Measure.pi P
  have hsum0 : ∀ t (x : Fin n → S), 0 ≤ ∑ i, h t (x i) := fun t x => Finset.sum_nonneg fun i _ => h0 _ _
  have hsum1 : ∀ t (x : Fin n → S), ∑ i, h t (x i) ≤ n * M := fun t x =>
    (Finset.sum_le_sum fun i _ => h1 t (x i)).trans (by simp)
  set Z : (Fin n → S) → ℝ≥0∞ := fun x => ⨆ t, ENNReal.ofReal (∑ i, h t (x i)) with hZ
  have hZm : Measurable Z := .iSup fun t =>
    (Finset.measurable_sum _ fun i _ => (hm t).comp (measurable_pi_apply i)).ennreal_ofReal
  have hZb : ∀ x, Z x ≤ ENNReal.ofReal (n * M) := fun x => iSup_le fun t => ENNReal.ofReal_le_ofReal (hsum1 t x)
  have hZt : ∀ x, Z x ≠ ∞ := fun x => ((hZb x).trans_lt ENNReal.ofReal_lt_top).ne
  have hZle : ∀ x t, ∑ i, h t (x i) ≤ (Z x).toReal := fun x t => by
    rw [← ENNReal.toReal_ofReal (hsum0 t x)]
    exact ENNReal.toReal_mono (hZt x) (le_iSup (fun t => ENNReal.ofReal (∑ i, h t (x i))) t)
  have hI : ∫⁻ x, Z x ∂Pn ≠ ∞ := by
    refine ((lintegral_mono hZb).trans_lt ?_).ne
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine le_trans (le_of_eq ?_) zero_le
    simp [hZ]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hLog : 0 ≤ Real.log (2 * N) := by
    obtain ⟨c, -⟩ := hc fun i => (Classical.choice (nonempty_of_isProbabilityMeasure (P i)))
    have : (1 : ℝ) ≤ N := by exact_mod_cast (c (Classical.arbitrary T)).pos
    exact Real.log_nonneg (by linarith)
  have hint : ∀ i t, Integrable (h t) (P i) := fun i t =>
    .of_bound (hm t).aestronglyMeasurable M (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _ _)]; exact h1 _ _)
  set g : Fin n → S → T → ℝ := fun _ x t => h t x with hg
  -- the symmetrized sums
  have hsym : ∀ x, ∫⁻ e, indepSignedSup g (x, e) ∂rademacherMeasure n ≤
      4⁻¹ * Z x + ENNReal.ofReal (4 * (M * L) / 2) + ENNReal.ofReal (D x) := fun x => by
    obtain ⟨c, hc⟩ := hc x
    have hD : 0 ≤ D x := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans
      (hc (Classical.arbitrary T) (Classical.arbitrary T) rfl)
    have h2 := sum_sup_abs_rademacher_le_of_partition (v := fun t i => h t (x i)) hM ENNReal.toReal_nonneg
      (fun t i => h0 _ _) (fun t i => h1 _ _) (hZle x) c hc
    refine h2.trans ?_
    have hz := (ENNReal.toReal_nonneg (a := Z x))
    have h4 : √((M * (Z x).toReal + M ^ 2) * (2 * Real.log (2 * N))) ≤ 4⁻¹ * (Z x).toReal + 4 * (M * L) / 2 := by
      have hLL : 0 ≤ M * Real.log (2 * N) := by positivity
      have h5 : 4 * (M * (1 + Real.log (2 * N))) ≤ 4 * (M * L) := by
        have := mul_le_mul_of_nonneg_left hL hM.le; linarith
      refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
      have h6 : 4⁻¹ * ((Z x).toReal + M) + 2 * (M * Real.log (2 * N)) ≤
          4⁻¹ * (Z x).toReal + 4 * (M * L) / 2 := by nlinarith
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h6 2)
      nlinarith [sq_nonneg (4⁻¹ * ((Z x).toReal + M) - 2 * (M * Real.log (2 * N)))]
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) hD]
    refine add_le_add ((ENNReal.ofReal_le_ofReal h4).trans ?_) le_rfl
    have hL0 : 0 ≤ M * L := mul_nonneg hM.le (by linarith)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (hZt x), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hL0 : 0 ≤ M * L := mul_nonneg hM.le (by linarith)
  have key : ∫⁻ x, Z x ∂Pn ≤ 2⁻¹ * ∫⁻ x, Z x ∂Pn +
      (ENNReal.ofReal (n * δ + 4 * (M * L)) + 2 * ∫⁻ x, ENNReal.ofReal (D x) ∂Pn) := by
    calc ∫⁻ x, Z x ∂Pn ≤ ENNReal.ofReal (n * δ) + 2 * ∫⁻ x, ∫⁻ e, indepSignedSup g (x, e) ∂rademacherMeasure n ∂Pn :=
          lintegral_iSup_sum_le_symm hm hint hδ0 hδ
      _ ≤ ENNReal.ofReal (n * δ) + 2 * ∫⁻ x, (4⁻¹ * Z x + ENNReal.ofReal (4 * (M * L) / 2) + ENNReal.ofReal (D x)) ∂Pn := by
          gcongr; exact hsym _
      _ = _ := by
          rw [lintegral_add_right _ hDm.ennreal_ofReal, lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hZm, mul_add, mul_add, ← mul_assoc,
            ENNReal.ofReal_add (by positivity) (by positivity)]
          have h4 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
              ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
          have h5 : 2 * ENNReal.ofReal (4 * (M * L) / 2) = ENNReal.ofReal (4 * (M * L)) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
          rw [h4, h5]; ring
  set I := ∫⁻ x, Z x ∂Pn
  have h2 : 2 * I ≤ I + 2 * (ENNReal.ofReal (n * δ + 4 * (M * L)) + 2 * ∫⁻ x, ENNReal.ofReal (D x) ∂Pn) := by
    refine (mul_le_mul_right key 2).trans (le_of_eq ?_)
    rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [two_mul] at h2
  refine ((ENNReal.add_le_add_iff_left hI).1 h2).trans (le_of_eq ?_)
  have h3 : 2 * ENNReal.ofReal (n * δ + 4 * (M * L)) = ENNReal.ofReal (2 * (n * δ) + 8 * (M * L)) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [mul_add, h3]
  ring

/-! ### Sums over points -/

/-- A class of functions that is **finitely partitioned** at every finite family of points: the index set splits into `N`
cells on which the sums of the absolute differences are at most `η` times the sum of the envelope `E`. This is a covering
condition in `L₁`, uniform over the discrete measures. -/
def UniformlyPartitioned {𝒳 : Type*} (d : T → 𝒳 → ℝ) (E : 𝒳 → ℝ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → 𝒳), ∃ c : T → Fin N, ∀ u v, c u = c v →
    ∑ i ∈ s, |d u (p i) - d v (p i)| ≤ η * ∑ i ∈ s, E (p i)

/-- **Sums of nonnegative functions over the active points of independent blocks.** Each block has points `pt x l`, some
of them active, and the measure of the active points is at most `Q`. -/
theorem lintegral_iSup_sum_points_le [Countable T] {𝒳 : Type*} [MeasurableSpace 𝒳] {n N : ℕ}
    {P : Fin n → Measure S} [∀ i, IsProbabilityMeasure (P i)] {Q : Measure 𝒳} [IsFiniteMeasure Q] {Λ : Type} [Fintype Λ] [Nonempty Λ] {pt : S → Λ → 𝒳} (hpt : ∀ l, Measurable fun x => pt x l)
    {act : Λ → Set S} (hact : ∀ l, MeasurableSet (act l))
    (hQ : ∀ i, ∀ g : 𝒳 → ℝ≥0∞, Measurable g → ∑ l, ∫⁻ x in act l, g (pt x l) ∂P i ≤ ∫⁻ x, g x ∂Q)
    {d : T → 𝒳 → ℝ} {E : 𝒳 → ℝ} (hd : ∀ t, Measurable (d t)) (hE : Measurable E) (hd0 : ∀ t x, 0 ≤ d t x)
    (hd1 : ∀ t x, d t x ≤ 1) (hE0 : ∀ x, 0 ≤ E x) (hE1 : ∀ x, E x ≤ 1) {δ η L : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ t, ∫ x, d t x ∂Q ≤ δ) (hη : 0 ≤ η) (hηδ : η * ∫ x, E x ∂Q ≤ δ) (hL : 1 + Real.log (2 * N) ≤ L)
    (hN : UniformlyPartitioned d E N η) :
    ∫⁻ x, ⨆ t, ENNReal.ofReal (∑ i, ∑ l, (act l).indicator (fun x => d t (pt x l)) (x i))
      ∂Measure.pi P ≤ ENNReal.ofReal (6 * (n * δ) + 8 * (Fintype.card Λ * L)) := by
  classical
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  have hcard : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  -- block functionals
  have hB : ∀ (g : 𝒳 → ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      Measurable (fun x => ∑ l, (act l).indicator (fun x => g (pt x l)) x) ∧
      (∀ x, 0 ≤ ∑ l, (act l).indicator (fun x => g (pt x l)) x) ∧
      (∀ x, ∑ l, (act l).indicator (fun x => g (pt x l)) x ≤ Fintype.card Λ) ∧
      ∀ i, ∫⁻ x, ENNReal.ofReal (∑ l, (act l).indicator (fun x => g (pt x l)) x) ∂P i ≤ ENNReal.ofReal (∫ x, g x ∂Q) := by
    intro g hg hg0 hg1
    have hi0 : ∀ l x, 0 ≤ (act l).indicator (fun x => g (pt x l)) x := fun l x => indicator_nonneg (fun _ _ => hg0 _) _
    have him : ∀ l, Measurable ((act l).indicator (fun x => g (pt x l))) := fun l => (hg.comp (hpt l)).indicator (hact l)
    refine ⟨Finset.measurable_sum _ fun l _ => him l, fun x => Finset.sum_nonneg fun l _ => hi0 l x, fun x => ?_, fun i => ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (indicator_le_self' (fun _ _ => hg0 _) x).trans (hg1 _)).trans (by simp)
    · have h2 : ∀ x, ENNReal.ofReal (∑ l, (act l).indicator (fun x => g (pt x l)) x) =
          ∑ l, (act l).indicator (fun x => ENNReal.ofReal (g (pt x l))) x := fun x => by
        rw [ENNReal.ofReal_sum_of_nonneg fun l _ => hi0 l x]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hx : x ∈ act l <;> simp [hx]
      simp only [h2]
      rw [lintegral_finsetSum _ fun l _ =>
        (show Measurable fun x => ENNReal.ofReal (g (pt x l)) from (hg.comp (hpt l)).ennreal_ofReal).indicator (hact l)]
      simp only [lintegral_indicator (hact _)]
      refine (hQ i _ hg.ennreal_ofReal).trans (le_of_eq ?_)
      exact (ofReal_integral_eq_lintegral_ofReal (.of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hg1 _)) (.of_forall hg0)).symm
  have hdB := fun t => hB (d t) (hd t) (hd0 t) (hd1 t)
  obtain ⟨hEm, hEn, hEb, hEi⟩ := hB E hE hE0 hE1
  set h : T → S → ℝ := fun t x => ∑ l, (act l).indicator (fun x => d t (pt x l)) x with hh
  set e : S → ℝ := fun x => ∑ l, (act l).indicator (fun x => E (pt x l)) x with he
  have hmean : ∀ i t, ∫ x, h t x ∂P i ≤ δ := fun i t => by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (hdB t).2.1) (hdB t).1.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hδ0 (((hdB t).2.2.2 i).trans (ENNReal.ofReal_le_ofReal (hδ t)))
  have hm : Measurable fun x : Fin n → S => η * ∑ i, e (x i) :=
    (Finset.measurable_sum _ fun i _ => hEm.comp (measurable_pi_apply i)).const_mul _
  have key := lintegral_iSup_sum_le_of_partition (P := P) (fun t => (hdB t).1) hcard (fun t => (hdB t).2.1)
    (fun t => (hdB t).2.2.1) hδ0 hmean hL hm fun x => by
      obtain ⟨c, hc⟩ := hN (Fin n × Λ) (Finset.univ.filter fun k => x k.1 ∈ act k.2) fun k => pt (x k.1) k.2
      refine ⟨c, fun u v huv => ?_⟩
      have h3 : ∀ g : 𝒳 → ℝ, ∑ i, ∑ l, (act l).indicator (fun x => g (pt x l)) (x i) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n × Λ => x k.1 ∈ act k.2), g (pt (x k.1) k.2) := fun g => by
        rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by simp only [indicator_apply]
      refine le_trans ?_ ((hc u v huv).trans (le_of_eq (by rw [h3 E])))
      rw [← h3 fun y => |d u y - d v y|]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)
      by_cases hx : x i ∈ act l <;> simp [hx]
  refine key.trans ?_
  have hD : ∫⁻ x, ENNReal.ofReal (η * ∑ i, e (x i)) ∂Measure.pi P ≤ ENNReal.ofReal (n * δ) := by
    have h4 : ∀ x : Fin n → S, ENNReal.ofReal (η * ∑ i, e (x i)) = ENNReal.ofReal η * ∑ i, ENNReal.ofReal (e (x i)) :=
      fun x => by rw [ENNReal.ofReal_mul hη, ENNReal.ofReal_sum_of_nonneg fun i _ => hEn _]
    have h5 : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal (e (x i)) ∂Measure.pi P = ∫⁻ x, ENNReal.ofReal (e x) ∂P i :=
      fun i => (measurePreserving_eval P i).lintegral_comp hEm.ennreal_ofReal
    have h6 : ∀ i : Fin n, Measurable fun x : Fin n → S => ENNReal.ofReal (e (x i)) := fun i =>
      (hEm.comp (measurable_pi_apply i)).ennreal_ofReal
    simp only [h4]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => h6 i), lintegral_finsetSum _ fun i _ => h6 i]
    simp only [h5]
    calc ENNReal.ofReal η * ∑ i, ∫⁻ x, ENNReal.ofReal (e x) ∂P i
        ≤ ENNReal.ofReal η * ∑ _i : Fin n, ENNReal.ofReal (∫ x, E x ∂Q) := by gcongr with i; exact hEi i
      _ = ENNReal.ofReal (n * (η * ∫ x, E x ∂Q)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hη]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure (P ⟨0, hn⟩)
  have hnδ : 0 ≤ n * δ := by positivity
  have hL0 : 0 ≤ L := by
    obtain ⟨c, -⟩ := hN PUnit ∅ fun _ => pt (Classical.choice hS) (Classical.arbitrary Λ)
    have : (1 : ℝ) ≤ N := by exact_mod_cast (c (Classical.arbitrary T)).pos
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * N by linarith)]
  refine (add_le_add le_rfl (mul_le_mul_right hD 4)).trans ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end DependentEmpiricalProcess
