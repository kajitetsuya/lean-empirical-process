/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Bracketing.L2Bounded
import EmpiricalProcess.Bracketing.L2Truncation

/-!
# The bracketing central limit theorem

van der Vaart and Wellner (2023), Theorem 2.5.6 (p. 194): a class `𝓕` of measurable functions
with finite `L₂(P)` bracketing integral is `P`-Donsker. Formalized here are the ingredients of
the Donsker property in the form of p. 139 (Theorem 1.5.7 with the `L₂(P)` semimetric):
* a square-integrable envelope, so `𝓕 ⊆ L₂(P)` (`exists_envelope_of_l2BracketingIntegral_ne_top`);
* total boundedness of `𝓕` in `L₂(P)` (`exists_finite_net_of_l2BracketingIntegral_ne_top`);
* asymptotic equicontinuity in the `L₂(P)` form (`eventually_measure_empProc_le_of_l2Bracketing`),
  on the product space and for an i.i.d. sample on a general probability space.
Weak convergence in `ℓ^∞(𝓕)` itself (Theorem 1.5.7 and the finite-dimensional central limit
theorem) is not formalized. No measurability of the class beyond measurability of its members
is needed; probabilities of non-measurable events are outer probabilities.

The `L₂(P)` form is the one of the criterion on p. 139 (Theorem 1.5.7 with the `L₂(P)`
semimetric; footnote ‡ there allows `𝓕_δ` to be defined with `L₂(P)` instead of `ρ_P`): `𝓕` is
Donsker iff it is totally bounded in `L₂(P)` and asymptotically equicontinuous. Since
`ρ_P ≤ ‖·‖_{P,2}`, the event here is smaller than that of the `ρ_P` display (2.1.8), so the
statement does not by itself give the `ρ_P` form.

The proof is not the book's (which goes through Theorem 2.5.8 and a chaining argument with
`L_{2,∞}` brackets and Bernstein's inequality). It truncates each difference `f − g` once, at
the level `2G ≤ K = a√n`, `G` an envelope built from a finite bracket cover: the truncated part,
rescaled into `[−1/2, 1/2]`, is handled by Theorem 2.14.17′ for uniformly bounded classes
(`outerLIntegral_empProcSup_le_l2Bracketing_of_bounded`, derived from Theorem 2.14.18′), and the
tail by
`E*‖𝔾ₙ h 1{2G > K}‖ ≤ 2√n P(2G 1{2G > a√n}) → 0`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

theorem empProc_const_mul (r : ℝ) (h : 𝒳 → ℝ) {n : ℕ} (y : Fin n → 𝒳) :
    empProc P (fun z => r * h z) y = r * empProc P h y := by
  simp only [empProc, integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A function dominated by `q ≥ 0` has `|𝔾ₙ t| ≤ √n (ℙₙ q + P q)`. -/
theorem ofReal_abs_empProc_le [IsProbabilityMeasure P] {t q : 𝒳 → ℝ} (hti : Integrable t P)
    (hqi : Integrable q P) (htq : ∀ z, |t z| ≤ q z) {n : ℕ} (y : Fin n → 𝒳) :
    ENNReal.ofReal |empProc P t y| ≤ ENNReal.ofReal (Real.sqrt n) *
      ((n : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (q (y i)) + ∫⁻ z, ENNReal.ofReal (q z) ∂P) := by
  have hq0 : ∀ z, 0 ≤ q z := fun z => (abs_nonneg _).trans (htq z)
  have hmean : |(n : ℝ)⁻¹ * ∑ i, t (y i)| ≤ (n : ℝ)⁻¹ * ∑ i, q (y i) := by
    rw [abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => htq (y i))) (by positivity)
  have hint : |∫ z, t z ∂P| ≤ ∫ z, q z ∂P := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hti.norm hqi fun z => by simpa [Real.norm_eq_abs] using htq z)
  have hreal : |empProc P t y| ≤ Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, q (y i) + ∫ z, q z ∂P) := by
    rw [empProc_eq_sqrt_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hmean hint))
      (Real.sqrt_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  have hs : 0 ≤ (n : ℝ)⁻¹ * ∑ i, q (y i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hq0 _)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add hs (integral_nonneg hq0),
    ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hq0)]
  congr 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun i _ => hq0 _]

omit [MeasurableSpace 𝒳] in
/-- `ofReal (1{K < 2G} 2G) = 1{K < 2G} ofReal (2G)`. -/
theorem ofReal_indicator_two_mul (G : 𝒳 → ℝ) (K : ℝ) (z : 𝒳) :
    ENNReal.ofReal ({z | K < 2 * G z}.indicator (fun z => 2 * G z) z) =
      {z | K < 2 * G z}.indicator (fun z => ENNReal.ofReal (2 * G z)) z := by
  by_cases hz : K < 2 * G z
  · rw [indicator_of_mem (show z ∈ {z | K < 2 * G z} from hz),
      indicator_of_mem (show z ∈ {z | K < 2 * G z} from hz)]
  · rw [indicator_of_notMem (show z ∉ {z | K < 2 * G z} from hz),
      indicator_of_notMem (show z ∉ {z | K < 2 * G z} from hz), ENNReal.ofReal_zero]

/-- **The bracketing central limit theorem, asymptotic equicontinuity** (van der Vaart and
Wellner 2023, Theorem 2.5.6, p. 194; asymptotic equicontinuity as on p. 139, with `𝓕_δ`
defined through the `L₂(P)` norm): if
`𝓕` consists of measurable functions and `J_[](1, 𝓕, L₂(P)) < ∞`, then for every `x > 0` and
`η > 0` there is `δ > 0` such that, for all large `n`,
`P*ⁿ(∃ f, g ∈ 𝓕 : ‖f − g‖_{P,2} < δ, |𝔾ₙ(f − g)| > x) ≤ η`. -/
theorem eventually_measure_empProc_le_of_l2Bracketing (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f) (hJ : l2BracketingIntegral P 1 F ≠ ⊤)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ∃ f ∈ F, ∃ g ∈ F,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (f - g) y|} ≤ η := by
  by_cases hηt : η = ⊤
  · exact ⟨1, one_pos, Eventually.of_forall fun n => hηt ▸ le_top⟩
  have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηt
  set ε := η.toReal * x with hεdef
  have hε : 0 < ε := mul_pos hηr hx
  -- the envelope
  obtain ⟨G, hGm, hG0, hG2, hFG⟩ := exists_envelope_of_l2BracketingNumber_ne_top (P := P)
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) one_pos hJ one_pos)
  have hdiff : ∀ f ∈ F, ∀ g ∈ F, ∀ z, |(f - g) z| ≤ 2 * G z := fun f hf g hg z => by
    have h1 := hFG f hf z
    have h2 := hFG g hg z
    calc |(f - g) z| = |f z - g z| := rfl
      _ ≤ |f z| + |g z| := abs_sub _ _
      _ ≤ 2 * G z := by linarith
  set k : ℝ := 2 * Real.sqrt 2 with hkdef
  have hk : 0 < k := by positivity
  -- the radius `δ`
  have hlim := tendsto_bracketingIntegral_zero (adm := L2Admissible P) (size := l2BracketSize P)
    hJ one_pos
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (480 * k)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ, hJδ, hδ0⟩ := ((hlim.eventually (gt_mem_nhds hpos)).and
    self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  set J := l2BracketingIntegral P δ F with hJdef
  have hJδ' : J < ENNReal.ofReal (ε / (480 * k)) := hJδ
  have hJne : J ≠ ⊤ := ne_top_of_lt hJδ'
  set Jr := J.toReal with hJrdef
  have hJr0 : 0 ≤ Jr := ENNReal.toReal_nonneg
  have hJeq : J = ENNReal.ofReal Jr := (ENNReal.ofReal_toReal hJne).symm
  have hJr : Jr ≤ ε / (480 * k) := by
    have := hJδ'.le
    rw [hJeq] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  set a : ℝ := δ ^ 2 / (2 * k * (Jr + 1)) with hadef
  have ha : 0 < a := by positivity
  refine ⟨δ, hδ0, ?_⟩
  have htail := tendsto_sqrt_mul_lintegral_tail (P := P) (hGm.const_mul 2) (hG2.const_mul 2) ha
  beta_reduce at htail
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 htail) (ENNReal.ofReal (ε / 4))
    (ENNReal.ofReal_pos.2 (by positivity)), eventually_gt_atTop 0] with n hn hn0
  set Pn := Measure.pi fun _ : Fin n => P with hPn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  set K := a * Real.sqrt n with hKdef
  have hK : 0 < K := mul_pos ha hsn
  set c := (2 * K)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  set H := truncLow G K '' closeDiffs P F δ with hHdef
  have hsetm : MeasurableSet {z | K < 2 * G z} := measurableSet_lt measurable_const
    (hGm.const_mul 2)
  set qE : 𝒳 → ℝ≥0∞ := {z | K < 2 * G z}.indicator (fun z => ENNReal.ofReal (2 * G z))
    with hqEdef
  have hqEm : Measurable qE :=
    (ENNReal.measurable_ofReal.comp (hGm.const_mul 2)).indicator hsetm
  set Bd : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt n) *
    ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) + ∫⁻ z, qE z ∂P) with hBddef
  set M : (Fin n → 𝒳) → ℝ≥0∞ := fun y => ⨆ h ∈ closeDiffs P F δ,
    ENNReal.ofReal |empProc P h y| with hMdef
  have hmemCD : ∀ h ∈ closeDiffs P F δ, Measurable h ∧ (∀ z, |h z| ≤ 2 * G z) ∧
      eLpNorm h 2 P < ENNReal.ofReal δ := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2, hp3⟩ := hp
    exact ⟨(hFm _ hp1).sub (hFm _ hp2), hdiff _ hp1 _ hp2, hp3⟩
  have hG1 : Integrable (fun z => 2 * G z) P := (hG2.const_mul 2).integrable one_le_two
  have hqI : Integrable ({z | K < 2 * G z}.indicator (fun z => 2 * G z)) P :=
    hG1.indicator hsetm
  -- the pointwise decomposition
  have hMle : ∀ y, M y ≤ ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y := by
    intro y
    refine iSup₂_le fun h hh => ?_
    obtain ⟨hhm, hhb, -⟩ := hmemCD h hh
    have hlow_i : Integrable (truncLow G K h) P :=
      (integrable_const (1 / 2 : ℝ)).mono' (measurable_truncLow hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncLow_le hK hhb z)
    have hhigh_i : Integrable (truncHigh G K h) P :=
      hqI.mono' (measurable_truncHigh hGm K hhm).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_truncHigh_le hhb z)
    have hsplit : empProc P h y =
        2 * K * empProc P (truncLow G K h) y + empProc P (truncHigh G K h) y := by
      have : h = (fun z => 2 * K * truncLow G K h z) + truncHigh G K h := by
        funext z
        simp only [Pi.add_apply]
        exact (truncLow_add_truncHigh G hK h z).symm
      rw [empProc_congr P this y, empProc_add P (hlow_i.const_mul _) hhigh_i,
        empProc_const_mul]
    have hlow : ENNReal.ofReal |empProc P (truncLow G K h) y| ≤ empProcSup P H y :=
      le_iSup₂_of_le (truncLow G K h) (mem_image_of_mem _ hh) le_rfl
    have hhigh : ENNReal.ofReal |empProc P (truncHigh G K h) y| ≤ Bd y := by
      refine (ofReal_abs_empProc_le hhigh_i hqI (fun z => abs_truncHigh_le hhb z) y).trans
        (le_of_eq ?_)
      simp only [hBddef, hqEdef, ofReal_indicator_two_mul]
    rw [hsplit]
    calc ENNReal.ofReal |2 * K * empProc P (truncLow G K h) y + empProc P (truncHigh G K h) y|
        ≤ ENNReal.ofReal (2 * K * |empProc P (truncLow G K h) y| +
            |empProc P (truncHigh G K h) y|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans (le_of_eq ?_))
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * K)]
      _ = ENNReal.ofReal (2 * K) * ENNReal.ofReal |empProc P (truncLow G K h) y| +
            ENNReal.ofReal |empProc P (truncHigh G K h) y| := by
          rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _),
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y :=
          add_le_add (mul_le_mul_of_nonneg_left hlow zero_le) hhigh
  -- the truncated part
  have hHb : ∀ h' ∈ H, Measurable h' ∧ (∀ z, |h' z| ≤ 1 / 2) ∧
      eLpNorm h' 2 P ≤ ENNReal.ofReal (c * δ) := by
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hhm, hhb, hhδ⟩ := hmemCD h hh
    refine ⟨measurable_truncLow hGm K hhm, abs_truncLow_le hK hhb, ?_⟩
    calc eLpNorm (truncLow G K h) 2 P ≤ ENNReal.ofReal c * eLpNorm h 2 P :=
          eLpNorm_truncLow_le hGm hK hhm
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal δ := mul_le_mul_of_nonneg_left hhδ.le zero_le
      _ = ENNReal.ofReal (c * δ) := (ENNReal.ofReal_mul hc.le).symm
  have hA := outerLIntegral_empProcSup_le_l2Bracketing_of_bounded P H hn0 (mul_pos hc hδ0) hHb
  have hsub : H ⊆ truncDiffs G K F := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hp1, hp2, -⟩ := hp
    exact ⟨p, Set.mem_prod.2 ⟨hp1, hp2⟩, rfl⟩
  have hJH : l2BracketingIntegral P (c * δ) H ≤ ENNReal.ofReal (k * c * Jr) := by
    calc l2BracketingIntegral P (c * δ) H ≤ l2BracketingIntegral P (c * δ) (truncDiffs G K F) :=
          bracketingIntegral_mono_set (adm := L2Admissible P) (size := l2BracketSize P) hsub
      _ ≤ ENNReal.ofReal (2 * Real.sqrt 2 * c) * J :=
          l2BracketingIntegral_truncDiffs_le hGm hK F hδ0
      _ = ENNReal.ofReal (k * c * Jr) := by
          rw [hJeq, ← ENNReal.ofReal_mul (by positivity)]
  set A := k * c * Jr with hAdef
  set D := (c * δ) ^ 2 * Real.sqrt n with hDdef
  have hD : 0 < D := by positivity
  have hSH : outerLIntegral Pn (empProcSup P H) ≤
      ((120 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal A * (1 + ENNReal.ofReal A / ENNReal.ofReal D) :=
    hA.trans (by gcongr)
  have h120 : ((120 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 120 := by norm_num
  have hreal : 2 * K * (120 * A * (1 + A / D)) ≤ ε / 2 := by
    have e1 : 2 * K * A = k * Jr := by
      rw [hAdef, hcdef]; field_simp
    have e2 : A / D = Jr / (Jr + 1) := by
      rw [hAdef, hDdef, hcdef, hKdef, hadef]
      have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      field_simp
    have e3 : Jr / (Jr + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have : 2 * K * (120 * A * (1 + A / D)) = 120 * (k * Jr) * (1 + Jr / (Jr + 1)) := by
      rw [← e1, e2]; ring
    rw [this]
    have h4 : Jr * (480 * k) ≤ ε := (le_div_iff₀ (by positivity)).1 hJr
    have h5 : 120 * (k * Jr) * (1 + Jr / (Jr + 1)) ≤ 120 * (k * Jr) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmain : ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup P H) ≤
      ENNReal.ofReal (ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hSH zero_le).trans (le_of_eq_of_le ?_
      (ENNReal.ofReal_le_ofReal hreal))
    rw [h120, ← ENNReal.ofReal_div_of_pos hD, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  -- the tail
  have hBdm : Measurable Bd :=
    measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hqEm.comp (measurable_pi_apply i))).add measurable_const)
  have hBd : ∫⁻ y, Bd y ∂Pn ≤ ENNReal.ofReal (ε / 2) := by
    have hm : Measurable fun y : Fin n → 𝒳 => (n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) :=
      measurable_const.mul (Finset.measurable_sum _ fun i _ => hqEm.comp (measurable_pi_apply i))
    have hcalc : ∫⁻ y, Bd y ∂Pn = 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂P) := by
      show ∫⁻ y, ENNReal.ofReal (Real.sqrt n) * ((n : ℝ≥0∞)⁻¹ * ∑ i, qE (y i) +
          ∫⁻ z, qE z ∂P) ∂Pn = _
      rw [lintegral_const_mul _ (hm.add_const _),
        lintegral_add_right _ measurable_const, lintegral_pi_mean P hqEm hn0, lintegral_const,
        measure_univ, mul_one]
      ring
    rw [hcalc]
    calc 2 * (ENNReal.ofReal (Real.sqrt n) * ∫⁻ z, qE z ∂P) ≤ 2 * ENNReal.ofReal (ε / 4) :=
          mul_le_mul_of_nonneg_left hn zero_le
      _ = ENNReal.ofReal (ε / 2) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
          ring_nf
  have hMout : outerLIntegral Pn M ≤ ENNReal.ofReal ε := by
    calc outerLIntegral Pn M
        ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup P H y + Bd y) :=
          outerLIntegral_mono hMle
      _ ≤ outerLIntegral Pn (fun y => ENNReal.ofReal (2 * K) * empProcSup P H y) +
            outerLIntegral Pn Bd := outerLIntegral_add_le _ _
      _ ≤ ENNReal.ofReal (2 * K) * outerLIntegral Pn (empProcSup P H) + ∫⁻ y, Bd y ∂Pn :=
          add_le_add (outerLIntegral_const_mul_le _ _)
            (le_of_eq (outerLIntegral_of_measurable hBdm))
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hmain hBd
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  -- Markov's inequality
  calc Pn {y | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧
        x < |empProc P (f - g) y|}
      ≤ Pn {y | ENNReal.ofReal x < M y} := by
        refine measure_mono fun y hy => ?_
        obtain ⟨f, hf, g, hg, hfg, hxfg⟩ := hy
        show ENNReal.ofReal x < M y
        have hmem : f - g ∈ closeDiffs P F δ :=
          Set.mem_image_of_mem (fun p => p.1 - p.2)
            (show (f, g) ∈ closePairs P F δ by
              simp only [closePairs, Set.mem_ofPred_eq]; exact ⟨hf, hg, hfg⟩)
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hx.trans hxfg)).2 hxfg)
          (le_iSup₂_of_le (f - g) hmem le_rfl)
    _ ≤ outerLIntegral Pn M / ENNReal.ofReal x :=
        measure_lt_le_outerLIntegral_div Pn M (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ε / ENNReal.ofReal x := by gcongr
    _ = η := by
        rw [← ENNReal.ofReal_div_of_pos hx, hεdef, mul_div_cancel_right₀ _ hx.ne',
          ENNReal.ofReal_toReal hηt]

/-- **The envelope** under the bracketing condition (p. 194): `𝓕` has a measurable,
nonnegative, square-integrable envelope; in particular `𝓕 ⊆ L₂(P)`. -/
theorem exists_envelope_of_l2BracketingIntegral_ne_top {F : Set (𝒳 → ℝ)}
    (hJ : l2BracketingIntegral P 1 F ≠ ⊤) :
    ∃ G : 𝒳 → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧ MemLp G 2 P ∧ ∀ f ∈ F, ∀ z, |f z| ≤ G z :=
  exists_envelope_of_l2BracketingNumber_ne_top
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) one_pos hJ one_pos)

/-- **Total boundedness** under the bracketing condition: for every `ε > 0` there is a finite
`ε`-net of `𝓕` in `L₂(P)` consisting of members of `𝓕`. -/
theorem exists_finite_net_of_l2BracketingIntegral_ne_top {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) (hJ : l2BracketingIntegral P 1 F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (𝒳 → ℝ), (S : Set (𝒳 → ℝ)) ⊆ F ∧
      ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) 2 P < ENNReal.ofReal ε :=
  exists_finite_net_of_l2BracketingNumber_ne_top hFm
    (bracketingNumber_ne_top_of_bracketingIntegral_ne_top (adm := L2Admissible P)
      (size := l2BracketSize P) one_pos hJ hε)

/-- **Theorem 2.5.6 for an i.i.d. sample on a general probability space**: the conclusion of
`eventually_measure_empProc_le_of_l2Bracketing` for `Xᵢ` i.i.d. with law `P = μ ∘ X₀⁻¹`, the
probability on the left being the outer measure. -/
theorem eventually_measure_empProc_le_of_l2Bracketing_sample {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f) (hJ : l2BracketingIntegral (μ.map (X 0)) 1 F ≠ ⊤)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η := by
  have : IsProbabilityMeasure (μ.map (X 0)) := inferInstance
  obtain ⟨δ, hδ, hev⟩ := eventually_measure_empProc_le_of_l2Bracketing (μ.map (X 0)) hFm hJ hx hη
  exact ⟨δ, hδ, hev.mono fun n hn => (measure_sample_preimage_le μ X hX hind hid n _).trans hn⟩

/-! ### The book's form of the bracketing condition -/

/-- The integrand `√(log N)` of (2.5.5): `⊤` for `N = ⊤`, and `0` for `N = 0` (as for `N = 1`,
since `Real.log 0 = 0`). Integrating over `Ioi 0` gives the book's `∫₀^∞`. -/
noncomputable def sqrtLogIntegrand (N : ℕ∞) : ℝ≥0∞ :=
  if N = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log (N.toNat : ℝ)))

theorem entropyIntegrand_le_one_add_sqrtLogIntegrand (N : ℕ∞) :
    entropyIntegrand N ≤ 1 + sqrtLogIntegrand N := by
  by_cases hN : N = ⊤
  · simp [entropyIntegrand, sqrtLogIntegrand, hN]
  simp only [entropyIntegrand, sqrtLogIntegrand, hN, ite_false]
  have hlog : 0 ≤ Real.log (N.toNat : ℝ) := Real.log_natCast_nonneg _
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩)
  have := Real.sq_sqrt hlog
  nlinarith [Real.sqrt_nonneg (Real.log (N.toNat : ℝ))]

/-- The bracketing condition (2.5.5) of Theorem 2.5.6 (p. 194),
`∫₀^∞ √(log N_[](ε, 𝓕, L₂(P))) dε < ∞`, implies `J_[](1, 𝓕, L₂(P)) < ∞`. -/
theorem l2BracketingIntegral_one_ne_top_of_sqrtLog {F : Set (𝒳 → ℝ)}
    (h : ∫⁻ ε in Ioi 0, sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F) ≠ ⊤) :
    l2BracketingIntegral P 1 F ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩) ?_
  calc l2BracketingIntegral P 1 F
      ≤ ∫⁻ ε in Ioc 0 1, (1 + sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F)) :=
        lintegral_mono fun ε => entropyIntegrand_le_one_add_sqrtLogIntegrand _
    _ = (∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞)) +
          ∫⁻ ε in Ioc 0 1, sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F) :=
        lintegral_add_left measurable_const _
    _ ≤ 1 + ∫⁻ ε in Ioi 0, sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F) := by
        refine add_le_add (le_of_eq ?_) (lintegral_mono_set Ioc_subset_Ioi_self)
        simp

/-- **Theorem 2.5.6 (Donsker), asymptotic equicontinuity, under (2.5.5)** (p. 194). -/
theorem eventually_measure_empProc_le_of_sqrtLog (P : Measure 𝒳) [IsProbabilityMeasure P]
    {F : Set (𝒳 → ℝ)} (hFm : ∀ f ∈ F, Measurable f)
    (h : ∫⁻ ε in Ioi 0, sqrtLogIntegrand (l2BracketingNumber P (ENNReal.ofReal ε) F) ≠ ⊤)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n => P) {y | ∃ f ∈ F, ∃ g ∈ F,
        eLpNorm (f - g) 2 P < ENNReal.ofReal δ ∧ x < |empProc P (f - g) y|} ≤ η :=
  eventually_measure_empProc_le_of_l2Bracketing P hFm (l2BracketingIntegral_one_ne_top_of_sqrtLog h)
    hx hη

/-- **Theorem 2.5.6 under (2.5.5) for an i.i.d. sample on a general probability space.** -/
theorem eventually_measure_empProc_le_of_sqrtLog_sample {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {F : Set (𝒳 → ℝ)}
    (hFm : ∀ f ∈ F, Measurable f)
    (h : ∫⁻ ε in Ioi 0,
      sqrtLogIntegrand (l2BracketingNumber (μ.map (X 0)) (ENNReal.ofReal ε) F) ≠ ⊤)
    {x : ℝ} (hx : 0 < x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ {ω | ∃ f ∈ F, ∃ g ∈ F, eLpNorm (f - g) 2 (μ.map (X 0)) < ENNReal.ofReal δ ∧
        x < |empProc (μ.map (X 0)) (f - g) (fun i : Fin n => X i ω)|} ≤ η :=
  eventually_measure_empProc_le_of_l2Bracketing_sample μ X hX hind hid hFm
    (l2BracketingIntegral_one_ne_top_of_sqrtLog h) hx hη

end EmpiricalProcess
