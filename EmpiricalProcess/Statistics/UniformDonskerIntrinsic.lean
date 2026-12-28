/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformGaussianExpectation
import EmpiricalProcess.Statistics.UniformDonskerLimits
import EmpiricalProcess.Donsker.PreGaussianDonsker

/-!
# Constructed uniform limits at the intrinsic source metric

Theorem 2.8.2 of van der Vaart and Wellner (2023), pp. 259–261, uses the
standard-deviation semimetric. Uniform intrinsic nets are refined by one fixed
finite scalar grid for the bounded population means, giving finite L2 nets.
The original intrinsic empirical modulus is then transferred to the constructed
bridge laws before applying the Gaussian probability-to-expectation bound.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem exists_scalar_grid (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ G : Finset ℝ, ∀ x : ℝ, |x| ≤ C → ∃ y ∈ G, |x - y| < r := by
  classical
  obtain ⟨G, hG, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_Icc : IsCompact (Icc (-C) C)).totallyBounded r hr
  refine ⟨hG.toFinset, fun x hx => ?_⟩
  have hxc : x ∈ Icc (-C) C := abs_le.1 hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hxc)
  exact ⟨y, hG.mem_toFinset.2 hy, by simpa only [Metric.mem_ball, Real.dist_eq] using hxy⟩

private theorem uniform_nets_of_centered_and_means {I A : Type*}
    (F : Set A) (ρ d : I → A → A → ℝ≥0∞) (m : I → A → ℝ) {C : ℝ}
    (hmean : ∀ i, ∀ a ∈ F, |m i a| ≤ C)
    (htri : ∀ i a b c, ρ i a c ≤ ρ i a b + ρ i c b)
    (hdom : ∀ i a b, d i a b ≤ ρ i a b + ‖m i a - m i b‖ₑ)
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset A,
      S.card ≤ N ∧ (S : Set A) ⊆ F ∧ ∀ a ∈ F, ∃ b ∈ S, ρ i a b < ENNReal.ofReal r) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset A,
      S.card ≤ N ∧ (S : Set A) ⊆ F ∧ ∀ a ∈ F, ∃ b ∈ S, d i a b < ENNReal.ofReal r := by
  classical
  intro r hr
  obtain ⟨N, hN⟩ := hnet (r / 8) (by positivity)
  choose S hSc hSF hSnet using hN
  obtain ⟨G, hG⟩ := exists_scalar_grid C (r := r / 8) (by positivity)
  let cell (i : I) (a : A) (u : ℝ) : Set A :=
    {b | b ∈ F ∧ ρ i b a < ENNReal.ofReal (r / 8) ∧ |m i b - u| < r / 8}
  let rep (i : I) (a : A) (u : ℝ) : A :=
    if h : (cell i a u).Nonempty then h.some else a
  have hrep : ∀ i a u, (cell i a u).Nonempty → rep i a u ∈ cell i a u := by
    intro i a u h
    simp only [rep, dite_eq_left h]
    exact h.some_mem
  refine ⟨N * G.card, fun i => ?_⟩
  let R : Finset A := ((S i).product G).image fun p => rep i p.1 p.2
  refine ⟨R, ?_, ?_, fun a ha => ?_⟩
  · calc R.card ≤ ((S i).product G).card := Finset.card_image_le
      _ = (S i).card * G.card := Finset.card_product _ _
      _ ≤ N * G.card := Nat.mul_le_mul_right G.card (hSc i)
  · intro a ha
    obtain ⟨⟨b, u⟩, hbu, rfl⟩ := Finset.mem_image.1 ha
    have hbF := hSF i (Finset.mem_product.1 hbu).1
    by_cases hc : (cell i b u).Nonempty
    · exact (hrep i b u hc).1
    · simpa only [rep, dite_eq_right hc] using hbF
  · obtain ⟨b, hb, hab⟩ := hSnet i a ha
    obtain ⟨u, hu, hau⟩ := hG (m i a) (hmean i a ha)
    have hc : (cell i b u).Nonempty := ⟨a, ha, hab, hau⟩
    have hru := hrep i b u hc
    refine ⟨rep i b u, Finset.mem_image.2 ⟨(b, u), Finset.mem_product.2 ⟨hb, hu⟩, rfl⟩, ?_⟩
    have hρ : ρ i a (rep i b u) ≤ ENNReal.ofReal (r / 4) := by
      calc ρ i a (rep i b u) ≤ ρ i a b + ρ i (rep i b u) b := htri i a b _
        _ ≤ ENNReal.ofReal (r / 8) + ENNReal.ofReal (r / 8) :=
          add_le_add hab.le hru.2.1.le
        _ = ENNReal.ofReal (r / 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hm : |m i a - m i (rep i b u)| ≤ r / 4 := by
      have h := abs_sub_le (m i a) u (m i (rep i b u))
      rw [abs_sub_comm u (m i (rep i b u))] at h
      linarith [hru.2.2]
    calc d i a (rep i b u) ≤ ρ i a (rep i b u) + ‖m i a - m i (rep i b u)‖ₑ :=
        hdom i a _
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact add_le_add hρ (ENNReal.ofReal_le_ofReal hm)
      _ = ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)

variable {𝒳 I : Type*} [MeasurableSpace 𝒳]
    {P : I → Measure 𝒳} [∀ i, IsProbabilityMeasure (P i)]

private theorem uniform_l2_nets_of_intrinsic {𝓕 : Set (𝒳 → ℝ)}
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F)
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, centeredL2Dist (P i) f g < ENNReal.ofReal r) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r := by
  obtain ⟨C, -, hC⟩ := hSI.exists_abs_integral_le hFm hF0
  exact uniform_nets_of_centered_and_means 𝓕 (fun i => centeredL2Dist (P i))
    (fun i f g => eLpNorm (f - g) 2 (P i)) (fun i f => ∫ z, f z ∂P i)
    (fun i f hf => (hC i).2 f (hF f hf))
    (fun i f g h => centeredL2Dist_triangle f g h)
    (fun i f g => eLpNorm_sub_le_centeredL2Dist f g) hnet

private theorem members_memLp_of_uniformSI {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (hSI : IsUniformlySqIntegrable P F) :
    ∀ i, ∀ f ∈ 𝓕, MemLp f 2 (P i) := by
  obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  exact fun i f hf => (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
    (eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable
      (hF f hf)).trans_lt (hB i).1.eLpNorm_lt_top

private theorem empirical_l2_event_to_intrinsic (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    {𝓕 : Set (𝒳 → ℝ)} (hmem : ∀ f ∈ 𝓕, MemLp f 2 Q) {x δ : ℝ} (hx : 0 < x)
    {n : ℕ} (y : Fin n → 𝒳) (hy : ENNReal.ofReal x < empModulus Q 𝓕 (δ / 2) y) :
    ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist Q f g < ENNReal.ofReal δ ∧
      x < |empProc Q (f - g) y| := by
  simp only [empModulus, lt_iSup_iff] at hy
  obtain ⟨f, hf, g, hg, hfg, hGn⟩ := hy
  refine ⟨f, hf, g, hg, ?_, ?_⟩
  · refine (centeredL2Dist_le (hmem f hf) (hmem g hg)).trans_lt ?_
    have h := ENNReal.mul_lt_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hfg
    have hs : 2 * eLpNorm (f - g) 2 Q < 2 * ENNReal.ofReal (δ / 2) := by
      simpa only [mul_comm] using h
    have he : (2 : ℝ≥0∞) * ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rwa [he] at hs
  · rw [Real.eNorm_eq_ofReal_abs] at hGn
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hGn

private theorem uniform_l2_aec_of_intrinsic {𝓕 : Set (𝒳 → ℝ)}
    (hmem : ∀ i, ∀ f ∈ 𝓕, MemLp f 2 (P i))
    (hAEC : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist (P i) f g < ENNReal.ofReal δ ∧
          x < |empProc (P i) (f - g) y|} ≤ η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ENNReal.ofReal x < empModulus (P i) 𝓕 δ y} ≤ η := by
  intro x hx η hη
  obtain ⟨δ, hδ, hev⟩ := hAEC x hx η hη
  refine ⟨δ / 2, by positivity, hev.mono fun n hn i => ?_⟩
  have hsub : {y : Fin n → 𝒳 | ENNReal.ofReal x < empModulus (P i) 𝓕 (δ / 2) y} ⊆
      {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist (P i) f g < ENNReal.ofReal δ ∧
        x < |empProc (P i) (f - g) y|} := by
    intro y hy
    exact empirical_l2_event_to_intrinsic (P i) (𝓕 := 𝓕) (x := x) (δ := δ)
      (hmem i) hx y hy
  exact (measure_mono hsub).trans (hn i)

private theorem centeredL2Dist_toReal_sq (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    (centeredL2Dist Q f g).toReal ^ 2 = Var[f - g; Q] := by
  have hc : MemLp (fun x => (f - g) x - ∫ z, (f - g) z ∂Q) 2 Q :=
    (hf.sub hg).sub (memLp_const _)
  have he : centeredL2Dist Q f g =
      eLpNorm (fun x => (f - g) x - ∫ z, (f - g) z ∂Q) 2 Q := by
    unfold centeredL2Dist
    have hi : (∫ z, (f - g) z ∂Q) = (∫ z, f z ∂Q) - ∫ z, g z ∂Q := by
      simpa only [Pi.sub_apply] using
        integral_sub (hf.integrable one_le_two) (hg.integrable one_le_two)
    rw [hi]
    rfl
  rw [he, eLpNorm_two_toReal_eq_sqrt hc, Real.sq_sqrt
    (integral_nonneg fun x => sq_nonneg ((f - g) x - ∫ z, (f - g) z ∂Q))]
  exact (variance_eq_integral (hf.sub hg).aemeasurable).symm

private theorem bridge_coord_first_moment_le {T : Type*}
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] {f : T → 𝒳 → ℝ}
    (hmem : ∀ t, MemLp (f t) 2 Q) {B : ℝ}
    (hB : ∀ t, ∫ x, f t x ^ 2 ∂Q ≤ B) {ν : Measure (LInf T)}
    (hG : IsCenteredGaussianProcess (fun t (z : LInf T) => z t)
      (fun s t => cov[f s, f t; Q]) ν) (t : T) :
    ∫ z : LInf T, |z t| ∂ν ≤ 1 + B := by
  have : IsProbabilityMeasure ν := hG.isGaussianProcess.isProbabilityMeasure
  have hm := (hG.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi := hm.integrable one_le_two
  have hi2 := hm.integrable_sq
  have hv : Var[fun z : LInf T => z t; ν] = Var[f t; Q] := by
    rw [← covariance_self hm.aemeasurable, hG.covariance_eq t t,
      covariance_self (hmem t).aemeasurable]
  have hs : ∫ z : LInf T, (z t) ^ 2 ∂ν ≤ B := by
    have hz := variance_eq_sub hm
    rw [hG.integral_eq_zero t, zero_pow two_ne_zero, sub_zero] at hz
    calc (∫ z : LInf T, (z t) ^ 2 ∂ν) = Var[fun z : LInf T => z t; ν] := hz.symm
      _ = Var[f t; Q] := hv
      _ ≤ ∫ x, f t x ^ 2 ∂Q := by
        rw [variance_eq_sub (hmem t)]
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ B := hB t
  calc (∫ z : LInf T, |z t| ∂ν) ≤ ∫ z : LInf T, 1 + (z t) ^ 2 ∂ν :=
      integral_mono hi.abs ((integrable_const 1).add hi2) fun z => by
        nlinarith [sq_nonneg (|z t| - 1 / 2), sq_abs (z t)]
    _ = 1 + ∫ z : LInf T, (z t) ^ 2 ∂ν := by
      rw [integral_add (integrable_const 1) hi2]
      simp
    _ ≤ 1 + B := add_le_add le_rfl hs

private theorem tight_of_compact_probability {T : Type*} (ν : Measure (LInf T))
    [IsProbabilityMeasure ν]
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - ε) ≤ ν K) : IsTightMeasureSet {ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hlim : Tendsto (fun a : ℝ => ENNReal.ofReal a) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hid
  obtain ⟨a, haε, ha⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨K, hK, hνK⟩ := h a ha.1
  refine ⟨K, hK, ?_⟩
  intro μ hμ
  have hμν : μ = ν := mem_singleton_iff.1 hμ
  subst μ
  calc ν Kᶜ = 1 - ν K := by rw [measure_compl hK.isClosed.measurableSet
        (measure_ne_top ν K), measure_univ]
    _ ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left hνK 1
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - a)]
      congr 1
      ring
    _ ≤ ε := haε.le

private theorem path_event_to_intrinsic {Q : Measure 𝒳} {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFi : Integrable F Q)
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) {n : ℕ} (y : Fin n → 𝒳)
    {x δ : ℝ} (hx : 0 < x)
    (hy : ENNReal.ofReal x < lInfModulus
      (fun f g : 𝓕 => centeredL2Dist Q (f : 𝒳 → ℝ) g) (ENNReal.ofReal δ)
      (empProcLInf Q hFi hF y)) :
    ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist Q f g < ENNReal.ofReal δ ∧
      x < |empProc Q (f - g) y| := by
  have hi : ∀ f ∈ 𝓕, Integrable f Q := fun f hf =>
    hFi.mono' (h𝓕m f hf).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hF f hf z)
  simp only [lInfModulus, lt_iSup_iff] at hy
  obtain ⟨s, t, hst, hxy⟩ := hy
  refine ⟨s.1, s.2, t.1, t.2, hst, ?_⟩
  have he : empProcLInf Q hFi hF y s - empProcLInf Q hFi hF y t =
      empProc Q ((s : 𝒳 → ℝ) - t) y := by
    rw [empProcLInf_apply, empProcLInf_apply, empProc_sub (hi _ s.2) (hi _ t.2)]
  rw [he] at hxy
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hxy

private theorem intrinsic_limit_probability {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ} (hFi : ∀ i, Integrable F (P i))
    (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z) (L : I → Measure (LInf 𝓕))
    (hLp : ∀ i, IsProbabilityMeasure (L i))
    (hW : ∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
      (fun _n y => empProcLInf (P i) (hFi i) hF y) atTop (L i))
    (hAEC : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist (P i) f g < ENNReal.ofReal δ ∧
          x < |empProc (P i) (f - g) y|} ≤ η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      L i {z | ENNReal.ofReal x < lInfModulus
        (fun f g : 𝓕 => centeredL2Dist (P i) (f : 𝒳 → ℝ) g)
        (ENNReal.ofReal δ) z} ≤ ENNReal.ofReal η := by
  have : ∀ i, IsProbabilityMeasure (L i) := hLp
  intro x hx η hη
  obtain ⟨δ, hδ, hev⟩ := hAEC x hx (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  refine ⟨δ, hδ, fun i => ?_⟩
  let U : Set (LInf 𝓕) := {z | ENNReal.ofReal x < lInfModulus
    (fun f g : 𝓕 => centeredL2Dist (P i) (f : 𝒳 → ℝ) g) (ENNReal.ofReal δ) z}
  have hU : IsOpen U := isOpen_lt_lInfModulus _ _ _
  refine ((hW i).le_liminf_one_sub_measure_of_isOpen hU).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [hev] with n hn
  have h1 : (1 : ℝ≥0∞) - (Measure.pi fun _ : Fin n => P i)
      {y | empProcLInf (P i) (hFi i) hF y ∉ U} ≤
      (Measure.pi fun _ : Fin n => P i) {y | empProcLInf (P i) (hFi i) hF y ∈ U} := by
    rw [tsub_le_iff_right]
    have h2 := measure_univ_le_add_compl (μ := Measure.pi fun _ : Fin n => P i)
      {y | empProcLInf (P i) (hFi i) hF y ∈ U}
    rw [measure_univ] at h2
    exact h2
  refine h1.trans ((measure_mono fun y hy => ?_).trans (hn i))
  exact path_event_to_intrinsic h𝓕m (hFi i) hF y hx hy

omit [∀ i, IsProbabilityMeasure (P i)] in
private theorem internalize_intrinsic_nets {𝓕 : Set (𝒳 → ℝ)} (h𝓕 : 𝓕.Nonempty)
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, centeredL2Dist (P i) f g < ENNReal.ofReal r) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (S : Set (𝒳 → ℝ)) ⊆ 𝓕 ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, centeredL2Dist (P i) f g < ENNReal.ofReal r := by
  classical
  obtain ⟨f₀, hf₀⟩ := h𝓕
  intro r hr
  obtain ⟨N, hN⟩ := hnet (r / 4) (by positivity)
  refine ⟨N, fun i => ?_⟩
  obtain ⟨S, hSc, hS⟩ := hN i
  let cell (g : 𝒳 → ℝ) : Set (𝒳 → ℝ) :=
    {f | f ∈ 𝓕 ∧ centeredL2Dist (P i) f g < ENNReal.ofReal (r / 4)}
  let rep (g : 𝒳 → ℝ) := if h : (cell g).Nonempty then h.some else f₀
  have hrep : ∀ g, rep g ∈ 𝓕 := by
    intro g
    by_cases h : (cell g).Nonempty
    · simpa only [rep, dite_eq_left h] using h.some_mem.1
    · simpa only [rep, dite_eq_right h] using hf₀
  refine ⟨S.image rep, (Finset.card_image_le).trans hSc, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, _hg, rfl⟩ := Finset.mem_image.1 hf
    exact hrep g
  · intro f hf
    obtain ⟨g, hg, hfg⟩ := hS f hf
    have hc : (cell g).Nonempty := ⟨f, hf, hfg⟩
    have hrg : centeredL2Dist (P i) (rep g) g < ENNReal.ofReal (r / 4) := by
      simpa only [rep, dite_eq_left hc] using hc.some_mem.2
    refine ⟨rep g, Finset.mem_image.2 ⟨g, hg, rfl⟩, ?_⟩
    calc centeredL2Dist (P i) f (rep g) ≤
        centeredL2Dist (P i) f g + centeredL2Dist (P i) (rep g) g :=
          centeredL2Dist_triangle f g (rep g)
      _ ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) := add_le_add hfg.le hrg.le
      _ = ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr).2 (by linarith)

omit [MeasurableSpace 𝒳] in
private theorem subtype_net {𝓕 : Set (𝒳 → ℝ)} (S : Finset (𝒳 → ℝ))
    (hS : (S : Set (𝒳 → ℝ)) ⊆ 𝓕) (ρ : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞) (r : ℝ≥0∞)
    (hcov : ∀ f ∈ 𝓕, ∃ g ∈ S, ρ f g < r) :
    ∃ R : Finset 𝓕, R.card ≤ S.card ∧ ∀ f : 𝓕, ∃ g ∈ R, ρ f g < r := by
  classical
  let R : Finset 𝓕 := S.attach.image fun f => ⟨f.1, hS f.2⟩
  refine ⟨R, ?_, fun f => ?_⟩
  · exact (Finset.card_image_le).trans_eq (by simp)
  · obtain ⟨g, hg, hfg⟩ := hcov f.1 f.2
    exact ⟨⟨g, hS hg⟩, Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩, hfg⟩

/-- The forward implication of Theorem 2.8.2 (van der Vaart and Wellner (2023),
pp. 259–261), with tight bridge laws constructed and expectation-form uniform
pre-Gaussianity at the intrinsic standard-deviation semimetric. The class is
nonempty. External finite-norm function centers are allowed in the uniform nets;
an internal radius enlargement is proved before applying the L2 construction.
The ORIGINAL intrinsic empirical equicontinuity is transferred to the limits.
Envelope/member integrability and centered Gaussian means are derived. -/
theorem exists_uniformPreGaussian_intrinsic_expected {𝓕 : Set (𝒳 → ℝ)}
    (h𝓕 : 𝓕.Nonempty) (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : 𝒳 → ℝ}
    (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z) (hF : ∀ f ∈ 𝓕, ∀ z, |f z| ≤ F z)
    (hSI : IsUniformlySqIntegrable P F)
    (hnet : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (𝒳 → ℝ), S.card ≤ N ∧
      (∀ g ∈ S, Measurable g ∧ MemLp g 2 (P i)) ∧
      ∀ f ∈ 𝓕, ∃ g ∈ S, centeredL2Dist (P i) f g < ENNReal.ofReal r)
    (hAEC : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist (P i) f g < ENNReal.ofReal δ ∧
          x < |empProc (P i) (f - g) y|} ≤ η) :
    ∃ hFi : ∀ i, Integrable F (P i), ∃ L : I → Measure (LInf 𝓕),
      (∀ i, IsProbabilityMeasure (L i)) ∧
      (∀ i, IsTightMeasureSet {L i}) ∧
      (∀ i k (c : Fin k → 𝓕), (L i).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : 𝒳 → ℝ), (c l : 𝒳 → ℝ); P i])) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun _n y => empProcLInf (P i) (hFi i) hF y) atTop (L i)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
        Integrable (fun z => (lInfModulus
          (fun f g : 𝓕 => centeredL2Dist (P i) (f : 𝒳 → ℝ) g)
          (ENNReal.ofReal r) z).toReal) (L i) ∧
        ∫ z, (lInfModulus (fun f g : 𝓕 => centeredL2Dist (P i) (f : 𝒳 → ℝ) g)
          (ENNReal.ofReal r) z).toReal ∂L i ≤ ε) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf 𝓕 => ‖z‖) (L i) ∧
        ∫ z : LInf 𝓕, ‖z‖ ∂L i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε := by
  classical
  obtain ⟨c, -, hC⟩ := hSI.exists_abs_integral_le hFm hF0
  let hFi : ∀ i, Integrable F (P i) := fun i => (hC i).1
  have hmem := members_memLp_of_uniformSI (P := P) (𝓕 := 𝓕) h𝓕m hFm hF0 hF hSI
  have hni := internalize_intrinsic_nets (P := P) (𝓕 := 𝓕) h𝓕 (fun r hr => by
    obtain ⟨N, hN⟩ := hnet r hr
    exact ⟨N, fun i => by obtain ⟨S, hS, -, hcov⟩ := hN i; exact ⟨S, hS, hcov⟩⟩)
  have hnL2 := uniform_l2_nets_of_intrinsic (P := P) (𝓕 := 𝓕) hFm hF0 hF hSI hni
  have haL2 := uniform_l2_aec_of_intrinsic (P := P) (𝓕 := 𝓕) hmem hAEC
  obtain ⟨L, hLp, hLt, hmarg, hW, -, hBL⟩ :=
    exists_uniformPreGaussian_uniformDonsker h𝓕 h𝓕m hFm hF0 hF hSI hFi hnL2 haL2
  have : ∀ i, IsProbabilityMeasure (L i) := hLp
  have hm : ∀ i k (v : Fin k → 𝓕), (L i).map (coordVec v) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(v j : 𝒳 → ℝ), (v l : 𝒳 → ℝ); P i]) := by
    intro i k v
    change (L i).map (fun z => (WithLp.toLp 2 (fun j => z (v j)) :
      EuclideanSpace ℝ (Fin k))) = _
    simpa only [covariance] using hmarg k v i
  have hg : ∀ i, IsCenteredGaussianProcess (fun t (z : LInf 𝓕) => z t)
      (fun s t => cov[(s : 𝒳 → ℝ), (t : 𝒳 → ℝ); P i]) (L i) := fun i =>
    isCenteredGaussianProcess_of_bridge (P := P i) (F := fun t : 𝓕 => (t : 𝒳 → ℝ))
      (ν := L i) (fun t => hmem i t.1 t.2) (hm i)
  have ht : ∀ i, IsTightMeasureSet {L i} := fun i => tight_of_compact_probability (L i) (hLt i)
  let ρ : I → 𝓕 → 𝓕 → ℝ≥0∞ := fun i f g => centeredL2Dist (P i) (f : 𝒳 → ℝ) g
  have hv : ∀ i (r : ℝ), 0 < r → ∀ s t, ρ i s t < ENNReal.ofReal r →
      Var[fun z : LInf 𝓕 => z s - z t; L i] ≤ r ^ 2 := by
    intro i r hr s t hst
    have he := variance_coord_sub_of_bridge (P := P i) (F := fun f : 𝓕 => (f : 𝒳 → ℝ))
      (ν := L i) (fun f => hmem i f.1 f.2) (hm i) s t
    change Var[fun z : LInf 𝓕 => z s - z t; L i] =
      Var[(s : 𝒳 → ℝ) - (t : 𝒳 → ℝ); P i] at he
    rw [← centeredL2Dist_toReal_sq (P i) (f := (s : 𝒳 → ℝ)) (g := (t : 𝒳 → ℝ))
      (hmem i s.1 s.2) (hmem i t.1 t.2)] at he
    have hst' : (ρ i s t).toReal < r := by
      have h := (ENNReal.toReal_lt_toReal
        (centeredL2Dist_ne_top (hmem i s.1 s.2) (hmem i t.1 t.2))
        ENNReal.ofReal_ne_top).2 hst
      simpa only [ENNReal.toReal_ofReal hr.le] using h
    have hpos : 0 ≤ (ρ i s t).toReal := ENNReal.toReal_nonneg
    rw [he]
    nlinarith
  have hp := intrinsic_limit_probability (P := P) (𝓕 := 𝓕) h𝓕m hFi hF L hLp hW hAEC
  have he := uniform_integral_lInfModulus_of_gaussian_probability L
    (fun i => (hg i).isGaussianProcess) ht ρ hv hp
  obtain ⟨r, hr, hE⟩ := he 1 one_pos
  obtain ⟨N, hN⟩ := hni r hr
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  have hsecond : ∀ i (f : 𝓕), ∫ z, (f : 𝒳 → ℝ) z ^ 2 ∂P i ≤ B := by
    intro i f
    calc (∫ z, (f : 𝒳 → ℝ) z ^ 2 ∂P i) ≤ ∫ z, F z ^ 2 ∂P i :=
        integral_mono ((hmem i f.1 f.2).integrable_sq) (hB i).1.integrable_sq fun z => by
          have hs := (sq_le_sq₀ (abs_nonneg ((f : 𝒳 → ℝ) z)) (hF0 z)).2 (hF f.1 f.2 z)
          simpa only [sq_abs] using hs
      _ ≤ B := (hB i).2
  have hcoord : ∀ i (t : 𝓕), ∫ z : LInf 𝓕, |z t| ∂L i ≤ 1 + B := fun i t =>
    bridge_coord_first_moment_le (P i) (f := fun t : 𝓕 => (t : 𝒳 → ℝ)) (ν := L i)
      (fun t => hmem i t.1 t.2) (hsecond i) (hg i) t
  have hsubnet : ∀ i, ∃ S : Finset 𝓕, S.card ≤ N ∧
      ∀ t, ∃ s ∈ S, ρ i t s < ENNReal.ofReal r := by
    intro i
    obtain ⟨S, hSc, hSF, hcov⟩ := hN i
    obtain ⟨R, hRc, hR⟩ := subtype_net S hSF (centeredL2Dist (P i)) (ENNReal.ofReal r) hcov
    exact ⟨R, hRc.trans hSc, hR⟩
  have hn := uniform_integrable_norm_of_modulus L (fun i => (hg i).isGaussianProcess) ρ
    (by positivity : 0 ≤ 1 + B) (fun i => (hE r hr le_rfl i).1)
    (fun i => (hE r hr le_rfl i).2) hcoord hsubnet
  exact ⟨hFi, L, hLp, ht, hm, hW, he,
    ⟨1 + N * (1 + B), by positivity, hn⟩, hBL⟩

end EmpiricalProcess
