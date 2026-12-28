/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformPreGaussianEntropy
import EmpiricalProcess.Donsker.PreGaussianEntropy

/-!
# Raw L2 nets from all-law bridge norm bounds

In the remark of van der Vaart and Wellner (2023), p. 262, Sudakov's
inequality supplies intrinsic nets. A finite grid of population means and
actual class representatives in nonempty intersection cells supply raw L2
nets. Neither entropy integrability nor pointwise separability is assumed.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem exists_intrinsic_pseudoMetric {X T : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (f : T → X → ℝ)
    (hf : ∀ t, MemLp (f t) 2 Q) :
    ∃ d : PseudoMetricSpace T, ∀ s t, d.dist s t = (centeredL2Dist Q (f s) (f t)).toReal := by
  let u : T → X → ℝ := fun t x => f t x - ∫ y, f t y ∂Q
  have hu : ∀ t, MemLp (u t) 2 Q := fun t => (hf t).sub (memLp_const _)
  let v : T → Lp ℝ 2 Q := fun t => (hu t).toLp (u t)
  let d : PseudoMetricSpace T := PseudoMetricSpace.induced v inferInstance
  refine ⟨d, fun s t => ?_⟩
  change dist (v s) (v t) = _
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  have he : u s - u t = f s - f t - fun _ => ∫ x, f s x ∂Q - ∫ x, f t x ∂Q := by
    funext x
    simp only [u, Pi.sub_apply]
    ring
  rw [he]
  rfl

private theorem nets_of_expected_norm {I T : Type*}
    (d : I → PseudoMetricSpace T) (ν : I → Measure (LInf T)) (Γ : I → T → T → ℝ)
    (hm : ∀ i k (c : Fin k → T), (ν i).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun a b => Γ i (c a) (c b)))
    (hpsd : ∀ i k (c : Fin k → T), (Matrix.of fun a b => Γ i (c a) (c b)).PosSemidef)
    (hd : ∀ i, ∀ s t, (d i).dist s t ^ 2 ≤ Γ i s s - 2 * Γ i s t + Γ i t t)
    {C : ℝ≥0∞} (hCt : C ≠ ⊤)
    (hbound : ∀ i, ∫⁻ z : LInf T, ‖z‖ₑ ∂ν i ≤ C) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset T, S.card ≤ N ∧
      ∀ t, ∃ s ∈ S, (d i).dist t s < r := by
  classical
  intro r hr
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hε : 0 < ε := by change 0 < r / 2; positivity
  obtain ⟨N, hcover⟩ :=
    UniformPreGaussianEntropy.exists_packingNumber_le_of_uniformPreGaussian d ν Γ hm hpsd
      hd hCt hbound hε
  refine ⟨N, fun i => ?_⟩
  let _ := d i
  have hcN := (hcover i).2
  have hcfin : Metric.coveringNumber ε (univ : Set T) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N) hcN
  obtain ⟨S, -, hSf, hScover, hSc⟩ := Metric.exists_set_encard_eq_coveringNumber hcfin
  have hcard : hSf.toFinset.card ≤ N := by
    have h := hcN
    rw [← hSc, hSf.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  refine ⟨hSf.toFinset, hcard, fun t => ?_⟩
  obtain ⟨s, hs, hts⟩ := hScover (mem_univ t)
  refine ⟨s, hSf.mem_toFinset.2 hs, ?_⟩
  have hεReal : ((ε : ℝ≥0∞)).toReal = r / 2 := by rfl
  have hdist : dist t s ≤ r / 2 := by
    simpa only [edist_dist, ENNReal.toReal_ofReal (dist_nonneg), hεReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top hts
  change dist t s < r
  linarith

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

variable {X I : Type*} [MeasurableSpace X] (P : I → Measure X)
  [∀ i, IsProbabilityMeasure (P i)]

/-- Finite internal raw-L2 nets derived for the all-law uniform pre-Gaussian
remark of van der Vaart and Wellner (2023), p. 262. Only the given Gaussian
norm bound and bounded original members are used. The finite mean cells
select actual class members, independently of any observed sample. -/
theorem exists_raw_l2_nets_of_allLaw {G : Set (X → ℝ)}
    (hm : ∀ f ∈ G, Measurable f) {M : ℝ} (hGM : ∀ f ∈ G, ∀ x, |f x| ≤ M)
    (ν : I → Measure (LInf G))
    (hν : ∀ i k (c : Fin k → G), (ν i).map (coordVec c) = multivariateGaussian 0
      (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i]))
    {C : ℝ≥0∞} (hCt : C ≠ ⊤) (hC : ∀ i, ∫⁻ z, ‖z‖ₑ ∂ν i ≤ C) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (X → ℝ), S.card ≤ N ∧
      (S : Set (X → ℝ)) ⊆ G ∧ ∀ f ∈ G, ∃ g ∈ S,
        eLpNorm (f - g) 2 (P i) < ENNReal.ofReal r := by
  classical
  have hmem : ∀ i, ∀ f ∈ G, MemLp f 2 (P i) := fun i f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real (hm f hf).aestronglyMeasurable (hGM f hf)).trans_lt
        (memLp_const M).eLpNorm_lt_top
  choose d hd using fun i => exists_intrinsic_pseudoMetric (P i)
    (fun f : G => (f : X → ℝ)) (fun f => hmem i f.1 f.2)
  let Γ : I → G → G → ℝ := fun i f g => cov[(f : X → ℝ), (g : X → ℝ); P i]
  have hpsd : ∀ i k (c : Fin k → G), (Matrix.of fun j l => Γ i (c j) (c l)).PosSemidef :=
    fun i _ c => posSemidef_of_covariance (fun f : G => hmem i f.1 f.2) c
  have hdist : ∀ i s t, (d i).dist s t ^ 2 ≤ Γ i s s - 2 * Γ i s t + Γ i t t := by
    intro i s t
    rw [hd i s t, centeredL2Dist_toReal_sq_eq_covariance (hmem i s.1 s.2) (hmem i t.1 t.2)]
  have hn := nets_of_expected_norm d ν Γ hν hpsd hdist hCt hC
  have hi : ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (X → ℝ), S.card ≤ N ∧
      (S : Set (X → ℝ)) ⊆ G ∧ ∀ f ∈ G, ∃ g ∈ S,
        centeredL2Dist (P i) f g < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨N, hN⟩ := hn r hr
    refine ⟨N, fun i => ?_⟩
    obtain ⟨S, hSc, hS⟩ := hN i
    refine ⟨S.image Subtype.val, (Finset.card_image_le).trans hSc, ?_, ?_⟩
    · rintro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hf
      exact g.2
    · intro f hf
      obtain ⟨g, hg, hfg⟩ := hS ⟨f, hf⟩
      refine ⟨g.1, Finset.mem_image.2 ⟨g, hg, rfl⟩, ?_⟩
      rw [hd i ⟨f, hf⟩ g] at hfg
      rw [← ENNReal.ofReal_toReal (centeredL2Dist_ne_top (hmem i f hf) (hmem i g.1 g.2))]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hfg
  apply uniform_nets_of_centered_and_means (C := M) G (fun i => centeredL2Dist (P i))
    (fun i f g => eLpNorm (f - g) 2 (P i)) (fun i f => ∫ x, f x ∂P i)
  · intro i f hf
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one]
      using norm_integral_le_of_norm_le_const (μ := P i) (f := f) (C := M)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hGM f hf x)
  · exact fun i f g h => centeredL2Dist_triangle f g h
  · exact fun i f g => eLpNorm_sub_le_centeredL2Dist f g
  · exact hi

end EmpiricalProcess
