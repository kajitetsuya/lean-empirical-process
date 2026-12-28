/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.UniformDonskerIntrinsic
import EmpiricalProcess.Statistics.UniformPreGaussianEntropy

/-!
# The converse intrinsic uniform Donsker implication

Theorem 2.8.2 of van der Vaart and Wellner (2023), pp. 259–261: expectation-form
uniform pre-Gaussianity yields intrinsic finite nets by Sudakov and probability
moduli by Markov. The existing bounded-Lipschitz converse then gives the actual
intrinsic empirical equicontinuity. Closed internal covering balls are used at
half the requested radius before returning the source's strict open nets.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem intrinsic_modulus_finite {T : Type*} (ρ : T → T → ℝ≥0∞)
    (δ : ℝ≥0∞) (z : LInf T) : lInfModulus ρ δ z ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * ‖z‖)) ENNReal.ofReal_ne_top
  refine iSup₂_le fun s t => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  exact (abs_sub _ _).trans (by linarith [abs_apply_le_norm z s, abs_apply_le_norm z t])

private theorem probability_modulus_of_expectations {I T : Type*}
    (ν : I → Measure (LInf T)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : I → T → T → ℝ≥0∞)
    (hE : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      Integrable (fun z => (lInfModulus (ρ i) (ENNReal.ofReal δ) z).toReal) (ν i) ∧
        ∫ z, (lInfModulus (ρ i) (ENNReal.ofReal δ) z).toReal ∂ν i ≤ ε) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      ν i {z | ENNReal.ofReal x < lInfModulus (ρ i) δ z} ≤ ENNReal.ofReal η := by
  intro x hx η hη
  obtain ⟨δ, hδ, hδE⟩ := hE (x * η) (by positivity)
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun i => ?_⟩
  let M : LInf T → ℝ := fun z => (lInfModulus (ρ i) (ENNReal.ofReal δ) z).toReal
  let B : Set (LInf T) := {z | x ≤ M z}
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (ν i) fun z => ENNReal.toReal_nonneg) (hδE i).1 x
  have hb : (ν i B).toReal ≤ η := by
    have h : (ν i B).toReal ≤ (x * η) / x := by
      apply (le_div_iff₀ hx).2
      simpa only [Measure.real, B, M, mul_comm] using hm.trans (hδE i).2
    simpa [hx.ne'] using h
  have hB : ν i B ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν i) B)]
    exact ENNReal.ofReal_le_ofReal hb
  refine (measure_mono fun z hz => ?_).trans hB
  change x ≤ (lInfModulus (ρ i) (ENNReal.ofReal δ) z).toReal
  change ENNReal.ofReal x < lInfModulus (ρ i) (ENNReal.ofReal δ) z at hz
  rw [← ENNReal.ofReal_toReal (intrinsic_modulus_finite (ρ i) _ z)] at hz
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).1 hz).le

private theorem intrinsic_distance_sq {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {f g : X → ℝ}
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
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
    (integral_nonneg fun x => sq_nonneg _)]
  exact (variance_eq_integral (hf.sub hg).aemeasurable).symm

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
    {C : ℝ} (_hC : 0 ≤ C)
    (hN : ∀ i, Integrable (fun z : LInf T => ‖z‖) (ν i) ∧
      ∫ z : LInf T, ‖z‖ ∂ν i ≤ C) :
    ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset T, S.card ≤ N ∧
      ∀ t, ∃ s ∈ S, (d i).dist t s < r := by
  classical
  intro r hr
  let ε : ℝ≥0 := ⟨r / 2, by positivity⟩
  have hε : 0 < ε := by change 0 < r / 2; positivity
  have hbound : ∀ i, ∫⁻ z : LInf T, ‖z‖ₑ ∂ν i ≤ ENNReal.ofReal C := by
    intro i
    have he : ENNReal.ofReal (∫ z : LInf T, ‖z‖ ∂ν i) =
        ∫⁻ z : LInf T, ‖z‖ₑ ∂ν i := by
      simpa only [ofReal_norm] using ofReal_integral_eq_lintegral_ofReal (hN i).1
        (ae_of_all (ν i) fun z => norm_nonneg z)
    rw [← he]
    exact ENNReal.ofReal_le_ofReal (hN i).2
  obtain ⟨N, hcover⟩ :=
    UniformPreGaussianEntropy.exists_packingNumber_le_of_uniformPreGaussian d ν Γ hm hpsd
      hd ENNReal.ofReal_ne_top hbound hε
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

variable {X I : Type*} [MeasurableSpace X] {P : I → Measure X}
  [∀ i, IsProbabilityMeasure (P i)]

/-- The converse implication of Theorem 2.8.2 (van der Vaart and Wellner (2023),
pp. 259–261), at the source standard-deviation semimetric. Centered bridge
marginals, integrable path norms with uniformly bounded means, expected intrinsic
moduli tending to zero, and actual uniform bounded-Lipschitz convergence imply
the source's finite open intrinsic nets and intrinsic empirical equicontinuity.
The envelope's integrability proof only names the actual empirical process;
uniform square integrability supplies all member L2 bounds. The Sudakov step
uses only the Gaussian finite marginals and the expected norm bound. -/
theorem uniform_intrinsic_conditions_of_uniformDonsker {𝓕 : Set (X → ℝ)}
    (h𝓕m : ∀ f ∈ 𝓕, Measurable f) {F : X → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ F x)
    (hSI : IsUniformlySqIntegrable P F) (hFi : ∀ i, Integrable F (P i))
    (L : I → Measure (LInf 𝓕)) [∀ i, IsProbabilityMeasure (L i)]
    (hm : ∀ i k (c : Fin k → 𝓕), (L i).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i]))
    (hNorm : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf 𝓕 => ‖z‖) (L i) ∧
      ∫ z : LInf 𝓕, ‖z‖ ∂L i ≤ C)
    (hE : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      Integrable (fun z => (lInfModulus
        (fun f g : 𝓕 => centeredL2Dist (P i) (f : X → ℝ) g)
          (ENNReal.ofReal δ) z).toReal) (L i) ∧
        ∫ z, (lInfModulus (fun f g : 𝓕 => centeredL2Dist (P i) (f : X → ℝ) g)
          (ENNReal.ofReal δ) z).toReal ∂L i ≤ ε)
    (hBL : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      outerBLDist (Measure.pi fun _ : Fin n => P i)
        (fun y => empProcLInf (P i) (hFi i) hF y) (L i) ≤ ε) :
    (∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ i, ∃ S : Finset (X → ℝ), S.card ≤ N ∧
      (∀ g ∈ S, Measurable g ∧ MemLp g 2 (P i)) ∧
        ∀ f ∈ 𝓕, ∃ g ∈ S, centeredL2Dist (P i) f g < ENNReal.ofReal r) ∧
    (∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ∃ f ∈ 𝓕, ∃ g ∈ 𝓕, centeredL2Dist (P i) f g < ENNReal.ofReal δ ∧
          x < |empProc (P i) (f - g) y|} ≤ η) := by
  classical
  obtain ⟨B, -, hB⟩ := hSI.exists_integral_sq_le hFm hF0
  have hmem : ∀ i, ∀ f ∈ 𝓕, MemLp f 2 (P i) := fun i f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real (h𝓕m f hf).aestronglyMeasurable (hF f hf)).trans_lt (hB i).1.eLpNorm_lt_top
  choose d hd using fun i => exists_intrinsic_pseudoMetric (P i)
    (fun f : 𝓕 => (f : X → ℝ)) (fun f => hmem i f.1 f.2)
  let Γ : I → 𝓕 → 𝓕 → ℝ := fun i f g => cov[(f : X → ℝ), (g : X → ℝ); P i]
  have hg : ∀ i, IsCenteredGaussianProcess (fun f (z : LInf 𝓕) => z f) (Γ i) (L i) :=
    fun i => isCenteredGaussianProcess_of_bridge (fun f => hmem i f.1 f.2) (hm i)
  have hdist : ∀ i s t, (d i).dist s t ^ 2 ≤ Γ i s s - 2 * Γ i s t + Γ i t t := by
    intro i s t
    rw [hd i s t, intrinsic_distance_sq (P i) (hmem i s.1 s.2) (hmem i t.1 t.2),
      variance_sub (hmem i s.1 s.2) (hmem i t.1 t.2),
      ← covariance_self (hmem i s.1 s.2).aemeasurable,
      ← covariance_self (hmem i t.1 t.2).aemeasurable]
  obtain ⟨C, hC, hCnorm⟩ := hNorm
  have hnet := nets_of_expected_norm d L Γ hm (fun i _ c => (hg i).posSemidef c)
    hdist hC hCnorm
  constructor
  · intro r hr
    obtain ⟨N, hN⟩ := hnet r hr
    refine ⟨N, fun i => ?_⟩
    obtain ⟨S, hSc, hS⟩ := hN i
    let R : Finset (X → ℝ) := S.image Subtype.val
    refine ⟨R, (Finset.card_image_le).trans hSc, ?_, fun f hf => ?_⟩
    · intro f hfR
      obtain ⟨g, _hgS, rfl⟩ := Finset.mem_image.1 hfR
      exact ⟨h𝓕m g.1 g.2, hmem i g.1 g.2⟩
    · obtain ⟨g, hgS, hfg⟩ := hS ⟨f, hf⟩
      refine ⟨g.1, Finset.mem_image.2 ⟨g, hgS, rfl⟩, ?_⟩
      rw [hd i ⟨f, hf⟩ g] at hfg
      rw [← ENNReal.ofReal_toReal (centeredL2Dist_ne_top (hmem i f hf) (hmem i g.1 g.2))]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).2 hfg
  · let ρ : I → 𝓕 → 𝓕 → ℝ≥0∞ := fun i f g => centeredL2Dist (P i) (f : X → ℝ) g
    have hp := probability_modulus_of_expectations L ρ hE
    have ha := exists_eventually_measure_lInfModulus_le
      (μ := fun n i => Measure.pi fun _ : Fin n => P i)
      (X := fun _n i y => empProcLInf (P i) (hFi i) hF y) ρ hBL hp
    intro x hx η hη
    obtain ⟨q, hq0, hqη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
    have hq : 0 < (q : ℝ) := by exact_mod_cast hq0
    obtain ⟨δ, hδ, hev⟩ := ha x hx q hq
    have hδfin : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hδ0 : 0 < (min δ 1).toReal :=
      ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδfin
    refine ⟨(min δ 1).toReal, hδ0, hev.mono fun n hn i => ?_⟩
    refine (measure_mono ?_).trans ((hn i).trans ?_)
    · rintro y ⟨f, hf, g, hgF, hfg, hlarge⟩
      have hclose : ρ i ⟨f, hf⟩ ⟨g, hgF⟩ < δ := by
        rw [ENNReal.ofReal_toReal hδfin] at hfg
        exact hfg.trans_le (min_le_left _ _)
      have he : empProc (P i) (f - g) y =
          empProcLInf (P i) (hFi i) hF y ⟨f, hf⟩ -
            empProcLInf (P i) (hFi i) hF y ⟨g, hgF⟩ := by
        rw [empProc_sub ((hmem i f hf).integrable one_le_two)
          ((hmem i g hgF).integrable one_le_two), empProcLInf_apply, empProcLInf_apply]
      rw [he] at hlarge
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.le).2 hlarge).trans_le
        (le_iSup₂_of_le ⟨f, hf⟩ ⟨g, hgF⟩ (le_iSup_of_le hclose le_rfl))
    · simpa only [ENNReal.ofReal_coe_nnreal] using hqη.le

end EmpiricalProcess
