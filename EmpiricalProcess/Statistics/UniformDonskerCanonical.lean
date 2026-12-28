/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CanonicalModulusUniform
import EmpiricalProcess.Statistics.UniformGaussianExpectation
import EmpiricalProcess.Statistics.UniformDonskerLimits
import EmpiricalProcess.Statistics.UniformDonskerBracketing
import EmpiricalProcess.Donsker.PreGaussianEntropy

/-!
# Canonical expectation form for constructed uniform Donsker laws

The older L2 constructions can retain their actual bridge laws and weak/BL
conclusions while acquiring the intrinsic expectation form in Theorem 2.8.2
and its uniform-entropy/bracketing applications (van der Vaart and Wellner
(2023), pp. 259–263). The additional implication uses actual canonical-small
pairs inside finite L2 cells, rather than reversing a distance inclusion.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

private theorem canonical_bridge_abs_increment {T : Type*} {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] {K : T → T → ℝ}
    (hG : IsCenteredGaussianProcess (fun t (z : LInf T) => z t) K ν)
    (s t : T) {r : ℝ} (hr : 0 < r)
    (hV : Var[fun z : LInf T => z s - z t; ν] ≤ r ^ 2) :
    Integrable (fun z : LInf T => |z s - z t|) ν ∧ ∫ z, |z s - z t| ∂ν ≤ r := by
  have h2 := (hG.isGaussianProcess.hasGaussianLaw_fun_sub (s := s) (t := t)).memLp_two
  have hs := (hG.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable one_le_two
  have ht := (hG.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable one_le_two
  have h0 : (∫ z : LInf T, z s - z t ∂ν) = 0 := by
    rw [integral_sub hs ht, hG.integral_eq_zero s, hG.integral_eq_zero t, sub_self]
  have hv := variance_eq_sub h2
  rw [h0, zero_pow two_ne_zero, sub_zero] at hv
  simp only [Pi.pow_apply] at hv
  have hAbs2 : MemLp (fun z : LInf T => |z s - z t|) 2 ν := h2.abs
  have hcs := variance_nonneg (fun z : LInf T => |z s - z t|) ν
  rw [variance_eq_sub hAbs2] at hcs
  simp only [Pi.pow_apply, sq_abs] at hcs
  refine ⟨h2.integrable one_le_two |>.abs, ?_⟩
  have ha : 0 ≤ ∫ z : LInf T, |z s - z t| ∂ν := integral_nonneg fun z => abs_nonneg _
  nlinarith

private theorem canonical_tight_of_compact {T : Type*} (ν : Measure (LInf T))
    [IsProbabilityMeasure ν]
    (h : ∀ a : ℝ, 0 < a → ∃ K : Set (LInf T), IsCompact K ∧
      ENNReal.ofReal (1 - a) ≤ ν K) : IsTightMeasureSet {ν} := by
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
  calc
    ν Kᶜ = 1 - ν K := by
      rw [measure_compl hK.isClosed.measurableSet (measure_ne_top ν K), measure_univ]
    _ ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left hνK 1
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith : 0 ≤ 1 - a)]
      congr 1
      ring
    _ ≤ ε := haε.le

private theorem canonical_subtype_net {X : Type*} {F : Set (X → ℝ)}
    (S : Finset (X → ℝ)) (hS : (S : Set (X → ℝ)) ⊆ F)
    (d : (X → ℝ) → (X → ℝ) → ℝ≥0∞) (a : ℝ≥0∞)
    (hnet : ∀ f ∈ F, ∃ g ∈ S, d f g < a) :
    ∃ R : Finset F, R.card ≤ S.card ∧ ∀ f : F, ∃ g ∈ R, d f g < a := by
  classical
  let R : Finset F := S.attach.image fun f => ⟨f.1, hS f.2⟩
  refine ⟨R, (Finset.card_image_le).trans_eq (by simp), fun f => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hnet f.1 f.2
  exact ⟨⟨g, hS hg⟩, Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩, hfg⟩

private theorem canonical_coordinate_abs_bound {X T : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {f : T → X → ℝ}
    (hmem : ∀ t, MemLp (f t) 2 P) {B : ℝ}
    (hB : ∀ t, ∫ x, f t x ^ 2 ∂P ≤ B) {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν]
    (hG : IsCenteredGaussianProcess (fun t (z : LInf T) => z t)
      (fun s t => cov[f s, f t; P]) ν) (t : T) :
    ∫ z : LInf T, |z t| ∂ν ≤ 1 + B := by
  have hm := (hG.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi := hm.integrable one_le_two
  have hi2 := hm.integrable_sq
  have hv : Var[fun z : LInf T => z t; ν] = Var[f t; P] := by
    rw [← covariance_self hm.aemeasurable, hG.covariance_eq t t,
      covariance_self (hmem t).aemeasurable]
  have hs : ∫ z : LInf T, (z t) ^ 2 ∂ν ≤ B := by
    have hz := variance_eq_sub hm
    rw [hG.integral_eq_zero t, zero_pow two_ne_zero, sub_zero] at hz
    calc (∫ z : LInf T, (z t) ^ 2 ∂ν) = Var[fun z : LInf T => z t; ν] := hz.symm
      _ = Var[f t; P] := hv
      _ ≤ ∫ x, f t x ^ 2 ∂P := by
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

private theorem canonical_covers_of_nets {I T : Type*} (d : I → T → T → ℝ≥0∞)
    (htri : ∀ i s c t, d i s t ≤ d i s c + d i t c)
    (hnet : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset T, S.card ≤ N ∧
      ∀ t, ∃ c ∈ S, d i t c < ENNReal.ofReal a) :
    ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset T, S.card ≤ N ∧
      ∃ cell : T → Set T, (∀ t, ∃ c ∈ S, t ∈ cell c) ∧
        ∀ c ∈ S, ∀ s ∈ cell c, ∀ t ∈ cell c, d i s t < ENNReal.ofReal a := by
  intro a ha
  obtain ⟨N, hN⟩ := hnet (a / 3) (by positivity)
  refine ⟨N, fun i => ?_⟩
  obtain ⟨S, hSc, hS⟩ := hN i
  refine ⟨S, hSc, (fun c => {t | d i t c < ENNReal.ofReal (a / 3)}), hS, ?_⟩
  intro c _hc s hs t ht
  change d i s c < ENNReal.ofReal (a / 3) at hs
  change d i t c < ENNReal.ofReal (a / 3) at ht
  calc d i s t ≤ d i s c + d i t c := htri i s c t
    _ ≤ ENNReal.ofReal (a / 3) + ENNReal.ofReal (a / 3) := add_le_add hs.le ht.le
    _ = ENNReal.ofReal (2 * a / 3) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ < ENNReal.ofReal a := (ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith)

private theorem canonical_real_probability_radius {I T : Type*}
    (ν : I → Measure (LInf T)) (d : I → T → T → ℝ≥0∞)
    (hP : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      ν i {z | ENNReal.ofReal x < lInfModulus (d i) δ z} ≤ ENNReal.ofReal η) :
    ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ i,
      ν i {z | ENNReal.ofReal x < lInfModulus (d i) (ENNReal.ofReal a) z} ≤
        ENNReal.ofReal η := by
  intro x hx η hη
  obtain ⟨δ, hδ, hδP⟩ := hP x hx η hη
  have hf : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h0 : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hf
  refine ⟨(min δ 1).toReal, h0, fun i => ?_⟩
  refine (measure_mono fun z hz => ?_).trans (hδP i)
  change ENNReal.ofReal x < lInfModulus (d i) δ z
  refine hz.trans_le (lInfModulus_mono (d i) ?_ z)
  rw [ENNReal.ofReal_toReal hf]
  exact min_le_left _ _

variable {X I : Type*} [MeasurableSpace X] {P : I → Measure X}
    [∀ i, IsProbabilityMeasure (P i)]

private theorem canonical_law_expectations {F : Set (X → ℝ)}
    (hmem : ∀ i, ∀ f ∈ F, MemLp f 2 (P i)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i (f : F), ∫ x, (f : X → ℝ) x ^ 2 ∂P i ≤ B)
    (hnet : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset (X → ℝ), S.card ≤ N ∧
      (S : Set (X → ℝ)) ⊆ F ∧ ∀ f ∈ F, ∃ g ∈ S, eLpNorm (f - g) 2 (P i) <
        ENNReal.ofReal a)
    (ν : I → Measure (LInf F)) [∀ i, IsProbabilityMeasure (ν i)]
    (ht : ∀ i, ∀ a : ℝ, 0 < a → ∃ K : Set (LInf F), IsCompact K ∧
      ENNReal.ofReal (1 - a) ≤ ν i K)
    (hm : ∀ i k (c : Fin k → F), (ν i).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i]))
    (hOld : ∀ x : ℝ, 0 < x → ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ i,
      ν i {z | ENNReal.ofReal x < lInfModulus
        (fun f g : F => eLpNorm ((f : X → ℝ) - (g : X → ℝ)) 2 (P i)) δ z} ≤
          ENNReal.ofReal η) :
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
      Integrable (fun z => (lInfModulus
        (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
          (ν i) ∧ ∫ z, (lInfModulus
            (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g)
              (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
      ∫ z : LInf F, ‖z‖ ∂ν i ≤ C := by
  let d : I → F → F → ℝ≥0∞ := fun i f g =>
    eLpNorm ((f : X → ℝ) - (g : X → ℝ)) 2 (P i)
  let ρ : I → F → F → ℝ≥0∞ := fun i f g => centeredL2Dist (P i) (f : X → ℝ) g
  have hg : ∀ i, IsCenteredGaussianProcess (fun f (z : LInf F) => z f)
      (fun f g => cov[(f : X → ℝ), (g : X → ℝ); P i]) (ν i) := fun i =>
    isCenteredGaussianProcess_of_bridge (P := P i) (F := fun f : F => (f : X → ℝ))
      (ν := ν i) (fun f => hmem i f.1 f.2) (hm i)
  have hv : ∀ i (s t : F), Var[fun z : LInf F => z s - z t; ν i] = (ρ i s t).toReal ^ 2 := by
    intro i s t
    rw [variance_coord_sub_of_bridge (P := P i) (F := fun f : F => (f : X → ℝ))
      (ν := ν i) (fun f => hmem i f.1 f.2) (hm i) s t]
    exact (centeredL2Dist_toReal_sq_eq_variance (P := P i)
      (hmem i s.1 s.2) (hmem i t.1 t.2)).symm
  have hdV : ∀ i (r : ℝ), 0 < r → ∀ s t, d i s t < ENNReal.ofReal r →
      Var[fun z : LInf F => z s - z t; ν i] ≤ r ^ 2 := by
    intro i r _hr s t hst
    have hpy := eLpNorm_sub_toReal_sq_eq (P := P i) (hmem i s.1 s.2) (hmem i t.1 t.2)
    have hs : (d i s t).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hst
    have hp : 0 ≤ (d i s t).toReal := ENNReal.toReal_nonneg
    rw [hv i s t]
    change (d i s t).toReal ^ 2 = (ρ i s t).toReal ^ 2 + _ at hpy
    have hle : (ρ i s t).toReal ^ 2 ≤ (d i s t).toReal ^ 2 := by
      linarith [sq_nonneg (∫ x, (s : X → ℝ) x ∂P i - ∫ x, (t : X → ℝ) x ∂P i)]
    exact hle.trans (pow_le_pow_left₀ hp hs.le 2)
  have hρV : ∀ i (r : ℝ), 0 < r → ∀ s t, ρ i s t < ENNReal.ofReal r →
      Var[fun z : LInf F => z s - z t; ν i] ≤ r ^ 2 := by
    intro i r _hr s t hst
    rw [hv i s t]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_lt_of_lt_ofReal hst).le 2
  have hDE := uniform_integral_lInfModulus_of_gaussian_probability ν
    (fun i => (hg i).isGaussianProcess) (fun i => canonical_tight_of_compact (ν i) (ht i))
    d hdV (canonical_real_probability_radius ν d hOld)
  have hn : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset F, S.card ≤ N ∧
      ∀ f, ∃ g ∈ S, d i f g < ENNReal.ofReal a := by
    intro a ha
    obtain ⟨N, hN⟩ := hnet a ha
    refine ⟨N, fun i => ?_⟩
    obtain ⟨S, hSc, hSF, hCov⟩ := hN i
    obtain ⟨R, hRc, hR⟩ := canonical_subtype_net S hSF
      (fun f g => eLpNorm (f - g) 2 (P i)) (ENNReal.ofReal a) hCov
    exact ⟨R, hRc.trans hSc, hR⟩
  have htri : ∀ i s c t, d i s t ≤ d i s c + d i t c := by
    intro i s c t
    change eLpNorm ((s : X → ℝ) - (t : X → ℝ)) 2 (P i) ≤ _
    have he : (s : X → ℝ) - (t : X → ℝ) =
        ((s : X → ℝ) - (c : X → ℝ)) - ((t : X → ℝ) - (c : X → ℝ)) := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [he]
    exact eLpNorm_sub_le one_le_two
  have hρE := uniform_integral_lInfModulus_of_finite_covers ν d ρ
    (canonical_covers_of_nets d htri hn)
    (fun η hη => by
      obtain ⟨a, ha, hA⟩ := hDE η hη
      exact ⟨a, ha, hA a ha le_rfl⟩)
    (fun i r hr s t hst => canonical_bridge_abs_increment (hg i) s t hr (hρV i r hr s t hst))
  refine ⟨hρE, ?_⟩
  obtain ⟨a, ha, hA⟩ := hDE 1 one_pos
  obtain ⟨N, hN⟩ := hn a ha
  have hcoord : ∀ i (t : F), ∫ z : LInf F, |z t| ∂ν i ≤ 1 + B := fun i t =>
    canonical_coordinate_abs_bound (P i) (f := fun f : F => (f : X → ℝ))
      (ν := ν i) (fun f => hmem i f.1 f.2) (hB i) (hg i) t
  have hNorm := uniform_integrable_norm_of_modulus ν (fun i => (hg i).isGaussianProcess) d
    (by positivity : 0 ≤ 1 + B) (fun i => (hA a ha le_rfl i).1)
    (fun i => (hA a ha le_rfl i).2) hcoord hN
  exact ⟨1 + N * (1 + B), by positivity, hNorm⟩

/-- Canonical expectation-form uniform Donsker conclusion under the older L2
net/AEC assumptions, completing their source-metric output for Theorem 2.8.2
(van der Vaart and Wellner (2023), pp. 259–261). The ACTUAL tight bridge laws,
empirical weak convergence and uniform bounded-Lipschitz conclusions are kept.
Borell first supplies old L2 expectations; finite actual canonical-pair anchors
then supply intrinsic expectations. The class is nonempty and member/envelope
measurability and uniform square integrability are explicit. Integrability is
derived before real means. No intrinsic empirical AEC assumption is added. -/
theorem exists_uniformDonsker_canonical_of_l2 {F : Set (X → ℝ)}
    (hFne : F.Nonempty) (hFm : ∀ f ∈ F, Measurable f) {G : X → ℝ}
    (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hFG : ∀ f ∈ F, ∀ x, |f x| ≤ G x)
    (hSI : IsUniformlySqIntegrable P G)
    (hnet : ∀ a : ℝ, 0 < a → ∃ N : ℕ, ∀ i, ∃ S : Finset (X → ℝ), S.card ≤ N ∧
      (S : Set (X → ℝ)) ⊆ F ∧ ∀ f ∈ F, ∃ g ∈ S,
        eLpNorm (f - g) 2 (P i) < ENNReal.ofReal a)
    (hAEC : ∀ x : ℝ, 0 < x → ∀ η : ℝ≥0∞, 0 < η → ∃ a : ℝ, 0 < a ∧
      ∀ᶠ n in atTop, ∀ i, (Measure.pi fun _ : Fin n => P i)
        {y | ENNReal.ofReal x < empModulus (P i) F a y} ≤ η) :
    ∃ hGi : ∀ i, Integrable G (P i), ∃ ν : I → Measure (LInf F),
      (∀ i, IsProbabilityMeasure (ν i)) ∧
      (∀ i, ∀ a : ℝ, 0 < a → ∃ K : Set (LInf F), IsCompact K ∧
        ENNReal.ofReal (1 - a) ≤ ν i K) ∧
      (∀ i k (c : Fin k → F), (ν i).map (coordVec c) =
        multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i])) ∧
      (∀ i, WeakConv (fun n => Measure.pi fun _ : Fin n => P i)
        (fun _n y => empProcLInf (P i) (hGi i) hFG y) atTop (ν i)) ∧
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ i,
        Integrable (fun z => (lInfModulus
          (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g) (ENNReal.ofReal r) z).toReal)
            (ν i) ∧ ∫ z, (lInfModulus
              (fun f g : F => centeredL2Dist (P i) (f : X → ℝ) g)
                (ENNReal.ofReal r) z).toReal ∂ν i ≤ η) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ i, Integrable (fun z : LInf F => ‖z‖) (ν i) ∧
        ∫ z : LInf F, ‖z‖ ∂ν i ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
        outerBLDist (Measure.pi fun _ : Fin n => P i)
          (fun y => empProcLInf (P i) (hGi i) hFG y) (ν i) ≤ ε := by
  obtain ⟨B, hB0, hB⟩ := hSI.exists_integral_sq_le hGm hG0
  let hGi : ∀ i, Integrable G (P i) := fun i => (hB i).1.integrable one_le_two
  have hmem : ∀ i, ∀ f ∈ F, MemLp f 2 (P i) := fun i f hf =>
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_mono_real (hFm f hf).aestronglyMeasurable (hFG f hf)).trans_lt (hB i).1.eLpNorm_lt_top
  obtain ⟨ν, hν, ht, hmarg, hw, hp, hBL⟩ :=
    exists_uniformPreGaussian_uniformDonsker hFne hFm hGm hG0 hFG hSI hGi hnet hAEC
  have : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hm : ∀ i k (c : Fin k → F), (ν i).map (coordVec c) =
      multivariateGaussian 0 (Matrix.of fun j l => cov[(c j : X → ℝ), (c l : X → ℝ); P i]) := by
    intro i k c
    change (ν i).map (fun z => (WithLp.toLp 2 (fun j => z (c j)) :
      EuclideanSpace ℝ (Fin k))) = _
    simpa only [covariance] using hmarg k c i
  have hs : ∀ i (f : F), ∫ x, (f : X → ℝ) x ^ 2 ∂P i ≤ B := by
    intro i f
    calc (∫ x, (f : X → ℝ) x ^ 2 ∂P i) ≤ ∫ x, G x ^ 2 ∂P i :=
        integral_mono ((hmem i f.1 f.2).integrable_sq) (hB i).1.integrable_sq fun x => by
          have h := (sq_le_sq₀ (abs_nonneg ((f : X → ℝ) x)) (hG0 x)).2 (hFG f.1 f.2 x)
          simpa only [sq_abs] using h
      _ ≤ B := (hB i).2
  obtain ⟨hCanon, hNorm⟩ := canonical_law_expectations (P := P) (F := F)
    hmem hB0 hs hnet ν ht hm hp
  exact ⟨hGi, ν, hν, ht, hm, hw, hCanon, hNorm, hBL⟩

end EmpiricalProcess
