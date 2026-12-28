/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.FairBoolIndependenceBootstrap
import EmpiricalProcess.Statistics.DeltaMethodExamplesCov

/-!
# The original independence process and the same pinned null law

Problem 3.11.4 (van der Vaart and Wellner (2023), p. 558) concerns the
ORIGINAL process of §3.9, pp. 513–514. The singleton indicator classes
satisfy the original Donsker hypotheses. Its norm is proved equal to the
sample-only statistic. The original centered-product null limit, after
its actual index transport to Unit, is the SAME Gaussian law as the
actual bootstrap. A proper scalar CLT and one-coordinate reconstruction
identify the whole singleton path law, not merely its variance.
-/

namespace EmpiricalProcess.FairBoolIndependence

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The actual singleton marginal function class of the Bool independence
test (§3.9, p. 513; Problem 3.11.4, p. 558). -/
abbrev indicatorClass : Set (Bool → ℝ) := {indicatorTrue}

private theorem indicator_memLp : MemLp indicatorTrue 2 fairLaw :=
  memLp_of_abs_le_one (measurable_of_countable _)
    (fun b => by cases b <;> norm_num [indicatorTrue]) 2

/-- The three ORIGINAL Donsker classes required by the independence
process theorem on p. 514, discharged for the Problem 3.11.4 model (p. 558).
These concern the centered product and the two original marginal lifts. -/
theorem isDonsker_centeredProdClass_and_lifts :
    IsDonsker nullLaw (centeredProdClass nullLaw indicatorClass indicatorClass) ∧
      IsDonsker nullLaw (liftFstClass (𝒴 := Bool) indicatorClass) ∧
        IsDonsker nullLaw (liftSndClass (𝒳 := Bool) indicatorClass) := by
  have hm : Measurable indicatorTrue := measurable_of_countable _
  have hab : ∀ b, |indicatorTrue b| ≤ 1 := by
    intro b
    cases b <;> norm_num [indicatorTrue]
  unfold nullLaw
  constructor
  · rw [centeredProdClass, image2_singleton]
    exact isDonsker_singleton (measurable_centeredProd hm hm)
      (memLp_centeredProd_prod hm hm indicator_memLp indicator_memLp)
  · constructor
    · rw [liftFstClass, image_singleton]
      exact isDonsker_singleton (hm.comp measurable_fst)
        (memLp_of_abs_le_one (hm.comp measurable_fst) (fun z => hab z.1) 2)
    · rw [liftSndClass, image_singleton]
      exact isDonsker_singleton (hm.comp measurable_snd)
        (memLp_of_abs_le_one (hm.comp measurable_snd) (fun z => hab z.2) 2)

private noncomputable def indicatorPair : indicatorClass × indicatorClass :=
  (⟨indicatorTrue, rfl⟩, ⟨indicatorTrue, rfl⟩)

private theorem indicatorPair_unique (p : indicatorClass × indicatorClass) :
    p = indicatorPair := by
  apply Prod.ext
  · apply Subtype.ext
    exact p.1.2
  · apply Subtype.ext
    exact p.2.2

/-- The actual singleton-product index transport to Unit for comparing
the original and bootstrap null laws in Problem 3.11.4 (p. 558). -/
noncomputable def reindexProcess : LInf (indicatorClass × indicatorClass) → LInf Unit :=
  lInfPrecomp fun _ => indicatorPair

private theorem continuous_reindexProcess : Continuous reindexProcess :=
  continuous_lInfPrecomp _

/-- The actual index transport preserves the entire original sup norm
for the singleton test (§3.9, p. 513; Problem 3.11.4, p. 558). -/
theorem norm_reindexProcess (z : LInf (indicatorClass × indicatorClass)) :
    ‖reindexProcess z‖ = ‖z‖ := by
  have hn : ‖z‖ = |z indicatorPair| := by
    apply le_antisymm
    · apply lp.norm_le_of_forall_le (abs_nonneg _)
      intro p
      simpa only [indicatorPair_unique p, Real.norm_eq_abs] using (le_refl |z indicatorPair|)
    · simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero z indicatorPair
  rw [hn]
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (abs_nonneg _)
    intro t
    change |z indicatorPair| ≤ |z indicatorPair|
    exact le_rfl
  · have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (reindexProcess z) ()
    change |z indicatorPair| ≤ ‖reindexProcess z‖ at h
    exact h

/-- EXACT identity with the ORIGINAL `indepProc` norm of §3.9, p. 513,
for the sample statistic used in Problem 3.11.4 (p. 558). The bounding
proofs may be any witnesses; fully discharged witnesses are supplied by
`isDonsker_centeredProdClass_and_lifts`. No replacement process is defined here. -/
theorem norm_indepProc_eq_statistic
    (hBC : IsPointwiseCenteredBounded nullLaw
      (centeredProdClass nullLaw indicatorClass indicatorClass))
    (hBA : IsPointwiseCenteredBounded nullLaw (liftFstClass (𝒴 := Bool) indicatorClass))
    (hBB : IsPointwiseCenteredBounded nullLaw (liftSndClass (𝒳 := Bool) indicatorClass))
    {n : ℕ} (y : Fin n → Bool × Bool) : ‖indepProc hBC hBA hBB y‖ = statistic y := by
  let z : ℕ → Bool × Bool := fun _ => (false, false)
  have he : reindexProcess (indepProc hBC hBA hBB y) = bootstrapProcess z n y := by
    ext t
    rw [bootstrapProcess_apply]
    change indepProc hBC hBA hBB y indicatorPair = _
    exact indepProc_prod_apply (P := fairLaw) (Q := fairLaw) hBC hBA hBB y indicatorPair
      (indicator_memLp.integrable one_le_two) (indicator_memLp.integrable one_le_two)
  calc ‖indepProc hBC hBA hBB y‖ = ‖reindexProcess (indepProc hBC hBA hBB y)‖ :=
      (norm_reindexProcess _).symm
    _ = ‖bootstrapProcess z n y‖ := by rw [he]
    _ = _ := norm_bootstrapProcess z n y

private theorem unit_measure_eq_of_map_eval_eq (μ ν : Measure (LInf Unit))
    (he : μ.map (fun z => z ()) = ν.map (fun z => z ())) : μ = ν := by
  let c : ℝ → LInf Unit := fun v => lInfOfFintype fun _ => v
  have hc : Measurable c :=
    (lipschitzWith_lInfOfFintype.continuous.comp (continuous_pi fun _ => continuous_id)).measurable
  have hi : c ∘ (fun z : LInf Unit => z ()) = id := by
    funext z
    ext t
    cases t
    rfl
  have hm (L : Measure (LInf Unit)) :
      (L.map (fun z => z ())).map c = L := by
    rw [Measure.map_map hc (continuous_apply_linf ()).measurable, hi, Measure.map_id]
  rw [← hm μ, ← hm ν, he]

private noncomputable def productIndex :
    centeredProdClass nullLaw indicatorClass indicatorClass :=
  centeredProdIndex nullLaw indicatorClass indicatorClass indicatorPair

/-- The ORIGINAL centered-product null weak limit in Problem 3.11.4
(p. 558), after its native singleton-product transport to Unit, is the
SAME explicit N(0,1/16) path law as the actual bootstrap (p. 516).
The weak-limit input here is an identification lemma for use with the
derived original Donsker theorem; scalar CLT uniqueness pins a law, not
just a matching variance. No new coupling of auxiliary Gaussians is needed. -/
theorem limit_map_reindex_eq_gaussianLaw
    (hBC : IsPointwiseCenteredBounded nullLaw
      (centeredProdClass nullLaw indicatorClass indicatorClass))
    {ν : Measure (LInf (centeredProdClass nullLaw indicatorClass indicatorClass))}
    [IsProbabilityMeasure ν]
    (hw : WeakConv (fun _ : ℕ => canonLaw nullLaw)
      (fun n ω => empProcLInfOf nullLaw hBC (seqTake n ω)) atTop ν) :
    Measure.map reindexProcess
      (ν.map (lInfPrecomp (centeredProdIndex nullLaw indicatorClass indicatorClass))) =
        gaussianLaw := by
  let cp := centeredProd nullLaw indicatorTrue indicatorTrue
  have h2 : MemLp cp 2 nullLaw := memLp_centeredProd_prod
    (measurable_of_countable _) (measurable_of_countable _)
      indicator_memLp indicator_memLp
  have hG := weakConv_empProc_gaussianReal nullLaw
    (measurable_centeredProd (measurable_of_countable _) (measurable_of_countable _)) h2
  have hv : Var[cp; nullLaw] = 1 / 16 := centered_product_moments.2.1
  rw [hv] at hG
  have hi : (productIndex : Bool × Bool → ℝ) = cp := by rfl
  have hS : WeakConv (fun _ : ℕ => canonLaw nullLaw)
      (fun n ω => empProc nullLaw cp (seqTake n ω)) atTop
        (ν.map (fun z => z productIndex)) := by
    simpa only [empProcLInfOf_apply, Function.comp_def, hi] using
      hw.map (continuous_apply_linf productIndex)
  have hscalar : ν.map (fun z => z productIndex) = gaussianReal 0 (1 / 16 : ℝ).toNNReal :=
    hS.unique hG
  apply unit_measure_eq_of_map_eval_eq
  calc
    Measure.map (fun z : LInf Unit => z ()) (Measure.map reindexProcess
        (ν.map (lInfPrecomp (centeredProdIndex nullLaw indicatorClass indicatorClass)))) =
          ν.map (fun z => z productIndex) := by
      rw [Measure.map_map (continuous_apply_linf ()).measurable
        continuous_reindexProcess.measurable,
        Measure.map_map ((continuous_apply_linf ()).measurable.comp
          continuous_reindexProcess.measurable) (continuous_lInfPrecomp _).measurable]
      rfl
    _ = _ := hscalar
    _ = _ := gaussianLaw_map_eval.symm

end EmpiricalProcess.FairBoolIndependence
