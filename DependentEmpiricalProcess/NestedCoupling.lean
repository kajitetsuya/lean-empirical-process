/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn

/-!
# Coupling that is maximal at every time

Let `ν` and `π` be finite measures on `E × (Fin m → 𝒳)` with the same distribution of the first coordinate. There is one
coupling of `(e, y)` with distribution `ν` and `(e', y')` with distribution `π` such that `e = e'` and such that, for every
time `i`, the futures `(y i, y (i + 1), …)` and `(y' i, y' (i + 1), …)` differ with the smallest possible probability
(`exists_nested_coupling`). Goldstein (1979) found such couplings of two processes; Rio (2017), Theorem 5.1. The bound
is stated in the finer form of the distribution of `y i` on the event `y i ≠ y' i`, which is needed for sums of functions.

The coupling is built from the last time to the first. In each step the common part of the two measures is put on the
diagonal, and the rest of the earlier coupling is extended with conditional distributions.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DependentEmpiricalProcess

section CommonPart

variable {C : Type*} {mC : MeasurableSpace C}

theorem measurable_prodMk_self : Measurable fun c : C => (c, c) := measurable_id.prodMk measurable_id

/-- The largest common part of two finite measures. -/
theorem exists_commonPart (ν π : Measure C) [IsFiniteMeasure ν] [IsFiniteMeasure π] :
    ∃ ρ : Measure C, ρ ≤ ν ∧ ρ ≤ π ∧ (∀ σ : Measure C, σ ≤ ν → σ ≤ π → σ ≤ ρ) ∧ ν ≤ ρ + (ν - π) ∧ π ≤ ρ + (π - ν) := by
  obtain ⟨H, hH, h1, h2⟩ := hahn_decomposition (μ := π) (ν := ν)
  have h1' : ν.restrict H ≤ π.restrict H := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h1 _ (ht.inter hH) inter_subset_right
  have h2' : π.restrict Hᶜ ≤ ν.restrict Hᶜ := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h2 _ (ht.inter hH.compl) inter_subset_right
  have key : ∀ (α β : Measure C) [IsFiniteMeasure α] [IsFiniteMeasure β], α ≤ (α - β) + β := fun α β _ _ => by
    obtain ⟨G, hG, g1, g2⟩ := hahn_decomposition (μ := β) (ν := α)
    have g1' : α.restrict G ≤ β.restrict G := Measure.le_iff.2 fun t ht => by
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
      exact g1 _ (ht.inter hG) inter_subset_right
    have g2' : β.restrict Gᶜ ≤ α.restrict Gᶜ := Measure.le_iff.2 fun t ht => by
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
      exact g2 _ (ht.inter hG.compl) inter_subset_right
    calc α = α.restrict G + α.restrict Gᶜ := (Measure.restrict_add_restrict_compl hG).symm
      _ = α.restrict G + ((α - β).restrict Gᶜ + β.restrict Gᶜ) := by
          rw [Measure.restrict_sub_eq_restrict_sub_restrict hG.compl, Measure.sub_add_cancel_of_le g2']
      _ ≤ β.restrict G + ((α - β) + β.restrict Gᶜ) := by gcongr; exact Measure.restrict_le_self
      _ = (α - β) + (β.restrict G + β.restrict Gᶜ) := by ac_rfl
      _ = (α - β) + β := by rw [Measure.restrict_add_restrict_compl hG]
  refine ⟨ν.restrict H + π.restrict Hᶜ, ?_, ?_, fun σ hν hπ => ?_, ?_, ?_⟩
  · exact (add_le_add_right h2' _).trans_eq (Measure.restrict_add_restrict_compl hH)
  · exact (add_le_add_left h1' _).trans_eq (Measure.restrict_add_restrict_compl hH)
  · rw [← Measure.restrict_add_restrict_compl (μ := σ) hH]
    exact add_le_add (Measure.restrict_mono_measure hν _) (Measure.restrict_mono_measure hπ _)
  · calc ν = ν.restrict H + ν.restrict Hᶜ := (Measure.restrict_add_restrict_compl hH).symm
      _ ≤ ν.restrict H + ((ν - π) + π).restrict Hᶜ := by
          gcongr; exact key ν π
      _ ≤ ν.restrict H + ((ν - π) + π.restrict Hᶜ) := by
          rw [Measure.restrict_add]; gcongr; exact Measure.restrict_le_self
      _ = _ := by ac_rfl
  · calc π = π.restrict H + π.restrict Hᶜ := (Measure.restrict_add_restrict_compl hH).symm
      _ ≤ ((π - ν) + ν).restrict H + π.restrict Hᶜ := by
          gcongr; exact key π ν
      _ ≤ ((π - ν) + ν.restrict H) + π.restrict Hᶜ := by
          rw [Measure.restrict_add]; gcongr; exact Measure.restrict_le_self
      _ = _ := by ac_rfl

/-- Two finite measures are the sums of a common part and of the positive parts of their differences. -/
theorem exists_commonPart_eq (ν π : Measure C) [IsFiniteMeasure ν] [IsFiniteMeasure π] :
    ∃ ρ : Measure C, IsFiniteMeasure ρ ∧ ν = ρ + (ν - π) ∧ π = ρ + (π - ν) := by
  obtain ⟨ρ, h1, h2, -, h4, h5⟩ := exists_commonPart ν π
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ h1
  have key : ∀ α β : Measure C, ρ ≤ α → ρ ≤ β → ρ + (α - β) ≤ α := fun α β h1 h2 => by
    have h : α - β ≤ α - ρ := Measure.sub_le_of_le_add (by
      calc α = (α - ρ) + ρ := (Measure.sub_add_cancel_of_le h1).symm
        _ ≤ _ := by gcongr)
    calc ρ + (α - β) ≤ ρ + (α - ρ) := by gcongr
      _ = α := by rw [add_comm, Measure.sub_add_cancel_of_le h1]
  exact ⟨ρ, hρ, le_antisymm h4 (key ν π h1 h2), le_antisymm h5 (key π ν h2 h1)⟩

theorem sub_univ_le {ν π : Measure C} [IsFiniteMeasure ν] [IsFiniteMeasure π] {b : ℝ≥0∞}
    (hb : ∀ D, MeasurableSet D → ν D ≤ π D + b) : (ν - π) univ ≤ b := by
  obtain ⟨H, hH, h1, h2⟩ := hahn_decomposition (μ := π) (ν := ν)
  have h1' : ν.restrict H ≤ π.restrict H := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h1 _ (ht.inter hH) inter_subset_right
  have h2' : π.restrict Hᶜ ≤ ν.restrict Hᶜ := Measure.le_iff.2 fun t ht => by
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact h2 _ (ht.inter hH.compl) inter_subset_right
  rw [← measure_add_measure_compl hH, Measure.sub_apply_eq_zero_of_restrict_le_restrict h1' hH, zero_add,
    ← Measure.restrict_apply_univ, Measure.restrict_sub_eq_restrict_sub_restrict hH.compl, Measure.sub_apply .univ h2',
    Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact tsub_le_iff_left.2 (hb _ hH.compl)

theorem le_sub_add (ν π : Measure C) [IsFiniteMeasure ν] [IsFiniteMeasure π] : ν ≤ (ν - π) + π := by
  obtain ⟨ρ, -, h2, -, h4, -⟩ := exists_commonPart ν π
  exact h4.trans (by rw [add_comm]; gcongr)

/-- The positive part of a difference of measures can only become smaller under a map. -/
theorem map_sub_map_le {D : Type*} {mD : MeasurableSpace D} (ν π : Measure C) [IsFiniteMeasure ν] [IsFiniteMeasure π]
    {g : C → D} (hg : Measurable g) : ν.map g - π.map g ≤ (ν - π).map g :=
  Measure.sub_le_of_le_add ((Measure.map_mono (le_sub_add ν π) hg).trans_eq (Measure.map_add _ _ hg))

/-- If a coupling has a common part of `ν` and `π` on the diagonal, then the first variable has a distribution at most
`ν - π` on every event that does not meet the diagonal. -/
theorem setLIntegral_le_of_diag_le {ν δ ρ : Measure C} [IsFiniteMeasure ν] {γ : Measure (C × C)} {φ : C × C → C}
    (hφ : Measurable φ) (hφd : ∀ c, φ (c, c) = c) (h1 : γ.map φ = ν) (h2 : ρ.map (fun c => (c, c)) ≤ γ)
    (h3 : ν ≤ ρ + δ) {N : Set (C × C)} (hN : MeasurableSet N) (hNd : ∀ c, (c, c) ∉ N) {g : C → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ p in N, g (φ p) ∂γ ≤ ∫⁻ c, g c ∂δ := by
  have hd : Measurable fun c : C => (c, c) := measurable_prodMk_self
  have hγ : IsFiniteMeasure γ := ⟨by
    rw [← preimage_univ (f := φ), ← Measure.map_apply hφ .univ, h1]; exact measure_lt_top _ _⟩
  have hρ' : IsFiniteMeasure (ρ.map fun c => (c, c)) := isFiniteMeasure_of_le _ h2
  have hρ : IsFiniteMeasure ρ := ⟨by
    have := measure_lt_top (ρ.map fun c => (c, c)) univ
    rwa [Measure.map_apply hd .univ, preimage_univ] at this⟩
  set γ0 := γ - ρ.map fun c => (c, c) with hγ0
  have e : γ0 + ρ.map (fun c => (c, c)) = γ := Measure.sub_add_cancel_of_le h2
  have h4 : γ0.map φ ≤ δ := by
    have h5 : ρ + γ0.map φ ≤ ρ + δ := by
      refine le_trans (le_of_eq ?_) h3
      rw [← h1, ← e, Measure.map_add _ _ hφ, Measure.map_map hφ hd, add_comm]
      congr 1
      have : (φ ∘ fun c => (c, c)) = id := funext hφd
      rw [this, Measure.map_id]
    refine Measure.le_iff.2 fun s hs => ?_
    have := Measure.le_iff.1 h5 s hs
    rw [_root_.add_apply, _root_.add_apply] at this
    exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 this
  calc ∫⁻ p in N, g (φ p) ∂γ = ∫⁻ p in N, g (φ p) ∂γ0 := by
        conv_lhs => rw [← e]
        rw [Measure.restrict_add, lintegral_add_measure]
        have : (ρ.map fun c => (c, c)).restrict N = 0 := by
          rw [Measure.restrict_eq_zero, Measure.map_apply hd hN]
          convert measure_empty (μ := ρ)
          ext c; simpa using hNd c
        rw [this, lintegral_zero_measure, add_zero]
    _ ≤ ∫⁻ p, g (φ p) ∂γ0 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ c, g c ∂(γ0.map φ) := (lintegral_map hg hφ).symm
    _ ≤ _ := lintegral_mono' h4 le_rfl

end CommonPart

section Extend

variable {C Y : Type*} {mC : MeasurableSpace C} [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- A coupling of first coordinates extends to a coupling of two measures on `C × Y`, with independent conditional
distributions of the second coordinates. -/
theorem exists_extend (ν π : Measure (C × Y)) [IsFiniteMeasure ν] [IsFiniteMeasure π] (γ : Measure (C × C))
    [IsFiniteMeasure γ] (h1 : γ.map Prod.fst = ν.fst) (h2 : γ.map Prod.snd = π.fst) :
    ∃ γ' : Measure ((C × Y) × (C × Y)), γ'.map (fun p => (p.1.1, p.2.1)) = γ ∧ γ'.map Prod.fst = ν ∧
      γ'.map Prod.snd = π := by
  set κ1 : Kernel (C × C) Y := ν.condKernel.comap Prod.fst measurable_fst with hκ1
  set κ2 : Kernel (C × C) Y := π.condKernel.comap Prod.snd measurable_snd with hκ2
  set η : Measure ((C × C) × (Y × Y)) := γ ⊗ₘ (κ1 ×ₖ κ2) with hη
  have hr : Measurable fun q : (C × C) × (Y × Y) => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
  refine ⟨η.map fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, ?_, ?_⟩
  · rw [Measure.map_map (by fun_prop) hr]
    exact Measure.fst_compProd γ (κ1 ×ₖ κ2)
  · rw [Measure.map_map measurable_fst hr]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop), hη, Measure.lintegral_compProd (by fun_prop)]
    have : ∀ c : C × C, ∫⁻ y, f ((Prod.fst ∘ fun q : (C × C) × (Y × Y) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) (c, y))
        ∂(κ1 ×ₖ κ2) c = ∫⁻ y, f (c.1, y) ∂ν.condKernel c.1 := fun c => by
      have e : (κ1 ×ₖ κ2).map Prod.fst = κ1 := by rw [← Kernel.fst_eq, Kernel.fst_prod]
      have e' : ν.condKernel c.1 = ((κ1 ×ₖ κ2) c).map Prod.fst := by
        rw [← Kernel.map_apply _ measurable_fst, e]; rfl
      rw [e', lintegral_map (by fun_prop) measurable_fst]
      rfl
    simp_rw [this]
    have hm : Measurable fun c : C => ∫⁻ y, f (c, y) ∂ν.condKernel c := by
      exact Measurable.lintegral_kernel_prod_right' hf
    rw [← lintegral_map (f := fun c : C => ∫⁻ y, f (c, y) ∂ν.condKernel c) hm measurable_fst, h1,
      ← Measure.lintegral_compProd hf, ν.disintegrate ν.condKernel]
  · rw [Measure.map_map measurable_snd hr]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (by fun_prop), hη, Measure.lintegral_compProd (by fun_prop)]
    have : ∀ c : C × C, ∫⁻ y, f ((Prod.snd ∘ fun q : (C × C) × (Y × Y) => ((q.1.1, q.2.1), (q.1.2, q.2.2))) (c, y))
        ∂(κ1 ×ₖ κ2) c = ∫⁻ y, f (c.2, y) ∂π.condKernel c.2 := fun c => by
      have e : (κ1 ×ₖ κ2).map Prod.snd = κ2 := by rw [← Kernel.snd_eq, Kernel.snd_prod]
      have e' : π.condKernel c.2 = ((κ1 ×ₖ κ2) c).map Prod.snd := by
        rw [← Kernel.map_apply _ measurable_snd, e]; rfl
      rw [e', lintegral_map (by fun_prop) measurable_snd]
      rfl
    simp_rw [this]
    have hm : Measurable fun c : C => ∫⁻ y, f (c, y) ∂π.condKernel c := by
      exact Measurable.lintegral_kernel_prod_right' hf
    rw [← lintegral_map (f := fun c : C => ∫⁻ y, f (c, y) ∂π.condKernel c) hm measurable_snd, h2,
      ← Measure.lintegral_compProd hf, π.disintegrate π.condKernel]

/-- **One step of the coupling.** A coupling `γ` of the first marginals extends to a coupling of `ν` and `π` with a given
common part `ρ` on the diagonal, provided that `γ` has the first marginal of `ρ` on its diagonal. -/
theorem exists_extend_diag (ν π ρ : Measure (C × Y)) [IsFiniteMeasure ν] [IsFiniteMeasure π] (hν : ρ ≤ ν) (hπ : ρ ≤ π)
    (γ : Measure (C × C)) [IsFiniteMeasure γ] (h1 : γ.map Prod.fst = ν.fst) (h2 : γ.map Prod.snd = π.fst)
    (h3 : ρ.fst.map (fun c => (c, c)) ≤ γ) :
    ∃ γ' : Measure ((C × Y) × (C × Y)), γ'.map (fun p => (p.1.1, p.2.1)) = γ ∧ γ'.map Prod.fst = ν ∧
      γ'.map Prod.snd = π ∧ ρ.map (fun c => (c, c)) ≤ γ' := by
  have hρ : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ hν
  have hd : Measurable fun c : C => (c, c) := measurable_prodMk_self
  have hd' : Measurable fun c : C × Y => (c, c) := measurable_id.prodMk measurable_id
  have : IsFiniteMeasure (ρ.fst.map fun c => (c, c)) := isFiniteMeasure_of_le _ h3
  set γ0 := γ - ρ.fst.map fun c => (c, c) with hγ0
  have e0 : γ0 + ρ.fst.map (fun c => (c, c)) = γ := Measure.sub_add_cancel_of_le h3
  have eν : ν - ρ + ρ = ν := Measure.sub_add_cancel_of_le hν
  have eπ : π - ρ + ρ = π := Measure.sub_add_cancel_of_le hπ
  have cancel : ∀ {α β δ : Measure C} [IsFiniteMeasure δ], α + δ = β + δ → α = β := fun {α β δ _} h => by
    ext s hs
    have := congrArg (· s) h
    simp only [_root_.add_apply] at this
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 this
  have f1 : γ0.map Prod.fst = (ν - ρ).fst := by
    refine cancel (δ := ρ.fst) ?_
    have a := congrArg (Measure.map Prod.fst) e0
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hd, h1] at a
    have b := congrArg Measure.fst eν
    rw [Measure.fst, Measure.map_add _ _ measurable_fst] at b
    refine Eq.trans ?_ (a.trans b.symm)
    congr 1
    exact Measure.map_id.symm
  have f2 : γ0.map Prod.snd = (π - ρ).fst := by
    refine cancel (δ := ρ.fst) ?_
    have a := congrArg (Measure.map Prod.snd) e0
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hd, h2] at a
    have b := congrArg Measure.fst eπ
    rw [Measure.fst, Measure.map_add _ _ measurable_fst] at b
    refine Eq.trans ?_ (a.trans b.symm)
    congr 1
    exact Measure.map_id.symm
  obtain ⟨σ, s1, s2, s3⟩ := exists_extend (ν - ρ) (π - ρ) γ0 f1 f2
  refine ⟨σ + ρ.map fun c => (c, c), ?_, ?_, ?_, Measure.le_add_left le_rfl⟩
  · rw [Measure.map_add _ _ (by fun_prop), s1, Measure.map_map (by fun_prop) hd']
    refine Eq.trans ?_ e0
    congr 1
    rw [Measure.fst, Measure.map_map hd measurable_fst]
    rfl
  · rw [Measure.map_add _ _ measurable_fst, s2, Measure.map_map measurable_fst hd']
    exact (congrArg (_ + ·) Measure.map_id).trans eν
  · rw [Measure.map_add _ _ measurable_snd, s3, Measure.map_map measurable_snd hd']
    exact (congrArg (_ + ·) Measure.map_id).trans eπ

/-- The coordinates of a tuple from time `i` on, together with the first component. -/
def futureFrom {E 𝒳 : Type*} {m : ℕ} (i : Fin m) (p : E × (Fin m → 𝒳)) : E × ({j : Fin m // i ≤ j} → 𝒳) :=
  (p.1, fun j => p.2 j)

theorem measurable_futureFrom {E 𝒳 : Type*} [MeasurableSpace E] [MeasurableSpace 𝒳] {m : ℕ} (i : Fin m) :
    Measurable (futureFrom (E := E) (𝒳 := 𝒳) i) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply (j : Fin m)).comp measurable_snd)

/-- The coordinate at time `i`. -/
def headAt {E 𝒳 : Type*} {m : ℕ} (i : Fin m) (p : E × ({j : Fin m // i ≤ j} → 𝒳)) : 𝒳 := p.2 ⟨i, le_rfl⟩

theorem measurable_headAt {E 𝒳 : Type*} [MeasurableSpace E] [MeasurableSpace 𝒳] {m : ℕ} (i : Fin m) :
    Measurable (headAt (E := E) (𝒳 := 𝒳) i) := (measurable_pi_apply _).comp measurable_snd

/-- **Coupling that is maximal at every time.** Two finite measures on `E × (Fin m → 𝒳)` with the same first marginal
have a coupling in which the first components agree, and in which `y i` and `y' i`, on the event that they differ, have
distributions at most the positive parts of the differences of the distributions of `(e, (y j) for j ≥ i)`. -/
theorem exists_nested_coupling {E 𝒳 : Type*} [MeasurableSpace E] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳]
    [Nonempty 𝒳] (m : ℕ) (ν π : Measure (E × (Fin m → 𝒳))) [IsFiniteMeasure ν] [IsFiniteMeasure π]
    (h : ν.fst = π.fst) :
    ∃ γ : Measure ((E × (Fin m → 𝒳)) × (E × (Fin m → 𝒳))), γ.map Prod.fst = ν ∧ γ.map Prod.snd = π ∧
      γ.map (fun p => (p.1.1, p.2.1)) = ν.fst.map (fun e => (e, e)) ∧
      ∀ (i : Fin m) (g : 𝒳 → ℝ≥0∞), Measurable g →
        ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.1.2 i) ∂γ ≤
          ∫⁻ q, g (headAt i q) ∂(ν.map (futureFrom i) - π.map (futureFrom i)) ∧
        ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.2.2 i) ∂γ ≤
          ∫⁻ q, g (headAt i q) ∂(π.map (futureFrom i) - ν.map (futureFrom i)) := by
  -- the coupling also has every common part of `ν` and `π` on its diagonal
  suffices H : ∀ (m : ℕ) (ν π : Measure (E × (Fin m → 𝒳))) [IsFiniteMeasure ν] [IsFiniteMeasure π], ν.fst = π.fst →
      ∃ γ : Measure ((E × (Fin m → 𝒳)) × (E × (Fin m → 𝒳))), γ.map Prod.fst = ν ∧ γ.map Prod.snd = π ∧
      γ.map (fun p => (p.1.1, p.2.1)) = ν.fst.map (fun e => (e, e)) ∧
      (∀ σ : Measure (E × (Fin m → 𝒳)), σ ≤ ν → σ ≤ π → σ.map (fun c => (c, c)) ≤ γ) ∧
      ∀ (i : Fin m) (g : 𝒳 → ℝ≥0∞), Measurable g →
        ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.1.2 i) ∂γ ≤
          ∫⁻ q, g (headAt i q) ∂(ν.map (futureFrom i) - π.map (futureFrom i)) ∧
        ∫⁻ p in {p | p.1.2 i ≠ p.2.2 i}, g (p.2.2 i) ∂γ ≤
          ∫⁻ q, g (headAt i q) ∂(π.map (futureFrom i) - ν.map (futureFrom i)) by
    obtain ⟨γ, a, b, c, -, d⟩ := H m ν π h
    exact ⟨γ, a, b, c, d⟩
  clear * -
  intro m
  induction m with
  | zero =>
    intro ν π _ _ h
    have hd : Measurable fun c : E × (Fin 0 → 𝒳) => (c, c) := measurable_id.prodMk measurable_id
    have hs : Measurable fun e : E => (e, (Fin.elim0 : Fin 0 → 𝒳)) := measurable_id.prodMk measurable_const
    have h' : ν = π := by
      have := congrArg (Measure.map fun e : E => (e, (Fin.elim0 : Fin 0 → 𝒳))) h
      rw [Measure.fst, Measure.fst, Measure.map_map hs measurable_fst, Measure.map_map hs measurable_fst] at this
      have e : ((fun e : E => (e, (Fin.elim0 : Fin 0 → 𝒳))) ∘ Prod.fst) = id := by
        ext1 p; exact Prod.ext rfl (Subsingleton.elim _ _)
      rwa [e, Measure.map_id, Measure.map_id] at this
    subst h'
    refine ⟨ν.map fun c => (c, c), ?_, ?_, ?_, fun σ h1 _ => Measure.map_mono h1 hd, fun i => i.elim0⟩
    · rw [Measure.map_map measurable_fst hd]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hd]; exact Measure.map_id
    · rw [Measure.map_map (by fun_prop) hd, Measure.fst, Measure.map_map measurable_prodMk_self measurable_fst]
      rfl
  | succ m ih =>
    intro ν π _ _ h
    -- split the tuple into the first coordinate and the rest
    set C := E × (Fin m → 𝒳)
    let φ : E × (Fin (m + 1) → 𝒳) → C × 𝒳 := fun p => ((p.1, Fin.tail p.2), p.2 0)
    let ψ : C × 𝒳 → E × (Fin (m + 1) → 𝒳) := fun p => (p.1.1, Fin.cons p.2 p.1.2)
    have hφ : Measurable φ := by
      refine (measurable_fst.prodMk (measurable_pi_iff.2 fun j => ?_)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
      exact (measurable_pi_apply j.succ).comp measurable_snd
    have hψ : Measurable ψ := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j => ?_)
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [ψ] using measurable_snd
      · simpa [ψ] using show Measurable fun x : C × 𝒳 => x.1.2 j from
          (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have hψφ : ψ ∘ φ = id := by ext1 p; simp [φ, ψ, Fin.cons_self_tail]
    have hφψ : φ ∘ ψ = id := by ext1 p; simp [φ, ψ, Fin.tail_cons]
    have hτ : Measurable fun p : E × (Fin (m + 1) → 𝒳) => (φ p).1 := measurable_fst.comp hφ
    set νt : Measure C := (ν.map φ).fst with hνt
    set πt : Measure C := (π.map φ).fst with hπt
    have eνt : νt = ν.map fun p => (φ p).1 := by rw [hνt, Measure.fst, Measure.map_map measurable_fst hφ]; rfl
    have eπt : πt = π.map fun p => (φ p).1 := by rw [hπt, Measure.fst, Measure.map_map measurable_fst hφ]; rfl
    have hft : νt.fst = ν.fst := by rw [eνt, Measure.fst, Measure.map_map measurable_fst hτ]; rfl
    have hft' : πt.fst = π.fst := by rw [eπt, Measure.fst, Measure.map_map measurable_fst hτ]; rfl
    obtain ⟨γt, t1, t2, t3, t4, t5⟩ := ih νt πt (by rw [hft, hft', h])
    have : IsFiniteMeasure γt := ⟨by
      rw [← preimage_univ (f := (Prod.fst : C × C → C)), ← Measure.map_apply measurable_fst .univ, t1]
      exact measure_lt_top _ _⟩
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := exists_commonPart (ν.map φ) (π.map φ)
    obtain ⟨γ', g1, g2, g3, g4⟩ := exists_extend_diag (ν.map φ) (π.map φ) ρ r1 r2 γt t1 t2
      (t4 _ (Measure.map_mono r1 measurable_fst) (Measure.map_mono r2 measurable_fst))
    have hΨ : Measurable fun p : (C × 𝒳) × (C × 𝒳) => (ψ p.1, ψ p.2) :=
      (hψ.comp measurable_fst).prodMk (hψ.comp measurable_snd)
    have hback : ∀ μ' : Measure (E × (Fin (m + 1) → 𝒳)), (μ'.map φ).map ψ = μ' := fun μ' => by
      rw [Measure.map_map hψ hφ, hψφ, Measure.map_id]
    set γ := γ'.map fun p => (ψ p.1, ψ p.2) with hγ
    have a1 : γ.map Prod.fst = ν := by
      rw [hγ, Measure.map_map measurable_fst hΨ, ← hback ν, ← g2, Measure.map_map hψ measurable_fst]; rfl
    have a2 : γ.map Prod.snd = π := by
      rw [hγ, Measure.map_map measurable_snd hΨ, ← hback π, ← g3, Measure.map_map hψ measurable_snd]; rfl
    have hTT : Measurable fun p : (E × (Fin (m + 1) → 𝒳)) × (E × (Fin (m + 1) → 𝒳)) => ((φ p.1).1, (φ p.2).1) :=
      (hτ.comp measurable_fst).prodMk (hτ.comp measurable_snd)
    have a3 : γ.map (fun p => ((φ p.1).1, (φ p.2).1)) = γt := by
      rw [hγ, Measure.map_map hTT hΨ, ← g1]
      congr 1
    have a4 : ∀ σ : Measure (E × (Fin (m + 1) → 𝒳)), σ ≤ ν → σ ≤ π → σ.map (fun c => (c, c)) ≤ γ := fun σ s1 s2 => by
      have h1 := Measure.map_mono (r3 _ (Measure.map_mono s1 hφ) (Measure.map_mono s2 hφ))
        (measurable_prodMk_self (C := (E × (Fin m → 𝒳)) × 𝒳))
      have h2 := Measure.map_mono (h1.trans g4) hΨ
      refine le_trans (le_of_eq ?_) h2
      rw [Measure.map_map measurable_prodMk_self hφ, Measure.map_map hΨ
        (measurable_prodMk_self.comp hφ)]
      congr 1
      ext1 p
      exact (Prod.ext (congrFun hψφ p) (congrFun hψφ p)).symm
    refine ⟨γ, a1, a2, ?_, a4, fun i g hg => ?_⟩
    · have h1 := congrArg (Measure.map fun p : (E × (Fin m → 𝒳)) × (E × (Fin m → 𝒳)) => (p.1.1, p.2.1)) a3
      rw [t3, hft, Measure.map_map (by fun_prop) hTT] at h1
      exact h1
    refine Fin.cases ?_ (fun i => ?_) i
    · -- at the first time, use the common part of the two measures
      obtain ⟨ρ', p1, p2, -, p4, p5⟩ := exists_commonPart ν π
      have hN : MeasurableSet {p : (E × (Fin (m + 1) → 𝒳)) × (E × (Fin (m + 1) → 𝒳)) | p.1.2 0 ≠ p.2.2 0} :=
        (measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))).compl
      have hg0 : Measurable fun p : E × (Fin (m + 1) → 𝒳) => g (p.2 0) := hg.comp ((measurable_pi_apply _).comp measurable_snd)
      -- the future from time zero on is the whole tuple
      let θ : E × ({j : Fin (m + 1) // 0 ≤ j} → 𝒳) → E × (Fin (m + 1) → 𝒳) := fun p => (p.1, fun j => p.2 ⟨j, Fin.zero_le _⟩)
      have hθ : Measurable θ := measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd)
      have hθe : ∀ μ' : Measure (E × (Fin (m + 1) → 𝒳)), (μ'.map (futureFrom 0)).map θ = μ' := fun μ' => by
        rw [Measure.map_map hθ (measurable_futureFrom 0)]; exact Measure.map_id
      have key : ∀ α β : Measure (E × (Fin (m + 1) → 𝒳)), IsFiniteMeasure α → IsFiniteMeasure β →
          ∫⁻ p, g (p.2 0) ∂(α - β) ≤ ∫⁻ q, g (headAt 0 q) ∂(α.map (futureFrom 0) - β.map (futureFrom 0)) := fun α β _ _ => by
        have h1 := map_sub_map_le (α.map (futureFrom 0)) (β.map (futureFrom 0)) hθ
        rw [hθe, hθe] at h1
        refine (lintegral_mono' h1 le_rfl).trans (le_of_eq ?_)
        rw [lintegral_map hg0 hθ]; rfl
      exact ⟨(setLIntegral_le_of_diag_le (φ := Prod.fst) measurable_fst (fun _ => rfl) a1 (a4 _ p1 p2) p4 hN
        (fun c => by simp) hg0).trans (key ν π inferInstance inferInstance),
        (setLIntegral_le_of_diag_le (φ := Prod.snd) measurable_snd (fun _ => rfl) a2 (a4 _ p1 p2) p5 hN
        (fun c => by simp) hg0).trans (key π ν inferInstance inferInstance)⟩
    · -- at later times, use the coupling of the remaining coordinates
      have hN : MeasurableSet {p : C × C | p.1.2 i ≠ p.2.2 i} :=
        (measurableSet_eq_fun ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))).compl
      let θ : E × ({j : Fin (m + 1) // i.succ ≤ j} → 𝒳) → E × ({j : Fin m // i ≤ j} → 𝒳) :=
        fun p => (p.1, fun j => p.2 ⟨j.1.succ, Fin.succ_le_succ_iff.2 j.2⟩)
      have hθ : Measurable θ := measurable_fst.prodMk (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_snd)
      have hθe : ∀ μ' : Measure (E × (Fin (m + 1) → 𝒳)), (μ'.map (futureFrom i.succ)).map θ =
          (μ'.map fun p => (φ p).1).map (futureFrom i) := fun μ' => by
        rw [Measure.map_map hθ (measurable_futureFrom _), Measure.map_map (measurable_futureFrom _) hτ]; rfl
      have key : ∀ α β : Measure (E × (Fin (m + 1) → 𝒳)), IsFiniteMeasure α → IsFiniteMeasure β →
          ∫⁻ q, g (headAt i q) ∂((α.map fun p => (φ p).1).map (futureFrom i) - (β.map fun p => (φ p).1).map (futureFrom i)) ≤
          ∫⁻ q, g (headAt i.succ q) ∂(α.map (futureFrom i.succ) - β.map (futureFrom i.succ)) := fun α β _ _ => by
        have h1 := map_sub_map_le (α.map (futureFrom i.succ)) (β.map (futureFrom i.succ)) hθ
        rw [hθe, hθe] at h1
        refine (lintegral_mono' h1 le_rfl).trans (le_of_eq ?_)
        exact lintegral_map (hg.comp (measurable_headAt i)) hθ
      have b := t5 i g hg
      have m1 : Measurable fun p : C × C => g (p.1.2 i) :=
        hg.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
      have m2 : Measurable fun p : C × C => g (p.2.2 i) :=
        hg.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      have b1 := setLIntegral_map (μ := γ) hN m1 hTT
      have b2 := setLIntegral_map (μ := γ) hN m2 hTT
      rw [a3] at b1 b2
      rw [b1, b2, eνt, eπt] at b
      exact ⟨b.1.trans (key ν π inferInstance inferInstance), b.2.trans (key π ν inferInstance inferInstance)⟩

end Extend

end DependentEmpiricalProcess
