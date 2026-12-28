/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.SequentialContinuousVersion

/-!
# Asymptotic equicontinuity of the sequential empirical process for two semimetrics

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.12.1
(p. 317). For the sequential empirical process
`ℤₙ(s, f) = n^{-1/2} ∑_{i < ⌊ns⌋} (f(Xᵢ) − Pf)` on `[0, 1] × 𝓕` the book compares two
semimetrics: the intrinsic semimetric `ρ₂` of the Kiefer–Müller process, with
`ρ₂((s, f), (t, g))² = |s − t| (σ²(f) 1{s > t} + σ²(g) 1{s ≤ t}) + (s ∧ t) ρ_P²(f − g)`, and the
natural semimetric `|s − t| + ρ_P(f − g)`. It states: "By the addendum of Theorem 1.5.7,
asymptotic equicontinuity with respect to the intrinsic semimetric is equivalent to asymptotic
equicontinuity with respect to the natural semimetric whenever `[0, 1] × 𝓕` is totally bounded
under the natural semimetric, particularly if `𝓕` is a Donsker class."

This file proves that sentence as stated, for every class `𝓕` of measurable square-integrable
functions with `sup_f |f(x) − Pf| < ∞` for every `x` (so that `ℤₙ` has bounded paths), and adds
that either form of asymptotic equicontinuity, together with total boundedness, characterizes
Donsker classes.

## Main results

* `seqIntrinsicDist`: the intrinsic semimetric `ρ₂` written through its formula, defined without
  reference to a limit law; under a Kiefer–Müller law it is the `L₂` semimetric of the law
  (`IsKieferMullerLaw.lpSemimetric_two_toReal_eq_seqIntrinsicDist`).
* `AsymptoticallyEquicontinuousFor`: asymptotic uniform equicontinuity in outer probability
  (p. 36) for a semimetric given as a function `d : T → T → ℝ`.
* `asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff`: **the equivalence of p. 317**: if
  `[0, 1] × 𝓕` is totally bounded for the natural semimetric, `ℤₙ` is asymptotically
  equicontinuous for `ρ₂` if and only if it is for the natural semimetric.
* `isDonsker_iff_asymptoticallyEquicontinuousFor_seqNaturalDist`,
  `isDonsker_iff_asymptoticallyEquicontinuousFor_seqIntrinsicDist`: `𝓕` is `P`-Donsker if and only
  if `[0, 1] × 𝓕` is totally bounded for the natural semimetric and `ℤₙ` is asymptotically
  equicontinuous for either semimetric. The book does not state these equivalences; they are
  derived here from Theorem 2.12.1 with Theorem 1.5.7 and Addendum 1.5.8.
* Supporting: `exists_weakConv_seqEmpProcLInfOf_of_equicontinuousFor` (equicontinuity for the
  natural semimetric and total boundedness give weak convergence to the Kiefer–Müller law),
  `seqIntrinsicDist_sq_le` and `exists_seqNaturalDist_lt_imp_seqIntrinsicDist_lt` (comparison of
  the semimetrics). Private generic steps: Theorem 1.5.7 (sufficiency) for a function `d` with
  finite nets, using neither symmetry nor the triangle inequality of `d`, and Addendum 1.5.8 for
  a function `d`.
* Non-vacuity: `asymptoticallyEquicontinuousFor_halfStepClass`, for the half-value steps under any
  law on `ℝ` (a Donsker class that is not pointwise separable when the law has no atoms), and
  `seqIntrinsicDist_halfStep_pos`, which shows the intrinsic semimetric is not degenerate there.

## Proof

Intrinsic ⇒ natural: `ρ₂² ≤ S |s − t| + ρ_P²(f − g)` with `S = sup_f σ²(f)`, finite by total
boundedness (`seqIntrinsicDist_sq_le`), so `ρ₂` is small when the natural distance is small, and
the sets in the definition shrink. Natural ⇒ intrinsic: as in the book, asymptotic
equicontinuity for the natural semimetric, total boundedness and the marginal central limit
theorem give weak convergence to a tight limit (Theorems 1.5.7 and 1.5.4), which is the
Kiefer–Müller law; its paths are almost surely uniformly `ρ₂`-continuous (Lemma 1.5.9), and
Addendum 1.5.8 gives asymptotic `ρ₂`-equicontinuity.

## Deviations from the book

* Total boundedness is in the finite-net form `∀ ε > 0, ∃ A finite, ∀ p, ∃ a ∈ A, d(p, a) < ε`;
  asymptotic equicontinuity is the definition of p. 36 with strict inequalities, for a function
  `d`, with outer probabilities on `(𝒳^∞, P^∞)`.
* The members of `𝓕` are measurable and in `L₂(P)`, as in the book's §2.12.1, and
  `sup_f |f(x) − Pf| < ∞` for every `x` (the standing assumption of p. 130), which makes `ℤₙ` an
  element of `ℓ^∞([0, 1] × 𝓕)`.
-/

namespace EmpiricalProcess

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Asymptotic equicontinuity for a semimetric given as a function -/

section Generic

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι} {T : Type*} {X : ∀ i, Ω i → LInf T}

/-- **Asymptotic uniform equicontinuity in probability** (p. 36) for `d : T → T → ℝ`: for all
`ε, η > 0` there is `δ > 0` with `limsup P*(sup_{d(s, t) < δ} |Xα(s) − Xα(t)| > ε) < η`. No
property of `d` is required by the definition. -/
def AsymptoticallyEquicontinuousFor (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → LInf T)
    (l : Filter ι) (d : T → T → ℝ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
    limsup (fun i => μ i {ω | ∃ s t, d s t < δ ∧ ε < |X i ω s - X i ω t|}) l <
      ENNReal.ofReal η

/-- **Comparison of semimetrics**: if `d₁` is small whenever `d₂` is small, asymptotic
equicontinuity for `d₁` implies asymptotic equicontinuity for `d₂`. -/
private theorem AsymptoticallyEquicontinuousFor.of_forall_lt {d₁ d₂ : T → T → ℝ}
    (h : AsymptoticallyEquicontinuousFor μ X l d₁)
    (hd : ∀ δ : ℝ, 0 < δ → ∃ δ' : ℝ, 0 < δ' ∧ ∀ s t, d₂ s t < δ' → d₁ s t < δ) :
    AsymptoticallyEquicontinuousFor μ X l d₂ := by
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := h ε η hε hη
  obtain ⟨δ', hδ', hdd⟩ := hd δ hδ
  refine ⟨δ', hδ', lt_of_le_of_lt
    (limsup_le_limsup (Eventually.of_forall fun i => measure_mono ?_)) hlim⟩
  rintro ω ⟨s, t, hst, hgt⟩
  exact ⟨s, t, hdd s t hst, hgt⟩

/-- **Theorem 1.5.7, sufficiency, for a semimetric given as a function** (p. 36): if `T` has a
finite `ε`-net for `d` for every `ε > 0`, the coordinates are asymptotically tight and the net is
asymptotically `d`-equicontinuous, then it is asymptotically tight. Neither symmetry nor the
triangle inequality of `d` is used: the pieces `{p : d(p, a) < δ}` around the points `a` of a
net are compared with `a`. -/
private theorem asymptoticallyTight_of_equicontinuousFor {d : T → T → ℝ}
    (hT : ∀ ε : ℝ, 0 < ε → ∃ A : Set T, A.Finite ∧ ∀ p, ∃ a ∈ A, d p a < ε)
    (hcoord : ∀ t, AsymptoticallyTight μ (fun i ω => X i ω t) l)
    (heq : AsymptoticallyEquicontinuousFor μ X l d) : AsymptoticallyTight μ X l := by
  classical
  refine asymptoticallyTight_of_partition hcoord fun ε η hε hη => ?_
  obtain ⟨δ, hδ, hlim⟩ := heq (ε / 2) η (half_pos hε) hη
  obtain ⟨A, hA, hcov⟩ := hT δ hδ
  set S := hA.toFinset
  let e := S.equivFin
  refine ⟨S.card, fun j => {p | d p (e.symm j) < δ}, fun t => ?_, lt_of_le_of_lt
    (limsup_le_limsup (Eventually.of_forall fun i => measure_mono fun ω hω => ?_)) hlim⟩
  · obtain ⟨a, ha, hta⟩ := hcov t
    exact ⟨e ⟨a, hA.mem_toFinset.2 ha⟩, by simpa using hta⟩
  · obtain ⟨j, s, hs, t, ht, hst⟩ := hω
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
    have h1 := hcon s _ hs
    have h2 := hcon t _ ht
    have h3 := abs_sub_le (X i ω s) (X i ω (e.symm j)) (X i ω t)
    rw [abs_sub_comm (X i ω (e.symm j))] at h3
    linarith

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **Addendum 1.5.8 for a semimetric given as a function** `d : T → T → ℝ`: if `Xα ⇝ ν`, `ν` a
tight Borel probability measure on `ℓ^∞(T)`, and `ν`-almost all paths are uniformly
`d`-continuous, then `Xα` is asymptotically `d`-equicontinuous. -/
private theorem asymptoticallyEquicontinuousFor_of_weakConv {ν : Measure (LInf T)}
    [IsProbabilityMeasure ν] (d : T → T → ℝ)
    (hν : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1 - ε) ≤ ν K)
    (h : WeakConv μ X l ν) (hpath : ∀ᵐ (z : LInf T) ∂ν, IsUniformContinuousFor d z) :
    AsymptoticallyEquicontinuousFor μ X l d := by
  intro ε η hε hη
  obtain ⟨δ, hδ, hlim⟩ := asymptoticallyEquicontinuous_of_weakConv_of_ae
    (fun s t => ENNReal.ofReal (d s t)) hν h (hpath.mono fun z hz ε hε =>
      let ⟨δ, hδ, h'⟩ := hz ε hε
      ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun s t hst =>
        h' s t ((ENNReal.ofReal_lt_ofReal_iff hδ).1 hst)⟩) ε η hε hη
  have hδ1 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδ' : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ one_pos).ne' hδ1
  refine ⟨(min δ 1).toReal, hδ', lt_of_le_of_lt
    (limsup_le_limsup (Eventually.of_forall fun i => measure_mono ?_)) hlim⟩
  rintro ω ⟨s, t, hst, hgt⟩
  refine ⟨s, t, ?_, hgt⟩
  calc ENNReal.ofReal (d s t) < ENNReal.ofReal (min δ 1).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hδ').2 hst
    _ = min δ 1 := ENNReal.ofReal_toReal hδ1
    _ ≤ δ := min_le_left _ _

end Generic

/-! ### The intrinsic semimetric of the Kiefer–Müller process -/

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Measure 𝒳}

section Intrinsic

variable {M : ℝ} {𝓕 : Set (𝒳 → ℝ)}

/-- **The intrinsic semimetric `ρ₂` of the Kiefer–Müller process** (p. 317), through its formula:
`ρ₂((s, f), (t, g)) = (|s − t| (σ²(f) 1{s > t} + σ²(g) 1{s ≤ t}) + (s ∧ t) ρ_P²(f − g))^{1/2}`,
with `σ²(f) = Var_P f` and `ρ_P(f − g) = sd_P(f − g)` (`centeredL2Dist`). -/
noncomputable def seqIntrinsicDist (P : Measure 𝒳) {M : ℝ} {𝓕 : Set (𝒳 → ℝ)}
    (p q : Set.Icc (0 : ℝ) M × 𝓕) : ℝ :=
  √(|(p.1 : ℝ) - q.1| *
    (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else Var[(q.2 : 𝒳 → ℝ); P]) +
      min (p.1 : ℝ) q.1 * (centeredL2Dist P p.2 q.2).toReal ^ 2)

/-- Under a Kiefer–Müller law `K` the `L₂` semimetric `(E(z(p) − z(q))²)^{1/2}` of `K` is
`seqIntrinsicDist`. -/
theorem IsKieferMullerLaw.lpSemimetric_two_toReal_eq_seqIntrinsicDist [IsProbabilityMeasure P]
    {K : Measure (LInf (Set.Icc (0 : ℝ) M × 𝓕))} (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (h : IsKieferMullerLaw P M K) (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    (lpSemimetric K 2 p q).toReal = seqIntrinsicDist P p q :=
  h.lpSemimetric_two_toReal hf2 p q

/-- `ρ₂² ≤ S |s − t| + M ρ_P²(f − g)` on `[0, M] × 𝓕` if `σ²(f) ≤ S` on `𝓕`. -/
theorem seqIntrinsicDist_sq_le {S : ℝ} (hS : ∀ f ∈ 𝓕, Var[f; P] ≤ S)
    (p q : Set.Icc (0 : ℝ) M × 𝓕) :
    seqIntrinsicDist P p q ^ 2 ≤
      S * |(p.1 : ℝ) - q.1| + M * (centeredL2Dist P p.2 q.2).toReal ^ 2 := by
  have hV0 : 0 ≤ (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else
      Var[(q.2 : 𝒳 → ℝ); P]) := by
    split_ifs <;> exact variance_nonneg _ _
  have hm0 : 0 ≤ min (p.1 : ℝ) q.1 := le_min p.1.2.1 q.1.2.1
  have hV : (if (q.1 : ℝ) < p.1 then Var[(p.2 : 𝒳 → ℝ); P] else
      Var[(q.2 : 𝒳 → ℝ); P]) ≤ S := by
    split_ifs
    · exact hS _ p.2.2
    · exact hS _ q.2.2
  have hm : min (p.1 : ℝ) q.1 ≤ M := (min_le_left _ _).trans p.1.2.2
  rw [seqIntrinsicDist, Real.sq_sqrt (by positivity), mul_comm S]
  exact add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

/-- `ρ₂` is small when the natural semimetric is small, if `σ²(f) ≤ S` on `𝓕` and `M ≥ 0`. -/
theorem exists_seqNaturalDist_lt_imp_seqIntrinsicDist_lt {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ f ∈ 𝓕, Var[f; P] ≤ S) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∀ p q : Set.Icc (0 : ℝ) M × 𝓕,
      seqNaturalDist P p q < δ' → seqIntrinsicDist P p q < δ := by
  set η : ℝ := min 1 (δ ^ 2 / (S + M + 1)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη0, fun p q hpq => ?_⟩
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ δ ^ 2 / (S + M + 1) := min_le_right _ _
  simp only [seqNaturalDist] at hpq
  have hρ0 := ENNReal.toReal_nonneg (a := centeredL2Dist P p.2 q.2)
  have hst : |(p.1 : ℝ) - q.1| < η := by linarith
  have hρ : (centeredL2Dist P p.2 q.2).toReal < η := by
    linarith [abs_nonneg ((p.1 : ℝ) - q.1)]
  have key : S * |(p.1 : ℝ) - q.1| + M * (centeredL2Dist P p.2 q.2).toReal ^ 2 < δ ^ 2 := by
    have h1 : S * |(p.1 : ℝ) - q.1| ≤ S * η := mul_le_mul_of_nonneg_left hst.le hS0
    have h2 : (centeredL2Dist P p.2 q.2).toReal ^ 2 ≤ η := by nlinarith
    have h3 : M * (centeredL2Dist P p.2 q.2).toReal ^ 2 ≤ M * η :=
      mul_le_mul_of_nonneg_left h2 hM
    have h4 : (S + M) * η ≤ (S + M) * (δ ^ 2 / (S + M + 1)) :=
      mul_le_mul_of_nonneg_left hη2 (by positivity)
    have h5 : (S + M) * (δ ^ 2 / (S + M + 1)) < δ ^ 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hδ]
    nlinarith
  have hsq := (seqIntrinsicDist_sq_le hS p q).trans_lt key
  have hnn : 0 ≤ seqIntrinsicDist P p q := Real.sqrt_nonneg _
  nlinarith

/-- A finite net of `[0, M] × 𝓕`, `M ≥ 0`, at natural distance `1` bounds the variances. -/
private theorem exists_variance_le_of_seqNaturalDist_net [IsProbabilityMeasure P]
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) (hM : 0 ≤ M)
    {A : Set (Set.Icc (0 : ℝ) M × 𝓕)} (hA : A.Finite)
    (hcov : ∀ p, ∃ a ∈ A, seqNaturalDist P p a < 1) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ f ∈ 𝓕, Var[f; P] ≤ S := by
  set s : Set.Icc (0 : ℝ) M := ⟨0, le_rfl, hM⟩
  refine exists_variance_le_of_net hf2 (A := Prod.snd '' A) (hA.image _) fun f => ?_
  obtain ⟨a, ha, hpa⟩ := hcov (s, f)
  refine ⟨a.2, mem_image_of_mem _ ha, ?_⟩
  have hfin := centeredL2Dist_ne_top (P := P) (hf2 _ f.2) (hf2 _ a.2.2)
  have h1 : (centeredL2Dist P f a.2).toReal < 1 := by
    simp only [seqNaturalDist] at hpa
    linarith [abs_nonneg ((s : ℝ) - a.1)]
  exact (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).1 (by simpa using h1)

end Intrinsic

/-! ### The equivalence of p. 317 -/

section Equivalence

variable [IsProbabilityMeasure P] {𝓕 : Set (𝒳 → ℝ)}

/-- From asymptotic equicontinuity for the natural semimetric and total boundedness, `ℤₙ`
converges weakly to the Kiefer–Müller law (Theorems 1.5.7 and 1.5.4 with the marginal central
limit theorem). -/
theorem exists_weakConv_seqEmpProcLInfOf_of_equicontinuousFor [Nonempty 𝓕]
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × 𝓕), A.Finite ∧
      ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε)
    (heq : AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop
      (seqNaturalDist P)) :
    ∃ K : Measure (LInf (Set.Icc (0 : ℝ) 1 × 𝓕)), IsKieferMullerLaw P 1 K ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop K := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hmarg := weakConv_coordVec_seqEmpProcLInfOf hB hFm hf2
  have hcoord : ∀ t, AsymptoticallyTight (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω) t) atTop := fun t =>
    asymptoticallyTight_apply_of_weakConv t (hmarg 1 ![t])
  have htight := asymptoticallyTight_of_equicontinuousFor hT hcoord heq
  obtain ⟨K, hK, hKt, hw, hm⟩ := exists_weakConv_of_asymptoticallyTight
    (T := Set.Icc (0 : ℝ) 1 × 𝓕)
    (X := fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω))
    (fun k c => multivariateGaussian 0
      (Matrix.of fun j l => kieferMullerCov P (c j).1 (c l).1 (c j).2 (c l).2)) htight hmarg
  exact ⟨K, isKieferMullerLaw_of_integral_eq hK hKt hm, hw⟩

/-- Asymptotic equicontinuity for any `d` holds trivially on an empty class. -/
private theorem asymptoticallyEquicontinuousFor_of_isEmpty (h𝓕 : IsEmpty 𝓕)
    (hB : IsPointwiseCenteredBounded P 𝓕) (d : Set.Icc (0 : ℝ) 1 × 𝓕 →
      Set.Icc (0 : ℝ) 1 × 𝓕 → ℝ) :
    AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
      (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop d := by
  intro ε η _ hη
  refine ⟨1, one_pos, ?_⟩
  have he : ∀ n : ℕ, {ω : ℕ → 𝒳 | ∃ s t, d s t < 1 ∧ ε < |seqEmpProcLInfOf P hB n
      (fun i => canonSample i ω) s - seqEmpProcLInfOf P hB n (fun i => canonSample i ω) t|} =
      ∅ := fun n => Set.eq_empty_of_forall_notMem fun _ ⟨s, _⟩ => h𝓕.elim s.2
  simp only [he, measure_empty, limsup_const]
  exact ENNReal.ofReal_pos.2 hη

/-- **The equivalence of p. 317**: for a class `𝓕` of measurable square-integrable functions with
`sup_f |f(x) − Pf| < ∞` for every `x`, if `[0, 1] × 𝓕` is totally bounded for the natural
semimetric `|s − t| + ρ_P(f − g)`, then the sequential empirical process `ℤₙ` is asymptotically
uniformly equicontinuous in outer probability for the intrinsic semimetric `ρ₂` of the
Kiefer–Müller process if and only if it is for the natural semimetric. -/
theorem asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × 𝓕), A.Finite ∧
      ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε) :
    AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop
        (seqIntrinsicDist P) ↔
      AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop
        (seqNaturalDist P) := by
  constructor
  · intro h
    obtain ⟨A, hA, hcov⟩ := hT 1 one_pos
    obtain ⟨S, hS0, hS⟩ := exists_variance_le_of_seqNaturalDist_net hf2 zero_le_one hA hcov
    exact AsymptoticallyEquicontinuousFor.of_forall_lt h fun δ hδ =>
      exists_seqNaturalDist_lt_imp_seqIntrinsicDist_lt hS0 hS zero_le_one hδ
  · intro h
    rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
    · exact asymptoticallyEquicontinuousFor_of_isEmpty h𝓕 hB _
    obtain ⟨K, hK, hw⟩ := exists_weakConv_seqEmpProcLInfOf_of_equicontinuousFor hB hFm hf2 hT h
    have := hK.1
    refine asymptoticallyEquicontinuousFor_of_weakConv _ hK.2.1 hw ?_
    filter_upwards [hK.ae_isUniformContinuousFor_lpSemimetric hf2] with z hz
    simpa only [hK.lpSemimetric_two_toReal_eq_seqIntrinsicDist hf2] using hz

/-- **Donsker classes are characterized by asymptotic equicontinuity for the natural
semimetric**: for a class `𝓕` of measurable square-integrable functions with
`sup_f |f(x) − Pf| < ∞` for every `x`, `𝓕` is `P`-Donsker if and only if `[0, 1] × 𝓕` is totally
bounded for `|s − t| + ρ_P(f − g)` and `ℤₙ` is asymptotically equicontinuous for it. -/
theorem isDonsker_iff_asymptoticallyEquicontinuousFor_seqNaturalDist
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsDonsker P 𝓕 ↔
      (∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × 𝓕), A.Finite ∧
        ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε) ∧
      AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop
        (seqNaturalDist P) := by
  constructor
  · intro hD
    rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
    · refine ⟨fun ε _ => ⟨∅, finite_empty, fun p => h𝓕.elim p.2⟩,
        asymptoticallyEquicontinuousFor_of_isEmpty h𝓕 hB _⟩
    obtain ⟨K, hKM, hw, -, hTB, -⟩ :=
      hD.exists_weakConv_seqEmpProcLInfOf_uniformContinuousVersion hFm
    have := hKM.1
    refine ⟨hTB, ?_⟩
    exact asymptoticallyEquicontinuousFor_of_weakConv _ hKM.2.1 hw
      (hKM.ae_isUniformContinuousFor_seqNaturalDist hf2 one_pos)
  · rintro ⟨hT, h⟩
    rcases isEmpty_or_nonempty 𝓕 with h𝓕 | h𝓕
    · exact (isFunctionalDonsker_of_isEmpty (P := P) h𝓕).isDonsker
    obtain ⟨K, hK, hw⟩ := exists_weakConv_seqEmpProcLInfOf_of_equicontinuousFor hB hFm hf2 hT h
    exact IsFunctionalDonsker.isDonsker ⟨hB, K, hK.1, hK.2.1, hw⟩

/-- **Donsker classes are characterized by asymptotic equicontinuity for the intrinsic
semimetric** `ρ₂`, together with total boundedness of `[0, 1] × 𝓕` for the natural semimetric.
The book does not state this equivalence; it is derived from Theorem 2.12.1 with Theorem 1.5.7
and Addendum 1.5.8 (through `isDonsker_iff_asymptoticallyEquicontinuousFor_seqNaturalDist` and
`asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff`). -/
theorem isDonsker_iff_asymptoticallyEquicontinuousFor_seqIntrinsicDist
    (hB : IsPointwiseCenteredBounded P 𝓕) (hFm : ∀ f ∈ 𝓕, Measurable f)
    (hf2 : ∀ f ∈ 𝓕, MemLp f 2 P) :
    IsDonsker P 𝓕 ↔
      (∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × 𝓕), A.Finite ∧
        ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε) ∧
      AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P hB n (fun i => canonSample i ω)) atTop
        (seqIntrinsicDist P) := by
  rw [isDonsker_iff_asymptoticallyEquicontinuousFor_seqNaturalDist hB hFm hf2]
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨hT, (asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff hB hFm hf2 hT).2 h⟩
  · rintro ⟨hT, h⟩
    exact ⟨hT, (asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff hB hFm hf2 hT).1 h⟩

end Equivalence

/-! ### Non-vacuity -/

section Examples

/-- **Non-vacuity**: for the half-value steps `x ↦ (1 + sign(x − μ))/2` under any law `P` on `ℝ`
(a Donsker class, not pointwise separable when `P` has no atoms), `[0, 1] × 𝓕` is totally bounded
for the natural semimetric and the sequential empirical process is asymptotically equicontinuous
for both the natural and the intrinsic semimetric. -/
theorem asymptoticallyEquicontinuousFor_halfStepClass (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∀ ε : ℝ, 0 < ε → ∃ A : Set (Set.Icc (0 : ℝ) 1 × halfStepClass), A.Finite ∧
        ∀ p, ∃ a ∈ A, seqNaturalDist P p a < ε) ∧
      AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P (isDonsker_halfStepClass P).1 n
          (fun i => canonSample i ω)) atTop (seqNaturalDist P) ∧
      AsymptoticallyEquicontinuousFor (fun _ : ℕ => canonLaw P)
        (fun n ω => seqEmpProcLInfOf P (isDonsker_halfStepClass P).1 n
          (fun i => canonSample i ω)) atTop (seqIntrinsicDist P) := by
  have hD := isDonsker_halfStepClass P
  have hm : ∀ f ∈ halfStepClass, Measurable f := by
    rintro _ ⟨μ, rfl⟩
    exact measurable_halfStep μ
  have hf2 : ∀ f ∈ halfStepClass, MemLp f 2 P := fun f hf =>
    hD.memLp_two hf (hm f hf)
  obtain ⟨hT, h⟩ := (isDonsker_iff_asymptoticallyEquicontinuousFor_seqNaturalDist hD.1
    hm hf2).1 hD
  exact ⟨hT, h, (asymptoticallyEquicontinuousFor_seqIntrinsicDist_iff hD.1
    hm hf2 hT).2 h⟩

/-- The intrinsic semimetric is not degenerate on the half-value steps under `N(0, 1)`: the
distance between `(1, halfStep 0)` and `(0, halfStep 0)` is `σ(halfStep 0) > 0`, while the two
points have the same `𝓕`-coordinate. -/
theorem seqIntrinsicDist_halfStep_pos :
    0 < seqIntrinsicDist (gaussianReal 0 1)
      ((⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1), (⟨halfStep 0, 0, rfl⟩ : halfStepClass))
      ((⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1), (⟨halfStep 0, 0, rfl⟩ : halfStepClass)) := by
  have hv := variance_halfStep_gaussianReal_pos
  simp only [seqIntrinsicDist, sub_zero, abs_one, zero_lt_one, ↓reduceIte, one_mul,
    min_eq_right zero_le_one, zero_mul, add_zero]
  exact Real.sqrt_pos.2 hv

end Examples

end EmpiricalProcess
