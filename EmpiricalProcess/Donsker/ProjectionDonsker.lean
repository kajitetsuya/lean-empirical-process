/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.ProductGlivenkoCantelli

/-!
# Orthogonal projections of `ℒ₂(P)` need not preserve the Donsker property

van der Vaart and Wellner (2023), *Weak Convergence and Empirical Processes*, 2nd ed., §2.10,
**Problem 2.10.7** (p. 295): "If `𝓕` is `P`-Donsker and `A : ℒ₂(P) → ℒ₂(P)` is an orthogonal
projection, then the class `{A f : f ∈ 𝓕}` is not necessarily `P`-Donsker."

The problem is stated on `ℒ₂(P)`, the space of square-integrable *functions*, in contrast with
Problem 2.10.6, which is stated on `L₂(P)`. The Donsker property depends on the functions and not
only on their `P`-equivalence classes: the book's definition (p. 130) requires
`sup_f |f(x) − Pf| < ∞` for every `x`, including `P`-null points. This file gives the
counterexample. For a point `x₀` with `P{x₀} = 0`, the map

  `A f = f + (2 P f − f(x₀)) 1_{x₀}`

(`f` with its value at `x₀` replaced by `2 P f`) is linear on `ℒ₂(P)`, idempotent and symmetric for
`⟨f, g⟩ = P f g`, so an orthogonal projection of `ℒ₂(P)`; on `L₂(P)` it is the identity. The
constants form a Donsker class (`isDonsker_range_const`), but `A c(x₀) − P(A c) = c` is unbounded
over the class, so `{A c}` is not Donsker.

## Main definitions

* `squareIntegrableFunctions P`: `ℒ₂(P)` as a submodule of `𝒳 → ℝ`.
* `IsOrthogonalProjectionL2 P A`: `A` is linear on `ℒ₂(P)`, idempotent, and symmetric for the
  semi-inner product `⟨f, g⟩ = ∫ f g dP`.
* `pointReplacement P x₀`: the projection `A` above.

## Main results

* `exists_isOrthogonalProjectionL2_not_isDonsker`: **Problem 2.10.7**, for every probability
  measure with a null point.
* `exists_isOrthogonalProjectionL2_not_isDonsker_unitInterval`: the uniform law on `[0, 1]`.

## Remarks

* Scope of the witness. It exploits two features at once: the pointwise clause
  `sup_f |f(x) − Pf| < ∞` of the definition of a Donsker class (p. 130), and the unbounded means
  of the class of constants. The projection is the identity on `L₂(P)` and changes only the value
  at a `P`-null point. The witness therefore depends on reading Problem 2.10.7 on `ℒ₂(P)` as a
  space of functions; it does not settle the problem for bounded classes `𝓕`, or for projections
  that are non-trivial on `L₂(P)`. No such counterexample is formalized.
* Problem 2.10.6 (images of pre-Gaussian classes under continuous operators on `L₂(P)`) is false
  as printed; the counterexample is in `EmpiricalProcess.Donsker.PreGaussianOperatorImage`.
-/

namespace EmpiricalProcess

open MeasureTheory Set Filter Topology

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The square-integrable functions `ℒ₂(P)`, as a submodule of `𝒳 → ℝ` (functions, not classes
of functions). -/
def squareIntegrableFunctions (P : Measure 𝒳) : Submodule ℝ (𝒳 → ℝ) where
  carrier := {f | MemLp f 2 P}
  add_mem' hf hg := MemLp.add hf hg
  zero_mem' := MemLp.zero
  smul_mem' c _ hf := MemLp.const_smul hf c

/-- **Orthogonal projection of `ℒ₂(P)`** (Problem 2.10.7, p. 295): a linear map `A` of the
square-integrable functions into themselves with `A ∘ A = A` and `P (A f) g = P f (A g)`. -/
structure IsOrthogonalProjectionL2 (P : Measure 𝒳)
    (A : squareIntegrableFunctions P →ₗ[ℝ] squareIntegrableFunctions P) : Prop where
  idempotent : ∀ f, A (A f) = A f
  symmetric : ∀ f g : squareIntegrableFunctions P, ∫ x, (A f : 𝒳 → ℝ) x * (g : 𝒳 → ℝ) x ∂P =
    ∫ x, (f : 𝒳 → ℝ) x * (A g : 𝒳 → ℝ) x ∂P

/-- The image `{A f : f ∈ 𝓕}` of a class of square-integrable functions. -/
def projectionImage (P : Measure 𝒳)
    (A : squareIntegrableFunctions P →ₗ[ℝ] squareIntegrableFunctions P) (𝓕 : Set (𝒳 → ℝ)) :
    Set (𝒳 → ℝ) :=
  (fun f : squareIntegrableFunctions P => (A f : 𝒳 → ℝ)) '' {f | (f : 𝒳 → ℝ) ∈ 𝓕}

section PointReplacement

variable (P : Measure 𝒳) [IsProbabilityMeasure P] {x₀ : 𝒳}

/-- The function `f + (2 P f − f(x₀)) 1_{x₀}`: `f` with its value at `x₀` replaced by `2 P f`. -/
noncomputable def replaceAtPoint (x₀ : 𝒳) (f : 𝒳 → ℝ) : 𝒳 → ℝ :=
  f + (2 * ∫ x, f x ∂P - f x₀) • ({x₀} : Set 𝒳).indicator 1

variable {P}

omit [IsProbabilityMeasure P] in
theorem replaceAtPoint_ae_eq (hx₀ : P {x₀} = 0) (f : 𝒳 → ℝ) :
    replaceAtPoint P x₀ f =ᵐ[P] f := by
  have : ∀ᵐ x ∂P, x ≠ x₀ := by
    rw [ae_iff]; simpa using hx₀
  filter_upwards [this] with x hx
  simp [replaceAtPoint, indicator_of_notMem (show x ∉ ({x₀} : Set 𝒳) from hx)]

omit [IsProbabilityMeasure P] in
theorem replaceAtPoint_apply_self (f : 𝒳 → ℝ) :
    replaceAtPoint P x₀ f x₀ = 2 * ∫ x, f x ∂P := by
  simp [replaceAtPoint]

/-- **The projection of the counterexample to Problem 2.10.7**: `A f = f + (2 P f − f(x₀)) 1_{x₀}`
on `ℒ₂(P)`, for a `P`-null point `x₀`. -/
noncomputable def pointReplacement (hx₀ : P {x₀} = 0) :
    squareIntegrableFunctions P →ₗ[ℝ] squareIntegrableFunctions P where
  toFun f := ⟨replaceAtPoint P x₀ f,
    (MemLp.ae_eq (replaceAtPoint_ae_eq hx₀ f).symm f.2)⟩
  map_add' f g := by
    ext x
    have hf : Integrable (f : 𝒳 → ℝ) P := (f.2 : MemLp _ 2 P).integrable one_le_two
    have hg : Integrable (g : 𝒳 → ℝ) P := (g.2 : MemLp _ 2 P).integrable one_le_two
    simp only [replaceAtPoint, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add hf hg]
    ring
  map_smul' c f := by
    ext x
    simp only [replaceAtPoint, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, integral_const_mul]
    ring

theorem coe_pointReplacement (hx₀ : P {x₀} = 0) (f : squareIntegrableFunctions P) :
    (pointReplacement hx₀ f : 𝒳 → ℝ) = replaceAtPoint P x₀ f := rfl

/-- `A f = f + (2 P f − f(x₀)) 1_{x₀}` is an orthogonal projection of `ℒ₂(P)`, and `A f = f`
`P`-almost everywhere (it is the identity of `L₂(P)`). -/
theorem isOrthogonalProjectionL2_pointReplacement (hx₀ : P {x₀} = 0) :
    IsOrthogonalProjectionL2 P (pointReplacement hx₀) ∧
      ∀ f, (pointReplacement hx₀ f : 𝒳 → ℝ) =ᵐ[P] f := by
  have hae : ∀ f : squareIntegrableFunctions P,
      (pointReplacement hx₀ f : 𝒳 → ℝ) =ᵐ[P] f := fun f => replaceAtPoint_ae_eq hx₀ f
  refine ⟨⟨fun f => ?_, fun f g => ?_⟩, hae⟩
  · ext x
    rw [coe_pointReplacement, coe_pointReplacement]
    have hint : ∫ y, replaceAtPoint P x₀ f y ∂P = ∫ y, (f : 𝒳 → ℝ) y ∂P :=
      integral_congr_ae (replaceAtPoint_ae_eq hx₀ f)
    simp only [replaceAtPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hint ⊢
    rw [hint]
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [indicator_of_notMem (show x ∉ ({x₀} : Set 𝒳) from hx)]
  · have h1 : ∫ x, (pointReplacement hx₀ f : 𝒳 → ℝ) x * (g : 𝒳 → ℝ) x ∂P =
        ∫ x, (f : 𝒳 → ℝ) x * (g : 𝒳 → ℝ) x ∂P :=
      integral_congr_ae (by filter_upwards [hae f] with x hx; rw [hx])
    have h2 : ∫ x, (f : 𝒳 → ℝ) x * (pointReplacement hx₀ g : 𝒳 → ℝ) x ∂P =
        ∫ x, (f : 𝒳 → ℝ) x * (g : 𝒳 → ℝ) x ∂P :=
      integral_congr_ae (by filter_upwards [hae g] with x hx; rw [hx])
    rw [h1, h2]

/-- **Problem 2.10.7** (van der Vaart and Wellner (2023), p. 295): for every probability measure
with a `P`-null point `x₀` there are a `P`-Donsker class `𝓕` and an
orthogonal projection `A` of `ℒ₂(P)` such that `{A f : f ∈ 𝓕}` is not `P`-Donsker. Here `𝓕` is
the class of constants and `A f = f + (2 P f − f(x₀)) 1_{x₀}`, which equals `f` almost surely:
`A c(x₀) − P(A c) = c` is unbounded, so the pointwise finiteness required by the definition of a
Donsker class (p. 130) fails at `x₀`. The witness exploits this pointwise clause together with the
unbounded means of the constants; `A` is the identity on `L₂(P)` and changes only a null point.
It does not settle Problem 2.10.7 for bounded classes or for projections that are non-trivial on
`L₂(P)`. -/
theorem exists_isOrthogonalProjectionL2_not_isDonsker (hx₀ : P {x₀} = 0) :
    ∃ A : squareIntegrableFunctions P →ₗ[ℝ] squareIntegrableFunctions P,
      IsOrthogonalProjectionL2 P A ∧ (∀ f, (A f : 𝒳 → ℝ) =ᵐ[P] f) ∧
      IsDonsker P (range fun c : ℝ => fun _ : 𝒳 => c) ∧
      ¬ IsDonsker P (projectionImage P A (range fun c : ℝ => fun _ : 𝒳 => c)) := by
  obtain ⟨hA, hae⟩ := isOrthogonalProjectionL2_pointReplacement hx₀
  refine ⟨pointReplacement hx₀, hA, hae, isDonsker_range_const P, ?_⟩
  rintro ⟨hB, -⟩
  obtain ⟨b, hb⟩ := hB x₀
  have hc : ∀ c : ℝ, (fun _ : 𝒳 => c) ∈ squareIntegrableFunctions P := fun c => memLp_const c
  have key := hb ⟨⟨(pointReplacement hx₀ ⟨_, hc (b + 1)⟩ : 𝒳 → ℝ),
    ⟨⟨_, hc (b + 1)⟩, mem_range_self _, rfl⟩⟩, rfl⟩
  simp only at key
  rw [coe_pointReplacement, replaceAtPoint_apply_self,
    integral_congr_ae (replaceAtPoint_ae_eq hx₀ _)] at key
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at key
  rw [show 2 * (b + 1) - (b + 1) = b + 1 by ring] at key
  have : |b + 1| ≤ b := key
  linarith [le_abs_self (b + 1)]

/-- **Problem 2.10.7 under the uniform law on `[0, 1]`** (`unitInterval` with Lebesgue
measure): the constants are Donsker, and the orthogonal projection of `ℒ₂` that replaces the
value at `0` by `2 P f` maps them onto a class that is not Donsker. -/
theorem exists_isOrthogonalProjectionL2_not_isDonsker_unitInterval :
    ∃ A : squareIntegrableFunctions (volume : Measure unitInterval) →ₗ[ℝ]
        squareIntegrableFunctions (volume : Measure unitInterval),
      IsOrthogonalProjectionL2 volume A ∧
        IsDonsker volume (range fun c : ℝ => fun _ : unitInterval => c) ∧
        ¬ IsDonsker volume
          (projectionImage volume A (range fun c : ℝ => fun _ : unitInterval => c)) := by
  obtain ⟨A, hA, -, hD, hnD⟩ :=
    exists_isOrthogonalProjectionL2_not_isDonsker (P := (volume : Measure unitInterval))
      (x₀ := 0) (measure_singleton 0)
  exact ⟨A, hA, hD, hnD⟩

end PointReplacement

end EmpiricalProcess
