import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Analysis.Convex.Hull

/-! Independent statement of the manuscript's Section 7 theorem.
The challenge intentionally leaves the proof to the solution module. -/
noncomputable section
namespace F12
open scoped TensorProduct ComplexOrder
open Matrix

abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev K := ℝ × ℂ × ℂ
abbrev Herm (ι : Type*) := selfAdjoint.submodule ℝ (Mat ι)
abbrev Bit := Fin 2
abbrev PairBit := Bit × Bit
abbrev AB := K ⊗[ℝ] Herm PairBit

def disks : Set K := {k | k.1 = 1 ∧ ‖k.2.1‖ ≤ 1 ∧ ‖k.2.2‖ ≤ 1}
def density (ι : Type*) [Fintype ι] : Set (Herm ι) :=
  {D | D.val.PosSemidef ∧ D.val.trace = 1}

def minStates {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Set V) (T : Set W) : Set (V ⊗[ℝ] W) :=
  convexHull ℝ {p | ∃ x ∈ S, ∃ y ∈ T, p = x ⊗ₜ[ℝ] y}

def statesAB : Set AB := minStates disks (density PairBit)

def StatesToQuantum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (states : Set V) : Prop :=
  ∃ (d : ℕ) (φ : V →ₗ[ℝ] Mat (Fin d)),
    (∀ w ∈ states, (φ w).PosSemidef ∧ (φ w).trace = 1) ∧
    ∀ e : V →ₗ[ℝ] ℝ, (∀ w ∈ states, e w ∈ Set.Icc 0 1) →
      ∃ E : Mat (Fin d), E.PosSemidef ∧ (1 - E).PosSemidef ∧
        ∀ w ∈ states, (E * φ w).trace = (e w : ℂ)

theorem no_quantum_embedding : ¬ StatesToQuantum statesAB := by
  sorry

end F12
