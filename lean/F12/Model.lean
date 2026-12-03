import F12.Obstruction
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Analysis.Convex.Hull

noncomputable section
namespace F12

open scoped TensorProduct ComplexOrder
open Matrix

abbrev K := ℝ × ℂ × ℂ
def disks : Set K := {k | k.1 = 1 ∧ ‖k.2.1‖ ≤ 1 ∧ ‖k.2.2‖ ≤ 1}

abbrev Herm (ι : Type*) := selfAdjoint.submodule ℝ (Mat ι)
def density (ι : Type*) [Fintype ι] : Set (Herm ι) :=
  {D | (D.val).PosSemidef ∧ D.val.trace = 1}

def minStates {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (S : Set V) (T : Set W) : Set (V ⊗[ℝ] W) :=
  convexHull ℝ {p | ∃ x ∈ S, ∃ y ∈ T, p = x ⊗ₜ[ℝ] y}

abbrev Bit := Fin 2
abbrev PairBit := Bit × Bit
abbrev A := K ⊗[ℝ] Herm Bit
abbrev B := Herm Bit
abbrev AB := K ⊗[ℝ] Herm PairBit
def statesA : Set A := minStates disks (density Bit)
def statesB : Set B := density Bit
def statesAB : Set AB := minStates disks (density PairBit)

theorem product_mem {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Set V} {T : Set W} {x : V} {y : W}
    (hx : x ∈ S) (hy : y ∈ T) : x ⊗ₜ[ℝ] y ∈ minStates S T :=
  subset_convexHull ℝ _ ⟨x, hx, y, hy, rfl⟩

def coordEffect (first : Bool) : K →ₗ[ℝ] ℝ where
  toFun k := (k.1 + (if first then k.2.1 else k.2.2).re) / 2
  map_add' x y := by cases first <;> simp <;> ring
  map_smul' r x := by cases first <;> simp <;> ring

theorem coordEffect_valid (b : Bool) (k : K) (hk : k ∈ disks) :
    coordEffect b k ∈ Set.Icc 0 1 := by
  obtain ⟨ht, h₁, h₂⟩ := hk
  have valid (z : ℂ) (hz : ‖z‖ ≤ 1) : (1 + z.re) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := abs_le.mp (le_trans (Complex.abs_re_le_norm z) hz)
    constructor <;> linarith
  cases b
  · simpa [coordEffect, ht] using valid _ h₂
  · simpa [coordEffect, ht] using valid _ h₁

def tensorEffect {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] ℝ) : V ⊗[ℝ] W →ₗ[ℝ] ℝ :=
  (TensorProduct.lid ℝ ℝ).toLinearMap.comp (TensorProduct.map e f)

@[simp] theorem tensorEffect_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (e : V →ₗ[ℝ] ℝ) (f : W →ₗ[ℝ] ℝ) (v : V) (w : W) :
    tensorEffect e f (v ⊗ₜ[ℝ] w) = e v * f w := by simp [tensorEffect]

def traceForm (ι : Type*) [Fintype ι] : Herm ι →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap ι ℝ ℂ).comp (selfAdjoint.submodule ℝ (Mat ι)).subtype)

theorem lift_valid (ι : Type*) [Fintype ι] (b : Bool) :
    ∀ w ∈ minStates disks (density ι), tensorEffect (coordEffect b) (traceForm ι) w ∈ Set.Icc 0 1 := by
  apply convexHull_min _ ((convex_Icc 0 1).linear_preimage _)
  rintro _ ⟨k, hk, D, hD, rfl⟩
  change tensorEffect (coordEffect b) (traceForm ι) (k ⊗ₜ[ℝ] D) ∈ Set.Icc 0 1
  rw [tensorEffect_apply]
  have ht : traceForm ι D = 1 := by change D.val.trace.re = 1; rw [hD.2]; rfl
  simpa [ht] using coordEffect_valid b k hk

def corner (a b : Bool) : K := (1, if a then 1 else -1, if b then 1 else -1)

theorem corner_mem (a b : Bool) : corner a b ∈ disks := by
  cases a <;> cases b <;> simp [corner, disks]

theorem composite_obstruction {ι : Type*} [Fintype ι] {D : Herm ι} (hD : D ∈ density ι) :
    ¬ StatesToQuantum (minStates disks (density ι)) := by
  let w (a b : Bool) := corner a b ⊗ₜ[ℝ] D
  have mem (a b : Bool) : w a b ∈ minStates disks (density ι) := product_mem (corner_mem ..) hD
  have square : corner false false + corner true true = corner false true + corner true false := by
    ext <;> norm_num [corner]
  have sqTensor := congrArg (fun k : K => k ⊗ₜ[ℝ] D) square
  simp only [TensorProduct.add_tmul] at sqTensor
  have ht : traceForm ι D = 1 := by change D.val.trace.re = 1; rw [hD.2]; rfl
  apply square_obstruction (mem false false) (mem false true) (mem true false) (mem true true)
    sqTensor _ _ (lift_valid ι true) (lift_valid ι false) <;>
    norm_num [w, ht, coordEffect, corner]

def basisState {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : Herm ι :=
  ⟨Matrix.diagonal (Pi.single i 1), by
    change (Matrix.diagonal (Pi.single i (1 : ℂ))).IsHermitian
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]⟩

theorem basisState_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    basisState i ∈ density ι := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  · simp [basisState, Matrix.trace_diagonal, Pi.single_apply]

theorem no_quantum_embedding : ¬ StatesToQuantum statesAB :=
  composite_obstruction (basisState_mem ((0, 0) : PairBit))

end F12
