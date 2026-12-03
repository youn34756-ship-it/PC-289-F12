import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction

/-! Independent problem statement. Every F12-specific definition used in the theorem
is given here. The solution is elaborated in a separate module. -/
noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct ComplexOrder Matrix.Norms.L2Operator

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
abbrev A := K ⊗[ℝ] Herm Bit
abbrev B := Herm Bit
def statesA : Set A := minStates disks (density Bit)
def statesB : Set B := density Bit

abbrev UGroup.{u_2} (ι : Type u_2) [Fintype ι] [DecidableEq ι] := unitary (Mat ι)
abbrev Rot := Circle × Circle
abbrev GA := Rot × UGroup Bit
abbrev GB := UGroup Bit
abbrev GAB := Rot × UGroup PairBit

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Coordinates supply the unique finite-dimensional vector topology on the algebraic tensor. -/
scoped instance tensorNorm : NormedAddCommGroup (V ⊗[ℝ] W) :=
  let e := (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun
  NormedAddCommGroup.induced _ _ e e.injective

scoped instance tensorNormedSpace : NormedSpace ℝ (V ⊗[ℝ] W) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun
end

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def radial (S : Set V) : Set V := {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ S, z = r • x}

def ConeSplits (C : Set V) : Prop :=
  ∃ P Q : Submodule ℝ V, IsCompl P Q ∧
    (∃ x ∈ C, x ∈ P ∧ x ≠ 0) ∧ (∃ y ∈ C, y ∈ Q ∧ y ≠ 0) ∧
    ∀ z ∈ C, ∃ x ∈ C, x ∈ P ∧ ∃ y ∈ C, y ∈ Q ∧ x+y = z
end

structure ProperSystem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set V) (u : Module.Dual ℝ V) : Prop where
  nonempty : S.Nonempty
  compact : IsCompact S
  convex : Convex ℝ S
  closedCone : IsClosed (radial S)
  zero_mem : 0 ∈ radial S
  add_mem : ∀ x ∈ radial S, ∀ y ∈ radial S, x+y ∈ radial S
  smul_mem : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ radial S, r • x ∈ radial S
  pointed : ∀ x ∈ radial S, -x ∈ radial S → x = 0
  spanning : Submodule.span ℝ (radial S) = ⊤
  strictMass : ∀ x ∈ radial S, x ≠ 0 → 0 < u x
  base : {x ∈ radial S | u x = 1} = S

def Effects {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Set (Module.Dual ℝ V) :=
  {e | ∀ x ∈ S, e x ∈ Icc 0 1}

/-- A continuous family of reversible real-linear transformations of a normalized state space. -/
structure ReversibleAction {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) (act : G → V ≃ₗ[ℝ] V) : Prop where
  identity : ∀ x, act 1 x = x
  composition : ∀ g h x, act (g*h) x = act g (act h x)
  preserves : ∀ g, act g '' S = S
  continuousOrbit : ∀ x, Continuous (fun g => act g x)

def PureTransitive {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (op : G → V ≃ₗ[ℝ] V) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, ∃ g, op g x = y

/-- All operational conditions use the same state spaces, product and actions. -/
structure CompositeWitness (prod : A → B → AB)
    (eff : Module.Dual ℝ A → Module.Dual ℝ B → Module.Dual ℝ AB)
    (aOp : GA → A ≃ₗ[ℝ] A) (bOp : GB → B ≃ₗ[ℝ] B) (cOp : GAB → AB ≃ₗ[ℝ] AB) : Prop where
  tensorIdentification : ∃ j : A ⊗[ℝ] B ≃ₗ[ℝ] AB, ∀ a b, j (a ⊗ₜ[ℝ] b) = prod a b
  preparations : ∀ a ∈ statesA, ∀ b ∈ statesB, prod a b ∈ statesAB
  measurements : ∀ e ∈ Effects statesA, ∀ f ∈ Effects statesB, eff e f ∈ Effects statesAB
  probabilities : ∀ e f a b, eff e f (prod a b) = e a * f b
  tomography : Submodule.span ℝ (image2 eff (Effects statesA) (Effects statesB)) = ⊤
  actionOnA : ReversibleAction statesA aOp
  actionOnB : ReversibleAction statesB bOp
  actionOnAB : ReversibleAction statesAB cOp
  pureA : PureTransitive statesA aOp
  pureB : PureTransitive statesB bOp
  localProducts : ∀ g h, ∃ t, ∀ a b, cOp t (prod a b) = prod (aOp g a) (bOp h b)
  entangler : ∃ t : GAB, ∃ p : Path (1 : GAB) t,
    (∀ w, Continuous fun s => cOp (p s) w) ∧
    (∃ a ∈ statesA, ∃ b ∈ statesB,
      cOp t (prod a b) ∉ convexHull ℝ {z | ∃ x ∈ statesA, ∃ y ∈ statesB, z = prod x y}) ∧
    ¬ ∃ (f : A →ₗ[ℝ] A) (g : B →ₗ[ℝ] B), ∀ a b, cOp t (prod a b) = prod (f a) (g b)

/-- Concrete counterexample to the irreducible-local-cone strengthening of F12. -/
def Counterexample : Prop :=
  (∃ u, ProperSystem statesA u) ∧ (∃ u, ProperSystem statesB u) ∧
  (∃ u, ProperSystem statesAB u) ∧
  (¬ ConeSplits (radial statesA) ∧ ¬ ConeSplits (radial statesB)) ∧
  (Module.finrank ℝ A = 20 ∧ Module.finrank ℝ B = 4 ∧ Module.finrank ℝ AB = 80) ∧
  ((CompactSpace GA ∧ PathConnectedSpace GA) ∧ (CompactSpace GB ∧ PathConnectedSpace GB)) ∧
  (∃ prod eff aOp bOp cOp, CompositeWitness prod eff aOp bOp cOp) ∧
  ¬ StatesToQuantum statesAB

theorem counterexample : Counterexample := by
  sorry

end F12
