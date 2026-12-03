import Mathlib

/- A coordinate interface for the explicit two-qubit witness.
   The separate package-based build checks the witness against the registered types. -/
noncomputable section
namespace PC000289
open Matrix Set
open scoped Kronecker ComplexOrder

abbrev Vec (i : Type) := i → ℝ
abbrev Reversible (i : Type) := Vec i ≃ₗ[ℝ] Vec i

structure NormalizedBody (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] where
  states : Set V
  unitEffect : Module.Dual ℝ V
  compact : IsCompact states
  nonempty : Set.Nonempty states
  spans : (affineSpan ℝ states).carrier = unitEffect ⁻¹' {1}
  convex : Convex ℝ states

structure StateSpace (i : Type) extends NormalizedBody (Vec i) where
  reversibles : Subgroup (Reversible i)
  preserves : ∀ g ∈ reversibles, g '' states = states

variable {i j : Type}
def matrixOf [DecidableEq i] (u : Reversible i) : Matrix i i ℝ :=
  fun row col => u (Pi.single col 1) row
def HasCompactReversibles [DecidableEq i] (S : StateSpace i) :=
  IsCompact ((matrixOf (i := i)) '' (↑S.reversibles : Set (Reversible i)))
def PureStateTransitive (S : StateSpace i) :=
  ∀ p ∈ S.states.extremePoints ℝ, ∀ q ∈ S.states.extremePoints ℝ,
    ∃ iso ∈ S.reversibles, iso p = q
def productState (x : Vec i) (y : Vec j) : Vec (i × j) := fun ij => x ij.1 * y ij.2
def IsLocalEffect (S : StateSpace i) (e : Module.Dual ℝ (Vec i)) :=
  ∀ v ∈ S.states, e v ∈ Set.Icc 0 1

variable [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
def productEffect (l : Module.Dual ℝ (Vec i)) (r : Module.Dual ℝ (Vec j))
    (weights : Vec (i × j)) :=
  ∑ ij, (l (Pi.single ij.1 1) * r (Pi.single ij.2 1)) * weights ij
def productAction (u : Reversible i) (v : Reversible j) :=
  (matrixOf u ⊗ₖ matrixOf v).mulVec

structure Composite (L : StateSpace i) (R : StateSpace j) where
  joint : StateSpace (i × j)
  product_states : ∀ x ∈ L.states, ∀ y ∈ R.states, productState x y ∈ joint.states
  product_reversibles : ∀ u ∈ L.reversibles, ∀ v ∈ R.reversibles,
    ∃ w ∈ joint.reversibles, ∀ z, w z = productAction u v z
  unit_agrees : ∀ w, joint.unitEffect w = productEffect L.unitEffect R.unitEffect w
  product_effects : ∀ l r, IsLocalEffect L l → IsLocalEffect R r →
    ∀ z ∈ joint.states, productEffect l r z ∈ Set.Icc 0 1

variable {L : StateSpace i} {R : StateSpace j}
def CreatesCorrelations (J : Composite L R) :=
  ∃ w ∈ J.joint.reversibles, ∃ x ∈ L.states, ∃ y ∈ R.states,
    ∀ s ∈ L.states, ∀ t ∈ R.states, w (productState x y) ≠ productState s t

structure QuantumEmbedding (S : StateSpace i) (h : Type) [Fintype h] [DecidableEq h] where
  map : Vec i →ₗ[ℝ] Matrix h h ℂ
  density : ∀ x ∈ S.states, (map x).PosSemidef ∧ (map x).trace = 1
  intertwines : ∀ w ∈ S.reversibles, ∃ U ∈ unitary (Matrix h h ℂ),
    ∀ x ∈ S.states, map (w x) = U * map x * Uᴴ
  injective : Function.Injective map

def EmbedsIntoQuantum (J : Composite L R) :=
  ∃ n m : ℕ, ∃ a : QuantumEmbedding L (Fin (n+1)),
    ∃ b : QuantumEmbedding R (Fin (m+1)),
    ∃ c : QuantumEmbedding J.joint (Fin (n+1) × Fin (m+1)),
      ∀ x ∈ L.states, ∀ y ∈ R.states, c.map (productState x y) = a.map x ⊗ₖ b.map y

end PC000289
end
