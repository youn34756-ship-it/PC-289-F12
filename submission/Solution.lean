import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Maps.Proper.Basic

/- PC289.PublicModel -/
section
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
end

/- F12.Obstruction -/
section
namespace F12

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix

abbrev Mat (n : Type*) := Matrix n n ℂ

def StatesToQuantum {V : Type*} [AddCommGroup V] [Module ℝ V]
    (states : Set V) : Prop :=
  ∃ (d : ℕ) (φ : V →ₗ[ℝ] Mat (Fin d)),
    (∀ w ∈ states, (φ w).PosSemidef ∧ (φ w).trace = 1) ∧
    ∀ e : V →ₗ[ℝ] ℝ, (∀ w ∈ states, e w ∈ Set.Icc 0 1) →
      ∃ E : Mat (Fin d), E.PosSemidef ∧ (1 - E).PosSemidef ∧
        ∀ w ∈ states, (E * φ w).trace = (e w : ℂ)

/-- Vanishing Born probability annihilates the density operator on the left. -/
theorem mul_zero_of_trace_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X D : Mat n} (hx : X.PosSemidef) (hd : D.PosSemidef)
    (h : (X * D).trace = 0) : X * D = 0 := by
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  have hab : a * bᴴ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (b * (aᴴ * (a * bᴴ))).trace := by rw [Matrix.mul_assoc]
      _ = ((aᴴ * (a * bᴴ)) * b).trace := Matrix.trace_mul_comm _ _
      _ = ((aᴴ * a) * (bᴴ * b)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := h
  simp only [Matrix.star_eq_conjTranspose]
  calc
    _ = aᴴ * (a * bᴴ) * b := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hab]; simp

theorem mul_eq_self_of_trace_one {n : Type*} [Fintype n] [DecidableEq n] {X D : Mat n}
    (hx : (1-X).PosSemidef) (hd : D.PosSemidef) (ht : D.trace = 1)
    (h : (X*D).trace = 1) : X*D = D := by
  have hz : ((1-X)*D).trace = 0 := by rw [sub_mul,one_mul,Matrix.trace_sub,ht,h,sub_self]
  have eq := mul_zero_of_trace_zero hx hd hz
  rw [sub_mul,one_mul,sub_eq_zero] at eq
  exact eq.symm

/-- The zero product of two positive densities expresses orthogonality of their ranges. -/
theorem deterministic_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {X D E : Mat n}
    (hx : X.PosSemidef) (hi : (1-X).PosSemidef) (hd : D.PosSemidef) (he : E.PosSemidef)
    (ht : E.trace = 1) (h0 : (X*D).trace = 0) (h1 : (X*E).trace = 1) : D*E = 0 := by
  have hz := congrArg Matrix.conjTranspose (mul_zero_of_trace_zero hx hd h0)
  rw [Matrix.conjTranspose_mul, hd.isHermitian.eq, hx.isHermitian.eq, Matrix.conjTranspose_zero] at hz
  calc
    D*E = D*(X*E) := by rw [mul_eq_self_of_trace_one hi he ht h1]
    _ = 0 := by rw [← Matrix.mul_assoc,hz,zero_mul]

theorem square_obstruction {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set V} {a b c d : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hs : a + d = b + c) (x y : V →ₗ[ℝ] ℝ)
    (hx : ∀ w ∈ S, x w ∈ Set.Icc 0 1) (hy : ∀ w ∈ S, y w ∈ Set.Icc 0 1)
    (xa : x a = 0) (xb : x b = 0) (xc : x c = 1) (xd : x d = 1)
    (yc : y c = 0) (yd : y d = 1) : ¬ StatesToQuantum S := by
  rintro ⟨n, φ, hφ, he⟩
  obtain ⟨X, hX, hI, readX⟩ := he x hx
  obtain ⟨Y, _, _, readY⟩ := he y hy
  have kill (w) (hw : w ∈ S) (hz : x w = 0) : X * φ w = 0 :=
    mul_zero_of_trace_zero hX (hφ w hw).1 (by rw [readX w hw, hz]; simp)
  have fix (w) (hw : w ∈ S) (ho : x w = 1) : X * φ w = φ w :=
    mul_eq_self_of_trace_one hI (hφ w hw).1 (hφ w hw).2 (by rw [readX w hw, ho]; simp)
  have equality := congrArg (fun w => X * φ w) hs
  simp only [map_add, mul_add, kill a ha xa, kill b hb xb, fix c hc xc, fix d hd xd,
    zero_add] at equality
  have read := readY d hd
  rw [equality, readY c hc, yc, yd] at read
  norm_num at read

end F12
end

/- F12.Model -/
section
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
end
end

/- F12.Geometry -/
section
noncomputable section
namespace F12
open Set Metric

/-- The normalized base of a nontrivial cone direct sum is the convex hull
of its two nonempty sections in complementary linear subspaces. -/
def BaseSplits {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∃ P Q : Submodule ℝ V, IsCompl P Q ∧ (S ∩ P).Nonempty ∧ (S ∩ Q).Nonempty ∧
    S = convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))

theorem irreducible_of_connected_extreme {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hc : IsCompact S) (hv : Convex ℝ S) (hz : 0 ∉ S)
    (he : IsPreconnected (S.extremePoints ℝ)) : ¬ BaseSplits S := by
  rintro ⟨P, Q, hpq, ⟨x, hx, hxp⟩, ⟨y, hy, hyq⟩, hs⟩
  have cover : S.extremePoints ℝ ⊆ (P : Set V) ∪ Q := by
    intro z h
    rw [hs] at h
    exact (extremePoints_convexHull_subset h).elim (fun t => Or.inl t.2) (fun t => Or.inr t.2)
  have lift (L : Submodule ℝ V) (h : S.extremePoints ℝ ⊆ L) : S ⊆ L := by
    rw [← closure_convexHull_extremePoints hc hv]
    exact closure_minimal (convexHull_min h L.convex) L.closed_of_finiteDimensional
  have overlap {z : V} (h : z ∈ S) (hp : z ∈ P) (hq : z ∈ Q) : False := by
    have hzero : z ∈ (⊥ : Submodule ℝ V) := hpq.inf_eq_bot ▸ (show z ∈ P ⊓ Q from ⟨hp,hq⟩)
    exact hz ((show z = 0 from hzero) ▸ h)
  have meets (L M : Submodule ℝ V) (hcover : S.extremePoints ℝ ⊆ (L : Set V) ∪ M)
      (outside : ¬ S ⊆ M) : (S.extremePoints ℝ ∩ L).Nonempty := by
    by_contra hn
    apply outside
    apply lift
    intro z hez
    exact (hcover hez).resolve_left (fun hzL => hn ⟨z,hez,hzL⟩)
  have p := meets P Q cover (fun h => overlap hx hxp (h hx))
  have q := meets Q P (by simpa [Set.union_comm] using cover) (fun h => overlap hy (h hy) hyq)
  obtain ⟨z, hez, hp, hq⟩ := isPreconnected_closed_iff.mp he P Q P.closed_of_finiteDimensional
    Q.closed_of_finiteDimensional cover p q
  exact overlap hez.1 hp hq

theorem disks_eq : disks = {(1 : ℝ)} ×ˢ
    (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  ext k
  simp [disks, Metric.mem_closedBall, dist_zero_right]

theorem disks_compact : IsCompact disks := by
  rw [disks_eq]
  exact isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem disks_convex : Convex ℝ disks := by
  rw [disks_eq]
  exact Convex.prod (convex_singleton _) ((convex_closedBall _ _).prod (convex_closedBall _ _))

theorem disks_extreme : disks.extremePoints ℝ = {(1 : ℝ)} ×ˢ
    (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) := by
  rw [disks_eq, extremePoints_prod, extremePoints_prod, extremePoints_singleton,
    StrictConvexSpace.extremePoints_closedBall_eq_sphere]

theorem disks_extreme_connected : IsConnected (disks.extremePoints ℝ) := by
  rw [disks_extreme]
  have hc : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _ zero_le_one
  exact isConnected_singleton.prod (hc.prod hc)

theorem disks_irreducible : ¬ BaseSplits disks :=
  irreducible_of_connected_extreme disks_compact disks_convex (by simp [disks])
    disks_extreme_connected.isPreconnected

end F12
end
end

/- F12.Cones -/
section
noncomputable section
namespace F12
open Set

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def radial (S : Set V) : Set V := {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ S, z = r • x}

def ConeSplits (C : Set V) : Prop :=
  ∃ P Q : Submodule ℝ V, IsCompl P Q ∧
    (∃ x ∈ C, x ∈ P ∧ x ≠ 0) ∧ (∃ y ∈ C, y ∈ Q ∧ y ≠ 0) ∧
    ∀ z ∈ C, ∃ x ∈ C, x ∈ P ∧ ∃ y ∈ C, y ∈ Q ∧ x+y = z

theorem subset_radial {S : Set V} : S ⊆ radial S :=
  fun x hx => ⟨1,zero_le_one,x,hx,(one_smul ℝ x).symm⟩

variable {S : Set V} (u : V →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1)
include hu

theorem radial_base : {x ∈ radial S | u x = 1} = S := by
  ext x
  constructor
  · rintro ⟨⟨r,_,v,hv,rfl⟩,h⟩
    have hr : r = 1 := by simpa [hu v hv] using h
    simpa [hr] using hv
  · intro hx
    exact ⟨subset_radial hx,hu _ hx⟩

theorem cone_split_implies_base_split (cv : Convex ℝ S) (h : ConeSplits (radial S)) :
    BaseSplits S := by
  obtain ⟨P,Q,hpq,hp,hq,split⟩ := h
  have nonempty (L : Submodule ℝ V) (hL : ∃ x ∈ radial S, x ∈ L ∧ x ≠ 0) : (S ∩ L).Nonempty := by
    obtain ⟨_,⟨r,_,x,hx,rfl⟩,hr,hn⟩ := hL
    exact ⟨x,hx,(L.smul_mem_iff (fun h => hn (by simp [h]))).mp hr⟩
  refine ⟨P,Q,hpq,nonempty P hp,nonempty Q hq,Subset.antisymm ?_
    (convexHull_min (union_subset inter_subset_left inter_subset_left) cv)⟩
  intro z hz
  obtain ⟨_,⟨r,hr,x,hx,rfl⟩,hxp,_,⟨s,hs,y,hy,rfl⟩,hyq,eq⟩ := split z (subset_radial hz)
  have h1 : r + s = 1 := by simpa [hu _ hx, hu _ hy, hu _ hz] using congrArg u eq
  by_cases zr : r = 0
  · have zs : s = 1 := by linarith
    simpa [← eq,zr,zs] using (subset_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))
      (Or.inr ⟨hy, by simpa [zs] using hyq⟩) : y ∈ _)
  by_cases zs : s = 0
  · have zr' : r = 1 := by linarith
    simpa [← eq,zs,zr'] using (subset_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))
      (Or.inl ⟨hx, by simpa [zr'] using hxp⟩) : x ∈ _)
  rw [← eq]
  exact (convex_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))) (subset_convexHull ℝ _ (Or.inl ⟨hx,(P.smul_mem_iff zr).mp hxp⟩))
    (subset_convexHull ℝ _ (Or.inr ⟨hy,(Q.smul_mem_iff zs).mp hyq⟩)) hr hs h1

theorem radial_strict_positive {x : V} (hx : x ∈ radial S) (hn : x ≠ 0) : 0 < u x := by
  obtain ⟨r,hr,y,hy,rfl⟩ := hx
  simpa [hu y hy] using hr.lt_of_ne' (fun h => hn (by simp [h]))

omit hu u in
theorem radial_add (hS : Convex ℝ S) {x y : V} (hx : x ∈ radial S) (hy : y ∈ radial S) :
    x+y ∈ radial S := by
  obtain ⟨a,ha,x,hx,rfl⟩ := hx
  obtain ⟨b,hb,y,hy,rfl⟩ := hy
  by_cases h : a+b = 0
  · have az : a=0 := by linarith
    have bz : b=0 := by linarith
    exact ⟨0,le_rfl,x,hx,by simp [az,bz]⟩
  have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  refine ⟨a+b,hp.le,_,hS hx hy (div_nonneg ha hp.le) (div_nonneg hb hp.le)
    (show a/(a+b)+b/(a+b)=1 by field_simp),?_⟩
  rw [smul_add,smul_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp

end

theorem radial_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hc : IsCompact S) (u : V →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) :
    IsClosed (radial S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let G : Set (V × S) := {p | 0 ≤ u p.1 ∧ p.1 = u p.1 • (p.2 : V)}
  have hG : IsClosed G := (isClosed_le continuous_const (u.continuous_of_finiteDimensional.comp
    continuous_fst)).inter (isClosed_eq continuous_fst ((u.continuous_of_finiteDimensional.comp
    continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
  suffices eq : radial S = Prod.fst '' G by rw [eq]; exact isClosedMap_fst_of_compactSpace G hG
  ext z
  constructor
  · rintro ⟨r,hr,x,hx,rfl⟩
    have ev : u (r • x) = r := by simp [hu _ hx]
    exact ⟨(r • x,⟨x,hx⟩),⟨ev.symm ▸ hr,by simp [ev]⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,hy,rfl⟩
    exact ⟨u x,hy.1,y.val,y.2,hy.2⟩

end F12
end
end

/- F12.Quantum -/
section
noncomputable section
namespace F12
open Matrix Set Unitary Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev UGroup (ι : Type*) [Fintype ι] [DecidableEq ι] := unitary (Mat ι)

/-- Finite spectrum makes a logarithm continuous on the spectrum of each unitary.
The CFC computation follows mathlib's expUnitary_argSelfAdjoint. -/
theorem unitary_connected : PathConnectedSpace (UGroup ι) := by
  classical
  have sur : Function.Surjective (selfAdjoint.expUnitary : selfAdjoint (Mat ι) → UGroup ι) := by
    intro u
    refine ⟨argSelfAdjoint u, Subtype.ext ?_⟩
    have hc := (u.val.finite_spectrum)
    rw [selfAdjoint.expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul ..,
      ← cfc_comp' (hg := (hc.image _).continuousOn _) (hf := hc.continuousOn _) ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Mat ι)]
    congr! 1 with y hy
    have hn : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
    have hlog : Complex.I * y.arg = Complex.log y :=
      Complex.ext (by simp [Complex.log_re, hn]) (by simp [Complex.log_im])
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log (by aesop : y ≠ 0)
  exact sur.pathConnectedSpace selfAdjoint.continuous_expUnitary

theorem unitary_compact [Nonempty ι] : CompactSpace (UGroup ι) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Mat ι) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  simpa [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hu]

def conjugate (u : UGroup ι) : Herm ι →ₗ[ℝ] Herm ι where
  toFun D := ⟨conjStarAlgAut ℝ (Mat ι) u D.val, by
    change star ((conjStarAlgAut ℝ (Mat ι) u) D.val) = _
    rw [← map_star, show star D.val = D.val from D.2]⟩
  map_add' x y := Subtype.ext ((conjStarAlgAut ℝ (Mat ι) u).map_add x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (conjStarAlgAut ℝ (Mat ι) u).toAlgEquiv.toLinearEquiv r x.val)

@[simp] theorem conjugate_one (x : Herm ι) : conjugate 1 x = x := by
  apply Subtype.ext
  change (conjStarAlgAut ℝ (Mat ι) 1) x.val = _
  rw [map_one]; rfl

theorem conjugate_mul (u v : UGroup ι) (x : Herm ι) :
    conjugate (u*v) x = conjugate u (conjugate v x) :=
  Subtype.ext (conjStarAlgAut_mul_apply ..)

def unitaryAction (u : UGroup ι) : Herm ι ≃ₗ[ℝ] Herm ι :=
  LinearEquiv.ofLinear (conjugate u) (conjugate u⁻¹)
    (by ext1 x; change conjugate u (conjugate u⁻¹ x) = x; rw [← conjugate_mul]; simp)
    (by ext1 x; change conjugate u⁻¹ (conjugate u x) = x; rw [← conjugate_mul]; simp)

theorem conjugate_density (u : UGroup ι) {x : Herm ι} (hx : x ∈ density ι) :
    conjugate u x ∈ density ι := by
  refine ⟨hx.1.mul_mul_conjTranspose_same u.val, ?_⟩
  change (u.val * x.val * star u.val).trace = 1
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, hx.2]

theorem unitaryAction_preserves (u : UGroup ι) : unitaryAction u '' density ι = density ι := by
  refine Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => conjugate_density u hx) ?_
  intro x hx
  exact ⟨_, conjugate_density u⁻¹ hx, (unitaryAction u).apply_symm_apply x⟩

theorem density_convex : Convex ℝ (density ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  change (a • x.val + b • y.val).trace = 1
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2, hy.2]
  simpa [Complex.real_smul] using congrArg ((↑) : ℝ → ℂ) hab

theorem density_weights {D : Herm ι} (h : D ∈ density ι) :
    ∑ i, h.1.isHermitian.eigenvalues i = 1 := by
  have ht := h.1.isHermitian.trace_eq_sum_eigenvalues
  simpa using congrArg Complex.re (ht.symm.trans h.2)

def orbitStates (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Herm ι) :=
  {x | ∃ (u : UGroup ι) (i : ι), x = conjugate u (basisState i)}

theorem spectral_sum (D : Herm ι) (h : D.val.IsHermitian) :
    ∑ i, h.eigenvalues i • conjugate h.eigenvectorUnitary (basisState i) = D := by
  simp_rw [← (conjugate h.eigenvectorUnitary).map_smul]
  rw [← map_sum]
  apply Subtype.ext
  apply Eq.trans _ h.spectral_theorem.symm
  apply congrArg (conjStarAlgAut ℂ (Mat ι) h.eigenvectorUnitary)
  ext i j
  by_cases hij : i = j <;> simp [basisState, Matrix.sum_apply, Pi.single_apply, Complex.real_smul, hij]

theorem spectral_hull : density ι = convexHull ℝ (orbitStates ι) := by
  classical
  refine Subset.antisymm ?_ (convexHull_min ?_ density_convex)
  · intro D hD
    let h := hD.1.isHermitian
    let u := h.eigenvectorUnitary
    have sum_eq := spectral_sum D h
    rw [← sum_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hD.1.eigenvalues_nonneg i)
      (density_weights hD) (fun i _ => subset_convexHull ℝ _ ⟨u,i,rfl⟩)
  · rintro _ ⟨u,i,rfl⟩
    exact conjugate_density u (basisState_mem i)

end
end F12
end
end

/- F12.Dynamics -/
section
noncomputable section
namespace F12
open Matrix
open scoped TensorProduct Kronecker ComplexOrder

section
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]

theorem minStates_map_right {S : Set V} {T : Set W} {U : Set Z} (f : W →ₗ[ℝ] Z)
    (hf : Set.MapsTo f T U) : Set.MapsTo (f.lTensor V) (minStates S T) (minStates S U) := by
  apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage _)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change f.lTensor V (x ⊗ₜ[ℝ] y) ∈ minStates S U
  simpa using product_mem hx (hf hy)
end

def kron (x y : Herm Bit) : Herm PairBit :=
  ⟨x.val ⊗ₖ y.val, by
    change (x.val ⊗ₖ y.val)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, show x.valᴴ = x.val from x.2,
      show y.valᴴ = y.val from y.2]⟩

def kronMap : Herm Bit →ₗ[ℝ] Herm Bit →ₗ[ℝ] Herm PairBit :=
  LinearMap.mk₂ ℝ kron
    (fun x y z => Subtype.ext <| Matrix.add_kronecker x.val y.val z.val)
    (fun r x y => Subtype.ext <| Matrix.smul_kronecker r x.val y.val)
    (fun x y z => Subtype.ext <| Matrix.kronecker_add x.val y.val z.val)
    (fun r x y => Subtype.ext <| Matrix.kronecker_smul r x.val y.val)

def joint (a : A) (b : B) : AB := (kronMap.flip b).lTensor K a

@[simp] theorem joint_product (k : K) (x y : Herm Bit) :
    joint (k ⊗ₜ[ℝ] x) y = k ⊗ₜ[ℝ] kron x y := by simp [joint, kronMap]

theorem joint_mem {a : A} {b : B} (ha : a ∈ statesA) (hb : b ∈ statesB) :
    joint a b ∈ statesAB := by
  apply minStates_map_right (kronMap.flip b) _ ha
  intro x hx
  exact ⟨hx.1.kronecker hb.1, (Matrix.trace_kronecker _ _).trans (by rw [hx.2, hb.2, mul_one])⟩

def cnotIndex (i : PairBit) : PairBit := (i.1, i.2 + i.1)

theorem cnot_twice (i : PairBit) : cnotIndex (cnotIndex i) = i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> decide

def cnotHerm : Herm PairBit →ₗ[ℝ] Herm PairBit where
  toFun D := ⟨D.val.submatrix cnotIndex cnotIndex, (show D.val.IsHermitian from D.2).submatrix _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem cnotHerm_twice (D : Herm PairBit) : cnotHerm (cnotHerm D) = D := by
  apply Subtype.ext
  ext i j
  change D.val (cnotIndex (cnotIndex i)) (cnotIndex (cnotIndex j)) = _
  rw [cnot_twice, cnot_twice]

def cnotEquiv : Herm PairBit ≃ₗ[ℝ] Herm PairBit :=
  LinearEquiv.ofInvolutive cnotHerm cnotHerm_twice

def gate : AB ≃ₗ[ℝ] AB := cnotEquiv.lTensor K

theorem cnot_density : Set.MapsTo cnotHerm (density PairBit) (density PairBit) := by
  intro D hD
  refine ⟨hD.1.submatrix _, ?_⟩
  let p : PairBit ≃ PairBit := ⟨_, _, cnot_twice, cnot_twice⟩
  change (∑ i, D.val (p i) (p i)) = 1
  exact (Equiv.sum_comp p fun i => D.val i i).trans hD.2

theorem gate_reversible : gate '' statesAB = statesAB := by
  have h : Set.MapsTo gate statesAB statesAB := minStates_map_right cnotHerm cnot_density
  apply Set.Subset.antisymm (Set.image_subset_iff.mpr h)
  intro w hw
  refine ⟨gate w, h hw, ?_⟩
  clear hw
  induction w using TensorProduct.inductionOn with
  | tmul k D =>
    change k ⊗ₜ[ℝ] cnotHerm (cnotHerm D) = k ⊗ₜ[ℝ] D
    rw [cnotHerm_twice]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Discarding the disk factor by its normalization functional. -/
def discardK (ι : Type*) : (K ⊗[ℝ] Herm ι) →ₗ[ℝ] Herm ι :=
  (TensorProduct.lid ℝ _).toLinearMap.comp ((LinearMap.fst ℝ ℝ (ℂ × ℂ)).rTensor (Herm ι))

@[simp] theorem discard_tmul (ι : Type*) (k : K) (D : Herm ι) :
    discardK ι (k ⊗ₜ[ℝ] D) = k.1 • D := by simp [discardK]

theorem discard_joint (a : A) (b : B) : discardK PairBit (joint a b) = kron (discardK Bit a) b := by
  induction a using TensorProduct.inductionOn with
  | tmul k D =>
    rw [joint_product, discard_tmul, discard_tmul]
    exact ((kronMap.flip b).map_smul k.1 D).symm
  | add x y hx hy =>
    change discardK _ ((kronMap.flip b).lTensor K (x+y)) = (kronMap.flip b) (discardK _ (x+y))
    simp only [map_add]
    exact congrArg₂ (· + ·) hx hy

end F12
end
end

/- F12.PureTensor -/
section
noncomputable section
namespace F12
open Set
open scoped TensorProduct

section
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]

private theorem map_segment (f : V →ₗ[ℝ] W) {p x y : V}
    (h : p ∈ openSegment ℝ x y) : f p ∈ openSegment ℝ (f x) (f y) := by
  rcases h with ⟨a,b,ha,hb,hs,he⟩
  exact ⟨a,b,ha,hb,hs, by rw [← he]; simp⟩

/-- If a linear map is one-to-one on a generating fibre over an extreme point,
convexification preserves that fibre and its unique point is extreme. -/
theorem extreme_lift {G : Set V} {T : Set W} {z : V} (hz : z ∈ G) (f : V →ₗ[ℝ] W)
    (ht : Convex ℝ T) (hmap : MapsTo f G T) (he : f z ∈ T.extremePoints ℝ)
    (hf : ∀ p ∈ G, f p = f z → p = z) : z ∈ (convexHull ℝ G).extremePoints ℝ := by
  let good : Set V := {p | f p ∈ T ∧ (f p = f z → p = z)}
  have cover : convexHull ℝ G ⊆ good := by
    apply convexHull_min (t := good) (fun p hp => ⟨hmap hp, hf p hp⟩)
    apply convex_iff_openSegment_subset.mpr
    intro p hp q hq r hr
    have hi := map_segment f hr
    refine ⟨ht.openSegment_subset hp.1 hq.1 hi, fun eq => ?_⟩
    rw [eq] at hi
    obtain ⟨hp',hq'⟩ := (mem_extremePoints.mp he).2 _ hp.1 _ hq.1 hi
    rw [hp.2 hp', hq.2 hq', openSegment_same] at hr
    exact hr
  refine ⟨subset_convexHull ℝ G hz, ?_⟩
  intro p hp q hq h
  exact (cover hp).2 (he.2 (cover hp).1 (cover hq).1 (map_segment f h))

def marginals (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) :
    V ⊗[ℝ] W →ₗ[ℝ] V × W :=
  ((TensorProduct.rid ℝ V).toLinearMap.comp (v.lTensor V)).prod
    ((TensorProduct.lid ℝ W).toLinearMap.comp (u.rTensor W))

@[simp] theorem marginals_tmul (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) (x : V) (y : W) :
    marginals u v (x ⊗ₜ[ℝ] y) = (v y • x, u x • y) := by
  simp [marginals]

theorem pure_minStates {S : Set V} {T : Set W} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) (hv : ∀ y ∈ T, v y = 1) :
    (minStates S T).extremePoints ℝ =
      {z | ∃ x ∈ S.extremePoints ℝ, ∃ y ∈ T.extremePoints ℝ, z = x ⊗ₜ[ℝ] y} := by
  let m := marginals u v
  have ev (x) (hx : x ∈ S) (y) (hy : y ∈ T) : m (x ⊗ₜ[ℝ] y) = (x,y) := by
    simp [m, hu x hx, hv y hy]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := extremePoints_convexHull_subset hz
    refine ⟨x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, rfl⟩
    · intro a ha b hb h
      have eq := hz.2 (product_mem ha hy) (product_mem hb hy)
        (map_segment ((TensorProduct.mk ℝ V W).flip y) h)
      have e := congrArg m eq
      rw [ev _ ha _ hy, ev _ hx _ hy] at e
      exact congrArg Prod.fst e
    · intro a ha b hb h
      have eq := hz.2 (product_mem hx ha) (product_mem hx hb)
        (map_segment (TensorProduct.mk ℝ V W x) h)
      have e := congrArg m eq
      rw [ev _ hx _ ha, ev _ hx _ hy] at e
      exact congrArg Prod.snd e
  · rintro ⟨x,hx,y,hy,rfl⟩
    apply extreme_lift (G := {p | ∃ a ∈ S, ∃ b ∈ T, p = a ⊗ₜ[ℝ] b})
      ⟨x,hx.1,y,hy.1,rfl⟩ m (hs.prod ht)
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      rw [ev _ ha _ hb]
      exact ⟨ha,hb⟩
    · rw [ev _ hx.1 _ hy.1, extremePoints_prod]
      exact ⟨hx,hy⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩ h
      rw [ev _ ha _ hb, ev _ hx.1 _ hy.1, Prod.mk.injEq] at h
      rw [h.1,h.2]

end
end F12
end
end

/- F12.Compact -/
section
noncomputable section
namespace F12
open Set
open scoped TensorProduct

/-- Carathéodory bounds the number of vertices in a compact parametrization. -/
theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hc : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let mix (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → S)) : E :=
    ∑ i, p.1.val i • (p.2 i).val
  have cont (n : ℕ) : Continuous (mix n) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  suffices eq : convexHull ℝ S = ⋃ n : Fin (Module.finrank ℝ E + 2), range (mix n.val) by
    rw [eq]
    exact isCompact_iUnion fun n => isCompact_range (cont n.val)
  ext x
  constructor
  · intro hx
    obtain ⟨ι,inst,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI := inst
    have hn := hi.card_le_finrank_succ
    have hd := (vectorSpan ℝ (range z)).finrank_le
    let n : Fin (Module.finrank ℝ E + 2) := ⟨Fintype.card ι, by omega⟩
    let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨(⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hs⟩,
      fun i => ⟨z (e i), hz (mem_range_self _)⟩), ?_⟩
    exact (e.sum_comp (fun i => w i • z i)).trans he
  · rintro hx
    obtain ⟨n, ⟨w,z⟩, rfl⟩ := mem_iUnion.mp hx
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => w.2.1 i) w.2.2
      (fun i _ => subset_convexHull ℝ S (z i).2)

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Coordinates supply the unique finite-dimensional vector topology on the algebraic tensor. -/
scoped instance tensorNorm : NormedAddCommGroup (V ⊗[ℝ] W) :=
  let e := (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun
  NormedAddCommGroup.induced _ _ e e.injective

scoped instance tensorNormedSpace : NormedSpace ℝ (V ⊗[ℝ] W) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun

theorem tensor_continuous : Continuous (fun p : V × W => p.1 ⊗ₜ[ℝ] p.2) := by
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℝ (V ⊗[ℝ] W) := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left (TensorProduct.mk ℝ V W)

theorem compact_minStates {S : Set V} {T : Set W} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (minStates S T) := by
  apply compact_hull
  convert (hs.prod ht).image tensor_continuous using 1
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩

end
end F12
end
end

/- F12.Local -/
section
noncomputable section
namespace F12
open Set Matrix Unitary
open scoped ComplexOrder Matrix.Norms.L2Operator TensorProduct

theorem conjugate_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Herm ι) :
    Continuous (fun u : UGroup ι => conjugate u D) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : UGroup ι => u.val * D.val * star u.val)
  fun_prop

theorem density_compact {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsCompact (density ι) := by
  letI := unitary_compact (ι := ι)
  have eq : orbitStates ι = ⋃ i : ι, range (fun u : UGroup ι => conjugate u (basisState i)) := by
    ext D
    constructor
    · rintro ⟨u,i,rfl⟩
      exact mem_iUnion.mpr ⟨i, mem_range_self u⟩
    · intro h
      obtain ⟨i,u,rfl⟩ := mem_iUnion.mp h
      exact ⟨u,i,rfl⟩
  rw [spectral_hull, eq]
  exact compact_hull (isCompact_iUnion fun i => isCompact_range (conjugate_continuous _))

def bitFlip : UGroup Bit :=
  ⟨!![0,1;1,0], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.one_apply]⟩

theorem flip_basis : conjugate bitFlip (basisState 0) = basisState (1 : Bit) := by
  apply Subtype.ext
  change bitFlip.val * (basisState (0 : Bit)).val * bitFlip.valᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, bitFlip,
    basisState, Matrix.diagonal_apply, Pi.single_apply, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]

def qubitOrbit (u : UGroup Bit) : B := conjugate u (basisState 0)

theorem orbit_eq_range : orbitStates Bit = range qubitOrbit := by
  ext D
  constructor
  · rintro ⟨u,i,rfl⟩
    fin_cases i
    · exact ⟨u,rfl⟩
    · exact ⟨u * bitFlip, by simp [qubitOrbit, conjugate_mul, flip_basis]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,0,rfl⟩

theorem qubit_pure : statesB.extremePoints ℝ = range qubitOrbit := by
  have sub : statesB.extremePoints ℝ ⊆ range qubitOrbit := by
    unfold statesB
    rw [spectral_hull, orbit_eq_range]
    exact extremePoints_convexHull_subset
  obtain ⟨x,hx⟩ := (density_compact (ι := Bit)).extremePoints_nonempty
    ⟨basisState 0, basisState_mem _⟩
  obtain ⟨v, hv⟩ := sub hx
  apply Subset.antisymm sub
  rintro _ ⟨u,rfl⟩
  let t := u * v⁻¹
  have h := mem_image_of_mem (unitaryAction t) hx
  rw [image_extremePoints, unitaryAction_preserves] at h
  rw [← hv] at h
  have e : unitaryAction t (qubitOrbit v) = qubitOrbit u := by
    change conjugate (u*v⁻¹) (conjugate v _) = _
    rw [← conjugate_mul, inv_mul_cancel_right]
    rfl
  exact e ▸ h

theorem qubit_pure_connected : IsConnected (statesB.extremePoints ℝ) := by
  letI := unitary_connected (ι := Bit)
  rw [qubit_pure]
  exact isConnected_range (conjugate_continuous _)

theorem localA_pure : statesA.extremePoints ℝ =
    {p | ∃ k ∈ disks.extremePoints ℝ, ∃ D ∈ statesB.extremePoints ℝ, p = k ⊗ₜ[ℝ] D} := by
  apply pure_minStates disks_convex density_convex (LinearMap.fst ℝ ℝ (ℂ × ℂ)) (traceForm Bit)
  · exact fun _ h => h.1
  · intro D h
    change D.val.trace.re = 1
    rw [h.2]; rfl

theorem localA_pure_connected : IsConnected (statesA.extremePoints ℝ) := by
  rw [localA_pure]
  convert (disks_extreme_connected.prod qubit_pure_connected).image
    (fun p : K × B => p.1 ⊗ₜ[ℝ] p.2) tensor_continuous.continuousOn using 1
  ext z
  constructor
  · rintro ⟨k,hk,D,hD,rfl⟩
    exact ⟨(k,D),⟨hk,hD⟩,rfl⟩
  · rintro ⟨⟨k,D⟩,⟨hk,hD⟩,rfl⟩
    exact ⟨k,hk,D,hD,rfl⟩

theorem statesA_compact : IsCompact statesA := compact_minStates disks_compact density_compact
theorem statesAB_compact : IsCompact statesAB := compact_minStates disks_compact density_compact

def timeK : K →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℂ × ℂ)
def mass (ι : Type*) [Fintype ι] : K ⊗[ℝ] Herm ι →ₗ[ℝ] ℝ := tensorEffect timeK (traceForm ι)

theorem mass_one {ι : Type*} [Fintype ι] {w : K ⊗[ℝ] Herm ι}
    (h : w ∈ minStates disks (density ι)) : mass ι w = 1 := by
  apply (convexHull_min (t := mass ι ⁻¹' {1}) _ ((convex_singleton (1 : ℝ)).linear_preimage _)) h
  rintro _ ⟨k,hk,D,hD,rfl⟩
  change tensorEffect timeK (traceForm ι) _ = 1
  rw [tensorEffect_apply]
  change k.1 * D.val.trace.re = 1
  rw [hk.1,hD.2]; norm_num

theorem local_irreducible : ¬ BaseSplits statesA ∧ ¬ BaseSplits statesB := by
  constructor
  · apply irreducible_of_connected_extreme (S := statesA) statesA_compact
      (show Convex ℝ statesA from convex_convexHull ℝ _) _ localA_pure_connected.isPreconnected
    intro h
    have t : mass Bit (0 : A) = 1 := @mass_one Bit _ 0 h
    simpa using t
  · apply irreducible_of_connected_extreme (S := statesB) (density_compact (ι := Bit)) (density_convex (ι := Bit)) _
      qubit_pure_connected.isPreconnected
    intro h
    have t : (0 : Mat Bit).trace = 1 := h.2
    simpa using t

end F12
end
end

/- F12.Systems -/
section
noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Matrix.Norms.L2Operator

theorem density_spans {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (density ι) = ⊤ := by
  rw [eq_top_iff]
  intro D _
  let h : D.val.IsHermitian := D.2
  rw [← spectral_sum D h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (conjugate_density _ (basisState_mem i)))

theorem disks_span : Submodule.span ℝ disks = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨t,z,w⟩ _
  let c := max ‖z‖ ‖w‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let o : K := (1,0,0)
  let k : K := (1,c⁻¹ • z,c⁻¹ • w)
  have ho : o ∈ disks := by simp [o,disks]
  have hk : k ∈ disks := by
    refine ⟨rfl,?_,?_⟩
    · change ‖c⁻¹ • z‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_iff₀ hc]
      dsimp [c]; linarith [le_max_left ‖z‖ ‖w‖]
    · change ‖c⁻¹ • w‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_iff₀ hc]
      dsimp [c]; linarith [le_max_right ‖z‖ ‖w‖]
  have eq : (t,z,w) = c • k + (t-c) • o := by
    simp [k,o,smul_smul,hc.ne']
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hk))
    (Submodule.smul_mem _ _ (Submodule.subset_span ho))

theorem min_spans {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {S : Set V} {T : Set W} (hS : Submodule.span ℝ S = ⊤) (hT : Submodule.span ℝ T = ⊤) :
    Submodule.span ℝ (minStates S T) = ⊤ := by
  let m := TensorProduct.mk ℝ V W
  have eq : Submodule.span ℝ (image2 (fun x y => m x y) S T) = ⊤ := by
    rw [← Submodule.map₂_span_span,hS,hT]
    exact TensorProduct.map₂_mk_top_top_eq_top ..
  apply top_unique
  rw [← eq]
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact product_mem hx hy

/-- Normalized base and homogeneous cone requirements used in the paper. -/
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

theorem proper_of_base {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (u : Module.Dual ℝ V) (hn : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    (hs : Submodule.span ℝ S = ⊤) (hu : ∀ x ∈ S, u x = 1) : ProperSystem S u := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨⟨x,hx⟩,hc,hv,radial_closed hc u hu,⟨0,le_rfl,x,hx,(zero_smul ℝ x).symm⟩,
    fun _ hy _ hz => radial_add hv hy hz,?_,?_,?_,fun _ => radial_strict_positive u hu,radial_base u hu⟩
  · rintro r hr _ ⟨s,hs,v,hv,rfl⟩
    exact ⟨r*s,mul_nonneg hr hs,v,hv,smul_smul ..⟩
  · intro v h1 h2
    by_contra h
    have p := radial_strict_positive u hu h1 h
    have q := radial_strict_positive u hu h2 (neg_ne_zero.mpr h)
    rw [map_neg] at q
    linarith
  · exact top_unique (hs ▸ Submodule.span_mono (R := ℝ) (subset_radial (S := S)))

theorem systems_proper : ProperSystem statesA (mass Bit) ∧ ProperSystem statesB (traceForm Bit) ∧
    ProperSystem statesAB (mass PairBit) := by
  have common (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) :
      ProperSystem (minStates disks (density ι)) (mass ι) :=
    proper_of_base _ ⟨_,product_mem (corner_mem false false) (basisState_mem i)⟩
      (compact_minStates disks_compact (by letI : Nonempty ι := ⟨i⟩; exact density_compact))
      (convex_convexHull _ _) (min_spans disks_span density_spans) (fun _ => mass_one)
  refine ⟨common Bit 0,proper_of_base _ ⟨_,basisState_mem 0⟩ (density_compact (ι := Bit))
    (density_convex (ι := Bit)) density_spans ?_,common PairBit (0,0)⟩
  intro D h
  change D.val.trace.re = 1
  rw [h.2]; rfl

theorem cones_irreducible : ¬ ConeSplits (radial statesA) ∧ ¬ ConeSplits (radial statesB) := by
  constructor
  · intro h
    exact local_irreducible.1 (cone_split_implies_base_split (mass Bit) (fun _ => mass_one)
      systems_proper.1.convex h)
  · intro h
    apply local_irreducible.2 (cone_split_implies_base_split (traceForm Bit) _ systems_proper.2.1.convex h)
    intro D hD
    change D.val.trace.re = 1
    rw [hD.2]; rfl

end F12
end
end

/- F12.Symmetries -/
section
noncomputable section
namespace F12
open Matrix Set
open scoped TensorProduct Kronecker Matrix.Norms.L2Operator

abbrev Rot := Circle × Circle
abbrev GA := Rot × UGroup Bit
abbrev GB := UGroup Bit
abbrev GAB := Rot × UGroup PairBit

def rotate (r : Rot) : K ≃ₗ[ℝ] K where
  toFun k := (k.1,(r.1 : ℂ)*k.2.1,(r.2 : ℂ)*k.2.2)
  invFun k := (k.1,((r.1 : ℂ)⁻¹)*k.2.1,((r.2 : ℂ)⁻¹)*k.2.2)
  left_inv k := by simp [← mul_assoc]
  right_inv k := by simp [← mul_assoc]
  map_add' x y := by simp [mul_add]
  map_smul' a x := by simp [Complex.real_smul, mul_left_comm]

theorem rotate_valid (r : Rot) {k : K} (h : k ∈ disks) : rotate r k ∈ disks :=
  ⟨h.1, by simpa [rotate, norm_mul] using h.2.1, by simpa [rotate, norm_mul] using h.2.2⟩

def act (ι : Type*) [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι) :=
  TensorProduct.congr (rotate r) (unitaryAction u)

theorem act_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι)
    (k : K) (D : Herm ι) : act ι r u (k ⊗ₜ[ℝ] D) = rotate r k ⊗ₜ[ℝ] conjugate u D := rfl

theorem act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : K ⊗[ℝ] Herm ι) :
    act ι 1 1 w = w := by
  induction w using TensorProduct.inductionOn with
  | tmul k D => rw [act_tmul, conjugate_one]; simp [rotate]
  | add x y hx hy => simp [hx,hy]

theorem act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (r s : Rot) (u v : UGroup ι)
    (w : K ⊗[ℝ] Herm ι) : act ι (r*s) (u*v) w = act ι r u (act ι s v w) := by
  induction w using TensorProduct.inductionOn with
  | tmul k D => simp only [act_tmul,conjugate_mul]; simp [rotate,mul_assoc]
  | add x y hx hy => simp [hx,hy]

theorem act_preserves {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι) :
    act ι r u '' minStates disks (density ι) = minStates disks (density ι) := by
  have forward (s : Rot) (v : UGroup ι) :
      MapsTo (act ι s v) (minStates disks (density ι)) (minStates disks (density ι)) := by
    apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (act ι s v).toLinearMap)
    rintro _ ⟨k,hk,D,hD,rfl⟩
    exact product_mem (rotate_valid s hk) (conjugate_density v hD)
  refine Subset.antisymm (image_subset_iff.mpr (forward ..)) ?_
  intro w hw
  exact ⟨_, forward r⁻¹ u⁻¹ hw, by rw [← act_mul]; simp [act_one]⟩

def actionA (g : GA) := act Bit g.1 g.2
def actionB (g : GB) := unitaryAction g
def actionAB (g : GAB) := act PairBit g.1 g.2

theorem groups_compact_connected : (CompactSpace GA ∧ PathConnectedSpace GA) ∧
    (CompactSpace GB ∧ PathConnectedSpace GB) := by
  letI := unitary_compact (ι := Bit)
  letI := unitary_connected (ι := Bit)
  exact ⟨⟨inferInstance,inferInstance⟩,⟨inferInstance,inferInstance⟩⟩

theorem qubit_transitive {D E : B} (hD : D ∈ statesB.extremePoints ℝ)
    (hE : E ∈ statesB.extremePoints ℝ) : ∃ u : GB, actionB u D = E := by
  rw [qubit_pure] at hD hE
  obtain ⟨u,rfl⟩ := hD
  obtain ⟨v,rfl⟩ := hE
  refine ⟨v*u⁻¹,?_⟩
  change conjugate (v*u⁻¹) (conjugate u _) = conjugate v _
  rw [← conjugate_mul, inv_mul_cancel_right]

theorem disks_transitive {k l : K} (hk : k ∈ disks.extremePoints ℝ)
    (hl : l ∈ disks.extremePoints ℝ) : ∃ r : Rot, rotate r k = l := by
  rw [disks_extreme] at hk hl
  let a : Circle := ⟨k.2.1,hk.2.1⟩
  let b : Circle := ⟨k.2.2,hk.2.2⟩
  let c : Circle := ⟨l.2.1,hl.2.1⟩
  let d : Circle := ⟨l.2.2,hl.2.2⟩
  refine ⟨(c*a⁻¹,d*b⁻¹),Prod.ext (hk.1.trans hl.1.symm) (Prod.ext ?_ ?_)⟩
  · exact congrArg ((↑) : Circle → ℂ) (inv_mul_cancel_right c a)
  · exact congrArg ((↑) : Circle → ℂ) (inv_mul_cancel_right d b)

theorem localA_transitive {x y : A} (hx : x ∈ statesA.extremePoints ℝ)
    (hy : y ∈ statesA.extremePoints ℝ) : ∃ g : GA, actionA g x = y := by
  rw [localA_pure] at hx hy
  obtain ⟨k,hk,D,hD,rfl⟩ := hx
  obtain ⟨l,hl,E,hE,rfl⟩ := hy
  obtain ⟨r,hr⟩ := disks_transitive hk hl
  obtain ⟨u,hu⟩ := qubit_transitive hD hE
  exact ⟨(r,u),congrArg₂ (TensorProduct.tmul ℝ) hr hu⟩

def tensorUnitary (u v : GB) : UGroup PairBit :=
  ⟨u.val ⊗ₖ v.val, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show u.val * u.valᴴ = 1 from Unitary.coe_mul_star_self u,
      show v.val * v.valᴴ = 1 from Unitary.coe_mul_star_self v]
    simp⟩

theorem local_extension (g : GA) (h : GB) : ∃ t : GAB,
    ∀ a b, actionAB t (joint a b) = joint (actionA g a) (actionB h b) := by
  refine ⟨(g.1,tensorUnitary g.2 h),?_⟩
  intro a b
  induction a using TensorProduct.inductionOn with
  | tmul k D =>
    simp only [actionAB,actionA,joint_product,act_tmul]
    congr 1
    apply Subtype.ext
    change (g.2.val ⊗ₖ h.val) * (D.val ⊗ₖ b.val) * (g.2.val ⊗ₖ h.val)ᴴ =
      (g.2.val * D.val * g.2.valᴴ) ⊗ₖ (h.val * b.val * h.valᴴ)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  | add x y hx hy =>
    simp only [joint,map_add] at hx hy ⊢
    rw [hx,hy]

end F12
end
end

/- F12.TraceDual -/
section
noncomputable section
namespace F12
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairing : Herm ι →ₗ[ℝ] Herm ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (x.val * y.val).trace.re)
    (by intros; simp [add_mul])
    (by intros; simp [smul_mul_assoc, Complex.real_smul])
    (by intros; simp [mul_add])
    (by intros; simp [mul_smul_comm, Complex.real_smul])

theorem pairing_real (x y : Herm ι) : ((pairing x y : ℝ) : ℂ) = (x.val*y.val).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (x.val*y.val).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    show y.valᴴ = y.val from y.2, show x.valᴴ = x.val from x.2, Matrix.trace_mul_comm]

theorem pairing_injective : Function.Injective (pairing (ι := ι)) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have z : pairing x = 0 := hx
  have t := pairing_real x x
  rw [z] at t
  have sq : (x.valᴴ * x.val).trace = 0 := by
    rw [show x.valᴴ = x.val from x.2]; simpa using t.symm
  exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp sq)

def traceDual : Herm ι ≃ₗ[ℝ] Module.Dual ℝ (Herm ι) :=
  LinearEquiv.ofBijective pairing ⟨pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pairing (ι := ι))
      (Subspace.dual_finrank_eq (K := ℝ) (V := Herm ι)).symm).mp
      pairing_injective⟩

theorem trace_real (x : Herm ι) : ((traceForm ι x : ℝ) : ℂ) = x.val.trace := by
  change (↑x.val.trace.re : ℂ) = x.val.trace
  apply Complex.conj_eq_iff_re.mp
  change star x.val.trace = x.val.trace
  rw [← Matrix.trace_conjTranspose, show x.valᴴ = x.val from x.2]

/-- A nonnegative functional on density operators is nonnegative on the PSD cone. -/
theorem positive_unnormalized (e : Herm ι →ₗ[ℝ] ℝ) (he : ∀ D ∈ density ι, 0 ≤ e D)
    {x : Herm ι} (hx : x.val.PosSemidef) : 0 ≤ e x := by
  by_cases h : x.val = 0
  · have : x = 0 := Subtype.ext h
    simp [this]
  have hn : 0 < traceForm ι x := by
    apply lt_of_le_of_ne (Complex.nonneg_iff.mp hx.trace_nonneg).1
    intro z
    apply h
    apply hx.trace_eq_zero_iff.mp
    rw [← trace_real x]
    change (↑x.val.trace.re : ℂ) = 0
    rw [← z]; rfl
  let r := traceForm ι x
  have normed : r⁻¹ • x ∈ density ι := by
    refine ⟨hx.smul (inv_nonneg.mpr hn.le), ?_⟩
    change (r⁻¹ • x.val).trace = 1
    rw [Matrix.trace_smul, ← trace_real x, Complex.real_smul]
    change (↑r⁻¹ : ℂ) * ↑r = 1
    exact_mod_cast inv_mul_cancel₀ hn.ne'
  have hpos := he _ normed
  rw [map_smul, smul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hn)

theorem psd_of_positive_pairing {X : Herm ι}
    (h : ∀ x : Herm ι, x.val.PosSemidef → 0 ≤ pairing X x) : X.val.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (show X.val.IsHermitian from X.2)
  intro v
  let p := Matrix.posSemidef_vecMulVec_self_star v
  let D : Herm ι := ⟨_,p.isHermitian⟩
  have ht := pairing_real X D
  change ((pairing X D : ℝ) : ℂ) = (X.val * vecMulVec v (star v)).trace at ht
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at ht
  rw [← ht]
  exact_mod_cast h D p

def identityHerm : Herm ι := ⟨1, star_one _⟩

theorem pairing_id (D : Herm ι) : pairing identityHerm D = traceForm ι D := by
  change ((1 : Mat ι)*D.val).trace.re = D.val.trace.re
  rw [one_mul]

theorem quantum_effect_representation (e : Herm ι →ₗ[ℝ] ℝ)
    (h : ∀ D ∈ density ι, e D ∈ Set.Icc 0 1) :
    ∃ X : Herm ι, X.val.PosSemidef ∧ (1-X.val).PosSemidef ∧ pairing X = e := by
  let X := (traceDual (ι := ι)).symm e
  have eq : pairing X = e := traceDual.apply_symm_apply _
  refine ⟨X, psd_of_positive_pairing (fun D hD => ?_), ?_, eq⟩
  · rw [eq]
    exact positive_unnormalized e (fun D hD => (h D hD).1) hD
  · change (identityHerm - X : Herm ι).val.PosSemidef
    apply psd_of_positive_pairing
    intro D hD
    have h' := positive_unnormalized (traceForm ι - e) (fun y hy => by
      change 0 ≤ y.val.trace.re - e y
      rw [hy.2]; exact sub_nonneg.mpr (h y hy).2) hD
    rw [map_sub, LinearMap.sub_apply, pairing_id, eq]
    exact h'

theorem pairing_positive {X D : Herm ι} (hx : X.val.PosSemidef) (hd : D.val.PosSemidef) :
    0 ≤ pairing X D := by
  obtain ⟨a,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  change 0 ≤ (X.val * D.val).trace.re
  rw [he]
  have tr : (star a * a * D.val).trace = (a * D.val * aᴴ).trace := by
    rw [Matrix.trace_mul_cycle]
    rw [Matrix.trace_mul_cycle]
    rfl
  rw [tr]
  exact (Complex.nonneg_iff.mp (hd.mul_mul_conjTranspose_same a).trace_nonneg).1

end F12
end
end

/- F12.Tomography -/
section
noncomputable section
namespace F12
open Matrix Set
open scoped TensorProduct Kronecker ComplexOrder

theorem herm_dimension {ι : Type*} [Fintype ι] :
    Module.finrank ℝ (Herm ι) = Fintype.card ι * Fintype.card ι := by
  let hI : Complex.I ∈ skewAdjoint ℂ := Complex.conj_I
  let e : Herm ι ≃ₗ[ℝ] skewAdjoint (Mat ι) :=
    { toFun := fun x => ⟨Complex.I • x.val, IsSelfAdjoint.smul_mem_skewAdjoint hI x.2⟩
      invFun := fun y => ⟨(-Complex.I) • y.val, isSelfAdjoint_smul_of_mem_skewAdjoint
        ((skewAdjoint ℂ).neg_mem hI) y.2⟩
      left_inv := fun x => Subtype.ext (by simp [smul_smul, Complex.I_mul_I])
      right_inv := fun x => Subtype.ext (by simp [smul_smul, Complex.I_mul_I])
      map_add' := fun x y => Subtype.ext (smul_add _ _ _)
      map_smul' := fun r x => Subtype.ext (smul_comm _ _ _) }
  have h := (StarModule.decomposeProdAdjoint ℝ (Mat ι)).finrank_eq
  letI : Module.Finite ℝ (selfAdjoint (Mat ι)) := inferInstanceAs (Module.Finite ℝ (Herm ι))
  letI : Module.Finite ℝ (skewAdjoint (Mat ι)) :=
    inferInstanceAs (Module.Finite ℝ (skewAdjoint.submodule ℝ (Mat ι)))
  rw [Module.finrank_prod, ← e.finrank_eq, Module.finrank_matrix, Complex.finrank_real_complex] at h
  change _ = Module.finrank ℝ (Herm ι) + Module.finrank ℝ (Herm ι) at h
  omega

theorem dimensions : Module.finrank ℝ A = 20 ∧ Module.finrank ℝ B = 4 ∧
    Module.finrank ℝ AB = 80 := by
  simp [A,B,AB,K,Bit,PairBit,Module.finrank_tensorProduct, Module.finrank_prod, herm_dimension]

def kronLift : (B ⊗[ℝ] B) →ₗ[ℝ] Herm PairBit := TensorProduct.lift kronMap

theorem pairing_kron (X Y D E : B) :
    pairing (kron X Y) (kron D E) = pairing X D * pairing Y E := by
  change ((X.val ⊗ₖ Y.val * (D.val ⊗ₖ E.val)).trace).re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, ← pairing_real X D, ← pairing_real Y E]
  simp

theorem born_kron_lift (X Y : B) (z : B ⊗[ℝ] B) :
    pairing (kron X Y) (kronLift z) =
    (TensorProduct.dualDistribEquiv ℝ B B (pairing X ⊗ₜ[ℝ] pairing Y)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul D E =>
    change pairing (kron X Y) (kron D E) = pairing Y E * pairing X D
    rw [pairing_kron, mul_comm]
  | add _ _ ha hb => simp only [map_add, ha, hb]

theorem kronLift_injective : Function.Injective kronLift := by
  intro x y hxy
  apply sub_eq_zero.mp
  let z := x-y
  have hz : kronLift z = 0 := by simp [z,hxy]
  change z = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  obtain ⟨w,rfl⟩ := (TensorProduct.dualDistribEquiv ℝ B B).surjective φ
  induction w using TensorProduct.inductionOn with
  | tmul f g =>
    obtain ⟨X,rfl⟩ := (traceDual (ι := Bit)).surjective f
    obtain ⟨Y,rfl⟩ := (traceDual (ι := Bit)).surjective g
    change TensorProduct.dualDistribEquiv ℝ B B (pairing X ⊗ₜ[ℝ] pairing Y) z = _
    rw [← born_kron_lift, show kronLift z = 0 from hz, map_zero]
  | add _ _ ha hb => simp [ha,hb]

private theorem equal_dim : Module.finrank ℝ (B ⊗[ℝ] B) = Module.finrank ℝ (Herm PairBit) := by
  rw [Module.finrank_tensorProduct, dimensions.2.1, herm_dimension]
  decide

def kronEquiv : (B ⊗[ℝ] B) ≃ₗ[ℝ] Herm PairBit :=
  LinearMap.linearEquivOfInjective (K := ℝ) (V := B ⊗[ℝ] B) (V₂ := ↥(Herm PairBit))
    kronLift kronLift_injective equal_dim

@[simp] theorem kronEquiv_tmul (a b : B) : kronEquiv (a ⊗ₜ[ℝ] b) = kron a b := rfl

def jointEquiv : (A ⊗[ℝ] B) ≃ₗ[ℝ] AB :=
  (TensorProduct.assoc ℝ K B B).trans (kronEquiv.lTensor K)

theorem jointEquiv_tmul (a : A) (b : B) : jointEquiv (a ⊗ₜ[ℝ] b) = joint a b := by
  induction a using TensorProduct.inductionOn with
  | tmul k x =>
    rw [joint_product]
    rfl
  | add x y hx hy =>
    rw [TensorProduct.add_tmul, map_add, hx, hy]
    exact ((kronMap.flip b).lTensor K).map_add x y |>.symm

def productEffect (e : A →ₗ[ℝ] ℝ) (f : B →ₗ[ℝ] ℝ) : AB →ₗ[ℝ] ℝ :=
  (tensorEffect e f).comp jointEquiv.symm.toLinearMap

theorem productEffect_joint (e : A →ₗ[ℝ] ℝ) (f : B →ₗ[ℝ] ℝ) (a : A) (b : B) :
    productEffect e f (joint a b) = e a * f b := by
  rw [← jointEquiv_tmul]
  simp [productEffect]

end F12
end
end

/- F12.Entanglement -/
section
noncomputable section
namespace F12
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker TensorProduct

def plus : Herm Bit :=
  ⟨Matrix.of fun _ _ => (1/2 : ℂ), by
    change (Matrix.of fun (_ _ : Bit) => (1/2 : ℂ))ᴴ = _
    ext i j
    simp⟩

theorem plus_mem : plus ∈ density Bit := by
  constructor
  · have idemp : plus.valᴴ * plus.val = plus.val := by
      ext i j
      norm_num [plus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    rw [← idemp]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · norm_num [plus, Matrix.trace, Fin.sum_univ_two]

def disk0 : K := corner false false
def inputA : A := disk0 ⊗ₜ[ℝ] plus
def inputB : B := basisState 0
def output : AB := gate (joint inputA inputB)

theorem inputA_mem : inputA ∈ statesA := product_mem (corner_mem ..) plus_mem
theorem inputB_mem : inputB ∈ statesB := basisState_mem _
theorem output_mem : output ∈ statesAB :=
  (Set.image_subset_iff.mp gate_reversible.le) (joint_mem inputA_mem inputB_mem)

theorem output_eq : output = disk0 ⊗ₜ[ℝ] cnotHerm (kron plus inputB) := by
  simp [output, inputA, gate, cnotEquiv, LinearEquiv.ofInvolutive]

def pt : Mat PairBit →ₗ[ℝ] Mat PairBit where
  toFun D := Matrix.of fun i j => D (i.1,j.2) (j.1,i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pt_kron (x y : Herm Bit) : pt (kron x y).val = x.val ⊗ₖ y.valᵀ := rfl

theorem psd_convex {ι : Type*} : Convex ℝ {M : Mat ι | M.PosSemidef} := by
  intro x hx y hy a b ha hb _
  exact (Matrix.PosSemidef.smul hx ha).add (Matrix.PosSemidef.smul hy hb)

theorem discard_positive {a : A} (ha : a ∈ statesA) : ((discardK Bit a).val).PosSemidef := by
  let f := (Herm Bit).subtype.comp (discardK Bit)
  apply (convexHull_min (t := f ⁻¹' {D | D.PosSemidef}) _ (psd_convex.linear_preimage f)) ha
  rintro _ ⟨k, hk, D, hD, rfl⟩
  change ((discardK Bit (k ⊗ₜ[ℝ] D)).val).PosSemidef
  rw [discard_tmul, hk.1, one_smul]
  exact hD.1

def separable : Set AB := convexHull ℝ {w | ∃ a ∈ statesA, ∃ b ∈ statesB, w = joint a b}

theorem separable_ppt {w : AB} (hw : w ∈ separable) :
    (pt (discardK PairBit w).val).PosSemidef := by
  let f := pt.comp ((Herm PairBit).subtype.comp (discardK PairBit))
  apply (convexHull_min (t := f ⁻¹' {D | D.PosSemidef}) _ (psd_convex.linear_preimage f)) hw
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change (pt (discardK PairBit (joint a b)).val).PosSemidef
  rw [discard_joint, pt_kron]
  exact (discard_positive ha).kronecker hb.1.transpose

theorem discard_output : discardK PairBit output = cnotHerm (kron plus inputB) := by
  rw [output_eq, discard_tmul]
  exact one_smul _ _

/-- The Bell density, including the off-diagonal coherences. -/
theorem bell_entry (i j : PairBit) :
    (discardK PairBit output).val i j =
      if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0 := by
  rw [discard_output]
  change (1/2 : ℂ) * (Matrix.diagonal (Pi.single (0 : Bit) (1 : ℂ)))
    (i.2+i.1) (j.2+j.1) = _
  rcases i with ⟨i,i'⟩
  rcases j with ⟨j,j'⟩
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    norm_num [Matrix.diagonal_apply, Pi.single_apply]

theorem output_entangled : output ∉ separable := by
  intro hs
  let v : PairBit → ℂ := fun i => if i = (0,1) then 1 else if i = (1,0) then -1 else 0
  have h := (separable_ppt hs).re_dotProduct_nonneg v
  change 0 ≤ Complex.re (∑ i, star (v i) * ∑ j, (discardK PairBit output).val
    (i.1,j.2) (j.1,i.2) * v j) at h
  simp_rw [bell_entry] at h
  norm_num [v, Fintype.sum_prod_type, Fin.sum_univ_two] at h

/-- Excludes products of arbitrary local linear maps, including nonpositive maps. -/
theorem gate_not_product : ¬ ∃ (f : A →ₗ[ℝ] A) (g : B →ₗ[ℝ] B),
    ∀ a b, gate (joint a b) = joint (f a) (g b) := by
  rintro ⟨f,g,h⟩
  have eq : output = joint (f inputA) (g inputB) := h _ _
  have ent (i j : Bit) := bell_entry (i,j) (i,j)
  rw [eq, discard_joint] at ent
  let X := (discardK Bit (f inputA)).val
  let Y := (g inputB).val
  change ∀ i j : Bit, X i i * Y j j = if i = j ∧ i = j then 1/2 else 0 at ent
  have a := ent 0 0
  have b := ent 0 1
  have d := ent 1 1
  norm_num at a b d
  rcases b with z | z
  · rw [z, zero_mul] at a
    norm_num at a
  · rw [z, mul_zero] at d
    norm_num at d

end F12
end
end

/- F12.Effects -/
section
noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Kronecker ComplexOrder Matrix.Norms.L2Operator

def Effects {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Set (Module.Dual ℝ V) :=
  {e | ∀ x ∈ S, e x ∈ Icc 0 1}

theorem kron_effect {X Y : B} (hx : (1-X.val).PosSemidef) (hy : Y.val.PosSemidef)
    (hy' : (1-Y.val).PosSemidef) : (1-(kron X Y).val).PosSemidef := by
  have eq : identityHerm - kron X Y =
      kron (identityHerm-X) Y + kron identityHerm (identityHerm-Y) := by
    change identityHerm - kronMap X Y = kronMap (identityHerm-X) Y + kronMap identityHerm (identityHerm-Y)
    have h : kronMap identityHerm identityHerm = (identityHerm : Herm PairBit) :=
      Subtype.ext (Matrix.one_kronecker_one ..)
    rw [map_sub, LinearMap.sub_apply, map_sub, h]
    abel
  change (identityHerm - kron X Y : Herm PairBit).val.PosSemidef
  rw [eq]
  exact (hx.kronecker hy).add ((Matrix.PosSemidef.one : (1 : Mat Bit).PosSemidef).kronecker hy')

theorem productEffect_born {k : K} {e : Module.Dual ℝ A} {f : Module.Dual ℝ B}
    {X Y : B} (hx : pairing X = e.comp (TensorProduct.mk ℝ K B k)) (hy : pairing Y = f)
    (D : Herm PairBit) : productEffect e f (k ⊗ₜ[ℝ] D) = pairing (kron X Y) D := by
  obtain ⟨z,rfl⟩ := kronEquiv.surjective D
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change productEffect e f (k ⊗ₜ[ℝ] kron a b) = _
    rw [← joint_product, productEffect_joint, kronEquiv_tmul, pairing_kron, hx, hy]
    rfl
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]

theorem all_product_effects {e : Module.Dual ℝ A} {f : Module.Dual ℝ B}
    (he : e ∈ Effects statesA) (hf : f ∈ Effects statesB) : productEffect e f ∈ Effects statesAB := by
  obtain ⟨Y,hy,hy',hfy⟩ := quantum_effect_representation f hf
  apply convexHull_min _ ((convex_Icc 0 1).linear_preimage (productEffect e f))
  rintro _ ⟨k,hk,D,hD,rfl⟩
  let slice := e.comp (TensorProduct.mk ℝ K B k)
  obtain ⟨X,hx,hx',hfx⟩ := quantum_effect_representation slice
    (fun x h => he _ (product_mem hk h))
  change productEffect e f (k ⊗ₜ[ℝ] D) ∈ Icc 0 1
  rw [productEffect_born hfx hfy]
  refine ⟨pairing_positive (hx.kronecker hy) hD.1, ?_⟩
  have h := pairing_positive (X := identityHerm - kron X Y) (D := D) (kron_effect hx' hy hy') hD.1
  rw [map_sub,LinearMap.sub_apply,pairing_id] at h
  have m : traceForm PairBit D = 1 := by change D.val.trace.re = 1; rw [hD.2]; rfl
  linarith

theorem effects_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hc : IsCompact S) (hne : S.Nonempty) (u : Module.Dual ℝ V)
    (hu : ∀ x ∈ S, u x = 1) : Submodule.span ℝ (Effects S) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne f.continuous_of_finiteDimensional.abs.continuousOn
  let c := |f z| + 1
  have hc' : 0 < c := by dsimp [c]; positivity
  let g := (2*c)⁻¹ • (f + c • u)
  have hg : g ∈ Effects S := by
    intro x hx
    have bound : |f x| ≤ |f z| := hm hx
    have h := abs_le.mp bound
    change (2*c)⁻¹ * (f x + c * u x) ∈ Icc 0 1
    rw [hu x hx, mul_one, ← div_eq_inv_mul]
    constructor
    · apply div_nonneg _ (by positivity)
      dsimp [c]; linarith [h.1]
    · apply (div_le_iff₀ (by positivity)).mpr
      dsimp [c]; linarith [h.2]
  have h1 : u ∈ Effects S := fun x hx => by rw [hu x hx]; exact ⟨zero_le_one, le_rfl⟩
  have eq : f = (2*c) • g - c • u := by
    dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hg))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

theorem product_effects_span :
    Submodule.span ℝ (image2 productEffect (Effects statesA) (Effects statesB)) = ⊤ := by
  have a := effects_span statesA_compact ⟨inputA, inputA_mem⟩ (mass Bit) (fun _ => mass_one)
  have b := effects_span (density_compact (ι := Bit)) ⟨basisState 0,basisState_mem _⟩ (traceForm Bit)
    (fun D h => by change D.val.trace.re = 1; rw [h.2]; rfl)
  let tm := TensorProduct.mk ℝ (Module.Dual ℝ A) (Module.Dual ℝ B)
  let L := (TensorProduct.dualDistribEquiv ℝ A B).trans jointEquiv.symm.dualMap
  have spanT : Submodule.span ℝ (image2 (fun e f => tm e f) (Effects statesA) (Effects statesB)) = ⊤ := by
    rw [← Submodule.map₂_span_span, a, show Submodule.span ℝ (Effects statesB) = ⊤ from b]
    exact TensorProduct.map₂_mk_top_top_eq_top ..
  have ev (e : Module.Dual ℝ A) (f : Module.Dual ℝ B) :
      L (tm e f) = productEffect e f := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := jointEquiv.surjective w
    change (TensorProduct.dualDistribEquiv ℝ A B (e ⊗ₜ[ℝ] f)) (jointEquiv.symm (jointEquiv v)) =
      tensorEffect e f (jointEquiv.symm (jointEquiv v))
    rw [jointEquiv.symm_apply_apply]
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp [ha,hb]
  have img : L '' (image2 (fun e f => tm e f) (Effects statesA) (Effects statesB)) =
      image2 productEffect (Effects statesA) (Effects statesB) := by
    ext v
    constructor
    · rintro ⟨_,⟨e,he,f,hf,rfl⟩,rfl⟩
      exact ⟨e,he,f,hf,(ev e f).symm⟩
    · rintro ⟨e,he,f,hf,rfl⟩
      exact ⟨_,⟨e,he,f,hf,rfl⟩,ev e f⟩
  rw [← img]
  change Submodule.span ℝ (L.toLinearMap '' _) = ⊤
  rw [← Submodule.map_span, spanT, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr L.surjective

end F12
end
end

/- PC289.Coordinates -/
section
noncomputable section
namespace PC289Proof
open PC000289 Matrix Set
open scoped TensorProduct Kronecker Matrix.Norms.L2Operator

abbrev Coord := Fin (3 + 1)
def qubitBasis : Module.Basis Coord ℝ F12.B :=
  Module.finBasisOfFinrankEq ℝ F12.B F12.dimensions.2.1
def localChart := qubitBasis.equivFun.symm
def tensorBasis := qubitBasis.tensorProduct qubitBasis
def jointChart := tensorBasis.equivFun.symm.trans F12.kronEquiv

theorem chart_product (x y : Vec Coord) :
    jointChart (productState x y) = F12.kron (localChart x) (localChart y) := by
  rw [← F12.kronEquiv_tmul]
  apply congrArg F12.kronEquiv
  apply tensorBasis.equivFun.injective
  funext ⟨i,j⟩
  change tensorBasis.equivFun (tensorBasis.equivFun.symm (productState x y)) (i,j) = _
  rw [LinearEquiv.apply_symm_apply]
  change x i * y j = (qubitBasis.tensorProduct qubitBasis).repr
    (localChart x ⊗ₜ[ℝ] localChart y) (i,j)
  rw [Module.Basis.tensorProduct_repr_tmul_apply]
  change x i * y j = qubitBasis.equivFun (qubitBasis.equivFun.symm y) j *
    qubitBasis.equivFun (qubitBasis.equivFun.symm x) i
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_comm]

theorem base_affineSpan {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V}
    (u : V →ₗ[ℝ] ℝ) (hne : S.Nonempty) (hspan : Submodule.span ℝ S = ⊤)
    (hu : ∀ x ∈ S, u x = 1) :
    (affineSpan ℝ S : Set V) = {x | u x = 1} := by
  obtain ⟨p,hp⟩ := hne
  let L := affineSpan ℝ S
  have hpL : p ∈ L := mem_affineSpan ℝ hp
  ext x
  constructor
  · intro hx
    let H : AffineSubspace ℝ V := (affineSpan ℝ ({1} : Set ℝ)).comap u.toAffineMap
    have incl : L ≤ H := affineSpan_le.mpr fun s hs =>
      mem_affineSpan ℝ (Set.mem_singleton_iff.mpr (hu s hs))
    exact (AffineSubspace.mem_affineSpan_singleton _ _).mp (incl hx)
  · intro hx
    change u x = 1 at hx
    let proj := (LinearMap.id : V →ₗ[ℝ] V) - u.smulRight p
    have incl : Submodule.span ℝ S ≤ L.direction.comap proj := by
      apply Submodule.span_le.mpr
      intro s hs
      change s - u s • p ∈ L.direction
      rw [hu s hs, one_smul]
      exact L.vsub_mem_direction (mem_affineSpan ℝ hs) hpL
    rw [hspan] at incl
    have step := incl (show x ∈ (⊤ : Submodule ℝ V) from trivial)
    change x - u x • p ∈ L.direction at step
    rw [hx, one_smul] at step
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hpL x).mp step

def inCoordinates {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (e : Vec ι ≃ₗ[ℝ] F12.Herm τ) (g : F12.Herm τ ≃ₗ[ℝ] F12.Herm τ) : Reversible ι :=
  (e.trans g).trans e.symm

def coordinateUnitaries {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (e : Vec ι ≃ₗ[ℝ] F12.Herm τ) : F12.UGroup τ →* Reversible ι where
  toFun u := inCoordinates e (F12.unitaryAction u)
  map_one' := by ext1 x; change e.symm (F12.conjugate 1 (e x)) = x; simp
  map_mul' u v := by
    ext1 x
    change e.symm (F12.conjugate (u*v) (e x)) =
      e.symm (F12.conjugate u (e (e.symm (F12.conjugate v (e x)))))
    simp [F12.conjugate_mul]

def densitySystem {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (e : Vec ι ≃ₗ[ℝ] F12.Herm τ) (G : Subgroup (Reversible ι))
    (hG : ∀ g ∈ G, (fun x => g x) '' (e ⁻¹' F12.density τ) = e ⁻¹' F12.density τ) :
    StateSpace ι where
  states := e ⁻¹' F12.density τ
  unitEffect := (F12.traceForm τ).comp e.toLinearMap
  nonempty := ⟨_,show e (e.symm (F12.basisState (Classical.arbitrary τ))) ∈ F12.density τ by
    rw [e.apply_symm_apply]; exact F12.basisState_mem _⟩
  compact := by
    rw [← e.image_symm_eq_preimage]
    exact F12.density_compact.image e.symm.toLinearMap.continuous_of_finiteDimensional
  convex := F12.density_convex.linear_preimage e.toLinearMap
  spans := by
    have hp : (e ⁻¹' F12.density τ).Nonempty :=
      ⟨_,show e (e.symm (F12.basisState (Classical.arbitrary τ))) ∈ F12.density τ by
        rw [e.apply_symm_apply]; exact F12.basisState_mem _⟩
    apply base_affineSpan _ hp
    · rw [← e.image_symm_eq_preimage]
      change Submodule.span ℝ (e.symm.toLinearMap '' F12.density τ) = ⊤
      rw [← Submodule.map_span, F12.density_spans,
          Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective]
    · intro x hx
      change (e x).val.trace.re = 1
      rw [hx.2]; rfl
  reversibles := G
  preserves := hG

def qubitSystem : StateSpace Coord :=
  densitySystem localChart (coordinateUnitaries localChart).range (by
    rintro g ⟨u,rfl⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      change localChart (localChart.symm (F12.conjugate u (localChart x))) ∈ F12.density F12.Bit
      rw [localChart.apply_symm_apply]
      exact F12.conjugate_density u hx
    · intro x hx
      refine ⟨localChart.symm (F12.conjugate u⁻¹ (localChart x)), ?_, ?_⟩
      · change localChart (localChart.symm (F12.conjugate u⁻¹ (localChart x))) ∈ F12.density F12.Bit
        rw [localChart.apply_symm_apply]
        exact F12.conjugate_density u⁻¹ hx
      · change localChart.symm (F12.conjugate u (localChart (localChart.symm _))) = x
        rw [localChart.apply_symm_apply, ← F12.conjugate_mul]; simp)

theorem qubit_compact_group : HasCompactReversibles qubitSystem := by
  letI := F12.unitary_compact (ι := F12.Bit)
  let f := fun u : F12.UGroup F12.Bit => matrixOf (coordinateUnitaries localChart u)
  have eq : matrixOf '' (qubitSystem.reversibles : Set _) = Set.range f := by
    ext M
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩; exact ⟨_,⟨u,rfl⟩,rfl⟩
  rw [HasCompactReversibles, eq]
  apply isCompact_range
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply i).comp (localChart.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (F12.conjugate_continuous (localChart (Pi.single j 1))))

theorem qubit_pure_transitive : PureStateTransitive qubitSystem := by
  intro x hx y hy
  have eq : localChart '' qubitSystem.states = F12.statesB :=
    Set.image_preimage_eq _ localChart.surjective
  have lift (z : Vec Coord) (hz : z ∈ qubitSystem.states.extremePoints ℝ) :
      localChart z ∈ F12.statesB.extremePoints ℝ := by
    have h := mem_image_of_mem localChart hz
    rwa [image_extremePoints,eq] at h
  obtain ⟨u,hu⟩ := F12.qubit_transitive (lift x hx) (lift y hy)
  refine ⟨_,⟨u,rfl⟩,?_⟩
  exact localChart.symm_apply_eq.mpr hu

end PC289Proof
end
end

/- PC289.Composite -/
section
noncomputable section
namespace PC289Proof
open PC000289 Set Matrix
open scoped Kronecker TensorProduct Matrix.Norms.L2Operator

def jointGroup : Subgroup (Reversible (Coord × Coord)) where
  carrier := {g | ∀ x, jointChart (g x) ∈ F12.density F12.PairBit ↔
    jointChart x ∈ F12.density F12.PairBit}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by
    have h := (hg (g.symm x)).symm
    simpa using h

def jointSystem : StateSpace (Coord × Coord) := densitySystem jointChart jointGroup (by
  intro g hg
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩; exact (hg x).mpr hx
  · intro x hx
    exact ⟨g.symm x,(jointGroup.inv_mem hg x).mpr hx,g.apply_symm_apply x⟩)

theorem in_joint (g : F12.Herm F12.PairBit ≃ₗ[ℝ] F12.Herm F12.PairBit)
    (hg : ∀ z, g z ∈ F12.density F12.PairBit ↔ z ∈ F12.density F12.PairBit) :
    inCoordinates jointChart g ∈ jointSystem.reversibles := by
  intro x
  change jointChart (jointChart.symm (g (jointChart x))) ∈ _ ↔ _
  rw [jointChart.apply_symm_apply]
  exact hg _

theorem single_product (i j : Coord) :
    productState (Pi.single i 1) (Pi.single j 1) =
      (Pi.single (i,j) 1 : Vec (Coord × Coord)) := by
  funext ⟨k,l⟩
  simp only [productState, Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem effect_coordinates (e f : Vec Coord →ₗ[ℝ] ℝ)
    (L : Vec (Coord × Coord) →ₗ[ℝ] ℝ)
    (h : ∀ x y, L (productState x y) = e x * f y) (z : Vec (Coord × Coord)) :
    L z = productEffect e f z := by
  have expansion := congrArg L ((Pi.basisFun ℝ (Coord × Coord)).sum_repr z)
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul] at expansion
  rw [← expansion]
  unfold productEffect
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [← single_product, h]
  exact mul_comm _ _

theorem trace_kron (x y : F12.B) :
    F12.traceForm _ (F12.kron x y) = F12.traceForm _ x * F12.traceForm _ y := by
  change (x.val ⊗ₖ y.val).trace.re = _
  rw [Matrix.trace_kronecker, ← F12.trace_real x, ← F12.trace_real y]
  simp

theorem productAction_local (u v : F12.GB) :
    let g := coordinateUnitaries localChart u
    let h := coordinateUnitaries localChart v
    let t := coordinateUnitaries jointChart (F12.tensorUnitary u v)
    ∀ z, t z = productAction g h z := by
  dsimp only
  let g := coordinateUnitaries localChart u
  let h := coordinateUnitaries localChart v
  let t := coordinateUnitaries jointChart (F12.tensorUnitary u v)
  have act (x : Vec (Coord × Coord)) : t x =
      jointChart.symm (F12.conjugate (F12.tensorUnitary u v) (jointChart x)) := rfl
  have loc (w : F12.GB) (x : Vec Coord) :
      localChart (coordinateUnitaries localChart w x) = F12.conjugate w (localChart x) :=
    localChart.apply_symm_apply _
  have prod (x y : Vec Coord) : t (productState x y) = productState (g x) (h y) := by
    apply jointChart.injective
    rw [act,jointChart.apply_symm_apply, chart_product, chart_product]
    dsimp only [g,h]
    rw [loc,loc]
    apply Subtype.ext
    change (u.val ⊗ₖ v.val) * ((localChart x).val ⊗ₖ (localChart y).val) * (u.val ⊗ₖ v.val)ᴴ =
      (u.val * (localChart x).val * u.valᴴ) ⊗ₖ (v.val * (localChart y).val * v.valᴴ)
    rw [Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have eq : t.toLinearMap = (matrixOf g ⊗ₖ matrixOf h).mulVecLin := by
    apply (Pi.basisFun ℝ (Coord × Coord)).ext
    rintro ⟨i,j⟩
    simp only [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    change t (Pi.single (i,j) 1) = _
    rw [← single_product,prod]
    rfl
  exact fun z => DFunLike.congr_fun eq z

def qubitComposite : Composite qubitSystem qubitSystem where
  joint := jointSystem
  unit_agrees := by
    apply effect_coordinates
    intro x y
    change F12.traceForm _ (jointChart _) = _
    rw [chart_product,trace_kron]; rfl
  product_states := by
    intro x hx y hy
    change jointChart (productState x y) ∈ F12.density F12.PairBit
    rw [chart_product]
    exact ⟨hx.1.kronecker hy.1, by
      change ((localChart x).val ⊗ₖ (localChart y).val).trace = 1
      rw [Matrix.trace_kronecker,hx.2,hy.2,one_mul]⟩
  product_effects := by
    intro e f he hf z hz
    have represent (a : Vec Coord →ₗ[ℝ] ℝ) (ha : IsLocalEffect qubitSystem a) :=
      F12.quantum_effect_representation (a.comp localChart.symm.toLinearMap)
        (fun x hx => ha (localChart.symm x) (by
          change localChart (localChart.symm x) ∈ F12.density F12.Bit
          rwa [localChart.apply_symm_apply]))
    obtain ⟨X,hX,hX',heq⟩ := represent e he
    obtain ⟨Y,hY,hY',hfq⟩ := represent f hf
    let L := (F12.pairing (F12.kron X Y)).comp jointChart.toLinearMap
    have eq : L z = productEffect e f z := by
      apply effect_coordinates
      intro x y
      change F12.pairing _ (jointChart _) = _
      rw [chart_product,F12.pairing_kron,heq,hfq]
      simp
    rw [← eq]
    refine ⟨F12.pairing_positive (hX.kronecker hY) hz.1,?_⟩
    have hp := F12.pairing_positive (X := F12.identityHerm-F12.kron X Y)
      (D := jointChart z) (F12.kron_effect hX' hY hY') hz.1
    rw [map_sub,LinearMap.sub_apply,F12.pairing_id] at hp
    change (jointChart z).val.trace.re - L z ≥ 0 at hp
    rw [hz.2] at hp
    change L z ≤ 1
    linarith [show (1 : ℂ).re = 1 from rfl]
  product_reversibles := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    refine ⟨coordinateUnitaries jointChart (F12.tensorUnitary u v),?_,productAction_local u v⟩
    apply in_joint
    intro D
    constructor
    · intro h
      have back := F12.conjugate_density (F12.tensorUnitary u v)⁻¹ h
      change F12.conjugate _ (F12.conjugate _ D) ∈ _ at back
      simpa [← F12.conjugate_mul] using back
    · exact F12.conjugate_density _

theorem qubit_correlates : CreatesCorrelations qubitComposite := by
  refine ⟨inCoordinates jointChart F12.cnotEquiv,?_,localChart.symm F12.plus,?_,
    localChart.symm F12.inputB,?_,?_⟩
  · apply in_joint
    intro z
    change F12.cnotHerm z ∈ _ ↔ z ∈ _
    exact ⟨fun h => by simpa using F12.cnot_density h, fun h => F12.cnot_density h⟩
  · change localChart (localChart.symm F12.plus) ∈ F12.density F12.Bit
    rw [localChart.apply_symm_apply]; exact F12.plus_mem
  · change localChart (localChart.symm F12.inputB) ∈ F12.density F12.Bit
    rw [localChart.apply_symm_apply]; exact F12.inputB_mem
  · intro x hx y hy eq
    have q := congrArg jointChart eq
    change jointChart (jointChart.symm (F12.cnotHerm (jointChart _))) = jointChart _ at q
    rw [jointChart.apply_symm_apply,chart_product,chart_product,
      localChart.apply_symm_apply,localChart.apply_symm_apply] at q
    apply F12.output_entangled
    rw [F12.output_eq, q]
    apply subset_convexHull
    refine ⟨F12.disk0 ⊗ₜ[ℝ] localChart x,F12.product_mem (F12.corner_mem ..) hx,
      localChart y,hy,?_⟩
    exact (F12.joint_product ..).symm

end PC289Proof
end
end

/- PC289.Gates -/
section
noncomputable section
namespace PC289Proof
open Matrix
open scoped ComplexOrder Kronecker
abbrev Q := Fin 2
abbrev QQ := Q × Q
abbrev HermitianSpace (n : Type*) := selfAdjoint.submodule ℝ (Matrix n n ℂ)

def projector (i : Q) : HermitianSpace Q :=
  ⟨Matrix.diagonal (Pi.single i 1), by
    change (Matrix.diagonal (Pi.single i (1 : ℂ))).IsHermitian
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply,h]⟩

def pauliX : HermitianSpace Q := ⟨!![0,1;1,0], by
  change (!![0,1;1,0] : Matrix Q Q ℂ)ᴴ = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]⟩
def pauliY : HermitianSpace Q := ⟨!![0,-Complex.I;Complex.I,0], by
  change (!![0,-Complex.I;Complex.I,0] : Matrix Q Q ℂ)ᴴ = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]⟩
def pauliZ := projector 0 - projector 1
def pauliI := projector 0 + projector 1

def hpTensor (x y : HermitianSpace Q) : HermitianSpace QQ :=
  ⟨x.val ⊗ₖ y.val, by
    change (x.val ⊗ₖ y.val)ᴴ = _
    rw [Matrix.conjTranspose_kronecker,show x.valᴴ=x.val from x.2,show y.valᴴ=y.val from y.2]⟩

def transposeH (z : HermitianSpace QQ) : HermitianSpace QQ :=
  ⟨z.valᵀ, (show z.val.IsHermitian from z.2).transpose⟩

/-- Rows are the real Bell basis vectors, scaled by sqrt(2). -/
def rawBell : Matrix QQ QQ ℂ := Matrix.of fun i j =>
  if j.2 = j.1+i.2 then (if i.1=1 ∧ j.1=1 then -1 else 1) else 0

def inverseBell (z : HermitianSpace QQ) : HermitianSpace QQ :=
  ⟨(2:ℝ)⁻¹ • (rawBell*z.val*rawBellᴴ), by
    change ((2:ℝ)⁻¹ • (rawBell*z.val*rawBellᴴ))ᴴ = _
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,show z.valᴴ=z.val from z.2,Matrix.mul_assoc]⟩

local macro "entries" : tactic => `(tactic|
  (apply Subtype.ext
   ext ⟨i,k⟩ ⟨j,l⟩
   fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [inverseBell,transposeH,hpTensor,rawBell,pauliI,pauliZ,projector,pauliX,pauliY,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kronecker_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.single_apply, Complex.I_mul_I,
      Complex.real_smul, Matrix.smul_apply, Matrix.transpose_apply]))

theorem transpose_XI : transposeH (hpTensor pauliX pauliI) = hpTensor pauliX pauliI := by entries
theorem transpose_YI : transposeH (hpTensor pauliY pauliI) = -hpTensor pauliY pauliI := by entries
theorem transpose_ZI : transposeH (hpTensor pauliZ pauliI) = hpTensor pauliZ pauliI := by entries
set_option maxHeartbeats 2000000 in
theorem bell_XX : inverseBell (hpTensor pauliX pauliX) = hpTensor pauliZ pauliI := by entries
set_option maxHeartbeats 2000000 in
theorem bell_YY : inverseBell (hpTensor pauliY pauliY) = -hpTensor pauliZ pauliZ := by entries
set_option maxHeartbeats 2000000 in
theorem bell_ZZ : inverseBell (hpTensor pauliZ pauliZ) = hpTensor pauliI pauliZ := by entries

end PC289Proof
end
end

/- PC289.PhysicalGates -/
section
noncomputable section
namespace PC289Proof
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

def transposeLinear : HermitianSpace QQ →ₗ[ℝ] HermitianSpace QQ where
  toFun := transposeH
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def transposeEquiv : HermitianSpace QQ ≃ₗ[ℝ] HermitianSpace QQ :=
  LinearEquiv.ofInvolutive transposeLinear (fun _ => Subtype.ext rfl)

theorem transpose_density (z : HermitianSpace QQ) :
    transposeEquiv z ∈ F12.density QQ ↔ z ∈ F12.density QQ := by
  change z.valᵀ.PosSemidef ∧ z.valᵀ.trace = 1 ↔ z.val.PosSemidef ∧ z.val.trace = 1
  rw [Matrix.trace_transpose]
  exact and_congr ⟨fun h => h.transpose, fun h => h.transpose⟩ Iff.rfl

theorem rawBell_orthogonal : rawBell * rawBellᴴ = (2 : ℝ) • (1 : Matrix QQ QQ ℂ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    norm_num [rawBell, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul]

theorem bell_scale : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2:ℝ)⁻¹ := by
  rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (by norm_num)]

def bellUnitary : F12.UGroup QQ :=
  ⟨(Real.sqrt 2)⁻¹ • rawBell, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, bell_scale, rawBell_orthogonal,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]⟩

theorem bellUnitary_action (z : HermitianSpace QQ) :
    F12.unitaryAction bellUnitary z = inverseBell z := by
  apply Subtype.ext
  change (((Real.sqrt 2)⁻¹ • rawBell) * z.val) * ((Real.sqrt 2)⁻¹ • rawBell)ᴴ = _
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, bell_scale]
  rfl

end PC289Proof
end
end

/- PC289.Trace -/
section
namespace PC289Proof
open Matrix Unitary
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
abbrev M (n : Type*) := Matrix n n ℂ
variable {n m : Type*} [Fintype n] [Fintype m]

def triple (x y z : M n) := (x*y*z).trace

theorem triple_kron (x y z : M n) (a b c : M m) :
    triple (x ⊗ₖ a) (y ⊗ₖ b) (z ⊗ₖ c) = triple x y z * triple a b c := by
  unfold triple
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem triple_conjugate [DecidableEq n] (u : unitary (M n)) (x y z : M n) :
    triple (u.val*x*u.valᴴ) (u.val*y*u.valᴴ) (u.val*z*u.valᴴ) = triple x y z := by
  let e := conjStarAlgAut ℝ (M n) u
  change (e x * e y * e z).trace = _
  rw [← map_mul, ← map_mul]
  change (u.val * (x*y*z) * star u.val).trace = _
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  rfl

private theorem square_zero {x : M n} (hx : x.IsHermitian) (h : x*x=0) : x=0 :=
  Matrix.conjTranspose_mul_self_eq_zero.mp (by rwa [hx.eq])

/-- The square of a nonzero difference has nonzero trace against the sum of
its two positive parts. No commutativity of those parts is required. -/
theorem weighted_nonzero {p q : M n} (hp : p.PosSemidef) (hq : q.PosSemidef)
    (h : p ≠ q) : triple (p-q) (p-q) (p+q) ≠ 0 := by
  let d := p-q
  have hd : d.IsHermitian := hp.isHermitian.sub hq.isHermitian
  have pos (r : M n) (hr : r.PosSemidef) : (d*r*d).PosSemidef := by
    simpa only [hd.eq] using hr.mul_mul_conjTranspose_same d
  intro hz
  change (d*d*(p+q)).trace = 0 at hz
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_add, add_mul,
    Matrix.trace_add] at hz
  have pp := pos p hp
  have pq := pos q hq
  have hzero := add_eq_zero_iff_of_nonneg pp.trace_nonneg pq.trace_nonneg |>.mp hz
  have e1 := pp.trace_eq_zero_iff.mp hzero.1
  have e2 := pq.trace_eq_zero_iff.mp hzero.2
  have cube : d*d*d=0 := by
    calc
      _ = d*(p-q)*d := rfl
      _ = 0 := by rw [mul_sub d p q, sub_mul (d*p) (d*q) d,e1,e2,sub_self]
  have fourth : (d*d)*(d*d)=0 := by rw [← Matrix.mul_assoc,cube,zero_mul]
  have hs : (d*d).IsHermitian := by change (d*d)ᴴ = _; rw [Matrix.conjTranspose_mul,hd.eq]
  exact h (sub_eq_zero.mp (square_zero hd (square_zero hs fourth)))

/-- Algebraic obstruction, expressed solely in images of Pauli coordinates.
The two equalities say that the same ordered trace is invariant under full
transpose and under inverse Bell-basis conjugation. -/
theorem pauli_obstruction {p q x y : M n} {r s u v : M m}
    (hp : p.PosSemidef) (hq : q.PosSemidef) (hr : r.PosSemidef) (hs : s.PosSemidef)
    (ha : p ≠ q) (hb : r ≠ s) (hn : r+s ≠ 0)
    (transposeIdentity : triple (x ⊗ₖ (r+s)) (y ⊗ₖ (r+s)) ((p-q) ⊗ₖ (r+s)) = 0)
    (bellIdentity : triple (x ⊗ₖ u) (y ⊗ₖ v) ((p-q) ⊗ₖ (r-s)) =
      -triple ((p-q) ⊗ₖ (r+s)) ((p-q) ⊗ₖ (r-s)) ((p+q) ⊗ₖ (r-s))) : False := by
  rw [triple_kron] at transposeIdentity
  have nonzero : triple (r+s) (r+s) (r+s) ≠ 0 := by
    simpa using weighted_nonzero (hr.add hs) (Matrix.PosSemidef.zero : (0 : M m).PosSemidef) hn
  have zero := (mul_eq_zero.mp transposeIdentity).resolve_right nonzero
  rw [triple_kron,zero,zero_mul,triple_kron] at bellIdentity
  have cyclic : triple (r+s) (r-s) (r-s) = triple (r-s) (r-s) (r+s) := by
    unfold triple
    exact (Matrix.trace_mul_cycle (r-s) (r-s) (r+s)).symm
  rw [cyclic] at bellIdentity
  exact (mul_ne_zero (weighted_nonzero hp hq ha) (weighted_nonzero hr hs hb))
    (neg_eq_zero.mp bellIdentity.symm)

end PC289Proof
end

/- PC289.NoSimulation -/
section
noncomputable section
namespace PC289Proof
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

theorem projector_density (i : Q) : (projector i).val.PosSemidef ∧ (projector i).val.trace=1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j=i <;> simp [Pi.single_apply,h]
  · simp [projector, Matrix.trace_diagonal, Pi.single_apply]

theorem projector_ne : projector 0 ≠ projector 1 := by
  intro h
  have hh := congrArg (fun p : HermitianSpace Q => p.val 0 0) h
  norm_num [projector, Matrix.diagonal_apply, Pi.single_apply] at hh

def RepresentsGate {n : Type*} [Fintype n] [DecidableEq n]
    (c : HermitianSpace QQ →ₗ[ℝ] M n) (gate : HermitianSpace QQ → HermitianSpace QQ) : Prop :=
  ∃ u : unitary (M n), ∀ w, c (gate w) = u.val * c w * u.valᴴ

theorem RepresentsGate.invariant {n : Type*} [Fintype n] [DecidableEq n]
    {c : HermitianSpace QQ →ₗ[ℝ] M n} {gate : HermitianSpace QQ → HermitianSpace QQ}
    (h : RepresentsGate c gate) (x y z : HermitianSpace QQ) :
    triple (c (gate x)) (c (gate y)) (c (gate z)) = triple (c x) (c y) (c z) := by
  obtain ⟨u,hu⟩ := h
  simpa only [hu] using triple_conjugate u (c x) (c y) (c z)

theorem no_matrix_simulation {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (a : HermitianSpace Q →ₗ[ℝ] M n) (b : HermitianSpace Q →ₗ[ℝ] M m)
    (c : HermitianSpace QQ →ₗ[ℝ] M (n × m))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hpa : ∀ i, (a (projector i)).PosSemidef) (hpb : ∀ i, (b (projector i)).PosSemidef)
    (htb : (b (projector 0)).trace=1 ∧ (b (projector 1)).trace=1)
    (prod : ∀ x y, c (hpTensor x y) = a x ⊗ₖ b y)
    (ht : RepresentsGate c transposeH) (hv : RepresentsGate c inverseBell) : False := by
  have hsum : b (projector 0) + b (projector 1) ≠ 0 := by
    intro h
    have eq := congrArg Matrix.trace h
    rw [Matrix.trace_add, htb.1, htb.2, Matrix.trace_zero] at eq
    norm_num at eq
  apply pauli_obstruction (x := a pauliX) (y := a pauliY) (u := b pauliX) (v := b pauliY)
    (hpa 0) (hpa 1) (hpb 0) (hpb 1) (fun h => projector_ne (ha h))
    (fun h => projector_ne (hb h)) hsum
  · have h := ht.invariant (hpTensor pauliX pauliI) (hpTensor pauliY pauliI) (hpTensor pauliZ pauliI)
    rw [transpose_XI, transpose_YI, transpose_ZI, map_neg] at h
    simp only [prod,pauliZ,pauliI,map_add,map_sub] at h
    unfold triple at h ⊢
    rw [mul_neg, neg_mul, Matrix.trace_neg] at h
    linear_combination -(1/2 : ℂ) * h
  · have h := hv.invariant (hpTensor pauliX pauliX) (hpTensor pauliY pauliY) (hpTensor pauliZ pauliZ)
    rw [bell_XX,bell_YY,bell_ZZ,map_neg] at h
    simp only [prod,pauliZ,pauliI,map_add,map_sub] at h
    unfold triple at h ⊢
    rw [mul_neg,neg_mul,Matrix.trace_neg] at h
    exact h.symm

end PC289Proof
end
end

/- PC289.Counterexample -/
section
noncomputable section
namespace PC289Proof
open PC000289 Matrix
open scoped Matrix.Norms.L2Operator Kronecker TensorProduct

theorem intertwinement_on_span {n : Type} [Fintype n] [DecidableEq n]
    (ec : QuantumEmbedding qubitComposite.joint n)
    (g : HermitianSpace QQ ≃ₗ[ℝ] HermitianSpace QQ)
    (hg : inCoordinates jointChart g ∈ jointSystem.reversibles) :
    RepresentsGate (ec.map.comp jointChart.symm.toLinearMap) g := by
  obtain ⟨U,hU,hu⟩ := ec.intertwines _ hg
  let u : unitary (M n) := ⟨U,hU⟩
  let c := ec.map.comp jointChart.symm.toLinearMap
  let C := (Unitary.conjStarAlgAut ℝ (M n) u).toAlgEquiv.toLinearEquiv.toLinearMap
  have agree : c.comp g.toLinearMap = C.comp c := by
    apply LinearMap.ext_on F12.density_spans
    intro z hz
    have h := hu (jointChart.symm z) (by
      change jointChart (jointChart.symm z) ∈ F12.density QQ
      rwa [jointChart.apply_symm_apply])
    change ec.map (jointChart.symm (g (jointChart (jointChart.symm z)))) = _ at h
    rw [jointChart.apply_symm_apply] at h
    exact h
  exact ⟨u,fun z => DFunLike.congr_fun agree z⟩

theorem no_quantum_embedding : ¬ EmbedsIntoQuantum qubitComposite := by
  rintro ⟨n,m,ea,eb,ec,product⟩
  let a := ea.map.comp localChart.symm.toLinearMap
  let b := eb.map.comp localChart.symm.toLinearMap
  let c := ec.map.comp jointChart.symm.toLinearMap
  have densityA (i : Q) := ea.density (localChart.symm (projector i)) (by
    change localChart (localChart.symm (projector i)) ∈ F12.density Q
    rw [localChart.apply_symm_apply]; exact projector_density i)
  have densityB (i : Q) := eb.density (localChart.symm (projector i)) (by
    change localChart (localChart.symm (projector i)) ∈ F12.density Q
    rw [localChart.apply_symm_apply]; exact projector_density i)
  apply no_matrix_simulation a b c (ea.injective.comp localChart.symm.injective)
    (eb.injective.comp localChart.symm.injective) (fun i => (densityA i).1)
    (fun i => (densityB i).1) ⟨(densityB 0).2,(densityB 1).2⟩
  · let k : M (Fin (n+1)) →ₗ[ℝ] M (Fin (m+1)) →ₗ[ℝ] M (Fin (n+1) × Fin (m+1)) :=
      Matrix.kroneckerBilinear
    have h (x y : F12.B) (hx : x ∈ F12.density Q) (hy : y ∈ F12.density Q) :
        c (F12.kron x y) = k (a x) (b y) := by
      have h := product (localChart.symm x) (by
        change localChart (localChart.symm x) ∈ F12.density Q; rwa [localChart.apply_symm_apply])
        (localChart.symm y) (by
        change localChart (localChart.symm y) ∈ F12.density Q; rwa [localChart.apply_symm_apply])
      have eq := chart_product (localChart.symm x) (localChart.symm y)
      rw [localChart.apply_symm_apply,localChart.apply_symm_apply] at eq
      change ec.map (jointChart.symm (F12.kron x y)) = _
      rw [← eq, jointChart.symm_apply_apply]
      exact h
    have right (x : F12.B) (hx : x ∈ F12.density Q) :
        c.comp (F12.kronMap x) = (k (a x)).comp b :=
      LinearMap.ext_on F12.density_spans (fun y hy => h x y hx hy)
    intro x y
    have left : c.comp (F12.kronMap.flip y) = (k.flip (b y)).comp a :=
      LinearMap.ext_on F12.density_spans (fun z hz => DFunLike.congr_fun (right z hz) y)
    exact DFunLike.congr_fun left x
  · exact intertwinement_on_span ec transposeEquiv (in_joint _ transpose_density)
  · obtain ⟨u,hu⟩ := intertwinement_on_span ec (F12.unitaryAction bellUnitary) (in_joint _ (by
      intro z
      constructor
      · intro hz
        have back := F12.conjugate_density bellUnitary⁻¹ hz
        change F12.conjugate _ (F12.conjugate _ z) ∈ _ at back
        simpa [← F12.conjugate_mul] using back
      · exact F12.conjugate_density _))
    exact ⟨u,fun z => bellUnitary_action z ▸ hu z⟩


theorem two_qubit_counterexample :
    HasCompactReversibles qubitSystem ∧ PureStateTransitive qubitSystem ∧
    CreatesCorrelations qubitComposite ∧ ¬ EmbedsIntoQuantum qubitComposite :=
  ⟨qubit_compact_group, qubit_pure_transitive, qubit_correlates, no_quantum_embedding⟩

end PC289Proof
end
end

#print axioms PC289Proof.two_qubit_counterexample
