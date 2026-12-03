import PC289.Official
import F12.Systems
import F12.Symmetries
import F12.Effects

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
