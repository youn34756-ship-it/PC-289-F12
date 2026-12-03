import PC289.Coordinates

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
