import F12.Dynamics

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
