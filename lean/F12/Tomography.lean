import F12.TraceDual
import F12.Dynamics
import Mathlib.LinearAlgebra.Dimension.Constructions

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
