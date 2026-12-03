import PC289.Gates
import F12.Quantum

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
