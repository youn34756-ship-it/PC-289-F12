import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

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
