import PC289.Trace
import PC289.Gates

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
