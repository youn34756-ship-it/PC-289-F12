import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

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
