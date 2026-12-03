import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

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
