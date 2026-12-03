import F12.Model
import Mathlib.Analysis.Convex.Extreme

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
