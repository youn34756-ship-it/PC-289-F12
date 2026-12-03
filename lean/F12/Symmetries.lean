import F12.Local
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace F12
open Matrix Set
open scoped TensorProduct Kronecker Matrix.Norms.L2Operator

abbrev Rot := Circle × Circle
abbrev GA := Rot × UGroup Bit
abbrev GB := UGroup Bit
abbrev GAB := Rot × UGroup PairBit

def rotate (r : Rot) : K ≃ₗ[ℝ] K where
  toFun k := (k.1,(r.1 : ℂ)*k.2.1,(r.2 : ℂ)*k.2.2)
  invFun k := (k.1,((r.1 : ℂ)⁻¹)*k.2.1,((r.2 : ℂ)⁻¹)*k.2.2)
  left_inv k := by simp [← mul_assoc]
  right_inv k := by simp [← mul_assoc]
  map_add' x y := by simp [mul_add]
  map_smul' a x := by simp [Complex.real_smul, mul_left_comm]

theorem rotate_valid (r : Rot) {k : K} (h : k ∈ disks) : rotate r k ∈ disks :=
  ⟨h.1, by simpa [rotate, norm_mul] using h.2.1, by simpa [rotate, norm_mul] using h.2.2⟩

def act (ι : Type*) [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι) :=
  TensorProduct.congr (rotate r) (unitaryAction u)

theorem act_tmul {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι)
    (k : K) (D : Herm ι) : act ι r u (k ⊗ₜ[ℝ] D) = rotate r k ⊗ₜ[ℝ] conjugate u D := rfl

theorem act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (w : K ⊗[ℝ] Herm ι) :
    act ι 1 1 w = w := by
  induction w using TensorProduct.inductionOn with
  | tmul k D => rw [act_tmul, conjugate_one]; simp [rotate]
  | add x y hx hy => simp [hx,hy]

theorem act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (r s : Rot) (u v : UGroup ι)
    (w : K ⊗[ℝ] Herm ι) : act ι (r*s) (u*v) w = act ι r u (act ι s v w) := by
  induction w using TensorProduct.inductionOn with
  | tmul k D => simp only [act_tmul,conjugate_mul]; simp [rotate,mul_assoc]
  | add x y hx hy => simp [hx,hy]

theorem act_preserves {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Rot) (u : UGroup ι) :
    act ι r u '' minStates disks (density ι) = minStates disks (density ι) := by
  have forward (s : Rot) (v : UGroup ι) :
      MapsTo (act ι s v) (minStates disks (density ι)) (minStates disks (density ι)) := by
    apply convexHull_min _ ((convex_convexHull ℝ _).linear_preimage (act ι s v).toLinearMap)
    rintro _ ⟨k,hk,D,hD,rfl⟩
    exact product_mem (rotate_valid s hk) (conjugate_density v hD)
  refine Subset.antisymm (image_subset_iff.mpr (forward ..)) ?_
  intro w hw
  exact ⟨_, forward r⁻¹ u⁻¹ hw, by rw [← act_mul]; simp [act_one]⟩

def actionA (g : GA) := act Bit g.1 g.2
def actionB (g : GB) := unitaryAction g
def actionAB (g : GAB) := act PairBit g.1 g.2

theorem groups_compact_connected : (CompactSpace GA ∧ PathConnectedSpace GA) ∧
    (CompactSpace GB ∧ PathConnectedSpace GB) := by
  letI := unitary_compact (ι := Bit)
  letI := unitary_connected (ι := Bit)
  exact ⟨⟨inferInstance,inferInstance⟩,⟨inferInstance,inferInstance⟩⟩

theorem qubit_transitive {D E : B} (hD : D ∈ statesB.extremePoints ℝ)
    (hE : E ∈ statesB.extremePoints ℝ) : ∃ u : GB, actionB u D = E := by
  rw [qubit_pure] at hD hE
  obtain ⟨u,rfl⟩ := hD
  obtain ⟨v,rfl⟩ := hE
  refine ⟨v*u⁻¹,?_⟩
  change conjugate (v*u⁻¹) (conjugate u _) = conjugate v _
  rw [← conjugate_mul, inv_mul_cancel_right]

theorem disks_transitive {k l : K} (hk : k ∈ disks.extremePoints ℝ)
    (hl : l ∈ disks.extremePoints ℝ) : ∃ r : Rot, rotate r k = l := by
  rw [disks_extreme] at hk hl
  let a : Circle := ⟨k.2.1,hk.2.1⟩
  let b : Circle := ⟨k.2.2,hk.2.2⟩
  let c : Circle := ⟨l.2.1,hl.2.1⟩
  let d : Circle := ⟨l.2.2,hl.2.2⟩
  refine ⟨(c*a⁻¹,d*b⁻¹),Prod.ext (hk.1.trans hl.1.symm) (Prod.ext ?_ ?_)⟩
  · exact congrArg ((↑) : Circle → ℂ) (inv_mul_cancel_right c a)
  · exact congrArg ((↑) : Circle → ℂ) (inv_mul_cancel_right d b)

theorem localA_transitive {x y : A} (hx : x ∈ statesA.extremePoints ℝ)
    (hy : y ∈ statesA.extremePoints ℝ) : ∃ g : GA, actionA g x = y := by
  rw [localA_pure] at hx hy
  obtain ⟨k,hk,D,hD,rfl⟩ := hx
  obtain ⟨l,hl,E,hE,rfl⟩ := hy
  obtain ⟨r,hr⟩ := disks_transitive hk hl
  obtain ⟨u,hu⟩ := qubit_transitive hD hE
  exact ⟨(r,u),congrArg₂ (TensorProduct.tmul ℝ) hr hu⟩

def tensorUnitary (u v : GB) : UGroup PairBit :=
  ⟨u.val ⊗ₖ v.val, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show u.val * u.valᴴ = 1 from Unitary.coe_mul_star_self u,
      show v.val * v.valᴴ = 1 from Unitary.coe_mul_star_self v]
    simp⟩

theorem local_extension (g : GA) (h : GB) : ∃ t : GAB,
    ∀ a b, actionAB t (joint a b) = joint (actionA g a) (actionB h b) := by
  refine ⟨(g.1,tensorUnitary g.2 h),?_⟩
  intro a b
  induction a using TensorProduct.inductionOn with
  | tmul k D =>
    simp only [actionAB,actionA,joint_product,act_tmul]
    congr 1
    apply Subtype.ext
    change (g.2.val ⊗ₖ h.val) * (D.val ⊗ₖ b.val) * (g.2.val ⊗ₖ h.val)ᴴ =
      (g.2.val * D.val * g.2.valᴴ) ⊗ₖ (h.val * b.val * h.valᴴ)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  | add x y hx hy =>
    simp only [joint,map_add] at hx hy ⊢
    rw [hx,hy]

end F12
