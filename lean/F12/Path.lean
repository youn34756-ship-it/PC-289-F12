import F12.Symmetries

noncomputable section
namespace F12
open Matrix
open scoped TensorProduct Matrix.Norms.L2Operator

def cnotMatrix : Mat PairBit := Matrix.of fun i j => if cnotIndex i = j then 1 else 0

theorem permute_rows (D : Mat PairBit) (i j : PairBit) :
    (cnotMatrix * D) i j = D (cnotIndex i) j := by
  simp [Matrix.mul_apply,cnotMatrix,ite_mul]

theorem permute_columns (D : Mat PairBit) (i j : PairBit) :
    (D * cnotMatrixᴴ) i j = D i (cnotIndex j) := by
  simp [Matrix.mul_apply,cnotMatrix,Matrix.conjTranspose_apply,mul_ite]

def cnotU : UGroup PairBit :=
  ⟨cnotMatrix, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    rw [Matrix.star_eq_conjTranspose, permute_columns]
    have inj : Function.Injective cnotIndex := (show Function.Involutive cnotIndex from cnot_twice).injective
    simp [cnotMatrix,Matrix.one_apply,inj.eq_iff]⟩

theorem act_cnot (w : AB) : act PairBit 1 cnotU w = gate w := by
  induction w using TensorProduct.inductionOn with
  | tmul k D =>
    rw [act_tmul]
    change rotate 1 k ⊗ₜ[ℝ] conjugate cnotU D = k ⊗ₜ[ℝ] cnotHerm D
    have rot : rotate 1 k = k := by simp [rotate]
    rw [rot]
    congr 1
    apply Subtype.ext
    ext i j
    change ((cnotMatrix * D.val) * cnotMatrixᴴ) i j = _
    rw [permute_columns,permute_rows]
    rfl
  | add _ _ hx hy => simp [hx,hy]

theorem act_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (w : K ⊗[ℝ] Herm ι) :
    Continuous (fun p : Rot × UGroup ι => act ι p.1 p.2 w) := by
  induction w using TensorProduct.inductionOn with
  | tmul k D =>
    simp only [act_tmul]
    have hk : Continuous (fun p : Rot × UGroup ι => rotate p.1 k) := by
      change Continuous (fun p : Rot × UGroup ι => (k.1,(p.1.1 : ℂ)*k.2.1,(p.1.2 : ℂ)*k.2.2))
      fun_prop
    have hD : Continuous (fun p : Rot × UGroup ι => conjugate p.2 D) :=
      (conjugate_continuous D).comp continuous_snd
    exact (tensor_continuous (V := K) (W := ↥(Herm ι))).comp (hk.prodMk hD)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy

theorem path_to_gate : ∃ p : Path (1 : UGroup PairBit) cnotU,
    (∀ t, act PairBit 1 (p t) '' statesAB = statesAB) ∧
    (∀ w : AB, Continuous fun t => act PairBit 1 (p t) w) ∧
    (∀ w : AB, act PairBit 1 (p 0) w = w) ∧ (∀ w : AB, act PairBit 1 (p 1) w = gate w) := by
  letI := unitary_connected (ι := PairBit)
  let p := PathConnectedSpace.somePath (1 : UGroup PairBit) cnotU
  refine ⟨p,fun t => act_preserves _ _,?_,?_,?_⟩
  · intro w
    have h : Continuous (fun t : unitInterval => ((1 : Rot), p t)) :=
      continuous_const.prodMk p.continuous
    exact Continuous.comp (g := fun q : GAB => act PairBit q.1 q.2 w)
      (f := fun t : unitInterval => ((1 : Rot), p t)) (act_continuous w) h
  · intro w
    rw [p.source, act_one]
  · intro w
    rw [p.target, act_cnot]

end F12
