import F12.Tomography
import F12.Local
import F12.Entanglement

noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Kronecker ComplexOrder Matrix.Norms.L2Operator

def Effects {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Set (Module.Dual ℝ V) :=
  {e | ∀ x ∈ S, e x ∈ Icc 0 1}

theorem kron_effect {X Y : B} (hx : (1-X.val).PosSemidef) (hy : Y.val.PosSemidef)
    (hy' : (1-Y.val).PosSemidef) : (1-(kron X Y).val).PosSemidef := by
  have eq : identityHerm - kron X Y =
      kron (identityHerm-X) Y + kron identityHerm (identityHerm-Y) := by
    change identityHerm - kronMap X Y = kronMap (identityHerm-X) Y + kronMap identityHerm (identityHerm-Y)
    have h : kronMap identityHerm identityHerm = (identityHerm : Herm PairBit) :=
      Subtype.ext (Matrix.one_kronecker_one ..)
    rw [map_sub, LinearMap.sub_apply, map_sub, h]
    abel
  change (identityHerm - kron X Y : Herm PairBit).val.PosSemidef
  rw [eq]
  exact (hx.kronecker hy).add ((Matrix.PosSemidef.one : (1 : Mat Bit).PosSemidef).kronecker hy')

theorem productEffect_born {k : K} {e : Module.Dual ℝ A} {f : Module.Dual ℝ B}
    {X Y : B} (hx : pairing X = e.comp (TensorProduct.mk ℝ K B k)) (hy : pairing Y = f)
    (D : Herm PairBit) : productEffect e f (k ⊗ₜ[ℝ] D) = pairing (kron X Y) D := by
  obtain ⟨z,rfl⟩ := kronEquiv.surjective D
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change productEffect e f (k ⊗ₜ[ℝ] kron a b) = _
    rw [← joint_product, productEffect_joint, kronEquiv_tmul, pairing_kron, hx, hy]
    rfl
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]

theorem all_product_effects {e : Module.Dual ℝ A} {f : Module.Dual ℝ B}
    (he : e ∈ Effects statesA) (hf : f ∈ Effects statesB) : productEffect e f ∈ Effects statesAB := by
  obtain ⟨Y,hy,hy',hfy⟩ := quantum_effect_representation f hf
  apply convexHull_min _ ((convex_Icc 0 1).linear_preimage (productEffect e f))
  rintro _ ⟨k,hk,D,hD,rfl⟩
  let slice := e.comp (TensorProduct.mk ℝ K B k)
  obtain ⟨X,hx,hx',hfx⟩ := quantum_effect_representation slice
    (fun x h => he _ (product_mem hk h))
  change productEffect e f (k ⊗ₜ[ℝ] D) ∈ Icc 0 1
  rw [productEffect_born hfx hfy]
  refine ⟨pairing_positive (hx.kronecker hy) hD.1, ?_⟩
  have h := pairing_positive (X := identityHerm - kron X Y) (D := D) (kron_effect hx' hy hy') hD.1
  rw [map_sub,LinearMap.sub_apply,pairing_id] at h
  have m : traceForm PairBit D = 1 := by change D.val.trace.re = 1; rw [hD.2]; rfl
  linarith

theorem effects_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hc : IsCompact S) (hne : S.Nonempty) (u : Module.Dual ℝ V)
    (hu : ∀ x ∈ S, u x = 1) : Submodule.span ℝ (Effects S) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hne f.continuous_of_finiteDimensional.abs.continuousOn
  let c := |f z| + 1
  have hc' : 0 < c := by dsimp [c]; positivity
  let g := (2*c)⁻¹ • (f + c • u)
  have hg : g ∈ Effects S := by
    intro x hx
    have bound : |f x| ≤ |f z| := hm hx
    have h := abs_le.mp bound
    change (2*c)⁻¹ * (f x + c * u x) ∈ Icc 0 1
    rw [hu x hx, mul_one, ← div_eq_inv_mul]
    constructor
    · apply div_nonneg _ (by positivity)
      dsimp [c]; linarith [h.1]
    · apply (div_le_iff₀ (by positivity)).mpr
      dsimp [c]; linarith [h.2]
  have h1 : u ∈ Effects S := fun x hx => by rw [hu x hx]; exact ⟨zero_le_one, le_rfl⟩
  have eq : f = (2*c) • g - c • u := by
    dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]; abel
  rw [eq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hg))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

theorem product_effects_span :
    Submodule.span ℝ (image2 productEffect (Effects statesA) (Effects statesB)) = ⊤ := by
  have a := effects_span statesA_compact ⟨inputA, inputA_mem⟩ (mass Bit) (fun _ => mass_one)
  have b := effects_span (density_compact (ι := Bit)) ⟨basisState 0,basisState_mem _⟩ (traceForm Bit)
    (fun D h => by change D.val.trace.re = 1; rw [h.2]; rfl)
  let tm := TensorProduct.mk ℝ (Module.Dual ℝ A) (Module.Dual ℝ B)
  let L := (TensorProduct.dualDistribEquiv ℝ A B).trans jointEquiv.symm.dualMap
  have spanT : Submodule.span ℝ (image2 (fun e f => tm e f) (Effects statesA) (Effects statesB)) = ⊤ := by
    rw [← Submodule.map₂_span_span, a, show Submodule.span ℝ (Effects statesB) = ⊤ from b]
    exact TensorProduct.map₂_mk_top_top_eq_top ..
  have ev (e : Module.Dual ℝ A) (f : Module.Dual ℝ B) :
      L (tm e f) = productEffect e f := by
    apply LinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := jointEquiv.surjective w
    change (TensorProduct.dualDistribEquiv ℝ A B (e ⊗ₜ[ℝ] f)) (jointEquiv.symm (jointEquiv v)) =
      tensorEffect e f (jointEquiv.symm (jointEquiv v))
    rw [jointEquiv.symm_apply_apply]
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp [ha,hb]
  have img : L '' (image2 (fun e f => tm e f) (Effects statesA) (Effects statesB)) =
      image2 productEffect (Effects statesA) (Effects statesB) := by
    ext v
    constructor
    · rintro ⟨_,⟨e,he,f,hf,rfl⟩,rfl⟩
      exact ⟨e,he,f,hf,(ev e f).symm⟩
    · rintro ⟨e,he,f,hf,rfl⟩
      exact ⟨_,⟨e,he,f,hf,rfl⟩,ev e f⟩
  rw [← img]
  change Submodule.span ℝ (L.toLinearMap '' _) = ⊤
  rw [← Submodule.map_span, spanT, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr L.surjective

end F12
