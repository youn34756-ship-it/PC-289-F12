import F12.Main

noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Matrix.Norms.L2Operator

/-- Actual transformations form the image subgroup, so redundant scalar phases are harmless. -/
def ReversibleAction.hom {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V} {op : G → V ≃ₗ[ℝ] V}
    (h : ReversibleAction S op) : G →* (V ≃ₗ[ℝ] V) where
  toFun := op
  map_one' := LinearEquiv.ext h.identity
  map_mul' g k := LinearEquiv.ext (h.composition g k)

/-- In the pointwise topology, the effective transformation group inherits compactness
and path connectedness. Its elements are exactly the maps induced by acting parameters. -/
theorem ReversibleAction.effective_group {G V : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [PathConnectedSpace G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {op : G → V ≃ₗ[ℝ] V} (h : ReversibleAction S op) :
    IsCompact (range (fun g x => op g x)) ∧ IsPathConnected (range (fun g x => op g x)) := by
  have hc : Continuous (fun g x => op g x) := continuous_pi h.continuousOrbit
  exact ⟨isCompact_range hc, isPathConnected_range hc⟩

theorem mass_joint (a : A) (b : B) :
    mass PairBit (joint a b) = mass Bit a * traceForm Bit b := by
  induction a using TensorProduct.inductionOn with
  | tmul k x =>
    simp only [joint_product, mass, tensorEffect_apply]
    have ht : traceForm PairBit (kron x b) = traceForm Bit x * traceForm Bit b := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, trace_real, trace_real, trace_real]
      exact Matrix.trace_kronecker _ _
    rw [ht, mul_assoc]
  | add x y hx hy =>
    change mass PairBit (((kronMap.flip b).lTensor K) (x+y)) = _
    simpa only [joint,map_add,add_mul] using congrArg₂ (· + ·) hx hy

/-- A swap of local factors would require isomorphic local vector spaces. -/
theorem no_local_swap : IsEmpty (A ≃ₗ[ℝ] B) := by
  constructor
  intro e
  have h := e.finrank_eq
  rw [dimensions.1,dimensions.2.1] at h
  contradiction

theorem joint_group_compact_connected : CompactSpace GAB ∧ PathConnectedSpace GAB := by
  letI := unitary_compact (ι := PairBit)
  letI := unitary_connected (ι := PairBit)
  exact ⟨inferInstance,inferInstance⟩

/-- Agreement of every allowed product probability determines the joint vector. -/
theorem product_effects_separate {x y : AB}
    (h : ∀ e ∈ Effects statesA, ∀ f ∈ Effects statesB,
      productEffect e f x = productEffect e f y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ (x-y)).mp
  let ev := Module.Dual.eval ℝ AB (x-y)
  have hker : Submodule.span ℝ (image2 productEffect (Effects statesA) (Effects statesB)) ≤
      LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,f,hf,rfl⟩
    change productEffect e f (x-y) = 0
    rw [map_sub,h e he f hf,sub_self]
  rw [product_effects_span] at hker
  intro f
  exact hker (show f ∈ (⊤ : Submodule ℝ (Module.Dual ℝ AB)) from trivial)

end F12
