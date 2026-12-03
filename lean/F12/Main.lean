import F12.Path
import F12.Systems
import F12.Effects

noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Matrix.Norms.L2Operator

/-- A continuous family of reversible real-linear transformations of a normalized state space. -/
structure ReversibleAction {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Set V) (act : G → V ≃ₗ[ℝ] V) : Prop where
  identity : ∀ x, act 1 x = x
  composition : ∀ g h x, act (g*h) x = act g (act h x)
  preserves : ∀ g, act g '' S = S
  continuousOrbit : ∀ x, Continuous (fun g => act g x)

def PureTransitive {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (op : G → V ≃ₗ[ℝ] V) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, ∃ g, op g x = y

/-- All operational conditions use the same state spaces, product and actions. -/
structure CompositeWitness (prod : A → B → AB)
    (eff : Module.Dual ℝ A → Module.Dual ℝ B → Module.Dual ℝ AB)
    (aOp : GA → A ≃ₗ[ℝ] A) (bOp : GB → B ≃ₗ[ℝ] B) (cOp : GAB → AB ≃ₗ[ℝ] AB) : Prop where
  tensorIdentification : ∃ j : A ⊗[ℝ] B ≃ₗ[ℝ] AB, ∀ a b, j (a ⊗ₜ[ℝ] b) = prod a b
  preparations : ∀ a ∈ statesA, ∀ b ∈ statesB, prod a b ∈ statesAB
  measurements : ∀ e ∈ Effects statesA, ∀ f ∈ Effects statesB, eff e f ∈ Effects statesAB
  probabilities : ∀ e f a b, eff e f (prod a b) = e a * f b
  tomography : Submodule.span ℝ (image2 eff (Effects statesA) (Effects statesB)) = ⊤
  actionOnA : ReversibleAction statesA aOp
  actionOnB : ReversibleAction statesB bOp
  actionOnAB : ReversibleAction statesAB cOp
  pureA : PureTransitive statesA aOp
  pureB : PureTransitive statesB bOp
  localProducts : ∀ g h, ∃ t, ∀ a b, cOp t (prod a b) = prod (aOp g a) (bOp h b)
  entangler : ∃ t : GAB, ∃ p : Path (1 : GAB) t,
    (∀ w, Continuous fun s => cOp (p s) w) ∧
    (∃ a ∈ statesA, ∃ b ∈ statesB,
      cOp t (prod a b) ∉ convexHull ℝ {z | ∃ x ∈ statesA, ∃ y ∈ statesB, z = prod x y}) ∧
    ¬ ∃ (f : A →ₗ[ℝ] A) (g : B →ₗ[ℝ] B), ∀ a b, cOp t (prod a b) = prod (f a) (g b)

/-- Concrete counterexample to the irreducible-local-cone strengthening of F12. -/
def Counterexample : Prop :=
  (∃ u, ProperSystem statesA u) ∧ (∃ u, ProperSystem statesB u) ∧
  (∃ u, ProperSystem statesAB u) ∧
  (¬ ConeSplits (radial statesA) ∧ ¬ ConeSplits (radial statesB)) ∧
  (Module.finrank ℝ A = 20 ∧ Module.finrank ℝ B = 4 ∧ Module.finrank ℝ AB = 80) ∧
  ((CompactSpace GA ∧ PathConnectedSpace GA) ∧ (CompactSpace GB ∧ PathConnectedSpace GB)) ∧
  (∃ prod eff aOp bOp cOp, CompositeWitness prod eff aOp bOp cOp) ∧
  ¬ StatesToQuantum statesAB

theorem counterexample : Counterexample := by
  refine ⟨⟨_,systems_proper.1⟩,⟨_,systems_proper.2.1⟩,⟨_,systems_proper.2.2⟩,
    cones_irreducible,dimensions,groups_compact_connected,?_,no_quantum_embedding⟩
  refine ⟨joint,productEffect,actionA,actionB,actionAB,?_⟩
  refine ⟨⟨jointEquiv,jointEquiv_tmul⟩,fun _ ha _ hb => joint_mem ha hb,
    fun _ he _ hf => all_product_effects he hf,productEffect_joint,product_effects_span,
    ?_,?_,?_,fun _ hx _ hy => localA_transitive hx hy,fun _ hx _ hy => qubit_transitive hx hy,
    local_extension,?_⟩
  · exact ⟨act_one,fun g h => act_mul g.1 h.1 g.2 h.2,
      fun g => act_preserves g.1 g.2,fun w => act_continuous w⟩
  · exact ⟨conjugate_one,conjugate_mul,unitaryAction_preserves,conjugate_continuous⟩
  · exact ⟨act_one,fun g h => act_mul g.1 h.1 g.2 h.2,
      fun g => act_preserves g.1 g.2,fun w => act_continuous w⟩
  · obtain ⟨p,_,hc,_,_⟩ := path_to_gate
    let q : Path (1 : GAB) ((1 : Rot), cnotU) :=
      { toFun := fun s => (1,p s)
        continuous_toFun := continuous_const.prodMk p.continuous
        source' := Prod.ext rfl p.source
        target' := Prod.ext rfl p.target }
    refine ⟨_,q,hc,⟨inputA,inputA_mem,inputB,inputB_mem,?_⟩,?_⟩
    · change act PairBit 1 cnotU (joint inputA inputB) ∉ separable
      rw [act_cnot]
      exact output_entangled
    · rintro ⟨f,g,h⟩
      apply gate_not_product
      exact ⟨f,g,fun a b => (act_cnot _).symm.trans (h a b)⟩

end F12
