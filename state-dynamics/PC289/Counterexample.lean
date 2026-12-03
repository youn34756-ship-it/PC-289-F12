import PC289.Composite
import PC289.PhysicalGates
import PC289.NoSimulation

noncomputable section
namespace PC289Proof
open PC000289 Matrix
open scoped Matrix.Norms.L2Operator Kronecker TensorProduct

theorem intertwinement_on_span {n : Type} [Fintype n] [DecidableEq n]
    (ec : QuantumEmbedding qubitComposite.joint n)
    (g : HermitianSpace QQ ≃ₗ[ℝ] HermitianSpace QQ)
    (hg : inCoordinates jointChart g ∈ jointSystem.reversibles) :
    RepresentsGate (ec.map.comp jointChart.symm.toLinearMap) g := by
  obtain ⟨U,hU,hu⟩ := ec.intertwines _ hg
  let u : unitary (M n) := ⟨U,hU⟩
  let c := ec.map.comp jointChart.symm.toLinearMap
  let C := (Unitary.conjStarAlgAut ℝ (M n) u).toAlgEquiv.toLinearEquiv.toLinearMap
  have agree : c.comp g.toLinearMap = C.comp c := by
    apply LinearMap.ext_on F12.density_spans
    intro z hz
    have h := hu (jointChart.symm z) (by
      change jointChart (jointChart.symm z) ∈ F12.density QQ
      rwa [jointChart.apply_symm_apply])
    change ec.map (jointChart.symm (g (jointChart (jointChart.symm z)))) = _ at h
    rw [jointChart.apply_symm_apply] at h
    exact h
  exact ⟨u,fun z => DFunLike.congr_fun agree z⟩

theorem no_quantum_embedding : ¬ EmbedsIntoQuantum qubitComposite := by
  rintro ⟨n,m,ea,eb,ec,product⟩
  let a := ea.map.comp localChart.symm.toLinearMap
  let b := eb.map.comp localChart.symm.toLinearMap
  let c := ec.map.comp jointChart.symm.toLinearMap
  have densityA (i : Q) := ea.density (localChart.symm (projector i)) (by
    change localChart (localChart.symm (projector i)) ∈ F12.density Q
    rw [localChart.apply_symm_apply]; exact projector_density i)
  have densityB (i : Q) := eb.density (localChart.symm (projector i)) (by
    change localChart (localChart.symm (projector i)) ∈ F12.density Q
    rw [localChart.apply_symm_apply]; exact projector_density i)
  apply no_matrix_simulation a b c (ea.injective.comp localChart.symm.injective)
    (eb.injective.comp localChart.symm.injective) (fun i => (densityA i).1)
    (fun i => (densityB i).1) ⟨(densityB 0).2,(densityB 1).2⟩
  · let k : M (Fin (n+1)) →ₗ[ℝ] M (Fin (m+1)) →ₗ[ℝ] M (Fin (n+1) × Fin (m+1)) :=
      Matrix.kroneckerBilinear
    have h (x y : F12.B) (hx : x ∈ F12.density Q) (hy : y ∈ F12.density Q) :
        c (F12.kron x y) = k (a x) (b y) := by
      have h := product (localChart.symm x) (by
        change localChart (localChart.symm x) ∈ F12.density Q; rwa [localChart.apply_symm_apply])
        (localChart.symm y) (by
        change localChart (localChart.symm y) ∈ F12.density Q; rwa [localChart.apply_symm_apply])
      have eq := chart_product (localChart.symm x) (localChart.symm y)
      rw [localChart.apply_symm_apply,localChart.apply_symm_apply] at eq
      change ec.map (jointChart.symm (F12.kron x y)) = _
      rw [← eq, jointChart.symm_apply_apply]
      exact h
    have right (x : F12.B) (hx : x ∈ F12.density Q) :
        c.comp (F12.kronMap x) = (k (a x)).comp b :=
      LinearMap.ext_on F12.density_spans (fun y hy => h x y hx hy)
    intro x y
    have left : c.comp (F12.kronMap.flip y) = (k.flip (b y)).comp a :=
      LinearMap.ext_on F12.density_spans (fun z hz => DFunLike.congr_fun (right z hz) y)
    exact DFunLike.congr_fun left x
  · exact intertwinement_on_span ec transposeEquiv (in_joint _ transpose_density)
  · obtain ⟨u,hu⟩ := intertwinement_on_span ec (F12.unitaryAction bellUnitary) (in_joint _ (by
      intro z
      constructor
      · intro hz
        have back := F12.conjugate_density bellUnitary⁻¹ hz
        change F12.conjugate _ (F12.conjugate _ z) ∈ _ at back
        simpa [← F12.conjugate_mul] using back
      · exact F12.conjugate_density _))
    exact ⟨u,fun z => bellUnitary_action z ▸ hu z⟩

theorem refutes_registered_PC289 : ¬ RegisteredPC289Claim := by
  intro h
  exact no_quantum_embedding (h 3 3 qubitSystem qubitSystem qubitComposite
    qubit_compact_group qubit_compact_group qubit_pure_transitive qubit_pure_transitive qubit_correlates)

end PC289Proof
