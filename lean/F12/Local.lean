import F12.Quantum
import F12.PureTensor
import F12.Geometry
import F12.Compact
import Mathlib.Analysis.Complex.Circle

noncomputable section
namespace F12
open Set Matrix Unitary
open scoped ComplexOrder Matrix.Norms.L2Operator TensorProduct

theorem conjugate_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Herm ι) :
    Continuous (fun u : UGroup ι => conjugate u D) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : UGroup ι => u.val * D.val * star u.val)
  fun_prop

theorem density_compact {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsCompact (density ι) := by
  letI := unitary_compact (ι := ι)
  have eq : orbitStates ι = ⋃ i : ι, range (fun u : UGroup ι => conjugate u (basisState i)) := by
    ext D
    constructor
    · rintro ⟨u,i,rfl⟩
      exact mem_iUnion.mpr ⟨i, mem_range_self u⟩
    · intro h
      obtain ⟨i,u,rfl⟩ := mem_iUnion.mp h
      exact ⟨u,i,rfl⟩
  rw [spectral_hull, eq]
  exact compact_hull (isCompact_iUnion fun i => isCompact_range (conjugate_continuous _))

def bitFlip : UGroup Bit :=
  ⟨!![0,1;1,0], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.star_eq_conjTranspose, Matrix.one_apply]⟩

theorem flip_basis : conjugate bitFlip (basisState 0) = basisState (1 : Bit) := by
  apply Subtype.ext
  change bitFlip.val * (basisState (0 : Bit)).val * bitFlip.valᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, bitFlip,
    basisState, Matrix.diagonal_apply, Pi.single_apply, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]

def qubitOrbit (u : UGroup Bit) : B := conjugate u (basisState 0)

theorem orbit_eq_range : orbitStates Bit = range qubitOrbit := by
  ext D
  constructor
  · rintro ⟨u,i,rfl⟩
    fin_cases i
    · exact ⟨u,rfl⟩
    · exact ⟨u * bitFlip, by simp [qubitOrbit, conjugate_mul, flip_basis]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,0,rfl⟩

theorem qubit_pure : statesB.extremePoints ℝ = range qubitOrbit := by
  have sub : statesB.extremePoints ℝ ⊆ range qubitOrbit := by
    unfold statesB
    rw [spectral_hull, orbit_eq_range]
    exact extremePoints_convexHull_subset
  obtain ⟨x,hx⟩ := (density_compact (ι := Bit)).extremePoints_nonempty
    ⟨basisState 0, basisState_mem _⟩
  obtain ⟨v, hv⟩ := sub hx
  apply Subset.antisymm sub
  rintro _ ⟨u,rfl⟩
  let t := u * v⁻¹
  have h := mem_image_of_mem (unitaryAction t) hx
  rw [image_extremePoints, unitaryAction_preserves] at h
  rw [← hv] at h
  have e : unitaryAction t (qubitOrbit v) = qubitOrbit u := by
    change conjugate (u*v⁻¹) (conjugate v _) = _
    rw [← conjugate_mul, inv_mul_cancel_right]
    rfl
  exact e ▸ h

theorem qubit_pure_connected : IsConnected (statesB.extremePoints ℝ) := by
  letI := unitary_connected (ι := Bit)
  rw [qubit_pure]
  exact isConnected_range (conjugate_continuous _)

theorem localA_pure : statesA.extremePoints ℝ =
    {p | ∃ k ∈ disks.extremePoints ℝ, ∃ D ∈ statesB.extremePoints ℝ, p = k ⊗ₜ[ℝ] D} := by
  apply pure_minStates disks_convex density_convex (LinearMap.fst ℝ ℝ (ℂ × ℂ)) (traceForm Bit)
  · exact fun _ h => h.1
  · intro D h
    change D.val.trace.re = 1
    rw [h.2]; rfl

theorem localA_pure_connected : IsConnected (statesA.extremePoints ℝ) := by
  rw [localA_pure]
  convert (disks_extreme_connected.prod qubit_pure_connected).image
    (fun p : K × B => p.1 ⊗ₜ[ℝ] p.2) tensor_continuous.continuousOn using 1
  ext z
  constructor
  · rintro ⟨k,hk,D,hD,rfl⟩
    exact ⟨(k,D),⟨hk,hD⟩,rfl⟩
  · rintro ⟨⟨k,D⟩,⟨hk,hD⟩,rfl⟩
    exact ⟨k,hk,D,hD,rfl⟩

theorem statesA_compact : IsCompact statesA := compact_minStates disks_compact density_compact
theorem statesAB_compact : IsCompact statesAB := compact_minStates disks_compact density_compact

def timeK : K →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℂ × ℂ)
def mass (ι : Type*) [Fintype ι] : K ⊗[ℝ] Herm ι →ₗ[ℝ] ℝ := tensorEffect timeK (traceForm ι)

theorem mass_one {ι : Type*} [Fintype ι] {w : K ⊗[ℝ] Herm ι}
    (h : w ∈ minStates disks (density ι)) : mass ι w = 1 := by
  apply (convexHull_min (t := mass ι ⁻¹' {1}) _ ((convex_singleton (1 : ℝ)).linear_preimage _)) h
  rintro _ ⟨k,hk,D,hD,rfl⟩
  change tensorEffect timeK (traceForm ι) _ = 1
  rw [tensorEffect_apply]
  change k.1 * D.val.trace.re = 1
  rw [hk.1,hD.2]; norm_num

theorem local_irreducible : ¬ BaseSplits statesA ∧ ¬ BaseSplits statesB := by
  constructor
  · apply irreducible_of_connected_extreme (S := statesA) statesA_compact
      (show Convex ℝ statesA from convex_convexHull ℝ _) _ localA_pure_connected.isPreconnected
    intro h
    have t : mass Bit (0 : A) = 1 := @mass_one Bit _ 0 h
    simpa using t
  · apply irreducible_of_connected_extreme (S := statesB) (density_compact (ι := Bit)) (density_convex (ι := Bit)) _
      qubit_pure_connected.isPreconnected
    intro h
    have t : (0 : Mat Bit).trace = 1 := h.2
    simpa using t

end F12
