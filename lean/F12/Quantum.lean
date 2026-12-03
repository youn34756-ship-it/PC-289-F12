import F12.Model
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Star.Unitary

noncomputable section
namespace F12
open Matrix Set Unitary Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev UGroup (ι : Type*) [Fintype ι] [DecidableEq ι] := unitary (Mat ι)

/-- Finite spectrum makes a logarithm continuous on the spectrum of each unitary.
The CFC computation follows mathlib's expUnitary_argSelfAdjoint. -/
theorem unitary_connected : PathConnectedSpace (UGroup ι) := by
  classical
  have sur : Function.Surjective (selfAdjoint.expUnitary : selfAdjoint (Mat ι) → UGroup ι) := by
    intro u
    refine ⟨argSelfAdjoint u, Subtype.ext ?_⟩
    have hc := (u.val.finite_spectrum)
    rw [selfAdjoint.expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul ..,
      ← cfc_comp' (hg := (hc.image _).continuousOn _) (hf := hc.continuousOn _) ..]
    conv_rhs => rw [← cfc_id' ℂ (u : Mat ι)]
    congr! 1 with y hy
    have hn : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
    have hlog : Complex.I * y.arg = Complex.log y :=
      Complex.ext (by simp [Complex.log_re, hn]) (by simp [Complex.log_im])
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log (by aesop : y ≠ 0)
  exact sur.pathConnectedSpace selfAdjoint.continuous_expUnitary

theorem unitary_compact [Nonempty ι] : CompactSpace (UGroup ι) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Mat ι) 1).of_isClosed_subset isClosed_unitary
  intro u hu
  simpa [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hu]

def conjugate (u : UGroup ι) : Herm ι →ₗ[ℝ] Herm ι where
  toFun D := ⟨conjStarAlgAut ℝ (Mat ι) u D.val, by
    change star ((conjStarAlgAut ℝ (Mat ι) u) D.val) = _
    rw [← map_star, show star D.val = D.val from D.2]⟩
  map_add' x y := Subtype.ext ((conjStarAlgAut ℝ (Mat ι) u).map_add x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (conjStarAlgAut ℝ (Mat ι) u).toAlgEquiv.toLinearEquiv r x.val)

@[simp] theorem conjugate_one (x : Herm ι) : conjugate 1 x = x := by
  apply Subtype.ext
  change (conjStarAlgAut ℝ (Mat ι) 1) x.val = _
  rw [map_one]; rfl

theorem conjugate_mul (u v : UGroup ι) (x : Herm ι) :
    conjugate (u*v) x = conjugate u (conjugate v x) :=
  Subtype.ext (conjStarAlgAut_mul_apply ..)

def unitaryAction (u : UGroup ι) : Herm ι ≃ₗ[ℝ] Herm ι :=
  LinearEquiv.ofLinear (conjugate u) (conjugate u⁻¹)
    (by ext1 x; change conjugate u (conjugate u⁻¹ x) = x; rw [← conjugate_mul]; simp)
    (by ext1 x; change conjugate u⁻¹ (conjugate u x) = x; rw [← conjugate_mul]; simp)

theorem conjugate_density (u : UGroup ι) {x : Herm ι} (hx : x ∈ density ι) :
    conjugate u x ∈ density ι := by
  refine ⟨hx.1.mul_mul_conjTranspose_same u.val, ?_⟩
  change (u.val * x.val * star u.val).trace = 1
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, hx.2]

theorem unitaryAction_preserves (u : UGroup ι) : unitaryAction u '' density ι = density ι := by
  refine Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => conjugate_density u hx) ?_
  intro x hx
  exact ⟨_, conjugate_density u⁻¹ hx, (unitaryAction u).apply_symm_apply x⟩

theorem density_convex : Convex ℝ (density ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  change (a • x.val + b • y.val).trace = 1
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hx.2, hy.2]
  simpa [Complex.real_smul] using congrArg ((↑) : ℝ → ℂ) hab

theorem density_weights {D : Herm ι} (h : D ∈ density ι) :
    ∑ i, h.1.isHermitian.eigenvalues i = 1 := by
  have ht := h.1.isHermitian.trace_eq_sum_eigenvalues
  simpa using congrArg Complex.re (ht.symm.trans h.2)

def orbitStates (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Herm ι) :=
  {x | ∃ (u : UGroup ι) (i : ι), x = conjugate u (basisState i)}

theorem spectral_sum (D : Herm ι) (h : D.val.IsHermitian) :
    ∑ i, h.eigenvalues i • conjugate h.eigenvectorUnitary (basisState i) = D := by
  simp_rw [← (conjugate h.eigenvectorUnitary).map_smul]
  rw [← map_sum]
  apply Subtype.ext
  apply Eq.trans _ h.spectral_theorem.symm
  apply congrArg (conjStarAlgAut ℂ (Mat ι) h.eigenvectorUnitary)
  ext i j
  by_cases hij : i = j <;> simp [basisState, Matrix.sum_apply, Pi.single_apply, Complex.real_smul, hij]

theorem spectral_hull : density ι = convexHull ℝ (orbitStates ι) := by
  classical
  refine Subset.antisymm ?_ (convexHull_min ?_ density_convex)
  · intro D hD
    let h := hD.1.isHermitian
    let u := h.eigenvectorUnitary
    have sum_eq := spectral_sum D h
    rw [← sum_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hD.1.eigenvalues_nonneg i)
      (density_weights hD) (fun i _ => subset_convexHull ℝ _ ⟨u,i,rfl⟩)
  · rintro _ ⟨u,i,rfl⟩
    exact conjugate_density u (basisState_mem i)

end
end F12
