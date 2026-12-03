import F12.Quantum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction

noncomputable section
namespace F12
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairing : Herm ι →ₗ[ℝ] Herm ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (x.val * y.val).trace.re)
    (by intros; simp [add_mul])
    (by intros; simp [smul_mul_assoc, Complex.real_smul])
    (by intros; simp [mul_add])
    (by intros; simp [mul_smul_comm, Complex.real_smul])

theorem pairing_real (x y : Herm ι) : ((pairing x y : ℝ) : ℂ) = (x.val*y.val).trace := by
  apply Complex.conj_eq_iff_re.mp
  change star (x.val*y.val).trace = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    show y.valᴴ = y.val from y.2, show x.valᴴ = x.val from x.2, Matrix.trace_mul_comm]

theorem pairing_injective : Function.Injective (pairing (ι := ι)) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have z : pairing x = 0 := hx
  have t := pairing_real x x
  rw [z] at t
  have sq : (x.valᴴ * x.val).trace = 0 := by
    rw [show x.valᴴ = x.val from x.2]; simpa using t.symm
  exact Subtype.ext (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp sq)

def traceDual : Herm ι ≃ₗ[ℝ] Module.Dual ℝ (Herm ι) :=
  LinearEquiv.ofBijective pairing ⟨pairing_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pairing (ι := ι))
      (Subspace.dual_finrank_eq (K := ℝ) (V := Herm ι)).symm).mp
      pairing_injective⟩

theorem trace_real (x : Herm ι) : ((traceForm ι x : ℝ) : ℂ) = x.val.trace := by
  change (↑x.val.trace.re : ℂ) = x.val.trace
  apply Complex.conj_eq_iff_re.mp
  change star x.val.trace = x.val.trace
  rw [← Matrix.trace_conjTranspose, show x.valᴴ = x.val from x.2]

/-- A nonnegative functional on density operators is nonnegative on the PSD cone. -/
theorem positive_unnormalized (e : Herm ι →ₗ[ℝ] ℝ) (he : ∀ D ∈ density ι, 0 ≤ e D)
    {x : Herm ι} (hx : x.val.PosSemidef) : 0 ≤ e x := by
  by_cases h : x.val = 0
  · have : x = 0 := Subtype.ext h
    simp [this]
  have hn : 0 < traceForm ι x := by
    apply lt_of_le_of_ne (Complex.nonneg_iff.mp hx.trace_nonneg).1
    intro z
    apply h
    apply hx.trace_eq_zero_iff.mp
    rw [← trace_real x]
    change (↑x.val.trace.re : ℂ) = 0
    rw [← z]; rfl
  let r := traceForm ι x
  have normed : r⁻¹ • x ∈ density ι := by
    refine ⟨hx.smul (inv_nonneg.mpr hn.le), ?_⟩
    change (r⁻¹ • x.val).trace = 1
    rw [Matrix.trace_smul, ← trace_real x, Complex.real_smul]
    change (↑r⁻¹ : ℂ) * ↑r = 1
    exact_mod_cast inv_mul_cancel₀ hn.ne'
  have hpos := he _ normed
  rw [map_smul, smul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hn)

theorem psd_of_positive_pairing {X : Herm ι}
    (h : ∀ x : Herm ι, x.val.PosSemidef → 0 ≤ pairing X x) : X.val.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (show X.val.IsHermitian from X.2)
  intro v
  let p := Matrix.posSemidef_vecMulVec_self_star v
  let D : Herm ι := ⟨_,p.isHermitian⟩
  have ht := pairing_real X D
  change ((pairing X D : ℝ) : ℂ) = (X.val * vecMulVec v (star v)).trace at ht
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at ht
  rw [← ht]
  exact_mod_cast h D p

def identityHerm : Herm ι := ⟨1, star_one _⟩

theorem pairing_id (D : Herm ι) : pairing identityHerm D = traceForm ι D := by
  change ((1 : Mat ι)*D.val).trace.re = D.val.trace.re
  rw [one_mul]

theorem quantum_effect_representation (e : Herm ι →ₗ[ℝ] ℝ)
    (h : ∀ D ∈ density ι, e D ∈ Set.Icc 0 1) :
    ∃ X : Herm ι, X.val.PosSemidef ∧ (1-X.val).PosSemidef ∧ pairing X = e := by
  let X := (traceDual (ι := ι)).symm e
  have eq : pairing X = e := traceDual.apply_symm_apply _
  refine ⟨X, psd_of_positive_pairing (fun D hD => ?_), ?_, eq⟩
  · rw [eq]
    exact positive_unnormalized e (fun D hD => (h D hD).1) hD
  · change (identityHerm - X : Herm ι).val.PosSemidef
    apply psd_of_positive_pairing
    intro D hD
    have h' := positive_unnormalized (traceForm ι - e) (fun y hy => by
      change 0 ≤ y.val.trace.re - e y
      rw [hy.2]; exact sub_nonneg.mpr (h y hy).2) hD
    rw [map_sub, LinearMap.sub_apply, pairing_id, eq]
    exact h'

theorem pairing_positive {X D : Herm ι} (hx : X.val.PosSemidef) (hd : D.val.PosSemidef) :
    0 ≤ pairing X D := by
  obtain ⟨a,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  change 0 ≤ (X.val * D.val).trace.re
  rw [he]
  have tr : (star a * a * D.val).trace = (a * D.val * aᴴ).trace := by
    rw [Matrix.trace_mul_cycle]
    rw [Matrix.trace_mul_cycle]
    rfl
  rw [tr]
  exact (Complex.nonneg_iff.mp (hd.mul_mul_conjTranspose_same a).trace_nonneg).1

end F12
