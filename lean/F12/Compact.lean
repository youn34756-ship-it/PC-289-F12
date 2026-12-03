import F12.Model
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace F12
open Set
open scoped TensorProduct

/-- Carathéodory bounds the number of vertices in a compact parametrization. -/
theorem compact_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hc : IsCompact S) : IsCompact (convexHull ℝ S) := by
  classical
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let mix (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → S)) : E :=
    ∑ i, p.1.val i • (p.2 i).val
  have cont (n : ℕ) : Continuous (mix n) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  suffices eq : convexHull ℝ S = ⋃ n : Fin (Module.finrank ℝ E + 2), range (mix n.val) by
    rw [eq]
    exact isCompact_iUnion fun n => isCompact_range (cont n.val)
  ext x
  constructor
  · intro hx
    obtain ⟨ι,inst,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
    letI := inst
    have hn := hi.card_le_finrank_succ
    have hd := (vectorSpan ℝ (range z)).finrank_le
    let n : Fin (Module.finrank ℝ E + 2) := ⟨Fintype.card ι, by omega⟩
    let e : Fin n.val ≃ ι := (Fintype.equivFin ι).symm
    refine mem_iUnion.mpr ⟨n, ?_⟩
    refine ⟨(⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hs⟩,
      fun i => ⟨z (e i), hz (mem_range_self _)⟩), ?_⟩
    exact (e.sum_comp (fun i => w i • z i)).trans he
  · rintro hx
    obtain ⟨n, ⟨w,z⟩, rfl⟩ := mem_iUnion.mp hx
    exact (convex_convexHull ℝ S).sum_mem (fun i _ => w.2.1 i) w.2.2
      (fun i _ => subset_convexHull ℝ S (z i).2)

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Coordinates supply the unique finite-dimensional vector topology on the algebraic tensor. -/
scoped instance tensorNorm : NormedAddCommGroup (V ⊗[ℝ] W) :=
  let e := (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun
  NormedAddCommGroup.induced _ _ e e.injective

scoped instance tensorNormedSpace : NormedSpace ℝ (V ⊗[ℝ] W) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (V ⊗[ℝ] W)).equivFun

theorem tensor_continuous : Continuous (fun p : V × W => p.1 ⊗ₜ[ℝ] p.2) := by
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℝ (V ⊗[ℝ] W) := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left (TensorProduct.mk ℝ V W)

theorem compact_minStates {S : Set V} {T : Set W} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (minStates S T) := by
  apply compact_hull
  convert (hs.prod ht).image tensor_continuous using 1
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩

end
end F12
