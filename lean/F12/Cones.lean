import F12.Geometry
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace F12
open Set

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def radial (S : Set V) : Set V := {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ S, z = r • x}

def ConeSplits (C : Set V) : Prop :=
  ∃ P Q : Submodule ℝ V, IsCompl P Q ∧
    (∃ x ∈ C, x ∈ P ∧ x ≠ 0) ∧ (∃ y ∈ C, y ∈ Q ∧ y ≠ 0) ∧
    ∀ z ∈ C, ∃ x ∈ C, x ∈ P ∧ ∃ y ∈ C, y ∈ Q ∧ x+y = z

theorem subset_radial {S : Set V} : S ⊆ radial S :=
  fun x hx => ⟨1,zero_le_one,x,hx,(one_smul ℝ x).symm⟩

variable {S : Set V} (u : V →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1)
include hu

theorem radial_base : {x ∈ radial S | u x = 1} = S := by
  ext x
  constructor
  · rintro ⟨⟨r,_,v,hv,rfl⟩,h⟩
    have hr : r = 1 := by simpa [hu v hv] using h
    simpa [hr] using hv
  · intro hx
    exact ⟨subset_radial hx,hu _ hx⟩

theorem cone_split_implies_base_split (cv : Convex ℝ S) (h : ConeSplits (radial S)) :
    BaseSplits S := by
  obtain ⟨P,Q,hpq,hp,hq,split⟩ := h
  have nonempty (L : Submodule ℝ V) (hL : ∃ x ∈ radial S, x ∈ L ∧ x ≠ 0) : (S ∩ L).Nonempty := by
    obtain ⟨_,⟨r,_,x,hx,rfl⟩,hr,hn⟩ := hL
    exact ⟨x,hx,(L.smul_mem_iff (fun h => hn (by simp [h]))).mp hr⟩
  refine ⟨P,Q,hpq,nonempty P hp,nonempty Q hq,Subset.antisymm ?_
    (convexHull_min (union_subset inter_subset_left inter_subset_left) cv)⟩
  intro z hz
  obtain ⟨_,⟨r,hr,x,hx,rfl⟩,hxp,_,⟨s,hs,y,hy,rfl⟩,hyq,eq⟩ := split z (subset_radial hz)
  have h1 : r + s = 1 := by simpa [hu _ hx, hu _ hy, hu _ hz] using congrArg u eq
  by_cases zr : r = 0
  · have zs : s = 1 := by linarith
    simpa [← eq,zr,zs] using (subset_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))
      (Or.inr ⟨hy, by simpa [zs] using hyq⟩) : y ∈ _)
  by_cases zs : s = 0
  · have zr' : r = 1 := by linarith
    simpa [← eq,zs,zr'] using (subset_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))
      (Or.inl ⟨hx, by simpa [zr'] using hxp⟩) : x ∈ _)
  rw [← eq]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl ⟨hx,(P.smul_mem_iff zr).mp hxp⟩))
    (subset_convexHull ℝ _ (Or.inr ⟨hy,(Q.smul_mem_iff zs).mp hyq⟩)) hr hs h1

theorem radial_strict_positive {x : V} (hx : x ∈ radial S) (hn : x ≠ 0) : 0 < u x := by
  obtain ⟨r,hr,y,hy,rfl⟩ := hx
  simpa [hu y hy] using hr.lt_of_ne' (fun h => hn (by simp [h]))

omit hu u in
theorem radial_add (hS : Convex ℝ S) {x y : V} (hx : x ∈ radial S) (hy : y ∈ radial S) :
    x+y ∈ radial S := by
  obtain ⟨a,ha,x,hx,rfl⟩ := hx
  obtain ⟨b,hb,y,hy,rfl⟩ := hy
  by_cases h : a+b = 0
  · have az : a=0 := by linarith
    have bz : b=0 := by linarith
    exact ⟨0,le_rfl,x,hx,by simp [az,bz]⟩
  have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  refine ⟨a+b,hp.le,_,hS hx hy (div_nonneg ha hp.le) (div_nonneg hb hp.le)
    (show a/(a+b)+b/(a+b)=1 by field_simp),?_⟩
  rw [smul_add,smul_smul,smul_smul]
  congr 1 <;> congr 1 <;> field_simp

end

theorem radial_closed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (hc : IsCompact S) (u : V →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) :
    IsClosed (radial S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let G : Set (V × S) := {p | 0 ≤ u p.1 ∧ p.1 = u p.1 • (p.2 : V)}
  have hG : IsClosed G := (isClosed_le continuous_const (u.continuous_of_finiteDimensional.comp
    continuous_fst)).inter (isClosed_eq continuous_fst ((u.continuous_of_finiteDimensional.comp
    continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))
  suffices eq : radial S = Prod.fst '' G by rw [eq]; exact isClosedMap_fst_of_compactSpace G hG
  ext z
  constructor
  · rintro ⟨r,hr,x,hx,rfl⟩
    have ev : u (r • x) = r := by simp [hu _ hx]
    exact ⟨(r • x,⟨x,hx⟩),⟨ev.symm ▸ hr,by simp [ev]⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,hy,rfl⟩
    exact ⟨u x,hy.1,y.val,y.2,hy.2⟩

end F12
