import F12.Dynamics
import Mathlib.Analysis.Convex.Extreme

noncomputable section
namespace F12
open Set
open scoped TensorProduct

section
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]

private theorem map_segment (f : V →ₗ[ℝ] W) {p x y : V}
    (h : p ∈ openSegment ℝ x y) : f p ∈ openSegment ℝ (f x) (f y) := by
  rcases h with ⟨a,b,ha,hb,hs,he⟩
  exact ⟨a,b,ha,hb,hs, by rw [← he]; simp⟩

/-- If a linear map is one-to-one on a generating fibre over an extreme point,
convexification preserves that fibre and its unique point is extreme. -/
theorem extreme_lift {G : Set V} {T : Set W} {z : V} (hz : z ∈ G) (f : V →ₗ[ℝ] W)
    (ht : Convex ℝ T) (hmap : MapsTo f G T) (he : f z ∈ T.extremePoints ℝ)
    (hf : ∀ p ∈ G, f p = f z → p = z) : z ∈ (convexHull ℝ G).extremePoints ℝ := by
  let good : Set V := {p | f p ∈ T ∧ (f p = f z → p = z)}
  have cover : convexHull ℝ G ⊆ good := by
    apply convexHull_min (t := good) (fun p hp => ⟨hmap hp, hf p hp⟩)
    apply convex_iff_openSegment_subset.mpr
    intro p hp q hq r hr
    have hi := map_segment f hr
    refine ⟨ht.openSegment_subset hp.1 hq.1 hi, fun eq => ?_⟩
    rw [eq] at hi
    obtain ⟨hp',hq'⟩ := (mem_extremePoints.mp he).2 _ hp.1 _ hq.1 hi
    rw [hp.2 hp', hq.2 hq', openSegment_same] at hr
    exact hr
  refine ⟨subset_convexHull ℝ G hz, ?_⟩
  intro p hp q hq h
  exact (cover hp).2 (he.2 (cover hp).1 (cover hq).1 (map_segment f h))

def marginals (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) :
    V ⊗[ℝ] W →ₗ[ℝ] V × W :=
  ((TensorProduct.rid ℝ V).toLinearMap.comp (v.lTensor V)).prod
    ((TensorProduct.lid ℝ W).toLinearMap.comp (u.rTensor W))

@[simp] theorem marginals_tmul (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) (x : V) (y : W) :
    marginals u v (x ⊗ₜ[ℝ] y) = (v y • x, u x • y) := by
  simp [marginals]

theorem pure_minStates {S : Set V} {T : Set W} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (u : V →ₗ[ℝ] ℝ) (v : W →ₗ[ℝ] ℝ) (hu : ∀ x ∈ S, u x = 1) (hv : ∀ y ∈ T, v y = 1) :
    (minStates S T).extremePoints ℝ =
      {z | ∃ x ∈ S.extremePoints ℝ, ∃ y ∈ T.extremePoints ℝ, z = x ⊗ₜ[ℝ] y} := by
  let m := marginals u v
  have ev (x) (hx : x ∈ S) (y) (hy : y ∈ T) : m (x ⊗ₜ[ℝ] y) = (x,y) := by
    simp [m, hu x hx, hv y hy]
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := extremePoints_convexHull_subset hz
    refine ⟨x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, rfl⟩
    · intro a ha b hb h
      have eq := hz.2 (product_mem ha hy) (product_mem hb hy)
        (map_segment ((TensorProduct.mk ℝ V W).flip y) h)
      have e := congrArg m eq
      rw [ev _ ha _ hy, ev _ hx _ hy] at e
      exact congrArg Prod.fst e
    · intro a ha b hb h
      have eq := hz.2 (product_mem hx ha) (product_mem hx hb)
        (map_segment (TensorProduct.mk ℝ V W x) h)
      have e := congrArg m eq
      rw [ev _ hx _ ha, ev _ hx _ hy] at e
      exact congrArg Prod.snd e
  · rintro ⟨x,hx,y,hy,rfl⟩
    apply extreme_lift (G := {p | ∃ a ∈ S, ∃ b ∈ T, p = a ⊗ₜ[ℝ] b})
      ⟨x,hx.1,y,hy.1,rfl⟩ m (hs.prod ht)
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      rw [ev _ ha _ hb]
      exact ⟨ha,hb⟩
    · rw [ev _ hx.1 _ hy.1, extremePoints_prod]
      exact ⟨hx,hy⟩
    · rintro _ ⟨a,ha,b,hb,rfl⟩ h
      rw [ev _ ha _ hb, ev _ hx.1 _ hy.1, Prod.mk.injEq] at h
      rw [h.1,h.2]

end
end F12
