import F12.Model
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace F12
open Set Metric

/-- The normalized base of a nontrivial cone direct sum is the convex hull
of its two nonempty sections in complementary linear subspaces. -/
def BaseSplits {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Set V) : Prop :=
  ∃ P Q : Submodule ℝ V, IsCompl P Q ∧ (S ∩ P).Nonempty ∧ (S ∩ Q).Nonempty ∧
    S = convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))

theorem irreducible_of_connected_extreme {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hc : IsCompact S) (hv : Convex ℝ S) (hz : 0 ∉ S)
    (he : IsPreconnected (S.extremePoints ℝ)) : ¬ BaseSplits S := by
  rintro ⟨P, Q, hpq, ⟨x, hx, hxp⟩, ⟨y, hy, hyq⟩, hs⟩
  have cover : S.extremePoints ℝ ⊆ (P : Set V) ∪ Q := by
    intro z h
    rw [hs] at h
    exact (extremePoints_convexHull_subset h).elim (fun t => Or.inl t.2) (fun t => Or.inr t.2)
  have lift (L : Submodule ℝ V) (h : S.extremePoints ℝ ⊆ L) : S ⊆ L := by
    rw [← closure_convexHull_extremePoints hc hv]
    exact closure_minimal (convexHull_min h L.convex) L.isClosed_of_finiteDimensional
  have overlap {z : V} (h : z ∈ S) (hp : z ∈ P) (hq : z ∈ Q) : False := by
    have hzero : z ∈ (⊥ : Submodule ℝ V) := hpq.inf_eq_bot ▸ (show z ∈ P ⊓ Q from ⟨hp,hq⟩)
    exact hz ((show z = 0 from hzero) ▸ h)
  have meets (L M : Submodule ℝ V) (hcover : S.extremePoints ℝ ⊆ (L : Set V) ∪ M)
      (outside : ¬ S ⊆ M) : (S.extremePoints ℝ ∩ L).Nonempty := by
    by_contra hn
    apply outside
    apply lift
    intro z hez
    exact (hcover hez).resolve_left (fun hzL => hn ⟨z,hez,hzL⟩)
  have p := meets P Q cover (fun h => overlap hx hxp (h hx))
  have q := meets Q P (by simpa [Set.union_comm] using cover) (fun h => overlap hy (h hy) hyq)
  obtain ⟨z, hez, hp, hq⟩ := isPreconnected_closed_iff.mp he P Q P.isClosed_of_finiteDimensional
    Q.isClosed_of_finiteDimensional cover p q
  exact overlap hez.1 hp hq

theorem disks_eq : disks = {(1 : ℝ)} ×ˢ
    (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  ext k
  simp [disks, Metric.mem_closedBall, dist_zero_right]

theorem disks_compact : IsCompact disks := by
  rw [disks_eq]
  exact isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem disks_convex : Convex ℝ disks := by
  rw [disks_eq]
  exact Convex.prod (convex_singleton _) ((convex_closedBall _ _).prod (convex_closedBall _ _))

theorem disks_extreme : disks.extremePoints ℝ = {(1 : ℝ)} ×ˢ
    (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) := by
  rw [disks_eq, extremePoints_prod, extremePoints_prod, extremePoints_singleton,
    StrictConvexSpace.extremePoints_closedBall_eq_sphere]

theorem disks_extreme_connected : IsConnected (disks.extremePoints ℝ) := by
  rw [disks_extreme]
  have hc : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _ zero_le_one
  exact isConnected_singleton.prod (hc.prod hc)

theorem disks_irreducible : ¬ BaseSplits disks :=
  irreducible_of_connected_extreme disks_compact disks_convex (by simp [disks])
    disks_extreme_connected.isPreconnected

end F12
