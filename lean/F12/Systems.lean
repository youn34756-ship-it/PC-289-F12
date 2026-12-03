import F12.Cones
import F12.Local

noncomputable section
namespace F12
open Set Matrix
open scoped TensorProduct Matrix.Norms.L2Operator

theorem density_spans {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Submodule.span ℝ (density ι) = ⊤ := by
  rw [eq_top_iff]
  intro D _
  let h : D.val.IsHermitian := D.2
  rw [← spectral_sum D h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    (conjugate_density _ (basisState_mem i)))

theorem disks_span : Submodule.span ℝ disks = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨t,z,w⟩ _
  let c := max ‖z‖ ‖w‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  let o : K := (1,0,0)
  let k : K := (1,c⁻¹ • z,c⁻¹ • w)
  have ho : o ∈ disks := by simp [o,disks]
  have hk : k ∈ disks := by
    refine ⟨rfl,?_,?_⟩
    · change ‖c⁻¹ • z‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_iff₀ hc]
      dsimp [c]; linarith [le_max_left ‖z‖ ‖w‖]
    · change ‖c⁻¹ • w‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← div_eq_inv_mul,div_le_iff₀ hc]
      dsimp [c]; linarith [le_max_right ‖z‖ ‖w‖]
  have eq : (t,z,w) = c • k + (t-c) • o := by
    simp [k,o,smul_smul,hc.ne']
  rw [eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hk))
    (Submodule.smul_mem _ _ (Submodule.subset_span ho))

theorem min_spans {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {S : Set V} {T : Set W} (hS : Submodule.span ℝ S = ⊤) (hT : Submodule.span ℝ T = ⊤) :
    Submodule.span ℝ (minStates S T) = ⊤ := by
  let m := TensorProduct.mk ℝ V W
  have eq : Submodule.span ℝ (image2 (fun x y => m x y) S T) = ⊤ := by
    rw [← Submodule.map₂_span_span,hS,hT]
    exact TensorProduct.map₂_mk_top_top_eq_top ..
  apply top_unique
  rw [← eq]
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact product_mem hx hy

/-- Normalized base and homogeneous cone requirements used in the paper. -/
structure ProperSystem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Set V) (u : Module.Dual ℝ V) : Prop where
  nonempty : S.Nonempty
  compact : IsCompact S
  convex : Convex ℝ S
  closedCone : IsClosed (radial S)
  zero_mem : 0 ∈ radial S
  add_mem : ∀ x ∈ radial S, ∀ y ∈ radial S, x+y ∈ radial S
  smul_mem : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ radial S, r • x ∈ radial S
  pointed : ∀ x ∈ radial S, -x ∈ radial S → x = 0
  spanning : Submodule.span ℝ (radial S) = ⊤
  strictMass : ∀ x ∈ radial S, x ≠ 0 → 0 < u x
  base : {x ∈ radial S | u x = 1} = S

theorem proper_of_base {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Set V} (u : Module.Dual ℝ V) (hn : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    (hs : Submodule.span ℝ S = ⊤) (hu : ∀ x ∈ S, u x = 1) : ProperSystem S u := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨⟨x,hx⟩,hc,hv,radial_closed hc u hu,⟨0,le_rfl,x,hx,(zero_smul ℝ x).symm⟩,
    fun _ hy _ hz => radial_add hv hy hz,?_,?_,?_,fun _ => radial_strict_positive u hu,radial_base u hu⟩
  · rintro r hr _ ⟨s,hs,v,hv,rfl⟩
    exact ⟨r*s,mul_nonneg hr hs,v,hv,smul_smul ..⟩
  · intro v h1 h2
    by_contra h
    have p := radial_strict_positive u hu h1 h
    have q := radial_strict_positive u hu h2 (neg_ne_zero.mpr h)
    rw [map_neg] at q
    linarith
  · exact top_unique (hs ▸ Submodule.span_mono (R := ℝ) (subset_radial (S := S)))

theorem systems_proper : ProperSystem statesA (mass Bit) ∧ ProperSystem statesB (traceForm Bit) ∧
    ProperSystem statesAB (mass PairBit) := by
  have common (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) :
      ProperSystem (minStates disks (density ι)) (mass ι) :=
    proper_of_base _ ⟨_,product_mem (corner_mem false false) (basisState_mem i)⟩
      (compact_minStates disks_compact (by letI : Nonempty ι := ⟨i⟩; exact density_compact))
      (convex_convexHull _ _) (min_spans disks_span density_spans) (fun _ => mass_one)
  refine ⟨common Bit 0,proper_of_base _ ⟨_,basisState_mem 0⟩ (density_compact (ι := Bit))
    (density_convex (ι := Bit)) density_spans ?_,common PairBit (0,0)⟩
  intro D h
  change D.val.trace.re = 1
  rw [h.2]; rfl

theorem cones_irreducible : ¬ ConeSplits (radial statesA) ∧ ¬ ConeSplits (radial statesB) := by
  constructor
  · intro h
    exact local_irreducible.1 (cone_split_implies_base_split (mass Bit) (fun _ => mass_one)
      systems_proper.1.convex h)
  · intro h
    apply local_irreducible.2 (cone_split_implies_base_split (traceForm Bit) _ systems_proper.2.1.convex h)
    intro D hD
    change D.val.trace.re = 1
    rw [hD.2]; rfl

end F12
