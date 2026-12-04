import OfficialDefinitions

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace PC000597

def equalCharges (N M : ℕ) : Fin M → ℝ :=
  fun _ => (N : ℝ) / (M : ℝ)

/-- Choose a finite nuclear count satisfying both charge restrictions. -/
theorem equal_charge_bounds (N q : ℕ) (hN : 0 < N)
    (α c : ℝ) (hα : 0 < α) (hc : 0 < c) :
    ∃ M : ℕ, 0 < M ∧
      ∀ a : Fin M, 0 < equalCharges N M a ∧
        α * equalCharges N M a ≤ 2 / Real.pi ∧
        (q : ℝ) * α * (Real.pi / 2 * α * equalCharges N M a)^2 < c := by
  let t : ℝ := Real.pi / 2 * α * (N : ℝ)
  let B : ℝ := (q : ℝ) * α * t^2
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (max t (B / c)))
  have hM1 : (1 : ℝ) < (M : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hM
  have hMinner : max t (B / c) < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hM
  have ht : t < (M : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hMinner
  have hMB : B / c < (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hMinner
  have hMp : (0 : ℝ) < (M : ℝ) := by linarith
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMnat : 0 < M := by exact_mod_cast hMp
  have hM2 : (M : ℝ) ≤ (M : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM1.le) hMp.le]
  have hBlt : B < c * (M : ℝ) := by
    have h := (div_lt_iff₀ hc).mp hMB
    simpa [mul_comm] using h
  have hB2 : B < c * (M : ℝ)^2 :=
    lt_of_lt_of_le hBlt (mul_le_mul_of_nonneg_left hM2 hc.le)
  refine ⟨M, hMnat, ?_⟩
  intro a
  change 0 < (N : ℝ) / (M : ℝ) ∧
    α * ((N : ℝ) / (M : ℝ)) ≤ 2 / Real.pi ∧
    (q : ℝ) * α * (Real.pi / 2 * α * ((N : ℝ) / (M : ℝ)))^2 < c
  refine ⟨div_pos hNp hMp, ?_, ?_⟩
  · apply (le_div_iff₀ Real.pi_pos).2
    calc
      α * ((N : ℝ) / (M : ℝ)) * Real.pi = (2 * t) / (M : ℝ) := by
        dsimp [t]
        ring
      _ ≤ 2 := (div_le_iff₀ hMp).2 (by linarith)
  · have he :
        (q : ℝ) * α * (Real.pi / 2 * α * ((N : ℝ) / (M : ℝ)))^2 =
          B / (M : ℝ)^2 := by
        dsimp [B, t]
        field_simp [ne_of_gt hMp] <;> ring
    rw [he]
    apply (div_lt_iff₀ (pow_pos hMp 2)).2
    simpa [mul_comm] using hB2

theorem zero_vector_potential :
    locallySquareIntegrable (0 : Position → Position) := by
  constructor
  · exact aestronglyMeasurable_const
  · simpa using
      (locallyIntegrable_zero :
        LocallyIntegrable (fun _ : Position => (0 : ℝ)) volume)

/-- Exact energy expression, specialized only to the allowed choices q=N, A=0,
    and equal positive nuclear charges. -/
def NegativeEnergyAt (α : ℝ) (N M : ℕ) : Prop :=
  ∃ (R : Fin M → Position) (ψ : WaveFunction N N),
    Function.Injective R ∧
    MemLp ψ 2 volume ∧ antisymmetric ψ ∧
    (∀ i, magneticKineticEnergy 0 i ψ < ⊤) ∧
    Integrable (coulombIntegrand R (equalCharges N M) ψ) volume ∧
    (∑ i : Fin N, (magneticKineticEnergy 0 i ψ).toReal) +
      α * (∫ x, coulombIntegrand R (equalCharges N M) ψ x) < 0

/-- The analytic existence statement still to be proved in Lean.
    It is a proposition, not an axiom or an established theorem. -/
def UniformDiscreteCollapse : Prop :=
  ∀ α : ℝ, 0 < α →
    ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → NegativeEnergyAt α N M

/-- Logical reduction: the finite-system construction refutes the exact
    official proposition. This is conditional, not the final solution. -/
theorem refute_of_uniform_discrete_collapse
    (hCollapse : UniformDiscreteCollapse) : ¬ StabilityClaim := by
  rintro ⟨c₀, c₁, hc₀, hc₁, hStable⟩
  have hα : 0 < c₀ / 2 := by linarith
  have hα₀ : c₀ / 2 < c₀ := by linarith
  obtain ⟨N, hN, hAllM⟩ := hCollapse (c₀ / 2) hα
  obtain ⟨M, hM, hZ⟩ := equal_charge_bounds N N hN (c₀ / 2) c₁ hα hc₁
  obtain ⟨R, ψ, hR, hLp, hAnti, hK, hV, hNeg⟩ := hAllM M hM
  have hNonneg :=
    hStable N M N hN hM hN (c₀ / 2) R (equalCharges N M) 0
      hα hα₀ hR zero_vector_potential hZ ψ hLp hAnti hK hV
  exact (not_lt_of_ge hNonneg) hNeg

/-- Scalar minimization identity for the official resolvent-form kinetic bound. -/
theorem scalar_trial_identity (t Q : ℝ) (ht : 0 < t) (hQ : 0 ≤ Q) :
    (1 - t^2 / (t^2 + Q))^2 +
      (t^2)⁻¹ * (t^2 / (t^2 + Q))^2 * Q = Q / (t^2 + Q) := by
  have ht2 : 0 < t^2 := pow_pos ht 2
  have hd : 0 < t^2 + Q := add_pos_of_pos_of_nonneg ht2 hQ
  field_simp [ne_of_gt ht, ne_of_gt ht2, ne_of_gt hd] <;> ring

/-- The signed exchange/pair coefficient for amplitude a=1/2. -/
theorem pair_coefficient_value :
    (Real.sqrt 2 * (1/2 : ℝ) - 2 * (1/2 : ℝ)^2) /
      (1 + (1/2 : ℝ)^2) = 2 * (Real.sqrt 2 - 1) / 5 := by
  ring

theorem pair_coefficient_positive : 0 < 2 * (Real.sqrt 2 - 1) / 5 := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt (2 : ℝ) := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (by norm_num : 0 ≤ (1 : ℝ)) hs)
    nlinarith
  linarith

end PC000597

#print axioms PC000597.equal_charge_bounds
#print axioms PC000597.zero_vector_potential
#print axioms PC000597.refute_of_uniform_discrete_collapse
#print axioms PC000597.scalar_trial_identity
#print axioms PC000597.pair_coefficient_value
#print axioms PC000597.pair_coefficient_positive

namespace PC000597

/-- The sign of an injective spin assignment, extended by zero on repeated
    spin labels. Normalization is not required by the official proposition. -/
def spinSign {N : ℕ} (s : SpinConfiguration N N) : ℂ := by
  classical
  exact if h : Function.Bijective s then
    (↑(Equiv.Perm.sign (Equiv.ofBijective s h) : ℤ) : ℂ)
  else 0

theorem spinSign_comp {N : ℕ} (s : SpinConfiguration N N)
    (σ : Equiv.Perm (Fin N)) :
    spinSign (s ∘ σ) = (↑(σ.sign : ℤ) : ℂ) * spinSign s := by
  classical
  have hbij : Function.Bijective (s ∘ σ) ↔ Function.Bijective s := by
    constructor
    · intro h
      have hh := h.comp σ.symm.bijective
      have he : (s ∘ ⇑σ) ∘ ⇑σ.symm = s := by
        funext i
        simp [Function.comp_def]
      simpa only [he] using hh
    · intro h
      exact h.comp σ.bijective
  by_cases hs : Function.Bijective s
  · have hsc := hbij.mpr hs
    simp only [spinSign, dif_pos hs, dif_pos hsc]
    have he : Equiv.ofBijective (s ∘ σ) hsc =
        Equiv.ofBijective s hs * σ := by
      ext i
      rfl
    rw [he, Equiv.Perm.sign_mul]
    simp [Units.val_mul, Int.cast_mul, mul_comm]
  · have hsc : ¬ Function.Bijective (s ∘ σ) :=
      fun h => hs (hbij.mp h)
    simp only [spinSign, dif_neg hs, dif_neg hsc, mul_zero]

theorem spinSign_id (N : ℕ) :
    spinSign (fun i : Fin N => i) = 1 := by
  classical
  have h : Function.Bijective (fun i : Fin N => i) :=
    Function.bijective_id
  have he : Equiv.ofBijective (fun i : Fin N => i) h =
      (1 : Equiv.Perm (Fin N)) := by
    ext i
    rfl
  simp only [spinSign, dif_pos h]
  rw [he, Equiv.Perm.sign_one]
  norm_num

def spinLift {N : ℕ} (φ : Configuration N → ℂ) : WaveFunction N N :=
  fun x s => φ x * spinSign s

/-- Symmetric position dependence becomes exactly the official fermionic
    antisymmetry, with q=N. -/
theorem spinLift_antisymmetric {N : ℕ} (φ : Configuration N → ℂ)
    (hSymm : ∀ (σ : Equiv.Perm (Fin N)) (x : Configuration N),
      φ (x ∘ σ) = φ x) : antisymmetric (spinLift φ) := by
  intro σ
  filter_upwards [] with x
  intro s
  change φ (x ∘ σ) * spinSign (s ∘ σ) =
    (↑(σ.sign : ℤ) : ℂ) * (φ x * spinSign s)
  rw [hSymm σ x, spinSign_comp]
  ring

/-- Every spin-independent potential expectation is multiplied by a
    state-independent positive factor after the spin lift. -/
theorem spinLift_density {N : ℕ} (φ : Configuration N → ℂ)
    (x : Configuration N) :
    spinDensity (spinLift φ) x =
      ‖φ x‖^2 * ∑ s : SpinConfiguration N N, ‖spinSign s‖^2 := by
  unfold spinDensity spinLift
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [norm_mul, mul_pow]

theorem spin_factor_positive (N : ℕ) :
    0 < ∑ s : SpinConfiguration N N, ‖spinSign s‖^2 := by
  classical
  calc
    0 < (1 : ℝ) := zero_lt_one
    _ = ‖spinSign (fun i : Fin N => i)‖^2 := by simp [spinSign_id]
    _ ≤ ∑ s : SpinConfiguration N N, ‖spinSign s‖^2 :=
      Finset.single_le_sum (f := fun s : SpinConfiguration N N => ‖spinSign s‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (fun i : Fin N => i))

end PC000597

#print axioms PC000597.spinSign_comp
#print axioms PC000597.spinSign_id
#print axioms PC000597.spinLift_antisymmetric
#print axioms PC000597.spinLift_density
#print axioms PC000597.spin_factor_positive
