import Mathlib

-- Definitions transcribed verbatim from the official PC-000597 Challenge.lean.
-- The affirmative theorem with its placeholder proof is deliberately omitted.
open MeasureTheory
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace PC000597

abbrev Position := EuclideanSpace ℝ (Fin 3)
abbrev Configuration (N : ℕ) := Fin N → Position
abbrev SpinConfiguration (N q : ℕ) := Fin N → Fin q
abbrev WaveFunction (N q : ℕ) := Configuration N → SpinConfiguration N q → ℂ

abbrev TestWaveFunction (N q : ℕ) :=
  {v : WaveFunction N q // ContDiff ℝ ∞ v ∧ HasCompactSupport v}

def spinDensity {N q : ℕ} (ψ : WaveFunction N q) (x : Configuration N) : ℝ :=
  ∑ s : SpinConfiguration N q, ‖ψ x s‖ ^ 2

def squaredL2Norm {N q : ℕ} (ψ : WaveFunction N q) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (spinDensity ψ x)

def antisymmetric {N q : ℕ} (ψ : WaveFunction N q) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), ∀ᵐ x ∂(volume : Measure (Configuration N)),
    ∀ s : SpinConfiguration N q,
      ψ (x ∘ σ) (s ∘ σ) = (↑(σ.sign : ℤ) : ℂ) * ψ x s

def coulombPotential {N M : ℕ} (R : Fin M → Position) (Z : Fin M → ℝ)
    (x : Configuration N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
  - (∑ i : Fin N, ∑ a : Fin M, Z a / ‖x i - R a‖)
  + (∑ a : Fin M, ∑ b : Fin M, if a < b then Z a * Z b / ‖R a - R b‖ else 0)

def coulombIntegrand {N M q : ℕ} (R : Fin M → Position) (Z : Fin M → ℝ)
    (ψ : WaveFunction N q) (x : Configuration N) : ℝ :=
  coulombPotential R Z x * spinDensity ψ x

def locallySquareIntegrable (A : Position → Position) : Prop :=
  AEStronglyMeasurable A volume ∧ LocallyIntegrable (fun x ↦ ‖A x‖ ^ 2) volume

def covariantDerivative {N q : ℕ} (A : Position → Position) (i : Fin N) (j : Fin 3)
    (v : TestWaveFunction N q) (x : Configuration N) (s : SpinConfiguration N q) : ℂ :=
  -Complex.I * fderiv ℝ v.1 x (Pi.single i (EuclideanSpace.single j 1)) s
    + (↑(A (x i) j) : ℂ) * v.1 x s

/-- The core form of the magnetic Laplacian acting on electron i. -/
def magneticLaplacianForm {N q : ℕ} (A : Position → Position) (i : Fin N)
    (v : TestWaveFunction N q) : ℝ≥0∞ :=
  ∑ j : Fin 3, squaredL2Norm (covariantDerivative A i j v)

/-- The square-root form from the variational expression for the shifted resolvent. -/
def magneticKineticEnergy {N q : ℕ} (A : Position → Position) (i : Fin N)
    (ψ : WaveFunction N q) : ℝ≥0∞ :=
  ENNReal.ofReal (2 / Real.pi) *
    (∫⁻ t in Set.Ioi (0 : ℝ),
      ⨅ v : TestWaveFunction N q,
        squaredL2Norm (ψ - v.1) + (ENNReal.ofReal (t ^ 2))⁻¹ * magneticLaplacianForm A i v)

end PC000597

open PC000597 in
/-- Exact proposition of the official affirmative theorem; no proof is asserted. -/
def StabilityClaim : Prop :=
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (N M q : ℕ), 0 < N → 0 < M → 0 < q →
      ∀ (α : ℝ) (R : Fin M → Position) (Z : Fin M → ℝ) (A : Position → Position),
        0 < α → α < c₀ → Function.Injective R → locallySquareIntegrable A →
        (∀ a, 0 < Z a ∧ α * Z a ≤ 2 / Real.pi ∧
          (q : ℝ) * α * (Real.pi / 2 * α * Z a) ^ 2 < c₁) →
        ∀ ψ : WaveFunction N q,
          MemLp ψ 2 volume → antisymmetric ψ →
          (∀ i, magneticKineticEnergy A i ψ < ⊤) →
          Integrable (coulombIntegrand R Z ψ) volume →
          0 ≤ (∑ i : Fin N, (magneticKineticEnergy A i ψ).toReal)
            + α * (∫ x, coulombIntegrand R Z ψ x)

/- Standalone negative submission assembled from the verified proof commit 1c830cc7bb173aecaaee298b634547a5bc6825a5. The official affirmative proposition is StabilityClaim; pc597_refutation proves its negation. -/

open MeasureTheory Filter
open scoped Topology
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

namespace PC000597

/-- The zero test function is admissible on the official smooth compact core. -/
def zeroTestWaveFunction (N q : ℕ) : TestWaveFunction N q :=
  ⟨0, contDiff_const, HasCompactSupport.zero⟩

theorem squaredL2Norm_zero (N q : ℕ) :
    squaredL2Norm (0 : WaveFunction N q) = 0 := by
  simp [squaredL2Norm, spinDensity]

theorem zero_magnetic_form {N q : ℕ} (A : Position → Position) (i : Fin N) :
    magneticLaplacianForm A i (zeroTestWaveFunction N q) = 0 := by
  unfold magneticLaplacianForm
  apply Finset.sum_eq_zero
  intro j _
  have hz : covariantDerivative A i j (zeroTestWaveFunction N q) =
      (0 : WaveFunction N q) := by
    funext x s
    change -Complex.I *
        fderiv ℝ (fun _ : Configuration N => (0 : SpinConfiguration N q → ℂ)) x
          (Pi.single i (EuclideanSpace.single j 1)) s +
        (↑(A (x i) j) : ℂ) * 0 = 0
    simp
  rw [hz, squaredL2Norm_zero]

/-- Pointwise upper bound on the actual official resolvent integrand, using
    the two admissible competitors 0 and ψ. It avoids a spectral identification
    of the variational definition. -/
theorem kinetic_integrand_le_min {N q : ℕ} (A : Position → Position)
    (i : Fin N) (ψ : TestWaveFunction N q) (t : ℝ) :
    (⨅ v : TestWaveFunction N q,
      squaredL2Norm (ψ.1 - v.1) +
        (ENNReal.ofReal (t ^ 2))⁻¹ * magneticLaplacianForm A i v) ≤
      min (squaredL2Norm ψ.1)
        ((ENNReal.ofReal (t ^ 2))⁻¹ * magneticLaplacianForm A i ψ) := by
  apply le_min
  · calc
      _ ≤ squaredL2Norm (ψ.1 - (zeroTestWaveFunction N q).1) +
          (ENNReal.ofReal (t ^ 2))⁻¹ *
            magneticLaplacianForm A i (zeroTestWaveFunction N q) :=
        iInf_le _ (zeroTestWaveFunction N q)
      _ = squaredL2Norm ψ.1 := by
        rw [zero_magnetic_form]
        simp [zeroTestWaveFunction]
  · calc
      _ ≤ squaredL2Norm (ψ.1 - ψ.1) +
          (ENNReal.ofReal (t ^ 2))⁻¹ * magneticLaplacianForm A i ψ :=
        iInf_le _ ψ
      _ = _ := by rw [sub_self, squaredL2Norm_zero, zero_add]

/-- The corresponding integrated upper bound for the unchanged official
    magnetic kinetic form. The explicit integration is a separate step. -/
theorem magneticKineticEnergy_le_min_integral {N q : ℕ}
    (A : Position → Position) (i : Fin N) (ψ : TestWaveFunction N q) :
    magneticKineticEnergy A i ψ.1 ≤ ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ t in Set.Ioi (0 : ℝ), min (squaredL2Norm ψ.1)
        ((ENNReal.ofReal (t ^ 2))⁻¹ * magneticLaplacianForm A i ψ)) := by
  unfold magneticKineticEnergy
  exact mul_le_mul' le_rfl
    (lintegral_mono fun t => kinetic_integrand_le_min A i ψ t)

/-- Negative expectation yields an actual admissible negative-energy point.
    The a.e. admissibility hypothesis is where nuclear distinctness enters. -/
theorem exists_negative_on_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Ω → ℝ) (good : Ω → Prop)
    (hgood : ∀ᵐ x ∂μ, good x) (hneg : (∫ x, E x ∂μ) < 0) :
    ∃ x, good x ∧ E x < 0 := by
  by_contra! h
  have hn : ∀ᵐ x ∂μ, 0 ≤ E x :=
    hgood.mono fun x hx => h x hx
  exact (not_lt_of_ge (integral_nonneg_of_ae hn)) hneg

/-- Use the finite-M averaged energy identity (11), once its Fubini and
    independence calculations have been established. -/
theorem negative_configuration_of_averaged_energy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Ω → ℝ) (good : Ω → Prop) (hgood : ∀ᵐ x ∂μ, good x)
    (α B D : ℝ) (N M : ℕ) (hα : 0 < α) (hM : 0 < M)
    (hD : 0 ≤ D) (hB : B < 0)
    (havg : (∫ x, E x ∂μ) = B - α * (N : ℝ)^2 / (2 * (M : ℝ)) * D) :
    ∃ x, good x ∧ E x < 0 := by
  apply exists_negative_on_ae μ E good hgood
  rw [havg]
  have hm : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsub : 0 ≤ α * (N : ℝ)^2 / (2 * (M : ℝ)) * D :=
    mul_nonneg (div_nonneg (mul_nonneg hα.le (sq_nonneg _))
      (mul_nonneg (by norm_num) hm.le)) hD
  linarith

/-- Exact cancellation of the N² condensate/background terms, equation (7). -/
theorem condensate_background_identity (N m D : ℝ) :
    D / 2 * ((N-m)*(N-m-1)-2*N*(N-m)+N^2) =
      D / 2 * (m^2-(N-m)) := by ring

/-- Large finite subdivision parameter makes the leading energy negative. -/
theorem choose_subdivision (α β D T D₀ : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) (hD₀ : 0 ≤ D₀) :
    ∃ L : ℕ, 0 < L ∧ T - α * (D₀ / 2 + β * (L : ℝ) * D) < 0 := by
  have hp : 0 < α * β * D := mul_pos (mul_pos hα hβ) hD
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (T / (α * β * D)))
  have hL1 : (1 : ℝ) < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL
  have hL2 : T / (α * β * D) < (L : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hL
  have hLpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < (L : ℝ) by linarith)
  have ht : T < (L : ℝ) * (α * β * D) := (div_lt_iff₀ hp).mp hL2
  have hd : 0 ≤ α * (D₀ / 2) := mul_nonneg hα.le (by positivity)
  refine ⟨L,hLpos,?_⟩
  nlinarith only [ht,hd]

/-- Taking N to infinity is only a way to obtain a finite admissible N.
    No infinite-particle system occurs in the final counterexample. -/
theorem finite_negative_energy_of_limits (K : ℕ) (α t v : ℝ)
    (T V : ℕ → ℝ)
    (hT : Filter.Tendsto T Filter.atTop (𝓝 t))
    (hV : Filter.Tendsto V Filter.atTop (𝓝 v))
    (hneg : t + α * v < 0) :
    ∃ N : ℕ, K ≤ N ∧ 0 < N ∧ T N + α * V N < 0 := by
  have hlim : Filter.Tendsto (fun n => T n + α * V n) Filter.atTop
      (𝓝 (t + α * v)) := hT.add (tendsto_const_nhds.mul hV)
  have he : ∀ᶠ n in Filter.atTop, T n + α * V n < 0 :=
    (tendsto_order.1 hlim).2 0 hneg
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 he
  refine ⟨max (max K 1) n, ?_, ?_, hn _ (le_max_right _ _)⟩
  · exact (le_max_left K 1).trans (le_max_left _ _)
  · exact Nat.zero_lt_of_lt (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right K 1).trans (le_max_left _ _)))

end PC000597

#print axioms PC000597.squaredL2Norm_zero
#print axioms PC000597.zero_magnetic_form
#print axioms PC000597.kinetic_integrand_le_min
#print axioms PC000597.magneticKineticEnergy_le_min_integral
#print axioms PC000597.exists_negative_on_ae
#print axioms PC000597.negative_configuration_of_averaged_energy
#print axioms PC000597.condensate_background_identity
#print axioms PC000597.choose_subdivision
#print axioms PC000597.finite_negative_energy_of_limits

namespace PC000597

/-- The high-t tail of the resolvent estimate is integrable with unit mass. -/
theorem inverse_square_tail :
    (∫⁻ t : ℝ in Set.Ioi 1, (ENNReal.ofReal (t^2))⁻¹) = 1 := by
  have hInt : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ))
      (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hval : (∫ t : ℝ in Set.Ioi 1, t ^ (-2 : ℝ)) = 1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)]
    norm_num
  calc
    _ = ∫⁻ t : ℝ in Set.Ioi 1, ENNReal.ofReal (t ^ (-2 : ℝ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))] with t ht
      have hp : 0 < t := lt_trans zero_lt_one ht
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg hp.le, Real.rpow_two,
        ENNReal.ofReal_inv_of_pos (pow_pos hp 2)]
    _ = ENNReal.ofReal (∫ t : ℝ in Set.Ioi 1, t ^ (-2 : ℝ)) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal hInt
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ)))] with t ht
      exact Real.rpow_nonneg (lt_trans zero_lt_one ht).le _
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

/-- A coarse but sufficient global bound on the official kinetic integral.
    In contrast to the sharp sqrt estimate, no optimized scalar trial is
    needed. The bound is linear in the squared norm and derivative energy. -/
theorem integral_min_le_add (a Q : ℝ≥0∞) :
    (∫⁻ t : ℝ in Set.Ioi 0, min a ((ENNReal.ofReal (t^2))⁻¹ * Q)) ≤ a + Q := by
  have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 1 with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h|h)
      · exact h.1
      · exact lt_trans zero_lt_one h
  have hvol : (volume : Measure ℝ) (Set.Ioc 0 1) = 1 := by
    rw [Real.volume_Ioc]
    norm_num
  have hmeas : Measurable (fun t : ℝ => (ENNReal.ofReal (t^2))⁻¹) := by
    fun_prop
  calc
    _ ≤ (∫⁻ t : ℝ in Set.Ioc 0 1, min a ((ENNReal.ofReal (t^2))⁻¹ * Q)) +
          (∫⁻ t : ℝ in Set.Ioi 1, min a ((ENNReal.ofReal (t^2))⁻¹ * Q)) := by
      rw [hu]
      exact lintegral_union_le _ _ _
    _ ≤ (∫⁻ _ : ℝ in Set.Ioc 0 1, a) +
          (∫⁻ t : ℝ in Set.Ioi 1, (ENNReal.ofReal (t^2))⁻¹ * Q) :=
      add_le_add (lintegral_mono fun _ => min_le_left _ _)
        (lintegral_mono fun _ => min_le_right _ _)
    _ = a + Q := by
      rw [setLIntegral_const, hvol, mul_one, lintegral_mul_const Q hmeas,
        inverse_square_tail, one_mul]

theorem magneticKineticEnergy_le_linear {N q : ℕ}
    (A : Position → Position) (i : Fin N) (ψ : TestWaveFunction N q) :
    magneticKineticEnergy A i ψ.1 ≤ ENNReal.ofReal (2 / Real.pi) *
      (squaredL2Norm ψ.1 + magneticLaplacianForm A i ψ) :=
  (magneticKineticEnergy_le_min_integral A i ψ).trans
    (mul_le_mul' le_rfl (integral_min_le_add _ _))

/-- Finiteness of the actual variational kinetic form follows from the
    finite norm and the finite derivative form of a smooth trial state. -/
theorem magneticKineticEnergy_finite_of_form {N q : ℕ}
    (A : Position → Position) (i : Fin N) (ψ : TestWaveFunction N q)
    (hψ : squaredL2Norm ψ.1 < ⊤) (hQ : magneticLaplacianForm A i ψ < ⊤) :
    magneticKineticEnergy A i ψ.1 < ⊤ := by
  apply lt_of_le_of_lt (magneticKineticEnergy_le_linear A i ψ)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hψ,hQ⟩)

/-- Normalization partition function for the paired occupation coefficients.
    A subset S has weight x^|S|. -/
theorem pair_partition_function {ι : Type*} (s : Finset ι) (x : ℝ) :
    ∑ S ∈ s.powerset, x^S.card = (1+x)^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_powerset_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hsum : (∑ S ∈ s.powerset, x^(insert j S).card) =
        x * ∑ S ∈ s.powerset, x^S.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hnot : j ∉ S := fun h => hj ((Finset.mem_powerset.mp hS) h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ, mul_comm]
    rw [hsum, ih]
    ring

/-- Product weight sum of the paired trial state is exactly one.
    We normalize squared amplitudes using (1+a²)^|s|. -/
theorem pair_probability_normalized {ι : Type*} (s : Finset ι) (a : ℝ) :
    ∑ S ∈ s.powerset, (a^2)^S.card / (1+a^2)^s.card = 1 := by
  rw [← Finset.sum_div, pair_partition_function]
  exact div_self (ne_of_gt (pow_pos (by positivity) _))

/-- Inserting the distinguished excited mode multiplies its occupation
    probability weight by a². This is the exact Bernoulli marginal sum. -/
theorem pair_insert_weight {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (j : ι) (hj : j ∉ s) (a : ℝ) :
    (∑ S ∈ s.powerset, (a^2)^(insert j S).card /
      (1+a^2)^(insert j s).card) = a^2 / (1+a^2) := by
  have he : (∑ S ∈ s.powerset, (a^2)^(insert j S).card) =
      a^2 * (1+a^2)^s.card := by
    rw [← pair_partition_function s (a^2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hnot : j ∉ S := fun h => hj ((Finset.mem_powerset.mp hS) h)
    rw [Finset.card_insert_of_notMem hnot, pow_succ, mul_comm]
  rw [← Finset.sum_div, he, Finset.card_insert_of_notMem hj, pow_succ]
  have h : 0 < 1+a^2 := by positivity
  field_simp [ne_of_gt h, ne_of_gt (pow_pos h s.card)] <;> simp only [pow_succ] <;> ring

/-- Unnormalized adjacent-pair amplitude product, with the denominator
    coming from the two square-root normalization factors in (2).
    This yields the exact coefficient -a/(1+a²) in equation (8). -/
theorem pair_adjacent_amplitude_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (j : ι) (hj : j ∉ s) (a : ℝ) :
    (∑ S ∈ s.powerset, (-a)^(insert j S).card * (-a)^S.card /
      (1+a^2)^(insert j s).card) = -a / (1+a^2) := by
  have he : (∑ S ∈ s.powerset, (-a)^(insert j S).card * (-a)^S.card) =
      -a * (1+a^2)^s.card := by
    rw [← pair_partition_function s (a^2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hnot : j ∉ S := fun h => hj ((Finset.mem_powerset.mp hS) h)
    rw [Finset.card_insert_of_notMem hnot, pow_succ]
    have hsq : (-a)^S.card * (-a)^S.card = (a^2)^S.card := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      (-a)^S.card * (-a) * (-a)^S.card =
          -a * ((-a)^S.card * (-a)^S.card) := by ring
      _ = _ := by rw [hsq]
  rw [← Finset.sum_div, he, Finset.card_insert_of_notMem hj, pow_succ]
  have h : 0 < 1+a^2 := by positivity
  field_simp [ne_of_gt h, ne_of_gt (pow_pos h s.card)] <;> simp only [pow_succ] <;> ring

end PC000597

#print axioms PC000597.inverse_square_tail
#print axioms PC000597.integral_min_le_add
#print axioms PC000597.magneticKineticEnergy_le_linear
#print axioms PC000597.magneticKineticEnergy_finite_of_form
#print axioms PC000597.pair_partition_function
#print axioms PC000597.pair_probability_normalized
#print axioms PC000597.pair_insert_weight
#print axioms PC000597.pair_adjacent_amplitude_sum

namespace PC000597

open ProbabilityTheory

/-- Independent sampling of M nuclei from a probability law on R³. -/
def nuclearLaw (M : ℕ) (ν : Measure Position) :
    Measure (Fin M → Position) :=
  Measure.pi (fun _ : Fin M => ν)

instance nuclearLaw_isProbability (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (nuclearLaw M ν) := by
  unfold nuclearLaw
  infer_instance

/-- One-coordinate marginal of the nuclear sampling law. -/
theorem nuclearLaw_marginal (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a : Fin M) :
    (nuclearLaw M ν).map (fun R => R a) = ν := by
  exact (measurePreserving_eval (fun _ : Fin M => ν) a).map_eq

/-- Distinct coordinates have the actual product marginal, not merely
    matching first and second moments. -/
theorem nuclearLaw_pair_marginal (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a b : Fin M) (hab : a ≠ b) :
    (nuclearLaw M ν).map (fun R => (R a,R b)) = ν.prod ν := by
  have hInd : iIndepFun
      (fun (i : Fin M) (R : Fin M → Position) => R i) (nuclearLaw M ν) := by
    unfold nuclearLaw
    exact iIndepFun_pi (X := fun _ : Fin M => id)
      (fun _ => aemeasurable_id)
  have ha : AEMeasurable (fun R : Fin M → Position => R a)
      (nuclearLaw M ν) := (measurable_pi_apply a).aemeasurable
  have hb : AEMeasurable (fun R : Fin M → Position => R b)
      (nuclearLaw M ν) := (measurable_pi_apply b).aemeasurable
  rw [(hInd.indepFun hab).map_prod_eq_prod_map_map ha hb,
    nuclearLaw_marginal, nuclearLaw_marginal]

/-- With an atomless nuclear sampling law, every finite list of sampled
    positions is pairwise distinct almost surely. -/
theorem nuclearLaw_ae_injective (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ R ∂(nuclearLaw M ν), Function.Injective R := by
  have hs : MeasurableSet {z : Position × Position | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hprod : ∀ᵐ z ∂ν.prod ν, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
    exact Filter.Eventually.of_forall (fun x =>
      (ν.ae_ne x).mono (fun y hy => Ne.symm hy))
  have hpair (a b : Fin M) (hab : a ≠ b) :
      ∀ᵐ R ∂(nuclearLaw M ν), R a ≠ R b := by
    have hm : Measurable (fun R : Fin M → Position => (R a,R b)) := by
      fun_prop
    apply (ae_map_iff hm.aemeasurable hs).1
    rw [nuclearLaw_pair_marginal M ν a b hab]
    exact hprod
  have hall : ∀ᵐ R ∂(nuclearLaw M ν),
      ∀ a b : Fin M, a ≠ b → R a ≠ R b := by
    apply Filter.eventually_all.2
    intro a
    apply Filter.eventually_all.2
    intro b
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => False.elim (h hab)
    · exact (hpair a b hab).mono fun _ h _ => h
  exact hall.mono fun R h a b he =>
    Classical.byContradiction fun hab => h a b hab he

/-- One-nucleus expectation, for any measurable real potential. -/
theorem nuclearLaw_integral_one (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a : Fin M) (f : Position → ℝ)
    (hf : Measurable f) :
    (∫ R, f (R a) ∂(nuclearLaw M ν)) = ∫ x, f x ∂ν := by
  have hm : Measurable (fun R : Fin M → Position => R a) :=
    measurable_pi_apply a
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    nuclearLaw_marginal]

/-- Pair interaction expectation, specializing the preceding law
    to the inverse-distance kernel gives the required Coulomb integral. -/
theorem nuclearLaw_integral_pair (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a b : Fin M) (hab : a ≠ b)
    (f : Position × Position → ℝ) (hf : Measurable f) :
    (∫ R, f (R a,R b) ∂(nuclearLaw M ν)) = ∫ z, f z ∂ν.prod ν := by
  have hm : Measurable (fun R : Fin M → Position => (R a,R b)) := by
    fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
    nuclearLaw_pair_marginal M ν a b hab]

/-- The missing diagonal term in the discrete nuclear self-energy is
    exactly N²/(2M), not an asymptotic estimate. -/
theorem nuclear_self_energy_correction (N M D : ℝ) (hM : 0 < M) :
    M*(M-1)/2 * (N/M)^2 * D =
      N^2/2*D - N^2/(2*M)*D := by
  field_simp [ne_of_gt hM] <;> ring

end PC000597

#print axioms PC000597.nuclearLaw_marginal
#print axioms PC000597.nuclearLaw_pair_marginal
#print axioms PC000597.nuclearLaw_ae_injective
#print axioms PC000597.nuclearLaw_integral_one
#print axioms PC000597.nuclearLaw_integral_pair
#print axioms PC000597.nuclear_self_energy_correction

namespace PC000597

/-- Actual spatial tensor wave function, not an abstract vector of occupation
    coefficients. The orbitals are real; complexification is used at the spin lift. -/
def orbitalTensor {N : ℕ} {ι : Type*} (u : ι → Position → ℝ)
    (a : Fin N → ι) (x : Configuration N) : ℝ :=
  ∏ i, u (a i) (x i)

/-- Exact matrix element of two unsymmetrized spatial product wave functions. -/
theorem orbitalTensor_overlap {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a b : Fin N → ι) :
    (∫ x, orbitalTensor u a x * orbitalTensor u b x) =
      ∏ i, ∫ y, u (a i) y * u (b i) y := by
  simp_rw [orbitalTensor, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod
    (fun (i : Fin N) (y : Position) => u (a i) y * u (b i) y)

/-- When the one-particle orbitals are orthonormal, the actual tensor
    wave functions have Kronecker-delta Gram matrix. -/
theorem orbitalTensor_orthonormal {N : ℕ} {ι : Type*} [DecidableEq ι]
    (u : ι → Position → ℝ)
    (horth : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0)
    (a b : Fin N → ι) :
    (∫ x, orbitalTensor u a x * orbitalTensor u b x) =
      if a = b then 1 else 0 := by
  classical
  rw [orbitalTensor_overlap]
  simp_rw [horth]
  by_cases h : a = b
  · subst b
    simp
  · have hne : ∃ i, a i ≠ b i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hne
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The product wave functions and their pair overlaps are integrable under
    the explicit one-body integrability hypotheses. -/
theorem orbitalTensor_product_integrable {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a b : Fin N → ι)
    (h : ∀ j k, Integrable (fun y => u j y * u k y) volume) :
    Integrable (fun x => orbitalTensor u a x * orbitalTensor u b x) volume := by
  simp_rw [orbitalTensor, ← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i => h (a i) (b i))

/-- A one-body potential inserted at a specified electron coordinate has a
    factored matrix element, with no abstract Fock-space assumptions. -/
theorem orbitalTensor_onebody {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a b : Fin N → ι) (i : Fin N)
    (V : Position → ℝ) :
    (∫ x, (V (x i)) * orbitalTensor u a x * orbitalTensor u b x) =
      ∏ j, ∫ y, (if j = i then V y else 1) * (u (a j) y * u (b j) y) := by
  let f : (Fin N) → Position → ℝ := fun j y =>
    (if j = i then V y else 1) * (u (a j) y * u (b j) y)
  have he (x : Configuration N) :
      V (x i) * orbitalTensor u a x * orbitalTensor u b x =
        ∏ j, f j (x j) := by
    simp only [f, Finset.prod_mul_distrib, orbitalTensor]
    have hv : (∏ j : Fin N, if j = i then V (x j) else 1) = V (x i) := by
      classical
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [hv]
    ring
  simp_rw [he]
  exact integral_fintype_prod_volume_eq_prod f

/-- Symmetrized actual tensor wave function. We keep the permutation sum
    unnormalized until the occupation multiplicity has been calculated. -/
def symmetrizedTensor {N : ℕ} {ι : Type*} (u : ι → Position → ℝ)
    (a : Fin N → ι) (x : Configuration N) : ℝ :=
  ∑ σ : Equiv.Perm (Fin N), ∏ i, u (a i) (x (σ i))

theorem symmetrizedTensor_symmetric {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a : Fin N → ι)
    (τ : Equiv.Perm (Fin N)) (x : Configuration N) :
    symmetrizedTensor u a (x ∘ τ) = symmetrizedTensor u a x := by
  unfold symmetrizedTensor
  let F : Equiv.Perm (Fin N) → ℝ :=
    fun σ => ∏ i, u (a i) (x (σ i))
  change (∑ σ, F (τ * σ)) = ∑ σ, F σ
  exact Equiv.sum_comp (Equiv.mulLeft τ) F

/-- Finite superpositions of symmetrized tensors are genuine symmetric
    spatial wave functions. -/
def tensorSuperposition {N : ℕ} {ι κ : Type*} (u : ι → Position → ℝ)
    (s : Finset κ) (a : κ → Fin N → ι) (c : κ → ℝ)
    (x : Configuration N) : ℝ :=
  ∑ j ∈ s, c j * symmetrizedTensor u (a j) x

theorem tensorSuperposition_symmetric {N : ℕ} {ι κ : Type*}
    (u : ι → Position → ℝ) (s : Finset κ) (a : κ → Fin N → ι) (c : κ → ℝ)
    (τ : Equiv.Perm (Fin N)) (x : Configuration N) :
    tensorSuperposition u s a c (x ∘ τ) = tensorSuperposition u s a c x := by
  simp only [tensorSuperposition, symmetrizedTensor_symmetric]

/-- The concrete spatial tensor superposition embeds into the official
    antisymmetric wave-function space. -/
theorem tensorSuperposition_spin_antisymmetric {N : ℕ} {ι κ : Type*}
    (u : ι → Position → ℝ) (s : Finset κ) (a : κ → Fin N → ι) (c : κ → ℝ) :
    antisymmetric (spinLift (fun x => (tensorSuperposition u s a c x : ℂ))) := by
  apply spinLift_antisymmetric
  intro τ x
  rw [tensorSuperposition_symmetric]

/-- Smoothness of the explicit products, permutation sums and superpositions. -/
theorem orbitalTensor_contDiff {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a : Fin N → ι)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    ContDiff ℝ ∞ (orbitalTensor u a) := by
  unfold orbitalTensor
  fun_prop

theorem symmetrizedTensor_contDiff {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a : Fin N → ι)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    ContDiff ℝ ∞ (symmetrizedTensor u a) := by
  unfold symmetrizedTensor
  fun_prop

theorem tensorSuperposition_contDiff {N : ℕ} {ι κ : Type*}
    (u : ι → Position → ℝ) (s : Finset κ) (a : κ → Fin N → ι) (c : κ → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    ContDiff ℝ ∞ (tensorSuperposition u s a c) := by
  unfold tensorSuperposition
  have h : ∀ j, ContDiff ℝ ∞ (symmetrizedTensor u (a j)) :=
    fun j => symmetrizedTensor_contDiff u (a j) hu
  fun_prop

end PC000597

#print axioms PC000597.orbitalTensor_overlap
#print axioms PC000597.orbitalTensor_orthonormal
#print axioms PC000597.orbitalTensor_product_integrable
#print axioms PC000597.orbitalTensor_onebody
#print axioms PC000597.symmetrizedTensor_symmetric
#print axioms PC000597.tensorSuperposition_symmetric
#print axioms PC000597.tensorSuperposition_spin_antisymmetric
#print axioms PC000597.orbitalTensor_contDiff
#print axioms PC000597.symmetrizedTensor_contDiff
#print axioms PC000597.tensorSuperposition_contDiff

namespace PC000597

/-- The tensor Gram matrix identifies ordinary coefficient vectors with
    their actual spatial wave functions. We use all distinct assignments
    rather than summing repeated permutations. -/
def linearTensor {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (x : Configuration N) : ℝ :=
  ∑ a : Fin N → ι, c a * orbitalTensor u a x

theorem linearTensor_overlap {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (c d : (Fin N → ι) → ℝ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x, linearTensor u c x * linearTensor u d x) = ∑ a, c a * d a := by
  classical
  let f (a b : Fin N → ι) (x : Configuration N) : ℝ :=
    (c a * d b) * (orbitalTensor u a x * orbitalTensor u b x)
  have hf (a b : Fin N → ι) : Integrable (f a b) volume :=
    (orbitalTensor_product_integrable u a b hi).const_mul _
  have he (x : Configuration N) :
      linearTensor u c x * linearTensor u d x = ∑ a, ∑ b, f a b x := by
    unfold linearTensor
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [f]
    ring
  calc
    _ = ∫ x, ∑ a, ∑ b, f a b x := by simp_rw [he]
    _ = ∑ a, ∫ x, ∑ b, f a b x := by
      apply integral_finsetSum
      intro a _
      exact integrable_finsetSum _ fun b _ => hf a b
    _ = ∑ a, ∑ b, ∫ x, f a b x := by
      apply Finset.sum_congr rfl
      intro a _
      exact integral_finsetSum _ fun b _ => hf a b
    _ = ∑ a, ∑ b, (c a * d b) * (if a = b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [f]
      rw [integral_const_mul, orbitalTensor_orthonormal u ho]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

/-- Symmetry follows from permutation-invariance of the finite assignment
    coefficients, independently of the analytic properties of the orbitals. -/
theorem linearTensor_symmetric {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (hc : ∀ (a : Fin N → ι) (σ : Equiv.Perm (Fin N)), c (a ∘ σ) = c a)
    (τ : Equiv.Perm (Fin N)) (x : Configuration N) :
    linearTensor u c (x ∘ τ) = linearTensor u c x := by
  classical
  let e : (Fin N → ι) ≃ (Fin N → ι) :=
    { toFun := fun a => a ∘ τ.symm
      invFun := fun a => a ∘ τ
      left_inv := by intro a; funext i; simp [Function.comp_def]
      right_inv := by intro a; funext i; simp [Function.comp_def] }
  have ht (a : Fin N → ι) :
      orbitalTensor u a (x ∘ τ) = orbitalTensor u (e a) x := by
    unfold orbitalTensor
    let F : Fin N → ℝ := fun i => u (a (τ.symm i)) (x i)
    calc
      _ = ∏ i, F (τ i) := by simp [F, Function.comp_def]
      _ = ∏ i, F i := Equiv.prod_comp τ F
      _ = _ := rfl
  unfold linearTensor
  simp_rw [ht]
  calc
    _ = ∑ a, c (e a) * orbitalTensor u (e a) x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show c (e a) = c a from hc a τ.symm]
    _ = _ := Equiv.sum_comp e (fun a => c a * orbitalTensor u a x)

/-- Count the occupation of each orbital in an assignment. -/
def occupationCount {N : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin N → ι) (j : ι) : ℕ :=
  (Finset.univ.filter (fun i => a i = j)).card

theorem occupationCount_comp {N : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin N → ι) (σ : Equiv.Perm (Fin N)) (j : ι) :
    occupationCount (a ∘ σ) j = occupationCount a j := by
  classical
  unfold occupationCount
  -- Use a natural-number cardinality bijection, avoiding coercions in sum_boole.
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ k _ he
    exact σ.injective he
  · intro k hk
    refine ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply k⟩
    simpa [Function.comp_def] using (Finset.mem_filter.mp hk).2

/-- The coefficient vector for an occupation state, with no repeated
    assignments. Normalization uses the actual finite number of assignments. -/
def occupationWeight {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (a : Fin N → ι) : ℝ :=
  if (fun j => occupationCount a j) = n then 1 else 0

theorem occupationWeight_comp {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (a : Fin N → ι) (σ : Equiv.Perm (Fin N)) :
    occupationWeight n (a ∘ σ) = occupationWeight n a := by
  unfold occupationWeight
  have he : (fun j => occupationCount (a ∘ σ) j) =
      (fun j => occupationCount a j) := funext (occupationCount_comp a σ)
  rw [he]

def occupationMultiplicity {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) : ℝ :=
  ∑ a : Fin N → ι, occupationWeight n a

def occupationVector {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (n : ι → ℕ) (x : Configuration N) : ℝ :=
  linearTensor u (fun a => occupationWeight n a /
    Real.sqrt (occupationMultiplicity (N := N) n)) x

theorem occupationVector_symmetric {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (n : ι → ℕ)
    (σ : Equiv.Perm (Fin N)) (x : Configuration N) :
    occupationVector u n (x ∘ σ) = occupationVector u n x := by
  unfold occupationVector
  apply linearTensor_symmetric
  intro a τ
  rw [occupationWeight_comp]

/-- An occupied sector represented by at least one assignment has a
    strictly positive multiplicity, so its square-root normalization is valid. -/
theorem occupationMultiplicity_pos {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (a : Fin N → ι) (ha : (fun j => occupationCount a j) = n) :
    0 < occupationMultiplicity (N := N) n := by
  classical
  unfold occupationMultiplicity
  have hw : occupationWeight n a = 1 := by simp [occupationWeight, ha]
  have hn (b : Fin N → ι) : 0 ≤ occupationWeight n b := by
    unfold occupationWeight
    split <;> norm_num
  exact lt_of_lt_of_le (by rw [hw]; norm_num)
    (Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ a))

/-- The normalized occupation vectors have norm one and distinct
    occupation sectors are orthogonal, as actual configuration-space integrals. -/
theorem occupationVector_overlap {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (n m : ι → ℕ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0)
    (hn : 0 < occupationMultiplicity (N := N) n)
    (hm : 0 < occupationMultiplicity (N := N) m) :
    (∫ x : Configuration N, occupationVector u n x * occupationVector u m x) =
      if n = m then 1 else 0 := by
  classical
  unfold occupationVector
  rw [linearTensor_overlap u _ _ hi ho]
  by_cases he : n = m
  · subst m
    rw [if_pos rfl]
    have hterm (a : Fin N → ι) :
        (occupationWeight n a / Real.sqrt (occupationMultiplicity (N := N) n)) *
          (occupationWeight n a / Real.sqrt (occupationMultiplicity (N := N) n)) =
          occupationWeight n a / occupationMultiplicity (N := N) n := by
      have hs : Real.sqrt (occupationMultiplicity (N := N) n) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.2 hn)
      rw [div_mul_div_comm, ← pow_two (Real.sqrt (occupationMultiplicity (N := N) n)), Real.sq_sqrt hn.le]
      by_cases h : (fun j => occupationCount a j) = n <;>
        simp only [occupationWeight, h, if_true, if_false, one_mul, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_div]
    change occupationMultiplicity (N := N) n / occupationMultiplicity (N := N) n = 1
    exact div_self (ne_of_gt hn)
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : (fun j => occupationCount a j) = n
    · have h' : (fun j => occupationCount a j) ≠ m := by
        intro hh
        exact he (h.symm.trans hh)
      have hz : occupationWeight m a = 0 := if_neg h'
      rw [hz, zero_div, mul_zero]
    · have hz : occupationWeight n a = 0 := if_neg h
      rw [hz, zero_div, zero_mul]

end PC000597

#print axioms PC000597.linearTensor_overlap
#print axioms PC000597.linearTensor_symmetric
#print axioms PC000597.occupationCount_comp
#print axioms PC000597.occupationWeight_comp
#print axioms PC000597.occupationVector_symmetric
#print axioms PC000597.occupationMultiplicity_pos
#print axioms PC000597.occupationVector_overlap

namespace PC000597

/-- Fubini factorization for a two-coordinate interaction and arbitrary
    remaining independent one-coordinate factors. No approximation of the
    interaction kernel is made in this identity. -/
theorem pairKernel_product_integral (n : ℕ)
    (H : Position × Position → ℝ) (g : Fin n → Position → ℝ) :
    (∫ x : Configuration (n+2),
      H (x 0, x (Fin.succ (0 : Fin (n+1)))) *
        ∏ i : Fin n, g i (x i.succ.succ)) =
    (∫ z : Position × Position, H z ∂(volume.prod volume)) *
      ∏ i : Fin n, ∫ y, g i y := by
  let e₁ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+2) => Position) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+1) => Position) 0
  let e₃ := MeasurableEquiv.prodCongr
    (MeasurableEquiv.refl Position) e₂
  have h₁ : MeasurePreserving e₁ :=
    volume_preserving_piFinSuccAbove _ _
  have h₂ : MeasurePreserving e₂ :=
    volume_preserving_piFinSuccAbove _ _
  have h₃ : MeasurePreserving e₃ :=
    MeasurePreserving.prod (MeasurePreserving.id volume) h₂
  let e₄ : (Position × Position) × Configuration n ≃ᵐ
      Position × (Position × Configuration n) := MeasurableEquiv.prodAssoc
  have h₄ : MeasurePreserving e₄ :=
    measurePreserving_prodAssoc volume volume volume
  calc
    _ = ∫ z : Position × Configuration (n+1),
      H (z.1, z.2 0) * ∏ i : Fin n, g i (z.2 i.succ) := by
        rw [← h₁.symm.integral_comp']
        simp [e₁, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
    _ = ∫ z : Position × (Position × Configuration n),
      H (z.1, z.2.1) * ∏ i : Fin n, g i (z.2.2 i) := by
        rw [← h₃.symm.integral_comp']
        apply integral_congr_ae
        filter_upwards [] with z
        change H (z.1, (e₂.symm z.2) 0) * (∏ i : Fin n, g i ((e₂.symm z.2) i.succ)) = _
        simp [e₂, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ]
    _ = ∫ z : (Position × Position) × Configuration n,
      H z.1 * ∏ i : Fin n, g i (z.2 i) := by
        rw [← h₄.integral_comp']
        rfl
    _ = (∫ z : Position × Position, H z ∂(volume.prod volume)) *
        (∫ x : Configuration n, ∏ i : Fin n, g i (x i)) := by
        exact integral_prod_mul H (fun x : Configuration n => ∏ i, g i (x i))
    _ = _ := by rw [integral_fintype_prod_volume_eq_prod g]

/-- Actual two-body kernel matrix element of product orbitals. The remaining
    electron coordinates contribute their one-body overlaps. In particular,
    take W(x,y)=|x-y|⁻¹ for the official Coulomb interaction. -/
theorem orbitalTensor_twobody (n : ℕ) {ι : Type*}
    (u : ι → Position → ℝ) (a b : Fin (n+2) → ι)
    (W : Position × Position → ℝ) :
    (∫ x, W (x 0, x (Fin.succ (0 : Fin (n+1)))) *
      orbitalTensor u a x * orbitalTensor u b x) =
    (∫ z : Position × Position,
      W z * (u (a 0) z.1 * u (b 0) z.1) *
        (u (a (Fin.succ (0 : Fin (n+1)))) z.2 *
          u (b (Fin.succ (0 : Fin (n+1)))) z.2) ∂(volume.prod volume)) *
      ∏ i : Fin n, ∫ y, u (a i.succ.succ) y * u (b i.succ.succ) y := by
  let H : Position × Position → ℝ := fun z =>
    W z * (u (a 0) z.1 * u (b 0) z.1) *
      (u (a (Fin.succ (0 : Fin (n+1)))) z.2 *
        u (b (Fin.succ (0 : Fin (n+1)))) z.2)
  let g : Fin n → Position → ℝ :=
    fun i y => u (a i.succ.succ) y * u (b i.succ.succ) y
  have he (x : Configuration (n+2)) :
      W (x 0, x (Fin.succ (0 : Fin (n+1)))) *
        orbitalTensor u a x * orbitalTensor u b x =
      H (x 0, x (Fin.succ (0 : Fin (n+1)))) *
        ∏ i : Fin n, g i (x i.succ.succ) := by
    unfold orbitalTensor
    rw [mul_assoc, ← Finset.prod_mul_distrib, Fin.prod_univ_succ, Fin.prod_univ_succ]
    dsimp [H,g]
    ring
  simp_rw [he]
  exact pairKernel_product_integral n H g

/-- Orthogonality forces all spectator orbital assignments to agree:
    this is the selection rule behind the two-particle occupation calculation. -/
theorem orbitalTensor_twobody_selection (n : ℕ) {ι : Type*} [DecidableEq ι]
    (u : ι → Position → ℝ) (a b : Fin (n+2) → ι)
    (W : Position × Position → ℝ)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0)
    (i : Fin n) (hi : a i.succ.succ ≠ b i.succ.succ) :
    (∫ x, W (x 0, x (Fin.succ (0 : Fin (n+1)))) *
      orbitalTensor u a x * orbitalTensor u b x) = 0 := by
  rw [orbitalTensor_twobody]
  have hz : (∏ j : Fin n, ∫ y, u (a j.succ.succ) y * u (b j.succ.succ) y) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [ho, if_neg hi]
  rw [hz, mul_zero]

end PC000597

#print axioms PC000597.pairKernel_product_integral
#print axioms PC000597.orbitalTensor_twobody
#print axioms PC000597.orbitalTensor_twobody_selection

namespace PC000597

/-- Finite tensor combinations vanish whenever even one particle lies
    outside the common compact orbital support. -/
theorem linearTensor_zero_outside {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (K : Set Position)
    (hu : ∀ j x, x ∉ K → u j x = 0)
    (x : Configuration N) (hx : x ∉ Set.univ.pi (fun _ : Fin N => K)) :
    linearTensor u c x = 0 := by
  classical
  have he : ∃ i : Fin N, x i ∉ K := by
    by_contra! h
    apply hx
    exact fun i _ => h i
  obtain ⟨i,hi⟩ := he
  unfold linearTensor
  apply Finset.sum_eq_zero
  intro a _
  have hz : orbitalTensor u a x = 0 := by
    unfold orbitalTensor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hu (a i) (x i) hi)
  rw [hz,mul_zero]

theorem linearTensor_hasCompactSupport {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (K : Set Position) (hK : IsCompact K)
    (hu : ∀ j x, x ∉ K → u j x = 0) :
    HasCompactSupport (linearTensor u c) := by
  apply HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin N => hK)
  intro x hx
  exact linearTensor_zero_outside u c K hu x hx

theorem linearTensor_contDiff {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) :
    ContDiff ℝ ∞ (linearTensor u c) := by
  have h : ∀ a : Fin N → ι, ContDiff ℝ ∞ (orbitalTensor u a) :=
    fun a => orbitalTensor_contDiff u a hu
  unfold linearTensor
  fun_prop

/-- Smoothness of the spin lift as a map into the finite spin-function space. -/
theorem spinLift_contDiff {N : ℕ} (φ : Configuration N → ℂ)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (spinLift φ) := by
  apply contDiff_pi.2
  intro s
  change ContDiff ℝ ∞ (fun x => φ x * spinSign s)
  fun_prop

/-- The actual antisymmetric tensor state belongs to the official compact
    smooth core, and hence to the required L² space. -/
def linearTensor_testWaveFunction {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (K : Set Position) (hK : IsCompact K)
    (hu : ∀ j x, x ∉ K → u j x = 0)
    (hs : ∀ j, ContDiff ℝ ∞ (u j)) : TestWaveFunction N N := by
  refine ⟨spinLift (fun x => (linearTensor u c x : ℂ)), ?_, ?_⟩
  · apply spinLift_contDiff
    have hh := linearTensor_contDiff u c hs
    exact Complex.ofRealCLM.contDiff.comp hh
  · apply HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin N => hK)
    intro x hx
    have hz := linearTensor_zero_outside u c K hu x hx
    funext s
    simp [spinLift,hz]

theorem testWaveFunction_memLp {N q : ℕ} (ψ : TestWaveFunction N q) :
    MemLp ψ.1 2 volume :=
  ψ.2.1.continuous.memLp_of_hasCompactSupport ψ.2.2

theorem linearTensor_testWaveFunction_antisymmetric
    {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin N → ι) → ℝ)
    (K : Set Position) (hK : IsCompact K)
    (hu : ∀ j x, x ∉ K → u j x = 0)
    (hs : ∀ j, ContDiff ℝ ∞ (u j))
    (hc : ∀ (a : Fin N → ι) (σ : Equiv.Perm (Fin N)), c (a ∘ σ) = c a) :
    antisymmetric (linearTensor_testWaveFunction u c K hK hu hs).1 := by
  change antisymmetric (spinLift (fun x => (linearTensor u c x : ℂ)))
  apply spinLift_antisymmetric
  intro σ x
  rw [linearTensor_symmetric u c hc]

end PC000597

#print axioms PC000597.linearTensor_zero_outside
#print axioms PC000597.linearTensor_hasCompactSupport
#print axioms PC000597.linearTensor_contDiff
#print axioms PC000597.spinLift_contDiff
#print axioms PC000597.linearTensor_testWaveFunction
#print axioms PC000597.testWaveFunction_memLp
#print axioms PC000597.linearTensor_testWaveFunction_antisymmetric

namespace PC000597

/-- Count the occupation in terms of indicator functions, now with the
    real-valued cast fixed explicitly. -/
theorem occupationCount_real_sum {N : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin N → ι) (j : ι) :
    (occupationCount a j : ℝ) = ∑ i : Fin N, if a i = j then 1 else 0 := by
  unfold occupationCount
  exact (Finset.sum_boole (R := ℝ) (fun i : Fin N => a i = j) Finset.univ).symm

/-- Adding an electron in orbital r increments precisely that occupation. -/
theorem occupationCount_cons {N : ℕ} {ι : Type*} [DecidableEq ι]
    (r : ι) (a : Fin N → ι) (j : ι) :
    occupationCount (Fin.cons r a) j =
      occupationCount a j + if r = j then 1 else 0 := by
  have h₁ := occupationCount_real_sum (Fin.cons r a) j
  have h₂ := occupationCount_real_sum a j
  rw [Fin.sum_univ_succ] at h₁
  simp only [Fin.cons_zero, Fin.cons_succ] at h₁
  by_cases h : r = j
  · subst r
    simp only [if_true] at h₁ ⊢
    exact_mod_cast (show (occupationCount (Fin.cons j a) j : ℝ) =
      (occupationCount a j : ℝ) + 1 by linarith)
  · simp only [h, if_false, zero_add, add_zero] at h₁ ⊢
    exact_mod_cast (h₁.trans h₂.symm)

/-- Removing one specified particle changes the required occupation vector
    by one unit in its orbital. -/
def removeOccupation {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (r : ι) : ι → ℕ :=
  fun j => n j - if r = j then 1 else 0

theorem occupationWeight_cons {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) (a : Fin N → ι) :
    occupationWeight n (Fin.cons r a) =
      if 0 < n r then occupationWeight (removeOccupation n r) a else 0 := by
  classical
  unfold occupationWeight
  by_cases hr : 0 < n r
  · rw [if_pos hr]
    have he : (fun j => occupationCount (Fin.cons r a) j) = n ↔
        (fun j => occupationCount a j) = removeOccupation n r := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        rw [occupationCount_cons] at hj
        unfold removeOccupation
        omega
      · intro h
        funext j
        have hj := congrFun h j
        rw [occupationCount_cons]
        unfold removeOccupation at hj
        by_cases heq : r = j
        · subst j
          simp only [if_true] at hj ⊢
          omega
        · simp [heq] at hj ⊢
          exact hj
    rw [if_congr he rfl rfl]
  · rw [if_neg hr]
    apply if_neg
    intro h
    have h' := congrFun h r
    rw [occupationCount_cons] at h'
    simp at h'
    omega

/-- The contribution of all assignments with the first orbital fixed. -/
def headMultiplicity {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) : ℝ :=
  ∑ a : Fin N → ι, occupationWeight n (Fin.cons r a)

theorem headMultiplicity_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) :
    headMultiplicity (N := N) n r =
      if 0 < n r then occupationMultiplicity (N := N) (removeOccupation n r) else 0 := by
  unfold headMultiplicity
  simp_rw [occupationWeight_cons]
  by_cases h : 0 < n r <;> simp [h, occupationMultiplicity]

/-- The exact multiplicity recursion for a fixed pair of orbitals. -/
theorem pair_headMultiplicity_eq {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r s : ι) :
    (∑ a : Fin N → ι, occupationWeight n (Fin.cons r (Fin.cons s a))) =
      if 0 < n r ∧ 0 < removeOccupation n r s then
        occupationMultiplicity (N := N) (removeOccupation (removeOccupation n r) s)
      else 0 := by
  simp_rw [occupationWeight_cons]
  by_cases hr : 0 < n r <;>
    by_cases hs : 0 < removeOccupation n r s <;>
    simp [hr, hs, occupationMultiplicity]

/-- Exact finite reduced two-body coefficient, obtained by summing over the
    common spectator assignment (not an assumed creation-operator rule). -/
def pairReducedCoefficient {N : ℕ} {ι : Type*} [Fintype ι]
    (c d : (Fin (N+2) → ι) → ℝ) (r s t w : ι) : ℝ :=
  ∑ a : Fin N → ι,
    c (Fin.cons r (Fin.cons s a)) * d (Fin.cons t (Fin.cons w a))

/-- If the two removed occupations leave distinct spectator occupation
    vectors, the reduced two-body coefficient vanishes. -/
theorem pairReducedCoefficient_occupation_selection
    {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s t w : ι)
    (hne : removeOccupation (removeOccupation n r) s ≠
      removeOccupation (removeOccupation m t) w) :
    pairReducedCoefficient (N := N)
      (fun a => occupationWeight n a)
      (fun a => occupationWeight m a) r s t w = 0 := by
  classical
  unfold pairReducedCoefficient
  apply Finset.sum_eq_zero
  intro a _
  simp only [occupationWeight_cons]
  split_ifs with hr hs ht hw
  all_goals try simp
  let p := removeOccupation (removeOccupation n r) s
  let q := removeOccupation (removeOccupation m t) w
  change occupationWeight p a = 0 ∨ occupationWeight q a = 0
  by_cases h : (fun j => occupationCount a j) = p
  · have h' : (fun j => occupationCount a j) ≠ q := by
      intro hh
      exact hne (h.symm.trans hh)
    have hz : occupationWeight q a = 0 := if_neg h'
    exact Or.inr hz
  · have hz : occupationWeight p a = 0 := if_neg h
    exact Or.inl hz

/-- If the spectator occupations coincide, the unnormalized matrix element
    is exactly their multiplicity, rather than an independent hypothesis. -/
theorem pairReducedCoefficient_occupation_match
    {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s t w : ι)
    (hr : 0 < n r) (hs : 0 < removeOccupation n r s)
    (ht : 0 < m t) (hw : 0 < removeOccupation m t w)
    (he : removeOccupation (removeOccupation n r) s =
      removeOccupation (removeOccupation m t) w) :
    pairReducedCoefficient (N := N)
      (fun a => occupationWeight n a)
      (fun a => occupationWeight m a) r s t w =
      occupationMultiplicity (N := N) (removeOccupation (removeOccupation n r) s) := by
  classical
  unfold pairReducedCoefficient occupationMultiplicity
  simp_rw [occupationWeight_cons, if_pos hr, if_pos hs, if_pos ht, if_pos hw, ← he]
  apply Finset.sum_congr rfl
  intro a _
  unfold occupationWeight
  split <;> norm_num

end PC000597

#print axioms PC000597.occupationCount_real_sum
#print axioms PC000597.occupationCount_cons
#print axioms PC000597.occupationWeight_cons
#print axioms PC000597.headMultiplicity_eq
#print axioms PC000597.pair_headMultiplicity_eq
#print axioms PC000597.pairReducedCoefficient_occupation_selection
#print axioms PC000597.pairReducedCoefficient_occupation_match

namespace PC000597

/-- Actual two-orbital kernel integral (four orbital indices). -/
def twoBodyOrbitalMatrix {ι : Type*} (u : ι → Position → ℝ)
    (W : Position × Position → ℝ) (r s t w : ι) : ℝ :=
  ∫ z : Position × Position,
    W z * (u r z.1 * u t z.1) * (u s z.2 * u w z.2) ∂(volume.prod volume)

/-- Splitting the first two entries of a finite orbital assignment is an
    exact finite sum identity. -/
theorem sum_two_heads {N : ℕ} {ι : Type*} [Fintype ι]
    (F : (Fin (N+2) → ι) → ℝ) :
    (∑ a, F a) = ∑ r : ι, ∑ s : ι, ∑ a : Fin N → ι,
      F (Fin.cons r (Fin.cons s a)) := by
  classical
  calc
    _ = ∑ p : ι × (Fin (N+1) → ι), F (Fin.cons p.1 p.2) :=
      (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+2) => ι)) F).symm
    _ = ∑ r : ι, ∑ b : Fin (N+1) → ι, F (Fin.cons r b) :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = ∑ p : ι × (Fin N → ι), F (Fin.cons r (Fin.cons p.1 p.2)) :=
          (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => ι))
            (fun b => F (Fin.cons r b))).symm
        _ = _ := Fintype.sum_prod_type _

/-- The actual two-body matrix element between assignments with their first
    two entries exposed. Orthogonality collapses all spectator coordinates. -/
theorem orbitalTensor_twobody_heads {N : ℕ} {ι : Type*} [DecidableEq ι]
    (u : ι → Position → ℝ) (W : Position × Position → ℝ)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0)
    (r s t w : ι) (a b : Fin N → ι) :
    (∫ x : Configuration (N+2), W (x 0, x (Fin.succ (0 : Fin (N+1)))) *
      orbitalTensor u (Fin.cons r (Fin.cons s a)) x *
      orbitalTensor u (Fin.cons t (Fin.cons w b)) x) =
    if a = b then twoBodyOrbitalMatrix u W r s t w else 0 := by
  classical
  rw [orbitalTensor_twobody]
  simp only [Fin.cons_zero, Fin.cons_succ, ho]
  change twoBodyOrbitalMatrix u W r s t w *
    (∏ i : Fin N, if a i = b i then (1 : ℝ) else 0) = _
  by_cases h : a = b
  · subst b
    simp
  · have hne : ∃ i, a i ≠ b i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hne
    have hz : (∏ i : Fin N, if a i = b i then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz,mul_zero,if_neg h]

/-- Actual configuration-space two-body expectation of arbitrary finite
    coefficient states. The integrability condition is explicit and will
    be discharged for smooth compact orbitals and the Coulomb kernel. -/
theorem linearTensor_twobody_expansion {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (W : Position × Position → ℝ)
    (c d : (Fin (N+2) → ι) → ℝ)
    (hi : ∀ a b : Fin (N+2) → ι, Integrable
      (fun x : Configuration (N+2) =>
        W (x 0, x (Fin.succ (0 : Fin (N+1)))) *
          orbitalTensor u a x * orbitalTensor u b x) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x : Configuration (N+2),
      W (x 0, x (Fin.succ (0 : Fin (N+1)))) *
        linearTensor u c x * linearTensor u d x) =
    ∑ r : ι, ∑ s : ι, ∑ a : Fin N → ι, ∑ t : ι, ∑ w : ι,
      c (Fin.cons r (Fin.cons s a)) * d (Fin.cons t (Fin.cons w a)) *
        twoBodyOrbitalMatrix u W r s t w := by
  classical
  let K (x : Configuration (N+2)) := W (x 0, x (Fin.succ (0 : Fin (N+1))))
  let f (a b : Fin (N+2) → ι) (x : Configuration (N+2)) : ℝ :=
    (c a * d b) * (K x * orbitalTensor u a x * orbitalTensor u b x)
  have hf (a b : Fin (N+2) → ι) : Integrable (f a b) volume :=
    (hi a b).const_mul _
  have he (x : Configuration (N+2)) :
      K x * linearTensor u c x * linearTensor u d x =
        ∑ a, ∑ b, f a b x := by
    unfold linearTensor
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [f]
    ring
  change (∫ x : Configuration (N+2), K x * linearTensor u c x *
    linearTensor u d x) = _
  calc
    _ = ∫ x, ∑ a, ∑ b, f a b x := by simp_rw [he]
    _ = ∑ a, ∫ x, ∑ b, f a b x := by
      apply integral_finsetSum
      intro a _
      exact integrable_finsetSum _ fun b _ => hf a b
    _ = ∑ a, ∑ b, ∫ x, f a b x := by
      apply Finset.sum_congr rfl
      intro a _
      exact integral_finsetSum _ fun b _ => hf a b
    _ = ∑ r : ι, ∑ s : ι, ∑ a : Fin N → ι, ∑ t : ι, ∑ w : ι,
        ∑ b : Fin N → ι,
          ∫ x, f (Fin.cons r (Fin.cons s a)) (Fin.cons t (Fin.cons w b)) x := by
      rw [sum_two_heads]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      exact sum_two_heads _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_eq_single a]
      · dsimp only [f,K]
        rw [integral_const_mul]
        rw [orbitalTensor_twobody_heads u W ho r s t w a a, if_pos rfl]
      · intro b _ hb
        dsimp only [f,K]
        rw [integral_const_mul]
        rw [orbitalTensor_twobody_heads u W ho r s t w a b,
          if_neg (Ne.symm hb), mul_zero]
      · simp

end PC000597

#print axioms PC000597.sum_two_heads
#print axioms PC000597.orbitalTensor_twobody_heads
#print axioms PC000597.linearTensor_twobody_expansion

namespace PC000597

/-- A fixed coordinate in an occupation sector has the same weighted
    distribution as any other coordinate, by a permutation of assignments. -/
theorem occupation_fixed_coordinate {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) (i j : Fin N) :
    (∑ a : Fin N → ι, occupationWeight n a *
      (if a i = r then (1 : ℝ) else 0)) =
    ∑ a : Fin N → ι, occupationWeight n a *
      (if a j = r then (1 : ℝ) else 0) := by
  classical
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  let e : (Fin N → ι) ≃ (Fin N → ι) :=
    { toFun := fun a => a ∘ σ
      invFun := fun a => a ∘ σ.symm
      left_inv := by intro a; funext k; simp [Function.comp_def]
      right_inv := by intro a; funext k; simp [Function.comp_def] }
  let F : (Fin N → ι) → ℝ := fun a =>
    occupationWeight n a * (if a i = r then 1 else 0)
  have he (a : Fin N → ι) :
      F (e a) = occupationWeight n a * (if a j = r then 1 else 0) := by
    change occupationWeight n (a ∘ σ) * (if a (σ i) = r then 1 else 0) = _
    rw [occupationWeight_comp]
    simp [σ]
  calc
    _ = ∑ a, F (e a) := (Equiv.sum_comp e F).symm
    _ = _ := Finset.sum_congr rfl fun a _ => he a

/-- Conditioning the first orbital to equal r leaves exactly the tail
    assignments counted by headMultiplicity. -/
theorem occupation_first_coordinate {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ι) :
    (∑ a : Fin (N+1) → ι, occupationWeight n a *
      (if a 0 = r then (1 : ℝ) else 0)) = headMultiplicity (N := N) n r := by
  classical
  let F : (Fin (N+1) → ι) → ℝ := fun a =>
    occupationWeight n a * (if a 0 = r then 1 else 0)
  change (∑ a, F a) = _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => ι)) F,
    Fintype.sum_prod_type]
  change (∑ j : ι, ∑ a : Fin N → ι,
    occupationWeight n (Fin.cons j a) *
      (if (Fin.cons (α := fun _ : Fin (N+1) => ι) j a) 0 = r then (1 : ℝ) else 0)) = _
  simp only [Fin.cons_zero]
  rw [Finset.sum_eq_single r]
  · simp [headMultiplicity]
  · intro j _ hj
    simp [hj]
  · simp

/-- Double counting occupied slots gives the exact one-particle multiplicity
    ratio, without invoking a multinomial formula. -/
theorem occupation_head_double_count {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ι) :
    ((N+1 : ℕ) : ℝ) * headMultiplicity (N := N) n r =
      (n r : ℝ) * occupationMultiplicity (N := N+1) n := by
  classical
  have hterm (a : Fin (N+1) → ι) :
      occupationWeight n a * (occupationCount a r : ℝ) =
        (n r : ℝ) * occupationWeight n a := by
    by_cases h : (fun j => occupationCount a j) = n
    · have hr : occupationCount a r = n r := congrFun h r
      have hw : occupationWeight n a = 1 := if_pos h
      rw [hw,hr]
      ring
    · have hw : occupationWeight n a = 0 := if_neg h
      rw [hw,zero_mul,mul_zero]
  calc
    _ = ∑ i : Fin (N+1), headMultiplicity (N := N) n r := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : Fin (N+1), ∑ a : Fin (N+1) → ι,
        occupationWeight n a * (if a i = r then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [occupation_fixed_coordinate n r i 0, occupation_first_coordinate]
    _ = ∑ a : Fin (N+1) → ι, ∑ i : Fin (N+1),
        occupationWeight n a * (if a i = r then (1 : ℝ) else 0) :=
      Finset.sum_comm
    _ = ∑ a : Fin (N+1) → ι,
        occupationWeight n a * (occupationCount a r : ℝ) := by
      simp_rw [← Finset.mul_sum, ← occupationCount_real_sum]
    _ = ∑ a : Fin (N+1) → ι, (n r : ℝ) * occupationWeight n a := by
      exact Finset.sum_congr rfl fun a _ => hterm a
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem occupation_remove_ratio {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r : ι)
    (hr : 0 < n r) :
    ((N+1 : ℕ) : ℝ) * occupationMultiplicity (N := N) (removeOccupation n r) =
      (n r : ℝ) * occupationMultiplicity (N := N+1) n := by
  have h := occupation_head_double_count (N := N) n r
  rwa [headMultiplicity_eq, if_pos hr] at h

/-- Two removed slots give the exact falling-factorial multiplicity ratio.
    For r=s the numerator is n_r(n_r-1); for r≠s it is n_r n_s. -/
theorem occupation_pair_remove_ratio {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (r s : ι)
    (hr : 0 < n r) (hs : 0 < removeOccupation n r s) :
    ((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ) *
      occupationMultiplicity (N := N) (removeOccupation (removeOccupation n r) s) =
    (n r : ℝ) * (removeOccupation n r s : ℝ) *
      occupationMultiplicity (N := N+2) n := by
  have h₁ := occupation_remove_ratio (N := N+1) n r hr
  have h₂ := occupation_remove_ratio (N := N) (removeOccupation n r) s hs
  calc
    _ = ((N+2 : ℕ) : ℝ) *
        (((N+1 : ℕ) : ℝ) *
          occupationMultiplicity (N := N) (removeOccupation (removeOccupation n r) s)) := by ring
    _ = ((N+2 : ℕ) : ℝ) *
        ((removeOccupation n r s : ℝ) *
          occupationMultiplicity (N := N+1) (removeOccupation n r)) := by rw [h₂]
    _ = (removeOccupation n r s : ℝ) *
        (((N+2 : ℕ) : ℝ) * occupationMultiplicity (N := N+1) (removeOccupation n r)) := by ring
    _ = _ := by rw [show ((N+2 : ℕ) : ℝ) = ((N+1+1 : ℕ) : ℝ) by congr 1]; rw [h₁]; ring

end PC000597

#print axioms PC000597.occupation_fixed_coordinate
#print axioms PC000597.occupation_first_coordinate
#print axioms PC000597.occupation_head_double_count
#print axioms PC000597.occupation_remove_ratio
#print axioms PC000597.occupation_pair_remove_ratio

namespace PC000597

/-- A square-root normalization identity used in the exact two-particle
    transition between two occupation sectors. -/
theorem multiplicity_sqrt_ratio (D C A B R S : ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 < A) (hB : 0 < B)
    (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h₁ : D*C = R*A) (h₂ : D*C = S*B) :
    D * (C / (Real.sqrt A * Real.sqrt B)) =
      Real.sqrt R * Real.sqrt S := by
  have hprod : (D*C)^2 = (R*S)*(A*B) := by
    calc
      _ = (D*C)*(D*C) := by ring
      _ = (R*A)*(S*B) := congrArg₂ (· * ·) h₁ h₂
      _ = _ := by ring
  have h := congrArg Real.sqrt hprod
  rw [Real.sqrt_sq (mul_nonneg hD hC),
    Real.sqrt_mul (mul_nonneg hR hS), Real.sqrt_mul hR,
    Real.sqrt_mul hA.le] at h
  have hden : 0 < Real.sqrt A * Real.sqrt B :=
    mul_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)
  rw [← mul_div_assoc]
  exact (div_eq_iff (ne_of_gt hden)).2 h

theorem occupationWeight_nonneg {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (a : Fin N → ι) :
    0 ≤ occupationWeight n a := by
  unfold occupationWeight
  split <;> norm_num

theorem occupationMultiplicity_nonneg {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    0 ≤ occupationMultiplicity (N := N) n := by
  unfold occupationMultiplicity
  exact Finset.sum_nonneg fun a _ => occupationWeight_nonneg n a

/-- This is the normalized two-particle transition coefficient obtained
    from the actual finite occupation vectors. In particular, a pair of
    particles moved from the condensate to an initially empty excited
    orbital has the square-root factor sqrt(2*n₀*(n₀-1)).
    The counting factors are proved by the preceding double-counting
    identities rather than assumed as abstract creation-operator rules. -/
theorem occupation_pair_normalized_transition {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s t w : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m)
    (hr : 0 < n r) (hs : 0 < removeOccupation n r s)
    (ht : 0 < m t) (hw : 0 < removeOccupation m t w)
    (he : removeOccupation (removeOccupation n r) s =
      removeOccupation (removeOccupation m t) w) :
    (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N)
        (fun a => occupationWeight n a /
          Real.sqrt (occupationMultiplicity (N := N+2) n))
        (fun a => occupationWeight m a /
          Real.sqrt (occupationMultiplicity (N := N+2) m)) r s t w =
    Real.sqrt ((n r : ℝ) * (removeOccupation n r s : ℝ)) *
      Real.sqrt ((m t : ℝ) * (removeOccupation m t w : ℝ)) := by
  let A := occupationMultiplicity (N := N+2) n
  let B := occupationMultiplicity (N := N+2) m
  let C := occupationMultiplicity (N := N) (removeOccupation (removeOccupation n r) s)
  let D : ℝ := ((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)
  let R : ℝ := (n r : ℝ) * (removeOccupation n r s : ℝ)
  let S : ℝ := (m t : ℝ) * (removeOccupation m t w : ℝ)
  have h₁ : D*C = R*A := occupation_pair_remove_ratio n r s hr hs
  have h₂ : D*C = S*B := by
    dsimp [D,C,S,B]
    rw [he]
    exact occupation_pair_remove_ratio m t w ht hw
  have hcoef :
      pairReducedCoefficient (N := N)
        (fun a => occupationWeight n a / Real.sqrt A)
        (fun a => occupationWeight m a / Real.sqrt B) r s t w =
      C / (Real.sqrt A * Real.sqrt B) := by
    unfold pairReducedCoefficient
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    have hmatch := pairReducedCoefficient_occupation_match
      (N := N) n m r s t w hr hs ht hw he
    unfold pairReducedCoefficient at hmatch
    rw [hmatch]
  change D * pairReducedCoefficient (N := N)
    (fun a => occupationWeight n a / Real.sqrt A)
    (fun a => occupationWeight m a / Real.sqrt B) r s t w =
    Real.sqrt R * Real.sqrt S
  rw [hcoef]
  exact multiplicity_sqrt_ratio D C A B R S
    (by dsimp [D]; positivity)
    (occupationMultiplicity_nonneg _)
    hn hm (by dsimp [R]; positivity) (by dsimp [S]; positivity) h₁ h₂

end PC000597

#print axioms PC000597.multiplicity_sqrt_ratio
#print axioms PC000597.occupationWeight_nonneg
#print axioms PC000597.occupationMultiplicity_nonneg
#print axioms PC000597.occupation_pair_normalized_transition

namespace PC000597

/-- Every natural occupation vector of total N has a genuine assignment. -/
theorem occupation_assignment_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (n : ι → ℕ) (hn : ∑ j, n j = N) :
    ∃ a : Fin N → ι, (fun j => occupationCount a j) = n := by
  classical
  induction N generalizing n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have hzero : ∀ j : ι, n j = 0 := by
      intro j
      have hj : n j ≤ ∑ i, n i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    funext j
    simp [occupationCount, hzero j]
  | succ N ih =>
    have hp : ∃ r : ι, 0 < n r := by
      by_contra! h
      have hz : ∀ r : ι, n r = 0 := fun r => Nat.eq_zero_of_le_zero (h r)
      simp [hz] at hn
    obtain ⟨r,hr⟩ := hp
    let m := removeOccupation n r
    have hadd (j : ι) : m j + (if r = j then 1 else 0) = n j := by
      dsimp [m,removeOccupation]
      by_cases h : r = j
      · subst j
        simp only [if_true]
        omega
      · simp [h]
    have hsum : ∑ j, m j = N := by
      have h : (∑ j, m j) + (∑ j : ι, if r = j then (1 : ℕ) else 0) =
          ∑ j, n j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hadd j
      have hone : (∑ j : ι, if r = j then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      rw [hone, hn] at h
      omega
    obtain ⟨a,ha⟩ := ih m hsum
    refine ⟨Fin.cons r a, ?_⟩
    funext j
    rw [occupationCount_cons, congrFun ha j]
    exact hadd j

theorem occupationMultiplicity_pos_of_total {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∑ j, n j = N) :
    0 < occupationMultiplicity (N := N) n := by
  obtain ⟨a,ha⟩ := occupation_assignment_exists N n hn
  exact occupationMultiplicity_pos n a ha

/-- Paired trial state occupations: none is the condensate, some j the
    excited mode j with either zero or two particles. -/
def pairedOccupation (N K : ℕ) (S : Finset (Fin K)) : Option (Fin K) → ℕ
  | none => N - 2 * S.card
  | some j => if j ∈ S then 2 else 0

theorem pairedOccupation_total (N K : ℕ) (S : Finset (Fin K))
    (hN : 2*K ≤ N) : ∑ j, pairedOccupation N K S j = N := by
  classical
  have hcard : S.card ≤ K := by simpa using S.card_le_univ
  rw [Fintype.sum_option]
  change N - 2*S.card + (∑ j : Fin K, if j ∈ S then (2 : ℕ) else 0) = N
  have hsum : (∑ j : Fin K, if j ∈ S then (2 : ℕ) else 0) = 2*S.card := by
    have h : (∑ j : Fin K, if j ∈ S then (2 : ℕ) else 0) =
        ∑ j : Fin K, 2 * (if j ∈ S then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [hj]
    rw [h, ← Finset.mul_sum]
    have hcount : (∑ j : Fin K, if j ∈ S then (1 : ℕ) else 0) = S.card := by
      have hcountR := Finset.sum_boole (R := ℝ)
        (fun j : Fin K => j ∈ S) Finset.univ
      have hf : (Finset.univ.filter (fun j : Fin K => j ∈ S)) = S := by
        ext j
        simp
      rw [hf] at hcountR
      exact_mod_cast hcountR
    rw [hcount]
  rw [hsum]
  omega

theorem pairedOccupation_injective (N K : ℕ) :
    Function.Injective (pairedOccupation N K) := by
  intro S T h
  ext j
  have hj := congrFun h (some j)
  change (if j ∈ S then 2 else 0 : ℕ) = (if j ∈ T then 2 else 0) at hj
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp_all

theorem pairedOccupation_multiplicity_pos (N K : ℕ) (S : Finset (Fin K))
    (hN : 2*K ≤ N) :
    0 < occupationMultiplicity (N := N) (pairedOccupation N K S) :=
  occupationMultiplicity_pos_of_total _ (pairedOccupation_total N K S hN)

/-- Signed normalized subset amplitude from the published proof. -/
def pairedAmplitude {K : ℕ} (a : ℝ) (S : Finset (Fin K)) : ℝ :=
  (-a)^S.card / Real.sqrt ((1+a^2)^K)

theorem pairedAmplitude_sq {K : ℕ} (a : ℝ) (S : Finset (Fin K)) :
    (pairedAmplitude a S)^2 = (a^2)^S.card / (1+a^2)^K := by
  unfold pairedAmplitude
  rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm S.card 2, pow_mul]
  congr 1
  ring

theorem pairedAmplitude_normalized (K : ℕ) (a : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, (pairedAmplitude a S)^2 = 1 := by
  simp_rw [pairedAmplitude_sq]
  simpa using pair_probability_normalized (Finset.univ : Finset (Fin K)) a

/-- The actual correlated wave function, using normalized occupation sectors. -/
def pairedSpatialState (N K : ℕ) (u : Option (Fin K) → Position → ℝ)
    (a : ℝ) (x : Configuration N) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    pairedAmplitude a S * occupationVector u (pairedOccupation N K S) x

theorem pairedSpatialState_symmetric (N K : ℕ)
    (u : Option (Fin K) → Position → ℝ) (a : ℝ)
    (σ : Equiv.Perm (Fin N)) (x : Configuration N) :
    pairedSpatialState N K u a (x ∘ σ) = pairedSpatialState N K u a x := by
  simp only [pairedSpatialState, occupationVector_symmetric]

end PC000597

#print axioms PC000597.occupation_assignment_exists
#print axioms PC000597.occupationMultiplicity_pos_of_total
#print axioms PC000597.pairedOccupation_total
#print axioms PC000597.pairedOccupation_injective
#print axioms PC000597.pairedOccupation_multiplicity_pos
#print axioms PC000597.pairedAmplitude_sq
#print axioms PC000597.pairedAmplitude_normalized
#print axioms PC000597.pairedSpatialState_symmetric

namespace PC000597

theorem linearTensor_product_integrable {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c d : (Fin N → ι) → ℝ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume) :
    Integrable (fun x => linearTensor u c x * linearTensor u d x) volume := by
  classical
  have he (x : Configuration N) :
      linearTensor u c x * linearTensor u d x =
        ∑ a : Fin N → ι, ∑ b : Fin N → ι,
          (c a * d b) * (orbitalTensor u a x * orbitalTensor u b x) := by
    unfold linearTensor
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  exact (orbitalTensor_product_integrable u a b hi).const_mul _

theorem occupationVector_product_integrable {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (u : ι → Position → ℝ)
    (n m : ι → ℕ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume) :
    Integrable (fun x : Configuration N => occupationVector u n x *
      occupationVector u m x) volume := by
  unfold occupationVector
  exact linearTensor_product_integrable u _ _ hi

/-- The correlated trial state itself, not only its coefficient vector,
    has squared L2 norm exactly one. -/
theorem pairedSpatialState_normalized (N K : ℕ)
    (u : Option (Fin K) → Position → ℝ) (a : ℝ) (hN : 2*K ≤ N)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x : Configuration N, (pairedSpatialState N K u a x)^2) = 1 := by
  classical
  let P := (Finset.univ : Finset (Fin K)).powerset
  let c := pairedAmplitude (K := K) a
  let v (S : Finset (Fin K)) (x : Configuration N) :=
    occupationVector u (pairedOccupation N K S) x
  let f (S T : Finset (Fin K)) (x : Configuration N) : ℝ :=
    (c S * c T) * (v S x * v T x)
  have hf (S T : Finset (Fin K)) : Integrable (f S T) volume :=
    (occupationVector_product_integrable u _ _ hi).const_mul _
  have he (x : Configuration N) :
      (pairedSpatialState N K u a x)^2 = ∑ S ∈ P, ∑ T ∈ P, f S T x := by
    unfold pairedSpatialState
    change (∑ S ∈ P, c S * v S x)^2 = _
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    dsimp [f]
    ring
  have hov (S T : Finset (Fin K)) :
      (∫ x, v S x * v T x) = if S = T then 1 else 0 := by
    dsimp [v]
    rw [occupationVector_overlap u _ _ hi ho
      (pairedOccupation_multiplicity_pos N K S hN)
      (pairedOccupation_multiplicity_pos N K T hN)]
    by_cases h : S = T
    · subst T
      simp
    · have h' : pairedOccupation N K S ≠ pairedOccupation N K T :=
        fun hst => h (pairedOccupation_injective N K hst)
      rw [if_neg h',if_neg h]
  calc
    _ = ∫ x, ∑ S ∈ P, ∑ T ∈ P, f S T x := by simp_rw [he]
    _ = ∑ S ∈ P, ∫ x, ∑ T ∈ P, f S T x := by
      apply integral_finsetSum
      intro S _
      exact integrable_finsetSum _ fun T _ => hf S T
    _ = ∑ S ∈ P, ∑ T ∈ P, ∫ x, f S T x := by
      apply Finset.sum_congr rfl
      intro S _
      exact integral_finsetSum _ fun T _ => hf S T
    _ = ∑ S ∈ P, ∑ T ∈ P, (c S * c T) * (if S = T then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.sum_congr rfl
      intro T _
      dsimp only [f]
      rw [integral_const_mul, hov]
    _ = ∑ S ∈ P, (c S)^2 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_eq_single S]
      · simp [pow_two]
      · intro T _ hT
        simp [Ne.symm hT]
      · exact fun h => False.elim (h hS)
    _ = 1 := pairedAmplitude_normalized K a

/-- Product of adjacent subset amplitudes, written with the common
    real positive normalization denominator. -/
theorem pairedAmplitude_product {K : ℕ} (a : ℝ) (S T : Finset (Fin K)) :
    pairedAmplitude a S * pairedAmplitude a T =
      (-a)^S.card * (-a)^T.card / (1+a^2)^K := by
  unfold pairedAmplitude
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity)]

/-- Exact adjacent amplitude sum in equation (8) of the published proof. -/
theorem pairedAmplitude_adjacent_sum {K : ℕ} (a : ℝ) (j : Fin K) :
    (∑ S ∈ ((Finset.univ : Finset (Fin K)).erase j).powerset,
      pairedAmplitude a (insert j S) * pairedAmplitude a S) =
      -a / (1+a^2) := by
  classical
  have hj : j ∉ (Finset.univ : Finset (Fin K)).erase j := by simp
  have hin : insert j ((Finset.univ : Finset (Fin K)).erase j) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ j)
  have h := pair_adjacent_amplitude_sum
    ((Finset.univ : Finset (Fin K)).erase j) j hj a
  rw [hin] at h
  simpa only [pairedAmplitude_product, Finset.card_univ, Fintype.card_fin] using h

/-- Exact mean of the excited occupation n_j=2 on subsets containing j. -/
theorem pairedOccupation_mean {N K : ℕ} (a : ℝ) (j : Fin K) :
    (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
      (pairedAmplitude a S)^2 * (pairedOccupation N K S (some j) : ℝ)) =
      2*a^2/(1+a^2) := by
  classical
  let T := (Finset.univ : Finset (Fin K)).erase j
  have hj : j ∉ T := by simp [T]
  have hin : insert j T = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
  let f (S : Finset (Fin K)) : ℝ :=
    (pairedAmplitude a S)^2 * (pairedOccupation N K S (some j) : ℝ)
  change (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset, f S) = _
  rw [← hin, Finset.sum_powerset_insert hj]
  have hz : (∑ S ∈ T.powerset, f S) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hnot : j ∉ S := fun h => hj ((Finset.mem_powerset.mp hS) h)
    simp [f, pairedOccupation, hnot]
  rw [hz, zero_add]
  have hterm (S : Finset (Fin K)) :
      f (insert j S) = 2 * (pairedAmplitude a (insert j S))^2 := by
    simp [f, pairedOccupation]
    ring
  simp_rw [hterm, ← Finset.mul_sum, pairedAmplitude_sq]
  have h := pair_insert_weight T j hj a
  rw [hin] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  ring

end PC000597

#print axioms PC000597.linearTensor_product_integrable
#print axioms PC000597.occupationVector_product_integrable
#print axioms PC000597.pairedSpatialState_normalized
#print axioms PC000597.pairedAmplitude_product
#print axioms PC000597.pairedAmplitude_adjacent_sum
#print axioms PC000597.pairedOccupation_mean

namespace PC000597

def sectorCoeff {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (b : Fin N → ι) : ℝ :=
  occupationWeight n b / Real.sqrt (occupationMultiplicity (N := N) n)

def pairValid {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) : Prop :=
  0 < n r ∧ 0 < removeOccupation n r s

instance {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) :
    Decidable (pairValid n r s) := by unfold pairValid; infer_instance

def pairCount {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) : ℝ :=
  (n r : ℝ) * (removeOccupation n r s : ℝ)

def pairRemainder {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) : ι → ℕ :=
  removeOccupation (removeOccupation n r) s

/-- An exact normalized pair matrix coefficient including forbidden transitions. -/
def sectorPair {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s t w : ι) : ℝ :=
  (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
    pairReducedCoefficient (N := N) (sectorCoeff n) (sectorCoeff m) r s t w

theorem sectorCoeff_pair_head {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r s : ι) (b : Fin N → ι) :
    sectorCoeff n (Fin.cons r (Fin.cons s b)) =
      if pairValid n r s then
        occupationWeight (pairRemainder n r s) b /
          Real.sqrt (occupationMultiplicity (N := N+2) n)
      else 0 := by
  unfold sectorCoeff pairValid pairRemainder
  rw [occupationWeight_cons, occupationWeight_cons]
  by_cases hr : 0 < n r <;>
    by_cases hs : 0 < removeOccupation n r s <;> simp [hr,hs]

theorem sectorPair_formula {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s t w : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m) :
    sectorPair (N := N) n m r s t w =
      if pairValid n r s ∧ pairValid m t w ∧
          pairRemainder n r s = pairRemainder m t w then
        Real.sqrt (pairCount n r s) * Real.sqrt (pairCount m t w)
      else 0 := by
  classical
  by_cases h₁ : pairValid n r s
  · by_cases h₂ : pairValid m t w
    · by_cases h₃ : pairRemainder n r s = pairRemainder m t w
      · rw [if_pos ⟨h₁,h₂,h₃⟩]
        exact occupation_pair_normalized_transition n m r s t w hn hm
          h₁.1 h₁.2 h₂.1 h₂.2 h₃
      · rw [if_neg (fun h => h₃ h.2.2)]
        unfold sectorPair pairReducedCoefficient
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro b _
        rw [sectorCoeff_pair_head, sectorCoeff_pair_head, if_pos h₁, if_pos h₂]
        by_cases h : (fun j => occupationCount b j) = pairRemainder n r s
        · have he : (fun j => occupationCount b j) ≠ pairRemainder m t w :=
            fun hh => h₃ (h.symm.trans hh)
          have hz : occupationWeight (pairRemainder m t w) b = 0 := if_neg he
          rw [hz,zero_div,mul_zero]
        · have hz : occupationWeight (pairRemainder n r s) b = 0 := if_neg h
          rw [hz,zero_div,zero_mul]
    · rw [if_neg (fun h => h₂ h.2.1)]
      unfold sectorPair pairReducedCoefficient
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro b _
      rw [sectorCoeff_pair_head m t w b, if_neg h₂, mul_zero]
  · rw [if_neg (fun h => h₁ h.1)]
    unfold sectorPair pairReducedCoefficient
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro b _
    rw [sectorCoeff_pair_head, if_neg h₁, zero_mul]

/-- The paired state is one finite coefficient vector in the actual product basis. -/
def pairedCoeff (N K : ℕ) (a : ℝ) (b : Fin N → Option (Fin K)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    pairedAmplitude a S * sectorCoeff (pairedOccupation N K S) b

theorem pairedSpatialState_eq_linearTensor (N K : ℕ)
    (u : Option (Fin K) → Position → ℝ) (a : ℝ) (x : Configuration N) :
    pairedSpatialState N K u a x = linearTensor u (pairedCoeff N K a) x := by
  classical
  unfold pairedSpatialState occupationVector linearTensor pairedCoeff sectorCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pairedCoeff_comp (N K : ℕ) (a : ℝ) (b : Fin N → Option (Fin K))
    (σ : Equiv.Perm (Fin N)) :
    pairedCoeff N K a (b ∘ σ) = pairedCoeff N K a b := by
  unfold pairedCoeff sectorCoeff
  simp_rw [occupationWeight_comp]

/-- Contract all spectator assignments to the reduced pair coefficient. -/
theorem linearTensor_twobody_reduced {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (u : ι → Position → ℝ) (W : Position × Position → ℝ)
    (c d : (Fin (N+2) → ι) → ℝ)
    (hi : ∀ a b : Fin (N+2) → ι, Integrable
      (fun x : Configuration (N+2) =>
        W (x 0, x (Fin.succ (0 : Fin (N+1)))) *
          orbitalTensor u a x * orbitalTensor u b x) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x : Configuration (N+2),
      W (x 0, x (Fin.succ (0 : Fin (N+1)))) *
        linearTensor u c x * linearTensor u d x) =
    ∑ r : ι, ∑ s : ι, ∑ t : ι, ∑ w : ι,
      pairReducedCoefficient (N := N) c d r s t w *
        twoBodyOrbitalMatrix u W r s t w := by
  rw [linearTensor_twobody_expansion u W c d hi ho]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  unfold pairReducedCoefficient
  rw [Finset.sum_mul]

/-- Full reduced pair coefficient of the paired state, in terms of normalized
    occupation-sector transitions. -/
theorem pairedCoeff_pair_expansion (N K : ℕ) (a : ℝ)
    (r s t w : Option (Fin K)) :
    (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) r s t w =
      ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        ∑ T ∈ (Finset.univ : Finset (Fin K)).powerset,
          (pairedAmplitude a S * pairedAmplitude a T) *
            sectorPair (N := N) (pairedOccupation (N+2) K S)
              (pairedOccupation (N+2) K T) r s t w := by
  classical
  let P := (Finset.univ : Finset (Fin K)).powerset
  let D : ℝ := ((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)
  let c := pairedAmplitude (K := K) a
  let f (S : Finset (Fin K)) (b : Fin N → Option (Fin K)) :=
    sectorCoeff (pairedOccupation (N+2) K S) (Fin.cons r (Fin.cons s b))
  let g (T : Finset (Fin K)) (b : Fin N → Option (Fin K)) :=
    sectorCoeff (pairedOccupation (N+2) K T) (Fin.cons t (Fin.cons w b))
  change D * (∑ b : Fin N → Option (Fin K),
      (∑ S ∈ P, c S * f S b) * (∑ T ∈ P, c T * g T b)) = _
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (b := D * (∑ S ∈ P, ∑ T ∈ P,
      ∑ b : Fin N → Option (Fin K), (c S * f S b) * (c T * g T b)))
  · congr 1
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_comm]
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro T _
    change (∑ b : Fin N → Option (Fin K), D * (c S * f S b * (c T * g T b))) =
      c S * c T * (D * ∑ b : Fin N → Option (Fin K), f S b * g T b)
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

end PC000597

#print axioms PC000597.sectorCoeff_pair_head
#print axioms PC000597.sectorPair_formula
#print axioms PC000597.pairedSpatialState_eq_linearTensor
#print axioms PC000597.pairedCoeff_comp
#print axioms PC000597.linearTensor_twobody_reduced
#print axioms PC000597.pairedCoeff_pair_expansion

namespace PC000597

/-- The remainder removes exactly two particles when the selected slots
    are occupied. This identity is useful for every parity selection rule. -/
theorem pairRemainder_add {ι : Type*} [DecidableEq ι] (n : ι → ℕ)
    (r s j : ι) (h : pairValid n r s) :
    pairRemainder n r s j + (if r = j then 1 else 0) +
      (if s = j then 1 else 0) = n j := by
  have hr := h.1
  have hs := h.2
  unfold pairRemainder removeOccupation at *
  by_cases h₁ : r = j <;> by_cases h₂ : s = j
  · subst r
    subst s
    simp only [if_true] at *
    omega
  · subst r
    simp only [h₂, if_true, if_false, Nat.sub_zero, add_zero] at *
    omega
  · subst s
    simp only [h₁, if_true, if_false, Nat.sub_zero, add_zero] at *
    omega
  · simp [h₁,h₂]

/-- If an excited mode occurs with different parity among the removed
    slots, the paired-state occupation sectors have zero transition. -/
theorem pairedSector_parity_zero (N K : ℕ) (S T : Finset (Fin K))
    (r s t w : Option (Fin K)) (j : Fin K) (hN : 2*K ≤ N+2)
    (hpar :
      ((if r = some j then 1 else 0) + (if s = some j then 1 else 0) : ℕ) % 2 ≠
      ((if t = some j then 1 else 0) + (if w = some j then 1 else 0) : ℕ) % 2) :
    sectorPair (N := N) (pairedOccupation (N+2) K S)
      (pairedOccupation (N+2) K T) r s t w = 0 := by
  rw [sectorPair_formula _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN)]
  apply if_neg
  rintro ⟨hs,ht,he⟩
  have h₁ := pairRemainder_add _ r s (some j) hs
  have h₂ := pairRemainder_add _ t w (some j) ht
  rw [congrFun he (some j)] at h₁
  change _ = (if j ∈ S then 2 else 0 : ℕ) at h₁
  change _ = (if j ∈ T then 2 else 0 : ℕ) at h₂
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;>
    simp only [hS,hT,if_true,if_false] at h₁ h₂ <;> omega

theorem pairedCoeff_parity_zero (N K : ℕ) (a : ℝ)
    (r s t w : Option (Fin K)) (j : Fin K) (hN : 2*K ≤ N+2)
    (hpar :
      ((if r = some j then 1 else 0) + (if s = some j then 1 else 0) : ℕ) % 2 ≠
      ((if t = some j then 1 else 0) + (if w = some j then 1 else 0) : ℕ) % 2) :
    pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
      (pairedCoeff (N+2) K a) r s t w = 0 := by
  have h := pairedCoeff_pair_expansion N K a r s t w
  have hz : (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        ∑ T ∈ (Finset.univ : Finset (Fin K)).powerset,
          (pairedAmplitude a S * pairedAmplitude a T) *
            sectorPair (N := N) (pairedOccupation (N+2) K S)
              (pairedOccupation (N+2) K T) r s t w) = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro T _
    rw [pairedSector_parity_zero N K S T r s t w j hN hpar, mul_zero]
  rw [hz] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

/-- The only nonzero transfer from two condensate slots to two slots of
    excited mode j connects T with insert j T, with j absent from T. -/
theorem pairedSector_pair_excitation_condition (N K : ℕ)
    (S T : Finset (Fin K)) (j : Fin K) (hN : 2*K ≤ N+2) :
    (pairValid (pairedOccupation (N+2) K S) (some j) (some j) ∧
      pairValid (pairedOccupation (N+2) K T) none none ∧
      pairRemainder (pairedOccupation (N+2) K S) (some j) (some j) =
        pairRemainder (pairedOccupation (N+2) K T) none none) ↔
      S = insert j T ∧ j ∉ T := by
  classical
  constructor
  · rintro ⟨hS,hT,he⟩
    have hjS : j ∈ S := by
      have h := hS.1
      change 0 < (if j ∈ S then 2 else 0 : ℕ) at h
      by_contra hn
      simp [hn] at h
    have hjT : j ∉ T := by
      have h := congrFun he (some j)
      simp [pairRemainder,removeOccupation,pairedOccupation,hjS] at h
      by_contra hn
      simp [hn] at h
    refine ⟨?_,hjT⟩
    ext k
    by_cases hk : k = j
    · subst k
      simp [hjS]
    · have h := congrFun he (some k)
      have hjk : j ≠ k := Ne.symm hk
      simp [pairRemainder,removeOccupation,pairedOccupation,hjk] at h
      by_cases h₁ : k ∈ S <;> by_cases h₂ : k ∈ T <;> simp_all
  · rintro ⟨rfl,hj⟩
    have hcard : (insert j T).card ≤ K := by
      simpa using (insert j T).card_le_univ
    rw [Finset.card_insert_of_notMem hj] at hcard
    have hsize : 2*T.card+2 ≤ N+2 := by omega
    refine ⟨?_,?_,?_⟩
    · simp [pairValid,removeOccupation,pairedOccupation]
    · simp only [pairValid,removeOccupation,pairedOccupation,if_true]
      omega
    · funext k
      cases k with
      | none =>
        simp only [pairRemainder,removeOccupation,pairedOccupation,
          Option.some_ne_none, if_false, if_true, Nat.sub_zero,
          Finset.card_insert_of_notMem hj]
        omega
      | some k =>
        by_cases hk : k = j
        · subst k
          simp [pairRemainder,removeOccupation,pairedOccupation,hj]
        · have hjk : j ≠ k := Ne.symm hk
          simp [pairRemainder,removeOccupation,pairedOccupation,hjk,hk]

theorem pairedSector_pair_excitation (N K : ℕ)
    (S T : Finset (Fin K)) (j : Fin K) (hN : 2*K ≤ N+2) :
    sectorPair (N := N) (pairedOccupation (N+2) K S)
      (pairedOccupation (N+2) K T) (some j) (some j) none none =
    if S = insert j T ∧ j ∉ T then
      Real.sqrt 2 * Real.sqrt
        (((N+2-2*T.card : ℕ) : ℝ) * ((N+2-2*T.card-1 : ℕ) : ℝ))
    else 0 := by
  classical
  rw [sectorPair_formula _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN)]
  rw [if_congr (pairedSector_pair_excitation_condition N K S T j hN) rfl rfl]
  split_ifs with h
  · rcases h with ⟨rfl,hj⟩
    simp [pairCount,removeOccupation,pairedOccupation]
  · rfl

/-- Reindex the pair contribution to the subsets which omit j. This is
    the finite-N expression of equation (8), now derived from the actual
    paired coefficient vector. -/
theorem pairedCoeff_pair_excitation (N K : ℕ) (a : ℝ) (j : Fin K)
    (hN : 2*K ≤ N+2) :
    (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) (some j) (some j) none none =
    ∑ T ∈ ((Finset.univ : Finset (Fin K)).erase j).powerset,
      (pairedAmplitude a (insert j T) * pairedAmplitude a T) *
        (Real.sqrt 2 * Real.sqrt
          (((N+2-2*T.card : ℕ) : ℝ) * ((N+2-2*T.card-1 : ℕ) : ℝ))) := by
  classical
  rw [pairedCoeff_pair_expansion]
  simp_rw [pairedSector_pair_excitation N K _ _ j hN]
  rw [Finset.sum_comm]
  let P := (Finset.univ : Finset (Fin K)).powerset
  let f (T : Finset (Fin K)) :=
    (pairedAmplitude a (insert j T) * pairedAmplitude a T) *
      (Real.sqrt 2 * Real.sqrt
        (((N+2-2*T.card : ℕ) : ℝ) * ((N+2-2*T.card-1 : ℕ) : ℝ)))
  have hsum (T : Finset (Fin K)) :
      (∑ S ∈ P, (pairedAmplitude a S * pairedAmplitude a T) *
        (if S = insert j T ∧ j ∉ T then
          Real.sqrt 2 * Real.sqrt
            (((N+2-2*T.card : ℕ) : ℝ) * ((N+2-2*T.card-1 : ℕ) : ℝ))
        else 0)) = if j ∉ T then f T else 0 := by
    by_cases hj : j ∈ T
    · simp [hj]
    · rw [if_pos hj, Finset.sum_eq_single (insert j T)]
      · simp [hj,f]
      · intro S _ hS
        simp [hS]
      · intro hmem
        exact False.elim (hmem (Finset.mem_powerset.mpr (Finset.subset_univ _)))
  change (∑ T ∈ P, ∑ S ∈ P, _) = _
  simp_rw [hsum]
  rw [← Finset.sum_filter]
  congr 1
  ext T
  simp only [P,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  constructor
  · intro h k hk
    exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hk), Finset.mem_univ _⟩
  · intro h hj
    exact (Finset.mem_erase.mp (h hj)).1 rfl

end PC000597

#print axioms PC000597.pairRemainder_add
#print axioms PC000597.pairedSector_parity_zero
#print axioms PC000597.pairedCoeff_parity_zero
#print axioms PC000597.pairedSector_pair_excitation_condition
#print axioms PC000597.pairedSector_pair_excitation
#print axioms PC000597.pairedCoeff_pair_excitation

namespace PC000597

/-- With m fixed, the condensate occupation divided by the total number
    tends to one. All arithmetic here uses the actual natural occupations. -/
theorem occupation_ratio_tendsto_one (m : ℕ) :
    Tendsto (fun n : ℕ => ((n-m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  have h' : Tendsto (fun n : ℕ => 1-(m : ℝ)/(n : ℝ)) atTop (𝓝 1) := by
    simpa using h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (max m 1)] with n hn
  have hm : m ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  rw [Nat.cast_sub hm, sub_div, div_self hnR]

/-- The exact pair transfer matrix element grows linearly with total N. -/
theorem condensate_pair_factor_tendsto (m : ℕ) :
    Tendsto (fun n : ℕ =>
      Real.sqrt (((n-m : ℕ) : ℝ)*((n-m-1 : ℕ) : ℝ)) / (n : ℝ))
      atTop (𝓝 1) := by
  have h₁ := occupation_ratio_tendsto_one m
  have h₂ := occupation_ratio_tendsto_one (m+1)
  have h : Tendsto (fun n : ℕ =>
      Real.sqrt ((((n-m : ℕ) : ℝ)/(n : ℝ)) *
        (((n-(m+1) : ℕ) : ℝ)/(n : ℝ)))) atTop (𝓝 1) := by
    simpa using (h₁.mul h₂).sqrt
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : 0 ≤ (n : ℝ) := by positivity
  rw [div_mul_div_comm, ← pow_two, Real.sqrt_div (by positivity),
    Real.sqrt_sq hnR, Nat.sub_sub]

/-- The scalar finite-N pairing expression obtained in the preceding theorem. -/
def pairedExcitationSum (N K : ℕ) (a : ℝ) (j : Fin K) : ℝ :=
  ∑ S ∈ ((Finset.univ : Finset (Fin K)).erase j).powerset,
    (pairedAmplitude a (insert j S) * pairedAmplitude a S) *
      (Real.sqrt 2 * Real.sqrt
        (((N-2*S.card : ℕ) : ℝ) * ((N-2*S.card-1 : ℕ) : ℝ)))

/-- Equation (8): the pairing term per particle has its strictly
    negative limit for positive a. -/
theorem pairedExcitationSum_tendsto (K : ℕ) (a : ℝ) (j : Fin K) :
    Tendsto (fun N : ℕ => pairedExcitationSum N K a j / (N : ℝ))
      atTop (𝓝 (-Real.sqrt 2 * a/(1+a^2))) := by
  classical
  let P := ((Finset.univ : Finset (Fin K)).erase j).powerset
  let f (S : Finset (Fin K)) := pairedAmplitude a (insert j S) * pairedAmplitude a S
  have hlim (S : Finset (Fin K)) :
      Tendsto (fun N : ℕ => f S * (Real.sqrt 2 *
        (Real.sqrt (((N-2*S.card : ℕ) : ℝ) * ((N-2*S.card-1 : ℕ) : ℝ)) / (N : ℝ))))
        atTop (𝓝 (f S * Real.sqrt 2)) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := f S)).mul
      ((tendsto_const_nhds (x := Real.sqrt 2)).mul (condensate_pair_factor_tendsto (2*S.card)))
  have h : Tendsto (fun N : ℕ => ∑ S ∈ P, f S * (Real.sqrt 2 *
        (Real.sqrt (((N-2*S.card : ℕ) : ℝ) * ((N-2*S.card-1 : ℕ) : ℝ)) / (N : ℝ))))
      atTop (𝓝 (∑ S ∈ P, f S * Real.sqrt 2)) :=
    tendsto_finsetSum P (fun S _ => hlim S)
  have hv : (∑ S ∈ P, f S * Real.sqrt 2) = -Real.sqrt 2*a/(1+a^2) := by
    rw [← Finset.sum_mul]
    change (∑ S ∈ ((Finset.univ : Finset (Fin K)).erase j).powerset,
      pairedAmplitude a (insert j S) * pairedAmplitude a S) * Real.sqrt 2 = _
    rw [pairedAmplitude_adjacent_sum]
    ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [] with N
  unfold pairedExcitationSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  dsimp [f]
  ring

/-- The coefficient extracted from the actual trial wave function, not just
    the scalar surrogate, satisfies the pair-excitation limit. -/
theorem pairedCoeff_pair_excitation_tendsto (K : ℕ) (a : ℝ) (j : Fin K) :
    Tendsto (fun N : ℕ => ((N+1 : ℕ) : ℝ) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) (some j) (some j) none none)
      atTop (𝓝 (-Real.sqrt 2*a/(1+a^2))) := by
  have h := (pairedExcitationSum_tendsto K a j).comp (tendsto_add_atTop_nat 2)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  have hN' : 2*K ≤ N+2 := by omega
  have he := pairedCoeff_pair_excitation N K a j hN'
  change (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) (some j) (some j) none none =
      pairedExcitationSum (N+2) K a j at he
  change pairedExcitationSum (N+2) K a j / ((N+2 : ℕ) : ℝ) = _
  rw [← he]
  have hn : ((N+2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn]

end PC000597

#print axioms PC000597.occupation_ratio_tendsto_one
#print axioms PC000597.condensate_pair_factor_tendsto
#print axioms PC000597.pairedExcitationSum_tendsto
#print axioms PC000597.pairedCoeff_pair_excitation_tendsto

namespace PC000597

theorem pairRemainder_swap {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) :
    pairRemainder n r s = pairRemainder n s r := by
  funext j
  simp only [pairRemainder,removeOccupation,Nat.sub_sub]
  rw [Nat.add_comm]

theorem pairCount_swap {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) :
    pairCount n r s = pairCount n s r := by
  by_cases h : r = s
  · subst s
    rfl
  · simp [pairCount,removeOccupation,h,Ne.symm h,mul_comm]

theorem pairValid_swap {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) :
    pairValid n r s ↔ pairValid n s r := by
  by_cases h : r = s
  · subst s
    rfl
  · simp [pairValid,removeOccupation,h,Ne.symm h,and_comm]

theorem pairCount_nonneg {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (r s : ι) :
    0 ≤ pairCount n r s := by unfold pairCount; positivity

theorem pairCount_zero_of_invalid {ι : Type*} [DecidableEq ι]
    (n : ι → ℕ) (r s : ι) (h : ¬pairValid n r s) :
    pairCount n r s = 0 := by
  unfold pairValid at h
  unfold pairCount
  by_cases hr : 0 < n r
  · have hs : removeOccupation n r s = 0 := by
      by_contra hh
      exact h ⟨hr, Nat.pos_of_ne_zero hh⟩
    rw [hs,Nat.cast_zero,mul_zero]
  · have hz : n r = 0 := by omega
    rw [hz,Nat.cast_zero,zero_mul]

/-- Removing the same occupied slots from two sectors is injective. -/
theorem pairRemainder_eq_iff {ι : Type*} [DecidableEq ι]
    (n m : ι → ℕ) (r s : ι)
    (hn : pairValid n r s) (hm : pairValid m r s) :
    pairRemainder n r s = pairRemainder m r s ↔ n = m := by
  constructor
  · intro h
    funext j
    have h₁ := pairRemainder_add n r s j hn
    have h₂ := pairRemainder_add m r s j hm
    rw [congrFun h j] at h₁
    exact h₁.symm.trans h₂
  · intro h
    rw [h]

/-- A diagonal channel has exactly the falling-factorial coefficient,
    and no cross-occupation matrix elements. -/
theorem sectorPair_diagonal {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m) :
    sectorPair (N := N) n m r s r s =
      if n = m then pairCount n r s else 0 := by
  classical
  rw [sectorPair_formula n m r s r s hn hm]
  by_cases h : n = m
  · subst m
    rw [if_pos rfl]
    by_cases hv : pairValid n r s
    · rw [if_pos ⟨hv,hv,rfl⟩, ← pow_two, Real.sq_sqrt (pairCount_nonneg _ _ _)]
    · rw [if_neg (fun h => hv h.1), pairCount_zero_of_invalid _ _ _ hv]
  · rw [if_neg h]
    apply if_neg
    rintro ⟨hv,hw,he⟩
    exact h ((pairRemainder_eq_iff n m r s hv hw).mp he)

theorem sectorPair_exchange {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (n m : ι → ℕ) (r s : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m) :
    sectorPair (N := N) n m r s s r = sectorPair (N := N) n m r s r s := by
  rw [sectorPair_formula n m r s s r hn hm,
    sectorPair_formula n m r s r s hn hm,
    pairRemainder_swap m s r,pairCount_swap m s r]
  simp only [pairValid_swap m s r]

def pairedDiagonalSum (N K : ℕ) (a : ℝ) (r s : Option (Fin K)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    (pairedAmplitude a S)^2 * pairCount (pairedOccupation N K S) r s

theorem pairedCoeff_diagonal (N K : ℕ) (a : ℝ)
    (r s : Option (Fin K)) (hN : 2*K ≤ N+2) :
    (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) r s r s = pairedDiagonalSum (N+2) K a r s := by
  classical
  rw [pairedCoeff_pair_expansion]
  unfold pairedDiagonalSum
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [sectorPair_diagonal _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ _ hN)]
  rw [Finset.sum_eq_single S]
  · simp [pow_two]
  · intro T _ hT
    have he : pairedOccupation (N+2) K S ≠ pairedOccupation (N+2) K T :=
      fun hh => hT (pairedOccupation_injective _ _ hh).symm
    rw [if_neg he,mul_zero]
  · exact fun h => False.elim (h hS)

theorem pairedCoeff_exchange (N K : ℕ) (a : ℝ)
    (r s : Option (Fin K)) (hN : 2*K ≤ N+2) :
    (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
      pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) r s s r = pairedDiagonalSum (N+2) K a r s := by
  rw [← pairedCoeff_diagonal N K a r s hN,pairedCoeff_pair_expansion,pairedCoeff_pair_expansion]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [sectorPair_exchange _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN)]

/-- The direct and exchange channel with one condensate particle and one
    excited particle has limit equal to the mean excited occupation. -/
theorem pairedDiagonalSum_condensate_excited_tendsto (K : ℕ) (a : ℝ) (j : Fin K) :
    Tendsto (fun N : ℕ => pairedDiagonalSum N K a none (some j) / (N : ℝ))
      atTop (𝓝 (2*a^2/(1+a^2))) := by
  classical
  let P := (Finset.univ : Finset (Fin K)).powerset
  let p (S : Finset (Fin K)) := (pairedAmplitude a S)^2 *
    ((if j ∈ S then 2 else 0 : ℕ) : ℝ)
  have h (S : Finset (Fin K)) :
      Tendsto (fun N : ℕ => p S * (((N-2*S.card : ℕ) : ℝ)/(N : ℝ)))
        atTop (𝓝 (p S)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := p S)).mul (occupation_ratio_tendsto_one (2*S.card))
  have hsum : Tendsto (fun N : ℕ => ∑ S ∈ P,
      p S * (((N-2*S.card : ℕ) : ℝ)/(N : ℝ)))
      atTop (𝓝 (∑ S ∈ P, p S)) := tendsto_finsetSum P (fun S _ => h S)
  have he : (∑ S ∈ P, p S) = 2*a^2/(1+a^2) := by
    exact pairedOccupation_mean (N := 0) a j
  rw [he] at hsum
  apply hsum.congr'
  filter_upwards [] with N
  unfold pairedDiagonalSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  simp only [p,pairCount,removeOccupation,pairedOccupation]
  have hne : (none : Option (Fin K)) ≠ some j := by simp
  rw [if_neg hne, Nat.sub_zero]
  ring

end PC000597

#print axioms PC000597.pairRemainder_swap
#print axioms PC000597.pairCount_swap
#print axioms PC000597.pairValid_swap
#print axioms PC000597.pairCount_nonneg
#print axioms PC000597.pairCount_zero_of_invalid
#print axioms PC000597.pairRemainder_eq_iff
#print axioms PC000597.sectorPair_diagonal
#print axioms PC000597.sectorPair_exchange
#print axioms PC000597.pairedCoeff_diagonal
#print axioms PC000597.pairedCoeff_exchange
#print axioms PC000597.pairedDiagonalSum_condensate_excited_tendsto

namespace PC000597

/-- Pullback of local integrability by a continuous measure-preserving map.
    Compact cutoffs avoid assuming global integrability of the Coulomb kernel. -/
theorem localIntegrable_measurePreserving_comp
    {X Y : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hf : Continuous f) (hp : MeasurePreserving f μ ν)
    (hg : LocallyIntegrable g ν) :
    LocallyIntegrable (g ∘ f) μ := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hL : IsCompact (f '' K) := hK.image hf
  have hgi := (hg.integrableOn_isCompact hL).integrable_indicator hL.isClosed.measurableSet
  have hcomp := hp.integrable_comp_of_integrable hgi
  apply hcomp.integrableOn.congr_fun _ hK.isClosed.measurableSet
  intro x hx
  change (f '' K).indicator g (f x) = g (f x)
  exact Set.indicator_of_mem (Set.mem_image_of_mem f hx) _

/-- On a product of locally finite Euclidean-type measures a locally
    integrable function of the first coordinate remains locally integrable. -/
theorem localIntegrable_prod_fst
    {X Y : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    [IsFiniteMeasureOnCompacts ν] {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (fun z : X × Y => f z.1) (μ.prod ν) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have hA : IsCompact A := hK.image continuous_fst
  have hB : IsCompact B := hK.image continuous_snd
  have h₁ : IntegrableOn f A μ := hf.integrableOn_isCompact hA
  have h₂ : IntegrableOn (fun _ : Y => (1 : ℝ)) B ν :=
    integrableOn_const hB.measure_lt_top.ne
  have hprod : IntegrableOn (fun z : X × Y => f z.1) (A ×ˢ B) (μ.prod ν) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa using h₁.mul_prod h₂
  apply hprod.mono_set
  intro z hz
  exact ⟨Set.mem_image_of_mem Prod.fst hz, Set.mem_image_of_mem Prod.snd hz⟩

/-- The Coulomb singularity |x|⁻¹ is locally integrable in dimension three. -/
theorem coulomb_origin_locallyIntegrable :
    LocallyIntegrable (fun x : Position => ‖x‖⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow
    (E := Position) (C := 1) (α := 1)
    (by norm_num [finrank_euclideanSpace]) (by norm_num [finrank_euclideanSpace]) ?_ ?_
  · filter_upwards [] with x
    rw [Real.rpow_neg_one, one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  · exact (measurable_norm.inv).aestronglyMeasurable

theorem coulomb_shift_locallyIntegrable (R : Position) :
    LocallyIntegrable (fun x : Position => ‖x-R‖⁻¹) volume := by
  have hp : MeasurePreserving (fun x : Position => x-R) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure Position) (-R))
  exact localIntegrable_measurePreserving_comp
    (f := fun x : Position => x-R)
    (g := fun x : Position => ‖x‖⁻¹)
    (continuous_id.sub continuous_const) hp coulomb_origin_locallyIntegrable

/-- The exact electron-electron Coulomb singularity on R³×R³ is locally
    integrable; the diagonal is not removed or regularized. -/
theorem coulomb_pair_locallyIntegrable :
    LocallyIntegrable (fun z : Position × Position => ‖z.1-z.2‖⁻¹)
      (volume.prod volume) := by
  have h : LocallyIntegrable (fun z : Position × Position => ‖z.1‖⁻¹)
      (volume.prod volume) := localIntegrable_prod_fst coulomb_origin_locallyIntegrable
  exact localIntegrable_measurePreserving_comp
    (f := fun z : Position × Position => (z.1-z.2,z.2))
    ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
    (measurePreserving_sub_prod (volume : Measure Position) volume) h

/-- Every Coulomb orbital matrix element is a genuine integrable function
    for smooth compactly supported real orbitals. -/
theorem coulomb_orbital_integrable {ι : Type*} (u : ι → Position → ℝ)
    (K : Set Position) (hK : IsCompact K)
    (hu : ∀ i, Continuous (u i)) (hz : ∀ i x, x ∉ K → u i x = 0)
    (r s t w : ι) :
    Integrable (fun z : Position × Position =>
      ‖z.1-z.2‖⁻¹ * (u r z.1 * u t z.1) * (u s z.2 * u w z.2))
      (volume.prod volume) := by
  let f (z : Position × Position) :=
    (u r z.1 * u t z.1) * (u s z.2 * u w z.2)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.intro (hK.prod hK)
    intro z h
    by_cases h₁ : z.1 ∈ K
    · have h₂ : z.2 ∉ K := fun hh => h ⟨h₁,hh⟩
      simp [f,hz s z.2 h₂]
    · simp [f,hz r z.1 h₁]
  have hh := coulomb_pair_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hc hs
  simpa only [smul_eq_mul, f, mul_assoc] using hh

end PC000597

#print axioms PC000597.localIntegrable_measurePreserving_comp
#print axioms PC000597.localIntegrable_prod_fst
#print axioms PC000597.coulomb_origin_locallyIntegrable
#print axioms PC000597.coulomb_shift_locallyIntegrable
#print axioms PC000597.coulomb_pair_locallyIntegrable
#print axioms PC000597.coulomb_orbital_integrable

namespace PC000597

/-- Total number of particles after removing an occupied slot. -/
theorem removeOccupation_total {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) (hr : 0 < n r) :
    (∑ s, removeOccupation n r s) + 1 = ∑ s, n s := by
  classical
  have he (s : ι) : removeOccupation n r s +
      (if r = s then 1 else 0) = n s := by
    unfold removeOccupation
    by_cases hs : r = s
    · subst s
      simp only [if_true]
      omega
    · simp [hs]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
    (fun s _ => he s)
  rw [Finset.sum_add_distrib] at h
  have hone : (∑ s : ι, if r = s then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  rwa [hone] at h

theorem sum_pairCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (r : ι) (N : ℕ) (hn : ∑ s, n s = N+1) :
    (∑ s, pairCount n r s) = (n r : ℝ) * (N : ℝ) := by
  unfold pairCount
  rw [← Finset.mul_sum]
  by_cases hr : 0 < n r
  · have h := removeOccupation_total n r hr
    rw [hn] at h
    have hN : ∑ s, removeOccupation n r s = N := by omega
    have hR : (∑ s, (removeOccupation n r s : ℝ)) = (N : ℝ) := by exact_mod_cast hN
    rw [hR]
  · have hz : n r = 0 := by omega
    simp [hz]

/-- Actual single-coordinate reduced matrix coefficient. -/
def singleReducedCoefficient {N : ℕ} {ι : Type*} [Fintype ι]
    (c d : (Fin (N+1) → ι) → ℝ) (r t : ι) : ℝ :=
  ∑ b : Fin N → ι, c (Fin.cons r b) * d (Fin.cons t b)

theorem singleReducedCoefficient_from_pair {N : ℕ} {ι : Type*} [Fintype ι]
    (c d : (Fin (N+2) → ι) → ℝ) (r t : ι) :
    singleReducedCoefficient (N := N+1) c d r t =
      ∑ s : ι, pairReducedCoefficient (N := N) c d r s t s := by
  classical
  unfold singleReducedCoefficient
  let f (b : Fin (N+1) → ι) := c (Fin.cons r b) * d (Fin.cons t b)
  change (∑ b, f b) = _
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => ι)) f,
    Fintype.sum_prod_type]
  rfl

def pairedSingleMean (N K : ℕ) (a : ℝ) (r : Option (Fin K)) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    (pairedAmplitude a S)^2 * (pairedOccupation N K S r : ℝ)

/-- Diagonal one-body coefficient is exactly the mean occupation. -/
theorem pairedSingle_diagonal (N K : ℕ) (a : ℝ) (r : Option (Fin K))
    (hN : 2*K ≤ N+2) :
    ((N+2 : ℕ) : ℝ) *
      singleReducedCoefficient (N := N+1) (pairedCoeff (N+2) K a)
        (pairedCoeff (N+2) K a) r r =
      pairedSingleMean (N+2) K a r := by
  classical
  have h : ((N+1 : ℕ) : ℝ) *
      (((N+2 : ℕ) : ℝ) *
        singleReducedCoefficient (N := N+1) (pairedCoeff (N+2) K a)
          (pairedCoeff (N+2) K a) r r) =
        ((N+1 : ℕ) : ℝ) * pairedSingleMean (N+2) K a r := by
    rw [singleReducedCoefficient_from_pair, ← mul_assoc, mul_comm ((N+1 : ℕ) : ℝ),
      Finset.mul_sum]
    simp_rw [pairedCoeff_diagonal N K a r _ hN, pairedDiagonalSum]
    rw [Finset.sum_comm]
    unfold pairedSingleMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.mul_sum, sum_pairCount _ _ (N+1)
      (pairedOccupation_total (N+2) K S hN)]
    ring
  exact mul_left_cancel₀ (by positivity : ((N+1 : ℕ) : ℝ) ≠ 0) h

/-- Single-particle off-diagonal transitions change an excited-mode
    parity, and hence vanish in the actual paired state. -/
theorem pairedSingle_offdiagonal (N K : ℕ) (a : ℝ)
    (r t : Option (Fin K)) (hrt : r ≠ t) (hN : 2*K ≤ N+2) :
    singleReducedCoefficient (N := N+1) (pairedCoeff (N+2) K a)
      (pairedCoeff (N+2) K a) r t = 0 := by
  classical
  rw [singleReducedCoefficient_from_pair]
  apply Finset.sum_eq_zero
  intro s _
  cases r with
  | none =>
    cases t with
    | none => exact False.elim (hrt rfl)
    | some j =>
      apply pairedCoeff_parity_zero N K a none s (some j) s j hN
      by_cases hs : s = some j <;> simp [hs]
  | some j =>
    apply pairedCoeff_parity_zero N K a (some j) s t s j hN
    have ht : t ≠ some j := Ne.symm hrt
    by_cases hs : s = some j <;> simp [hs,ht]

theorem pairedSingleMean_excited (N K : ℕ) (a : ℝ) (j : Fin K) :
    pairedSingleMean N K a (some j) = 2*a^2/(1+a^2) :=
  pairedOccupation_mean a j

theorem pairedSingleMean_total (N K : ℕ) (a : ℝ) (hN : 2*K ≤ N) :
    (∑ r, pairedSingleMean N K a r) = (N : ℝ) := by
  classical
  unfold pairedSingleMean
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (S : Finset (Fin K)) :
      (∑ r, (pairedOccupation N K S r : ℝ)) = (N : ℝ) := by
    exact_mod_cast pairedOccupation_total N K S hN
  simp_rw [h]
  rw [← Finset.sum_mul, pairedAmplitude_normalized, one_mul]

theorem pairedSingleMean_condensate (N K : ℕ) (a : ℝ) (hN : 2*K ≤ N) :
    pairedSingleMean N K a none = (N : ℝ) -
      (K : ℝ)*(2*a^2/(1+a^2)) := by
  have h := pairedSingleMean_total N K a hN
  rw [Fintype.sum_option] at h
  simp_rw [pairedSingleMean_excited] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith

end PC000597

#print axioms PC000597.removeOccupation_total
#print axioms PC000597.sum_pairCount
#print axioms PC000597.singleReducedCoefficient_from_pair
#print axioms PC000597.pairedSingle_diagonal
#print axioms PC000597.pairedSingle_offdiagonal
#print axioms PC000597.pairedSingleMean_excited
#print axioms PC000597.pairedSingleMean_total
#print axioms PC000597.pairedSingleMean_condensate

namespace PC000597

def pairedPairScaled (N K : ℕ) (a : ℝ) (r s t w : Option (Fin K)) : ℝ :=
  (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)) *
    pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
      (pairedCoeff (N+2) K a) r s t w

theorem sectorPair_swap_left {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n m : ι → ℕ) (r s t w : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m) :
    sectorPair (N := N) n m s r t w = sectorPair (N := N) n m r s t w := by
  rw [sectorPair_formula n m s r t w hn hm,
    sectorPair_formula n m r s t w hn hm,
    pairRemainder_swap n s r,pairCount_swap n s r]
  simp only [pairValid_swap n s r]

theorem sectorPair_swap_right {N : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n m : ι → ℕ) (r s t w : ι)
    (hn : 0 < occupationMultiplicity (N := N+2) n)
    (hm : 0 < occupationMultiplicity (N := N+2) m) :
    sectorPair (N := N) n m r s w t = sectorPair (N := N) n m r s t w := by
  rw [sectorPair_formula n m r s w t hn hm,
    sectorPair_formula n m r s t w hn hm,
    pairRemainder_swap m w t,pairCount_swap m w t]
  simp only [pairValid_swap m w t]

theorem pairedPairScaled_swap_left (N K : ℕ) (a : ℝ) (r s t w : Option (Fin K))
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a s r t w = pairedPairScaled N K a r s t w := by
  unfold pairedPairScaled
  rw [pairedCoeff_pair_expansion,pairedCoeff_pair_expansion]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [sectorPair_swap_left _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN)]

theorem pairedPairScaled_swap_right (N K : ℕ) (a : ℝ) (r s t w : Option (Fin K))
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a r s w t = pairedPairScaled N K a r s t w := by
  unfold pairedPairScaled
  rw [pairedCoeff_pair_expansion,pairedCoeff_pair_expansion]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [sectorPair_swap_right _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN)]

theorem pairedPairScaled_reverse (N K : ℕ) (a : ℝ) (r s t w : Option (Fin K)) :
    pairedPairScaled N K a t w r s = pairedPairScaled N K a r s t w := by
  unfold pairedPairScaled pairReducedCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pairedPairScaled_one_excited (N K : ℕ) (a : ℝ) (j : Fin K)
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a (some j) none none none = 0 := by
  unfold pairedPairScaled
  rw [pairedCoeff_parity_zero N K a (some j) none none none j hN (by simp),mul_zero]

/-- Three excited slots always contain a mode whose parity changes. -/
theorem pairedPairScaled_three_excited (N K : ℕ) (a : ℝ) (j k l : Fin K)
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a none (some j) (some k) (some l) = 0 := by
  unfold pairedPairScaled
  have hz : pairReducedCoefficient (N := N) (pairedCoeff (N+2) K a)
      (pairedCoeff (N+2) K a) none (some j) (some k) (some l) = 0 := by
    by_cases hjk : j = k
    · subst k
      by_cases hjl : j = l
      · subst l
        apply pairedCoeff_parity_zero N K a none (some j) (some j) (some j) j hN
        simp
      · apply pairedCoeff_parity_zero N K a none (some j) (some j) (some l) l hN
        simp [hjl]
    · by_cases hjl : j = l
      · subst l
        apply pairedCoeff_parity_zero N K a none (some j) (some k) (some j) k hN
        simp [hjk]
      · apply pairedCoeff_parity_zero N K a none (some j) (some k) (some l) j hN
        simp [Ne.symm hjk,Ne.symm hjl]
  rw [hz,mul_zero]

theorem pairedPairScaled_mixed_ne_zero (N K : ℕ) (a : ℝ) (j k : Fin K)
    (hjk : j ≠ k) (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a none (some j) none (some k) = 0 := by
  unfold pairedPairScaled
  rw [pairedCoeff_parity_zero N K a none (some j) none (some k) j hN
    (by simp [Ne.symm hjk]),mul_zero]

theorem pairedPairScaled_pair_ne_zero (N K : ℕ) (a : ℝ) (j k : Fin K)
    (hjk : j ≠ k) (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a (some j) (some k) none none = 0 := by
  unfold pairedPairScaled
  rw [pairedCoeff_parity_zero N K a (some j) (some k) none none j hN
    (by simp [Ne.symm hjk]),mul_zero]

theorem pairedPairScaled_diagonal (N K : ℕ) (a : ℝ) (r s : Option (Fin K))
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a r s r s = pairedDiagonalSum (N+2) K a r s :=
  pairedCoeff_diagonal N K a r s hN

theorem pairedPairScaled_pair (N K : ℕ) (a : ℝ) (j : Fin K)
    (hN : 2*K ≤ N+2) :
    pairedPairScaled N K a (some j) (some j) none none =
      pairedExcitationSum (N+2) K a j :=
  pairedCoeff_pair_excitation N K a j hN

/-- Real two-body integrals are unchanged when bra and ket are exchanged. -/
theorem twoBodyOrbitalMatrix_reverse {ι : Type*} (u : ι → Position → ℝ)
    (W : Position × Position → ℝ) (r s t w : ι) :
    twoBodyOrbitalMatrix u W t w r s = twoBodyOrbitalMatrix u W r s t w := by
  unfold twoBodyOrbitalMatrix
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem twoBodyOrbitalMatrix_coordinate_swap {ι : Type*} (u : ι → Position → ℝ)
    (W : Position × Position → ℝ) (hW : ∀ z, W z.swap = W z)
    (r s t w : ι) :
    twoBodyOrbitalMatrix u W s r w t = twoBodyOrbitalMatrix u W r s t w := by
  unfold twoBodyOrbitalMatrix
  let f (z : Position × Position) :=
    W z * (u s z.1 * u w z.1) * (u r z.2 * u t z.2)
  change (∫ z, f z ∂(volume.prod volume)) = _
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards [] with z
  dsimp [f]
  rw [hW]
  ring

/-- The off-diagonal pairing integral is exactly the exchange integral. -/
theorem twoBodyOrbitalMatrix_pair_exchange {ι : Type*} (u : ι → Position → ℝ)
    (W : Position × Position → ℝ) (r s : ι) :
    twoBodyOrbitalMatrix u W s s r r = twoBodyOrbitalMatrix u W r s s r := by
  unfold twoBodyOrbitalMatrix
  apply integral_congr_ae
  filter_upwards [] with z
  ring

end PC000597

#print axioms PC000597.sectorPair_swap_left
#print axioms PC000597.sectorPair_swap_right
#print axioms PC000597.pairedPairScaled_swap_left
#print axioms PC000597.pairedPairScaled_swap_right
#print axioms PC000597.pairedPairScaled_reverse
#print axioms PC000597.pairedPairScaled_one_excited
#print axioms PC000597.pairedPairScaled_three_excited
#print axioms PC000597.pairedPairScaled_mixed_ne_zero
#print axioms PC000597.pairedPairScaled_pair_ne_zero
#print axioms PC000597.pairedPairScaled_diagonal
#print axioms PC000597.pairedPairScaled_pair
#print axioms PC000597.twoBodyOrbitalMatrix_reverse
#print axioms PC000597.twoBodyOrbitalMatrix_coordinate_swap
#print axioms PC000597.twoBodyOrbitalMatrix_pair_exchange
namespace PC000597


def pairedWeightedMatrix (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ)
    (r s t w : Option (Fin K)) : ℝ :=
  pairedPairScaled N K a r s t w * twoBodyOrbitalMatrix u W r s t w

def pairedTwoBodyScaledSum (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ) : ℝ :=
  ∑ r : Option (Fin K), ∑ s : Option (Fin K), ∑ t : Option (Fin K),
    ∑ w : Option (Fin K), pairedWeightedMatrix N K a u W r s t w

def pairedExcitedOnlySum (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ) : ℝ :=
  ∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, ∑ m : Fin K,
    pairedWeightedMatrix N K a u W (some j) (some k) (some l) (some m)


/-- Exact 0001 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0001 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none none none (some j)) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_reverse N K a none (some j) none none,
    pairedPairScaled_swap_left N K a (some j) none none none hN]
  rw [pairedPairScaled_one_excited N K a j hN, zero_mul]

/-- Exact 0010 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0010 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none none (some j) none) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_reverse N K a (some j) none none none]
  rw [pairedPairScaled_one_excited N K a j hN, zero_mul]

/-- Exact 0011 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0011 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none none (some j) (some k)) =
    ∑ j : Fin K, pairedExcitationSum (N+2) K a j *
      twoBodyOrbitalMatrix u W none (some j) (some j) none := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_reverse N K a (some j) (some j) none none]
    rw [pairedPairScaled_pair N K a j hN]
    rw [twoBodyOrbitalMatrix_reverse u W (some j) (some j) none none,
      twoBodyOrbitalMatrix_pair_exchange u W none (some j)]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_reverse N K a (some j) (some k) none none]
    rw [pairedPairScaled_pair_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 0100 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0100 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none (some j) none none) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_swap_left N K a (some j) none none none hN]
  rw [pairedPairScaled_one_excited N K a j hN, zero_mul]

/-- Exact 0101 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0101 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none (some j) none (some k)) =
    ∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
      twoBodyOrbitalMatrix u W none (some j) none (some j) := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_diagonal N K a none (some j) hN]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_mixed_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 0110 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0110 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none (some j) (some k) none) =
    ∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
      twoBodyOrbitalMatrix u W none (some j) (some j) none := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_right N K a none (some j) none (some j) hN]
    rw [pairedPairScaled_diagonal N K a none (some j) hN]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_right N K a none (some j) none (some k) hN]
    rw [pairedPairScaled_mixed_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 0111 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_0111 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W none (some j) (some k) (some l)) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_three_excited N K a j k l hN, zero_mul]

/-- Exact 1000 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1000 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, pairedWeightedMatrix N K a u W (some j) none none none) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_one_excited N K a j hN, zero_mul]

/-- Exact 1001 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1001 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) none none (some k)) =
    ∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
      twoBodyOrbitalMatrix u W none (some j) (some j) none := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_left N K a none (some j) none (some j) hN]
    rw [pairedPairScaled_diagonal N K a none (some j) hN]
    rw [twoBodyOrbitalMatrix_reverse u W none (some j) (some j) none]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_left N K a none (some j) none (some k) hN]
    rw [pairedPairScaled_mixed_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 1010 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1010 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) none (some k) none) =
    ∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
      twoBodyOrbitalMatrix u W none (some j) none (some j) := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_left N K a none (some j) (some j) none hN,
      pairedPairScaled_swap_right N K a none (some j) none (some j) hN]
    rw [pairedPairScaled_diagonal N K a none (some j) hN]
    rw [twoBodyOrbitalMatrix_coordinate_swap u W hW none (some j) none (some j)]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_swap_left N K a none (some j) (some k) none hN,
      pairedPairScaled_swap_right N K a none (some j) none (some k) hN]
    rw [pairedPairScaled_mixed_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 1011 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1011 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) none (some k) (some l)) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_swap_left N K a none (some j) (some k) (some l) hN]
  rw [pairedPairScaled_three_excited N K a j k l hN, zero_mul]

/-- Exact 1100 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1100 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) none none) =
    ∑ j : Fin K, pairedExcitationSum (N+2) K a j *
      twoBodyOrbitalMatrix u W none (some j) (some j) none := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · unfold pairedWeightedMatrix
    rw [pairedPairScaled_pair N K a j hN]
    rw [twoBodyOrbitalMatrix_pair_exchange u W none (some j)]
  · intro k _ hk
    unfold pairedWeightedMatrix
    rw [pairedPairScaled_pair_ne_zero N K a j k (Ne.symm hk) hN, zero_mul]
  · simp

/-- Exact 1101 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1101 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) none (some l)) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_reverse N K a none (some l) (some j) (some k)]
  rw [pairedPairScaled_three_excited N K a l j k hN, zero_mul]

/-- Exact 1110 channel (1 denotes an excited orbital). -/
theorem pairedWeightedMatrix_sum_1110 (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) :
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) (some l) none) =
    0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_reverse N K a (some l) none (some j) (some k),
    pairedPairScaled_swap_left N K a none (some l) (some j) (some k) hN]
  rw [pairedPairScaled_three_excited N K a l j k hN, zero_mul]

/-- All sixteen patterns in the exact four-orbital sum. -/
theorem pairedTwoBodyScaledSum_split (N K : ℕ) (a : ℝ) (u : Option (Fin K) → Position → ℝ)
    (W : Position × Position → ℝ) :
    pairedTwoBodyScaledSum N K a u W =
    (pairedWeightedMatrix N K a u W none none none none) +
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none none none (some j)) +
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none none (some j) none) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none none (some j) (some k)) +
    (∑ j : Fin K, pairedWeightedMatrix N K a u W none (some j) none none) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none (some j) none (some k)) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W none (some j) (some k) none) +
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W none (some j) (some k) (some l)) +
    (∑ j : Fin K, pairedWeightedMatrix N K a u W (some j) none none none) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) none none (some k)) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) none (some k) none) +
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) none (some k) (some l)) +
    (∑ j : Fin K, ∑ k : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) none none) +
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) none (some l)) +
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) (some l) none) +
    (∑ j : Fin K, ∑ k : Fin K, ∑ l : Fin K, ∑ m : Fin K, pairedWeightedMatrix N K a u W (some j) (some k) (some l) (some m)) := by
  unfold pairedTwoBodyScaledSum
  simp only [Fintype.sum_option, Finset.sum_add_distrib]
  ring

/-- Exact finite-N decomposition into condensate, direct, exchange,
    pair excitation, and purely excited interaction terms. -/
theorem pairedTwoBodyScaledSum_decomposition (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    pairedTwoBodyScaledSum N K a u W =
      pairedDiagonalSum (N+2) K a none none * twoBodyOrbitalMatrix u W none none none none +
      2 * (∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
        twoBodyOrbitalMatrix u W none (some j) none (some j)) +
      2 * (∑ j : Fin K, pairedDiagonalSum (N+2) K a none (some j) *
        twoBodyOrbitalMatrix u W none (some j) (some j) none) +
      2 * (∑ j : Fin K, pairedExcitationSum (N+2) K a j *
        twoBodyOrbitalMatrix u W none (some j) (some j) none) +
      pairedExcitedOnlySum N K a u W := by
  rw [pairedTwoBodyScaledSum_split]
  rw [pairedWeightedMatrix_sum_0001 N K a u W hN,
    pairedWeightedMatrix_sum_0010 N K a u W hN,
    pairedWeightedMatrix_sum_0011 N K a u W hW hN,
    pairedWeightedMatrix_sum_0100 N K a u W hN,
    pairedWeightedMatrix_sum_0101 N K a u W hW hN,
    pairedWeightedMatrix_sum_0110 N K a u W hW hN,
    pairedWeightedMatrix_sum_0111 N K a u W hN,
    pairedWeightedMatrix_sum_1000 N K a u W hN,
    pairedWeightedMatrix_sum_1001 N K a u W hW hN,
    pairedWeightedMatrix_sum_1010 N K a u W hW hN,
    pairedWeightedMatrix_sum_1011 N K a u W hN,
    pairedWeightedMatrix_sum_1100 N K a u W hW hN,
    pairedWeightedMatrix_sum_1101 N K a u W hN,
    pairedWeightedMatrix_sum_1110 N K a u W hN]
  unfold pairedExcitedOnlySum
  unfold pairedWeightedMatrix
  rw [pairedPairScaled_diagonal N K a none none hN]
  ring

end PC000597

#print axioms PC000597.pairedTwoBodyScaledSum_split
#print axioms PC000597.pairedTwoBodyScaledSum_decomposition

namespace PC000597

def configurationPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Configuration N ≃ᵐ Configuration N :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin N => Position) σ.symm

theorem configurationPerm_apply {N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : Configuration N) : configurationPerm σ x = x ∘ σ := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    σ.symm (β := fun _ : Fin N => Position) x (σ i)
  simpa [configurationPerm,Function.comp_def] using h

theorem configurationPerm_measurePreserving {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (configurationPerm σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin N => Position) σ.symm

/-- The actual configuration-space integral is invariant under relabeling. -/
theorem configuration_integral_perm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (f : Configuration N → ℝ) :
    (∫ x, f (x ∘ σ)) = ∫ x, f x := by
  have h := (configurationPerm_measurePreserving σ).integral_comp' f
  simpa only [configurationPerm_apply] using h

theorem configuration_integrable_perm {N : ℕ} (σ : Equiv.Perm (Fin N))
    (f : Configuration N → ℝ) (hf : Integrable f volume) :
    Integrable (fun x => f (x ∘ σ)) volume := by
  have h := (configurationPerm_measurePreserving σ).integrable_comp_of_integrable hf
  change Integrable (fun x => f (configurationPerm σ x)) volume at h
  simpa only [configurationPerm_apply] using h

/-- A permutation maps any ordered pair of distinct labels to any other. -/
theorem exists_perm_pair {N : ℕ} (i j k l : Fin N)
    (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin N), σ i = k ∧ σ j = l := by
  let τ := Equiv.swap i k
  have hi : τ i = k := Equiv.swap_apply_left _ _
  have hj : τ j ≠ k := by
    rw [← hi]
    exact fun h => hij (τ.injective h).symm
  let υ := Equiv.swap (τ j) l
  refine ⟨υ * τ, ?_, ?_⟩
  · change υ (τ i) = k
    rw [hi]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) hkl
  · change υ (τ j) = l
    exact Equiv.swap_apply_left _ _

/-- In a symmetric state all ordered distinct-particle pair expectations
    are exactly equal as configuration-space integrals. -/
theorem symmetric_pair_integral_eq {N : ℕ} (φ : Configuration N → ℝ)
    (W : Position × Position → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin N)) x, φ (x ∘ σ) = φ x)
    (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) :
    (∫ x, W (x i,x j) * (φ x)^2) =
      ∫ x, W (x k,x l) * (φ x)^2 := by
  obtain ⟨σ,hi,hj⟩ := exists_perm_pair i j k l hij hkl
  have h := configuration_integral_perm σ
    (fun x => W (x i,x j) * (φ x)^2)
  simpa only [Function.comp_apply,hi,hj,hφ] using h.symm

theorem symmetric_pair_integrable {N : ℕ} (φ : Configuration N → ℝ)
    (W : Position × Position → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin N)) x, φ (x ∘ σ) = φ x)
    (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l)
    (h : Integrable (fun x => W (x i,x j) * (φ x)^2) volume) :
    Integrable (fun x => W (x k,x l) * (φ x)^2) volume := by
  obtain ⟨σ,hi,hj⟩ := exists_perm_pair i j k l hij hkl
  have hp := configuration_integrable_perm σ
    (fun x => W (x i,x j) * (φ x)^2) h
  simpa only [Function.comp_apply,hi,hj,hφ] using hp

/-- Exact combinatorial factor for the unordered electron pairs. -/
theorem unordered_pair_sum_const (N : ℕ) (C : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then C else 0) =
      (N : ℝ)*((N : ℝ)-1)/2*C := by
  classical
  let S := ∑ i : Fin N, ∑ j : Fin N, if i < j then C else 0
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then C else 0) = S := by
    exact Finset.sum_comm
  have hterm (i j : Fin N) :
      (if i < j then C else 0) + (if j < i then C else 0) =
      (if i = j then 0 else C) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · subst j; simp
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
  have hrow (i : Fin N) : (∑ j : Fin N, if i = j then 0 else C) =
      ((N : ℝ)-1)*C := by
    have hdiag : (∑ j : Fin N, if i = j then C else 0) = C := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    have h : (∑ j : Fin N, if i = j then 0 else C) +
        (∑ j : Fin N, if i = j then C else 0) = ∑ _ : Fin N, C := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : i = j <;> simp [he]
    rw [hdiag] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    linarith
  have hdouble : S + S = (N : ℝ)*((N : ℝ)-1)*C := by
    calc
      _ = S + (∑ i : Fin N, ∑ j : Fin N, if j < i then C else 0) := by rw [hswap]
      _ = ∑ i : Fin N, ∑ j : Fin N,
          ((if i < j then C else 0) + (if j < i then C else 0)) := by
        unfold S
        simp only [Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else C := by simp_rw [hterm]
      _ = _ := by
        simp_rw [hrow]
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  change S = _
  linarith

/-- The actual expectation of the complete electron-electron term is the
    first-pair matrix element multiplied by N(N-1)/2. -/
theorem symmetric_twobody_energy {N : ℕ} (φ : Configuration (N+2) → ℝ)
    (W : Position × Position → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin (N+2))) x, φ (x ∘ σ) = φ x)
    (hi : Integrable (fun x => W (x 0,x (Fin.succ (0 : Fin (N+1)))) * (φ x)^2) volume) :
    (∫ x : Configuration (N+2),
      (∑ i : Fin (N+2), ∑ j : Fin (N+2),
        if i < j then W (x i,x j) else 0) * (φ x)^2) =
      (((N+2 : ℕ) : ℝ) * ((N+1 : ℕ) : ℝ)/2) *
      (∫ x : Configuration (N+2), W (x 0,x (Fin.succ (0 : Fin (N+1)))) * (φ x)^2) := by
  classical
  let j₀ := Fin.succ (0 : Fin (N+1))
  have hne : (0 : Fin (N+2)) ≠ j₀ := by simp [j₀]
  let f (i j : Fin (N+2)) (x : Configuration (N+2)) :=
    if i < j then W (x i,x j)*(φ x)^2 else 0
  have hf (i j : Fin (N+2)) : Integrable (f i j) volume := by
    by_cases h : i < j
    · simpa [f,h] using symmetric_pair_integrable φ W hφ 0 j₀ i j hne (ne_of_lt h) hi
    · simp [f,h]
  have he (x : Configuration (N+2)) :
      (∑ i : Fin (N+2), ∑ j : Fin (N+2),
        if i < j then W (x i,x j) else 0) * (φ x)^2 =
      ∑ i : Fin (N+2), ∑ j : Fin (N+2), f i j x := by
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [f,h]
  let C := ∫ x : Configuration (N+2), W (x 0,x j₀) * (φ x)^2
  calc
    _ = ∫ x, ∑ i, ∑ j, f i j x := by simp_rw [he]
    _ = ∑ i, ∫ x, ∑ j, f i j x := by
      apply integral_finsetSum
      intro i _
      exact integrable_finsetSum _ fun j _ => hf i j
    _ = ∑ i, ∑ j, ∫ x, f i j x := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ fun j _ => hf i j
    _ = ∑ i : Fin (N+2), ∑ j : Fin (N+2), if i < j then C else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j
      · simp only [f,h,if_true]
        exact symmetric_pair_integral_eq φ W hφ i j 0 j₀ (ne_of_lt h) hne
      · simp [f,h]
    _ = _ := by
      rw [unordered_pair_sum_const]
      push_cast
      dsimp [C,j₀]
      ring

end PC000597

#print axioms PC000597.configurationPerm_apply
#print axioms PC000597.configurationPerm_measurePreserving
#print axioms PC000597.configuration_integral_perm
#print axioms PC000597.configuration_integrable_perm
#print axioms PC000597.exists_perm_pair
#print axioms PC000597.symmetric_pair_integral_eq
#print axioms PC000597.symmetric_pair_integrable
#print axioms PC000597.unordered_pair_sum_const
#print axioms PC000597.symmetric_twobody_energy

namespace PC000597

def pairedCondensateBackground (N K : ℕ) (a : ℝ) : ℝ :=
  pairedDiagonalSum N K a none none -
    2*(N : ℝ)*pairedSingleMean N K a none + (N : ℝ)^2

def pairedMixedBackground (N K : ℕ) (a : ℝ) (j : Fin K) : ℝ :=
  pairedDiagonalSum N K a none (some j) -
    (N : ℝ)*pairedSingleMean N K a (some j)

theorem cast_mul_pred (n : ℕ) :
    (n : ℝ)*((n-1 : ℕ) : ℝ) = (n : ℝ)*((n : ℝ)-1) := by
  cases n with
  | zero => simp
  | succ n => simp [Nat.cast_succ] <;> ring

theorem pairedCondensateBackground_exact (N K : ℕ) (a : ℝ)
    (hN : 2*K ≤ N) :
    pairedCondensateBackground N K a =
      (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        (pairedAmplitude a S)^2 *
          (((2*S.card : ℕ) : ℝ)^2 + ((2*S.card : ℕ) : ℝ))) -
      (N : ℝ) := by
  classical
  let P := (Finset.univ : Finset (Fin K)).powerset
  let p (S : Finset (Fin K)) := (pairedAmplitude a S)^2
  let m (S : Finset (Fin K)) : ℝ := (2*S.card : ℕ)
  let n₀ (S : Finset (Fin K)) : ℝ := (N-2*S.card : ℕ)
  have hp : ∑ S ∈ P, p S = 1 := pairedAmplitude_normalized K a
  have hterm (S : Finset (Fin K)) : n₀ S = (N : ℝ)-m S := by
    have hcard : S.card ≤ K := by simpa using S.card_le_univ
    have hsub : 2*S.card ≤ N := by omega
    dsimp [n₀,m]
    rw [Nat.cast_sub hsub]
  have hd : pairedDiagonalSum N K a none none =
      ∑ S ∈ P, p S*(n₀ S*(n₀ S-1)) := by
    unfold pairedDiagonalSum
    apply Finset.sum_congr rfl
    intro S _
    simp only [pairCount,removeOccupation,pairedOccupation,if_true,p,n₀,cast_mul_pred]
  have hs : pairedSingleMean N K a none = ∑ S ∈ P, p S*n₀ S := rfl
  have hsum (C : ℝ) : (∑ S ∈ P, p S*C) = C := by
    rw [← Finset.sum_mul,hp,one_mul]
  unfold pairedCondensateBackground
  rw [hd,hs]
  calc
    _ = ∑ S ∈ P, p S*(n₀ S*(n₀ S-1)-2*(N : ℝ)*n₀ S+(N : ℝ)^2) := by
      simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      have hm : (∑ S ∈ P, p S*(2*(N : ℝ)*n₀ S)) =
          2*(N : ℝ)*(∑ S ∈ P, p S*n₀ S) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
      rw [hm,hsum]
    _ = ∑ S ∈ P, p S*(m S^2+m S-(N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [hterm]
      ring
    _ = _ := by
      simp_rw [mul_sub,Finset.sum_sub_distrib]
      rw [hsum]

theorem pairedMixedBackground_exact (N K : ℕ) (a : ℝ) (j : Fin K)
    (hN : 2*K ≤ N) :
    pairedMixedBackground N K a j =
      -(∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        (pairedAmplitude a S)^2 * ((2*S.card : ℕ) : ℝ) *
          ((if j ∈ S then 2 else 0 : ℕ) : ℝ)) := by
  classical
  unfold pairedMixedBackground pairedDiagonalSum pairedSingleMean
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  have hcard : S.card ≤ K := by simpa using S.card_le_univ
  have hsub : 2*S.card ≤ N := by omega
  have hne : (none : Option (Fin K)) ≠ some j := by simp
  simp only [pairCount,removeOccupation,pairedOccupation,if_neg hne,Nat.sub_zero]
  rw [Nat.cast_sub hsub]
  ring

/-- The exact N² cancellation leaves minus one condensate self-energy unit
    per particle, rather than an uncontrolled O(N²) error. -/
theorem pairedCondensateBackground_tendsto (K : ℕ) (a : ℝ) :
    Tendsto (fun N : ℕ => pairedCondensateBackground N K a / (N : ℝ))
      atTop (𝓝 (-1)) := by
  let C := ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        (pairedAmplitude a S)^2 *
          (((2*S.card : ℕ) : ℝ)^2 + ((2*S.card : ℕ) : ℝ))
  have h : Tendsto (fun N : ℕ => C/(N : ℝ)-1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using
      (tendsto_const_div_atTop_nhds_zero_nat C).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max (2*K) 1)] with N hN
  have hsize : 2*K ≤ N := (le_max_left _ _).trans hN
  have hn : (N : ℝ) ≠ 0 := by
    have h : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hN)
    exact_mod_cast (Nat.ne_of_gt h)
  rw [pairedCondensateBackground_exact N K a hsize]
  change C/(N : ℝ)-1 = (C-(N : ℝ))/(N : ℝ)
  rw [sub_div,div_self hn]

theorem pairedMixedBackground_tendsto (K : ℕ) (a : ℝ) (j : Fin K) :
    Tendsto (fun N : ℕ => pairedMixedBackground N K a j / (N : ℝ))
      atTop (𝓝 0) := by
  let C := -(∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
    (pairedAmplitude a S)^2 * ((2*S.card : ℕ) : ℝ) *
      ((if j ∈ S then 2 else 0 : ℕ) : ℝ))
  apply (tendsto_const_div_atTop_nhds_zero_nat C).congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  rw [pairedMixedBackground_exact N K a j hN]

/-- For a fixed pair of excited slots the remainder's condensate entry is
    untouched. Equality of two remainders is independent of total N once
    every chosen sector is feasible. -/
theorem excitedRemainder_eq_iff (N M K : ℕ) (S T : Finset (Fin K))
    (j k l m : Fin K) (hN : 2*K ≤ N) (hM : 2*K ≤ M) :
    pairRemainder (pairedOccupation N K S) (some j) (some k) =
      pairRemainder (pairedOccupation N K T) (some l) (some m) ↔
    pairRemainder (pairedOccupation M K S) (some j) (some k) =
      pairRemainder (pairedOccupation M K T) (some l) (some m) := by
  have hs : S.card ≤ K := by simpa using S.card_le_univ
  have ht : T.card ≤ K := by simpa using T.card_le_univ
  constructor <;> intro he <;> funext i <;> cases i with
  | none =>
    have hh := congrFun he none
    simp only [pairRemainder,removeOccupation,pairedOccupation] at hh ⊢
    simp at hh ⊢
    omega
  | some i =>
    have hh := congrFun he (some i)
    exact hh

/-- All-excited sector matrix coefficients are constant for sufficiently
    large total particle number. No asymptotic estimate is assumed. -/
theorem pairedSector_excited_const (N M K : ℕ) (S T : Finset (Fin K))
    (j k l m : Fin K) (hN : 2*K ≤ N+2) (hM : 2*K ≤ M+2) :
    sectorPair (N := N) (pairedOccupation (N+2) K S)
      (pairedOccupation (N+2) K T) (some j) (some k) (some l) (some m) =
    sectorPair (N := M) (pairedOccupation (M+2) K S)
      (pairedOccupation (M+2) K T) (some j) (some k) (some l) (some m) := by
  rw [sectorPair_formula _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hN)
    (pairedOccupation_multiplicity_pos _ _ T hN),
    sectorPair_formula _ _ _ _ _ _
    (pairedOccupation_multiplicity_pos _ _ S hM)
    (pairedOccupation_multiplicity_pos _ _ T hM)]
  have h := excitedRemainder_eq_iff (N+2) (M+2) K S T j k l m hN hM
  simp only [h,pairValid,pairCount,removeOccupation,pairedOccupation] <;> rfl

theorem pairedPairScaled_excited_const (N M K : ℕ) (a : ℝ)
    (j k l m : Fin K) (hN : 2*K ≤ N+2) (hM : 2*K ≤ M+2) :
    pairedPairScaled N K a (some j) (some k) (some l) (some m) =
      pairedPairScaled M K a (some j) (some k) (some l) (some m) := by
  unfold pairedPairScaled
  rw [pairedCoeff_pair_expansion,pairedCoeff_pair_expansion]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [pairedSector_excited_const N M K S T j k l m hN hM]

theorem pairedExcitedOnlySum_const (N M K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ)
    (hN : 2*K ≤ N+2) (hM : 2*K ≤ M+2) :
    pairedExcitedOnlySum N K a u W = pairedExcitedOnlySum M K a u W := by
  unfold pairedExcitedOnlySum pairedWeightedMatrix
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [pairedPairScaled_excited_const N M K a j k l m hN hM]

theorem pairedExcitedOnlySum_tendsto (K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ) :
    Tendsto (fun N : ℕ => pairedExcitedOnlySum N K a u W / ((N+2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  let C := pairedExcitedOnlySum (2*K) K a u W
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 2)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  have hsize : 2*K ≤ N+2 := by omega
  change C / ((N+2 : ℕ) : ℝ) = _
  rw [pairedExcitedOnlySum_const N (2*K) K a u W hsize (by omega)]

end PC000597

#print axioms PC000597.cast_mul_pred
#print axioms PC000597.pairedCondensateBackground_exact
#print axioms PC000597.pairedMixedBackground_exact
#print axioms PC000597.pairedCondensateBackground_tendsto
#print axioms PC000597.pairedMixedBackground_tendsto
#print axioms PC000597.excitedRemainder_eq_iff
#print axioms PC000597.pairedSector_excited_const
#print axioms PC000597.pairedPairScaled_excited_const
#print axioms PC000597.pairedExcitedOnlySum_const
#print axioms PC000597.pairedExcitedOnlySum_tendsto

namespace PC000597

/-- The finite scalar expression for the continuous-background Coulomb
    energy. Its equality to the actual configuration integral is proved
    separately, using the one- and two-body reductions. -/
def pairedBackgroundScalar (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ) : ℝ :=
  pairedTwoBodyScaledSum N K a u W / 2 -
    ((N+2 : ℕ) : ℝ) * (∑ r : Option (Fin K),
      pairedSingleMean (N+2) K a r * twoBodyOrbitalMatrix u W none r none r) +
    ((N+2 : ℕ) : ℝ)^2/2 * twoBodyOrbitalMatrix u W none none none none

theorem pairedBackgroundScalar_decomposition (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) (hN : 2*K ≤ N+2) :
    pairedBackgroundScalar N K a u W =
      pairedCondensateBackground (N+2) K a *
        twoBodyOrbitalMatrix u W none none none none/2 +
      (∑ j : Fin K, pairedMixedBackground (N+2) K a j *
        twoBodyOrbitalMatrix u W none (some j) none (some j)) +
      (∑ j : Fin K,
        (pairedDiagonalSum (N+2) K a none (some j) +
          pairedExcitationSum (N+2) K a j) *
          twoBodyOrbitalMatrix u W none (some j) (some j) none) +
      pairedExcitedOnlySum N K a u W/2 := by
  unfold pairedBackgroundScalar
  rw [pairedTwoBodyScaledSum_decomposition N K a u W hW hN,Fintype.sum_option]
  unfold pairedCondensateBackground pairedMixedBackground
  simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have h : (∑ j : Fin K, ((N+2 : ℕ) : ℝ) *
      pairedSingleMean (N+2) K a (some j) *
        twoBodyOrbitalMatrix u W none (some j) none (some j)) =
      ((N+2 : ℕ) : ℝ) * ∑ j : Fin K, pairedSingleMean (N+2) K a (some j) *
        twoBodyOrbitalMatrix u W none (some j) none (some j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  ring

/-- The full finite-mode Coulomb energy limit, including the subtraction
    of the continuous background and every four-index interaction channel.
    This is equation (9) of the working proof, at the reduced-matrix level. -/
theorem pairedBackgroundScalar_tendsto (K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (W : Position × Position → ℝ)
    (hW : ∀ z, W z.swap = W z) :
    Tendsto (fun N : ℕ => pairedBackgroundScalar N K a u W / ((N+2 : ℕ) : ℝ))
      atTop (𝓝 (-(twoBodyOrbitalMatrix u W none none none none)/2 -
        ((Real.sqrt 2*a-2*a^2)/(1+a^2)) *
          ∑ j : Fin K, twoBodyOrbitalMatrix u W none (some j) (some j) none)) := by
  let D := twoBodyOrbitalMatrix u W none none none none
  let d (j : Fin K) := twoBodyOrbitalMatrix u W none (some j) none (some j)
  let X (j : Fin K) := twoBodyOrbitalMatrix u W none (some j) (some j) none
  let β := (Real.sqrt 2*a-2*a^2)/(1+a^2)
  have h₀ : Tendsto (fun N : ℕ =>
      (pairedCondensateBackground (N+2) K a / ((N+2 : ℕ) : ℝ))*D/2)
      atTop (𝓝 (-D/2)) := by
    have h := (pairedCondensateBackground_tendsto K a).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def,neg_mul,one_mul] using (h.mul (tendsto_const_nhds (x := D))).div_const 2
  have hd (j : Fin K) : Tendsto (fun N : ℕ =>
      (pairedMixedBackground (N+2) K a j / ((N+2 : ℕ) : ℝ))*d j)
      atTop (𝓝 0) := by
    have h := (pairedMixedBackground_tendsto K a j).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def,zero_mul] using h.mul (tendsto_const_nhds (x := d j))
  have hs : Tendsto (fun N : ℕ =>
      ∑ j : Fin K, (pairedMixedBackground (N+2) K a j / ((N+2 : ℕ) : ℝ))*d j)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hd j)
  have hx (j : Fin K) : Tendsto (fun N : ℕ =>
      (pairedDiagonalSum (N+2) K a none (some j)/((N+2 : ℕ) : ℝ) +
       pairedExcitationSum (N+2) K a j/((N+2 : ℕ) : ℝ))*X j)
      atTop (𝓝 (-β*X j)) := by
    have h₁ := (pairedDiagonalSum_condensate_excited_tendsto K a j).comp (tendsto_add_atTop_nat 2)
    have h₂ := (pairedExcitationSum_tendsto K a j).comp (tendsto_add_atTop_nat 2)
    have he : 2*a^2/(1+a^2)+(-Real.sqrt 2*a/(1+a^2)) = -β := by
      dsimp [β]
      ring
    rw [← he]
    exact (h₁.add h₂).mul (tendsto_const_nhds (x := X j))
  have hxs : Tendsto (fun N : ℕ => ∑ j : Fin K,
      (pairedDiagonalSum (N+2) K a none (some j)/((N+2 : ℕ) : ℝ) +
       pairedExcitationSum (N+2) K a j/((N+2 : ℕ) : ℝ))*X j)
      atTop (𝓝 (-β*∑ j, X j)) := by
    rw [Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ (fun j _ => hx j)
  have hrest : Tendsto (fun N : ℕ => pairedExcitedOnlySum N K a u W /
      ((N+2 : ℕ) : ℝ)/2) atTop (𝓝 0) := by
    simpa using (pairedExcitedOnlySum_tendsto K a u W).div_const 2
  have h := ((h₀.add hs).add hxs).add hrest
  simp only [add_zero] at h
  change Tendsto _ atTop (𝓝 (-D/2-β*∑ j, X j))
  rw [sub_eq_add_neg, ← neg_mul]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  rw [pairedBackgroundScalar_decomposition N K a u W hW (by omega)]
  simp only [add_div,Finset.sum_div]
  dsimp [D,d,X]
  have hd' : (∑ j : Fin K, pairedMixedBackground (N+2) K a j *
      twoBodyOrbitalMatrix u W none (some j) none (some j) / ((N+2 : ℕ) : ℝ)) =
      ∑ j : Fin K, (pairedMixedBackground (N+2) K a j / ((N+2 : ℕ) : ℝ)) *
      twoBodyOrbitalMatrix u W none (some j) none (some j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hx' : (∑ j : Fin K,
      (pairedDiagonalSum (N+2) K a none (some j)+pairedExcitationSum (N+2) K a j) *
        twoBodyOrbitalMatrix u W none (some j) (some j) none / ((N+2 : ℕ) : ℝ)) =
      ∑ j : Fin K, (pairedDiagonalSum (N+2) K a none (some j)/((N+2 : ℕ) : ℝ) +
        pairedExcitationSum (N+2) K a j/((N+2 : ℕ) : ℝ)) *
        twoBodyOrbitalMatrix u W none (some j) (some j) none := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hd',hx']
  ring

end PC000597

#print axioms PC000597.pairedBackgroundScalar_decomposition
#print axioms PC000597.pairedBackgroundScalar_tendsto

namespace PC000597

/-- Explicit extraction of the first two particle coordinates and all
    remaining spectator coordinates. It preserves the actual product volume. -/
theorem configurationSplitPair_measurePreserving (n : ℕ) :
    MeasurePreserving
      (fun x : Configuration (n+2) =>
        ((x 0,x (Fin.succ (0 : Fin (n+1)))),
          fun i : Fin n => x i.succ.succ)) volume volume := by
  let e₁ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+2) => Position) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+1) => Position) 0
  let e₃ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Position) e₂
  let e₄ : (Position × Position) × Configuration n ≃ᵐ
      Position × (Position × Configuration n) := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving e₁ := volume_preserving_piFinSuccAbove _ _
  have h₂ : MeasurePreserving e₂ := volume_preserving_piFinSuccAbove _ _
  have h₃ : MeasurePreserving e₃ :=
    MeasurePreserving.prod (MeasurePreserving.id volume) h₂
  have h₄ : MeasurePreserving e₄ :=
    measurePreserving_prodAssoc volume volume volume
  have hp := (h₁.trans h₃).trans h₄.symm
  convert hp using 1
  funext x
  change ((x 0,x (Fin.succ (0 : Fin (n+1)))), fun i : Fin n => x i.succ.succ) =
    e₄.symm (e₃ (e₁ x))
  rfl

/-- A locally integrable pair kernel remains locally integrable on the
    complete finite configuration space. -/
theorem pairKernel_configuration_locallyIntegrable (n : ℕ)
    (W : Position × Position → ℝ)
    (hW : LocallyIntegrable W (volume.prod volume)) :
    LocallyIntegrable (fun x : Configuration (n+2) =>
      W (x 0,x (Fin.succ (0 : Fin (n+1))))) volume := by
  let f (x : Configuration (n+2)) : (Position × Position) × Configuration n :=
    ((x 0,x (Fin.succ (0 : Fin (n+1)))), fun i : Fin n => x i.succ.succ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hW' : LocallyIntegrable (fun z : (Position × Position) × Configuration n => W z.1)
      volume := localIntegrable_prod_fst hW
  exact localIntegrable_measurePreserving_comp (f := f)
    (g := fun z : (Position × Position) × Configuration n => W z.1)
    hf (configurationSplitPair_measurePreserving n) hW'

theorem orbitalTensor_hasCompactSupport {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a : Fin N → ι) (K : Set Position) (hK : IsCompact K)
    (hz : ∀ j x, x ∉ K → u j x = 0) :
    HasCompactSupport (orbitalTensor u a) := by
  apply HasCompactSupport.intro (isCompact_univ_pi fun _ : Fin N => hK)
  intro x hx
  have h : ∃ i : Fin N, x i ∉ K := by
    by_contra! hh
    apply hx
    exact fun i _ => hh i
  obtain ⟨i,hi⟩ := h
  unfold orbitalTensor
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz (a i) (x i) hi)

theorem orbitalTensor_continuous {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (a : Fin N → ι) (hu : ∀ j, Continuous (u j)) :
    Continuous (orbitalTensor u a) := by
  unfold orbitalTensor
  fun_prop

/-- Discharge the integrability hypothesis of the reduced two-body theorem
    for any locally integrable pair kernel, in particular the exact Coulomb
    kernel, using compact support of the actual product orbitals. -/
theorem orbitalTensor_twobody_integrable (n : ℕ) {ι : Type*}
    (u : ι → Position → ℝ) (a b : Fin (n+2) → ι)
    (W : Position × Position → ℝ) (hW : LocallyIntegrable W (volume.prod volume))
    (K : Set Position) (hK : IsCompact K)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ K → u j x = 0) :
    Integrable (fun x : Configuration (n+2) =>
      W (x 0,x (Fin.succ (0 : Fin (n+1)))) *
        orbitalTensor u a x * orbitalTensor u b x) volume := by
  have hf : Continuous (fun x => orbitalTensor u a x * orbitalTensor u b x) :=
    (orbitalTensor_continuous u a hu).mul (orbitalTensor_continuous u b hu)
  have hc : HasCompactSupport (fun x => orbitalTensor u a x * orbitalTensor u b x) :=
    (orbitalTensor_hasCompactSupport u a K hK hz).mul_right
  have h := LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
    (pairKernel_configuration_locallyIntegrable n W hW) hf hc
  simpa only [smul_eq_mul,mul_assoc] using h

theorem linearTensor_twobody_integrable {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (W : Position × Position → ℝ)
    (c d : (Fin (N+2) → ι) → ℝ)
    (hi : ∀ a b : Fin (N+2) → ι, Integrable
      (fun x : Configuration (N+2) =>
        W (x 0,x (Fin.succ (0 : Fin (N+1)))) *
          orbitalTensor u a x * orbitalTensor u b x) volume) :
    Integrable (fun x : Configuration (N+2) =>
      W (x 0,x (Fin.succ (0 : Fin (N+1)))) *
        linearTensor u c x * linearTensor u d x) volume := by
  classical
  let f (a b : Fin (N+2) → ι) (x : Configuration (N+2)) : ℝ :=
    (c a*d b)*(W (x 0,x (Fin.succ (0 : Fin (N+1)))) *
      orbitalTensor u a x * orbitalTensor u b x)
  have he (x : Configuration (N+2)) :
      W (x 0,x (Fin.succ (0 : Fin (N+1)))) *
        linearTensor u c x * linearTensor u d x =
        ∑ a, ∑ b, f a b x := by
    unfold linearTensor
    rw [mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [f]
    ring
  simp_rw [he]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  exact (hi a b).const_mul _

/-- The complete actual two-electron repulsion of the paired spatial state
    equals half the reduced matrix sum, with the true Coulomb singularity
    admitted through the previous integrability theorem. -/
theorem pairedSpatialState_twobody_energy (N K : ℕ)
    (u : Option (Fin K) → Position → ℝ) (a : ℝ)
    (W : Position × Position → ℝ)
    (hW : LocallyIntegrable W (volume.prod volume))
    (L : Set Position) (hL : IsCompact L)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ L → u j x = 0)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x : Configuration (N+2),
      (∑ i : Fin (N+2), ∑ j : Fin (N+2),
        if i < j then W (x i,x j) else 0) *
          (pairedSpatialState (N+2) K u a x)^2) =
      pairedTwoBodyScaledSum N K a u W / 2 := by
  let φ := pairedSpatialState (N+2) K u a
  let c := pairedCoeff (N+2) K a
  have hi (b d : Fin (N+2) → Option (Fin K)) :
      Integrable (fun x : Configuration (N+2) =>
        W (x 0,x (Fin.succ (0 : Fin (N+1)))) *
          orbitalTensor u b x * orbitalTensor u d x) volume :=
    orbitalTensor_twobody_integrable N u b d W hW L hL hu hz
  have hf : Integrable (fun x : Configuration (N+2) =>
      W (x 0,x (Fin.succ (0 : Fin (N+1)))) * (φ x)^2) volume := by
    have h := linearTensor_twobody_integrable u W c c hi
    simpa only [φ,c,pairedSpatialState_eq_linearTensor,pow_two,mul_assoc] using h
  rw [symmetric_twobody_energy φ W (pairedSpatialState_symmetric (N+2) K u a) hf]
  have hfirst : (∫ x : Configuration (N+2),
      W (x 0,x (Fin.succ (0 : Fin (N+1)))) * (φ x)^2) =
      ∑ r : Option (Fin K), ∑ s : Option (Fin K), ∑ t : Option (Fin K), ∑ w : Option (Fin K),
        pairReducedCoefficient (N := N) c c r s t w *
          twoBodyOrbitalMatrix u W r s t w := by
    simpa only [φ,c,pairedSpatialState_eq_linearTensor,pow_two,mul_assoc] using
      linearTensor_twobody_reduced u W c c hi ho
  rw [hfirst]
  unfold pairedTwoBodyScaledSum pairedWeightedMatrix pairedPairScaled
  simp only [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro w _
  dsimp [c]
  ring

end PC000597

#print axioms PC000597.configurationSplitPair_measurePreserving
#print axioms PC000597.pairKernel_configuration_locallyIntegrable
#print axioms PC000597.orbitalTensor_hasCompactSupport
#print axioms PC000597.orbitalTensor_continuous
#print axioms PC000597.orbitalTensor_twobody_integrable
#print axioms PC000597.linearTensor_twobody_integrable
#print axioms PC000597.pairedSpatialState_twobody_energy

namespace PC000597

/-- A product state with an arbitrary replacement of the first orbital.
    This covers multiplication by a potential and differentiation of the
    first particle, with the same spectator orbital family. -/
def headTensor {N : ℕ} {ι : Type*}
    (u v : ι → Position → ℝ) (r : ι) (b : Fin N → ι)
    (x : Configuration (N+1)) : ℝ :=
  v r (x 0) * orbitalTensor u b (fun i => x i.succ)

theorem headTensor_eq_orbitalTensor {N : ℕ} {ι : Type*}
    (u : ι → Position → ℝ) (r : ι) (b : Fin N → ι) (x : Configuration (N+1)) :
    headTensor u u r b x = orbitalTensor u (Fin.cons r b) x := by
  unfold headTensor orbitalTensor
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem headTensor_overlap {N : ℕ} {ι : Type*}
    (u v w : ι → Position → ℝ) (r t : ι) (b d : Fin N → ι) :
    (∫ x : Configuration (N+1), headTensor u v r b x * headTensor u w t d x) =
      (∫ y, v r y * w t y) * (∫ x, orbitalTensor u b x * orbitalTensor u d x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => Position) 0
  have h : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  let F (z : Position × Configuration N) :=
    (v r z.1 * w t z.1) * (orbitalTensor u b z.2 * orbitalTensor u d z.2)
  calc
    _ = ∫ x : Configuration (N+1), F (e x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      change headTensor u v r b x * headTensor u w t d x =
        (v r (x 0) * w t (x 0)) *
          (orbitalTensor u b (fun i => x i.succ) *
            orbitalTensor u d (fun i => x i.succ))
      unfold headTensor
      ring
    _ = ∫ z : Position × Configuration N, F z := h.integral_comp' F
    _ = _ := by
      change (∫ z : Position × Configuration N,
        (v r z.1 * w t z.1) * (orbitalTensor u b z.2 * orbitalTensor u d z.2)
          ∂(volume.prod volume)) = _
      exact integral_prod_mul (fun y : Position => v r y * w t y)
        (fun x : Configuration N => orbitalTensor u b x * orbitalTensor u d x)

theorem headTensor_product_integrable {N : ℕ} {ι : Type*}
    (u v w : ι → Position → ℝ) (r t : ι) (b d : Fin N → ι)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (hv : Integrable (fun y => v r y * w t y) volume) :
    Integrable (fun x : Configuration (N+1) =>
      headTensor u v r b x * headTensor u w t d x) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N+1) => Position) 0
  have h : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hp := hv.mul_prod (orbitalTensor_product_integrable u b d hi)
  have hc := h.integrable_comp_of_integrable hp
  apply hc.congr
  filter_upwards [] with x
  change (v r (e x).1 * w t (e x).1) *
      (orbitalTensor u b (e x).2 * orbitalTensor u d (e x).2) =
      headTensor u v r b x * headTensor u w t d x
  change (v r (x 0) * w t (x 0)) *
      (orbitalTensor u b (fun i => x i.succ) *
        orbitalTensor u d (fun i => x i.succ)) = _
  unfold headTensor
  ring

def headState {N : ℕ} {ι : Type*} [Fintype ι]
    (u v : ι → Position → ℝ) (c : (Fin (N+1) → ι) → ℝ)
    (x : Configuration (N+1)) : ℝ :=
  ∑ r : ι, ∑ b : Fin N → ι, c (Fin.cons r b) * headTensor u v r b x

theorem headState_eq_linearTensor {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin (N+1) → ι) → ℝ)
    (x : Configuration (N+1)) :
    headState u u c x = linearTensor u c x := by
  classical
  unfold headState linearTensor
  simp_rw [headTensor_eq_orbitalTensor]
  let f (b : Fin (N+1) → ι) := c b * orbitalTensor u b x
  change (∑ r : ι, ∑ b : Fin N → ι, f (Fin.cons r b)) = ∑ b, f b
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => ι)) f,
    Fintype.sum_prod_type]
  rfl

/-- Exact one-body reduced inner product, derived from the actual
    configuration-space integral, for any replacement orbitals. -/
theorem headState_overlap {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v w : ι → Position → ℝ) (c d : (Fin (N+1) → ι) → ℝ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (hv : ∀ j k, Integrable (fun y => v j y * w k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x, headState u v c x * headState u w d x) =
      ∑ r : ι, ∑ t : ι, singleReducedCoefficient (N := N) c d r t *
        (∫ y, v r y * w t y) := by
  classical
  let f (p q : ι × (Fin N → ι)) (x : Configuration (N+1)) : ℝ :=
    (c (Fin.cons p.1 p.2) * d (Fin.cons q.1 q.2)) *
      (headTensor u v p.1 p.2 x * headTensor u w q.1 q.2 x)
  have hf (p q : ι × (Fin N → ι)) : Integrable (f p q) volume :=
    (headTensor_product_integrable u v w p.1 q.1 p.2 q.2 hi (hv p.1 q.1)).const_mul _
  have he (x : Configuration (N+1)) :
      headState u v c x * headState u w d x =
        ∑ p : ι × (Fin N → ι), ∑ q : ι × (Fin N → ι), f p q x := by
    have h₁ : headState u v c x =
        ∑ p : ι × (Fin N → ι), c (Fin.cons p.1 p.2) *
          headTensor u v p.1 p.2 x := by
      unfold headState
      rw [Fintype.sum_prod_type]
    have h₂ : headState u w d x =
        ∑ q : ι × (Fin N → ι), d (Fin.cons q.1 q.2) *
          headTensor u w q.1 q.2 x := by
      unfold headState
      rw [Fintype.sum_prod_type]
    rw [h₁,h₂,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    dsimp [f]
    ring
  calc
    _ = ∫ x, ∑ p, ∑ q, f p q x := by simp_rw [he]
    _ = ∑ p, ∫ x, ∑ q, f p q x := by
      apply integral_finsetSum
      intro p _
      exact integrable_finsetSum _ fun q _ => hf p q
    _ = ∑ p, ∑ q, ∫ x, f p q x := by
      apply Finset.sum_congr rfl
      intro p _
      exact integral_finsetSum _ fun q _ => hf p q
    _ = ∑ r : ι, ∑ b : Fin N → ι, ∑ t : ι, ∑ e : Fin N → ι,
        (c (Fin.cons r b) * d (Fin.cons t e)) *
          ((∫ y, v r y * w t y) * (if b = e then 1 else 0)) := by
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [f]
      rw [integral_const_mul,headTensor_overlap,orbitalTensor_orthonormal u ho]
    _ = ∑ r : ι, ∑ b : Fin N → ι, ∑ t : ι,
        (c (Fin.cons r b) * d (Fin.cons t b)) * (∫ y, v r y * w t y) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single b]
      · simp
      · intro e _ he
        simp [Ne.symm he]
      · simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      unfold singleReducedCoefficient
      rw [Finset.sum_mul]

/-- The actual single-coordinate quadratic form in the paired trial state
    is diagonal in the orbital labels; this includes the background and
    the derivative form. -/
theorem pairedHeadState_overlap (N K : ℕ) (a : ℝ)
    (u v w : Option (Fin K) → Position → ℝ)
    (hN : 2*K ≤ N+2)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (hv : ∀ j k, Integrable (fun y => v j y * w k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    ((N+2 : ℕ) : ℝ) *
      (∫ x, headState u v (pairedCoeff (N+2) K a) x *
        headState u w (pairedCoeff (N+2) K a) x) =
      ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r * (∫ y, v r y * w r y) := by
  classical
  rw [headState_overlap u v w _ _ hi hv ho,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r,← mul_assoc,pairedSingle_diagonal N K a r hN]
  · intro t _ ht
    rw [pairedSingle_offdiagonal N K a r t (Ne.symm ht) hN,zero_mul]
  · simp

end PC000597

#print axioms PC000597.headTensor_eq_orbitalTensor
#print axioms PC000597.headTensor_overlap
#print axioms PC000597.headTensor_product_integrable
#print axioms PC000597.headState_eq_linearTensor
#print axioms PC000597.headState_overlap
#print axioms PC000597.pairedHeadState_overlap

namespace PC000597

/-- Multiplication by a function of the first coordinate is represented
    exactly by the corresponding replacement of the head orbital. -/
theorem headState_mul_potential {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin (N+1) → ι) → ℝ)
    (V : Position → ℝ) (x : Configuration (N+1)) :
    headState u (fun r y => V y * u r y) c x =
      V (x 0) * linearTensor u c x := by
  rw [← headState_eq_linearTensor u c x]
  unfold headState
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  unfold headTensor
  ring

theorem headState_product_integrable {N : ℕ} {ι : Type*} [Fintype ι]
    (u v w : ι → Position → ℝ) (c d : (Fin (N+1) → ι) → ℝ)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (hv : ∀ j k, Integrable (fun y => v j y * w k y) volume) :
    Integrable (fun x => headState u v c x * headState u w d x) volume := by
  classical
  let f (p q : ι × (Fin N → ι)) (x : Configuration (N+1)) : ℝ :=
    (c (Fin.cons p.1 p.2) * d (Fin.cons q.1 q.2)) *
      (headTensor u v p.1 p.2 x * headTensor u w q.1 q.2 x)
  have he (x : Configuration (N+1)) :
      headState u v c x * headState u w d x =
        ∑ p : ι × (Fin N → ι), ∑ q : ι × (Fin N → ι), f p q x := by
    have h₁ : headState u v c x =
        ∑ p : ι × (Fin N → ι), c (Fin.cons p.1 p.2) *
          headTensor u v p.1 p.2 x := by
      unfold headState
      rw [Fintype.sum_prod_type]
    have h₂ : headState u w d x =
        ∑ q : ι × (Fin N → ι), d (Fin.cons q.1 q.2) *
          headTensor u w q.1 q.2 x := by
      unfold headState
      rw [Fintype.sum_prod_type]
    rw [h₁,h₂,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    dsimp [f]
    ring
  simp_rw [he]
  apply integrable_finsetSum
  intro p _
  apply integrable_finsetSum
  intro q _
  exact (headTensor_product_integrable u v w p.1 q.1 p.2 q.2 hi
    (hv p.1 q.1)).const_mul _

/-- Symmetry of the actual configuration-space state converts a single
    coordinate potential integral into the sum over every electron. -/
theorem symmetric_onebody_energy {N : ℕ} (φ : Configuration (N+1) → ℝ)
    (V : Position → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin (N+1))) x, φ (x ∘ σ) = φ x)
    (hi : Integrable (fun x => V (x 0) * (φ x)^2) volume) :
    (∫ x : Configuration (N+1), (∑ i : Fin (N+1), V (x i)) * (φ x)^2) =
      ((N+1 : ℕ) : ℝ) * ∫ x : Configuration (N+1), V (x 0) * (φ x)^2 := by
  have hInt (i : Fin (N+1)) :
      Integrable (fun x => V (x i) * (φ x)^2) volume := by
    have h := configuration_integrable_perm (Equiv.swap 0 i)
      (fun x => V (x 0) * (φ x)^2) hi
    simpa only [Function.comp_apply,Equiv.swap_apply_left,hφ] using h
  have hEq (i : Fin (N+1)) :
      (∫ x, V (x i) * (φ x)^2) = ∫ x, V (x 0) * (φ x)^2 := by
    have h := configuration_integral_perm (Equiv.swap 0 i)
      (fun x => V (x 0) * (φ x)^2)
    simpa only [Function.comp_apply,Equiv.swap_apply_left,hφ] using h
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp only [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem pairedSpatialState_onebody_energy (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (V : Position → ℝ)
    (hN : 2*K ≤ N+2)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (hv : ∀ j k, Integrable (fun y => (V y * u j y) * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    (∫ x : Configuration (N+2),
      (∑ i : Fin (N+2), V (x i)) * (pairedSpatialState (N+2) K u a x)^2) =
      ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r *
        (∫ y, (V y * u r y) * u r y) := by
  let φ := pairedSpatialState (N+2) K u a
  let c := pairedCoeff (N+2) K a
  have he (x : Configuration (N+2)) :
      headState u (fun r y => V y * u r y) c x * headState u u c x =
        V (x 0) * (φ x)^2 := by
    rw [headState_mul_potential,headState_eq_linearTensor]
    change _ = V (x 0) * (pairedSpatialState (N+2) K u a x)^2
    rw [pairedSpatialState_eq_linearTensor]
    dsimp [c]
    ring
  have h₀ : Integrable (fun x => V (x 0) * (φ x)^2) volume := by
    have h := headState_product_integrable u (fun r y => V y * u r y) u c c hi hv
    simpa only [he] using h
  rw [symmetric_onebody_energy φ V (pairedSpatialState_symmetric _ _ _ _) h₀]
  have h := pairedHeadState_overlap N K a u (fun r y => V y * u r y) u hN hi hv ho
  change ((N+2 : ℕ) : ℝ) *
      (∫ x : Configuration (N+2), headState u (fun r y => V y * u r y) c x *
        headState u u c x) = _ at h
  simp_rw [he] at h
  exact h

/-- Potential of a normalized condensate density, with the actual pair kernel. -/
def condensatePotential (u : Position → ℝ) (W : Position × Position → ℝ)
    (y : Position) : ℝ :=
  ∫ x : Position, W (x,y) * (u x * u x)

theorem condensatePotential_matrix {ι : Type*}
    (u : ι → Position → ℝ) (r s t : ι) (W : Position × Position → ℝ)
    (hi : Integrable (fun z : Position × Position =>
      W z * (u r z.1 * u r z.1) * (u s z.2 * u t z.2)) (volume.prod volume)) :
    Integrable (fun y => (condensatePotential (u r) W y * u s y) * u t y) volume ∧
    (∫ y, (condensatePotential (u r) W y * u s y) * u t y) =
      twoBodyOrbitalMatrix u W r s r t := by
  let F (z : Position × Position) :=
    W z * (u r z.1 * u r z.1) * (u s z.2 * u t z.2)
  have h (y : Position) :
      (∫ x : Position, F (x,y)) =
        (condensatePotential (u r) W y * u s y) * u t y := by
    change (∫ x : Position, (W (x,y) * (u r x * u r x)) *
      (u s y * u t y)) = _
    unfold condensatePotential
    rw [integral_mul_const]
    ring
  constructor
  · have hF : Integrable F (volume.prod volume) := hi
    simpa only [h] using hF.integral_prod_right
  · unfold twoBodyOrbitalMatrix
    change _ = ∫ z, F z ∂(volume.prod volume)
    rw [integral_prod_symm F hi]
    simp only [h]

end PC000597

#print axioms PC000597.headState_mul_potential
#print axioms PC000597.headState_product_integrable
#print axioms PC000597.symmetric_onebody_energy
#print axioms PC000597.pairedSpatialState_onebody_energy
#print axioms PC000597.condensatePotential_matrix

namespace PC000597

def coulombKernel (z : Position × Position) : ℝ := ‖z.1-z.2‖⁻¹

theorem coulombKernel_swap (z : Position × Position) :
    coulombKernel z.swap = coulombKernel z := by
  simp only [coulombKernel, Prod.fst_swap,Prod.snd_swap,norm_sub_rev]

/-- The actual continuous-background Coulomb energy on configuration space,
    not an independently postulated matrix Hamiltonian. -/
def pairedBackgroundEnergy (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) : ℝ :=
  (∫ x : Configuration (N+2),
    (∑ i : Fin (N+2), ∑ j : Fin (N+2),
      if i < j then coulombKernel (x i,x j) else 0) *
        (pairedSpatialState (N+2) K u a x)^2) -
  ((N+2 : ℕ) : ℝ) *
    (∫ x : Configuration (N+2),
      (∑ i : Fin (N+2), condensatePotential (u none) coulombKernel (x i)) *
        (pairedSpatialState (N+2) K u a x)^2) +
  ((N+2 : ℕ) : ℝ)^2/2 * twoBodyOrbitalMatrix u coulombKernel none none none none

theorem pairedBackgroundEnergy_eq_scalar (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ)
    (hN : 2*K ≤ N+2)
    (L : Set Position) (hL : IsCompact L)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ L → u j x = 0)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    pairedBackgroundEnergy N K a u = pairedBackgroundScalar N K a u coulombKernel := by
  let V := condensatePotential (u none) coulombKernel
  have hV (j k : Option (Fin K)) :=
    condensatePotential_matrix u none j k coulombKernel
      (coulomb_orbital_integrable u L hL hu hz none j none k)
  unfold pairedBackgroundEnergy pairedBackgroundScalar
  rw [pairedSpatialState_twobody_energy N K u a coulombKernel
    coulomb_pair_locallyIntegrable L hL hu hz ho,
    pairedSpatialState_onebody_energy N K a u V hN hi
      (fun j k => (hV j k).1) ho]
  have he (r : Option (Fin K)) :
      (∫ y, (V y * u r y) * u r y) =
        twoBodyOrbitalMatrix u coulombKernel none r none r := (hV r r).2
  simp only [he]

/-- Equation (9) of the working proof, now for the actual Coulomb integrals
    of the real paired wave function in the continuous background. -/
theorem pairedBackgroundEnergy_tendsto (K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ)
    (L : Set Position) (hL : IsCompact L)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ L → u j x = 0)
    (hi : ∀ j k, Integrable (fun y => u j y * u k y) volume)
    (ho : ∀ j k, (∫ y, u j y * u k y) = if j = k then 1 else 0) :
    Tendsto (fun N : ℕ => pairedBackgroundEnergy N K a u / ((N+2 : ℕ) : ℝ))
      atTop (𝓝 (-(twoBodyOrbitalMatrix u coulombKernel none none none none)/2 -
        ((Real.sqrt 2*a-2*a^2)/(1+a^2)) *
          ∑ j : Fin K, twoBodyOrbitalMatrix u coulombKernel none (some j) (some j) none)) := by
  apply (pairedBackgroundScalar_tendsto K a u coulombKernel coulombKernel_swap).congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  rw [pairedBackgroundEnergy_eq_scalar N K a u (by omega) L hL hu hz hi ho]

end PC000597

#print axioms PC000597.coulombKernel_swap
#print axioms PC000597.pairedBackgroundEnergy_eq_scalar
#print axioms PC000597.pairedBackgroundEnergy_tendsto

namespace PC000597

/-- Directional differentiation of a real function along an affine line. -/
theorem hasDerivAt_affine_line {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x d : E) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • d)) (fderiv ℝ f x d) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact h

/-- The derivative along the first coordinate of a tensor superposition
    replaces exactly the head orbital by its derivative. -/
theorem linearTensor_head_derivative {N : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → Position → ℝ) (c : (Fin (N+1) → ι) → ℝ)
    (hu : ∀ r, ContDiff ℝ ∞ (u r))
    (x : Configuration (N+1)) (v : Position) :
    fderiv ℝ (linearTensor u c) x (Pi.single 0 v) =
      headState u (fun r y => fderiv ℝ (u r) y v) c x := by
  classical
  let d : Configuration (N+1) := Pi.single 0 v
  let g (r : ι) (b : Fin N → ι) (t : ℝ) :=
    c (Fin.cons r b) * (u r (x 0 + t • v) *
      orbitalTensor u b (fun i => x i.succ))
  let g' (r : ι) (b : Fin N → ι) :=
    c (Fin.cons r b) * (fderiv ℝ (u r) (x 0) v *
      orbitalTensor u b (fun i => x i.succ))
  have hg (r : ι) (b : Fin N → ι) : HasDerivAt (g r b) (g' r b) 0 := by
    have hd := hasDerivAt_affine_line (u r) (x 0) v
      ((hu r).differentiable (by simp) (x 0))
    exact (hd.mul_const _).const_mul _
  have hs : HasDerivAt (fun t : ℝ => ∑ r : ι, ∑ b : Fin N → ι, g r b t)
      (∑ r : ι, ∑ b : Fin N → ι, g' r b) 0 := by
    apply HasDerivAt.fun_sum
    intro r _
    apply HasDerivAt.fun_sum
    intro b _
    exact hg r b
  have he (t : ℝ) :
      linearTensor u c (x + t • d) = ∑ r : ι, ∑ b : Fin N → ι, g r b t := by
    rw [← headState_eq_linearTensor]
    unfold headState headTensor
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [g,d]
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _),smul_zero,add_zero]
  have hl := hasDerivAt_affine_line (linearTensor u c) x d
    ((linearTensor_contDiff u c hu).differentiable (by simp) x)
  simp_rw [he] at hl
  have h := hl.unique hs
  change _ = ∑ r : ι, ∑ b : Fin N → ι, g' r b at h
  exact h

/-- Permutation symmetry transports a derivative at one electron to another
    by the same measure-preserving change of particle coordinates. -/
theorem symmetric_directional_derivative {N : ℕ} (φ : Configuration N → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin N)) x, φ (x ∘ σ) = φ x)
    (hd : Differentiable ℝ φ) (i j : Fin N) (v : Position)
    (x : Configuration N) :
    fderiv ℝ φ x (Pi.single i v) =
      fderiv ℝ φ (x ∘ Equiv.swap i j) (Pi.single j v) := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  have he (t : ℝ) :
      φ (x + t • (Pi.single i v : Configuration N)) =
        φ (x ∘ σ + t • (Pi.single j v : Configuration N)) := by
    rw [← hφ σ (x + t • (Pi.single i v : Configuration N))]
    congr 1
    funext k
    change x (σ k) + t • (Pi.single i v : Configuration N) (σ k) =
      x (σ k) + t • (Pi.single j v : Configuration N) k
    have hiff : σ k = i ↔ k = j := by
      constructor
      · intro h
        apply σ.injective
        simpa [σ] using h
      · intro h
        subst k
        simp [σ]
    by_cases hk : k = j
    · have hs : σ k = i := hiff.mpr hk
      rw [hs,Pi.single_eq_same,hk,Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hk,Pi.single_eq_of_ne (mt hiff.mp hk)]
  have h₁ := hasDerivAt_affine_line φ x (Pi.single i v : Configuration N) (hd x)
  have h₂ := hasDerivAt_affine_line φ (x ∘ σ) (Pi.single j v : Configuration N) (hd _)
  simp_rw [he] at h₁
  exact h₁.unique h₂

/-- Equality of the derivative quadratic form in every particle coordinate. -/
theorem symmetric_derivative_integral {N : ℕ} (φ : Configuration N → ℝ)
    (hφ : ∀ (σ : Equiv.Perm (Fin N)) x, φ (x ∘ σ) = φ x)
    (hd : Differentiable ℝ φ) (i j : Fin N) (v : Position) :
    (∫ x, (fderiv ℝ φ x (Pi.single i v))^2) =
      ∫ x, (fderiv ℝ φ x (Pi.single j v))^2 := by
  simp_rw [symmetric_directional_derivative φ hφ hd i j v]
  exact configuration_integral_perm (Equiv.swap i j)
    (fun x => (fderiv ℝ φ x (Pi.single j v))^2)

end PC000597

#print axioms PC000597.hasDerivAt_affine_line
#print axioms PC000597.linearTensor_head_derivative
#print axioms PC000597.symmetric_directional_derivative
#print axioms PC000597.symmetric_derivative_integral

namespace PC000597

/-- The Coulomb bilinear form with the exact singular kernel. -/
def coulombBilinear (f g : Position → ℝ) : ℝ :=
  ∫ z : Position × Position, coulombKernel z * (f z.1 * g z.2) ∂(volume.prod volume)

theorem coulombBilinear_integrable (f g : Position → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun z : Position × Position => coulombKernel z * (f z.1 * g z.2))
      (volume.prod volume) := by
  let F (z : Position × Position) := f z.1 * g z.2
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.intro (hfc.prod hgc)
    intro z hz
    by_cases h₁ : z.1 ∈ tsupport f
    · have h₂ : z.2 ∉ tsupport g := fun hh => hz ⟨h₁,hh⟩
      have hg0 : g z.2 = 0 := image_eq_zero_of_notMem_tsupport h₂
      simp [F,hg0]
    · have hf0 : f z.1 = 0 := image_eq_zero_of_notMem_tsupport h₁
      simp [F,hf0]
  simpa only [smul_eq_mul,F,coulombKernel] using
    coulomb_pair_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hc hs

/-- An affine dilation of both spatial arguments gives the exact inverse
    sixth-power volume Jacobian. The shift is common to both coordinates. -/
theorem integral_pair_affine_dilation (F : Position × Position → ℝ)
    (c : Position) (L : ℝ) (hL : 0 < L) :
    (∫ z : Position × Position, F (L • (z.1-c),L • (z.2-c)) ∂(volume.prod volume)) =
      (L^6)⁻¹ * ∫ z : Position × Position, F z ∂(volume.prod volume) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Position × Position)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let G (z : Position × Position) := F (L • z)
  change (∫ z : Position × Position, G (z-(c,c))) =
    (L^6)⁻¹ * ∫ z : Position × Position, F z
  rw [integral_sub_right_eq_self]
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Position × Position)) F L (hR := hL.le)
  change (∫ z : Position × Position, F (L • z)) = _
  have hdim : Module.finrank ℝ (Position × Position) = 6 := by
    simp [Position,Module.finrank_prod]
  simpa only [hdim,smul_eq_mul] using h

theorem integral_position_affine_dilation (f : Position → ℝ)
    (c : Position) (L : ℝ) (hL : 0 < L) :
    (∫ x : Position, f (L • (x-c))) = (L^3)⁻¹ * ∫ x : Position, f x := by
  let G (x : Position) := f (L • x)
  change (∫ x : Position, G (x-c)) = _
  rw [integral_sub_right_eq_self]
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure Position) f L (hR := hL.le)
  have hdim : Module.finrank ℝ Position = 3 := by simp [Position]
  simpa only [G,hdim,smul_eq_mul] using h

/-- L²-preserving rescaling of a localized real orbital. -/
def scaledOrbital (v : Position → ℝ) (c : Position) (L : ℝ) : Position → ℝ :=
  (fun x => (L * Real.sqrt L) * v (L • (x-c)))

theorem scaledOrbital_norm (v : Position → ℝ) (c : Position) (L : ℝ)
    (hL : 0 < L) (hv : (∫ x, (v x)^2) = 1) :
    (∫ x, (scaledOrbital v c L x)^2) = 1 := by
  unfold scaledOrbital
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have h := integral_position_affine_dilation (fun x : Position => (v x)^2) c L hL
  rw [h,hv,Real.sq_sqrt hL.le]
  field_simp [ne_of_gt hL] <;> ring

theorem scaledOrbital_zero_mean (v : Position → ℝ) (c : Position) (L : ℝ)
    (hL : 0 < L) (hv : (∫ x, v x) = 0) :
    (∫ x, scaledOrbital v c L x) = 0 := by
  unfold scaledOrbital
  rw [integral_const_mul,integral_position_affine_dilation v c L hL,hv]
  simp

theorem scaledOrbital_coulomb (v : Position → ℝ) (c : Position) (L : ℝ)
    (hL : 0 < L) :
    coulombBilinear (scaledOrbital v c L) (scaledOrbital v c L) =
      (L^2)⁻¹ * coulombBilinear v v := by
  let F (z : Position × Position) := coulombKernel z * (v z.1 * v z.2)
  have he (z : Position × Position) :
      coulombKernel z * (scaledOrbital v c L z.1 * scaledOrbital v c L z.2) =
        L^4 * F (L • (z.1-c), L • (z.2-c)) := by
    unfold F coulombKernel scaledOrbital
    change ‖z.1-z.2‖⁻¹ *
        ((L * Real.sqrt L) * v (L • (z.1-c)) *
          ((L * Real.sqrt L) * v (L • (z.2-c)))) = _
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hL.le,mul_inv_rev]
    have hs : Real.sqrt L * Real.sqrt L = L := by nlinarith [Real.sq_sqrt hL.le]
    have hmul : (L * Real.sqrt L) * (L * Real.sqrt L) = L^3 := by
      calc
        _ = L^2 * (Real.sqrt L * Real.sqrt L) := by ring
        _ = _ := by rw [hs]; ring
    calc
      _ = (L^3 * ‖z.1-z.2‖⁻¹) *
          (v (L • (z.1-c)) * v (L • (z.2-c))) := by rw [← hmul]; ring
      _ = _ := by field_simp [ne_of_gt hL] <;> ring
  unfold coulombBilinear
  simp_rw [he]
  rw [integral_const_mul,integral_pair_affine_dilation F c L hL]
  change L^4 * ((L^6)⁻¹ * coulombBilinear v v) = (L^2)⁻¹ * coulombBilinear v v
  field_simp [ne_of_gt hL] <;> ring

end PC000597

#print axioms PC000597.coulombBilinear_integrable
#print axioms PC000597.integral_pair_affine_dilation
#print axioms PC000597.integral_position_affine_dilation
#print axioms PC000597.scaledOrbital_norm
#print axioms PC000597.scaledOrbital_zero_mean
#print axioms PC000597.scaledOrbital_coulomb

namespace PC000597

/-- Derivative products of smooth compact orbitals are integrable. -/
theorem orbital_derivative_product_integrable {ι : Type*}
    (u : ι → Position → ℝ) (hs : ∀ r, ContDiff ℝ ∞ (u r))
    (hc : ∀ r, HasCompactSupport (u r)) (v : Position) (r t : ι) :
    Integrable (fun x => fderiv ℝ (u r) x v * fderiv ℝ (u t) x v) volume := by
  have h (j : ι) : Continuous (fun x => fderiv ℝ (u j) x v) := by
    have hh := (hs j).continuous_fderiv (by simp)
    fun_prop
  exact (h r |>.mul (h t)).integrable_of_hasCompactSupport
    ((hc r).fderiv_apply ℝ v).mul_right

def orbitalGradientEnergy (u : Position → ℝ) : ℝ :=
  ∑ j : Fin 3, ∫ y : Position,
    (fderiv ℝ u y (EuclideanSpace.single j 1))^2

def spatialGradientEnergy {N : ℕ} (φ : Configuration N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin 3, ∫ x : Configuration N,
    (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2

theorem pairedSpatialState_gradient_energy (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (hN : 2*K ≤ N+2)
    (hs : ∀ r, ContDiff ℝ ∞ (u r)) (hc : ∀ r, HasCompactSupport (u r))
    (hi : ∀ r t, Integrable (fun y => u r y * u t y) volume)
    (ho : ∀ r t, (∫ y, u r y * u t y) = if r = t then 1 else 0) :
    spatialGradientEnergy (pairedSpatialState (N+2) K u a) =
      ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r * orbitalGradientEnergy (u r) := by
  let φ := pairedSpatialState (N+2) K u a
  let c := pairedCoeff (N+2) K a
  have he : φ = linearTensor u c := funext (pairedSpatialState_eq_linearTensor _ _ _ _)
  have hd : Differentiable ℝ φ := by
    rw [he]
    exact (linearTensor_contDiff u c hs).differentiable (by simp)
  have hHead (v : Position) :
      ((N+2 : ℕ) : ℝ) *
        (∫ x, (fderiv ℝ φ x (Pi.single 0 v))^2) =
        ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r *
          (∫ y, (fderiv ℝ (u r) y v)^2) := by
    let w (r : Option (Fin K)) (y : Position) := fderiv ℝ (u r) y v
    have hw (r t : Option (Fin K)) := orbital_derivative_product_integrable u hs hc v r t
    have h := pairedHeadState_overlap N K a u w w hN hi hw ho
    rw [he]
    simp_rw [linearTensor_head_derivative u c hs,pow_two]
    exact h
  unfold spatialGradientEnergy orbitalGradientEnergy
  change (∑ i : Fin (N+2), ∑ j : Fin 3, ∫ x : Configuration (N+2),
    (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2) = _
  simp_rw [symmetric_derivative_integral φ (pairedSpatialState_symmetric _ _ _ _) hd _ 0]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.mul_sum]
  simp_rw [hHead]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- The nonrelativistic derivative energy per particle tends to the fixed
    condensate derivative energy, independently of the number of localized
    excited orbitals. This is equation (4) of the working proof. -/
theorem pairedSpatialState_gradient_tendsto (K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ)
    (hs : ∀ r, ContDiff ℝ ∞ (u r)) (hc : ∀ r, HasCompactSupport (u r))
    (hi : ∀ r t, Integrable (fun y => u r y * u t y) volume)
    (ho : ∀ r t, (∫ y, u r y * u t y) = if r = t then 1 else 0) :
    Tendsto (fun N : ℕ =>
      spatialGradientEnergy (pairedSpatialState (N+2) K u a) / ((N+2 : ℕ) : ℝ))
      atTop (𝓝 (orbitalGradientEnergy (u none))) := by
  let T := orbitalGradientEnergy (u none)
  let m := 2*a^2/(1+a^2)
  let C := (∑ j : Fin K, m * orbitalGradientEnergy (u (some j))) - (K : ℝ)*m*T
  have h := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 2)
  have h' : Tendsto (fun N : ℕ => T + C / ((N+2 : ℕ) : ℝ))
      atTop (𝓝 T) := by
    simpa only [Function.comp_def,add_zero] using
      (tendsto_const_nhds (x := T)).add h
  apply h'.congr'
  filter_upwards [eventually_ge_atTop (2*K)] with N hN
  rw [pairedSpatialState_gradient_energy N K a u (by omega) hs hc hi ho,
    Fintype.sum_option,pairedSingleMean_condensate _ _ _ (by omega)]
  simp only [pairedSingleMean_excited]
  change _ = ((((N+2 : ℕ) : ℝ) - (K : ℝ)*m)*T +
      ∑ j : Fin K, m * orbitalGradientEnergy (u (some j))) / ((N+2 : ℕ) : ℝ)
  dsimp [C]
  have hpos : (((N+2 : ℕ) : ℝ)) ≠ 0 := by positivity
  field_simp [hpos] <;> ring

end PC000597

#print axioms PC000597.orbital_derivative_product_integrable
#print axioms PC000597.pairedSpatialState_gradient_energy
#print axioms PC000597.pairedSpatialState_gradient_tendsto

namespace PC000597

/-- The positive spin multiplicity factor is kept explicit; normalization
    in spin space is unnecessary for the homogeneous sign inequality. -/
def spinFactor (N : ℕ) : ℝ :=
  ∑ s : SpinConfiguration N N, ‖spinSign s‖^2

theorem spinFactor_pos (N : ℕ) : 0 < spinFactor N := spin_factor_positive N

def realSpinLift {N : ℕ} (φ : Configuration N → ℝ) : WaveFunction N N :=
  spinLift (fun x => (φ x : ℂ))

theorem realSpinLift_density {N : ℕ} (φ : Configuration N → ℝ) (x : Configuration N) :
    spinDensity (realSpinLift φ) x = (φ x)^2 * spinFactor N := by
  unfold realSpinLift
  rw [spinLift_density,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem realSpinLift_squaredL2Norm {N : ℕ} (φ : Configuration N → ℝ)
    (hi : Integrable (fun x => (φ x)^2) volume) :
    squaredL2Norm (realSpinLift φ) =
      ENNReal.ofReal ((∫ x, (φ x)^2) * spinFactor N) := by
  unfold squaredL2Norm
  simp_rw [realSpinLift_density]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const (spinFactor N))
    (Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (spinFactor_pos N).le)),
    integral_mul_const]

def realSpinCLM (N : ℕ) : ℝ →L[ℝ] (SpinConfiguration N N → ℂ) :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (fun s => spinSign s)

theorem realSpinCLM_apply (N : ℕ) (t : ℝ) (s : SpinConfiguration N N) :
    realSpinCLM N t s = (t : ℂ) * spinSign s := by
  simp [realSpinCLM,Complex.real_smul]

theorem realSpinLift_fderiv {N : ℕ} (φ : Configuration N → ℝ)
    (hd : Differentiable ℝ φ) (x d : Configuration N) (s : SpinConfiguration N N) :
    fderiv ℝ (realSpinLift φ) x d s = (fderiv ℝ φ x d : ℂ) * spinSign s := by
  have he : realSpinLift φ = realSpinCLM N ∘ φ := by
    funext y t
    exact (realSpinCLM_apply N (φ y) t).symm
  rw [he, ((realSpinCLM N).hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply,realSpinCLM_apply]

/-- The official A=0 derivative norm is precisely the corresponding real
    spatial derivative norm, times the fixed positive spin factor. -/
theorem zero_covariantDerivative_density {N : ℕ} (ψ : TestWaveFunction N N)
    (φ : Configuration N → ℝ) (hψ : ψ.1 = realSpinLift φ)
    (hd : Differentiable ℝ φ) (i : Fin N) (j : Fin 3) (x : Configuration N) :
    spinDensity (covariantDerivative (fun _ => 0) i j ψ) x =
      (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2 * spinFactor N := by
  unfold spinDensity spinFactor covariantDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hψ,realSpinLift_fderiv φ hd]
  simp [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem real_spatial_derivative_integrable {N : ℕ} (φ : Configuration N → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (d : Configuration N) :
    Integrable (fun x => (fderiv ℝ φ x d)^2) volume := by
  have h : Continuous (fun x => fderiv ℝ φ x d) := by
    have hh := hs.continuous_fderiv (by simp)
    fun_prop
  have hc' := hc.fderiv_apply ℝ d
  have hh : Continuous (fun x => (fderiv ℝ φ x d)^2) := h.pow 2
  have hh' : HasCompactSupport (fun x => (fderiv ℝ φ x d)^2) := by
    apply HasCompactSupport.intro hc'
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport (f := fun y : Configuration N => fderiv ℝ φ y d) hx
    change fderiv ℝ φ x d = 0 at hz
    simp [hz]
  exact hh.integrable_of_hasCompactSupport hh'

theorem zero_covariantDerivative_squaredL2Norm {N : ℕ} (ψ : TestWaveFunction N N)
    (φ : Configuration N → ℝ) (hψ : ψ.1 = realSpinLift φ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (i : Fin N) (j : Fin 3) :
    squaredL2Norm (covariantDerivative (fun _ => 0) i j ψ) =
      ENNReal.ofReal ((∫ x, (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2)
        * spinFactor N) := by
  unfold squaredL2Norm
  simp_rw [zero_covariantDerivative_density ψ φ hψ (hs.differentiable (by simp))]
  have hi := real_spatial_derivative_integrable φ hs hc
    (Pi.single i (EuclideanSpace.single j 1))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const (spinFactor N))
    (Filter.Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (spinFactor_pos N).le)),
    integral_mul_const]

theorem zero_magneticLaplacianForm_real {N : ℕ} (ψ : TestWaveFunction N N)
    (φ : Configuration N → ℝ) (hψ : ψ.1 = realSpinLift φ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin N) :
    magneticLaplacianForm (fun _ => 0) i ψ =
      ENNReal.ofReal ((∑ j : Fin 3,
        ∫ x, (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2) * spinFactor N) := by
  unfold magneticLaplacianForm
  simp_rw [zero_covariantDerivative_squaredL2Norm ψ φ hψ hs hc]
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
  intro j _
  exact mul_nonneg (integral_nonneg fun x => sq_nonneg _) (spinFactor_pos N).le

/-- Finite and explicit upper bound for the actual official kinetic
    functional on the real-spin-lift test wavefunction. -/
theorem realSpinLift_kinetic_bound {N : ℕ} (ψ : TestWaveFunction N N)
    (φ : Configuration N → ℝ) (hψ : ψ.1 = realSpinLift φ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hn : (∫ x, (φ x)^2) = 1) :
    (∀ i, magneticKineticEnergy (fun _ => 0) i ψ.1 < ⊤) ∧
    (∑ i : Fin N, (magneticKineticEnergy (fun _ => 0) i ψ.1).toReal) ≤
      spinFactor N * (2 / Real.pi) * ((N : ℝ) + spatialGradientEnergy φ) := by
  have hi : Integrable (fun x => (φ x)^2) volume := by
    have hsq : HasCompactSupport (fun x => (φ x)^2) := by
      apply HasCompactSupport.intro hc
      intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hz]
    exact (hs.continuous.pow 2).integrable_of_hasCompactSupport hsq
  have hnorm : squaredL2Norm ψ.1 = ENNReal.ofReal (spinFactor N) := by
    rw [hψ,realSpinLift_squaredL2Norm φ hi,hn,one_mul]
  let Q (i : Fin N) := ∑ j : Fin 3,
        ∫ x, (fderiv ℝ φ x (Pi.single i (EuclideanSpace.single j 1)))^2
  have hQnonneg (i : Fin N) : 0 ≤ Q i :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  have hQ (i : Fin N) :
      magneticLaplacianForm (fun _ => 0) i ψ = ENNReal.ofReal (Q i * spinFactor N) :=
    zero_magneticLaplacianForm_real ψ φ hψ hs hc i
  constructor
  · intro i
    apply magneticKineticEnergy_finite_of_form _ i ψ
    · rw [hnorm]
      exact ENNReal.ofReal_lt_top
    · rw [hQ]
      exact ENNReal.ofReal_lt_top
  · have h (i : Fin N) :
        (magneticKineticEnergy (fun _ => 0) i ψ.1).toReal ≤
          spinFactor N * (2 / Real.pi) * (1 + Q i) := by
      have hb := magneticKineticEnergy_le_linear (fun _ => 0) i ψ
      rw [hnorm,hQ i,← ENNReal.ofReal_add (spinFactor_pos N).le
        (mul_nonneg (hQnonneg i) (spinFactor_pos N).le),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / Real.pi)] at hb
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ 2 / Real.pi)
        (add_nonneg (spinFactor_pos N).le (mul_nonneg (hQnonneg i) (spinFactor_pos N).le)))] at hreal
      linarith
    apply (Finset.sum_le_sum fun i _ => h i).trans
    unfold spatialGradientEnergy
    change (∑ i : Fin N, spinFactor N * (2 / Real.pi) * (1 + Q i)) ≤
      spinFactor N * (2 / Real.pi) * ((N : ℝ) + ∑ i : Fin N, Q i)
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]

end PC000597

#print axioms PC000597.realSpinLift_density
#print axioms PC000597.realSpinLift_squaredL2Norm
#print axioms PC000597.realSpinLift_fderiv
#print axioms PC000597.zero_covariantDerivative_density
#print axioms PC000597.real_spatial_derivative_integrable
#print axioms PC000597.zero_covariantDerivative_squaredL2Norm
#print axioms PC000597.zero_magneticLaplacianForm_real
#print axioms PC000597.realSpinLift_kinetic_bound

namespace PC000597

theorem coulombKernel_nonneg (z : Position × Position) : 0 ≤ coulombKernel z :=
  inv_nonneg.mpr (norm_nonneg _)

theorem volume_pair_ae_ne :
    ∀ᵐ z : Position × Position ∂((volume : Measure Position).prod volume), z.1 ≠ z.2 := by
  have hs : MeasurableSet {z : Position × Position | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
  exact Filter.Eventually.of_forall (fun x =>
    ((volume : Measure Position).ae_ne x).mono (fun y hy => Ne.symm hy))

theorem coulombBilinear_nonneg (f g : Position → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ coulombBilinear f g :=
  integral_nonneg (fun z => mul_nonneg (coulombKernel_nonneg z) (mul_nonneg (hf _) (hg _)))

theorem coulombBilinear_swap (f g : Position → ℝ) :
    coulombBilinear f g = coulombBilinear g f := by
  unfold coulombBilinear
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards [] with z
  change coulombKernel z.swap * (f z.2 * g z.1) =
    coulombKernel z * (g z.1 * f z.2)
  rw [coulombKernel_swap,mul_comm (f z.2)]

/-- A positive unit-mass bump supported in a ball has Coulomb self-energy
    at least the inverse of the ball diameter. The diagonal is null. -/
theorem coulombBilinear_self_lower (f : Position → ℝ) (c : Position) (r : ℝ)
    (hr : 0 < r) (hf : Continuous f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hz : ∀ x, r ≤ dist x c → f x = 0) :
    (2*r)⁻¹ ≤ coulombBilinear f f := by
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hc
  have hprod : Integrable (fun z : Position × Position => f z.1 * f z.2)
      (volume.prod volume) := hi.mul_prod hi
  have hlow : (∫ z : Position × Position,
      (2*r)⁻¹ * (f z.1 * f z.2) ∂(volume.prod volume)) = (2*r)⁻¹ := by
    rw [integral_const_mul,integral_prod_mul,hm,mul_one,mul_one]
  rw [← hlow]
  apply integral_mono_ae (hprod.const_mul _) (coulombBilinear_integrable f f hf hf hc hc)
  filter_upwards [volume_pair_ae_ne] with z hne
  by_cases h₁ : r ≤ dist z.1 c
  · simp [hz _ h₁]
  by_cases h₂ : r ≤ dist z.2 c
  · simp [hz _ h₂]
  have hd : 0 < dist z.1 z.2 := dist_pos.mpr hne
  have hdist : dist z.1 z.2 ≤ 2*r := by
    have h := dist_triangle z.1 c z.2
    rw [dist_comm c z.2] at h
    linarith [lt_of_not_ge h₁,lt_of_not_ge h₂]
  have hker : (2*r)⁻¹ ≤ coulombKernel z := by
    unfold coulombKernel
    rw [← dist_eq_norm]
    exact inv_anti₀ hd hdist
  exact mul_le_mul_of_nonneg_right hker (mul_nonneg (hn _) (hn _))

/-- The interaction of two separated positive unit-mass bumps is bounded
    above by the inverse gap between their supports. -/
theorem coulombBilinear_cross_upper (f g : Position → ℝ) (c d : Position) (r : ℝ)
    (hgap : 0 < dist c d-2*r)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hfm : (∫ x, f x) = 1) (hgm : (∫ x, g x) = 1)
    (hfz : ∀ x, r ≤ dist x c → f x = 0)
    (hgz : ∀ x, r ≤ dist x d → g x = 0) :
    coulombBilinear f g ≤ (dist c d-2*r)⁻¹ := by
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hj : Integrable g volume := hg.integrable_of_hasCompactSupport hgc
  have hprod : Integrable (fun z : Position × Position => f z.1 * g z.2)
      (volume.prod volume) := hi.mul_prod hj
  have hup : (∫ z : Position × Position,
      (dist c d-2*r)⁻¹ * (f z.1 * g z.2) ∂(volume.prod volume)) = (dist c d-2*r)⁻¹ := by
    rw [integral_const_mul,integral_prod_mul,hfm,hgm,mul_one,mul_one]
  rw [← hup]
  apply integral_mono (coulombBilinear_integrable f g hf hg hfc hgc) (hprod.const_mul _)
  intro z
  by_cases h₁ : r ≤ dist z.1 c
  · simp [hfz _ h₁]
  by_cases h₂ : r ≤ dist z.2 d
  · simp [hgz _ h₂]
  have hdist : dist c d-2*r ≤ dist z.1 z.2 := by
    have h := dist_triangle c z.1 d
    have hh := dist_triangle z.1 z.2 d
    rw [dist_comm c z.1] at h
    linarith [lt_of_not_ge h₁,lt_of_not_ge h₂]
  have hker : coulombKernel z ≤ (dist c d-2*r)⁻¹ := by
    unfold coulombKernel
    rw [← dist_eq_norm]
    exact inv_anti₀ hgap hdist
  exact mul_le_mul_of_nonneg_right hker (mul_nonneg (hfn _) (hgn _))

theorem coulombBilinear_sub_self (f g : Position → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    coulombBilinear (fun x => f x-g x) (fun x => f x-g x) =
      coulombBilinear f f + coulombBilinear g g - 2*coulombBilinear f g := by
  let F (z : Position × Position) := coulombKernel z * (f z.1 * f z.2)
  let G (z : Position × Position) := coulombKernel z * (g z.1 * g z.2)
  let H (z : Position × Position) := coulombKernel z * (f z.1 * g z.2)
  let I (z : Position × Position) := coulombKernel z * (g z.1 * f z.2)
  have hF : Integrable F (volume.prod volume) := coulombBilinear_integrable f f hf hf hfc hfc
  have hG : Integrable G (volume.prod volume) := coulombBilinear_integrable g g hg hg hgc hgc
  have hH : Integrable H (volume.prod volume) := coulombBilinear_integrable f g hf hg hfc hgc
  have hI : Integrable I (volume.prod volume) := coulombBilinear_integrable g f hg hf hgc hfc
  have he (z : Position × Position) :
      coulombKernel z * ((f z.1-g z.1)*(f z.2-g z.2)) =
        F z+G z-H z-I z := by dsimp [F,G,H,I]; ring
  unfold coulombBilinear
  simp_rw [he]
  change (∫ z, (((F+G)-H)-I) z ∂(volume.prod volume)) = _
  rw [integral_sub' ((hF.add hG).sub hH) hI,integral_sub' (hF.add hG) hH,integral_add' hF hG]
  change coulombBilinear f f + coulombBilinear g g -
    coulombBilinear f g - coulombBilinear g f =
      coulombBilinear f f + coulombBilinear g g - 2*coulombBilinear f g
  rw [← coulombBilinear_swap f g]
  ring

theorem coulombBilinear_const_mul_self (f : Position → ℝ) (a : ℝ) :
    coulombBilinear (fun x => a*f x) (fun x => a*f x) =
      a^2*coulombBilinear f f := by
  unfold coulombBilinear
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

/-- A continuous compact real function that is nonzero somewhere has
    strictly positive square norm, with no normalization assumption. -/
theorem integral_sq_pos_of_nonzero (f : Position → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (x : Position) (hx : f x ≠ 0) :
    0 < ∫ y, (f y)^2 := by
  have hs : Continuous (fun y => (f y)^2) := hf.pow 2
  have hi : Integrable (fun y => (f y)^2) volume := by
    have hsq : HasCompactSupport (fun y => (f y)^2) := by
      apply HasCompactSupport.intro hc
      intro y hy
      have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz]
    exact hs.integrable_of_hasCompactSupport hsq
  apply (integral_pos_iff_support_of_nonneg (fun y => sq_nonneg (f y)) hi).2
  have hopen : IsOpen (Function.support (fun y => (f y)^2)) :=
    hs.isOpen_support
  have hnonempty : (Function.support (fun y => (f y)^2)).Nonempty :=
    ⟨x, pow_ne_zero 2 hx⟩
  exact hopen.measure_pos volume hnonempty

/-- Existence of a concrete smooth compact orbital of zero integral and
    positive Coulomb self-energy. Two separated nonnegative normalized
    bumps make positivity elementary, avoiding an unformalized
    electrostatic Poisson identity. -/
theorem localized_zero_mean_orbital :
    ∃ v : Position → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ x, 2 ≤ ‖x‖ → v x = 0) ∧ (∫ x, v x) = 0 ∧
      (∫ x, (v x)^2) = 1 ∧ 0 < coulombBilinear v v := by
  obtain ⟨e,he⟩ := exists_norm_eq Position (by norm_num : (0 : ℝ) ≤ 1)
  let B₀ : ContDiffBump (0 : Position) := ⟨1/16,1/8,by norm_num,by norm_num⟩
  let B₁ : ContDiffBump e := ⟨1/16,1/8,by norm_num,by norm_num⟩
  let f := B₀.normed (volume : Measure Position)
  let g := B₁.normed (volume : Measure Position)
  have hs₀ : ContDiff ℝ ∞ f := B₀.contDiff_normed
  have hs₁ : ContDiff ℝ ∞ g := B₁.contDiff_normed
  have hc₀ : HasCompactSupport f := B₀.hasCompactSupport_normed
  have hc₁ : HasCompactSupport g := B₁.hasCompactSupport_normed
  have hn₀ : ∀ x, 0 ≤ f x := B₀.nonneg_normed
  have hn₁ : ∀ x, 0 ≤ g x := B₁.nonneg_normed
  have hm₀ : (∫ x, f x) = 1 := B₀.integral_normed
  have hm₁ : (∫ x, g x) = 1 := B₁.integral_normed
  have hz₀ (x : Position) (hx : (1/8 : ℝ) ≤ dist x 0) : f x = 0 := by
    change B₀ x / (∫ y, B₀ y) = 0
    rw [B₀.zero_of_le_dist hx,zero_div]
  have hz₁ (x : Position) (hx : (1/8 : ℝ) ≤ dist x e) : g x = 0 := by
    change B₁ x / (∫ y, B₁ y) = 0
    rw [B₁.zero_of_le_dist hx,zero_div]
  let w (x : Position) := f x-g x
  have hs : ContDiff ℝ ∞ w := hs₀.sub hs₁
  have hc : HasCompactSupport w := hc₀.sub hc₁
  have hd : dist (0 : Position) e = 1 := by simpa [dist_comm (0 : Position) e,dist_zero_right] using he
  have hself₀ := coulombBilinear_self_lower f 0 (1/8) (by norm_num)
    hs₀.continuous hc₀ hn₀ hm₀ hz₀
  have hself₁ := coulombBilinear_self_lower g e (1/8) (by norm_num)
    hs₁.continuous hc₁ hn₁ hm₁ hz₁
  have hcross := coulombBilinear_cross_upper f g 0 e (1/8)
    (by rw [hd]; norm_num) hs₀.continuous hs₁.continuous hc₀ hc₁
    hn₀ hn₁ hm₀ hm₁ hz₀ hz₁
  have hD : 0 < coulombBilinear w w := by
    dsimp [w]
    rw [coulombBilinear_sub_self f g hs₀.continuous hs₁.continuous hc₀ hc₁]
    rw [hd] at hcross
    norm_num at hself₀ hself₁ hcross
    linarith
  have hw0 : w 0 ≠ 0 := by
    have hg0 := hz₁ 0 (by rw [hd]; norm_num)
    have hf0 : f 0 > 0 := by
      change 0 < B₀ 0 / (∫ y, B₀ y)
      apply div_pos _ B₀.integral_pos
      rw [B₀.one_of_mem_closedBall (by simp [B₀])]
      norm_num
    dsimp [w]
    rw [hg0,sub_zero]
    exact ne_of_gt hf0
  have hnorm := integral_sq_pos_of_nonzero w hs.continuous hc 0 hw0
  let b := (Real.sqrt (∫ x, (w x)^2))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hnorm)
  refine ⟨fun x => b*w x,?_,?_,?_,?_,?_,?_⟩
  · exact contDiff_const.mul hs
  · apply HasCompactSupport.intro hc
    intro x hx
    have hz : w x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  · intro x hx
    have h0 : (1/8 : ℝ) ≤ dist x 0 := by rw [dist_zero_right]; linarith
    have h1 : (1/8 : ℝ) ≤ dist x e := by
      have h := dist_triangle x e (0 : Position)
      rw [dist_zero_right,dist_zero_right,he] at h
      linarith
    simp [w,hz₀ x h0,hz₁ x h1]
  · have hw : (∫ x, w x) = 0 := by
      dsimp [w]
      rw [integral_sub (hs₀.continuous.integrable_of_hasCompactSupport hc₀)
        (hs₁.continuous.integrable_of_hasCompactSupport hc₁),hm₀,hm₁,sub_self]
    rw [integral_const_mul,hw,mul_zero]
  · simp_rw [mul_pow]
    rw [integral_const_mul]
    dsimp [b]
    rw [inv_pow,Real.sq_sqrt hnorm.le,inv_mul_cancel₀ hnorm.ne']
  · rw [coulombBilinear_const_mul_self]
    exact mul_pos (sq_pos_of_pos hb) hD

end PC000597

#print axioms PC000597.coulombKernel_nonneg
#print axioms PC000597.volume_pair_ae_ne
#print axioms PC000597.coulombBilinear_self_lower
#print axioms PC000597.coulombBilinear_cross_upper
#print axioms PC000597.coulombBilinear_sub_self
#print axioms PC000597.coulombBilinear_const_mul_self
#print axioms PC000597.integral_sq_pos_of_nonzero
#print axioms PC000597.localized_zero_mean_orbital

namespace PC000597

/-- A fixed normalized condensate with a constant positive plateau. -/
theorem normalized_plateau_orbital :
    ∃ (u : Position → ℝ) (b : ℝ), 0 < b ∧ ContDiff ℝ ∞ u ∧
      (∀ x, 5 ≤ ‖x‖ → u x = 0) ∧
      (∀ x, ‖x‖ ≤ 4 → u x = b) ∧ (∫ x, (u x)^2) = 1 := by
  let B : ContDiffBump (0 : Position) := ⟨4,5,by norm_num,by norm_num⟩
  have hB0 : B 0 = 1 := B.one_of_mem_closedBall (by simp [B])
  have hn := integral_sq_pos_of_nonzero B B.continuous B.hasCompactSupport 0
    (by rw [hB0]; norm_num)
  let b := (Real.sqrt (∫ x : Position, (B x)^2))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  refine ⟨fun x => b*B x,b,hb,contDiff_const.mul B.contDiff,?_,?_,?_⟩
  · intro x hx
    have h : B.rOut ≤ dist x 0 := by simpa [B,dist_zero_right] using hx
    change b * B x = 0
    rw [B.zero_of_le_dist h,mul_zero]
  · intro x hx
    have h : x ∈ Metric.closedBall (0 : Position) B.rIn := by
      simpa [B,Metric.mem_closedBall,dist_zero_right] using hx
    change b * B x = b
    rw [B.one_of_mem_closedBall h,mul_one]
  · simp_rw [mul_pow]
    rw [integral_const_mul]
    dsimp [b]
    rw [inv_pow,Real.sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']

def cubicGridIndex (L : ℕ) : Fin (L^3) ≃ (Fin 3 → Fin L) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_fun])

def cubicGridCenter (L : ℕ) (j : Fin (L^3)) : Position :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i =>
    ((cubicGridIndex L j i).val : ℝ)/(L : ℝ))

theorem cubicGridCenter_apply (L : ℕ) (j : Fin (L^3)) (i : Fin 3) :
    cubicGridCenter L j i = ((cubicGridIndex L j i).val : ℝ)/(L : ℝ) := rfl

theorem cubicGridCenter_norm_le (L : ℕ) (hL : 0 < L) (j : Fin (L^3)) :
    ‖cubicGridCenter L j‖ ≤ 2 := by
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hcoord (i : Fin 3) : 0 ≤ cubicGridCenter L j i ∧
      cubicGridCenter L j i ≤ 1 := by
    rw [cubicGridCenter_apply]
    constructor
    · positivity
    · apply (div_le_iff₀ hpos).2
      have h : ((cubicGridIndex L j i).val : ℝ) < (L : ℝ) := by
        exact_mod_cast (cubicGridIndex L j i).isLt
      linarith
  have hs : ‖cubicGridCenter L j‖^2 ≤ 3 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by
          nlinarith [(hcoord i).1,(hcoord i).2,
            mul_nonneg (hcoord i).1 (sub_nonneg.mpr (hcoord i).2)]
      _ = 3 := by simp
  nlinarith [norm_nonneg (cubicGridCenter L j)]

/-- Distinct grid centers are separated by at least one grid spacing. -/
theorem cubicGridCenter_separated (L : ℕ) (hL : 0 < L)
    (j k : Fin (L^3)) (hjk : j ≠ k) :
    1/(L : ℝ) ≤ dist (cubicGridCenter L j) (cubicGridCenter L k) := by
  classical
  have hne : cubicGridIndex L j ≠ cubicGridIndex L k :=
    fun h => hjk ((cubicGridIndex L).injective h)
  obtain ⟨i,hi⟩ : ∃ i, cubicGridIndex L j i ≠ cubicGridIndex L k i := by
    by_contra! h
    exact hne (funext h)
  let p := cubicGridIndex L j i
  let q := cubicGridIndex L k i
  have hpq : p.val ≠ q.val := fun h => hi (Fin.ext h)
  have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have habs : (1 : ℝ) ≤ |(p.val : ℝ)-(q.val : ℝ)| := by
    rcases lt_or_gt_of_ne hpq with h|h
    · have hh : p.val+1 ≤ q.val := by omega
      have hh' : (p.val : ℝ)+1 ≤ (q.val : ℝ) := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hh : q.val+1 ≤ p.val := by omega
      have hh' : (q.val : ℝ)+1 ≤ (p.val : ℝ) := by exact_mod_cast hh
      rw [abs_of_nonneg (by linarith)]
      linarith
  calc
    _ ≤ dist (cubicGridCenter L j i) (cubicGridCenter L k i) := by
      rw [Real.dist_eq,cubicGridCenter_apply,cubicGridCenter_apply,← sub_div,abs_div,
        abs_of_pos hpos]
      exact div_le_div_of_nonneg_right habs hpos.le
    _ ≤ _ := PiLp.dist_apply_le _ _ i

theorem scaledOrbital_contDiff (v : Position → ℝ) (c : Position) (L : ℝ)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (scaledOrbital v c L) := by
  unfold scaledOrbital
  fun_prop

/-- Localization to an open ball of radius 2/(8L) centered at each grid point. -/
theorem gridOrbital_nonzero_dist (v : Position → ℝ)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0)
    (L : ℕ) (hL : 0 < L) (j : Fin (L^3)) (x : Position)
    (hx : scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)) x ≠ 0) :
    dist x (cubicGridCenter L j) < 1/(4*(L : ℝ)) := by
  have hp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hn : ‖(8*(L : ℝ)) • (x-cubicGridCenter L j)‖ < 2 := by
    by_contra! h
    exact hx (by simp [scaledOrbital,hv _ h])
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm] at hn
  apply (lt_div_iff₀ (by positivity : 0 < 4*(L : ℝ))).2
  nlinarith

theorem gridOrbital_disjoint (v : Position → ℝ)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0)
    (L : ℕ) (hL : 0 < L) (j k : Fin (L^3)) (hjk : j ≠ k)
    (x : Position) :
    scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)) x *
      scaledOrbital v (cubicGridCenter L k) (8*(L : ℝ)) x = 0 := by
  by_contra h
  have hj := gridOrbital_nonzero_dist v hv L hL j x (fun hz => h (by rw [hz,zero_mul]))
  have hk := gridOrbital_nonzero_dist v hv L hL k x (fun hz => h (by rw [hz,mul_zero]))
  have ht := dist_triangle (cubicGridCenter L j) x (cubicGridCenter L k)
  rw [dist_comm (cubicGridCenter L j) x] at ht
  have hsep := cubicGridCenter_separated L hL j k hjk
  have hp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hEq : 1/(4*(L : ℝ)) = (1/(L : ℝ))/4 := by ring
  rw [hEq] at hj hk
  linarith [div_pos (by norm_num : (0 : ℝ)<1) hp]

theorem gridOrbital_inside_plateau (v : Position → ℝ)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0)
    (L : ℕ) (hL : 0 < L) (j : Fin (L^3)) (x : Position)
    (hx : scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)) x ≠ 0) :
    ‖x‖ ≤ 4 := by
  have hd := gridOrbital_nonzero_dist v hv L hL j x hx
  have hc := cubicGridCenter_norm_le L hL j
  have ht := dist_triangle x (cubicGridCenter L j) 0
  rw [dist_zero_right,dist_zero_right] at ht
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hfrac : 1/(4*(L : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(L : ℝ))).2
    linarith
  linarith

/-- The actual finite orthonormal family used in the trial state. -/
def localizedFamily (u v : Position → ℝ) (L : ℕ) :
    Option (Fin (L^3)) → Position → ℝ
  | none => u
  | some j => scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ))

theorem localizedFamily_smooth (u v : Position → ℝ) (L : ℕ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∀ r, ContDiff ℝ ∞ (localizedFamily u v L r) := by
  intro r
  cases r with
  | none => exact hu
  | some j => exact scaledOrbital_contDiff _ _ _ hv

theorem localizedFamily_zero_outside (u v : Position → ℝ) (L : ℕ)
    (hL : 0 < L) (hu : ∀ x, 5 ≤ ‖x‖ → u x = 0)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0) :
    ∀ r x, x ∉ Metric.closedBall (0 : Position) 5 → localizedFamily u v L r x = 0 := by
  intro r x hx
  have hn : 5 < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  cases r with
  | none => exact hu x hn.le
  | some j =>
    by_contra h
    exact (not_le_of_gt (by linarith : 4 < ‖x‖))
      (gridOrbital_inside_plateau v hv L hL j x h)

theorem localizedFamily_compact (u v : Position → ℝ) (L : ℕ)
    (hL : 0 < L) (hu : ∀ x, 5 ≤ ‖x‖ → u x = 0)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0) :
    ∀ r, HasCompactSupport (localizedFamily u v L r) := by
  intro r
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Position) 5)
    (localizedFamily_zero_outside u v L hL hu hv r)

theorem localizedFamily_plateau_product (u v : Position → ℝ) (b : ℝ) (L : ℕ)
    (hL : 0 < L) (hu : ∀ x, ‖x‖ ≤ 4 → u x = b)
    (hv : ∀ x, 2 ≤ ‖x‖ → v x = 0) (j : Fin (L^3)) (x : Position) :
    u x * localizedFamily u v L (some j) x =
      b * localizedFamily u v L (some j) x := by
  by_cases hx : localizedFamily u v L (some j) x = 0
  · rw [hx,mul_zero,mul_zero]
  · rw [hu x (gridOrbital_inside_plateau v hv L hL j x hx)]

theorem localizedFamily_orthonormal (u v : Position → ℝ) (b : ℝ) (L : ℕ)
    (hL : 0 < L) (hup : ∀ x, ‖x‖ ≤ 4 → u x = b)
    (hvz : ∀ x, 2 ≤ ‖x‖ → v x = 0)
    (hun : (∫ x, (u x)^2) = 1) (hvn : (∫ x, (v x)^2) = 1)
    (hvm : (∫ x, v x) = 0) :
    ∀ r t, (∫ y, localizedFamily u v L r y * localizedFamily u v L t y) =
      if r = t then 1 else 0 := by
  classical
  have hscale : 0 < 8*(L : ℝ) := by positivity
  intro r t
  cases r with
  | none =>
    cases t with
    | none => simpa [localizedFamily,pow_two] using hun
    | some j =>
      change (∫ y, u y * localizedFamily u v L (some j) y) = 0
      simp_rw [localizedFamily_plateau_product u v b L hL hup hvz j]
      rw [integral_const_mul]
      change b * (∫ y, scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)) y) = 0
      rw [scaledOrbital_zero_mean _ _ _ hscale hvm,mul_zero]
  | some j =>
    cases t with
    | none =>
      simp_rw [mul_comm (localizedFamily u v L (some j) _)]
      change (∫ y, u y * localizedFamily u v L (some j) y) = 0
      simp_rw [localizedFamily_plateau_product u v b L hL hup hvz j]
      rw [integral_const_mul]
      change b * (∫ y, scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)) y) = 0
      rw [scaledOrbital_zero_mean _ _ _ hscale hvm,mul_zero]
    | some k =>
      by_cases h : j = k
      · subst k
        simpa [localizedFamily,pow_two] using
          scaledOrbital_norm v (cubicGridCenter L j) (8*(L : ℝ)) hscale hvn
      · simp only [Option.some.injEq,h,if_false]
        simp_rw [localizedFamily,gridOrbital_disjoint v hvz L hL j k h]
        simp

/-- Exchange/pairing matrix elements diverge in total like the grid scale,
    while the condensate orbital stays fixed. -/
theorem localizedFamily_exchange_sum (u v : Position → ℝ) (b : ℝ) (L : ℕ)
    (hL : 0 < L) (hup : ∀ x, ‖x‖ ≤ 4 → u x = b)
    (hvz : ∀ x, 2 ≤ ‖x‖ → v x = 0) :
    (∑ j : Fin (L^3), twoBodyOrbitalMatrix (localizedFamily u v L)
      coulombKernel none (some j) (some j) none) =
      b^2*(L : ℝ)/64 * coulombBilinear v v := by
  have hscale : 0 < 8*(L : ℝ) := by positivity
  have hterm (j : Fin (L^3)) :
      twoBodyOrbitalMatrix (localizedFamily u v L) coulombKernel none (some j) (some j) none =
        b^2 * ((8*(L : ℝ))^2)⁻¹ * coulombBilinear v v := by
    let w := localizedFamily u v L (some j)
    have hp (x : Position) : u x * w x = b*w x :=
      localizedFamily_plateau_product u v b L hL hup hvz j x
    calc
      _ = coulombBilinear (fun x => b*w x) (fun x => b*w x) := by
        unfold twoBodyOrbitalMatrix coulombBilinear
        apply integral_congr_ae
        filter_upwards [] with z
        change coulombKernel z * (u z.1*w z.1) * (w z.2*u z.2) = _
        rw [mul_comm (w z.2),hp,hp]
        ring
      _ = _ := by
        rw [coulombBilinear_const_mul_self]
        change b^2 * coulombBilinear
          (scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ)))
          (scaledOrbital v (cubicGridCenter L j) (8*(L : ℝ))) = _
        rw [scaledOrbital_coulomb _ _ _ hscale]
        ring
  simp_rw [hterm]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have hne : (L : ℝ) ≠ 0 := by positivity
  field_simp [hne] <;> ring

end PC000597

#print axioms PC000597.normalized_plateau_orbital
#print axioms PC000597.cubicGridCenter_norm_le
#print axioms PC000597.cubicGridCenter_separated
#print axioms PC000597.scaledOrbital_contDiff
#print axioms PC000597.gridOrbital_nonzero_dist
#print axioms PC000597.gridOrbital_disjoint
#print axioms PC000597.gridOrbital_inside_plateau
#print axioms PC000597.localizedFamily_smooth
#print axioms PC000597.localizedFamily_zero_outside
#print axioms PC000597.localizedFamily_compact
#print axioms PC000597.localizedFamily_plateau_product
#print axioms PC000597.localizedFamily_orthonormal
#print axioms PC000597.localizedFamily_exchange_sum

namespace PC000597

/-- Products of compactly supported continuous orbitals are integrable. -/
theorem compactOrbital_product_integrable {ι : Type*} (u : ι → Position → ℝ)
    (hu : ∀ j, Continuous (u j)) (hc : ∀ j, HasCompactSupport (u j)) :
    ∀ j k, Integrable (fun x => u j x * u k x) volume := by
  intro j k
  have hs : HasCompactSupport (fun x => u j x * u k x) := by
    apply HasCompactSupport.intro (hc j)
    intro x hx
    have hz : u j x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  exact ((hu j).mul (hu k)).integrable_of_hasCompactSupport hs

theorem pairing_beta_half :
    (Real.sqrt 2*(1/2 : ℝ)-2*(1/2 : ℝ)^2)/(1+(1/2 : ℝ)^2) =
      2*(Real.sqrt 2-1)/5 := by ring

theorem pairing_beta_half_pos : 0 < 2*(Real.sqrt 2-1)/5 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- For every positive coupling, select finite numbers of orbitals and
    particles whose continuous-background energy is strictly negative,
    even with the coarser verified kinetic upper bound. -/
theorem exists_negative_paired_background (α : ℝ) (hα : 0 < α) :
    ∃ (N K : ℕ) (u : Option (Fin K) → Position → ℝ),
      2*K ≤ N+2 ∧
      (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j x, x ∉ Metric.closedBall (0 : Position) 5 → u j x = 0) ∧
      (∀ j k, (∫ y, u j y*u k y) = if j = k then 1 else 0) ∧
      (2/Real.pi)*(((N+2 : ℕ) : ℝ) +
        spatialGradientEnergy (pairedSpatialState (N+2) K u (1/2))) +
        α*pairedBackgroundEnergy N K (1/2) u < 0 := by
  obtain ⟨u₀,b,hb,hu₀,huz,hup,hun⟩ := normalized_plateau_orbital
  obtain ⟨v,hv,hvc,hvz,hvm,hvn,hD⟩ := localized_zero_mean_orbital
  let β : ℝ := 2*(Real.sqrt 2-1)/5
  let C : ℝ := b^2*coulombBilinear v v/64
  let t : ℝ := (2/Real.pi)*(1+orbitalGradientEnergy u₀)
  have hβ : 0 < β := pairing_beta_half_pos
  have hC : 0 < C := by dsimp [C]; positivity
  have hcoef : 0 < α*β*C := mul_pos (mul_pos hα hβ) hC
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (t/(α*β*C)))
  have hLpos : 0 < L := by
    have h : (1 : ℝ) < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL
    exact_mod_cast (show (0 : ℝ) < (L : ℝ) by linarith)
  have hlarge : t < (L : ℝ)*(α*β*C) :=
    (div_lt_iff₀ hcoef).mp (lt_of_le_of_lt (le_max_right _ _) hL)
  let K := L^3
  let u : Option (Fin K) → Position → ℝ := localizedFamily u₀ v L
  let B := Metric.closedBall (0 : Position) 5
  have hB : IsCompact B := isCompact_closedBall _ _
  have hs : ∀ j, ContDiff ℝ ∞ (u j) :=
    localizedFamily_smooth u₀ v L hu₀ hv
  have hz : ∀ j x, x ∉ B → u j x = 0 :=
    localizedFamily_zero_outside u₀ v L hLpos huz hvz
  have hc : ∀ j, HasCompactSupport (u j) :=
    localizedFamily_compact u₀ v L hLpos huz hvz
  have hi := compactOrbital_product_integrable u (fun j => (hs j).continuous) hc
  have ho : ∀ j k, (∫ y, u j y*u k y) = if j = k then 1 else 0 :=
    localizedFamily_orthonormal u₀ v b L hLpos hup hvz hun hvn hvm
  have hX : (∑ j : Fin K, twoBodyOrbitalMatrix u coulombKernel none (some j) (some j) none) =
      (L : ℝ)*C := by
    dsimp [u,K,C]
    rw [localizedFamily_exchange_sum u₀ v b L hLpos hup hvz]
    ring
  let D := twoBodyOrbitalMatrix u coulombKernel none none none none
  have hD0 : 0 ≤ D := by
    unfold D twoBodyOrbitalMatrix
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (coulombKernel_nonneg z) (mul_self_nonneg _)) (mul_self_nonneg _)
  let T (N : ℕ) := (2/Real.pi)*(1+
    spatialGradientEnergy (pairedSpatialState (N+2) K u (1/2))/((N+2 : ℕ) : ℝ))
  let V (N : ℕ) := pairedBackgroundEnergy N K (1/2) u/((N+2 : ℕ) : ℝ)
  have hT : Tendsto T atTop (𝓝 t) := by
    have h := pairedSpatialState_gradient_tendsto K (1/2) u hs hc hi ho
    exact tendsto_const_nhds.mul (tendsto_const_nhds.add h)
  have hV : Tendsto V atTop (𝓝 (-D/2-β*((L : ℝ)*C))) := by
    have h := pairedBackgroundEnergy_tendsto K (1/2) u B hB
      (fun j => (hs j).continuous) hz hi ho
    rw [pairing_beta_half,hX] at h
    exact h
  have hneg : t+α*(-D/2-β*((L : ℝ)*C)) < 0 := by
    have he : α*β*((L : ℝ)*C) = (L : ℝ)*(α*β*C) := by ring
    have hh : 0 ≤ α*D/2 := by positivity
    linarith
  obtain ⟨N,hN,_,hE⟩ := finite_negative_energy_of_limits (2*K) α t
    (-D/2-β*((L : ℝ)*C)) T V hT hV hneg
  refine ⟨N,K,u,by omega,hs,hz,ho,?_⟩
  have hpos : (0 : ℝ) < ((N+2 : ℕ) : ℝ) := by positivity
  have he := mul_neg_of_neg_of_pos hE hpos
  dsimp [T,V] at he
  have hEq : ((2/Real.pi)*(1+
      spatialGradientEnergy (pairedSpatialState (N+2) K u (1/2))/((N+2 : ℕ) : ℝ)) +
        α*(pairedBackgroundEnergy N K (1/2) u/((N+2 : ℕ) : ℝ))) *
        ((N+2 : ℕ) : ℝ) =
      (2/Real.pi)*(((N+2 : ℕ) : ℝ)+
        spatialGradientEnergy (pairedSpatialState (N+2) K u (1/2))) +
        α*pairedBackgroundEnergy N K (1/2) u := by
    field_simp [hpos.ne'] <;> ring
  rwa [hEq] at he

end PC000597

#print axioms PC000597.exists_negative_paired_background

namespace PC000597

def orbitalLaw (u : Position → ℝ) : Measure Position :=
  volume.withDensity (fun x => ENNReal.ofReal ((u x)^2))

theorem orbitalLaw_probability (u : Position → ℝ)
    (hi : Integrable (fun x => (u x)^2) volume)
    (hn : (∫ x, (u x)^2) = 1) :
    IsProbabilityMeasure (orbitalLaw u) := by
  constructor
  unfold orbitalLaw
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x)),hn,ENNReal.ofReal_one]

instance orbitalLaw_nullSingleton (u : Position → ℝ) :
    NullSingletonClass (orbitalLaw u) := by
  unfold orbitalLaw
  infer_instance

theorem orbitalLaw_integral (u f : Position → ℝ) (hu : Continuous u) :
    (∫ x, f x ∂orbitalLaw u) = ∫ x, (u x)^2*f x := by
  unfold orbitalLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

theorem orbitalLaw_integrable (u f : Position → ℝ) (hu : Continuous u)
    (hi : Integrable (fun x => (u x)^2*f x) volume) :
    Integrable f (orbitalLaw u) := by
  unfold orbitalLaw
  apply (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using hi

theorem orbitalLaw_pair_integrable_integral (u : Position → ℝ)
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable coulombKernel ((orbitalLaw u).prod (orbitalLaw u)) ∧
    (∫ z, coulombKernel z ∂((orbitalLaw u).prod (orbitalLaw u))) =
      coulombBilinear (fun x => (u x)^2) (fun x => (u x)^2) := by
  let f (x : Position) := ENNReal.ofReal ((u x)^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hff : Measurable (fun z : Position × Position => f z.1*f z.2) := by fun_prop
  have hfin : ∀ᵐ z : Position × Position ∂(volume.prod volume), f z.1*f z.2 < ⊤ :=
    Filter.Eventually.of_forall fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsq : HasCompactSupport (fun x => (u x)^2) := by
    apply HasCompactSupport.intro hc
    intro x hx
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  have hi := coulombBilinear_integrable (fun x => (u x)^2) (fun x => (u x)^2)
    (hu.pow 2) (hu.pow 2) hsq hsq
  change Integrable coulombKernel ((volume.withDensity f).prod (volume.withDensity f)) ∧ _
  have hprod : (orbitalLaw u).prod (orbitalLaw u) =
      (volume.prod volume).withDensity (fun z : Position × Position => f z.1*f z.2) :=
    prod_withDensity hf hf
  rw [← show orbitalLaw u = volume.withDensity f from rfl,hprod]
  have he (z : Position × Position) :
      (f z.1*f z.2).toReal • coulombKernel z =
        coulombKernel z*((u z.1)^2*(u z.2)^2) := by
    simp only [f,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    ring
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' hff hfin).2
    simpa only [he] using hi
  · rw [integral_withDensity_eq_integral_toReal_smul hff hfin]
    simp only [he,coulombBilinear]

theorem pointPotential_measurable (u : Position → ℝ) (hu : Continuous u) :
    Measurable (condensatePotential u coulombKernel) := by
  have h : Measurable (fun z : Position × Position =>
      coulombKernel z*(u z.1*u z.1)) := by
    unfold coulombKernel
    fun_prop
  exact h.stronglyMeasurable.integral_prod_left'.measurable

/-- Averaging a point-nucleus potential against the normalized condensate
    density reproduces the exact two-body orbital integral. -/
theorem orbitalLaw_pointPotential (u : Position → ℝ)
    (v : Position → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v) :
    Integrable (condensatePotential v coulombKernel) (orbitalLaw u) ∧
    (∫ R, condensatePotential v coulombKernel R ∂orbitalLaw u) =
      coulombBilinear (fun x => (u x)^2) (fun x => (v x)^2) := by
  have hsu : HasCompactSupport (fun x => (u x)^2) := by
    apply HasCompactSupport.intro hcu
    intro x hx
    have hz : u x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  have hsv : HasCompactSupport (fun x => (v x)^2) := by
    apply HasCompactSupport.intro hcv
    intro x hx
    have hz : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  have hi := coulombBilinear_integrable (fun x => (v x)^2) (fun x => (u x)^2)
    (hv.pow 2) (hu.pow 2) hsv hsu
  let F (z : Position × Position) := coulombKernel z*((v z.1)^2*(u z.2)^2)
  have hF : Integrable F (volume.prod volume) := hi
  have he (y : Position) : (∫ x, F (x,y)) = (u y)^2 * condensatePotential v coulombKernel y := by
    unfold F condensatePotential
    simp_rw [pow_two]
    calc
      _ = ∫ x, (coulombKernel (x,y)*(v x*v x))*(u y*u y) := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := by rw [integral_mul_const,mul_comm]
  constructor
  · apply orbitalLaw_integrable u _ hu
    simpa only [he] using hF.integral_prod_right
  · rw [orbitalLaw_integral u _ hu,← coulombBilinear_swap (fun x => (v x)^2) (fun x => (u x)^2)]
    unfold coulombBilinear
    change _ = ∫ z, F z ∂(volume.prod volume)
    rw [integral_prod_symm F hi]
    simp only [he]

end PC000597

#print axioms PC000597.orbitalLaw_probability
#print axioms PC000597.orbitalLaw_pair_integrable_integral
#print axioms PC000597.orbitalLaw_pointPotential

namespace PC000597

theorem nuclearLaw_integrable_one (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a : Fin M) (f : Position → ℝ)
    (hf : Integrable f ν) :
    Integrable (fun R : Fin M → Position => f (R a)) (nuclearLaw M ν) := by
  have hp : MeasurePreserving (fun R : Fin M → Position => R a)
      (nuclearLaw M ν) ν := ⟨measurable_pi_apply a,nuclearLaw_marginal M ν a⟩
  exact hp.integrable_comp_of_integrable hf

theorem nuclearLaw_integrable_pair (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (a b : Fin M) (hab : a ≠ b)
    (f : Position × Position → ℝ) (hf : Integrable f (ν.prod ν)) :
    Integrable (fun R : Fin M → Position => f (R a,R b)) (nuclearLaw M ν) := by
  have hp : MeasurePreserving (fun R : Fin M → Position => (R a,R b))
      (nuclearLaw M ν) (ν.prod ν) := ⟨by fun_prop,nuclearLaw_pair_marginal M ν a b hab⟩
  exact hp.integrable_comp_of_integrable hf

theorem nuclearLaw_pair_sum (M : ℕ) (ν : Measure Position)
    [IsProbabilityMeasure ν] (f : Position × Position → ℝ)
    (hm : Measurable f) (hi : Integrable f (ν.prod ν)) :
    Integrable (fun R : Fin M → Position =>
      ∑ a : Fin M, ∑ b : Fin M, if a < b then f (R a,R b) else 0) (nuclearLaw M ν) ∧
    (∫ R : Fin M → Position, (∑ a : Fin M, ∑ b : Fin M,
      if a < b then f (R a,R b) else 0) ∂nuclearLaw M ν) =
      (M : ℝ)*((M : ℝ)-1)/2*(∫ z, f z ∂ν.prod ν) := by
  classical
  have h (a b : Fin M) : Integrable (fun R : Fin M → Position =>
      if a < b then f (R a,R b) else 0) (nuclearLaw M ν) := by
    by_cases hab : a < b
    · simp only [hab,if_true]
      exact nuclearLaw_integrable_pair M ν a b (ne_of_lt hab) f hi
    · simp [hab]
  constructor
  · exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => h a b
  · rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => h a b)]
    simp_rw [integral_finsetSum _ (fun b _ => h _ b)]
    have he (a b : Fin M) :
        (∫ R : Fin M → Position, (if a < b then f (R a,R b) else 0) ∂nuclearLaw M ν) =
          if a < b then (∫ z, f z ∂ν.prod ν) else 0 := by
      by_cases hab : a < b
      · simp only [hab,if_true]
        exact nuclearLaw_integral_pair M ν a b (ne_of_lt hab) f hm
      · simp [hab]
    simp_rw [he]
    exact unordered_pair_sum_const M _

/-- The exact finite-nucleus scalar potential energy of the paired state.
    This formula is derived below from the original configuration integral. -/
def pairedPointScalar (N K M : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (R : Fin M → Position) : ℝ :=
  pairedTwoBodyScaledSum N K a u coulombKernel / 2 -
  (((N+2 : ℕ) : ℝ)/(M : ℝ)) *
    (∑ b : Fin M, ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r *
      condensatePotential (u r) coulombKernel (R b)) +
  (((N+2 : ℕ) : ℝ)/(M : ℝ))^2 *
    (∑ b : Fin M, ∑ c : Fin M, if b < c then coulombKernel (R b,R c) else 0)

theorem twoBodyOrbitalMatrix_density (u : Position → ℝ)
    (v : Position → ℝ) :
    coulombBilinear (fun x => (u x)^2) (fun x => (v x)^2) =
      ∫ z : Position × Position, coulombKernel z*(u z.1*u z.1)*(v z.2*v z.2)
        ∂(volume.prod volume) := by
  unfold coulombBilinear
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem pairedPointScalar_average (N K M : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ)
    (hM : 0 < M) (hu : ∀ j, Continuous (u j)) (hc : ∀ j, HasCompactSupport (u j))
    (hi : Integrable (fun x => (u none x)^2) volume)
    (hn : (∫ x, (u none x)^2) = 1) :
    Integrable (pairedPointScalar N K M a u) (nuclearLaw M (orbitalLaw (u none))) ∧
    (∫ R, pairedPointScalar N K M a u R ∂nuclearLaw M (orbitalLaw (u none))) =
      pairedBackgroundScalar N K a u coulombKernel -
        (((N+2 : ℕ) : ℝ)^2/(2*(M : ℝ))) *
          twoBodyOrbitalMatrix u coulombKernel none none none none := by
  classical
  let ν := orbitalLaw (u none)
  letI : IsProbabilityMeasure ν := orbitalLaw_probability (u none) hi hn
  let μ := nuclearLaw M ν
  let P (r : Option (Fin K)) := condensatePotential (u r) coulombKernel
  let D (r : Option (Fin K)) := twoBodyOrbitalMatrix u coulombKernel none r none r
  let m (r : Option (Fin K)) := pairedSingleMean (N+2) K a r
  let n : ℝ := ((N+2 : ℕ) : ℝ)
  let z : ℝ := n/(M : ℝ)
  let E : ℝ := pairedTwoBodyScaledSum N K a u coulombKernel/2
  let A (R : Fin M → Position) : ℝ := ∑ b : Fin M, ∑ r : Option (Fin K), m r * P r (R b)
  let B (R : Fin M → Position) : ℝ :=
    ∑ b : Fin M, ∑ c : Fin M, if b < c then coulombKernel (R b,R c) else 0
  have hP (r : Option (Fin K)) :
      Integrable (P r) ν ∧ (∫ x, P r x ∂ν) = D r := by
    have h := orbitalLaw_pointPotential (u none) (u r) (hu none) (hu r) (hc none) (hc r)
    rw [twoBodyOrbitalMatrix_density] at h
    exact h
  have hK : Measurable coulombKernel := by unfold coulombKernel; fun_prop
  have hB := orbitalLaw_pair_integrable_integral (u none) (hu none) (hc none)
  have hB' := nuclearLaw_pair_sum M ν coulombKernel hK hB.1
  have hBi : Integrable B μ := hB'.1
  have hBe : (∫ R, B R ∂μ) = (M : ℝ)*((M : ℝ)-1)/2*D none := by
    rw [show (∫ R, B R ∂μ) = _ from hB'.2]
    rw [hB.2,twoBodyOrbitalMatrix_density]
    rfl
  have hAi (b : Fin M) (r : Option (Fin K)) :
      Integrable (fun R : Fin M → Position => m r*P r (R b)) μ :=
    (nuclearLaw_integrable_one M ν b (P r) (hP r).1).const_mul _
  have hA : Integrable A μ :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun r _ => hAi b r
  have hAe : (∫ R, A R ∂μ) = (M : ℝ)*(∑ r, m r*D r) := by
    unfold A
    rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun r _ => hAi b r)]
    simp_rw [integral_finsetSum _ (fun r _ => hAi _ r),integral_const_mul]
    simp_rw [show ∀ b : Fin M, ∀ r : Option (Fin K),
        (∫ R : Fin M → Position, P r (R b) ∂μ) = D r from
      fun b r => (nuclearLaw_integral_one M ν b (P r)
        (pointPotential_measurable (u r) (hu r))).trans (hP r).2]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hconst : Integrable (fun _ : Fin M → Position => E) μ := integrable_const _
  have he (R : Fin M → Position) :
      pairedPointScalar N K M a u R = E-z*A R+z^2*B R := rfl
  have hzi := hA.const_mul z
  have hbi := hBi.const_mul (z^2)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  constructor
  · have h := (hconst.sub hzi).add hbi
    change Integrable (fun R => E-z*A R+z^2*B R) μ at h
    exact h
  · simp_rw [he]
    change (∫ R, ((fun _ : Fin M → Position => E) -
      (fun R => z*A R) + (fun R => z^2*B R)) R ∂μ) = _
    rw [integral_add' (hconst.sub hzi) hbi,integral_sub' hconst hzi]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rw [integral_const_mul,hAe,integral_const_mul,hBe]
    change E-z*((M : ℝ)*∑ r, m r*D r)+
      z^2*((M : ℝ)*((M : ℝ)-1)/2*D none) =
      E-n*(∑ r, m r*D r)+n^2/2*D none-n^2/(2*(M : ℝ))*D none
    dsimp [z]
    field_simp [hM'.ne'] <;> ring

end PC000597

#print axioms PC000597.nuclearLaw_pair_sum
#print axioms PC000597.pairedPointScalar_average

namespace PC000597

theorem pointOrbital_integrable {ι : Type*} (u : ι → Position → ℝ)
    (hu : ∀ j, Continuous (u j)) (hc : ∀ j, HasCompactSupport (u j))
    (R : Position) (j k : ι) :
    Integrable (fun x => (coulombKernel (x,R)*u j x)*u k x) volume := by
  have hs : HasCompactSupport (fun x => u j x*u k x) := by
    apply HasCompactSupport.intro (hc j)
    intro x hx
    have hz : u j x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hz]
  have h := LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
    (coulomb_shift_locallyIntegrable R) ((hu j).mul (hu k)) hs
  simpa only [coulombKernel,smul_eq_mul,mul_assoc,Pi.mul_apply] using h

theorem pairedState_onebody_integrable (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (V : Position → ℝ)
    (hi : ∀ j k, Integrable (fun y => u j y*u k y) volume)
    (hv : ∀ j k, Integrable (fun y => (V y*u j y)*u k y) volume) :
    Integrable (fun x : Configuration (N+2) =>
      (∑ i : Fin (N+2), V (x i))*(pairedSpatialState (N+2) K u a x)^2) volume := by
  let φ := pairedSpatialState (N+2) K u a
  let c := pairedCoeff (N+2) K a
  have he (x : Configuration (N+2)) :
      headState u (fun r y => V y*u r y) c x * headState u u c x =
        V (x 0)*(φ x)^2 := by
    rw [headState_mul_potential,headState_eq_linearTensor]
    change _ = V (x 0)*(pairedSpatialState (N+2) K u a x)^2
    rw [pairedSpatialState_eq_linearTensor]
    dsimp [c]
    ring
  have h₀ : Integrable (fun x => V (x 0)*(φ x)^2) volume := by
    have h := headState_product_integrable u (fun r y => V y*u r y) u c c hi hv
    simpa only [he] using h
  have hI (i : Fin (N+2)) : Integrable (fun x => V (x i)*(φ x)^2) volume := by
    have h := configuration_integrable_perm (Equiv.swap 0 i)
      (fun x => V (x 0)*(φ x)^2) h₀
    have hsym : ∀ (σ : Equiv.Perm (Fin (N+2))) x, φ (x ∘ σ) = φ x :=
      pairedSpatialState_symmetric _ _ _ _
    simpa only [Function.comp_apply,Equiv.swap_apply_left,hsym] using h
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => hI i

theorem pairedState_twobody_integrable (N K : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ)
    (L : Set Position) (hL : IsCompact L)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ L → u j x = 0) :
    Integrable (fun x : Configuration (N+2) =>
      (∑ i : Fin (N+2), ∑ j : Fin (N+2),
        if i < j then coulombKernel (x i,x j) else 0)*
        (pairedSpatialState (N+2) K u a x)^2) volume := by
  let φ := pairedSpatialState (N+2) K u a
  let c := pairedCoeff (N+2) K a
  let j₀ := Fin.succ (0 : Fin (N+1))
  have hne : (0 : Fin (N+2)) ≠ j₀ := by simp [j₀]
  have hi (b d : Fin (N+2) → Option (Fin K)) :=
    orbitalTensor_twobody_integrable N u b d coulombKernel coulomb_pair_locallyIntegrable L hL hu hz
  have hf : Integrable (fun x : Configuration (N+2) =>
      coulombKernel (x 0,x j₀)*(φ x)^2) volume := by
    have h := linearTensor_twobody_integrable u coulombKernel c c hi
    simpa only [φ,c,j₀,pairedSpatialState_eq_linearTensor,pow_two,mul_assoc] using h
  have hI (i j : Fin (N+2)) : Integrable (fun x : Configuration (N+2) =>
      (if i < j then coulombKernel (x i,x j) else 0)*(φ x)^2) volume := by
    by_cases hij : i < j
    · simp only [hij,if_true]
      exact symmetric_pair_integrable φ coulombKernel
        (pairedSpatialState_symmetric (N+2) K u a) 0 j₀ i j hne (ne_of_lt hij) hf
    · simp [hij]
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j

/-- Identification of the scalar expression with the actual official
    Coulomb potential integrated against the normalized spatial state. -/
theorem pairedPointScalar_eq_integral (N K M : ℕ) (a : ℝ)
    (u : Option (Fin K) → Position → ℝ) (R : Fin M → Position)
    (hN : 2*K ≤ N+2) (L : Set Position) (hL : IsCompact L)
    (hu : ∀ j, Continuous (u j)) (hz : ∀ j x, x ∉ L → u j x = 0)
    (hi : ∀ j k, Integrable (fun y => u j y*u k y) volume)
    (ho : ∀ j k, (∫ y, u j y*u k y) = if j = k then 1 else 0) :
    Integrable (fun x : Configuration (N+2) =>
      coulombPotential R (equalCharges (N+2) M) x*(pairedSpatialState (N+2) K u a x)^2) volume ∧
    (∫ x : Configuration (N+2),
      coulombPotential R (equalCharges (N+2) M) x*(pairedSpatialState (N+2) K u a x)^2) =
      pairedPointScalar N K M a u R := by
  classical
  let φ := pairedSpatialState (N+2) K u a
  let z : ℝ := ((N+2 : ℕ) : ℝ)/(M : ℝ)
  let E (x : Configuration (N+2)) := (∑ i : Fin (N+2), ∑ j : Fin (N+2),
    if i < j then coulombKernel (x i,x j) else 0)*(φ x)^2
  let A (b : Fin M) (x : Configuration (N+2)) :=
    (∑ i : Fin (N+2), coulombKernel (x i,R b))*(φ x)^2
  let C : ℝ := ∑ b : Fin M, ∑ c : Fin M, if b < c then coulombKernel (R b,R c) else 0
  have hc (j : Option (Fin K)) : HasCompactSupport (u j) := HasCompactSupport.intro hL (hz j)
  have hE : Integrable E volume := pairedState_twobody_integrable N K a u L hL hu hz
  have hAe (b : Fin M) : Integrable (A b) volume :=
    pairedState_onebody_integrable N K a u (fun x => coulombKernel (x,R b)) hi
      (pointOrbital_integrable u hu hc (R b))
  have hA : Integrable (fun x => ∑ b : Fin M, A b x) volume :=
    integrable_finsetSum _ fun b _ => hAe b
  have hnorm := pairedSpatialState_normalized (N+2) K u a hN hi ho
  have hφc : Continuous φ := by
    have h : φ = linearTensor u (pairedCoeff (N+2) K a) :=
      funext (pairedSpatialState_eq_linearTensor (N+2) K u a)
    rw [h]
    unfold linearTensor
    have hh (b : Fin (N+2) → Option (Fin K)) : Continuous (orbitalTensor u b) :=
      orbitalTensor_continuous u b hu
    fun_prop
  have hφs : HasCompactSupport φ := by
    have h : φ = linearTensor u (pairedCoeff (N+2) K a) :=
      funext (pairedSpatialState_eq_linearTensor (N+2) K u a)
    rw [h]
    exact linearTensor_hasCompactSupport u _ L hL hz
  have hφsq : HasCompactSupport (fun x => (φ x)^2) := by
    apply HasCompactSupport.intro hφs
    intro x hx
    have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hzero]
  have hφ : Integrable (fun x => (φ x)^2) volume :=
    (hφc.pow 2).integrable_of_hasCompactSupport hφsq
  have he (x : Configuration (N+2)) :
      coulombPotential R (equalCharges (N+2) M) x*(φ x)^2 =
      E x-z*(∑ b : Fin M, A b x)+(z^2*C)*(φ x)^2 := by
    unfold coulombPotential E A C equalCharges coulombKernel
    simp_rw [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
    have hswap : (∑ i : Fin (N+2), ∑ b : Fin M, ‖x i-R b‖⁻¹) =
        ∑ b : Fin M, ∑ i : Fin (N+2), ‖x i-R b‖⁻¹ := Finset.sum_comm
    rw [hswap]
    change ((∑ i : Fin (N+2), ∑ j : Fin (N+2), if i < j then ‖x i-x j‖⁻¹ else 0) -
      z*(∑ b : Fin M, ∑ i : Fin (N+2), ‖x i-R b‖⁻¹) +
      (∑ b : Fin M, ∑ c : Fin M, if b < c then z*z*‖R b-R c‖⁻¹ else 0))*(φ x)^2 = _
    have hsum : (∑ b : Fin M, ∑ c : Fin M,
        if b < c then z*z*‖R b-R c‖⁻¹ else 0) =
        z^2*(∑ b : Fin M, ∑ c : Fin M, if b < c then ‖R b-R c‖⁻¹ else 0) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      by_cases hbc : b < c <;> simp [hbc,pow_two]
    change _ = _
    rw [hsum]
    ring
  have hzi := hA.const_mul z
  have hCi := hφ.const_mul (z^2*C)
  have hAt (b : Fin M) : (∫ x, A b x) =
      ∑ r : Option (Fin K), pairedSingleMean (N+2) K a r *
        condensatePotential (u r) coulombKernel (R b) := by
    unfold A
    rw [pairedSpatialState_onebody_energy N K a u _ hN hi
      (pointOrbital_integrable u hu hc (R b)) ho]
    unfold condensatePotential
    simp only [mul_assoc]
  constructor
  · have h := (hE.sub hzi).add hCi
    change Integrable (fun x => E x-z*(∑ b : Fin M, A b x)+(z^2*C)*(φ x)^2) volume at h
    simp_rw [← he] at h
    exact h
  · change (∫ x, coulombPotential R (equalCharges (N+2) M) x*(φ x)^2) = _
    simp_rw [he]
    change (∫ x, ((E-(fun x => z*(∑ b : Fin M, A b x)))+
      (fun x => (z^2*C)*(φ x)^2)) x) = _
    rw [integral_add' (hE.sub hzi) hCi,integral_sub' hE hzi,integral_const_mul,
      integral_finsetSum _ (fun b _ => hAe b)]
    simp_rw [hAt]
    rw [integral_const_mul,show (∫ x, (φ x)^2) = 1 from hnorm,mul_one]
    unfold E
    rw [pairedSpatialState_twobody_energy N K u a coulombKernel
      coulomb_pair_locallyIntegrable L hL hu hz ho]
    rfl

end PC000597

#print axioms PC000597.pairedPointScalar_eq_integral

namespace PC000597

/-- Collapse for arbitrarily many finite point nuclei with equal positive
    charges. All hypotheses refer to the original official energy form. -/
theorem uniform_discrete_collapse : UniformDiscreteCollapse := by
  intro α hα
  obtain ⟨N,K,u,hN,hs,hz,ho,hneg⟩ := exists_negative_paired_background α hα
  let L := Metric.closedBall (0 : Position) 5
  have hL : IsCompact L := isCompact_closedBall _ _
  have hu (j : Option (Fin K)) : Continuous (u j) := (hs j).continuous
  have hc (j : Option (Fin K)) : HasCompactSupport (u j) :=
    HasCompactSupport.intro hL (hz j)
  have hi := compactOrbital_product_integrable u hu hc
  have hun : (∫ x, (u none x)^2) = 1 := by
    simpa only [pow_two,if_true] using ho none none
  have hui : Integrable (fun x => (u none x)^2) volume := by
    simpa only [pow_two] using hi none none
  let φ := pairedSpatialState (N+2) K u (1/2)
  let c := pairedCoeff (N+2) K (1/2)
  have hφ : φ = linearTensor u c := funext (pairedSpatialState_eq_linearTensor _ _ _ _)
  have hφs : ContDiff ℝ ∞ φ := by rw [hφ]; exact linearTensor_contDiff u c hs
  have hφc : HasCompactSupport φ := by
    rw [hφ]
    exact linearTensor_hasCompactSupport u c L hL hz
  have hφn : (∫ x, (φ x)^2) = 1 :=
    pairedSpatialState_normalized (N+2) K u (1/2) hN hi ho
  let ψ := linearTensor_testWaveFunction u c L hL hz hs
  have hψ : ψ.1 = realSpinLift φ := by rw [hφ]; rfl
  have hψa : antisymmetric ψ.1 := by
    rw [hψ]
    unfold realSpinLift
    apply spinLift_antisymmetric
    intro σ x
    rw [show φ (x ∘ σ) = φ x from pairedSpatialState_symmetric _ _ _ _ σ x]
  have hkin := realSpinLift_kinetic_bound ψ φ hψ hφs hφc hφn
  let T : ℝ := (2/Real.pi)*(((N+2 : ℕ) : ℝ)+spatialGradientEnergy φ)
  let D := twoBodyOrbitalMatrix u coulombKernel none none none none
  have hD : 0 ≤ D := by
    unfold D twoBodyOrbitalMatrix
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (coulombKernel_nonneg z) (mul_self_nonneg _)) (mul_self_nonneg _)
  let ν := orbitalLaw (u none)
  letI : IsProbabilityMeasure ν := orbitalLaw_probability _ hui hun
  letI : NullSingletonClass ν := orbitalLaw_nullSingleton _
  refine ⟨N+2,by omega,?_⟩
  intro M hM
  let μ := nuclearLaw M ν
  let E (R : Fin M → Position) := T+α*pairedPointScalar N K M (1/2) u R
  have havg0 := pairedPointScalar_average N K M (1/2) u hM hu hc hui hun
  have havg : (∫ R, E R ∂μ) =
      T+α*pairedBackgroundEnergy N K (1/2) u -
        α*((N+2 : ℕ) : ℝ)^2/(2*(M : ℝ))*D := by
    unfold E
    have ht : Integrable (fun _ : Fin M → Position => T) μ := integrable_const _
    have he : Integrable (fun R => α*pairedPointScalar N K M (1/2) u R) μ :=
      havg0.1.const_mul _
    rw [integral_add ht he]
    have hmul : (∫ R : Fin M → Position, α*pairedPointScalar N K M (1/2) u R ∂μ) =
        α*(∫ R, pairedPointScalar N K M (1/2) u R ∂μ) := integral_const_mul _ _
    rw [hmul]
    rw [integral_const]
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rw [havg0.2,pairedBackgroundEnergy_eq_scalar N K (1/2) u hN L hL hu hz hi ho]
    dsimp [D]
    ring
  obtain ⟨R,hR,hER⟩ := negative_configuration_of_averaged_energy μ E
    Function.Injective (nuclearLaw_ae_injective M ν) α
    (T+α*pairedBackgroundEnergy N K (1/2) u) D (N+2) M hα hM hD hneg havg
  have hV := pairedPointScalar_eq_integral N K M (1/2) u R hN L hL hu hz hi ho
  have hpoint (x : Configuration (N+2)) :
      coulombIntegrand R (equalCharges (N+2) M) ψ.1 x =
        (coulombPotential R (equalCharges (N+2) M) x*(φ x)^2)*spinFactor (N+2) := by
    unfold coulombIntegrand
    rw [hψ,realSpinLift_density]
    ring
  have hVI : Integrable (coulombIntegrand R (equalCharges (N+2) M) ψ.1) volume := by
    have h := hV.1.mul_const (spinFactor (N+2))
    change Integrable (fun x => (coulombPotential R (equalCharges (N+2) M) x*(φ x)^2)*spinFactor (N+2)) volume at h
    simp_rw [← hpoint] at h
    exact h
  have hVE : (∫ x, coulombIntegrand R (equalCharges (N+2) M) ψ.1 x) =
      pairedPointScalar N K M (1/2) u R * spinFactor (N+2) := by
    simp_rw [hpoint]
    rw [integral_mul_const]
    rw [show (∫ x, coulombPotential R (equalCharges (N+2) M) x*(φ x)^2) = _ from hV.2]
  refine ⟨R,ψ.1,hR,testWaveFunction_memLp ψ,hψa,hkin.1,hVI,?_⟩
  rw [hVE]
  have hS := spinFactor_pos (N+2)
  have hle := hkin.2
  have hle' : (∑ i : Fin (N+2), (magneticKineticEnergy 0 i ψ.1).toReal) ≤
      spinFactor (N+2)*T := by
    change (∑ i : Fin (N+2), (magneticKineticEnergy (fun _ => 0) i ψ.1).toReal) ≤ _
    dsimp [T]
    linarith only [hle]
  have hEn : T+α*pairedPointScalar N K M (1/2) u R < 0 := hER
  have hmul := mul_neg_of_pos_of_neg hS hEn
  nlinarith only [hle',hmul]

end PC000597

/-- Refutation of the proposition copied verbatim from the official
    affirmative PC-597 challenge. -/
theorem pc597_refutation : ¬ StabilityClaim :=
  PC000597.refute_of_uniform_discrete_collapse PC000597.uniform_discrete_collapse

#print axioms PC000597.uniform_discrete_collapse
#print axioms pc597_refutation
