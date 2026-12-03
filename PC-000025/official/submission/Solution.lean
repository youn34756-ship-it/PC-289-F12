import Mathlib

open Filter MeasureTheory Set
open scoped Topology

namespace PhysicsCommons.PC000025

noncomputable section

/-- Local energy of a unit-rest-mass particle with momentum magnitude `q`. -/
def localEnergy (q : ℝ) : ℝ := Real.sqrt (1 + q ^ 2)

/-- Conserved particle energy in the metric with time component `-exp (2 * μ r)`. -/
def particleEnergy (μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  Real.exp (μ r) * localEnergy q

def densityIntegrand (φ μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  q ^ 2 * localEnergy q * φ (particleEnergy μ r q)

def pressureIntegrand (φ μ : ℝ → ℝ) (r q : ℝ) : ℝ :=
  q ^ 4 / localEnergy q * φ (particleEnergy μ r q)

def density (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ q in Ici (0 : ℝ), densityIntegrand φ μ r q

/-- The radial pressure and either tangential pressure have this same value. -/
def pressure (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (4 * Real.pi / 3) * ∫ q in Ici (0 : ℝ), pressureIntegrand φ μ r q

def massIntegrand (φ μ : ℝ → ℝ) (r : ℝ) : ℝ := density φ μ r * r ^ 2

def mass (φ μ : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, massIntegrand φ μ s

def admMass (φ μ : ℝ → ℝ) : ℝ :=
  4 * Real.pi * ∫ s in Ici (0 : ℝ), massIntegrand φ μ s

def compactness (φ μ : ℝ → ℝ) (r : ℝ) : ℝ := 2 * mass φ μ r / r

/-- Static, spherical Einstein–Vlasov equations in areal radius for `f = φ(E)`.
The enclosed mass determines the radial metric component for `r > 0`. -/
structure IsIsotropicSteadyState (φ μ : ℝ → ℝ) (E₀ : ℝ) : Prop where
  measurable_profile : Measurable φ
  nonnegative_profile : ∀ E : ℝ, 0 ≤ φ E
  cutoff_in_unit_interval : E₀ ∈ Ioo (0 : ℝ) 1
  above_cutoff : ∀ E > E₀, φ E = 0
  density_integrable : ∀ r ≥ 0, IntegrableOn (densityIntegrand φ μ r) (Ici (0 : ℝ))
  pressure_integrable : ∀ r ≥ 0, IntegrableOn (pressureIntegrand φ μ r) (Ici (0 : ℝ))
  continuous_lapse_exponent : ContinuousOn μ (Ici (0 : ℝ))
  continuous_density : ContinuousOn (density φ μ) (Ici (0 : ℝ))
  continuous_pressure : ContinuousOn (pressure φ μ) (Ici (0 : ℝ))
  finite_mass : IntegrableOn (massIntegrand φ μ) (Ici (0 : ℝ))
  positive_mass : 0 < admMass φ μ
  compact_matter : ∃ R > 0, ∀ r > R, density φ μ r = 0
  asymptotically_flat : Tendsto μ atTop (𝓝 0)
  positive_radial_metric : ∀ r > 0, 0 < 1 - compactness φ μ r
  lapse_equation : ∀ r > 0, HasDerivAt μ
    ((mass φ μ r / r ^ 2 + 4 * Real.pi * r * pressure φ μ r) /
      (1 - compactness φ μ r)) r
  pressure_balance : ∀ r > 0, HasDerivAt (pressure φ μ)
    (-(density φ μ r + pressure φ μ r) * deriv μ r) r

end

end PhysicsCommons.PC000025

namespace PhysicsCommons.PC000025

theorem mass_hasDerivAt {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 < r) :
    HasDerivAt (mass φ μ) (4 * Real.pi * massIntegrand φ μ r) r := by
  have hc : ContinuousOn (massIntegrand φ μ) (Ici 0) :=
    state.continuous_density.mul (continuous_id.pow 2).continuousOn
  have ho := hc.mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0)
  apply HasDerivAt.const_mul (4 * Real.pi)
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact hc.mono Icc_subset_Ici_self
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi ho r hr
  · exact hc.continuousAt (Ici_mem_nhds hr)

theorem compactness_hasDerivAt {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 < r) :
    HasDerivAt (compactness φ μ)
      ((2 * (4 * Real.pi * r^2 * density φ μ r) - compactness φ μ r) / r) r := by
  have h := ((mass_hasDerivAt state hr).const_mul 2).div (hasDerivAt_id r) hr.ne'
  apply h.congr_deriv
  dsimp [compactness, massIntegrand]
  field_simp [hr.ne']

theorem velocity_moment_bound (x u w : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (hw : 0 < w) :
    3*x/2 + u/3 + Real.sqrt (2*x*u) ≤ (3+1/(3*w))*(x/2+w*u) := by
  have hprod : 0 ≤ 2*x*u := by positivity
  have hsq := Real.sq_sqrt hprod
  have hid : (3*w*u + x/(6*w))^2 - (3*w*u - x/(6*w))^2 = 2*x*u := by
    field_simp
    ring
  have hp : 0 ≤ 3*w*u + x/(6*w) := by positivity
  have h : Real.sqrt (2*x*u) ≤ 3*w*u + x/(6*w) := by
    nlinarith [sq_nonneg (3*w*u-x/(6*w)), Real.sqrt_nonneg (2*x*u)]
  have heq : (3+1/(3*w))*(x/2+w*u) = 3*x/2 + u/3 + (3*w*u+x/(6*w)) := by
    field_simp
    ring
  linarith

theorem pressure_three_le_density {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) :
    3 * pressure φ μ r ≤ density φ μ r := by
  have hp : ∀ q : ℝ, pressureIntegrand φ μ r q ≤ densityIntegrand φ μ r q := by
    intro q
    unfold pressureIntegrand densityIntegrand
    apply mul_le_mul_of_nonneg_right _ (state.nonnegative_profile _)
    have he : 0 < localEnergy q := Real.sqrt_pos.2 (by positivity)
    have he2 : (localEnergy q)^2 = 1 + q^2 := Real.sq_sqrt (by positivity)
    apply (div_le_iff₀ he).2
    calc q^4 ≤ q^2*(1+q^2) := by nlinarith [sq_nonneg q]
         _ = _ := by rw [← he2]; ring
  have hi := MeasureTheory.setIntegral_mono_on
    (state.pressure_integrable r hr) (state.density_integrable r hr)
    measurableSet_Ici (fun q _ => hp q)
  unfold pressure density
  nlinarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]

theorem mass_nonnegative {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) : 0 ≤ mass φ μ r := by
  unfold mass
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg hr
  intro s _
  unfold massIntegrand density
  apply mul_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by positivity)
  apply MeasureTheory.integral_nonneg
  intro q
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (state.nonnegative_profile _)

end PhysicsCommons.PC000025

namespace PhysicsCommons.PC000025

private theorem en_sq (q : ℝ) : localEnergy q ^ 2 = 1 + q^2 :=
  Real.sq_sqrt (by positivity)

private theorem en_pos (q : ℝ) : 0 < localEnergy q := Real.sqrt_pos.2 (by positivity)

private theorem energy_image {a : ℝ} (ha : 0 < a) :
    (fun q => a * localEnergy q) '' Ici 0 = Ici a := by
  ext E
  constructor
  · rintro ⟨q, _, rfl⟩
    change a ≤ a * localEnergy q
    have h : 1 ≤ localEnergy q := by nlinarith [en_sq q, en_pos q, sq_nonneg q]
    nlinarith
  · intro h
    change a ≤ E at h
    have h1 : 1 ≤ E/a := (one_le_div ha).2 h
    have h2 : 0 ≤ (E/a)^2-1 := by nlinarith
    refine ⟨Real.sqrt ((E/a)^2-1), Real.sqrt_nonneg _, ?_⟩
    have hh : localEnergy (Real.sqrt ((E/a)^2-1)) = E/a := by
      nlinarith [en_sq (Real.sqrt ((E/a)^2-1)), Real.sq_sqrt h2,
        en_pos (Real.sqrt ((E/a)^2-1))]
    change a * localEnergy _ = E
    rw [hh]
    field_simp

private theorem energy_deriv (a : ℝ) : ∀ q ∈ Ici (0 : ℝ), HasDerivWithinAt (fun q => a * localEnergy q) (a*q/localEnergy q) (Ici 0) q := by
    intro q _
    have he := (((hasDerivAt_id q).pow 2).const_add 1).sqrt (by dsimp; positivity)
    apply (he.const_mul a).hasDerivWithinAt.congr_deriv
    dsimp [localEnergy]
    ring

private theorem energy_inj {a : ℝ} (ha : 0 < a) : InjOn (fun q => a * localEnergy q) (Ici 0) := by
    intro q hq v hv h
    have hh : localEnergy q = localEnergy v := mul_left_cancel₀ ha.ne' h
    change 0 ≤ q at hq
    change 0 ≤ v at hv
    nlinarith [en_sq q, en_sq v, congrArg (fun z : ℝ => z^2) hh]

theorem energy_substitution (a : ℝ) (ha : 0 < a) (g : ℝ → ℝ) :
    ∫ E in Ici a, g E = ∫ q in Ici 0, (a*q/localEnergy q)*g (a*localEnergy q) := by
  rw [← energy_image ha]
  let f := fun q => a*localEnergy q
  have hd := energy_deriv a
  have hi := energy_inj ha
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd hi g]
  apply setIntegral_congr_fun measurableSet_Ici
  intro q hq
  change |a*q/localEnergy q| * g (a*localEnergy q) = _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg ha.le hq) (en_pos q).le)]

private theorem energy_root {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    Real.sqrt ((a*localEnergy q)^2-a^2) = a*q := by
  have hh : (a*localEnergy q)^2-a^2 = (a*q)^2 := by
    rw [mul_pow, en_sq]
    ring
  rw [hh, Real.sqrt_sq (mul_nonneg ha.le hq)]

theorem density_energy_integral (φ μ : ℝ → ℝ) (r : ℝ) :
    density φ μ r = 4*Real.pi * ∫ E in Ici (Real.exp (μ r)),
      φ E * E^2 * Real.sqrt (E^2 - (Real.exp (μ r))^2) / (Real.exp (μ r))^4 := by
  let a := Real.exp (μ r)
  have ha : 0 < a := Real.exp_pos _
  unfold density
  congr 1
  rw [energy_substitution a ha]
  apply setIntegral_congr_fun measurableSet_Ici
  intro q hq
  change q^2*localEnergy q*φ (a*localEnergy q) =
    (a*q/localEnergy q)*(φ (a*localEnergy q)*(a*localEnergy q)^2*
      Real.sqrt ((a*localEnergy q)^2-a^2)/a^4)
  rw [energy_root ha hq]
  field_simp [ha.ne', (en_pos q).ne']

theorem pressure_energy_integral (φ μ : ℝ → ℝ) (r : ℝ) :
    pressure φ μ r = (4*Real.pi/3) * ∫ E in Ici (Real.exp (μ r)),
      φ E * (Real.sqrt (E^2 - (Real.exp (μ r))^2))^3 / (Real.exp (μ r))^4 := by
  let a := Real.exp (μ r)
  have ha : 0 < a := Real.exp_pos _
  unfold pressure
  congr 1
  rw [energy_substitution a ha]
  apply setIntegral_congr_fun measurableSet_Ici
  intro q hq
  change q^4/localEnergy q*φ (a*localEnergy q) =
    (a*q/localEnergy q)*(φ (a*localEnergy q)* (Real.sqrt ((a*localEnergy q)^2-a^2))^3/a^4)
  rw [energy_root ha hq]
  field_simp [ha.ne', (en_pos q).ne']

noncomputable def densityKernel (φ : ℝ → ℝ) (a E : ℝ) : ℝ :=
  φ E * E^2 * Real.sqrt (E^2-a^2) / a^4

theorem kernel_integrable {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) :
    IntegrableOn (densityKernel φ (Real.exp (μ r))) (Ici (Real.exp (μ r))) := by
  let a := Real.exp (μ r)
  have ha : 0 < a := Real.exp_pos _
  rw [← energy_image ha, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ici (energy_deriv a) (energy_inj ha)]
  refine (integrableOn_congr_fun (g := densityIntegrand φ μ r) ?_ measurableSet_Ici).2
    (state.density_integrable r hr)
  intro q hq
  change |a*q/localEnergy q| * (φ (a*localEnergy q)*(a*localEnergy q)^2*
    Real.sqrt ((a*localEnergy q)^2-a^2)/a^4) = q^2*localEnergy q*φ (a*localEnergy q)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg ha.le hq) (en_pos q).le), energy_root ha hq]
  field_simp [ha.ne', (en_pos q).ne']

theorem lapse_monotone {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) : MonotoneOn μ (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) state.continuous_lapse_exponent
  · intro r hr
    rw [interior_Ici] at hr
    exact (state.lapse_equation r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(state.lapse_equation r hr).deriv]
    have hm := mass_nonnegative state (le_of_lt hr)
    have hp : 0 ≤ pressure φ μ r := by
      unfold pressure
      apply mul_nonneg (by positivity)
      apply MeasureTheory.integral_nonneg
      intro q
      exact mul_nonneg (div_nonneg (by positivity) (en_pos q).le) (state.nonnegative_profile _)
    have hmetric := (state.positive_radial_metric r hr).le
    change 0 < r at hr
    positivity

theorem density_antitone {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) : AntitoneOn (density φ μ) (Ici 0) := by
  intro r hr s hs hrs
  let a := Real.exp (μ r)
  let b := Real.exp (μ s)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (lapse_monotone state hr hs hrs)
  rw [density_energy_integral φ μ s, density_energy_integral φ μ r]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∫ E in Ici b, densityKernel φ b E) ≤ ∫ E in Ici a, densityKernel φ a E
  have hki := kernel_integrable state hr
  have hsub : Ici b ⊆ Ici a := Ici_subset_Ici.mpr hab
  calc
    _ ≤ ∫ E in Ici b, densityKernel φ a E := by
      apply setIntegral_mono_on (kernel_integrable state hs) (hki.mono_set hsub) measurableSet_Ici
      intro E _
      unfold densityKernel
      have hn : 0 ≤ φ E := state.nonnegative_profile _
      apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
      gcongr
    _ ≤ _ := by
      apply setIntegral_mono_set hki _ (Filter.Eventually.of_forall (fun _ h => hsub h))
      apply Filter.Eventually.of_forall
      intro E
      unfold densityKernel
      have hn := state.nonnegative_profile E
      positivity

/-- The starting envelope of the polygon follows from the official mass integral. -/
theorem local_density_le_mean {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 < r) :
    4*Real.pi*r^2*density φ μ r ≤ 3*compactness φ μ r/2 := by
  have hi : IntervalIntegrable (massIntegrand φ μ) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact (state.continuous_density.mul (continuous_id.pow 2).continuousOn).mono Icc_subset_Ici_self
  have hj : IntervalIntegrable (fun s : ℝ => density φ μ r*s^2) volume 0 r :=
    ((continuous_const (y := density φ μ r)).mul (continuous_id.pow 2)).intervalIntegrable 0 r
  have hb := intervalIntegral.integral_mono_on hr.le hj hi (by
    intro s hs
    exact mul_le_mul_of_nonneg_right (density_antitone state hs.1 hr.le hs.2) (sq_nonneg s))
  change (∫ s in (0:ℝ)..r, density φ μ r * s^2) ≤ _ at hb
  rw [intervalIntegral.integral_const_mul, integral_pow] at hb
  norm_num at hb
  unfold compactness mass
  field_simp [hr.ne']
  nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

end PhysicsCommons.PC000025

namespace PhysicsCommons.PC000025

/-- A tangent bound on the change of the density kernel when the lapse increases.
    s is the squared particle speed at the larger lapse, w its weighted mean,
    D = 1 - (a/b)^2, and R is the ratio of the two square-root kernels. -/
theorem kernel_ratio_tangent {s w D R : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (hR : 1 ≤ R) (h : s*(R^2-1) = D*(1-s)) :
    D*((1-w)*(w+D)-(1+D)*(s-w)) ≤ 2*(w+D)^2*(R-1) := by
  have hsr : s*R ≤ s*R^2 := by
    exact mul_le_mul_of_nonneg_left (by nlinarith) hs.le
  have hden : s*(R+1) ≤ 2*(s+D) := by nlinarith only [h, hsr, mul_nonneg hD hs.le, hD]
  have hbase : D*(1-s) ≤ 2*(s+D)*(R-1) := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr hR)]
  have hquad : (s+D)*((1-w)*(w+D)-(1+D)*(s-w)) ≤ (w+D)^2*(1-s) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+D by linarith) (sq_nonneg (s-w))]
  apply le_of_mul_le_mul_left (a := s+D) _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hquad hD,
    mul_le_mul_of_nonneg_left hbase (sq_nonneg (w+D))]


noncomputable def rawDensity (φ : ℝ → ℝ) (a E : ℝ) : ℝ :=
  φ E * E^2 * Real.sqrt (E^2-a^2)

noncomputable def rawPressure (φ : ℝ → ℝ) (a E : ℝ) : ℝ :=
  φ E * (Real.sqrt (E^2-a^2))^3

theorem raw_kernel_tangent (φ : ℝ → ℝ) {a b E : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbE : b ≤ E) (hf : 0 ≤ φ E) (w : ℝ) :
    let D := 1 - (a/b)^2
    let B := rawDensity φ b E
    D*((1-w)*(w+D)*B - (1+D)*(rawPressure φ b E-w*B)) ≤
      2*(w+D)^2*(rawDensity φ a E-B) := by
  dsimp only
  let D := 1-(a/b)^2
  have hb : 0 < b := ha.trans_le hab
  have hE : 0 < E := hb.trans_le hbE
  have hD : 0 ≤ D := by
    have hratio : a/b ≤ 1 := (div_le_one hb).2 hab
    dsimp [D]
    nlinarith [div_nonneg ha.le hb.le]
  rcases eq_or_lt_of_le hbE with h | h
  · subst E
    simp [rawDensity, rawPressure]
    positivity
  let A := rawDensity φ a E
  let B := rawDensity φ b E
  let C := rawPressure φ b E
  let qa := Real.sqrt (E^2-a^2)
  let qb := Real.sqrt (E^2-b^2)
  have hqb : 0 < qb := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (E-b)])
  have hsqa : qa^2 = E^2-a^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (E-a)])
  have hsqb : qb^2 = E^2-b^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (E-b)])
  have hq : qb ≤ qa := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (b-a)])
  let R := qa/qb
  let s := qb^2/E^2
  have hs : 0 < s := by dsimp [s]; positivity
  have hR : 1 ≤ R := (one_le_div hqb).2 hq
  have hid : s*(R^2-1) = D*(1-s) := by
    dsimp [s,R,D]
    field_simp [hE.ne',hb.ne',hqb.ne']
    rw [hsqa, hsqb]
    ring
  have hbase := kernel_ratio_tangent (w := w) hs hD hR hid
  have hB : 0 ≤ B := by dsimp [B,rawDensity]; positivity
  have hC : C = s*B := by
    change φ E*qb^3 = (qb^2/E^2)*(φ E*E^2*qb)
    field_simp [hE.ne']
  have hA : A = R*B := by
    change φ E*E^2*qa = (qa/qb)*(φ E*E^2*qb)
    field_simp [hqb.ne']
  change D*((1-w)*(w+D)*B-(1+D)*(C-w*B)) ≤ 2*(w+D)^2*(A-B)
  rw [hA,hC]
  linarith only [mul_le_mul_of_nonneg_right hbase hB]


/-- The pointwise tangent integrates without differentiating a measurable profile. -/
theorem integral_kernel_tangent (φ : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hφ : ∀ E, 0 ≤ φ E)
    (hA : IntegrableOn (rawDensity φ a) (Ici a))
    (hB : IntegrableOn (rawDensity φ b) (Ici b))
    (hC : IntegrableOn (rawPressure φ b) (Ici b)) (w : ℝ) :
    let D := 1 - (a/b)^2
    let B := ∫ E in Ici b, rawDensity φ b E
    D*((1-w)*(w+D)*B - (1+D)*((∫ E in Ici b, rawPressure φ b E)-w*B)) ≤
      2*(w+D)^2*((∫ E in Ici a, rawDensity φ a E)-B) := by
  let D := 1 - (a/b)^2
  let A := rawDensity φ a
  let B := rawDensity φ b
  let C := rawPressure φ b
  have hsub : Ici b ⊆ Ici a := Ici_subset_Ici.mpr hab
  have hAr : IntegrableOn A (Ici b) := hA.mono_set hsub
  have ht := setIntegral_mono_on
    (((hB.const_mul ((1-w)*(w+D))).sub ((hC.sub (hB.const_mul w)).const_mul (1+D))).const_mul D)
    ((hAr.sub hB).const_mul (2*(w+D)^2)) measurableSet_Ici
    (fun E hE => raw_kernel_tangent φ ha hab hE (hφ E) w)
  have hm : (∫ E in Ici b, A E) ≤ ∫ E in Ici a, A E := by
    apply setIntegral_mono_set hA _ (Filter.Eventually.of_forall (fun _ h => hsub h))
    apply Filter.Eventually.of_forall
    intro E
    dsimp [A,rawDensity]
    have hp := hφ E
    positivity
  change (∫ E in Ici b, D*((1-w)*(w+D)*B E-(1+D)*(C E-w*B E))) ≤
    (∫ E in Ici b, 2*(w+D)^2*(A E-B E)) at ht
  have hL : IntegrableOn (fun E => (1-w)*(w+D)*B E) (Ici b) := hB.const_mul _
  have hM : IntegrableOn (fun E => w*B E) (Ici b) := hB.const_mul _
  have hQ : IntegrableOn (fun E => (1+D)*(C E-w*B E)) (Ici b) :=
    (hC.sub hM).const_mul _
  rw [integral_const_mul,integral_sub hL hQ,integral_const_mul,integral_const_mul,
    integral_sub hC hM,integral_const_mul,integral_const_mul,integral_sub hAr hB] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hm _) (by positivity)


private theorem rawD_int {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) :
    let a := Real.exp (μ r)
    IntegrableOn (rawDensity φ a) (Ici a) := by
  have hi := (kernel_integrable state hr).const_mul ((Real.exp (μ r))^4)
  apply IntegrableOn.congr_fun hi _ measurableSet_Ici
  intro E _
  dsimp [densityKernel, rawDensity]
  field_simp

private theorem rawP_int {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) :
    let a := Real.exp (μ r)
    IntegrableOn (rawPressure φ a) (Ici a) := by
  let a := Real.exp (μ r)
  have ha : 0 < a := Real.exp_pos _
  dsimp only
  rw [← energy_image ha, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ici (energy_deriv a) (energy_inj ha)]
  apply IntegrableOn.congr_fun ((state.pressure_integrable r hr).const_mul (a^4)) _ measurableSet_Ici
  intro q hq
  change a^4*(q^4/localEnergy q*φ (a*localEnergy q)) =
    |a*q/localEnergy q| * (φ (a*localEnergy q)* (Real.sqrt ((a*localEnergy q)^2-a^2))^3)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg ha.le hq) (en_pos q).le), energy_root ha hq]
  field_simp

theorem density_two_radii {φ μ : ℝ → ℝ} {E₀ r s : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) (hrs : r ≤ s) (w : ℝ) :
    let a := Real.exp (μ r)
    let b := Real.exp (μ s)
    let D := 1 - (a/b)^2
    let B := b^4 * density φ μ s
    D*((1-w)*(w+D)*B-(1+D)*(3*b^4*pressure φ μ s-w*B)) ≤
      2*(w+D)^2*(a^4*density φ μ r-B) := by
  let a := Real.exp (μ r)
  let b := Real.exp (μ s)
  have hs := hr.trans hrs
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (lapse_monotone state hr hs hrs)
  have hd (t : ℝ) : (Real.exp (μ t))^4 * density φ μ t =
      4*Real.pi * ∫ E in Ici (Real.exp (μ t)), rawDensity φ (Real.exp (μ t)) E := by
    rw [density_energy_integral, integral_div]
    unfold rawDensity
    field_simp
  have hp : 3*b^4*pressure φ μ s = 4*Real.pi * ∫ E in Ici b, rawPressure φ b E := by
    rw [pressure_energy_integral, integral_div]
    dsimp [rawPressure,b]
    field_simp
  have ht := integral_kernel_tangent φ ha hab state.nonnegative_profile
    (rawD_int state hr) (rawD_int state hs) (rawP_int state hs) w
  dsimp only at ht ⊢
  rw [hd r,hd s,hp]
  dsimp [a,b] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*Real.pi by positivity)]


noncomputable def supportFactor (w z : ℝ) : ℝ :=
  (1 + (1-z^2)*(1-w)/(2*(w+(1-z^2))))/z^4

theorem supportFactor_one (w : ℝ) : supportFactor w 1 = 1 := by simp [supportFactor]

theorem supportFactor_deriv {w : ℝ} (hw : 0 < w) :
    HasDerivAt (supportFactor w) (-(3+1/w)) 1 := by
  have hid := hasDerivAt_id (1 : ℝ)
  have hD : HasDerivAt (fun z : ℝ => 1-z^2) (-2) 1 := by
    convert (hasDerivAt_const 1 (1 : ℝ)).sub (hid.pow 2) using 1 <;> norm_num <;> rfl
  have hden := (hD.const_add w).const_mul 2
  have hquot := (hD.mul_const (1-w)).div hden (by dsimp; positivity)
  apply ((hquot.const_add 1).div (hid.pow 4) (by norm_num)).congr_deriv
  dsimp
  norm_num
  field_simp [hw.ne']
  <;> ring

theorem density_support_left {φ μ : ℝ → ℝ} {E₀ r s : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hρ : 0 < density φ μ s) (hp : 0 < pressure φ μ s) :
    let w := 3*pressure φ μ s/density φ μ s
    density φ μ s * supportFactor w (Real.exp (μ r)/Real.exp (μ s)) ≤ density φ μ r := by
  let ρ := density φ μ s
  let p := pressure φ μ s
  let w := 3*p/ρ
  let a := Real.exp (μ r)
  let b := Real.exp (μ s)
  let D := 1-(a/b)^2
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (lapse_monotone state hr (hr.trans hrs) hrs)
  have hw : 0 < w := div_pos (mul_pos (by norm_num) hp) hρ
  have hD : 0 ≤ D := by
    have hratio := (div_le_one hb).2 hab
    dsimp [D]
    nlinarith [div_nonneg ha.le hb.le]
  have hsum : 0 < w+D := add_pos_of_pos_of_nonneg hw hD
  have hwρ : w*ρ = 3*p := by dsimp [w]; field_simp [show ρ ≠ 0 from hρ.ne']
  have ht := density_two_radii state hr hrs w
  change D*((1-w)*(w+D)*(b^4*ρ)-(1+D)*(3*b^4*p-w*(b^4*ρ))) ≤
    2*(w+D)^2*(a^4*density φ μ r-b^4*ρ) at ht
  have hz : 3*b^4*p-w*(b^4*ρ) = 0 := by linear_combination -b^4*hwρ
  rw [hz,mul_zero,sub_zero] at ht
  have hclear : b^4*ρ*(2*(w+D)+D*(1-w)) ≤ 2*(w+D)*a^4*density φ μ r := by
    apply le_of_mul_le_mul_left (a := w+D) _ hsum
    linarith only [ht]
  change ρ*((1+D*(1-w)/(2*(w+D)))/(a/b)^4) ≤ density φ μ r
  rw [div_pow, div_div_eq_mul_div]
  field_simp [ha, hb, hsum]
  linarith only [hclear]


private theorem pressure_pos_of_density_pos {φ μ : ℝ → ℝ} {E₀ s : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hs : 0 ≤ s) (hρ : 0 < density φ μ s) :
    0 < pressure φ μ s := by
  have hn : 0 ≤ pressureIntegrand φ μ s := fun q =>
    mul_nonneg (div_nonneg (by positivity) (en_pos q).le) (state.nonnegative_profile _)
  have hi := integral_nonneg hn (μ := volume.restrict (Ici 0))
  by_contra! h
  unfold pressure at h
  have hz : (∫ q in Ici 0, pressureIntegrand φ μ s q) = 0 := by
    apply le_antisymm _ hi
    exact nonpos_of_mul_nonpos_right h (by positivity)
  have he := (integral_eq_zero_iff_of_nonneg hn (state.pressure_integrable s hs)).1 hz
  have he' : densityIntegrand φ μ s =ᵐ[volume.restrict (Ici 0)] 0 := by
    filter_upwards [he] with q hq
    change q^4 / localEnergy q * φ (particleEnergy μ s q) = 0 at hq
    change q^2 * localEnergy q * φ (particleEnergy μ s q) = 0
    rcases mul_eq_zero.mp hq with hq | hq
    · rcases div_eq_zero_iff.mp hq with hq | hq
      · have : q = 0 := by simpa using hq
        simp [this]
      · exact False.elim ((en_pos q).ne' hq)
    · simp [hq]
  have hzero := integral_congr_ae he'
  unfold density at hρ
  simp at hzero
  simpa [hzero] using hρ

noncomputable def radialDensity (φ μ : ℝ → ℝ) (r : ℝ) := 4*Real.pi*r^2*density φ μ r

/-- A smooth-from-the-left lower support for u at s, with a controlled tangent.
    HasDerivAt is only required of the support, not of the kinetic density. -/
theorem radialDensity_support {φ μ : ℝ → ℝ} {E₀ s : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hs : 0 < s) (hρ : 0 < density φ μ s) :
    let u := radialDensity φ μ s
    let x := compactness φ μ s
    ∃ g : ℝ → ℝ, ∃ d : ℝ, g s = u ∧ (∀ r ∈ Icc 0 s, g r ≤ radialDensity φ μ r) ∧
      HasDerivAt g d s ∧ s*d ≤ u*(2-(3*x/2+u/3+Real.sqrt (2*x*u))/(1-x)) := by
  let ρ := density φ μ s
  let p := pressure φ μ s
  let v := p/ρ
  let w := 3*p/ρ
  let b := Real.exp (μ s)
  let u := radialDensity φ μ s
  let x := compactness φ μ s
  have hp := pressure_pos_of_density_pos state hs.le hρ
  have hv : 0 < v := div_pos hp hρ
  have hw : 0 < w := div_pos (mul_pos (by norm_num) hp) hρ
  have hb : 0 < b := Real.exp_pos _
  have hwv : w = 3*v := by dsimp [w,v]; ring
  have hu : 0 < u := by dsimp [u,radialDensity]; positivity
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) (mass_nonnegative state hs.le)) hs.le
  have hmetric := state.positive_radial_metric s hs
  have hμ := state.lapse_equation s hs
  let z := fun r => Real.exp (μ r)/b
  have hz : z s = 1 := div_self hb.ne'
  have hz' : HasDerivAt z (deriv μ s) s := by
    apply (hμ.exp.div_const b).congr_deriv
    rw [← hμ.deriv]
    dsimp [b]
    field_simp
  have hsf := (supportFactor_deriv hw)
  rw [← hz] at hsf
  let g := fun r => 4*Real.pi*r^2*ρ*supportFactor w (z r)
  have hg : HasDerivAt g (4*Real.pi*2*s*ρ + u*(-(3+1/w))*deriv μ s) s := by
    apply (((((hasDerivAt_id s).pow 2).const_mul (4*Real.pi)).mul_const ρ).mul
      (hsf.comp s hz')).congr_deriv
    simp [z,hb.ne',b, supportFactor_one, u, radialDensity, ρ]
    <;> ring
  refine ⟨g,_,?_,?_,hg,?_⟩
  · dsimp [g]
    rw [hz, supportFactor_one, mul_one]
    rfl
  · intro r hr
    exact mul_le_mul_of_nonneg_left (density_support_left state hr.1 hr.2 hρ hp)
      (show 0 ≤ 4*Real.pi*r^2 by positivity) |> fun h => by
        simpa [g,z,w,ρ,b,radialDensity,mul_assoc] using h
  · have hgμ : s*deriv μ s = (x/2+v*u)/(1-x) := by
      rw [hμ.deriv]
      dsimp [x,u,compactness,radialDensity,v,p,ρ]
      field_simp [hs.ne', hρ.ne', hmetric.ne']
      <;> ring
    have hbound := div_le_div_of_nonneg_right (velocity_moment_bound x u v hx hu.le hv)
      (show 0 ≤ 1-x from hmetric.le)
    change s*(4*Real.pi*2*s*ρ+u*(-(3+1/w))*deriv μ s) ≤ _
    have he : s*(4*Real.pi*2*s*ρ+u*(-(3+1/w))*deriv μ s) =
        u*(2-(3+1/w)*(s*deriv μ s)) := by dsimp [u,radialDensity,ρ]; ring
    rw [he,hgμ,hwv]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [← mul_div_assoc]
    exact sub_le_sub_left hbound _


theorem center_bound {φ μ : ℝ → ℝ} {E₀ r : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) (hr : 0 < r) :
    compactness φ μ r ≤ 8*Real.pi*density φ μ 0*r^2/3 := by
  have hi : IntervalIntegrable (massIntegrand φ μ) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.le]
    exact (state.continuous_density.mul (continuous_id.pow 2).continuousOn).mono Icc_subset_Ici_self
  have hj : IntervalIntegrable (fun s : ℝ => density φ μ 0*s^2) volume 0 r :=
    ((continuous_const (y := density φ μ 0)).mul (continuous_id.pow 2)).intervalIntegrable 0 r
  have hb := intervalIntegral.integral_mono_on hr.le hi hj (by
    intro s hs
    exact mul_le_mul_of_nonneg_right (density_antitone state (show (0:ℝ) ≤ 0 by norm_num) hs.1 hs.1) (sq_nonneg s))
  change _ ≤ (∫ s in (0:ℝ)..r, density φ μ 0 * s^2) at hb
  rw [intervalIntegral.integral_const_mul, integral_pow] at hb
  norm_num at hb
  unfold compactness mass
  field_simp [hr]
  linarith only [hb]

theorem compactness_continuousOn {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) : ContinuousOn (compactness φ μ) (Ici 0) := by
  intro r hr
  change 0 ≤ r at hr
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    change Tendsto _ _ (𝓝 _)
    have hlim : Tendsto (fun r : ℝ => 8*Real.pi*density φ μ 0*r^2/3)
        (𝓝[≥] (0:ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => 8*Real.pi*density φ μ 0*r^2/3) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ici 0) (x := (0:ℝ))
    simp only [compactness,div_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact div_nonneg (mul_nonneg (by norm_num) (mass_nonnegative state hr)) hr
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 ≤ r at hr
      rcases eq_or_lt_of_le hr with e | h
      · subst r; simp [compactness]
      · exact center_bound state h
  · exact (compactness_hasDerivAt state h).continuousAt.continuousWithinAt

end PhysicsCommons.PC000025


namespace PC25
-- A vertex stores x, u and a lower bound on sqrt(2*x*u), scaled by S.
structure Vertex where
  x : Int
  u : Int
  root : Int

def S : Int := 1000000000

def good (a : Vertex) : Bool := decide (
  0 < a.x ∧ a.x < S ∧ 0 < a.u ∧ 0 ≤ a.root ∧ a.root^2 ≤ 2*a.x*a.u)

-- Six times the boundary polynomial, multiplied by scale^2 and the
-- positive horizontal displacement. dx and du encode the exact slope.
def poly (scale dx du x u root : Int) : Int :=
  (scale-x)*(6*du*(2*u-x)-12*dx*u) + dx*u*(9*x+2*u+6*root)

def segment (a b : Vertex) : Bool := Id.run do
  let dx := b.x-a.x
  let du := b.u-a.u
  let l := poly S dx du a.x a.u a.root
  let r := poly S dx du b.x b.u b.root
  -- At twice the scale this equals four times the midpoint polynomial.
  let mid := poly (2*S) dx du (a.x+b.x) (a.u+b.u) (a.root+b.root)
  return good a && good b && decide (0 < dx ∧ a.x < 2*a.u ∧
    0 < l ∧ 0 < r ∧ l+r < mid)

def chain : List Vertex → Bool
  | a :: b :: rest => segment a b && chain (b :: rest)
  | _ => true

-- On this last segment x=2u at the claimed rational endpoint.
def closes (a b : Vertex) : Bool := Id.run do
  let dx := b.x-a.x
  let den := dx-2*(b.u-a.u)
  let num := a.x*den + dx*(2*a.u-a.x)
  return decide (2*b.u ≤ b.x ∧ 0 < den ∧
    10250000*num = 5106297*S*den ∧ 2*5106297 < (10250000 : Int))

set_option maxRecDepth 16000
set_option maxHeartbeats 0
def v0 : Vertex := ⟨500000, 750000, 866025⟩
def v1 : Vertex := ⟨1000000, 1500000, 1732050⟩
def v2 : Vertex := ⟨1500000, 2249500, 2597787⟩
def v3 : Vertex := ⟨2000000, 2998000, 3462946⟩
def v4 : Vertex := ⟨2500000, 3746000, 4327817⟩
def v5 : Vertex := ⟨3000000, 4493500, 5192398⟩
def v6 : Vertex := ⟨3500000, 5240500, 6056690⟩
def v7 : Vertex := ⟨4000000, 5987000, 6920693⟩
def v8 : Vertex := ⟨4500000, 6733000, 7784407⟩
def v9 : Vertex := ⟨5000000, 7478500, 8647832⟩
def v10 : Vertex := ⟨5500000, 8223500, 9510967⟩
def v11 : Vertex := ⟨6000000, 8967500, 10373523⟩
def v12 : Vertex := ⟨6500000, 9711000, 11235791⟩
def v13 : Vertex := ⟨7000000, 10454000, 12097768⟩
def v14 : Vertex := ⟨7500000, 11196500, 12959456⟩
def v15 : Vertex := ⟨8000000, 11938500, 13820853⟩
def v16 : Vertex := ⟨8500000, 12680000, 14681961⟩
def v17 : Vertex := ⟨9000000, 13421000, 15542779⟩
def v18 : Vertex := ⟨9500000, 14161000, 16403018⟩
def v19 : Vertex := ⟨10000000, 14900500, 17262966⟩
def v20 : Vertex := ⟨10500000, 15639500, 18122623⟩
def v21 : Vertex := ⟨11000000, 16378000, 18981991⟩
def v22 : Vertex := ⟨11500000, 17116000, 19841068⟩
def v23 : Vertex := ⟨12000000, 17853500, 20699855⟩
def v24 : Vertex := ⟨12500000, 18590500, 21558351⟩
def v25 : Vertex := ⟨13000000, 19326500, 22416266⟩
def v26 : Vertex := ⟨13500000, 20062000, 23273890⟩
def v27 : Vertex := ⟨14000000, 20797000, 24131224⟩
def v28 : Vertex := ⟨14500000, 21531500, 24988267⟩
def v29 : Vertex := ⟨15000000, 22265500, 25845018⟩
def v30 : Vertex := ⟨15500000, 22999000, 26701479⟩
def v31 : Vertex := ⟨16000000, 23732000, 27557648⟩
def v32 : Vertex := ⟨16500000, 24464000, 28413236⟩
def v33 : Vertex := ⟨17000000, 25195500, 29268532⟩
def v34 : Vertex := ⟨17500000, 25926500, 30123537⟩
def v35 : Vertex := ⟨18000000, 26657000, 30978250⟩
def v36 : Vertex := ⟨18500000, 27387000, 31832671⟩
def v37 : Vertex := ⟨19000000, 28116500, 32686801⟩
def v38 : Vertex := ⟨19500000, 28845000, 33540348⟩
def v39 : Vertex := ⟨20000000, 29573000, 34393604⟩
def v40 : Vertex := ⟨20500000, 30300500, 35246567⟩
def v41 : Vertex := ⟨21000000, 31027500, 36099238⟩
def v42 : Vertex := ⟨21500000, 31754000, 36951617⟩
def v43 : Vertex := ⟨22000000, 32480000, 37803703⟩
def v44 : Vertex := ⟨22500000, 33205000, 38655206⟩
def v45 : Vertex := ⟨23000000, 33929500, 39506417⟩
def v46 : Vertex := ⟨23500000, 34653500, 40357335⟩
def v47 : Vertex := ⟨24000000, 35377000, 41207960⟩
def v48 : Vertex := ⟨24500000, 36100000, 42058292⟩
def v49 : Vertex := ⟨25000000, 36822500, 42908332⟩
def v50 : Vertex := ⟨25500000, 37544000, 43757787⟩
def v51 : Vertex := ⟨26000000, 38265000, 44606950⟩
def v52 : Vertex := ⟨26500000, 38985500, 45455819⟩
def v53 : Vertex := ⟨27000000, 39705500, 46304395⟩
def v54 : Vertex := ⟨27500000, 40425000, 47152677⟩
def v55 : Vertex := ⟨28000000, 41144000, 48000666⟩
def v56 : Vertex := ⟨28500000, 41862000, 48848070⟩
def v57 : Vertex := ⟨29000000, 42579500, 49695180⟩
def v58 : Vertex := ⟨29500000, 43296500, 50541997⟩
def v59 : Vertex := ⟨30000000, 44013000, 51388520⟩
def v60 : Vertex := ⟨30500000, 44729000, 52234748⟩
def v61 : Vertex := ⟨31000000, 45444000, 53080391⟩
def v62 : Vertex := ⟨31500000, 46158500, 53925740⟩
def v63 : Vertex := ⟨32000000, 46872500, 54770795⟩
def v64 : Vertex := ⟨32500000, 47586000, 55615555⟩
def v65 : Vertex := ⟨33000000, 48299000, 56460021⟩
def v66 : Vertex := ⟨33500000, 49011500, 57304192⟩
def v67 : Vertex := ⟨34000000, 49723000, 58147777⟩
def v68 : Vertex := ⟨34500000, 50434000, 58991067⟩
def v69 : Vertex := ⟨35000000, 51144500, 59834062⟩
def v70 : Vertex := ⟨35500000, 51854500, 60676762⟩
def v71 : Vertex := ⟨36000000, 52564000, 61519167⟩
def v72 : Vertex := ⟨36500000, 53272500, 62360985⟩
def v73 : Vertex := ⟨37000000, 53980500, 63202507⟩
def v74 : Vertex := ⟨37500000, 54688000, 64043735⟩
def v75 : Vertex := ⟨38000000, 55395000, 64884666⟩
def v76 : Vertex := ⟨38500000, 56101500, 65725303⟩
def v77 : Vertex := ⟨39000000, 56807000, 66565351⟩
def v78 : Vertex := ⟨39500000, 57512000, 67405103⟩
def v79 : Vertex := ⟨40000000, 58216500, 68244560⟩
def v80 : Vertex := ⟨40500000, 58920500, 69083720⟩
def v81 : Vertex := ⟨41000000, 59623500, 69922292⟩
def v82 : Vertex := ⟨41500000, 60326000, 70760568⟩
def v83 : Vertex := ⟨42000000, 61028000, 71598547⟩
def v84 : Vertex := ⟨42500000, 61729500, 72436230⟩
def v85 : Vertex := ⟨43000000, 62430500, 73273617⟩
def v86 : Vertex := ⟨43500000, 63130500, 74110414⟩
def v87 : Vertex := ⟨44000000, 63830000, 74946914⟩
def v88 : Vertex := ⟨44500000, 64529000, 75783118⟩
def v89 : Vertex := ⟨45000000, 65227500, 76619025⟩
def v90 : Vertex := ⟨45500000, 65925500, 77454635⟩
def v91 : Vertex := ⟨46000000, 66622500, 78289654⟩
def v92 : Vertex := ⟨46500000, 67319000, 79124376⟩
def v93 : Vertex := ⟨47000000, 68015000, 79958801⟩
def v94 : Vertex := ⟨47500000, 68710500, 80792929⟩
def v95 : Vertex := ⟨48000000, 69405000, 81626466⟩
def v96 : Vertex := ⟨48500000, 70099000, 82459705⟩
def v97 : Vertex := ⟨49000000, 70792500, 83292646⟩
def v98 : Vertex := ⟨49500000, 71485500, 84125290⟩
def v99 : Vertex := ⟨50000000, 72177500, 84957342⟩
def v100 : Vertex := ⟨50500000, 72869000, 85789096⟩
def v101 : Vertex := ⟨51000000, 73560000, 86620551⟩
def v102 : Vertex := ⟨51500000, 74250500, 87451709⟩
def v103 : Vertex := ⟨52000000, 74940500, 88282569⟩
def v104 : Vertex := ⟨52500000, 75629500, 89112835⟩
def v105 : Vertex := ⟨53000000, 76318000, 89942804⟩
def v106 : Vertex := ⟨53500000, 77006000, 90772473⟩
def v107 : Vertex := ⟨54000000, 77693500, 91601844⟩
def v108 : Vertex := ⟨54500000, 78380000, 92430622⟩
def v109 : Vertex := ⟨55000000, 79066000, 93259101⟩
def v110 : Vertex := ⟨55500000, 79751500, 94087281⟩
def v111 : Vertex := ⟨56000000, 80436500, 94915162⟩
def v112 : Vertex := ⟨56500000, 81120500, 95742448⟩
def v113 : Vertex := ⟨57000000, 81804000, 96569436⟩
def v114 : Vertex := ⟨57500000, 82487000, 97396124⟩
def v115 : Vertex := ⟨58000000, 83169500, 98222512⟩
def v116 : Vertex := ⟨58500000, 83851000, 99048306⟩
def v117 : Vertex := ⟨59000000, 84532000, 99873800⟩
def v118 : Vertex := ⟨59500000, 85212500, 100698994⟩
def v119 : Vertex := ⟨60000000, 85892500, 101523888⟩
def v120 : Vertex := ⟨60500000, 86571500, 102348187⟩
def v121 : Vertex := ⟨61000000, 87250000, 103172186⟩
def v122 : Vertex := ⟨61500000, 87928000, 103995884⟩
def v123 : Vertex := ⟨62000000, 88605500, 104819282⟩
def v124 : Vertex := ⟨62500000, 89282000, 105642084⟩
def v125 : Vertex := ⟨63000000, 89958000, 106464585⟩
def v126 : Vertex := ⟨63500000, 90633500, 107286786⟩
def v127 : Vertex := ⟨64000000, 91308000, 108108390⟩
def v128 : Vertex := ⟨64500000, 91982000, 108929692⟩
def v129 : Vertex := ⟨65000000, 92655500, 109750694⟩
def v130 : Vertex := ⟨65500000, 93328500, 110571395⟩
def v131 : Vertex := ⟨66000000, 94000500, 111391498⟩
def v132 : Vertex := ⟨66500000, 94672000, 112211300⟩
def v133 : Vertex := ⟨67000000, 95343000, 113030801⟩
def v134 : Vertex := ⟨67500000, 96013500, 113850000⟩
def v135 : Vertex := ⟨68000000, 96683000, 114668600⟩
def v136 : Vertex := ⟨68500000, 97352000, 115486899⟩
def v137 : Vertex := ⟨69000000, 98020500, 116304896⟩
def v138 : Vertex := ⟨69500000, 98688000, 117122295⟩
def v139 : Vertex := ⟨70000000, 99355000, 117939391⟩
def v140 : Vertex := ⟨70500000, 100021500, 118756185⟩
def v141 : Vertex := ⟨71000000, 100687500, 119572676⟩
def v142 : Vertex := ⟨71500000, 101352500, 120388568⟩
def v143 : Vertex := ⟨72000000, 102017000, 121204158⟩
def v144 : Vertex := ⟨72500000, 102681000, 122019445⟩
def v145 : Vertex := ⟨73000000, 103344000, 122834132⟩
def v146 : Vertex := ⟨73500000, 104006500, 123648515⟩
def v147 : Vertex := ⟨74000000, 104668500, 124462596⟩
def v148 : Vertex := ⟨74500000, 105329500, 125276077⟩
def v149 : Vertex := ⟨75000000, 105990000, 126089254⟩
def v150 : Vertex := ⟨75500000, 106650000, 126902127⟩
def v151 : Vertex := ⟨76000000, 107309500, 127714697⟩
def v152 : Vertex := ⟨76500000, 107968000, 128526666⟩
def v153 : Vertex := ⟨77000000, 108626000, 129338331⟩
def v154 : Vertex := ⟨77500000, 109283500, 130149692⟩
def v155 : Vertex := ⟨78000000, 109940000, 130960452⟩
def v156 : Vertex := ⟨78500000, 110596000, 131770907⟩
def v157 : Vertex := ⟨79000000, 111251500, 132581058⟩
def v158 : Vertex := ⟨79500000, 111906000, 133390606⟩
def v159 : Vertex := ⟨80000000, 112560000, 134199850⟩
def v160 : Vertex := ⟨80500000, 113213500, 135008790⟩
def v161 : Vertex := ⟨81000000, 113866500, 135817425⟩
def v162 : Vertex := ⟨81500000, 114518500, 136625456⟩
def v163 : Vertex := ⟨82000000, 115170000, 137433183⟩
def v164 : Vertex := ⟨82500000, 115821000, 138240605⟩
def v165 : Vertex := ⟨83000000, 116471000, 139047423⟩
def v166 : Vertex := ⟨83500000, 117120500, 139853936⟩
def v167 : Vertex := ⟨84000000, 117769500, 140660143⟩
def v168 : Vertex := ⟨84500000, 118417500, 141465746⟩
def v169 : Vertex := ⟨85000000, 119065000, 142271044⟩
def v170 : Vertex := ⟨85500000, 119712000, 143076035⟩
def v171 : Vertex := ⟨86000000, 120358000, 143880422⟩
def v172 : Vertex := ⟨86500000, 121003500, 144684503⟩
def v173 : Vertex := ⟨87000000, 121648500, 145488277⟩
def v174 : Vertex := ⟨87500000, 122292500, 146291447⟩
def v175 : Vertex := ⟨88000000, 122936000, 147094309⟩
def v176 : Vertex := ⟨88500000, 123579000, 147896866⟩
def v177 : Vertex := ⟨89000000, 124221000, 148698816⟩
def v178 : Vertex := ⟨89500000, 124862500, 149500459⟩
def v179 : Vertex := ⟨90000000, 125503500, 150301796⟩
def v180 : Vertex := ⟨90500000, 126143500, 151102526⟩
def v181 : Vertex := ⟨91000000, 126783000, 151902949⟩
def v182 : Vertex := ⟨91500000, 127422000, 152703064⟩
def v183 : Vertex := ⟨92000000, 128060000, 153502573⟩
def v184 : Vertex := ⟨92500000, 128697500, 154301774⟩
def v185 : Vertex := ⟨93000000, 129334500, 155100667⟩
def v186 : Vertex := ⟨93500000, 129970500, 155898952⟩
def v187 : Vertex := ⟨94000000, 130606000, 156696930⟩
def v188 : Vertex := ⟨94500000, 131240500, 157494299⟩
def v189 : Vertex := ⟨95000000, 131874500, 158291361⟩
def v190 : Vertex := ⟨95500000, 132508000, 159088113⟩
def v191 : Vertex := ⟨96000000, 133140500, 159884258⟩
def v192 : Vertex := ⟨96500000, 133772500, 160680093⟩
def v193 : Vertex := ⟨97000000, 134404000, 161475620⟩
def v194 : Vertex := ⟨97500000, 135034500, 162270537⟩
def v195 : Vertex := ⟨98000000, 135664500, 163065146⟩
def v196 : Vertex := ⟨98500000, 136294000, 163859445⟩
def v197 : Vertex := ⟨99000000, 136922500, 164653135⟩
def v198 : Vertex := ⟨99500000, 137550500, 165446515⟩
def v199 : Vertex := ⟨100000000, 138177500, 166239285⟩
def v200 : Vertex := ⟨100500000, 138804000, 167031745⟩
def v201 : Vertex := ⟨101000000, 139430000, 167823895⟩
def v202 : Vertex := ⟨101500000, 140055000, 168615435⟩
def v203 : Vertex := ⟨102000000, 140679500, 169406664⟩
def v204 : Vertex := ⟨102500000, 141303500, 170197583⟩
def v205 : Vertex := ⟨103000000, 141926500, 170987891⟩
def v206 : Vertex := ⟨103500000, 142549000, 171777888⟩
def v207 : Vertex := ⟨104000000, 143170500, 172567273⟩
def v208 : Vertex := ⟨104500000, 143791500, 173356348⟩
def v209 : Vertex := ⟨105000000, 144412000, 174145111⟩
def v210 : Vertex := ⟨105500000, 145031500, 174933262⟩
def v211 : Vertex := ⟨106000000, 145650500, 175721102⟩
def v212 : Vertex := ⟨106500000, 146269000, 176508631⟩
def v213 : Vertex := ⟨107000000, 146886500, 177295547⟩
def v214 : Vertex := ⟨107500000, 147503500, 178082150⟩
def v215 : Vertex := ⟨108000000, 148119500, 178868141⟩
def v216 : Vertex := ⟨108500000, 148735000, 179653819⟩
def v217 : Vertex := ⟨109000000, 149350000, 180439186⟩
def v218 : Vertex := ⟨109500000, 149964000, 181223938⟩
def v219 : Vertex := ⟨110000000, 150577500, 182008378⟩
def v220 : Vertex := ⟨110500000, 151190000, 182792204⟩
def v221 : Vertex := ⟨111000000, 151802000, 183575717⟩
def v222 : Vertex := ⟨111500000, 152413500, 184358917⟩
def v223 : Vertex := ⟨112000000, 153024000, 185141502⟩
def v224 : Vertex := ⟨112500000, 153634000, 185923774⟩
def v225 : Vertex := ⟨113000000, 154243000, 186705431⟩
def v226 : Vertex := ⟨113500000, 154851500, 187486774⟩
def v227 : Vertex := ⟨114000000, 155459500, 188267803⟩
def v228 : Vertex := ⟨114500000, 156066500, 189048217⟩
def v229 : Vertex := ⟨115000000, 156673000, 189828317⟩
def v230 : Vertex := ⟨115500000, 157278500, 190607800⟩
def v231 : Vertex := ⟨116000000, 157883500, 191386969⟩
def v232 : Vertex := ⟨116500000, 158487500, 192165521⟩
def v233 : Vertex := ⟨117000000, 159091000, 192943758⟩
def v234 : Vertex := ⟨117500000, 159694000, 193721681⟩
def v235 : Vertex := ⟨118000000, 160296000, 194498987⟩
def v236 : Vertex := ⟨118500000, 160897500, 195275977⟩
def v237 : Vertex := ⟨119000000, 161498000, 196052350⟩
def v238 : Vertex := ⟨119500000, 162098000, 196828407⟩
def v239 : Vertex := ⟨120000000, 162697000, 197603846⟩
def v240 : Vertex := ⟨120500000, 163295500, 198378969⟩
def v241 : Vertex := ⟨121000000, 163893500, 199153777⟩
def v242 : Vertex := ⟨121500000, 164490500, 199927965⟩
def v243 : Vertex := ⟨122000000, 165087000, 200701838⟩
def v244 : Vertex := ⟨122500000, 165682500, 201475091⟩
def v245 : Vertex := ⟨123000000, 166277500, 202248028⟩
def v246 : Vertex := ⟨123500000, 166871500, 203020345⟩
def v247 : Vertex := ⟨124000000, 167465000, 203792345⟩
def v248 : Vertex := ⟨124500000, 168058000, 204564029⟩
def v249 : Vertex := ⟨125000000, 168650000, 205335091⟩
def v250 : Vertex := ⟨125500000, 169241500, 206105838⟩
def v251 : Vertex := ⟨126000000, 169832000, 206875962⟩
def v252 : Vertex := ⟨126500000, 170422000, 207645770⟩
def v253 : Vertex := ⟨127000000, 171011000, 208414956⟩
def v254 : Vertex := ⟨127500000, 171599500, 209183824⟩
def v255 : Vertex := ⟨128000000, 172187000, 209952070⟩
def v256 : Vertex := ⟨128500000, 172774000, 210719999⟩
def v257 : Vertex := ⟨129000000, 173360000, 211487304⟩
def v258 : Vertex := ⟨129500000, 173945500, 212254292⟩
def v259 : Vertex := ⟨130000000, 174530000, 213020656⟩
def v260 : Vertex := ⟨130500000, 175114000, 213786702⟩
def v261 : Vertex := ⟨131000000, 175697500, 214552429⟩
def v262 : Vertex := ⟨131500000, 176280000, 215317532⟩
def v263 : Vertex := ⟨132000000, 176862000, 216082317⟩
def v264 : Vertex := ⟨132500000, 177443000, 216846477⟩
def v265 : Vertex := ⟨133000000, 178023500, 217610319⟩
def v266 : Vertex := ⟨133500000, 178603000, 218373535⟩
def v267 : Vertex := ⟨134000000, 179182000, 219136432⟩
def v268 : Vertex := ⟨134500000, 179760000, 219898703⟩
def v269 : Vertex := ⟨135000000, 180337500, 220660655⟩
def v270 : Vertex := ⟨135500000, 180914000, 221421981⟩
def v271 : Vertex := ⟨136000000, 181490000, 222182987⟩
def v272 : Vertex := ⟨136500000, 182065000, 222943367⟩
def v273 : Vertex := ⟨137000000, 182639500, 223703426⟩
def v274 : Vertex := ⟨137500000, 183213000, 224462858⟩
def v275 : Vertex := ⟨138000000, 183786000, 225221970⟩
def v276 : Vertex := ⟨138500000, 184358000, 225980454⟩
def v277 : Vertex := ⟨139000000, 184929500, 226738618⟩
def v278 : Vertex := ⟨139500000, 185500000, 227496153⟩
def v279 : Vertex := ⟨140000000, 186070000, 228253367⟩
def v280 : Vertex := ⟨140500000, 186639000, 229009953⟩
def v281 : Vertex := ⟨141000000, 187207500, 229766218⟩
def v282 : Vertex := ⟨141500000, 187775000, 230521853⟩
def v283 : Vertex := ⟨142000000, 188342000, 231277167⟩
def v284 : Vertex := ⟨142500000, 188908000, 232031851⟩
def v285 : Vertex := ⟨143000000, 189473500, 232786213⟩
def v286 : Vertex := ⟨143500000, 190038000, 233539945⟩
def v287 : Vertex := ⟨144000000, 190602000, 234293354⟩
def v288 : Vertex := ⟨144500000, 191165000, 235046133⟩
def v289 : Vertex := ⟨145000000, 191727500, 235798589⟩
def v290 : Vertex := ⟨145500000, 192289000, 236550415⟩
def v291 : Vertex := ⟨146000000, 192850000, 237301917⟩
def v292 : Vertex := ⟨146500000, 193410000, 238052788⟩
def v293 : Vertex := ⟨147000000, 193969500, 238803335⟩
def v294 : Vertex := ⟨147500000, 194528000, 239553250⟩
def v295 : Vertex := ⟨148000000, 195086000, 240302842⟩
def v296 : Vertex := ⟨148500000, 195643000, 241051801⟩
def v297 : Vertex := ⟨149000000, 196199500, 241800436⟩
def v298 : Vertex := ⟨149500000, 196755000, 242548438⟩
def v299 : Vertex := ⟨150000000, 197309500, 243295807⟩
def v300 : Vertex := ⟨150500000, 197863500, 244042851⟩
def v301 : Vertex := ⟨151000000, 198416500, 244789262⟩
def v302 : Vertex := ⟨151500000, 198969000, 245535347⟩
def v303 : Vertex := ⟨152000000, 199520500, 246280799⟩
def v304 : Vertex := ⟨152500000, 200071500, 247025924⟩
def v305 : Vertex := ⟨153000000, 200621500, 247770415⟩
def v306 : Vertex := ⟨153500000, 201171000, 248514581⟩
def v307 : Vertex := ⟨154000000, 201719500, 249258111⟩
def v308 : Vertex := ⟨154500000, 202267500, 250001314⟩
def v309 : Vertex := ⟨155000000, 202814500, 250743883⟩
def v310 : Vertex := ⟨155500000, 203360500, 251485815⟩
def v311 : Vertex := ⟨156000000, 203906000, 252227421⟩
def v312 : Vertex := ⟨156500000, 204450500, 252968390⟩
def v313 : Vertex := ⟨157000000, 204994500, 253709032⟩
def v314 : Vertex := ⟨157500000, 205537500, 254449037⟩
def v315 : Vertex := ⟨158000000, 206080000, 255188714⟩
def v316 : Vertex := ⟨158500000, 206621500, 255927754⟩
def v317 : Vertex := ⟨159000000, 207162000, 256666156⟩
def v318 : Vertex := ⟨159500000, 207702000, 257404230⟩
def v319 : Vertex := ⟨160000000, 208241000, 258141666⟩
def v320 : Vertex := ⟨160500000, 208779500, 258878773⟩
def v321 : Vertex := ⟨161000000, 209317000, 259615242⟩
def v322 : Vertex := ⟨161500000, 209854000, 260351381⟩
def v323 : Vertex := ⟨162000000, 210390000, 261086882⟩
def v324 : Vertex := ⟨162500000, 210925000, 261821742⟩
def v325 : Vertex := ⟨163000000, 211459500, 262556273⟩
def v326 : Vertex := ⟨163500000, 211993000, 263290165⟩
def v327 : Vertex := ⟨164000000, 212526000, 264023726⟩
def v328 : Vertex := ⟨164500000, 213058000, 264756646⟩
def v329 : Vertex := ⟨165000000, 213589000, 265488926⟩
def v330 : Vertex := ⟨165500000, 214119500, 266220875⟩
def v331 : Vertex := ⟨166000000, 214649000, 266952182⟩
def v332 : Vertex := ⟨166500000, 215178000, 267683159⟩
def v333 : Vertex := ⟨167000000, 215706000, 268413494⟩
def v334 : Vertex := ⟨167500000, 216233000, 269143186⟩
def v335 : Vertex := ⟨168000000, 216759500, 269872547⟩
def v336 : Vertex := ⟨168500000, 217285000, 270601265⟩
def v337 : Vertex := ⟨169000000, 217810000, 271329651⟩
def v338 : Vertex := ⟨169500000, 218334000, 272057394⟩
def v339 : Vertex := ⟨170000000, 218857000, 272784493⟩
def v340 : Vertex := ⟨170500000, 219379500, 273511260⟩
def v341 : Vertex := ⟨171000000, 219901000, 274237382⟩
def v342 : Vertex := ⟨171500000, 220422000, 274963172⟩
def v343 : Vertex := ⟨172000000, 220942000, 275688316⟩
def v344 : Vertex := ⟨172500000, 221461000, 276412816⟩
def v345 : Vertex := ⟨173000000, 221979500, 277136982⟩
def v346 : Vertex := ⟨173500000, 222497000, 277860502⟩
def v347 : Vertex := ⟨174000000, 223013500, 278583377⟩
def v348 : Vertex := ⟨174500000, 223529500, 279305917⟩
def v349 : Vertex := ⟨175000000, 224044500, 280027811⟩
def v350 : Vertex := ⟨175500000, 224559000, 280749370⟩
def v351 : Vertex := ⟨176000000, 225072500, 281470282⟩
def v352 : Vertex := ⟨176500000, 225585000, 282190547⟩
def v353 : Vertex := ⟨177000000, 226097000, 282910477⟩
def v354 : Vertex := ⟨177500000, 226608000, 283629758⟩
def v355 : Vertex := ⟨178000000, 227118000, 284348391⟩
def v356 : Vertex := ⟨178500000, 227627500, 285066689⟩
def v357 : Vertex := ⟨179000000, 228136000, 285784338⟩
def v358 : Vertex := ⟨179500000, 228643500, 286501337⟩
def v359 : Vertex := ⟨180000000, 229150500, 287218000⟩
def v360 : Vertex := ⟨180500000, 229656500, 287934014⟩
def v361 : Vertex := ⟨181000000, 230161500, 288649377⟩
def v362 : Vertex := ⟨181500000, 230666000, 289364403⟩
def v363 : Vertex := ⟨182000000, 231169500, 290078778⟩
def v364 : Vertex := ⟨182500000, 231672000, 290792503⟩
def v365 : Vertex := ⟨183000000, 232174000, 291505890⟩
def v366 : Vertex := ⟨183500000, 232675000, 292218625⟩
def v367 : Vertex := ⟨184000000, 233175000, 292930708⟩
def v368 : Vertex := ⟨184500000, 233674500, 293642453⟩
def v369 : Vertex := ⟨185000000, 234173000, 294353545⟩
def v370 : Vertex := ⟨185500000, 234670500, 295063985⟩
def v371 : Vertex := ⟨186000000, 235167500, 295774086⟩
def v372 : Vertex := ⟨186500000, 235663500, 296483533⟩
def v373 : Vertex := ⟨187000000, 236158500, 297192326⟩
def v374 : Vertex := ⟨187500000, 236653000, 297900780⟩
def v375 : Vertex := ⟨188000000, 237146500, 298608579⟩
def v376 : Vertex := ⟨188500000, 237639000, 299315724⟩
def v377 : Vertex := ⟨189000000, 238131000, 300022529⟩
def v378 : Vertex := ⟨189500000, 238622000, 300728678⟩
def v379 : Vertex := ⟨190000000, 239112000, 301434171⟩
def v380 : Vertex := ⟨190500000, 239601000, 302139009⟩
def v381 : Vertex := ⟨191000000, 240089500, 302843505⟩
def v382 : Vertex := ⟨191500000, 240577000, 303547345⟩
def v383 : Vertex := ⟨192000000, 241063500, 304250528⟩
def v384 : Vertex := ⟨192500000, 241549500, 304953369⟩
def v385 : Vertex := ⟨193000000, 242034500, 305655552⟩
def v386 : Vertex := ⟨193500000, 242518500, 306357078⟩
def v387 : Vertex := ⟨194000000, 243001500, 307057945⟩
def v388 : Vertex := ⟨194500000, 243484000, 307758470⟩
def v389 : Vertex := ⟨195000000, 243965500, 308458335⟩
def v390 : Vertex := ⟨195500000, 244446000, 309157542⟩
def v391 : Vertex := ⟨196000000, 244926000, 309856405⟩
def v392 : Vertex := ⟨196500000, 245405000, 310554608⟩
def v393 : Vertex := ⟨197000000, 245883000, 311252151⟩
def v394 : Vertex := ⟨197500000, 246360000, 311949034⟩
def v395 : Vertex := ⟨198000000, 246836500, 312645572⟩
def v396 : Vertex := ⟨198500000, 247312000, 313341449⟩
def v397 : Vertex := ⟨199000000, 247786500, 314036665⟩
def v398 : Vertex := ⟨199500000, 248260000, 314731218⟩
def v399 : Vertex := ⟨200000000, 248733000, 315425427⟩
def v400 : Vertex := ⟨200500000, 249205000, 316118972⟩
def v401 : Vertex := ⟨201000000, 249676000, 316811855⟩
def v402 : Vertex := ⟨201500000, 250146000, 317504075⟩
def v403 : Vertex := ⟨202000000, 250615500, 318195949⟩
def v404 : Vertex := ⟨202500000, 251084000, 318887158⟩
def v405 : Vertex := ⟨203000000, 251551500, 319577704⟩
def v406 : Vertex := ⟨203500000, 252018000, 320267584⟩
def v407 : Vertex := ⟨204000000, 252484000, 320957118⟩
def v408 : Vertex := ⟨204500000, 252949000, 321645987⟩
def v409 : Vertex := ⟨205000000, 253413000, 322334189⟩
def v410 : Vertex := ⟨205500000, 253876000, 323021726⟩
def v411 : Vertex := ⟨206000000, 254338500, 323708915⟩
def v412 : Vertex := ⟨206500000, 254800000, 324395437⟩
def v413 : Vertex := ⟨207000000, 255260500, 325081292⟩
def v414 : Vertex := ⟨207500000, 255720000, 325766480⟩
def v415 : Vertex := ⟨208000000, 256178500, 326451000⟩
def v416 : Vertex := ⟨208500000, 256636500, 327135171⟩
def v417 : Vertex := ⟨209000000, 257093500, 327818673⟩
def v418 : Vertex := ⟨209500000, 257549500, 328501507⟩
def v419 : Vertex := ⟨210000000, 258004500, 329183672⟩
def v420 : Vertex := ⟨210500000, 258458500, 329865167⟩
def v421 : Vertex := ⟨211000000, 258912000, 330546311⟩
def v422 : Vertex := ⟨211500000, 259364500, 331226785⟩
def v423 : Vertex := ⟨212000000, 259816000, 331906589⟩
def v424 : Vertex := ⟨212500000, 260266500, 332585722⟩
def v425 : Vertex := ⟨213000000, 260716000, 333264183⟩
def v426 : Vertex := ⟨213500000, 261165000, 333942292⟩
def v427 : Vertex := ⟨214000000, 261613000, 334619730⟩
def v428 : Vertex := ⟨214500000, 262060000, 335296495⟩
def v429 : Vertex := ⟨215000000, 262506000, 335972588⟩
def v430 : Vertex := ⟨215500000, 262951000, 336648007⟩
def v431 : Vertex := ⟨216000000, 263395500, 337323073⟩
def v432 : Vertex := ⟨216500000, 263839000, 337997465⟩
def v433 : Vertex := ⟨217000000, 264281500, 338671184⟩
def v434 : Vertex := ⟨217500000, 264723000, 339344227⟩
def v435 : Vertex := ⟨218000000, 265163500, 340016596⟩
def v436 : Vertex := ⟨218500000, 265603000, 340688290⟩
def v437 : Vertex := ⟨219000000, 266042000, 341359628⟩
def v438 : Vertex := ⟨219500000, 266480000, 342030291⟩
def v439 : Vertex := ⟨220000000, 266917000, 342700277⟩
def v440 : Vertex := ⟨220500000, 267353000, 343369586⟩
def v441 : Vertex := ⟨221000000, 267788000, 344038218⟩
def v442 : Vertex := ⟨221500000, 268222000, 344706173⟩
def v443 : Vertex := ⟨222000000, 268655000, 345373450⟩
def v444 : Vertex := ⟨222500000, 269087500, 346040369⟩
def v445 : Vertex := ⟨223000000, 269519000, 346706610⟩
def v446 : Vertex := ⟨223500000, 269949500, 347372172⟩
def v447 : Vertex := ⟨224000000, 270379000, 348037055⟩
def v448 : Vertex := ⟨224500000, 270807500, 348701258⟩
def v449 : Vertex := ⟨225000000, 271235000, 349364780⟩
def v450 : Vertex := ⟨225500000, 271661500, 350027622⟩
def v451 : Vertex := ⟨226000000, 272087000, 350689783⟩
def v452 : Vertex := ⟨226500000, 272512000, 351351584⟩
def v453 : Vertex := ⟨227000000, 272936000, 352012704⟩
def v454 : Vertex := ⟨227500000, 273359000, 352673141⟩
def v455 : Vertex := ⟨228000000, 273781000, 353332896⟩
def v456 : Vertex := ⟨228500000, 274202000, 353991968⟩
def v457 : Vertex := ⟨229000000, 274622000, 354650357⟩
def v458 : Vertex := ⟨229500000, 275041000, 355308062⟩
def v459 : Vertex := ⟨230000000, 275459000, 355965082⟩
def v460 : Vertex := ⟨230500000, 275876000, 356621418⟩
def v461 : Vertex := ⟨231000000, 276292500, 357277392⟩
def v462 : Vertex := ⟨231500000, 276708000, 357932680⟩
def v463 : Vertex := ⟨232000000, 277122500, 358587283⟩
def v464 : Vertex := ⟨232500000, 277536000, 359241200⟩
def v465 : Vertex := ⟨233000000, 277948500, 359894430⟩
def v466 : Vertex := ⟨233500000, 278360000, 360546973⟩
def v467 : Vertex := ⟨234000000, 278770500, 361198828⟩
def v468 : Vertex := ⟨234500000, 279180000, 361849996⟩
def v469 : Vertex := ⟨235000000, 279588500, 362500475⟩
def v470 : Vertex := ⟨235500000, 279996000, 363150266⟩
def v471 : Vertex := ⟨236000000, 280402500, 363799367⟩
def v472 : Vertex := ⟨236500000, 280808000, 364447779⟩
def v473 : Vertex := ⟨237000000, 281212500, 365095501⟩
def v474 : Vertex := ⟨237500000, 281616500, 365742857⟩
def v475 : Vertex := ⟨238000000, 282019500, 366389522⟩
def v476 : Vertex := ⟨238500000, 282421500, 367035496⟩
def v477 : Vertex := ⟨239000000, 282822500, 367680778⟩
def v478 : Vertex := ⟨239500000, 283222500, 368325369⟩
def v479 : Vertex := ⟨240000000, 283621500, 368969267⟩
def v480 : Vertex := ⟨240500000, 284019500, 369612472⟩
def v481 : Vertex := ⟨241000000, 284416500, 370254983⟩
def v482 : Vertex := ⟨241500000, 284812500, 370896801⟩
def v483 : Vertex := ⟨242000000, 285207500, 371537925⟩
def v484 : Vertex := ⟨242500000, 285601500, 372178354⟩
def v485 : Vertex := ⟨243000000, 285994500, 372818088⟩
def v486 : Vertex := ⟨243500000, 286386500, 373457126⟩
def v487 : Vertex := ⟨244000000, 286777500, 374095469⟩
def v488 : Vertex := ⟨244500000, 287167500, 374733115⟩
def v489 : Vertex := ⟨245000000, 287556500, 375370064⟩
def v490 : Vertex := ⟨245500000, 287944500, 376006315⟩
def v491 : Vertex := ⟨246000000, 288331500, 376641869⟩
def v492 : Vertex := ⟨246500000, 288717500, 377276725⟩
def v493 : Vertex := ⟨247000000, 289102500, 377910882⟩
def v494 : Vertex := ⟨247500000, 289486500, 378544340⟩
def v495 : Vertex := ⟨248000000, 289869500, 379177098⟩
def v496 : Vertex := ⟨248500000, 290251500, 379809156⟩
def v497 : Vertex := ⟨249000000, 290632500, 380440514⟩
def v498 : Vertex := ⟨249500000, 291012500, 381071171⟩
def v499 : Vertex := ⟨250000000, 291391500, 381701126⟩
def v500 : Vertex := ⟨250500000, 291769500, 382330380⟩
def v501 : Vertex := ⟨251000000, 292146500, 382958931⟩
def v502 : Vertex := ⟨251500000, 292522500, 383586779⟩
def v503 : Vertex := ⟨252000000, 292897500, 384213924⟩
def v504 : Vertex := ⟨252500000, 293271500, 384840366⟩
def v505 : Vertex := ⟨253000000, 293644500, 385466103⟩
def v506 : Vertex := ⟨253500000, 294016500, 386091136⟩
def v507 : Vertex := ⟨254000000, 294387500, 386715463⟩
def v508 : Vertex := ⟨254500000, 294757500, 387339085⟩
def v509 : Vertex := ⟨255000000, 295126500, 387962002⟩
def v510 : Vertex := ⟨255500000, 295494000, 388583882⟩
def v511 : Vertex := ⟨256000000, 295860500, 389205056⟩
def v512 : Vertex := ⟨256500000, 296226000, 389825522⟩
def v513 : Vertex := ⟨257000000, 296590500, 390445280⟩
def v514 : Vertex := ⟨257500000, 296954000, 391064329⟩
def v515 : Vertex := ⟨258000000, 297316500, 391682670⟩
def v516 : Vertex := ⟨258500000, 297678000, 392300300⟩
def v517 : Vertex := ⟨259000000, 298038500, 392917221⟩
def v518 : Vertex := ⟨259500000, 298398000, 393533431⟩
def v519 : Vertex := ⟨260000000, 298756500, 394148931⟩
def v520 : Vertex := ⟨260500000, 299114000, 394763719⟩
def v521 : Vertex := ⟨261000000, 299470500, 395377795⟩
def v522 : Vertex := ⟨261500000, 299826000, 395991158⟩
def v523 : Vertex := ⟨262000000, 300180000, 396603479⟩
def v524 : Vertex := ⟨262500000, 300533000, 397215086⟩
def v525 : Vertex := ⟨263000000, 300885000, 397825979⟩
def v526 : Vertex := ⟨263500000, 301236000, 398436157⟩
def v527 : Vertex := ⟨264000000, 301586000, 399045621⟩
def v528 : Vertex := ⟨264500000, 301935000, 399654369⟩
def v529 : Vertex := ⟨265000000, 302283000, 400262401⟩
def v530 : Vertex := ⟨265500000, 302630000, 400869716⟩
def v531 : Vertex := ⟨266000000, 302976000, 401476315⟩
def v532 : Vertex := ⟨266500000, 303320500, 402081865⟩
def v533 : Vertex := ⟨267000000, 303664000, 402686697⟩
def v534 : Vertex := ⟨267500000, 304006500, 403290810⟩
def v535 : Vertex := ⟨268000000, 304348000, 403894203⟩
def v536 : Vertex := ⟨268500000, 304688500, 404496878⟩
def v537 : Vertex := ⟨269000000, 305028000, 405098832⟩
def v538 : Vertex := ⟨269500000, 305366500, 405700065⟩
def v539 : Vertex := ⟨270000000, 305703500, 406300246⟩
def v540 : Vertex := ⟨270500000, 306039500, 406899704⟩
def v541 : Vertex := ⟨271000000, 306374500, 407498440⟩
def v542 : Vertex := ⟨271500000, 306708500, 408096453⟩
def v543 : Vertex := ⟨272000000, 307041500, 408693743⟩
def v544 : Vertex := ⟨272500000, 307373500, 409290309⟩
def v545 : Vertex := ⟨273000000, 307704000, 409885818⟩
def v546 : Vertex := ⟨273500000, 308033500, 410480601⟩
def v547 : Vertex := ⟨274000000, 308362000, 411074659⟩
def v548 : Vertex := ⟨274500000, 308689500, 411667991⟩
def v549 : Vertex := ⟨275000000, 309016000, 412260597⟩
def v550 : Vertex := ⟨275500000, 309341000, 412852141⟩
def v551 : Vertex := ⟨276000000, 309665000, 413442958⟩
def v552 : Vertex := ⟨276500000, 309988000, 414033046⟩
def v553 : Vertex := ⟨277000000, 310310000, 414622406⟩
def v554 : Vertex := ⟨277500000, 310631000, 415211036⟩
def v555 : Vertex := ⟨278000000, 310950500, 415798602⟩
def v556 : Vertex := ⟨278500000, 311269000, 416385438⟩
def v557 : Vertex := ⟨279000000, 311586500, 416971542⟩
def v558 : Vertex := ⟨279500000, 311903000, 417556914⟩
def v559 : Vertex := ⟨280000000, 312218000, 418141220⟩
def v560 : Vertex := ⟨280500000, 312532000, 418724792⟩
def v561 : Vertex := ⟨281000000, 312845000, 419307631⟩
def v562 : Vertex := ⟨281500000, 313157000, 419889736⟩
def v563 : Vertex := ⟨282000000, 313467500, 420470771⟩
def v564 : Vertex := ⟨282500000, 313777000, 421051071⟩
def v565 : Vertex := ⟨283000000, 314085500, 421630635⟩
def v566 : Vertex := ⟨283500000, 314393000, 422209463⟩
def v567 : Vertex := ⟨284000000, 314699000, 422787218⟩
def v568 : Vertex := ⟨284500000, 315004000, 423364235⟩
def v569 : Vertex := ⟨285000000, 315308000, 423940514⟩
def v570 : Vertex := ⟨285500000, 315611000, 424516055⟩
def v571 : Vertex := ⟨286000000, 315912500, 425090519⟩
def v572 : Vertex := ⟨286500000, 316213000, 425664244⟩
def v573 : Vertex := ⟨287000000, 316512500, 426237228⟩
def v574 : Vertex := ⟨287500000, 316810500, 426809134⟩
def v575 : Vertex := ⟨288000000, 317107500, 427380299⟩
def v576 : Vertex := ⟨288500000, 317403500, 427950720⟩
def v577 : Vertex := ⟨289000000, 317698500, 428520399⟩
def v578 : Vertex := ⟨289500000, 317992000, 429088997⟩
def v579 : Vertex := ⟨290000000, 318284500, 429656851⟩
def v580 : Vertex := ⟨290500000, 318576000, 430223960⟩
def v581 : Vertex := ⟨291000000, 318866000, 430789985⟩
def v582 : Vertex := ⟨291500000, 319155000, 431355265⟩
def v583 : Vertex := ⟨292000000, 319443000, 431919798⟩
def v584 : Vertex := ⟨292500000, 319729500, 432483245⟩
def v585 : Vertex := ⟨293000000, 320015000, 433045944⟩
def v586 : Vertex := ⟨293500000, 320299500, 433607894⟩
def v587 : Vertex := ⟨294000000, 320582500, 434168757⟩
def v588 : Vertex := ⟨294500000, 320864500, 434728870⟩
def v589 : Vertex := ⟨295000000, 321145500, 435288232⟩
def v590 : Vertex := ⟨295500000, 321425000, 435846503⟩
def v591 : Vertex := ⟨296000000, 321703500, 436404023⟩
def v592 : Vertex := ⟨296500000, 321980500, 436960451⟩
def v593 : Vertex := ⟨297000000, 322256500, 437516126⟩
def v594 : Vertex := ⟨297500000, 322531500, 438071047⟩
def v595 : Vertex := ⟨298000000, 322805000, 438624873⟩
def v596 : Vertex := ⟨298500000, 323077500, 439177945⟩
def v597 : Vertex := ⟨299000000, 323348500, 439729920⟩
def v598 : Vertex := ⟨299500000, 323618500, 440281139⟩
def v599 : Vertex := ⟨300000000, 323887500, 440831600⟩
def v600 : Vertex := ⟨300500000, 324155000, 441380963⟩
def v601 : Vertex := ⟨301000000, 324421500, 441929567⟩
def v602 : Vertex := ⟨301500000, 324686500, 442477072⟩
def v603 : Vertex := ⟨302000000, 324950500, 443023816⟩
def v604 : Vertex := ⟨302500000, 325213500, 443569800⟩
def v605 : Vertex := ⟨303000000, 325475000, 444114681⟩
def v606 : Vertex := ⟨303500000, 325735500, 444658800⟩
def v607 : Vertex := ⟨304000000, 325994500, 445201814⟩
def v608 : Vertex := ⟨304500000, 326252500, 445744066⟩
def v609 : Vertex := ⟨305000000, 326509000, 446285211⟩
def v610 : Vertex := ⟨305500000, 326764500, 446825591⟩
def v611 : Vertex := ⟨306000000, 327018500, 447364864⟩
def v612 : Vertex := ⟨306500000, 327271500, 447903370⟩
def v613 : Vertex := ⟨307000000, 327523500, 448441109⟩
def v614 : Vertex := ⟨307500000, 327774000, 448977738⟩
def v615 : Vertex := ⟨308000000, 328023500, 449513599⟩
def v616 : Vertex := ⟨308500000, 328271500, 450048347⟩
def v617 : Vertex := ⟨309000000, 328518500, 450582326⟩
def v618 : Vertex := ⟨309500000, 328764000, 451115191⟩
def v619 : Vertex := ⟨310000000, 329008500, 451647284⟩
def v620 : Vertex := ⟨310500000, 329251500, 452178262⟩
def v621 : Vertex := ⟨311000000, 329493500, 452708468⟩
def v622 : Vertex := ⟨311500000, 329734000, 453237555⟩
def v623 : Vertex := ⟨312000000, 329973500, 453765869⟩
def v624 : Vertex := ⟨312500000, 330211500, 454293063⟩
def v625 : Vertex := ⟨313000000, 330448000, 454819137⟩
def v626 : Vertex := ⟨313500000, 330683500, 455344435⟩
def v627 : Vertex := ⟨314000000, 330917500, 455868610⟩
def v628 : Vertex := ⟨314500000, 331150500, 456392007⟩
def v629 : Vertex := ⟨315000000, 331382000, 456914280⟩
def v630 : Vertex := ⟨315500000, 331612500, 457435774⟩
def v631 : Vertex := ⟨316000000, 331841500, 457956142⟩
def v632 : Vertex := ⟨316500000, 332069500, 458475728⟩
def v633 : Vertex := ⟨317000000, 332296000, 458994187⟩
def v634 : Vertex := ⟨317500000, 332521000, 459511517⟩
def v635 : Vertex := ⟨318000000, 332745000, 460028064⟩
def v636 : Vertex := ⟨318500000, 332967500, 460543480⟩
def v637 : Vertex := ⟨319000000, 333189000, 461058111⟩
def v638 : Vertex := ⟨319500000, 333409000, 461571609⟩
def v639 : Vertex := ⟨320000000, 333627500, 462083975⟩
def v640 : Vertex := ⟨320500000, 333845000, 462595552⟩
def v641 : Vertex := ⟨321000000, 334061000, 463105994⟩
def v642 : Vertex := ⟨321500000, 334276000, 463615646⟩
def v643 : Vertex := ⟨322000000, 334489500, 464124162⟩
def v644 : Vertex := ⟨322500000, 334701500, 464631539⟩
def v645 : Vertex := ⟨323000000, 334912500, 465138124⟩
def v646 : Vertex := ⟨323500000, 335122000, 465643569⟩
def v647 : Vertex := ⟨324000000, 335330000, 466147873⟩
def v648 : Vertex := ⟨324500000, 335537000, 466651382⟩
def v649 : Vertex := ⟨325000000, 335742500, 467153748⟩
def v650 : Vertex := ⟨325500000, 335946500, 467654970⟩
def v651 : Vertex := ⟨326000000, 336149500, 468155395⟩
def v652 : Vertex := ⟨326500000, 336351000, 468654673⟩
def v653 : Vertex := ⟨327000000, 336551000, 469152804⟩
def v654 : Vertex := ⟨327500000, 336750000, 469650135⟩
def v655 : Vertex := ⟨328000000, 336947500, 470146317⟩
def v656 : Vertex := ⟨328500000, 337143500, 470641349⟩
def v657 : Vertex := ⟨329000000, 337338500, 471135578⟩
def v658 : Vertex := ⟨329500000, 337532000, 471628654⟩
def v659 : Vertex := ⟨330000000, 337724000, 472120577⟩
def v660 : Vertex := ⟨330500000, 337914500, 472611346⟩
def v661 : Vertex := ⟨331000000, 338104000, 473101308⟩
def v662 : Vertex := ⟨331500000, 338292000, 473590113⟩
def v663 : Vertex := ⟨332000000, 338478500, 474077761⟩
def v664 : Vertex := ⟨332500000, 338663500, 474564250⟩
def v665 : Vertex := ⟨333000000, 338847500, 475049928⟩
def v666 : Vertex := ⟨333500000, 339030000, 475534446⟩
def v667 : Vertex := ⟨334000000, 339211000, 476017802⟩
def v668 : Vertex := ⟨334500000, 339390500, 476499994⟩
def v669 : Vertex := ⟨335000000, 339568500, 476981021⟩
def v670 : Vertex := ⟨335500000, 339745500, 477461234⟩
def v671 : Vertex := ⟨336000000, 339921000, 477940280⟩
def v672 : Vertex := ⟨336500000, 340095000, 478418159⟩
def v673 : Vertex := ⟨337000000, 340267500, 478894868⟩
def v674 : Vertex := ⟨337500000, 340438500, 479370407⟩
def v675 : Vertex := ⟨338000000, 340608500, 479845127⟩
def v676 : Vertex := ⟨338500000, 340777000, 480318674⟩
def v677 : Vertex := ⟨339000000, 340944000, 480791048⟩
def v678 : Vertex := ⟨339500000, 341109500, 481262247⟩
def v679 : Vertex := ⟨340000000, 341273500, 481732270⟩
def v680 : Vertex := ⟨340500000, 341436000, 482201115⟩
def v681 : Vertex := ⟨341000000, 341597000, 482668782⟩
def v682 : Vertex := ⟨341500000, 341757000, 483135623⟩
def v683 : Vertex := ⟨342000000, 341915500, 483601284⟩
def v684 : Vertex := ⟨342500000, 342072500, 484065762⟩
def v685 : Vertex := ⟨343000000, 342228000, 484529057⟩
def v686 : Vertex := ⟨343500000, 342382000, 484991168⟩
def v687 : Vertex := ⟨344000000, 342534500, 485452094⟩
def v688 : Vertex := ⟨344500000, 342685500, 485911833⟩
def v689 : Vertex := ⟨345000000, 342835000, 486370383⟩
def v690 : Vertex := ⟨345500000, 342983000, 486827744⟩
def v691 : Vertex := ⟨346000000, 343129500, 487283915⟩
def v692 : Vertex := ⟨346500000, 343274500, 487738893⟩
def v693 : Vertex := ⟨347000000, 343418000, 488192679⟩
def v694 : Vertex := ⟨347500000, 343560000, 488645270⟩
def v695 : Vertex := ⟨348000000, 343700500, 489096665⟩
def v696 : Vertex := ⟨348500000, 343839500, 489546863⟩
def v697 : Vertex := ⟨349000000, 343977000, 489995863⟩
def v698 : Vertex := ⟨349500000, 344113500, 490444019⟩
def v699 : Vertex := ⟨350000000, 344248000, 490890619⟩
def v700 : Vertex := ⟨350500000, 344381000, 491336016⟩
def v701 : Vertex := ⟨351000000, 344512500, 491780210⟩
def v702 : Vertex := ⟨351500000, 344642500, 492223198⟩
def v703 : Vertex := ⟨352000000, 344771000, 492664981⟩
def v704 : Vertex := ⟨352500000, 344898000, 493105556⟩
def v705 : Vertex := ⟨353000000, 345023500, 493544922⟩
def v706 : Vertex := ⟨353500000, 345147500, 493983079⟩
def v707 : Vertex := ⟨354000000, 345270000, 494420023⟩
def v708 : Vertex := ⟨354500000, 345391000, 494855755⟩
def v709 : Vertex := ⟨355000000, 345510500, 495290273⟩
def v710 : Vertex := ⟨355500000, 345628500, 495723575⟩
def v711 : Vertex := ⟨356000000, 345745000, 496155661⟩
def v712 : Vertex := ⟨356500000, 345860000, 496586528⟩
def v713 : Vertex := ⟨357000000, 345973500, 497016175⟩
def v714 : Vertex := ⟨357500000, 346085000, 497444243⟩
def v715 : Vertex := ⟨358000000, 346195000, 497871087⟩
def v716 : Vertex := ⟨358500000, 346303500, 498296708⟩
def v717 : Vertex := ⟨359000000, 346410500, 498721103⟩
def v718 : Vertex := ⟨359500000, 346516000, 499144271⟩
def v719 : Vertex := ⟨360000000, 346620000, 499566211⟩
def v720 : Vertex := ⟨360500000, 346722000, 499986561⟩
def v721 : Vertex := ⟨361000000, 346822500, 500405680⟩
def v722 : Vertex := ⟨361500000, 346921500, 500823566⟩
def v723 : Vertex := ⟨362000000, 347019000, 501240217⟩
def v724 : Vertex := ⟨362500000, 347115000, 501655633⟩
def v725 : Vertex := ⟨363000000, 347209000, 502069451⟩
def v726 : Vertex := ⟨363500000, 347301500, 502482030⟩
def v727 : Vertex := ⟨364000000, 347392500, 502893368⟩
def v728 : Vertex := ⟨364500000, 347482000, 503303465⟩
def v729 : Vertex := ⟨365000000, 347569500, 503711956⟩
def v730 : Vertex := ⟨365500000, 347655500, 504119202⟩
def v731 : Vertex := ⟨366000000, 347740000, 504525202⟩
def v732 : Vertex := ⟨366500000, 347823000, 504929954⟩
def v733 : Vertex := ⟨367000000, 347904000, 505333094⟩
def v734 : Vertex := ⟨367500000, 347983500, 505734982⟩
def v735 : Vertex := ⟨368000000, 348061500, 506135618⟩
def v736 : Vertex := ⟨368500000, 348137500, 506534636⟩
def v737 : Vertex := ⟨369000000, 348212000, 506932397⟩
def v738 : Vertex := ⟨369500000, 348285000, 507328902⟩
def v739 : Vertex := ⟨370000000, 348356000, 507723783⟩
def v740 : Vertex := ⟨370500000, 348425500, 508117403⟩
def v741 : Vertex := ⟨371000000, 348493000, 508509396⟩
def v742 : Vertex := ⟨371500000, 348559000, 508900124⟩
def v743 : Vertex := ⟨372000000, 348623500, 509289587⟩
def v744 : Vertex := ⟨372500000, 348686000, 509677417⟩
def v745 : Vertex := ⟨373000000, 348747000, 510063978⟩
def v746 : Vertex := ⟨373500000, 348806000, 510448902⟩
def v747 : Vertex := ⟨374000000, 348863500, 510832553⟩
def v748 : Vertex := ⟨374500000, 348919000, 511214564⟩
def v749 : Vertex := ⟨375000000, 348973000, 511595299⟩
def v750 : Vertex := ⟨375500000, 349025500, 511974755⟩
def v751 : Vertex := ⟨376000000, 349076000, 512352566⟩
def v752 : Vertex := ⟨376500000, 349125000, 512729095⟩
def v753 : Vertex := ⟨377000000, 349172000, 513103973⟩
def v754 : Vertex := ⟨377500000, 349217000, 513477200⟩
def v755 : Vertex := ⟨378000000, 349260500, 513849139⟩
def v756 : Vertex := ⟨378500000, 349302000, 514219422⟩
def v757 : Vertex := ⟨379000000, 349342000, 514588414⟩
def v758 : Vertex := ⟨379500000, 349380000, 514955745⟩
def v759 : Vertex := ⟨380000000, 349416500, 515321782⟩
def v760 : Vertex := ⟨380500000, 349451000, 515686155⟩
def v761 : Vertex := ⟨381000000, 349483500, 516048861⟩
def v762 : Vertex := ⟨381500000, 349514500, 516410266⟩
def v763 : Vertex := ⟨382000000, 349543500, 516770001⟩
def v764 : Vertex := ⟨382500000, 349571000, 517128431⟩
def v765 : Vertex := ⟨383000000, 349596500, 517485187⟩
def v766 : Vertex := ⟨383500000, 349620000, 517840264⟩
def v767 : Vertex := ⟨384000000, 349641500, 518193662⟩
def v768 : Vertex := ⟨384500000, 349661500, 518545748⟩
def v769 : Vertex := ⟨385000000, 349679500, 518896150⟩
def v770 : Vertex := ⟨385500000, 349695500, 519244865⟩
def v771 : Vertex := ⟨386000000, 349710000, 519592263⟩
def v772 : Vertex := ⟨386500000, 349722500, 519937969⟩
def v773 : Vertex := ⟨387000000, 349733000, 520281983⟩
def v774 : Vertex := ⟨387500000, 349741500, 520624300⟩
def v775 : Vertex := ⟨388000000, 349748000, 520964920⟩
def v776 : Vertex := ⟨388500000, 349753000, 521304211⟩
def v777 : Vertex := ⟨389000000, 349756000, 521641800⟩
def v778 : Vertex := ⟨389500000, 349757000, 521977684⟩
def v779 : Vertex := ⟨390000000, 349756000, 522311860⟩
def v780 : Vertex := ⟨390500000, 349753000, 522644327⟩
def v781 : Vertex := ⟨391000000, 349748000, 522975081⟩
def v782 : Vertex := ⟨391500000, 349741000, 523304120⟩
def v783 : Vertex := ⟨392000000, 349732500, 523631817⟩
def v784 : Vertex := ⟨392500000, 349722000, 523957794⟩
def v785 : Vertex := ⟨393000000, 349709500, 524282049⟩
def v786 : Vertex := ⟨393500000, 349695000, 524604579⟩
def v787 : Vertex := ⟨394000000, 349678500, 524925383⟩
def v788 : Vertex := ⟨394500000, 349660000, 525244457⟩
def v789 : Vertex := ⟨395000000, 349639500, 525561799⟩
def v790 : Vertex := ⟨395500000, 349617000, 525877406⟩
def v791 : Vertex := ⟨396000000, 349592500, 526191277⟩
def v792 : Vertex := ⟨396500000, 349566000, 526503407⟩
def v793 : Vertex := ⟨397000000, 349537500, 526813795⟩
def v794 : Vertex := ⟨397500000, 349507000, 527122438⟩
def v795 : Vertex := ⟨398000000, 349474000, 527428956⟩
def v796 : Vertex := ⟨398500000, 349439000, 527733723⟩
def v797 : Vertex := ⟨399000000, 349402000, 528036737⟩
def v798 : Vertex := ⟨399500000, 349363000, 528337995⟩
def v799 : Vertex := ⟨400000000, 349322000, 528637493⟩
def v800 : Vertex := ⟨400500000, 349279000, 528935231⟩
def v801 : Vertex := ⟨401000000, 349233500, 529230825⟩
def v802 : Vertex := ⟨401500000, 349186000, 529524652⟩
def v803 : Vertex := ⟨402000000, 349136500, 529816709⟩
def v804 : Vertex := ⟨402500000, 349085000, 530106993⟩
def v805 : Vertex := ⟨403000000, 349031000, 530395122⟩
def v806 : Vertex := ⟨403500000, 348975000, 530681472⟩
def v807 : Vertex := ⟨404000000, 348917000, 530966040⟩
def v808 : Vertex := ⟨404500000, 348856500, 531248443⟩
def v809 : Vertex := ⟨405000000, 348794000, 531529058⟩
def v810 : Vertex := ⟨405500000, 348729500, 531807883⟩
def v811 : Vertex := ⟨406000000, 348662500, 532084532⟩
def v812 : Vertex := ⟨406500000, 348593500, 532359385⟩
def v813 : Vertex := ⟨407000000, 348522000, 532632056⟩
def v814 : Vertex := ⟨407500000, 348448500, 532902925⟩
def v815 : Vertex := ⟨408000000, 348372500, 533171604⟩
def v816 : Vertex := ⟨408500000, 348294500, 533438474⟩
def v817 : Vertex := ⟨409000000, 348214000, 533703149⟩
def v818 : Vertex := ⟨409500000, 348131500, 533966008⟩
def v819 : Vertex := ⟨410000000, 348046500, 534226665⟩
def v820 : Vertex := ⟨410500000, 347959500, 534485499⟩
def v821 : Vertex := ⟨411000000, 347870000, 534742124⟩
def v822 : Vertex := ⟨411500000, 347778000, 534996536⟩
def v823 : Vertex := ⟨412000000, 347684000, 535249115⟩
def v824 : Vertex := ⟨412500000, 347587500, 535499474⟩
def v825 : Vertex := ⟨413000000, 347488500, 535747609⟩
def v826 : Vertex := ⟨413500000, 347387500, 535993901⟩
def v827 : Vertex := ⟨414000000, 347284000, 536237962⟩
def v828 : Vertex := ⟨414500000, 347178000, 536479787⟩
def v829 : Vertex := ⟨415000000, 347069500, 536719372⟩
def v830 : Vertex := ⟨415500000, 346959000, 536957101⟩
def v831 : Vertex := ⟨416000000, 346846000, 537192583⟩
def v832 : Vertex := ⟨416500000, 346730500, 537425814⟩
def v833 : Vertex := ⟨417000000, 346612500, 537656791⟩
def v834 : Vertex := ⟨417500000, 346492000, 537885508⟩
def v835 : Vertex := ⟨418000000, 346369000, 538111962⟩
def v836 : Vertex := ⟨418500000, 346243500, 538336149⟩
def v837 : Vertex := ⟨419000000, 346115500, 538558064⟩
def v838 : Vertex := ⟨419500000, 345985000, 538777704⟩
def v839 : Vertex := ⟨420000000, 345852000, 538995064⟩
def v840 : Vertex := ⟨420500000, 345716500, 539210141⟩
def v841 : Vertex := ⟨421000000, 345578500, 539422929⟩
def v842 : Vertex := ⟨421500000, 345437500, 539633035⟩
def v843 : Vertex := ⟨422000000, 345294000, 539840843⟩
def v844 : Vertex := ⟨422500000, 345148000, 540046349⟩
def v845 : Vertex := ⟨423000000, 344999500, 540249550⟩
def v846 : Vertex := ⟨423500000, 344848500, 540450441⟩
def v847 : Vertex := ⟨424000000, 344694500, 540648625⟩
def v848 : Vertex := ⟨424500000, 344538000, 540844489⟩
def v849 : Vertex := ⟨425000000, 344378500, 541037637⟩
def v850 : Vertex := ⟨425500000, 344216500, 541228455⟩
def v851 : Vertex := ⟨426000000, 344052000, 541416940⟩
def v852 : Vertex := ⟨426500000, 343884500, 541602694⟩
def v853 : Vertex := ⟨427000000, 343714500, 541786104⟩
def v854 : Vertex := ⟨427500000, 343541500, 541966772⟩
def v855 : Vertex := ⟨428000000, 343365500, 542144692⟩
def v856 : Vertex := ⟨428500000, 343187000, 542320255⟩
def v857 : Vertex := ⟨429000000, 343005500, 542493058⟩
def v858 : Vertex := ⟨429500000, 342821000, 542663098⟩
def v859 : Vertex := ⟨430000000, 342634000, 542830765⟩
def v860 : Vertex := ⟨430500000, 342444000, 542995657⟩
def v861 : Vertex := ⟨431000000, 342251000, 543157768⟩
def v862 : Vertex := ⟨431500000, 342055000, 543317094⟩
def v863 : Vertex := ⟨432000000, 341856000, 543473627⟩
def v864 : Vertex := ⟨432500000, 341654000, 543627363⟩
def v865 : Vertex := ⟨433000000, 341449000, 543778294⟩
def v866 : Vertex := ⟨433500000, 341241000, 543926416⟩
def v867 : Vertex := ⟨434000000, 341030000, 544071723⟩
def v868 : Vertex := ⟨434500000, 340816000, 544214207⟩
def v869 : Vertex := ⟨435000000, 340599000, 544353864⟩
def v870 : Vertex := ⟨435500000, 340379000, 544490687⟩
def v871 : Vertex := ⟨436000000, 340156000, 544624670⟩
def v872 : Vertex := ⟨436500000, 339929500, 544755407⟩
def v873 : Vertex := ⟨437000000, 339700000, 544883290⟩
def v874 : Vertex := ⟨437500000, 339467000, 545007912⟩
def v875 : Vertex := ⟨438000000, 339231000, 545129668⟩
def v876 : Vertex := ⟨438500000, 338992000, 545248552⟩
def v877 : Vertex := ⟨439000000, 338749500, 545364154⟩
def v878 : Vertex := ⟨439500000, 338503500, 545476467⟩
def v879 : Vertex := ⟨440000000, 338254500, 545585886⟩
def v880 : Vertex := ⟨440500000, 338002000, 545692002⟩
def v881 : Vertex := ⟨441000000, 337746000, 545794807⟩
def v882 : Vertex := ⟨441500000, 337486500, 545894293⟩
def v883 : Vertex := ⟨442000000, 337223500, 545990452⟩
def v884 : Vertex := ⟨442500000, 336957000, 546083276⟩
def v885 : Vertex := ⟨443000000, 336687000, 546172758⟩
def v886 : Vertex := ⟨443500000, 336413500, 546258889⟩
def v887 : Vertex := ⟨444000000, 336136500, 546341662⟩
def v888 : Vertex := ⟨444500000, 335856000, 546421068⟩
def v889 : Vertex := ⟨445000000, 335572000, 546497099⟩
def v890 : Vertex := ⟨445500000, 335284000, 546569340⟩
def v891 : Vertex := ⟨446000000, 334992500, 546638189⟩
def v892 : Vertex := ⟨446500000, 334697000, 546703229⟩
def v893 : Vertex := ⟨447000000, 334398000, 546764859⟩
def v894 : Vertex := ⟨447500000, 334095000, 546822663⟩
def v895 : Vertex := ⟨448000000, 333788500, 546877039⟩
def v896 : Vertex := ⟨448500000, 333478000, 546927569⟩
def v897 : Vertex := ⟨449000000, 333163500, 546974243⟩
def v898 : Vertex := ⟨449500000, 332845000, 547017051⟩
def v899 : Vertex := ⟨450000000, 332522500, 547055984⟩
def v900 : Vertex := ⟨450500000, 332196000, 547091030⟩
def v901 : Vertex := ⟨451000000, 331865500, 547122181⟩
def v902 : Vertex := ⟨451500000, 331530500, 547149012⟩
def v903 : Vertex := ⟨452000000, 331191500, 547171925⟩
def v904 : Vertex := ⟨452500000, 330848000, 547190496⟩
def v905 : Vertex := ⟨453000000, 330500500, 547205128⟩
def v906 : Vertex := ⟨453500000, 330148500, 547215395⟩
def v907 : Vertex := ⟨454000000, 329792000, 547221286⟩
def v908 : Vertex := ⟨454500000, 329431000, 547222787⟩
def v909 : Vertex := ⟨455000000, 329065500, 547219887⟩
def v910 : Vertex := ⟨455500000, 328695500, 547212573⟩
def v911 : Vertex := ⟨456000000, 328321000, 547200833⟩
def v912 : Vertex := ⟨456500000, 327942000, 547184654⟩
def v913 : Vertex := ⟨457000000, 327558000, 547163606⟩
def v914 : Vertex := ⟨457500000, 327169000, 547137674⟩
def v915 : Vertex := ⟨458000000, 326775500, 547107263⟩
def v916 : Vertex := ⟨458500000, 326377000, 547071941⟩
def v917 : Vertex := ⟨459000000, 325973500, 547031692⟩
def v918 : Vertex := ⟨459500000, 325565000, 546986503⟩
def v919 : Vertex := ⟨460000000, 325151000, 546935937⟩
def v920 : Vertex := ⟨460500000, 324732000, 546880400⟩
def v921 : Vertex := ⟨461000000, 324307500, 546819453⟩
def v922 : Vertex := ⟨461500000, 323878000, 546753503⟩
def v923 : Vertex := ⟨462000000, 323443000, 546682112⟩
def v924 : Vertex := ⟨462500000, 323002500, 546605262⟩
def v925 : Vertex := ⟨463000000, 322556000, 546522511⟩
def v926 : Vertex := ⟨463500000, 322104000, 546434266⟩
def v927 : Vertex := ⟨464000000, 321646000, 546340084⟩
def v928 : Vertex := ⟨464500000, 321182500, 546240370⟩
def v929 : Vertex := ⟨465000000, 320713000, 546134681⟩
def v930 : Vertex := ⟨465500000, 320237000, 546022570⟩
def v931 : Vertex := ⟨466000000, 319755000, 545904442⟩
def v932 : Vertex := ⟨466500000, 319266500, 545779849⟩
def v933 : Vertex := ⟨467000000, 318771500, 545648770⟩
def v934 : Vertex := ⟨467500000, 318270000, 545511182⟩
def v935 : Vertex := ⟨468000000, 317762000, 545367061⟩
def v936 : Vertex := ⟨468500000, 317247000, 545215956⟩
def v937 : Vertex := ⟨469000000, 316725000, 545057840⟩
def v938 : Vertex := ⟨469500000, 316196000, 544892690⟩
def v939 : Vertex := ⟨470000000, 315659500, 544720047⟩
def v940 : Vertex := ⟨470500000, 315116000, 544540316⟩
def v941 : Vertex := ⟨471000000, 314564500, 544352605⟩
def v942 : Vertex := ⟨471500000, 314005500, 544157317⟩
def v943 : Vertex := ⟨472000000, 313438500, 543953990⟩
def v944 : Vertex := ⟨472500000, 312863500, 543742593⟩
def v945 : Vertex := ⟨473000000, 312280000, 543522658⟩
def v946 : Vertex := ⟨473500000, 311688000, 543294152⟩
def v947 : Vertex := ⟨474000000, 311087500, 543057041⟩
def v948 : Vertex := ⟨474500000, 310478000, 542810852⟩
def v949 : Vertex := ⟨475000000, 309859500, 542555550⟩
def v950 : Vertex := ⟨475500000, 309231500, 542290656⟩
def v951 : Vertex := ⟨476000000, 308594000, 542016132⟩
def v952 : Vertex := ⟨476500000, 307946500, 541731496⟩
def v953 : Vertex := ⟨477000000, 307288500, 541436264⟩
def v954 : Vertex := ⟨477500000, 306620000, 541130390⟩
def v955 : Vertex := ⟨478000000, 305940500, 540813385⟩
def v956 : Vertex := ⟨478500000, 305250000, 540485198⟩
def v957 : Vertex := ⟨479000000, 304548000, 540145335⟩
def v958 : Vertex := ⟨479500000, 303834000, 539793299⟩
def v959 : Vertex := ⟨480000000, 303107500, 539428586⟩
def v960 : Vertex := ⟨480500000, 302368000, 539050691⟩
def v961 : Vertex := ⟨481000000, 301615500, 538659550⟩
def v962 : Vertex := ⟨481500000, 300849000, 538254202⟩
def v963 : Vertex := ⟨482000000, 300068000, 537834130⟩
def v964 : Vertex := ⟨482500000, 299272500, 537399258⟩
def v965 : Vertex := ⟨483000000, 298461000, 536948159⟩
def v966 : Vertex := ⟨483500000, 297633500, 536480749⟩
def v967 : Vertex := ⟨484000000, 296789000, 535996037⟩
def v968 : Vertex := ⟨484500000, 295926500, 535493023⟩
def v969 : Vertex := ⟨485000000, 295045000, 534970700⟩
def v970 : Vertex := ⟨485500000, 294144000, 534428502⟩
def v971 : Vertex := ⟨486000000, 293222000, 533864949⟩
def v972 : Vertex := ⟨486500000, 292278000, 533279002⟩
def v973 : Vertex := ⟨487000000, 291311000, 532669610⟩
def v974 : Vertex := ⟨487500000, 290319000, 532034796⟩
def v975 : Vertex := ⟨488000000, 289301000, 531373480⟩
def v976 : Vertex := ⟨488500000, 288254500, 530683188⟩
def v977 : Vertex := ⟨489000000, 287178000, 529962342⟩
def v978 : Vertex := ⟨489500000, 286068500, 529207956⟩
def v979 : Vertex := ⟨490000000, 284924000, 528417940⟩
def v980 : Vertex := ⟨490500000, 283741000, 527588780⟩
def v981 : Vertex := ⟨491000000, 282516000, 526716918⟩
def v982 : Vertex := ⟨491500000, 281244500, 525797816⟩
def v983 : Vertex := ⟨492000000, 279921500, 524826405⟩
def v984 : Vertex := ⟨492500000, 278541000, 523796606⟩
def v985 : Vertex := ⟨493000000, 277095500, 522700835⟩
def v986 : Vertex := ⟨493500000, 275575500, 521529499⟩
def v987 : Vertex := ⟨494000000, 273969000, 520270479⟩
def v988 : Vertex := ⟨494500000, 272260500, 518908117⟩
def v989 : Vertex := ⟨495000000, 270428500, 517420733⟩
def v990 : Vertex := ⟨495500000, 268443500, 515778545⟩
def v991 : Vertex := ⟨496000000, 266262000, 513937646⟩
def v992 : Vertex := ⟨496500000, 263813500, 511826929⟩
def v993 : Vertex := ⟨497000000, 260973500, 509320782⟩
def v994 : Vertex := ⟨497500000, 257482000, 506156685⟩
def v995 : Vertex := ⟨498000000, 252594000, 501581124⟩
def v996 : Vertex := ⟨498500000, 242594000, 491798960⟩
def nodes : List Vertex := [
  v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
  v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39,
  v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59,
  v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79,
  v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99,
  v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119,
  v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139,
  v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159,
  v160, v161, v162, v163, v164, v165, v166, v167, v168, v169, v170, v171, v172, v173, v174, v175, v176, v177, v178, v179,
  v180, v181, v182, v183, v184, v185, v186, v187, v188, v189, v190, v191, v192, v193, v194, v195, v196, v197, v198, v199,
  v200, v201, v202, v203, v204, v205, v206, v207, v208, v209, v210, v211, v212, v213, v214, v215, v216, v217, v218, v219,
  v220, v221, v222, v223, v224, v225, v226, v227, v228, v229, v230, v231, v232, v233, v234, v235, v236, v237, v238, v239,
  v240, v241, v242, v243, v244, v245, v246, v247, v248, v249, v250, v251, v252, v253, v254, v255, v256, v257, v258, v259,
  v260, v261, v262, v263, v264, v265, v266, v267, v268, v269, v270, v271, v272, v273, v274, v275, v276, v277, v278, v279,
  v280, v281, v282, v283, v284, v285, v286, v287, v288, v289, v290, v291, v292, v293, v294, v295, v296, v297, v298, v299,
  v300, v301, v302, v303, v304, v305, v306, v307, v308, v309, v310, v311, v312, v313, v314, v315, v316, v317, v318, v319,
  v320, v321, v322, v323, v324, v325, v326, v327, v328, v329, v330, v331, v332, v333, v334, v335, v336, v337, v338, v339,
  v340, v341, v342, v343, v344, v345, v346, v347, v348, v349, v350, v351, v352, v353, v354, v355, v356, v357, v358, v359,
  v360, v361, v362, v363, v364, v365, v366, v367, v368, v369, v370, v371, v372, v373, v374, v375, v376, v377, v378, v379,
  v380, v381, v382, v383, v384, v385, v386, v387, v388, v389, v390, v391, v392, v393, v394, v395, v396, v397, v398, v399,
  v400, v401, v402, v403, v404, v405, v406, v407, v408, v409, v410, v411, v412, v413, v414, v415, v416, v417, v418, v419,
  v420, v421, v422, v423, v424, v425, v426, v427, v428, v429, v430, v431, v432, v433, v434, v435, v436, v437, v438, v439,
  v440, v441, v442, v443, v444, v445, v446, v447, v448, v449, v450, v451, v452, v453, v454, v455, v456, v457, v458, v459,
  v460, v461, v462, v463, v464, v465, v466, v467, v468, v469, v470, v471, v472, v473, v474, v475, v476, v477, v478, v479,
  v480, v481, v482, v483, v484, v485, v486, v487, v488, v489, v490, v491, v492, v493, v494, v495, v496, v497, v498, v499,
  v500, v501, v502, v503, v504, v505, v506, v507, v508, v509, v510, v511, v512, v513, v514, v515, v516, v517, v518, v519,
  v520, v521, v522, v523, v524, v525, v526, v527, v528, v529, v530, v531, v532, v533, v534, v535, v536, v537, v538, v539,
  v540, v541, v542, v543, v544, v545, v546, v547, v548, v549, v550, v551, v552, v553, v554, v555, v556, v557, v558, v559,
  v560, v561, v562, v563, v564, v565, v566, v567, v568, v569, v570, v571, v572, v573, v574, v575, v576, v577, v578, v579,
  v580, v581, v582, v583, v584, v585, v586, v587, v588, v589, v590, v591, v592, v593, v594, v595, v596, v597, v598, v599,
  v600, v601, v602, v603, v604, v605, v606, v607, v608, v609, v610, v611, v612, v613, v614, v615, v616, v617, v618, v619,
  v620, v621, v622, v623, v624, v625, v626, v627, v628, v629, v630, v631, v632, v633, v634, v635, v636, v637, v638, v639,
  v640, v641, v642, v643, v644, v645, v646, v647, v648, v649, v650, v651, v652, v653, v654, v655, v656, v657, v658, v659,
  v660, v661, v662, v663, v664, v665, v666, v667, v668, v669, v670, v671, v672, v673, v674, v675, v676, v677, v678, v679,
  v680, v681, v682, v683, v684, v685, v686, v687, v688, v689, v690, v691, v692, v693, v694, v695, v696, v697, v698, v699,
  v700, v701, v702, v703, v704, v705, v706, v707, v708, v709, v710, v711, v712, v713, v714, v715, v716, v717, v718, v719,
  v720, v721, v722, v723, v724, v725, v726, v727, v728, v729, v730, v731, v732, v733, v734, v735, v736, v737, v738, v739,
  v740, v741, v742, v743, v744, v745, v746, v747, v748, v749, v750, v751, v752, v753, v754, v755, v756, v757, v758, v759,
  v760, v761, v762, v763, v764, v765, v766, v767, v768, v769, v770, v771, v772, v773, v774, v775, v776, v777, v778, v779,
  v780, v781, v782, v783, v784, v785, v786, v787, v788, v789, v790, v791, v792, v793, v794, v795, v796, v797, v798, v799,
  v800, v801, v802, v803, v804, v805, v806, v807, v808, v809, v810, v811, v812, v813, v814, v815, v816, v817, v818, v819,
  v820, v821, v822, v823, v824, v825, v826, v827, v828, v829, v830, v831, v832, v833, v834, v835, v836, v837, v838, v839,
  v840, v841, v842, v843, v844, v845, v846, v847, v848, v849, v850, v851, v852, v853, v854, v855, v856, v857, v858, v859,
  v860, v861, v862, v863, v864, v865, v866, v867, v868, v869, v870, v871, v872, v873, v874, v875, v876, v877, v878, v879,
  v880, v881, v882, v883, v884, v885, v886, v887, v888, v889, v890, v891, v892, v893, v894, v895, v896, v897, v898, v899,
  v900, v901, v902, v903, v904, v905, v906, v907, v908, v909, v910, v911, v912, v913, v914, v915, v916, v917, v918, v919,
  v920, v921, v922, v923, v924, v925, v926, v927, v928, v929, v930, v931, v932, v933, v934, v935, v936, v937, v938, v939,
  v940, v941, v942, v943, v944, v945, v946, v947, v948, v949, v950, v951, v952, v953, v954, v955, v956, v957, v958, v959,
  v960, v961, v962, v963, v964, v965, v966, v967, v968, v969, v970, v971, v972, v973, v974, v975, v976, v977, v978, v979,
  v980, v981, v982, v983, v984, v985, v986, v987, v988, v989, v990, v991, v992, v993, v994, v995, v996
]

theorem nodes_checked : chain nodes = true := by decide +kernel
theorem endpoints_checked : v0.x = 500000 ∧ v0.u = 750000 ∧ closes v995 v996 = true := by decide +kernel

noncomputable def blend (a b t : ℝ) : ℝ := (1-t)*a+t*b

private theorem blend_nonneg {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc 0 1) : 0 ≤ blend a b t := by
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)

private theorem blend_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc 0 1) : 0 < blend a b t := by
  by_cases h : t = 1
  · simp [blend, h, hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) ha)
      (mul_nonneg ht.1 hb.le)

/-- A chord of lower bounds on the geometric mean remains a lower bound. -/
private theorem root_chord {x u y v l r t : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hl : l^2 ≤ 2*x*u) (hr : r^2 ≤ 2*y*v) (ht : t ∈ Set.Icc 0 1) :
    blend l r t ≤ Real.sqrt (2*blend x y t*blend u v t) := by
  have h := mul_le_mul hl hr (sq_nonneg _) (by positivity)
  have hcross : l*r ≤ x*v+y*u := by
    have hsq : (l*r)^2 ≤ (x*v+y*u)^2 := by nlinarith only [h, sq_nonneg (x*v-y*u)]
    have hn : 0 ≤ x*v+y*u := by positivity
    exact le_of_abs_le (by nlinarith [sq_abs (l*r), abs_nonneg (l*r)])
  apply Real.le_sqrt_of_sq_le
  unfold blend
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left hr (sq_nonneg t),
    mul_le_mul_of_nonneg_left hcross (mul_nonneg ht0 ht1)]

private def P (s dx du x u z : ℝ) : ℝ :=
  (s-x)*(6*du*(2*u-x)-12*dx*u) + dx*u*(9*x+2*u+6*z)

private theorem cast_poly (s dx du x u z : ℤ) :
    (poly s dx du x u z : ℝ) = P s dx du x u z := by
  simp [poly, P]

private theorem poly_chord_pos (s dx du x u z y v w t : ℝ)
    (ht : t ∈ Set.Icc 0 1) (h0 : 0 < P s dx du x u z)
    (h1 : 0 < P s dx du y v w)
    (hm : P s dx du x u z + P s dx du y v w <
      P (2*s) dx du (x+y) (u+v) (z+w)) :
    0 < P s dx du (blend x y t) (blend u v t) (blend z w t) := by
  have id : P s dx du (blend x y t) (blend u v t) (blend z w t) =
      (1-t)^2 * P s dx du x u z + t^2 * P s dx du y v w +
      t*(1-t)*(P (2*s) dx du (x+y) (u+v) (z+w)-P s dx du x u z-P s dx du y v w) := by
    unfold P blend
    ring
  rw [id]
  rcases eq_or_lt_of_le ht.2 with h | h
  · simp [h, h1]
  · have ht0 := ht.1
    have ht1 := sub_pos.mpr h
    have hmid : 0 < P (2*s) dx du (x+y) (u+v) (z+w)-P s dx du x u z-P s dx du y v w := by
      linarith
    positivity

end PC25

namespace PC25

private theorem good_real {a : Vertex} (h : good a = true) :
    0 < (a.x : ℝ) ∧ (a.x : ℝ) < S ∧ 0 < (a.u : ℝ) ∧
    0 ≤ (a.root : ℝ) ∧ (a.root : ℝ)^2 ≤ 2*a.x*(a.u : ℝ) := by
  simp only [good, decide_eq_true_eq] at h
  exact_mod_cast h

/-- A checked edge points strictly inwards along its entire affine upper boundary.
    Here x and u are in units of the integer grid. -/
def Inward (a b : Vertex) : Prop := ∀ t ∈ Set.Icc (0 : ℝ) 1,
  let x := blend a.x b.x t
  let u := blend a.u b.u t
  let slope := ((b.u : ℝ)-a.u)/((b.x : ℝ)-a.x)
  0 < u ∧ x < S ∧
    u*(2-(3*x/2+u/3+Real.sqrt (2*x*u))/((S : ℝ)-x)) < slope*(2*u-x)

theorem segment_inward {a b : Vertex} (h : segment a b = true) : Inward a b := by
  change (good a && good b && decide _) = true at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨ga,gb⟩,dx,_,hl,hr,hm⟩ := h
  obtain ⟨ax,axs,au,_,ar⟩ := good_real ga
  obtain ⟨bx,bxs,bu,_,br⟩ := good_real gb
  intro t ht
  let x := blend a.x b.x t
  let u := blend a.u b.u t
  let z := blend a.root b.root t
  let d : ℝ := (b.x:ℝ)-a.x
  let e : ℝ := (b.u:ℝ)-a.u
  have hd : 0 < d := by dsimp [d]; exact_mod_cast dx
  have hu : 0 < u := blend_pos au bu ht
  have hx : x < S := by
    have hh := blend_pos (sub_pos.mpr axs) (sub_pos.mpr bxs) ht
    dsimp [x, blend] at *
    linarith only [hh]
  have hpoly : 0 < P S d e x u z := by
    apply poly_chord_pos _ _ _ _ _ _ _ _ _ _ ht
    all_goals dsimp [P, d, e]; dsimp [poly] at hl hr hm
    · exact_mod_cast hl
    · exact_mod_cast hr
    · exact_mod_cast hm
  have hz : z ≤ Real.sqrt (2*x*u) := root_chord ax.le au.le bx.le bu.le ar br ht
  refine ⟨hu,hx,?_⟩
  change u*(2-(3*x/2+u/3+Real.sqrt (2*x*u))/((S : ℝ)-x)) < (e/d)*(2*u-x)
  have h1 : 0 < P S d e x u (Real.sqrt (2*x*u)) := by
    unfold P at hpoly ⊢
    nlinarith only [hpoly, mul_le_mul_of_nonneg_left hz (mul_nonneg hd.le hu.le)]
  unfold P at h1
  generalize Real.sqrt (2*x*u) = k at h1 ⊢
  field_simp [hd, sub_pos.mpr hx]
  linarith only [h1]

theorem chain_inward : ∀ l : List Vertex, chain l = true → List.IsChain Inward l
  | [], _ => .nil
  | [_], _ => .singleton _
  | a::b::l, h => by
    change (segment a b && chain (b::l)) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact List.isChain_cons_cons.mpr ⟨segment_inward h1, chain_inward (b::l) h2⟩

theorem polygon_inward : List.IsChain Inward nodes := chain_inward _ nodes_checked

end PC25

namespace PC25

open Set Filter
open scoped Topology

/-- First contact with a finite family of walls along a continuous path. -/
theorem first_contact {ι : Type*} [Finite ι] {R : ℝ} (hR : 0 ≤ R) (wall : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (wall i) (Icc 0 R)) (h0 : ∀ i, wall i 0 < 0)
    (hbad : ∃ i, 0 ≤ wall i R) :
    ∃ s ∈ Ioc 0 R, (∀ r ∈ Ico 0 s, ∀ i, wall i r < 0) ∧
      (∀ i, wall i s ≤ 0) ∧ ∃ i, wall i s = 0 := by
  let bad : Set ℝ := ⋃ i, {r ∈ Icc 0 R | 0 ≤ wall i r}
  have hcl : IsClosed bad := isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.isClosed_le continuousOn_const (hc i)
  have sub : bad ⊆ Icc 0 R := by
    intro r h
    obtain ⟨i,hr⟩ := mem_iUnion.mp h
    exact hr.1
  obtain ⟨i,hi⟩ := hbad
  have hRbad : R ∈ bad := mem_iUnion.mpr ⟨i,⟨⟨hR,le_rfl⟩,hi⟩⟩
  obtain ⟨s,hs⟩ := (isCompact_Icc.of_isClosed_subset hcl sub).exists_isLeast ⟨R,hRbad⟩
  obtain ⟨j,hsj⟩ := mem_iUnion.mp hs.1
  have hs0 : 0 < s := lt_of_le_of_ne (sub hs.1).1 (by
    rintro rfl
    exact (not_le_of_gt (h0 j)) hsj.2)
  have hsR := (sub hs.1).2
  have hpre : ∀ r ∈ Ico 0 s, ∀ i, wall i r < 0 := by
    intro r hr i
    by_contra! h
    exact (not_le_of_gt hr.2) (hs.2 (mem_iUnion.mpr ⟨i,⟨⟨hr.1, hr.2.le.trans hsR⟩,h⟩⟩))
  have hle : ∀ i, wall i s ≤ 0 := by
    intro i
    have hclos : closure (Ico 0 s) = Icc 0 s := closure_Ico hs0.ne
    apply le_on_closure (s := Ico 0 s) (g := fun _ => (0:ℝ)) (fun r hr => (hpre r hr i).le)
    · rw [hclos]
      exact (hc i).mono (Icc_subset_Icc_right hsR)
    · exact continuousOn_const
    · rw [hclos]
      exact ⟨hs0.le,le_rfl⟩
  exact ⟨s,⟨hs0,hsR⟩,hpre,hle,j,le_antisymm (hle j) hsj.2⟩

theorem deriv_at_first_contact {s d : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (hd : HasDerivAt f d s)
    (hbefore : ∀ r ∈ Ico 0 s, f r ≤ f s) : 0 ≤ d := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)] with r hr h0
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hbefore r ⟨le_of_lt h0,hr⟩))
    (sub_nonpos.mpr (le_of_lt hr))

end PC25

namespace PC25

def stepX (a b : Vertex) : ℤ := b.x-a.x
def stepU (a b : Vertex) : ℤ := b.u-a.u

def bends : List Vertex → Bool
  | a::b::c::rs =>
    decide (stepU b c*stepX a b < stepU a b*stepX b c ∧
            0 < b.u*stepX b c-stepU b c*b.x) && bends (b::c::rs)
  | _ => true

theorem bends_checked : bends nodes = true := by decide +kernel
theorem node_count : nodes.length = 997 := by decide +kernel

private theorem edge_at (l : List Vertex) (h : chain l = true) (i : ℕ)
    (hi : i+1 < l.length) :
    segment (l.getD i v0) (l.getD (i+1) v0) = true := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩ <;> simp_all [chain, List.getD]
  | succ i ih =>
    rcases l with _ | ⟨a, _ | ⟨b,l⟩⟩
    · simp at hi
    · simp at hi
    · change (segment a b && chain (b::l)) = true at h
      simpa only [List.getD_cons_succ] using ih (b::l) (Bool.and_eq_true_iff.mp h).2 (by simpa using hi)

private theorem bend_at (l : List Vertex) (h : bends l = true) (i : ℕ)
    (hi : i+2 < l.length) :
    let a := l.getD i v0
    let b := l.getD (i+1) v0
    let c := l.getD (i+2) v0
    stepU b c*stepX a b < stepU a b*stepX b c ∧
            0 < b.u*stepX b c-stepU b c*b.x := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;> simp_all [bends, List.getD]
  | succ i ih =>
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · change (_ && bends (b::c::l)) = true at h
      simpa only [List.getD_cons_succ] using ih (b::c::l) (Bool.and_eq_true_iff.mp h).2 (by simpa using hi)

def pt (i : ℕ) : Vertex := nodes.getD i v0
noncomputable def X (i : ℕ) : ℝ := (pt i).x
noncomputable def U (i : ℕ) : ℝ := (pt i).u
noncomputable def slopeE (i : ℕ) : ℝ := (U (i+1)-U i)/(X (i+1)-X i)
noncomputable def line (i : ℕ) (x : ℝ) : ℝ := U i + slopeE i*(x-X i)

theorem valid_edge (i : ℕ) (hi : i < 996) : segment (pt i) (pt (i+1)) = true :=
  edge_at nodes nodes_checked i (by rw [node_count]; omega)

theorem x_incr (i : ℕ) (hi : i < 996) : X i < X (i+1) := by
  have h := valid_edge i hi
  change (good _ && good _ && decide _) = true at h
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
  unfold X
  exact_mod_cast (sub_pos.mp h.2.1)

theorem slopes_decrease (i : ℕ) (hi : i+1 < 996) : slopeE (i+1) < slopeE i := by
  have hh := (bend_at nodes bends_checked i (by rw [node_count]; omega)).1
  apply (div_lt_div_iff₀ (sub_pos.mpr (x_incr _ hi)) (sub_pos.mpr (x_incr _ (by omega)))).2
  dsimp [stepX,stepU] at hh
  unfold X U pt
  exact_mod_cast hh

theorem intercept_pos (i : ℕ) (hi : i+1 < 996) : 0 < line (i+1) 0 := by
  have hh := (bend_at nodes bends_checked i (by rw [node_count]; omega)).2
  change 0 < ((pt _).u*stepX (pt (i+1)) (pt (i+2)) -
                 stepU (pt (i+1)) (pt (i+2))*(pt (i+1)).x : ℤ) at hh
  have hm : 0 < U (i+1)*(X (i+2)-X (i+1))-(U (i+2)-U (i+1))*X (i+1) := by
    unfold U X
    dsimp [stepX,stepU] at hh
    exact_mod_cast hh
  have hd := sub_pos.mpr (x_incr _ hi)
  unfold line slopeE
  field_simp [hd]
  linarith only [hm]

end PC25

namespace PC25

theorem line_from_right (i : ℕ) (hi : i < 996) (x : ℝ) :
    line i x = U (i+1) + slopeE i*(x-X (i+1)) := by
  have hd := (sub_pos.mpr (x_incr _ hi)).ne'
  unfold line slopeE
  field_simp [hd]
  <;> ring

theorem active_domain (i : ℕ) (hpos : 0 < i) (hi : i < 996) (x : ℝ)
    (hcap : x ≤ X 996) (hmin : ∀ j < 996, line i x ≤ line j x) :
    x ∈ Set.Icc (X i) (X (i+1)) := by
  constructor
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hm := hmin j (by omega)
    rw [line_from_right j (by omega)] at hm
    unfold line at hm
    by_contra! h
    have hp := mul_pos (sub_pos.mpr (slopes_decrease j hi)) (sub_pos.mpr h)
    linarith only [hp,hm]
  · by_cases hn : i+1 < 996
    · have hm := hmin (i+1) hn
      rw [line_from_right i hi] at hm
      unfold line at hm
      by_contra! h
      have hp := mul_pos (sub_pos.mpr (slopes_decrease i hn)) (sub_pos.mpr h)
      linarith only [hp,hm]
    · simpa [show i+1 = 996 by omega] using hcap

theorem inward_at_x (i : ℕ) (hi : i < 996) {x : ℝ} (hx : x ∈ Set.Icc (X i) (X (i+1))) :
    let u := line i x
    0 < u ∧ x < S ∧
      u*(2-(3*x/2+u/3+Real.sqrt (2*x*u))/((S:ℝ)-x)) < slopeE i*(2*u-x) := by
  let dx := X (i+1)-X i
  have hd : 0 < dx := sub_pos.mpr (x_incr i hi)
  let t := (x-X i)/dx
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,(div_le_one hd).2 (sub_le_sub_right hx.2 _)⟩
  have h := segment_inward (valid_edge i hi) t ht
  have hX : blend (X i) (X (i+1)) t = x := by
    unfold blend t dx
    field_simp [show X (i+1)-X i ≠ 0 from hd.ne']
    <;> ring
  have hU : blend (U i) (U (i+1)) t = line i x := by
    unfold blend t dx line slopeE
    ring
  change 0 < blend (U i) (U (i+1)) t ∧ blend (X i) (X (i+1)) t < S ∧ _ at h
  change 0 < blend (U i) (U (i+1)) t ∧ blend (X i) (X (i+1)) t < S ∧
    (blend (U i) (U (i+1)) t)*(2-(3*(blend (X i) (X (i+1)) t)/2+
      (blend (U i) (U (i+1)) t)/3+
      Real.sqrt (2*(blend (X i) (X (i+1)) t)*(blend (U i) (U (i+1)) t)))/
        ((S:ℝ)-(blend (X i) (X (i+1)) t))) <
    slopeE i*(2*(blend (U i) (U (i+1)) t)-(blend (X i) (X (i+1)) t)) at h
  rwa [hX,hU] at h

end PC25

namespace PC25

open PhysicsCommons.PC000025 Set

theorem scale_pos : 0 < (S:ℝ) := by norm_num [S]

private theorem endpoint_constants :
    (pt 0).x = 500000 ∧ (pt 0).u = 750000 ∧
    (pt 1).x = 1000000 ∧ (pt 1).u = 1500000 ∧
    (pt 996).x = 498500000 ∧ (pt 996).u = 242594000 := by decide +kernel

theorem first_line (x : ℝ) : line 0 x = 3*x/2 := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoint_constants
  simp [line,U,X,slopeE,a,b,c,d]
  <;> ring

theorem last_x : X 996 = 498500000 := by
  unfold X
  rw [endpoint_constants.2.2.2.2.1]
  norm_num

theorem last_u : U 996 = 242594000 := by
  unfold U
  rw [endpoint_constants.2.2.2.2.2]
  norm_num

private theorem normalized_inward (i : ℕ) (hi : i < 996) (x u : ℝ)
    (hx : (S:ℝ)*x ∈ Icc (X i) (X (i+1))) (hu : (S:ℝ)*u = line i (S*x)) :
    0 < u ∧ u*(2-(3*x/2+u/3+Real.sqrt (2*x*u))/(1-x)) < slopeE i*(2*u-x) := by
  have hh := inward_at_x i hi hx
  dsimp only at hh
  rw [← hu] at hh
  have hs := scale_pos
  have hroot : Real.sqrt (2*(S*x)*(S*u)) = S*Real.sqrt (2*x*u) := by
    rw [show 2*((S:ℝ)*x)*(S*u) = (S:ℝ)^2*(2*x*u) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le]
  rw [hroot] at hh
  have hcancel : (3*((S:ℝ)*x)/2+S*u/3+S*Real.sqrt (2*x*u))/(S-S*x) =
      (3*x/2+u/3+Real.sqrt (2*x*u))/(1-x) := by
    rw [show (S:ℝ)-S*x = S*(1-x) by ring,
      show 3*((S:ℝ)*x)/2+S*u/3+S*Real.sqrt (2*x*u) = S*(3*x/2+u/3+Real.sqrt (2*x*u)) by ring,
      mul_div_mul_left _ _ hs.ne']
  rw [hcancel] at hh
  refine ⟨pos_of_mul_pos_right hh.1 hs.le,?_⟩
  apply lt_of_mul_lt_mul_left (a := (S:ℝ)) _ hs.le
  linarith only [hh.2.2]

theorem no_face_contact {φ μ : ℝ → ℝ} {E₀ s : ℝ} (state : IsIsotropicSteadyState φ μ E₀)
    (hs : 0 < s) (i : ℕ) (hi : i < 996)
    (hx : (S:ℝ)*compactness φ μ s ∈ Icc (X i) (X (i+1)))
    (hu : (S:ℝ)*radialDensity φ μ s = line i (S*compactness φ μ s))
    (hpre : ∀ r ∈ Ico 0 s, (S:ℝ)*radialDensity φ μ r ≤ line i (S*compactness φ μ r)) : False := by
  let x := compactness φ μ s
  let u := radialDensity φ μ s
  obtain ⟨hub,hflow⟩ := normalized_inward i hi x u hx hu
  have hρ : 0 < density φ μ s := pos_of_mul_pos_right hub (by dsimp [u,radialDensity] at *; positivity)
  obtain ⟨g,d,he,hprev,hg,hbound⟩ := radialDensity_support state hs hρ
  let q := fun r => (S:ℝ)*g r-line i (S*compactness φ μ r)
  let dx := (2*u-x)/s
  have hdx : HasDerivAt (compactness φ μ) dx s := compactness_hasDerivAt state hs
  have hq : HasDerivAt q ((S:ℝ)*d-slopeE i*(S*dx)) s :=
    (hg.const_mul _).sub ((((hdx.const_mul _).sub_const (X i)).const_mul (slopeE i)).const_add (U i))
  have hqs : q s = 0 := by simp [q,he,hu]
  have hnonneg := deriv_at_first_contact hs hq (by
    intro r hr
    rw [hqs]
    apply sub_nonpos.mpr
    exact (mul_le_mul_of_nonneg_left (hprev r ⟨hr.1,hr.2.le⟩) scale_pos.le).trans (hpre r hr))
  have hdiff : slopeE i*dx ≤ d := by
    apply le_of_mul_le_mul_left (a := (S:ℝ)) _ scale_pos
    linarith only [hnonneg]
  have hcontra := mul_le_mul_of_nonneg_right hdiff hs.le
  have hnormalize : dx*s = 2*u-x := div_mul_cancel₀ _ hs.ne'
  rw [mul_assoc,hnormalize,mul_comm d s] at hcontra
  exact (not_lt_of_ge (hcontra.trans hbound)) hflow

end PC25

open PhysicsCommons.PC000025 PC25 in
theorem isotropic_compactness_lt_half {φ μ : ℝ → ℝ} {E₀ : ℝ}
    (state : IsIsotropicSteadyState φ μ E₀) {r : ℝ} (hr : 0 < r) :
    compactness φ μ r < (1 / 2 : ℝ) := by
  let x := compactness φ μ
  let u := radialDensity φ μ
  let wall := fun (i : Fin 996) (t : ℝ) =>
    if i.val = 0 then (S:ℝ)*x t-X 996 else (S:ℝ)*u t-line i.val (S*x t)
  have hc : ∀ i, ContinuousOn (wall i) (Icc 0 r) := by
    intro i
    have hcx : ContinuousOn x (Icc 0 r) := (compactness_continuousOn state).mono Icc_subset_Ici_self
    have hcu : ContinuousOn u (Icc 0 r) :=
      (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul
        (state.continuous_density.mono Icc_subset_Ici_self))
    by_cases hz : i.val = 0
    · simp only [wall,hz,ite_true]
      fun_prop
    · simp only [wall,hz,ite_false,line]
      fun_prop
  have h0 : ∀ i, wall i 0 < 0 := by
    intro i
    by_cases hz : i.val = 0
    · simp only [wall,hz,ite_true]
      norm_num [x,compactness,last_x]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hp := intercept_pos j (by omega)
      simp only [wall,hz,ite_false]
      simpa [hj,x,u,compactness,radialDensity] using hp
  by_contra! h
  have hbad : ∃ i, 0 ≤ wall i r := by
    refine ⟨0,?_⟩
    change 0 ≤ (S:ℝ)*compactness φ μ r-X 996
    rw [last_x]
    norm_num [S]
    linarith only [h]
  obtain ⟨s,hs,hpre,hle,i,hit⟩ := first_contact hr.le wall hc h0 hbad
  have hcap : (S:ℝ)*x s ≤ X 996 := sub_nonpos.mp (hle (0 : Fin 996))
  have hall : ∀ j < 996, (S:ℝ)*u s ≤ line j (S*x s) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      rw [first_line]
      have hm := mul_le_mul_of_nonneg_left (local_density_le_mean state hs.1) scale_pos.le
      change (S:ℝ)*radialDensity φ μ s ≤ 3*(S*compactness φ μ s)/2
      change (S:ℝ)*radialDensity φ μ s ≤ S*(3*compactness φ μ s/2) at hm
      linarith only [hm]
    · have ht := hle (⟨j,hj⟩ : Fin 996)
      simpa [wall,hj0] using ht
  by_cases hz : i.val = 0
  · have he : (S:ℝ)*x s = X 996 := by simpa only [wall,hz,ite_true,ite_false,sub_eq_zero] using hit
    have hh := hall 995 (by decide)
    rw [he,line_from_right 995 (by decide),show 995+1=996 by rfl,sub_self,mul_zero,add_zero] at hh
    have hd := (compactness_hasDerivAt state hs.1).const_mul (S:ℝ)
    have hn := deriv_at_first_contact hs.1 hd (by
      intro t ht
      have ht' := hpre t ht (0 : Fin 996)
      change (S:ℝ)*x t ≤ S*x s
      rw [he]
      exact (sub_neg.mp ht').le)
    have hxpos : 0 ≤ (2*u s-x s)/s := nonneg_of_mul_nonneg_right hn scale_pos
    have hux : 0 ≤ 2*u s-x s := by
      simpa only [div_mul_cancel₀ _ hs.1.ne'] using mul_nonneg hxpos hs.1.le
    have hp := mul_nonneg scale_pos.le hux
    rw [last_x] at he
    rw [last_u] at hh
    linarith only [hp,he,hh]
  · have he : (S:ℝ)*u s = line i.val (S*x s) := by simpa only [wall,hz,ite_true,ite_false,sub_eq_zero] using hit
    have hd := active_domain i.val (Nat.pos_of_ne_zero hz) i.isLt (S*x s) hcap
      (fun j hj => he ▸ hall j hj)
    apply no_face_contact state hs.1 i.val i.isLt hd he
    intro t ht
    have hh := hpre t ht i
    exact sub_nonpos.mp (by simpa only [wall,hz,ite_false] using hh.le)
