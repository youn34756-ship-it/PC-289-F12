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
