import Mathlib

open scoped ENNReal

namespace QuantumMassProduction

noncomputable section

/-- A ket in the computational basis of a register whose wires are indexed by `ι`. -/
abbrev Ket (ι : Type) := (ι → Bool) → ℂ

structure PureState (m : ℕ) where
  amplitude : Ket (Fin m)
  normalized : ∑ x : Fin m → Bool, Complex.normSq (amplitude x) = 1

inductive Gate (ι : Type) where
  | single (wire : ι) (matrix : Matrix.unitaryGroup Bool ℂ)
  | cnot (control target : ι) (distinct : control ≠ target)

/-- The amplitude at output string `x` is obtained from its input strings. CNOT is
its own inverse, so the same controlled flip gives the input string in its case. -/
def Gate.apply {ι : Type} [DecidableEq ι] (gate : Gate ι) (ket : Ket ι) : Ket ι :=
  fun x => match gate with
  | .single q U => ∑ b : Bool, U.val (x q) b * ket (Function.update x q b)
  | .cnot c t _ => ket (if x c then Function.update x t (!(x t)) else x)

def Gate.isCnot {ι : Type} : Gate ι → Bool
  | .single _ _ => false
  | .cnot _ _ _ => true

def zeroKet (ι : Type) [Fintype ι] : Ket ι :=
  fun x => if ∀ q : ι, x q = false then 1 else 0

/-- Output wires are indexed by (copy, qubit), with a separate set of ancilla wires. -/
abbrev Wire (m r a : ℕ) := (Fin r × Fin m) ⊕ Fin a

/-- Amplitudes of the tensor power with the ancillas in the all-zero basis state. -/
def cleanCopyKet {m : ℕ} (ψ : PureState m) (r a : ℕ) : Ket (Wire m r a) :=
  fun x =>
    if ∀ k : Fin a, x (.inr k) = false then
      ∏ i : Fin r, ψ.amplitude (fun q => x (.inl (i, q)))
    else 0

/-- Minimum CNOT count over all finite exact preparations with any finite number of
clean ancillas. The empty infimum is `⊤`. -/
def cnotCost {m : ℕ} (ψ : PureState m) (r : ℕ) : ℝ≥0∞ :=
  sInf {cost | ∃ a : ℕ, ∃ gates : List (Gate (Wire m r a)),
    gates.foldl (fun ket gate => gate.apply ket) (zeroKet (Wire m r a)) = cleanCopyKet ψ r a ∧
    cost = (gates.countP Gate.isCnot : ℝ≥0∞)}

end

end QuantumMassProduction

namespace QuantumMassProduction

/-- A state-dependent fixed batching overhead disappears in the official asymptotic bound. -/
theorem uniform_bound_of_circuits
    (K d : ℕ)
    (build : ∀ (m : ℕ) (ψ : PureState m), ∃ overhead : ℕ, ∀ r : ℕ,
      ∃ a : ℕ, ∃ gates : List (Gate (Wire m (r+1) a)),
        gates.foldl (fun ket gate => gate.apply ket) (zeroKet _) = cleanCopyKet ψ (r+1) a ∧
        gates.countP Gate.isCnot ≤ K*(m+1)^d*(r+1)+overhead) :
    ∀ (m : ℕ) (ψ : PureState m),
      Filter.limsup (fun r : ℕ => cnotCost ψ (r+1) / (↑(r+1) : ℝ≥0∞)) Filter.atTop ≤
        ↑((K+1)*(m+1)^d) := by
  intro m ψ
  obtain ⟨overhead, h⟩ := build m ψ
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_ge_atTop overhead] with r hr
  obtain ⟨a,gates,hg,hcount⟩ := h r
  have hc : cnotCost ψ (r+1) ≤ (gates.countP Gate.isCnot : ℝ≥0∞) :=
    sInf_le ⟨a, gates, hg, rfl⟩
  have hpow : 1 ≤ (m+1)^d := Nat.one_le_pow _ _ (by omega)
  have hsmall : overhead ≤ (m+1)^d*(r+1) := by
    calc overhead ≤ 1*(r+1) := by omega
         _ ≤ _ := Nat.mul_le_mul_right _ hpow
  have hn : gates.countP Gate.isCnot ≤ ((K+1)*(m+1)^d)*(r+1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hc' := hc.trans (show (gates.countP Gate.isCnot : ℝ≥0∞) ≤
      ↑(((K+1)*(m+1)^d)*(r+1)) by exact_mod_cast hn)
  rw [Nat.cast_mul] at hc'
  exact (ENNReal.div_le_iff (by simp) (by simp)).2 hc'

/-- A single computed count per label gives the exact joint phase of the batch. -/
theorem diagonal_batch_phase {B k : ℕ} (labels : Fin B → Fin k)
    (phase : Fin k → ℂ) :
    (∏ j, phase j ^ ((Finset.univ : Finset (Fin B)).filter (fun i => labels i = j)).card)
      = ∏ i, phase (labels i) := by
  simpa using Finset.prod_fiberwise' (Finset.univ : Finset (Fin B)) labels phase

def runCircuit {ι : Type} [DecidableEq ι] (gates : List (Gate ι)) (ψ : Ket ι) : Ket ι :=
  gates.foldl (fun ket gate => gate.apply ket) ψ

/-- Compute the histogram reversibly, apply a diagonal phase, then uncompute.
    The permutation may use scratch wires; the identity holds on entangled inputs. -/
theorem conjugate_diagonal {ι : Type} [DecidableEq ι]
    (compute phases uncompute : List (Gate ι))
    (perm : (ι → Bool) ≃ (ι → Bool)) (phase : (ι → Bool) → ℂ)
    (hc : ∀ ψ x, runCircuit compute ψ x = ψ (perm.symm x))
    (hp : ∀ ψ x, runCircuit phases ψ x = phase x * ψ x)
    (hu : ∀ ψ x, runCircuit uncompute ψ x = ψ (perm x))
    (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (compute ++ phases ++ uncompute) ψ x = phase (perm x) * ψ x := by
  unfold runCircuit
  rw [List.foldl_append, List.foldl_append]
  change runCircuit uncompute (runCircuit phases (runCircuit compute ψ)) x = _
  rw [hu, hp, hc, Equiv.symm_apply_apply]

theorem conjugate_diagonal_cost {ι : Type} (compute phases uncompute : List (Gate ι))
    (hp : phases.countP Gate.isCnot = 0)
    (hu : uncompute.countP Gate.isCnot = compute.countP Gate.isCnot) :
    (compute ++ phases ++ uncompute).countP Gate.isCnot = 2*compute.countP Gate.isCnot := by
  simp [List.countP_append, hp, hu, two_mul]

/-- A counted phase uses an actual allowed one-wire unitary, even on entangled inputs. -/
noncomputable def bitPhase (z : unitary ℂ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun b : Bool => if b then (z : ℂ) else 1),
    Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr (fun b => by
      cases b <;> simp [z.property]))⟩

theorem apply_bitPhase {ι : Type} [DecidableEq ι] (wire : ι) (z : unitary ℂ)
    (ψ : Ket ι) (x : ι → Bool) :
    (Gate.single wire (bitPhase z)).apply ψ x =
      (if x wire then (z : ℂ) else 1) * ψ x := by
  change (∑ b : Bool, Matrix.diagonal _ (x wire) b * ψ (Function.update x wire b)) = _
  rw [Fintype.sum_eq_single (x wire)]
  · simp [Function.update_eq_self]
  · intro b hb
    simp [Matrix.diagonal_apply_ne _ hb.symm]

noncomputable def phaseCircuit {ι : Type} (ops : List (ι × unitary ℂ)) : List (Gate ι) :=
  ops.map (fun p => Gate.single p.1 (bitPhase p.2))

theorem phaseCircuit_cost {ι : Type} (ops : List (ι × unitary ℂ)) :
    (phaseCircuit ops).countP Gate.isCnot = 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [phaseCircuit,Gate.isCnot]

theorem phaseCircuit_apply {ι : Type} [DecidableEq ι] (ops : List (ι × unitary ℂ))
    (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (phaseCircuit ops) ψ x =
      (ops.map (fun p => if x p.1 then (p.2 : ℂ) else 1)).prod * ψ x := by
  induction ops generalizing ψ with
  | nil => simp [phaseCircuit,runCircuit]
  | cons op ops ih =>
    change runCircuit (phaseCircuit ops) ((Gate.single op.1 (bitPhase op.2)).apply ψ) x = _
    rw [ih,apply_bitPhase]
    simp [mul_left_comm,mul_assoc]

/-- Count bits specify the phase applied by the on-wire diagonal circuit. -/
theorem binary_count_phase {k w : ℕ} (z : Fin k → ℂ) (bits : Fin k → Fin w → Bool) :
    (∏ j, ∏ b, if bits j b then (z j)^(2^b.val) else 1) =
      ∏ j, (z j)^(∑ b, if bits j b then 2^b.val else 0) := by
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro b _
  split <;> simp_all

noncomputable def histogramOps {ι : Type} {k w : ℕ}
    (wire : Fin k → Fin w → ι) (z : Fin k → unitary ℂ) : List (ι × unitary ℂ) :=
  (Finset.univ : Finset (Fin k × Fin w)).toList.map
    (fun p => (wire p.1 p.2, (z p.1) ^ (2 ^ p.2.val : ℕ)))

/-- On each basis string having the computed histogram, the physical phase gates
    multiply by the joint phase of all the input labels. -/
theorem histogram_phase_action {ι : Type} [DecidableEq ι] {B k w : ℕ}
    (wire : Fin k → Fin w → ι) (z : Fin k → unitary ℂ)
    (ψ : Ket ι) (x : ι → Bool) (labels : Fin B → Fin k)
    (counts : ∀ j, (∑ b : Fin w, if x (wire j b) then 2^b.val else 0) =
      ((Finset.univ : Finset (Fin B)).filter (fun i => labels i = j)).card) :
    runCircuit (phaseCircuit (histogramOps wire z)) ψ x =
      (∏ i, (z (labels i) : ℂ)) * ψ x := by
  classical
  rw [phaseCircuit_apply]
  congr 1
  unfold histogramOps
  rw [List.map_map,Finset.prod_map_toList,Fintype.prod_prod_type]
  simp only [Function.comp_apply,SubmonoidClass.coe_pow]
  rw [binary_count_phase]
  simp_rw [counts]
  exact diagonal_batch_phase labels (fun j => (z j : ℂ))

def Gate.embed {ι κ : Type} (e : ι ↪ κ) : Gate ι → Gate κ
  | .single q U => .single (e q) U
  | .cnot c t h => .cnot (e c) (e t) (fun he => h (e.injective he))

theorem embed_count {ι κ : Type} (e : ι ↪ κ) (gates : List (Gate ι)) :
    (gates.map (Gate.embed e)).countP Gate.isCnot = gates.countP Gate.isCnot := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [Gate.embed,Gate.isCnot,List.countP_cons,ih]

theorem embed_left_gate {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (g : Gate ι) (ψ : Ket (ι ⊕ κ)) (l : ι → Bool) (r : κ → Bool) :
    (g.embed ⟨Sum.inl,Sum.inl_injective⟩).apply ψ (Sum.elim l r) =
      g.apply (fun y => ψ (Sum.elim y r)) l := by
  cases g with
  | single q U =>
    change (∑ b, U.val (l q) b * ψ (Function.update (Sum.elim l r) (.inl q) b)) = _
    simp only [Sum.update_elim_inl]
    rfl
  | cnot c t h =>
    change ψ (if l c then Function.update (Sum.elim l r) (.inl t) (!(l t)) else Sum.elim l r) =
      ψ (Sum.elim (if l c then Function.update l t (!(l t)) else l) r)
    cases l c <;> simp only [ Bool.false_eq_true, ite_false, ite_true, Sum.update_elim_inl]

theorem embed_left_run {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (gates : List (Gate ι)) (ψ : Ket (ι ⊕ κ)) (l : ι → Bool) (r : κ → Bool) :
    runCircuit (gates.map (Gate.embed ⟨Sum.inl,Sum.inl_injective⟩)) ψ (Sum.elim l r) =
      runCircuit gates (fun y => ψ (Sum.elim y r)) l := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runCircuit (gs.map _) ((g.embed _).apply ψ) (Sum.elim l r) =
      runCircuit gs (g.apply (fun y => ψ (Sum.elim y r))) l
    rw [ih]
    congr 1
    funext y
    exact embed_left_gate g ψ y r

def flipWire {ι : Type} [DecidableEq ι] (c t : ι) (x : ι → Bool) : ι → Bool :=
  if x c then Function.update x t (!x t) else x

theorem flipWire_target {ι : Type} [DecidableEq ι] (c t : ι) (x : ι → Bool) :
    flipWire c t x t = Bool.xor (x c) (x t) := by
  cases hc : x c <;> cases ht : x t <;> simp [flipWire,hc,ht]

theorem flipWire_other {ι : Type} [DecidableEq ι] (c t j : ι) (h : j ≠ t) (x : ι → Bool) :
    flipWire c t x j = x j := by
  cases hc : x c <;> simp [flipWire,hc,h]

theorem flipWire_twice {ι : Type} [DecidableEq ι] (c t : ι) (h : c ≠ t) (x : ι → Bool) :
    flipWire c t (flipWire c t x) = x := by
  funext j
  by_cases hj : j = t
  · subst j
    simp only [flipWire_target, flipWire_other _ _ _ h]
    cases x c <;> cases x t <;> rfl
  · simp only [flipWire_other _ _ _ hj]

theorem run_append {ι : Type} [DecidableEq ι] (a b : List (Gate ι)) (ψ : Ket ι) :
    runCircuit (a ++ b) ψ = runCircuit b (runCircuit a ψ) := List.foldl_append

noncomputable def parity2 {ι : Type} (a b : ι) (h : a ≠ b) (z : unitary ℂ) : List (Gate ι) :=
  [.cnot a b h, .single b (bitPhase z), .cnot a b h]

theorem parity2_apply {ι : Type} [DecidableEq ι] (a b : ι) (h : a ≠ b) (z : unitary ℂ)
    (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (parity2 a b h z) ψ x = (if Bool.xor (x a) (x b) then (z : ℂ) else 1)*ψ x := by
  change (Gate.single b (bitPhase z)).apply (fun y => ψ (flipWire a b y)) (flipWire a b x) = _
  rw [apply_bitPhase,flipWire_target,flipWire_twice _ _ h]

noncomputable def parity3 {ι : Type} (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c)
    (z : unitary ℂ) : List (Gate ι) :=
  [.cnot a b hab] ++ parity2 b c hbc z ++ [.cnot a b hab]

theorem parity3_apply {ι : Type} [DecidableEq ι] (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c)
    (z : unitary ℂ) (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (parity3 a b c hab hbc z) ψ x =
      (if Bool.xor (Bool.xor (x a) (x b)) (x c) then (z : ℂ) else 1)*ψ x := by
  unfold parity3
  rw [run_append,run_append]
  change runCircuit (parity2 b c hbc z) (fun y => ψ (flipWire a b y)) (flipWire a b x) = _
  rw [parity2_apply,flipWire_target,flipWire_other _ _ _ hbc.symm,flipWire_twice _ _ hab]

noncomputable def triplePhase {ι : Type} (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : unitary ℂ) : List (Gate ι) :=
  phaseCircuit [(a,z),(b,z),(c,z)] ++ parity2 a b hab z⁻¹ ++ parity2 a c hac z⁻¹ ++
      parity2 b c hbc z⁻¹ ++ parity3 a b c hab hbc z

/-- The cubic Boolean phase is exactly a product of seven parity phases. -/
theorem triplePhase_apply {ι : Type} [DecidableEq ι] (a b c : ι) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (z : unitary ℂ) (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (triplePhase a b c hab hac hbc z) ψ x =
      (if x a && x b && x c then (z : ℂ)^4 else 1)*ψ x := by
  have hi : ((z⁻¹ : unitary ℂ) : ℂ) * (z : ℂ) = 1 := by
    change ((z⁻¹ * z : unitary ℂ) : ℂ) = 1
    simp
  have hz : (z : ℂ) ≠ 0 := by intro h; simp [h] at hi
  have hinv : ((z⁻¹ : unitary ℂ) : ℂ) = (z : ℂ)⁻¹ := by
    apply (mul_right_cancel₀ hz)
    simpa [hz] using hi
  unfold triplePhase
  simp only [run_append,parity3_apply,parity2_apply,phaseCircuit_apply,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,hinv]
  cases x a <;> cases x b <;> cases x c <;> simp [hz] <;> field_simp

theorem triplePhase_cost {ι : Type} (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (z : unitary ℂ) :
    (triplePhase a b c hab hac hbc z).countP Gate.isCnot = 10 := by rfl

noncomputable def eighthRoot : unitary ℂ := by
  let z := Circle.exp (Real.pi/4)
  have h : (z : ℂ) * star (z : ℂ) = 1 := by
    change (z : ℂ) * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj']
    simp
  exact ⟨(z : ℂ),Unitary.mem_iff.mpr ⟨(mul_comm ..).trans h,h⟩⟩

theorem eighthRoot_four : (eighthRoot : ℂ)^4 = -1 := by
  change Complex.exp (((Real.pi/4 : ℝ) : ℂ)*Complex.I)^4 = -1
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

noncomputable def hadFactor : ℂ := ↑(Real.sqrt 2 / 2)

theorem hadFactor_sq : hadFactor^2 = 1/2 := by
  have h : (Real.sqrt 2 / 2)^2 = (1/2 : ℝ) := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold hadFactor
  rw [← Complex.ofReal_pow,h,Complex.ofReal_div]
  norm_num

theorem hadFactor_star : (starRingEnd ℂ) hadFactor = hadFactor := Complex.conj_ofReal _

noncomputable def hadMatrix : Matrix.unitaryGroup Bool ℂ := by
  let A : Matrix Bool Bool ℂ := Matrix.of (fun a b => if a && b then -hadFactor else hadFactor)
  refine ⟨A,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext a b
  cases a <;> cases b <;>
    simp [A,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Fintype.sum_bool,Matrix.one_apply,hadFactor_star] <;>
    linear_combination 2*hadFactor_sq

theorem had_apply {ι : Type} [DecidableEq ι] (q : ι) (ψ : Ket ι) (x : ι → Bool) :
    (Gate.single q hadMatrix).apply ψ x = hadFactor * ψ (Function.update x q false) +
      (if x q then -hadFactor else hadFactor) * ψ (Function.update x q true) := by
  cases h : x q <;> simp [Gate.apply,hadMatrix,Fintype.sum_bool,h,add_comm]

noncomputable def toffoli {ι : Type} (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    List (Gate ι) :=
  [.single c hadMatrix] ++ triplePhase a b c hab hac hbc eighthRoot ++ [.single c hadMatrix]

theorem toffoli_cost {ι : Type} (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (toffoli a b c hab hac hbc).countP Gate.isCnot = 10 := by rfl

theorem toffoli_apply {ι : Type} [DecidableEq ι] (a b c : ι) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ψ : Ket ι) (x : ι → Bool) :
    runCircuit (toffoli a b c hab hac hbc) ψ x =
      ψ (if x a && x b then Function.update x c (!(x c)) else x) := by
  unfold toffoli
  rw [run_append,run_append]
  change (Gate.single c hadMatrix).apply
    (runCircuit (triplePhase a b c hab hac hbc eighthRoot) ((Gate.single c hadMatrix).apply ψ)) x = _
  rw [had_apply]
  simp only [triplePhase_apply,had_apply,eighthRoot_four,Function.update_self,
    Function.update_of_ne hac,Function.update_of_ne hbc,Function.update_idem]
  have hx : Function.update x c (x c) = x := Function.update_eq_self c x
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    (try rw [hc] at hx) <;> simp [hx] <;>
    ring_nf <;> rw [hadFactor_sq] <;> ring

noncomputable def notMatrix : Matrix.unitaryGroup Bool ℂ := by
  let A : Matrix Bool Bool ℂ := Matrix.of (fun a b => if a = !b then 1 else 0)
  refine ⟨A,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  apply Matrix.ext
  intro a b
  cases a <;> cases b <;> simp [A,Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Fintype.sum_bool, Matrix.one_apply]

theorem not_apply {ι : Type} [DecidableEq ι] (t : ι) (ψ : Ket ι) (x : ι → Bool) :
    (Gate.single t notMatrix).apply ψ x = ψ (Function.update x t (!(x t))) := by
  cases ht : x t <;> simp [Gate.apply,notMatrix,ht,Fintype.sum_bool]

/-- Reversible Boolean instructions for fresh-wire Boolean computation. -/
inductive RevGate (ι : Type) where
  | invert (t : ι)
  | xor (a t : ι) (hat : a ≠ t)
  | andXor (a b t : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

def RevGate.act {ι : Type} [DecidableEq ι] (g : RevGate ι) (x : ι → Bool) : ι → Bool :=
  match g with
  | .invert t => Function.update x t (!(x t))
  | .xor a t _ => flipWire a t x
  | .andXor a b t _ _ _ => if x a && x b then Function.update x t (!(x t)) else x

theorem RevGate.involution {ι : Type} [DecidableEq ι] (g : RevGate ι) (x : ι → Bool) :
    g.act (g.act x) = x := by
  cases g with
  | invert t => simp [RevGate.act]
  | xor a t h => exact flipWire_twice a t h x
  | andXor a b t hab hat hbt =>
    cases ha : x a <;> cases hb : x b <;>
      simp [RevGate.act,ha,hb,Function.update_of_ne hat,Function.update_of_ne hbt]

noncomputable def RevGate.compile {ι : Type} : RevGate ι → List (Gate ι)
  | .invert t => [.single t notMatrix]
  | .xor a t h => [.cnot a t h]
  | .andXor a b t hab hat hbt => toffoli a b t hab hat hbt

theorem RevGate.compile_act {ι : Type} [DecidableEq ι] (g : RevGate ι) (ψ : Ket ι) (x : ι → Bool) :
    runCircuit g.compile ψ x = ψ (g.act x) := by
  cases g with
  | invert t => exact not_apply t ψ x
  | xor a t h => rfl
  | andXor a b t hab hat hbt => exact toffoli_apply _ _ _ _ _ _ ψ x

def revRun {ι : Type} [DecidableEq ι] (ops : List (RevGate ι)) (x : ι → Bool) : ι → Bool :=
  ops.foldl (fun y op => op.act y) x

theorem revRun_append {ι : Type} [DecidableEq ι] (a b : List (RevGate ι)) (x : ι → Bool) :
    revRun (a ++ b) x = revRun b (revRun a x) := List.foldl_append

theorem revRun_cancel {ι : Type} [DecidableEq ι] (ops : List (RevGate ι)) (x : ι → Bool) :
    revRun ops.reverse (revRun ops x) = x := by
  induction ops generalizing x with
  | nil => rfl
  | cons g ops ih =>
    rw [List.reverse_cons,revRun_append]
    change g.act (revRun ops.reverse (revRun ops (g.act x))) = x
    rw [ih,g.involution]

theorem compile_revRun {ι : Type} [DecidableEq ι] (ops : List (RevGate ι)) (ψ : Ket ι)
    (x : ι → Bool) :
    runCircuit (ops.flatMap RevGate.compile) ψ x = ψ (revRun ops.reverse x) := by
  induction ops generalizing ψ x with
  | nil => rfl
  | cons g ops ih =>
    rw [List.flatMap_cons,run_append,ih,g.compile_act,List.reverse_cons,revRun_append]
    rfl

theorem compile_revRun_cost {ι : Type} (ops : List (RevGate ι)) :
    (ops.flatMap RevGate.compile).countP Gate.isCnot ≤ 10*ops.length := by
  induction ops with
  | nil => simp
  | cons g ops ih =>
    rw [List.flatMap_cons,List.countP_append,List.length_cons,Nat.mul_succ]
    have h : g.compile.countP Gate.isCnot ≤ 10 := by
      cases g with
      | invert _ => exact (by decide : 0 ≤ 10)
      | xor _ _ _ => exact (by decide : 1 ≤ 10)
      | andXor _ _ _ _ _ _ => exact (by decide : 10 ≤ 10)
    omega

noncomputable def histogramCircuit {ι : Type} {k w : ℕ}
    (ops : List (RevGate ι)) (wire : Fin k → Fin w → ι) (z : Fin k → unitary ℂ) : List (Gate ι) :=
  (ops.flatMap RevGate.compile ++ phaseCircuit (histogramOps wire z)) ++
    ops.reverse.flatMap RevGate.compile

theorem histogramCircuit_cost {ι : Type} {k w : ℕ} (ops : List (RevGate ι))
    (wire : Fin k → Fin w → ι) (z : Fin k → unitary ℂ) :
    (histogramCircuit ops wire z).countP Gate.isCnot ≤ 20*ops.length := by
  unfold histogramCircuit
  simp only [List.countP_append,phaseCircuit_cost,add_zero]
  have hs := compile_revRun_cost ops
  have ht := compile_revRun_cost ops.reverse
  rw [List.length_reverse] at ht
  omega

/-- The costed compute/phase/uncompute circuit only needs correct counts on the
    basis strings of interest. Scratch data are restored exactly. -/
theorem histogramCircuit_action {ι : Type} [DecidableEq ι] {B k w : ℕ}
    (ops : List (RevGate ι)) (wire : Fin k → Fin w → ι) (z : Fin k → unitary ℂ)
    (ψ : Ket ι) (x : ι → Bool) (labels : Fin B → Fin k)
    (counts : ∀ j, (∑ b : Fin w, if revRun ops x (wire j b) then 2^b.val else 0) =
      ((Finset.univ : Finset (Fin B)).filter (fun i => labels i = j)).card) :
    runCircuit (histogramCircuit ops wire z) ψ x = (∏ i, (z (labels i) : ℂ))*ψ x := by
  unfold histogramCircuit
  rw [run_append,compile_revRun,List.reverse_reverse,run_append,
    histogram_phase_action _ _ _ _ labels counts,compile_revRun,revRun_cancel]

/-- Boolean circuits with free wiring and explicitly counted two-input NANDs. -/
inductive BooleanNet : Type → Type → Type 1 where
  | wires {I O : Type} (indices : O → I) : BooleanNet I O
  | nand : BooleanNet Bool Unit
  | parallel {I A B : Type} (left : BooleanNet I A) (right : BooleanNet I B) : BooleanNet I (A ⊕ B)
  | seq {I A O : Type} (first : BooleanNet I A) (second : BooleanNet A O) : BooleanNet I O

namespace BooleanNet

def size {I O : Type} : BooleanNet I O → ℕ
  | .wires _ => 0
  | .nand => 1
  | .parallel l r => size l + size r
  | .seq a b => size a + size b

def eval {I O : Type} : BooleanNet I O → (I → Bool) → (O → Bool)
  | .wires f, x => x ∘ f
  | .nand, x => fun _ => !(x false && x true)
  | .parallel l r, x => Sum.elim (eval l x) (eval r x)
  | .seq a b, x => eval b (eval a x)

def nandAt {I : Type} (a b : I) : BooleanNet I Unit :=
  (.wires (fun t : Bool => if t then b else a) : BooleanNet I Bool) |>.seq .nand

def keep {I O : Type} (net : BooleanNet I O) : BooleanNet I (I ⊕ O) :=
  (BooleanNet.wires (id : I → I)).parallel net

def invertAt {I : Type} (a : I) : BooleanNet I Unit := nandAt a a

def andAt {I : Type} (a b : I) : BooleanNet I Unit := (nandAt a b).seq (invertAt ())

def orAt {I : Type} (a b : I) : BooleanNet I Unit :=
  ((invertAt a).parallel (invertAt b)).seq (nandAt (.inl ()) (.inr ()))

def xorAt {I : Type} (a b : I) : BooleanNet I Unit :=
  (keep (nandAt a b)).seq <|
    ((nandAt (.inl a) (.inr ())).parallel (nandAt (.inl b) (.inr ()))).seq
      (nandAt (.inl ()) (.inr ()))

/-- A selector chooses the third pin when its control pin is one. -/
def muxAt {I : Type} (c a b : I) : BooleanNet I Unit :=
  (keep (invertAt c)).seq <|
    ((nandAt (.inr ()) (.inl a)).parallel (nandAt (.inl c) (.inl b))).seq
      (nandAt (.inl ()) (.inr ()))

theorem gates_eval {I : Type} (c a b : I) (x : I → Bool) :
    (invertAt a).eval x () = !(x a) ∧
    (andAt a b).eval x () = (x a && x b) ∧
    (orAt a b).eval x () = (x a || x b) ∧
    (xorAt a b).eval x () = Bool.xor (x a) (x b) ∧
    (muxAt c a b).eval x () = (if x c then x b else x a) := by
  simp only [invertAt,andAt,orAt,xorAt,muxAt,nandAt,keep,eval,Function.comp_apply,
    Sum.elim_inl,Sum.elim_inr,id_eq,Bool.false_eq_true,ite_false,ite_true]
  cases x a <;> cases x b <;> cases x c <;> decide

theorem gates_cost {I : Type} (c a b : I) :
    (invertAt a).size = 1 ∧ (andAt a b).size = 2 ∧ (orAt a b).size = 3 ∧
    (xorAt a b).size = 4 ∧ (muxAt c a b).size = 4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Parallel output bundles can share an input pin without copying its value. -/
def collect {I O : Type} : (n : ℕ) → (Fin n → BooleanNet I O) → BooleanNet I (Fin n × O)
  | 0, _ => .wires (fun p => p.1.elim0)
  | n+1, f =>
    ((f 0).parallel (collect n (fun j => f j.succ))).seq
      (.wires (fun p => Fin.cases (Sum.inl p.2) (fun j => Sum.inr (j,p.2)) p.1))

theorem collect_eval {I O : Type} (n : ℕ) (f : Fin n → BooleanNet I O) (x : I → Bool)
    (i : Fin n) (o : O) : (collect n f).eval x (i,o) = (f i).eval x o := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun j => f j.succ) j

theorem collect_size {I O : Type} (n : ℕ) (f : Fin n → BooleanNet I O) :
    (collect n f).size = ∑ i, (f i).size := by
  induction n with
  | zero => simp [collect,size]
  | succ n ih => simp [collect,size,ih,Fin.sum_univ_succ]

def fullAdder {I : Type} (a b c : I) : BooleanNet I (Unit ⊕ Unit) :=
  (keep (xorAt a b)).seq <|
    (xorAt (.inr ()) (.inl c)).parallel <|
      ((andAt (.inl a) (.inl b)).parallel (andAt (.inr ()) (.inl c))).seq
        (orAt (.inl ()) (.inr ()))

theorem fullAdder_correct {I : Type} (a b c : I) (x : I → Bool) :
    ((fullAdder a b c).eval x (.inl ())).toNat +
      2*((fullAdder a b c).eval x (.inr ())).toNat =
        (x a).toNat+(x b).toNat+(x c).toNat := by
  simp only [fullAdder,keep,xorAt,nandAt,andAt,orAt,invertAt,eval,Function.comp_apply,
    Sum.elim_inl,Sum.elim_inr,id_eq,Bool.false_eq_true,ite_false,ite_true]
  cases x a <;> cases x b <;> cases x c <;> rfl

def wordValue : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => (f 0).toNat + 2*wordValue n (fun i => f i.succ)

/-- The output includes the carry, so the identity holds for every pair of inputs. -/
def addWords {I : Type} : (n : ℕ) → (Fin n → I) → (Fin n → I) → I → BooleanNet I (Fin (n+1))
  | 0, _, _, c => .wires (fun _ => c)
  | n+1, a, b, c =>
    (keep (fullAdder (a 0) (b 0) c)).seq <|
      ((BooleanNet.wires (fun _ : Unit => Sum.inr (Sum.inl ())))).parallel
        (addWords n (fun j => Sum.inl (a j.succ)) (fun j => Sum.inl (b j.succ))
          (Sum.inr (Sum.inr ()))) |>.seq
            (.wires (fun j => Fin.cases (Sum.inl ()) Sum.inr j))

theorem addWords_size {I : Type} (n : ℕ) (a b : Fin n → I) (c : I) :
    (addWords n a b c).size = 15*n := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    simp only [addWords,keep,size,ih,Nat.zero_add,Nat.add_zero]
    change 15 + 15*n = 15*(n+1)
    omega

theorem addWords_correct {I : Type} (n : ℕ) (a b : Fin n → I) (c : I) (x : I → Bool) :
    wordValue (n+1) ((addWords n a b c).eval x) =
      wordValue n (x ∘ a) + wordValue n (x ∘ b) + (x c).toNat := by
  induction n generalizing I with
  | zero => simp [wordValue,addWords,eval,Function.comp_apply]
  | succ n ih =>
    let ext := Sum.elim x ((fullAdder (a 0) (b 0) c).eval x)
    let aa : Fin n → I ⊕ (Unit ⊕ Unit) := fun j => Sum.inl (a j.succ)
    let bb : Fin n → I ⊕ (Unit ⊕ Unit) := fun j => Sum.inl (b j.succ)
    have h := ih aa bb (.inr (.inr ())) ext
    change ((fullAdder (a 0) (b 0) c).eval x (.inl ())).toNat +
      2*wordValue (n+1) ((addWords n aa bb (.inr (.inr ()))).eval ext) = _
    rw [h]
    have hf := fullAdder_correct (a 0) (b 0) c x
    change _ + 2*(wordValue n (fun j => x (a j.succ)) +
      wordValue n (fun j => x (b j.succ)) + ((fullAdder (a 0) (b 0) c).eval x (.inr ())).toNat) =
        (x (a 0)).toNat + 2*wordValue n (fun j => x (a j.succ)) +
        ((x (b 0)).toNat + 2*wordValue n (fun j => x (b j.succ))) + (x c).toNat
    omega

structure NandOp where
  a : ℕ
  b : ℕ
  target : ℕ

def NandOp.run (g : NandOp) (x : ℕ → Bool) : ℕ → Bool :=
  Function.update x g.target (!(x g.a && x g.b))

def outputWires {I O : Type} : (net : BooleanNet I O) → (I → ℕ) → ℕ → (O → ℕ)
  | .wires f, ins, _ => ins ∘ f
  | .nand, _, base => fun _ => base
  | .parallel l r, ins, base => Sum.elim (outputWires l ins base) (outputWires r ins (base+l.size))
  | .seq a b, ins, base => outputWires b (outputWires a ins base) (base+a.size)

def emit {I O : Type} : (net : BooleanNet I O) → (I → ℕ) → ℕ → List NandOp
  | .wires _, _, _ => []
  | .nand, ins, base => [⟨ins false,ins true,base⟩]
  | .parallel l r, ins, base => emit l ins base ++ emit r ins (base+l.size)
  | .seq a b, ins, base => emit a ins base ++ emit b (outputWires a ins base) (base+a.size)

theorem emit_length {I O : Type} (net : BooleanNet I O) (ins : I → ℕ) (base : ℕ) :
    (net.emit ins base).length = net.size := by
  induction net generalizing base with
  | wires f => rfl
  | nand => rfl
  | parallel l r hl hr => simp [emit,size,hl,hr]
  | seq a b ha hb => simp [emit,size,ha,hb]

theorem output_bound {I O : Type} (net : BooleanNet I O) (ins : I → ℕ) (base : ℕ)
    (h : ∀ i, ins i < base) (o : O) : net.outputWires ins base o < base + net.size := by
  induction net generalizing base with
  | wires f => exact h _
  | nand => exact Nat.lt_succ_self _
  | parallel l r hl hr =>
    cases o with
    | inl i =>
      exact (hl ins base h i).trans_le (by simp [size])
    | inr j =>
      have hh := hr ins (base+l.size) (fun i => (h i).trans_le (Nat.le_add_right ..)) j
      simpa [outputWires,size,Nat.add_assoc] using hh
  | seq a b ha hb =>
    simpa only [outputWires,size,Nat.add_assoc] using
      hb (a.outputWires ins base) (base+a.size) (ha ins base h) o

/-- Every emitted instruction reads earlier wires and writes its designated fresh wire. -/
def WellFormed (base : ℕ) : List NandOp → Prop
  | [] => True
  | g :: gs => g.a < base ∧ g.b < base ∧ g.target = base ∧ WellFormed (base+1) gs

theorem wellFormed_append (base : ℕ) (a b : List NandOp)
    (ha : WellFormed base a) (hb : WellFormed (base+a.length) b) : WellFormed base (a++b) := by
  induction a generalizing base with
  | nil => simpa using hb
  | cons g a ih =>
    refine ⟨ha.1,ha.2.1,ha.2.2.1,ih _ ha.2.2.2 ?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hb

theorem emit_wellFormed {I O : Type} (net : BooleanNet I O) (ins : I → ℕ) (base : ℕ)
    (h : ∀ i, ins i < base) : WellFormed base (net.emit ins base) := by
  induction net generalizing base with
  | wires _ => trivial
  | nand => exact ⟨h _,h _,rfl,trivial⟩
  | parallel l r hl hr =>
    apply wellFormed_append _ _ _ (hl ins base h)
    rw [emit_length]
    exact hr _ _ (fun i => (h i).trans_le (Nat.le_add_right ..))
  | seq a b ha hb =>
    apply wellFormed_append _ _ _ (ha ins base h)
    rw [emit_length]
    exact hb _ _ (a.output_bound ins base h)

def evalCode (ops : List NandOp) (x : ℕ → Bool) : ℕ → Bool :=
  ops.foldl (fun y g => g.run y) x

theorem evalCode_append (a b : List NandOp) (x : ℕ → Bool) :
    evalCode (a++b) x = evalCode b (evalCode a x) := List.foldl_append

theorem evalCode_before {base : ℕ} {ops : List NandOp} (h : WellFormed base ops)
    (x : ℕ → Bool) (i : ℕ) (hi : i < base) : evalCode ops x i = x i := by
  induction ops generalizing base x with
  | nil => rfl
  | cons g ops ih =>
    change evalCode ops (g.run x) i = x i
    rw [ih h.2.2.2 _ (by omega)]
    exact Function.update_of_ne (by rw [h.2.2.1]; omega) _ _

theorem emit_correct {I O : Type} (net : BooleanNet I O) (ins : I → ℕ) (base : ℕ)
    (h : ∀ i, ins i < base) (x : ℕ → Bool) (o : O) :
    evalCode (net.emit ins base) x (net.outputWires ins base o) = net.eval (x ∘ ins) o := by
  induction net generalizing base x with
  | wires _ => rfl
  | nand => exact Function.update_self .. 
  | parallel l r hl hr =>
    rw [emit,evalCode_append]
    have hrange : ∀ i, ins i < base+l.size := fun i => (h i).trans_le (Nat.le_add_right ..)
    cases o with
    | inl j =>
      rw [outputWires]
      change evalCode _ _ (l.outputWires ins base j) = _
      rw [evalCode_before (r.emit_wellFormed _ _ hrange) _ _ (l.output_bound _ _ h _)]
      exact hl ins base h x j
    | inr j =>
      rw [outputWires]
      change evalCode _ _ (r.outputWires ins (base+l.size) j) = _
      rw [hr ins (base+l.size) hrange]
      have he : evalCode (l.emit ins base) x ∘ ins = x ∘ ins := by
        funext i
        exact evalCode_before (l.emit_wellFormed ins base h) _ _ (h i)
      rw [he]
      rfl
  | seq a b ha hb =>
    rw [emit,evalCode_append,outputWires,hb _ _ (a.output_bound ins base h)]
    have he : evalCode (a.emit ins base) x ∘ a.outputWires ins base = a.eval (x ∘ ins) :=
      funext (ha ins base h x)
    rw [he]
    rfl

def NandOp.lower {W : Type} [DecidableEq W] (wire : ℕ → W) (g : NandOp) : List (RevGate W) :=
  if ha : wire g.a = wire g.target then []
  else if hb : wire g.b = wire g.target then []
  else if h : wire g.a = wire g.b then [.invert (wire g.target),.xor _ _ ha]
  else [.invert (wire g.target), .andXor _ _ _ h ha hb]

theorem NandOp.lower_length {W : Type} [DecidableEq W] (wire : ℕ → W) (g : NandOp) :
    (g.lower wire).length ≤ 2 := by
  unfold NandOp.lower
  repeat' split
  all_goals simp

theorem NandOp.lower_correct {W : Type} [DecidableEq W] (wire : ℕ → W) (g : NandOp)
    (ha : wire g.a ≠ wire g.target) (hb : wire g.b ≠ wire g.target)
    (x : W → Bool) (hc : x (wire g.target) = false) :
    revRun (g.lower wire) x =
      Function.update x (wire g.target) (!(x (wire g.a) && x (wire g.b))) := by
  funext q
  by_cases hab : wire g.a = wire g.b
  · simp only [NandOp.lower,dite_eq_right ha,dite_eq_right hb,dite_eq_left hab,hab,revRun,List.foldl_cons,List.foldl_nil,
      RevGate.act,flipWire,hc,Bool.not_false, Function.update_of_ne hb,Function.update_self]
    cases h : x (wire g.b) <;> by_cases hq : q = wire g.target <;>
      simp [h,hq,hb,hc,Function.update_of_ne,RevGate.act,flipWire]
  · simp only [NandOp.lower,dite_eq_right ha,dite_eq_right hb,dite_eq_right hab,revRun,List.foldl_cons,List.foldl_nil,
      RevGate.act,hc,Bool.not_false,Function.update_of_ne ha,Function.update_of_ne hb,Function.update_self]
    cases x (wire g.a) <;> cases x (wire g.b) <;> by_cases hq : q = wire g.target <;>
      simp [hq,Function.update_of_ne]

theorem lowered_length {W : Type} [DecidableEq W] (wire : ℕ → W) (ops : List NandOp) :
    (ops.flatMap (NandOp.lower wire)).length ≤ 2*ops.length := by
  induction ops with
  | nil => simp
  | cons g l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have h := g.lower_length wire
    omega

theorem lowered_eval {W : Type} [DecidableEq W] (wire : ℕ → W) (n : ℕ)
    (hinj : ∀ i < n, ∀ j < n, wire i = wire j → i = j)
    {base : ℕ} {ops : List NandOp} (h : WellFormed base ops) (bound : base+ops.length ≤ n)
    (x : W → Bool) (y : ℕ → Bool) (agree : ∀ i < n, x (wire i) = y i)
    (clean : ∀ i, base ≤ i → i < n → x (wire i) = false) :
    ∀ i < n, revRun (ops.flatMap (NandOp.lower wire)) x (wire i) = evalCode ops y i := by
  induction ops generalizing base x y with
  | nil => exact agree
  | cons g ops ih =>
    obtain ⟨ha,hb,ht,hw⟩ := h
    have hbase : base < n := by simp at bound; omega
    have disj : ∀ j < n, j ≠ g.target → wire j ≠ wire g.target := by
      intro j hj hn he
      exact hn (hinj _ hj _ (ht ▸ hbase) he)
    have hn := g.lower_correct wire (disj _ (by omega) (by omega)) (disj _ (by omega) (by omega))
      x (clean _ ht.ge (ht ▸ hbase))
    rw [List.flatMap_cons]
    intro i hi
    rw [revRun_append, hn]
    change revRun _ _ (wire i) = evalCode ops (g.run y) i
    apply ih hw (by simp at bound; omega) _ _ _ _ _ hi
    · intro j hj
      by_cases he : j = g.target
      · subst j
        simp [NandOp.run,agree _ (ha.trans hbase),agree _ (hb.trans hbase)]
      · simp [NandOp.run,Function.update_of_ne he,Function.update_of_ne (disj _ hj he),agree _ hj]
    · intro j hj hjn
      rw [Function.update_of_ne (disj _ hjn (by omega))]
      exact clean _ (by omega) hjn

/-- Compile a Boolean circuit on a finite interval of physical wires. Each
    logical NAND contributes at most two reversible instructions. -/
theorem compile_net {I O W : Type} [DecidableEq W] (net : BooleanNet I O) (ins : I → ℕ)
    (base : ℕ) (hin : ∀ i, ins i < base) (wire : ℕ → W)
    (inj : ∀ i < base+net.size, ∀ j < base+net.size, wire i = wire j → i = j) :
    ∃ ops : List (RevGate W), ops.length ≤ 2*net.size ∧
      ∀ (x : W → Bool), (∀ i, base ≤ i → i < base+net.size → x (wire i) = false) →
      ∀ o, revRun ops x (wire (net.outputWires ins base o)) = net.eval (x ∘ wire ∘ ins) o := by
  let code := net.emit ins base
  refine ⟨code.flatMap (NandOp.lower wire),?_,?_⟩
  · simpa [code,emit_length] using lowered_length wire code
  · intro x clean o
    have h := lowered_eval wire _ inj (net.emit_wellFormed ins base hin)
      (by rw [emit_length]) x (x ∘ wire) (fun _ _ => rfl) clean
      (net.outputWires ins base o) (net.output_bound ins base hin o)
    exact h.trans (net.emit_correct ins base hin (x ∘ wire) o)

open Fin.NatCast

def grid {I : Type} (n w : ℕ) (f : Fin n → Fin w → BooleanNet I Unit) :
    BooleanNet I (Fin n × Fin w) :=
  (collect n (fun j => collect w (f j))).seq (.wires (fun p => (p.1,(p.2,()))))

theorem grid_eval {I : Type} (n w : ℕ) (f : Fin n → Fin w → BooleanNet I Unit)
    (x : I → Bool) (p : Fin n × Fin w) : (grid n w f).eval x p = (f p.1 p.2).eval x () := by
  change (collect n (fun j => collect w (f j))).eval x (p.1,p.2,()) = _
  rw [collect_eval,collect_eval]

theorem grid_size {I : Type} (n w : ℕ) (f : Fin n → Fin w → BooleanNet I Unit) :
    (grid n w f).size = ∑ j, ∑ b, (f j b).size := by simp [grid,size,collect_size]

def shiftLayer {I : Type} (n w : ℕ) [NeZero n] (control : I)
    (pins : Fin n → Fin w → I) (step : ℕ) : BooleanNet I (Fin n × Fin w) :=
  grid n w (fun j b => muxAt control (pins j b) (pins (j-(step : Fin n)) b))

theorem shiftLayer_eval {I : Type} (n w : ℕ) [NeZero n] (c : I)
    (pins : Fin n → Fin w → I) (step : ℕ) (x : I → Bool) (j : Fin n) (b : Fin w) :
    (shiftLayer n w c pins step).eval x (j,b) =
      x (pins (if x c then j-(step : Fin n) else j) b) := by
  rw [shiftLayer,grid_eval,(gates_eval _ _ _ _).2.2.2.2]
  cases x c <;> rfl

theorem shiftLayer_size {I : Type} (n w : ℕ) [NeZero n] (c : I)
    (pins : Fin n → Fin w → I) (step : ℕ) : (shiftLayer n w c pins step).size = n*w*4 := by
  simp [shiftLayer,grid_size,fun c a b => (gates_cost c a b).2.2.2.2,Nat.mul_assoc]

/-- A variable rotation of fixed-width records, implemented one count bit at a time. -/
def rotateRows {I : Type} (n w : ℕ) [NeZero n] :
    (k : ℕ) → (Fin k → I) → (Fin n → Fin w → I) → ℕ → BooleanNet I (Fin n × Fin w)
  | 0, _, pins, _ => .wires (fun p => pins p.1 p.2)
  | k+1, count, pins, step =>
    (keep (shiftLayer n w (count 0) pins step)).seq <|
      rotateRows n w k (fun j => Sum.inl (count j.succ))
        (fun j b => Sum.inr (j,b)) (2*step)

theorem rotateRows_size {I : Type} (n w : ℕ) [NeZero n] (k : ℕ) (count : Fin k → I)
    (pins : Fin n → Fin w → I) (step : ℕ) :
    (rotateRows n w k count pins step).size = n*w*4*k := by
  induction k generalizing I step with
  | zero => simp [rotateRows,size]
  | succ k ih =>
    simp only [rotateRows,keep,size,shiftLayer_size,ih,Nat.zero_add,Nat.mul_succ]
    omega

theorem rotateRows_eval {I : Type} (n w : ℕ) [NeZero n] (k : ℕ) (count : Fin k → I)
    (pins : Fin n → Fin w → I) (step : ℕ) (x : I → Bool) (j : Fin n) (b : Fin w) :
    (rotateRows n w k count pins step).eval x (j,b) =
      x (pins (j-((step*wordValue k (x ∘ count) : ℕ) : Fin n)) b) := by
  induction k generalizing I step with
  | zero => simp [rotateRows,eval,wordValue]
  | succ k ih =>
    let state := Sum.elim x ((shiftLayer n w (count 0) pins step).eval x)
    let tail := fun t : Fin k => x (count t.succ)
    change (rotateRows n w k _ _ (2*step)).eval state (j,b) = _
    rw [ih]
    change (shiftLayer n w (count 0) pins step).eval x
      (j-((2*step*wordValue k tail : ℕ) : Fin n),b) = _
    rw [shiftLayer_eval]
    change x (pins _ b) = x (pins (j-((step*((x (count 0)).toNat+2*wordValue k tail) : ℕ) : Fin n)) b)
    cases x (count 0) <;> simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
      Nat.cast_add,← sub_add_eq_sub_sub,sub_sub,add_comm]

def paddedRow {w : ℕ} (rows : List (Fin w → Bool)) (i : ℕ) : Fin w → Bool :=
  rows.getD i (fun _ => false)

theorem padded_after {w : ℕ} (rows : List (Fin w → Bool)) (i : ℕ) (h : rows.length ≤ i) :
    paddedRow rows i = (fun _ => false) := List.getD_eq_default _ _ h

/-- Two zero-padded lists can be concatenated by rotating the right list by
    the length of the left one and taking a coordinatewise OR. -/
theorem padded_append {n w : ℕ} [NeZero n] (l r : List (Fin w → Bool))
    (fits : l.length+r.length ≤ n) (j : Fin n) (b : Fin w) :
    (paddedRow l j.val b || paddedRow r (j-(l.length : Fin n)).val b) =
      paddedRow (l++r) j.val b := by
  by_cases full : l.length = n
  · have empty : r.length = 0 := by omega
    have hr : r = [] := List.length_eq_zero_iff.mp empty
    simp [hr,paddedRow]
  have hlen : l.length < n := by omega
  have hv : (l.length : Fin n).val = l.length := Nat.mod_eq_of_lt hlen
  by_cases inside : j.val < l.length
  · have outside : r.length ≤ (j-(l.length : Fin n)).val := by
      rw [Fin.val_sub,hv,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [padded_after _ _ outside,Bool.or_false]
    exact congrFun (List.getD_append l r (fun _ => false) j.val inside).symm b
  · have hle : (l.length : Fin n) ≤ j := by change _ ≤ j.val; rw [hv]; omega
    rw [padded_after _ _ (by omega),Bool.false_or,Fin.sub_val_of_le hle,hv]
    exact congrFun (List.getD_append_right l r (fun _ => false) j.val (by omega)).symm b

abbrev PackOut (depth width : ℕ) := Fin (depth+1) ⊕ (Fin (2^depth) × Fin width)

def lowerHalf (d : ℕ) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨i.val,by have h := i.isLt; rw [pow_succ]; omega⟩

def upperHalf (d : ℕ) (i : Fin (2^d)) : Fin (2^(d+1)) :=
  ⟨2^d+i.val,by have h := i.isLt; rw [pow_succ]; omega⟩

def keptRows {w : ℕ} : (d : ℕ) → (Fin (2^d) → Bool) →
    (Fin (2^d) → Fin w → Bool) → List (Fin w → Bool)
  | 0, flag, data => if flag 0 then [data 0] else []
  | d+1, flag, data =>
    keptRows d (flag ∘ lowerHalf d) (data ∘ lowerHalf d) ++
      keptRows d (flag ∘ upperHalf d) (data ∘ upperHalf d)

theorem keptRows_length {w : ℕ} (d : ℕ) (flag : Fin (2^d) → Bool)
    (data : Fin (2^d) → Fin w → Bool) : (keptRows d flag data).length ≤ 2^d := by
  induction d with
  | zero => cases h : flag 0 <;> simp [keptRows,h]
  | succ d ih =>
    rw [keptRows,List.length_append]
    exact (Nat.add_le_add (ih _ _) (ih _ _)).trans_eq (by rw [pow_succ]; omega)

def joinRows {I : Type} (n w k : ℕ) [NeZero n] (count : Fin k → I)
    (left right : Fin n → Fin w → I) : BooleanNet I (Fin n × Fin w) :=
  (keep (rotateRows n w k count right 1)).seq <|
    grid n w (fun j b => orAt (.inl (left j b)) (.inr (j,b)))

theorem joinRows_size {I : Type} (n w k : ℕ) [NeZero n] (count : Fin k → I)
    (left right : Fin n → Fin w → I) :
    (joinRows n w k count left right).size = n*w*(4*k+3) := by
  simp [joinRows,keep,size,rotateRows_size,grid_size,fun a b => (gates_cost a a b).2.2.1]
  <;> ring

theorem joinRows_eval {I : Type} (n w k : ℕ) [NeZero n] (count : Fin k → I)
    (left right : Fin n → Fin w → I) (x : I → Bool) (l r : List (Fin w → Bool))
    (hl : ∀ j b, x (left j b) = paddedRow l j.val b)
    (hr : ∀ j b, x (right j b) = paddedRow r j.val b)
    (hc : wordValue k (x ∘ count) = l.length) (fits : l.length+r.length ≤ n)
    (j : Fin n) (b : Fin w) :
    (joinRows n w k count left right).eval x (j,b) = paddedRow (l++r) j.val b := by
  unfold joinRows
  rw [eval,grid_eval,(gates_eval (Sum.inl (left j b)) _ _ _).2.2.1]
  change (x (left j b) || (rotateRows n w k count right 1).eval x (j,b)) = _
  rw [rotateRows_eval,hc,one_mul,hl,hr]
  exact padded_append _ _ fits j b

def widen {I : Type} {n N w : ℕ} (pins : Fin n → Fin w → I) (zero : I)
    (j : Fin N) (b : Fin w) : I :=
  if h : j.val < n then pins ⟨j.val,h⟩ b else zero

theorem widen_padded {I : Type} {n N w : ℕ} (pins : Fin n → Fin w → I) (zero : I)
    (x : I → Bool) (hz : x zero = false) (rows : List (Fin w → Bool)) (fits : rows.length ≤ n)
    (hp : ∀ j b, x (pins j b) = paddedRow rows j.val b) (j : Fin N) (b : Fin w) :
    x (widen pins zero j b) = paddedRow rows j.val b := by
  unfold widen
  split
  · exact hp _ _
  · rw [padded_after _ _ (by omega),hz]

def packMerge {I : Type} (d w : ℕ) (zero : I) (lo hi : PackOut d w → I) :
    BooleanNet I (PackOut (d+1) w) :=
  (addWords (d+1) (lo ∘ Sum.inl) (hi ∘ Sum.inl) zero).parallel <|
    joinRows (2^(d+1)) w (d+1) (lo ∘ Sum.inl)
      (widen (fun j b => lo (.inr (j,b))) zero)
      (widen (fun j b => hi (.inr (j,b))) zero)

def Packs {I : Type} {d w : ℕ} (pins : PackOut d w → I) (x : I → Bool)
    (rows : List (Fin w → Bool)) : Prop :=
  wordValue (d+1) (fun j => x (pins (.inl j))) = rows.length ∧
  ∀ j b, x (pins (.inr (j,b))) = paddedRow rows j.val b

theorem packMerge_correct {I : Type} (d w : ℕ) (zero : I) (lo hi : PackOut d w → I)
    (x : I → Bool) (hz : x zero = false) (l r : List (Fin w → Bool))
    (hl : Packs lo x l) (hr : Packs hi x r) (nl : l.length ≤ 2^d) (nr : r.length ≤ 2^d) :
    Packs id ((packMerge d w zero lo hi).eval x) (l++r) := by
  constructor
  · change wordValue _ ((addWords _ (lo ∘ Sum.inl) (hi ∘ Sum.inl) zero).eval x) = _
    rw [addWords_correct]
    change wordValue _ (fun j => x (lo (.inl j))) + wordValue _ (fun j => x (hi (.inl j))) +
      (x zero).toNat = _
    simp [hl.1,hr.1,hz]
  · intro j b
    exact joinRows_eval _ _ _ _ _ _ x l r (widen_padded _ zero x hz l nl hl.2)
      (widen_padded _ zero x hz r nr hr.2) hl.1 (by rw [pow_succ]; omega) j b

theorem packMerge_size {I : Type} (d w : ℕ) (zero : I) (lo hi : PackOut d w → I) :
    (packMerge d w zero lo hi).size = 15*(d+1) + 2^(d+1)*w*(4*(d+1)+3) := by
  simp only [packMerge,size,addWords_size,joinRows_size]

/-- Stable compaction. The unselected records disappear and the remaining records
    occupy the first positions, in their original order. -/
def pack {I : Type} (w : ℕ) : (d : ℕ) → I → (Fin (2^d) → I) →
    (Fin (2^d) → Fin w → I) → BooleanNet I (PackOut d w)
  | 0, _, flag, pins =>
    (BooleanNet.wires (fun _ : Fin 1 => flag 0)).parallel
      (grid 1 w (fun j b => andAt (flag 0) (pins j b)))
  | d+1, zero, flag, pins =>
    (keep ((pack w d zero (flag ∘ lowerHalf d) (pins ∘ lowerHalf d)).parallel
      (pack w d zero (flag ∘ upperHalf d) (pins ∘ upperHalf d)))).seq
        (packMerge d w (.inl zero) (fun o => .inr (.inl o)) (fun o => .inr (.inr o)))

theorem pack_correct {I : Type} (w d : ℕ) (zero : I) (flag : Fin (2^d) → I)
    (pins : Fin (2^d) → Fin w → I) (x : I → Bool) (hz : x zero = false) :
    Packs id ((pack w d zero flag pins).eval x)
      (keptRows d (x ∘ flag) (fun j b => x (pins j b))) := by
  induction d with
  | zero =>
    constructor
    · change (x (flag 0)).toNat + 2*0 = _
      cases h : x (flag 0) <;> simp [keptRows,Function.comp_apply,h]
    · intro j b
      have hj : j = 0 := Fin.ext (by have := j.isLt; change j.val < 1 at this; change j.val = 0; omega)
      subst j
      change (grid 1 w _).eval x (0,b) = _
      rw [grid_eval,(gates_eval zero _ _ _).2.1]
      cases h : x (flag 0) <;> simp [keptRows,Function.comp_apply,h,paddedRow]
  | succ d ih =>
    let lo := pack w d zero (flag ∘ lowerHalf d) (pins ∘ lowerHalf d)
    let hi := pack w d zero (flag ∘ upperHalf d) (pins ∘ upperHalf d)
    let state := Sum.elim x (Sum.elim (lo.eval x) (hi.eval x))
    apply packMerge_correct (I := I ⊕ (PackOut d w ⊕ PackOut d w)) d w (.inl zero) (fun o => .inr (.inl o)) (fun o => .inr (.inr o)) state hz
    · exact ih _ _
    · exact ih _ _
    · apply keptRows_length
    · apply keptRows_length

def packCost (w : ℕ) : ℕ → ℕ
  | 0 => 2*w
  | d+1 => 2*packCost w d + 15*(d+1) + 2^(d+1)*w*(4*(d+1)+3)

theorem pack_size {I : Type} (w d : ℕ) (zero : I) (flag : Fin (2^d) → I)
    (pins : Fin (2^d) → Fin w → I) : (pack w d zero flag pins).size = packCost w d := by
  induction d with
  | zero =>
    simp [pack,size,grid_size,fun a b => (gates_cost a a b).2.1,packCost,Nat.mul_comm]
  | succ d ih =>
    simp only [pack,keep,size,ih,packMerge_size,packCost,Nat.zero_add]
    omega

theorem packCost_bound (w d : ℕ) : packCost w d ≤ 2^d*(w+1)*32*(d+1)^2 := by
  induction d with
  | zero => simp [packCost]; omega
  | succ d ih =>
    have h : 0 < 2^d*(w+1) := by positivity

    have hstep : 15*(d+1) ≤ (2^d*(w+1))*(15*(d+1)) := Nat.le_mul_of_pos_left _ h
    have hstep' : 2^(d+1)*w*(4*(d+1)+3) ≤ 2*(2^d*(w+1))*(4*(d+1)+3) := by
      rw [pow_succ]
      have hw' := Nat.mul_le_mul_left (2^d*2) (Nat.le_succ w)
      apply Nat.mul_le_mul_right
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hw'
    rw [packCost]
    calc
      _ ≤ 2*(2^d*(w+1)*32*(d+1)^2) + (2^d*(w+1))*(15*(d+1)) +
          2*(2^d*(w+1))*(4*(d+1)+3) := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 ih) hstep) hstep'
      _ ≤ _ := by
        rw [pow_succ (2:ℕ) d]
        have := Nat.zero_le (2^d*(w+1)*d)
        nlinarith [Nat.zero_le (2^d*w*d),Nat.zero_le (2^d*d),Nat.zero_le (2^d*w)]

private theorem ofFn_cut {α : Type} {N n : ℕ} (h : N = n+n) (f : Fin N → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin n => f ⟨i.val,by have := i.isLt; omega⟩) ++
      List.ofFn (fun i : Fin n => f ⟨n+i.val,by have := i.isLt; omega⟩) := by
  subst N
  exact List.ofFn_add

theorem keptRows_filter {w : ℕ} (d : ℕ) (data : Fin (2^d) → Fin w → Bool)
    (pred : (Fin w → Bool) → Bool) :
    keptRows d (pred ∘ data) data = (List.ofFn data).filter pred := by
  induction d with
  | zero => cases h : pred (data 0) <;> simp [keptRows,List.ofFn_succ,Function.comp_apply,h]
  | succ d ih =>
    rw [ofFn_cut (n := 2^d) (by rw [pow_succ]; omega),List.filter_append,keptRows]
    exact congrArg₂ List.append (ih (data ∘ lowerHalf d)) (ih (data ∘ upperHalf d))

def stableSplit {α : Type} (pred : α → Bool) (xs : List α) : List α :=
  xs.filter (fun v => !(pred v)) ++ xs.filter pred

theorem stableSplit_length {α : Type} (pred : α → Bool) (xs : List α) :
    (stableSplit pred xs).length = xs.length := by
  rw [stableSplit,List.length_append,Nat.add_comm,← List.length_eq_length_filter_add pred]

def splitFromFlags {I : Type} (d w : ℕ) (zero : I) (off on : Fin (2^d) → I)
    (pins : Fin (2^d) → Fin w → I) : BooleanNet I (Fin (2^d) × Fin w) :=
  ((pack w d zero off pins).parallel (pack w d zero on pins)).seq <|
    joinRows (2^d) w (d+1) (fun j => .inl (.inl j))
      (fun j b => .inl (.inr (j,b))) (fun j b => .inr (.inr (j,b)))

theorem splitFromFlags_eval {I : Type} (d w : ℕ) (zero : I) (off on : Fin (2^d) → I)
    (pins : Fin (2^d) → Fin w → I) (x : I → Bool) (hz : x zero = false)
    (pred : (Fin w → Bool) → Bool)
    (hoff : ∀ j, x (off j) = !pred (fun b => x (pins j b)))
    (hon : ∀ j, x (on j) = pred (fun b => x (pins j b))) (j : Fin (2^d)) (b : Fin w) :
    (splitFromFlags d w zero off on pins).eval x (j,b) =
      paddedRow (stableSplit pred (List.ofFn (fun j b => x (pins j b)))) j.val b := by
  let data := fun j b => x (pins j b)
  have h0 := pack_correct w d zero off pins x hz
  have h1 := pack_correct w d zero on pins x hz
  have e0 : x ∘ off = (fun v => !pred v) ∘ data := funext hoff
  have e1 : x ∘ on = pred ∘ data := funext hon
  change Packs _ _ (keptRows d (x ∘ off) data) at h0
  change Packs _ _ (keptRows d (x ∘ on) data) at h1
  rw [e0,keptRows_filter] at h0
  rw [e1,keptRows_filter] at h1
  have hf := List.length_eq_length_filter_add (l := List.ofFn data) pred
  simp only [List.length_ofFn] at hf
  let state := Sum.elim ((pack w d zero off pins).eval x) ((pack w d zero on pins).eval x)
  exact joinRows_eval (I := PackOut d w ⊕ PackOut d w) (2^d) w (d+1) (fun k => .inl (.inl k))
    (fun i t => .inl (.inr (i,t))) (fun i t => .inr (.inr (i,t))) state _ _
    h0.2 h1.2 h0.1 (by omega) j b

def splitBit {I : Type} (d w : ℕ) (zero : I) (bit : Fin w) (pins : Fin (2^d) → Fin w → I) :
    BooleanNet I (Fin (2^d) × Fin w) :=
  (keep (collect (2^d) (fun j => invertAt (pins j bit)))).seq <|
    splitFromFlags d w (.inl zero) (fun j => .inr (j,())) (fun j => .inl (pins j bit))
      (fun j b => .inl (pins j b))

theorem splitBit_eval {I : Type} (d w : ℕ) (zero : I) (bit : Fin w) (pins : Fin (2^d) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (j : Fin (2^d)) (b : Fin w) :
    (splitBit d w zero bit pins).eval x (j,b) =
      paddedRow (stableSplit (fun row => row bit) (List.ofFn (fun j b => x (pins j b)))) j.val b := by
  let state := Sum.elim x ((collect (2^d) (fun j => invertAt (pins j bit))).eval x)
  apply splitFromFlags_eval (I := I ⊕ (Fin (2^d) × Unit)) d w (.inl zero) _ _ _ state hz (fun row => row bit) _ _ j b
  · intro i
    change (collect _ _).eval x (i,()) = _
    rw [collect_eval,(gates_eval zero (pins i bit) zero x).1]
    rfl
  · intro i
    rfl

theorem stableSplit_perm {α : Type} (p : α → Bool) (xs : List α) :
    (stableSplit p xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases h : p a
    · simpa [stableSplit,h] using ih.cons a
    · simpa [stableSplit,h] using
        (List.perm_middle (a := a) (l₁ := xs.filter (fun v => !(p v))) (l₂ := xs.filter p)).trans (ih.cons a)

/-- Higher bits are considered first in the key, but are processed last in the circuit. -/
def keyValue {w : ℕ} : List (Fin w) → (Fin w → Bool) → ℕ
  | [], _ => 0
  | b::bs, row => (if row b then 2^bs.length else 0) + keyValue bs row

theorem keyValue_lt {w : ℕ} (bits : List (Fin w)) (row : Fin w → Bool) :
    keyValue bits row < 2^bits.length := by
  induction bits with
  | nil => exact (by decide : 0 < 1)
  | cons b bs ih =>
    simp only [keyValue,List.length_cons,pow_succ]
    cases row b <;> simp <;> omega

def radixOrder {w : ℕ} : List (Fin w) → List (Fin w → Bool) → List (Fin w → Bool)
  | [], xs => xs
  | b::bs, xs => stableSplit (fun row => row b) (radixOrder bs xs)

theorem radixOrder_perm {w : ℕ} (bits : List (Fin w)) (xs : List (Fin w → Bool)) :
    (radixOrder bits xs).Perm xs := by
  induction bits with
  | nil => exact List.Perm.refl _
  | cons b bs ih => exact (stableSplit_perm _ _).trans ih

theorem radixOrder_sorted {w : ℕ} (bits : List (Fin w)) (xs : List (Fin w → Bool)) :
    (radixOrder bits xs).Pairwise (fun a b => keyValue bits a ≤ keyValue bits b) := by
  induction bits with
  | nil => exact List.pairwise_of_forall (fun _ _ => Nat.zero_le _)
  | cons b bs ih =>
    rw [radixOrder,stableSplit,List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · apply (ih.filter (fun v => !(v b))).imp_of_mem
      intro a c ha hc hac
      have ha' := (List.mem_filter.mp ha).2
      have hc' := (List.mem_filter.mp hc).2
      simp at ha' hc'
      simpa only [keyValue,ha',hc',Bool.false_eq_true,ite_false,zero_add] using hac
    · apply (ih.filter (fun v => v b)).imp_of_mem
      intro a c ha hc hac
      have ha' := (List.mem_filter.mp ha).2
      have hc' := (List.mem_filter.mp hc).2
      simp only [keyValue,ha',hc',ite_true,Nat.add_le_add_iff_left]
      exact hac
    · intro a ha c hc
      have ha' := (List.mem_filter.mp ha).2
      have hc' := (List.mem_filter.mp hc).2
      simp at ha'
      simp only [keyValue,ha',hc',Bool.false_eq_true,ite_true,ite_false,zero_add]
      exact (keyValue_lt bs a).le.trans (Nat.le_add_right ..)

theorem ofFn_padded {n w : ℕ} (xs : List (Fin w → Bool)) (h : xs.length = n) :
    List.ofFn (fun j : Fin n => paddedRow xs j.val) = xs := by
  subst n
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [paddedRow,List.getD_eq_getElem _ _ hj]

theorem splitBit_rows {I : Type} (d w : ℕ) (zero : I) (bit : Fin w)
    (pins : Fin (2^d) → Fin w → I) (x : I → Bool) (hz : x zero = false) :
    List.ofFn (fun j b => (splitBit d w zero bit pins).eval x (j,b)) =
      stableSplit (fun row => row bit) (List.ofFn (fun j b => x (pins j b))) := by
  simp_rw [splitBit_eval _ _ _ _ _ x hz]
  exact ofFn_padded _ (by simp [stableSplit_length])

def splitCost (d w : ℕ) := 2^d + 2*packCost w d + 2^d*w*(4*(d+1)+3)

theorem splitBit_size {I : Type} (d w : ℕ) (zero : I) (bit : Fin w) (pins : Fin (2^d) → Fin w → I) :
    (splitBit d w zero bit pins).size = splitCost d w := by
  simp [splitBit,keep,size,collect_size,invertAt,nandAt,splitFromFlags,pack_size,joinRows_size,splitCost]
  <;> ring

def radixNet {I : Type} (d w : ℕ) (zero : I) (pins : Fin (2^d) → Fin w → I) :
    List (Fin w) → BooleanNet I (Fin (2^d) × Fin w)
  | [] => .wires (fun p => pins p.1 p.2)
  | b::bs => (keep (radixNet d w zero pins bs)).seq
      (splitBit d w (.inl zero) b (fun j bit => .inr (j,bit)))

theorem radixNet_size {I : Type} (d w : ℕ) (zero : I) (pins : Fin (2^d) → Fin w → I)
    (bits : List (Fin w)) : (radixNet d w zero pins bits).size = bits.length*splitCost d w := by
  induction bits with
  | nil => simp [radixNet,size]
  | cons b bs ih => simp [radixNet,keep,size,ih,splitBit_size,Nat.succ_mul]

theorem radixNet_rows {I : Type} (d w : ℕ) (zero : I) (pins : Fin (2^d) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (bits : List (Fin w)) :
    List.ofFn (fun j b => (radixNet d w zero pins bits).eval x (j,b)) =
      radixOrder bits (List.ofFn (fun j b => x (pins j b))) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    let state := Sum.elim x ((radixNet d w zero pins bs).eval x)
    change List.ofFn (fun j b' => (splitBit d w (.inl zero) b (fun j k => .inr (j,k))).eval state (j,b')) = _
    rw [splitBit_rows d w (Sum.inl zero) b (fun j k => Sum.inr (j,k)) state hz]
    change stableSplit _ (List.ofFn (fun j b => (radixNet d w zero pins bs).eval x (j,b))) = _
    rw [ih]
    rfl

theorem wordValue_lt (w : ℕ) (data : Fin w → Bool) : wordValue w data < 2^w := by
  induction w with
  | zero => exact (by decide : 0 < 1)
  | succ w ih =>
    rw [wordValue,pow_succ]
    have h := ih (fun j => data j.succ)
    cases data 0 <;> simp <;> omega

theorem wordValue_bits (w a : ℕ) (h : a < 2^w) :
    wordValue w (fun j => a.testBit j.val) = a := by
  induction w generalizing a with
  | zero => simp [wordValue] at *; omega
  | succ w ih =>
    have ht : a/2 < 2^w := by rw [pow_succ] at h; omega
    simp only [wordValue,Fin.val_zero,Fin.val_succ,Nat.testBit_succ,Nat.testBit_zero,ih _ ht]
    by_cases odd : a%2=1 <;> simp [odd] <;> omega

theorem wordValue_sum (w : ℕ) (data : Fin w → Bool) :
    wordValue w data = ∑ j : Fin w, if data j then 2^j.val else 0 := by
  induction w with
  | zero => simp [wordValue]
  | succ w ih =>
    rw [wordValue,Fin.sum_univ_succ,ih,Finset.mul_sum]
    have he : ∀ i : Fin w,
        2*(if data i.succ then 2^i.val else 0) =
        (if data i.succ then 2^i.succ.val else 0) := by
      intro i
      cases data i.succ <;> simp [pow_succ,Nat.mul_comm]
    simp_rw [he]
    cases data 0 <;> simp

theorem keyValue_append {w : ℕ} (a b : List (Fin w)) (row : Fin w → Bool) :
    keyValue (a++b) row = keyValue a row*2^b.length + keyValue b row := by
  induction a with
  | nil => simp [keyValue]
  | cons x xs ih =>
    simp only [List.cons_append,keyValue,List.length_append,pow_add,ih]
    cases row x <;> simp <;> ring

theorem keyValue_bits {w : ℕ} (n : ℕ) (pins : Fin n → Fin w) (row : Fin w → Bool) :
    keyValue (List.ofFn pins).reverse row = wordValue n (row ∘ pins) := by
  induction n with
  | zero => simp [keyValue,wordValue]
  | succ n ih =>
    rw [List.ofFn_succ,List.reverse_cons,keyValue_append,ih,wordValue]
    cases h : row (pins 0) <;> simp [keyValue,Function.comp_def,h,Nat.mul_comm,Nat.add_comm]

/-- Expected sorted keys when data with label j have key 2j and its unique
    marker has key 2j+1. A missing label still has one marker. -/
def keyBlocks (h : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => (keyBlocks h k ++ List.replicate (h k) (2*k)) ++ [2*k+1]

theorem keyBlocks_lt (h : ℕ → ℕ) (k a : ℕ) (ha : a ∈ keyBlocks h k) : a < 2*k := by
  induction k with
  | zero => simp [keyBlocks] at ha
  | succ k ih =>
    simp only [keyBlocks,List.mem_append,List.mem_replicate,List.mem_singleton] at ha
    rcases ha with (ha | ha) | ha
    · have := ih ha; omega
    · omega
    · omega

theorem keyBlocks_sorted (h : ℕ → ℕ) (k : ℕ) : (keyBlocks h k).Pairwise (· ≤ ·) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [keyBlocks,List.pairwise_append,List.pairwise_append]
    refine ⟨⟨ih,?_,?_⟩,by simp,?_⟩
    · simp [List.pairwise_replicate]
    · intro a ha b hb
      have hh := keyBlocks_lt _ _ _ ha
      simp at hb
      omega
    · intro a ha b hb
      simp only [List.mem_singleton] at hb
      rcases List.mem_append.mp ha with hh | hh
      · have := keyBlocks_lt _ _ _ hh; omega
      · simp at hh; omega

theorem keyBlocks_count (h : ℕ → ℕ) (k j : ℕ) (tag : Bool) :
    (keyBlocks h k).count (2*j+tag.toNat) =
      if j<k then (if tag then 1 else h j) else 0 := by
  induction k with
  | zero => simp [keyBlocks]
  | succ k ih =>
    rw [keyBlocks,List.count_append,List.count_append,ih,List.count_replicate]
    cases tag <;> simp only [Bool.toNat_false,Bool.toNat_true,ite_true,Bool.false_eq_true,ite_false,
      Nat.add_zero,List.count_cons,List.count_nil,beq_iff_eq]
    all_goals by_cases e : j=k
    all_goals first | subst j; simp [show 2*k+1 ≠ 2*k by omega,show 2*k ≠ 2*k+1 by omega] | skip
    all_goals simp_all [show 2*k ≠ 2*j by omega,show 2*k+1 ≠ 2*j+1 by omega,
      show 2*k+1 ≠ 2*j by omega,show 2*k ≠ 2*j+1 by omega,show (j<k+1) ↔ j<k by omega]

theorem tagged_count (xs : List ℕ) (j : ℕ) (t u : Bool) :
    (xs.map (fun i => 2*i+t.toNat)).count (2*j+u.toNat) =
      if t=u then xs.count j else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.count_cons,ih]
    cases t <;> cases u <;> by_cases h : a=j <;> subst_vars <;>
      simp_all [show ∀ x y : ℕ, 2*x+1 ≠ 2*y by omega,show ∀ x y : ℕ, 2*x ≠ 2*y+1 by omega]

theorem taggedKeys_perm (xs : List ℕ) (k : ℕ) (bound : ∀ j ∈ xs, j < k) :
    ((xs.map (fun i => 2*i)) ++ (List.range k).map (fun i => 2*i+1)).Perm
      (keyBlocks (fun j => xs.count j) k) := by
  apply List.perm_iff_count.mpr
  intro a
  let j := a/2
  let u := decide (a%2=1)
  have he : a = 2*j+u.toNat := by
    dsimp [j,u]
    by_cases h : a%2=1 <;> simp [h] <;> omega
  rw [he,List.count_append,keyBlocks_count]
  change ((xs.map (fun i => 2*i+Bool.false.toNat)).count _ +
    ((List.range k).map (fun i => 2*i+Bool.true.toNat)).count _) = _
  rw [tagged_count,tagged_count,List.count_range]
  by_cases hj : j < k
  · cases u <;> simp [hj]
  · have hn := List.count_eq_zero_of_not_mem (fun h => hj (bound j h))
    cases u <;> simp [hj,hn]

def taggedPins {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (j : Fin (2^(w+1))) : Fin (w+1) → I :=
  if h : j.val < 2^w then Fin.cases zero (pins ⟨j.val,h⟩)
  else Fin.cases one (fun b => if (j.val-2^w).testBit b.val then one else zero)

theorem taggedPins_low {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (i : Fin (2^w)) : taggedPins w zero one pins (lowerHalf w i) = Fin.cases zero (pins i) := by
  simp [taggedPins,lowerHalf,i.isLt]

theorem taggedPins_high {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (i : Fin (2^w)) : taggedPins w zero one pins (upperHalf w i) =
      Fin.cases one (fun b => if i.val.testBit b.val then one else zero) := by
  simp [taggedPins,upperHalf]

def labelsOf {I : Type} (w : ℕ) (pins : Fin (2^w) → Fin w → I) (x : I → Bool) : List ℕ :=
  List.ofFn (fun i => wordValue w (x ∘ pins i))

theorem taggedRows_keys {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) :
    (List.ofFn (fun j => x ∘ taggedPins w zero one pins j)).map (wordValue (w+1)) =
    (labelsOf w pins x).map (fun j => 2*j) ++ (List.range (2^w)).map (fun j => 2*j+1) := by
  have he : List.ofFn (fun j : Fin (2^w) => j.val) = List.range (2^w) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [← he,List.map_ofFn,ofFn_cut (n := 2^w) (by rw [pow_succ]; omega)]
  apply congrArg₂ List.append
  · rw [labelsOf,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change wordValue (w+1) (x ∘ taggedPins w zero one pins (lowerHalf w i)) = _
    rw [taggedPins_low]
    simp [wordValue,Function.comp_def,hz]
  · rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change wordValue (w+1) (x ∘ taggedPins w zero one pins (upperHalf w i)) = _
    rw [taggedPins_high]
    have ht : (fun j : Fin w => x (if i.val.testBit j.val then one else zero)) =
        (fun j => i.val.testBit j.val) := by
      funext j
      cases i.val.testBit j.val <;> simp [hz,ho]
    simp [wordValue,Function.comp_apply,ho,ht,wordValue_bits w i.val i.isLt,Nat.add_comm]

def sortedKeys {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I) :
    BooleanNet I (Fin (2^(w+1)) × Fin (w+1)) :=
  radixNet (w+1) (w+1) zero (taggedPins w zero one pins) (List.ofFn (id : Fin (w+1) → _)).reverse

theorem sortedKeys_values {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) :
    (List.ofFn (fun j b => (sortedKeys w zero one pins).eval x (j,b))).map (wordValue (w+1)) =
      keyBlocks (fun j => (labelsOf w pins x).count j) (2^w) := by
  let bits := (List.ofFn (id : Fin (w+1) → _)).reverse
  let rows := List.ofFn (fun j => x ∘ taggedPins w zero one pins j)
  have hk : keyValue bits = wordValue (w+1) := funext (fun row => keyValue_bits (w+1) id row)
  rw [sortedKeys,radixNet_rows _ _ _ _ _ hz]
  change (radixOrder bits rows).map _ = _
  have hp := (radixOrder_perm bits rows).map (wordValue (w+1))
  have hr : rows.map (wordValue (w+1)) = _ := taggedRows_keys w zero one pins x hz ho
  rw [hr] at hp
  have hbound : ∀ j ∈ labelsOf w pins x, j < 2^w := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    apply wordValue_lt
  apply (hp.trans (taggedKeys_perm _ _ hbound)).eq_of_pairwise' _ (keyBlocks_sorted _ _)
  rw [List.pairwise_map]
  simpa only [hk] using radixOrder_sorted bits rows

theorem wordValue_zero (w : ℕ) : wordValue w (fun _ => false) = 0 := by simp [wordValue_sum]

theorem wordValue_low (w : ℕ) (data : Fin (w+1) → Bool) :
    wordValue (w+1) data % 2^w = wordValue w (data ∘ Fin.castSucc) := by
  have he : wordValue (w+1) data = wordValue w (data ∘ Fin.castSucc) +
      (data (Fin.last w)).toNat*2^w := by
    rw [wordValue_sum,Fin.sum_univ_castSucc,wordValue_sum]
    cases h : data (Fin.last w) <;> simp [Function.comp_apply,h]
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (wordValue_lt ..)]

def bumpWord {I : Type} (w : ℕ) (zero one tag : I) (pins : Fin w → I) : BooleanNet I (Fin w) :=
  (keep (addWords w pins (fun _ => zero) one)).seq <|
    (collect w (fun j => muxAt (.inl tag) (.inr j.castSucc) (.inl zero))).seq
      (.wires (fun j => (j,())))

theorem bumpWord_size {I : Type} (w : ℕ) (zero one tag : I) (pins : Fin w → I) :
    (bumpWord w zero one tag pins).size = 19*w := by
  simp [bumpWord,keep,size,addWords_size,collect_size,fun c a b => (gates_cost c a b).2.2.2.2]
  <;> ring

def nextCount (w : ℕ) (count : ℕ) (tag : Bool) : ℕ := if tag then 0 else (count+1)%2^w

theorem bumpWord_eval {I : Type} (w : ℕ) (zero one tag : I) (pins : Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) :
    wordValue w ((bumpWord w zero one tag pins).eval x) = nextCount w (wordValue w (x ∘ pins)) (x tag) := by
  let sumBits := (addWords w pins (fun _ => zero) one).eval x
  have hb (j) : (bumpWord w zero one tag pins).eval x j = (if x tag then false else sumBits j.castSucc) := by
    unfold bumpWord
    simp only [eval,Function.comp_apply,collect_eval,(gates_eval _ _ _ _).2.2.2.2,keep,
      Sum.elim_inl,Sum.elim_inr,id_eq,hz]
    rfl
  have hs := addWords_correct w pins (fun _ => zero) one x
  change wordValue (w+1) sumBits = wordValue w (x ∘ pins) + wordValue w (fun _ => x zero) + (x one).toNat at hs
  rw [hz,ho,wordValue_zero] at hs
  cases ht : x tag
  · have hf : (bumpWord w zero one tag pins).eval x = sumBits ∘ Fin.castSucc :=
      funext (fun j => by simpa [ht] using hb j)
    rw [hf,← wordValue_low,hs]
    simp [nextCount]
  · have hf : (bumpWord w zero one tag pins).eval x = (fun _ => false) :=
      funext (fun j => by simpa [ht] using hb j)
    rw [hf,wordValue_zero]
    rfl

def scanValues (w : ℕ) (a : ℕ) : List Bool → List (Bool × ℕ)
  | [] => []
  | t::ts => (t,a)::scanValues w (nextCount w a t) ts

/-- Annotate each sorted record with the counter before its tag is processed.
    A marker resets the counter before the following record. -/
def scanTags {I : Type} (w : ℕ) : (n : ℕ) → I → I → (Fin n → I) → (Fin w → I) →
    BooleanNet I (Fin n × Fin (w+1))
  | 0, _, _, _, _ => .wires (fun p => p.1.elim0)
  | n+1, zero, one, tags, start =>
    (keep (bumpWord w zero one (tags 0) start)).seq <|
      ((BooleanNet.wires (fun b : Fin (w+1) => Sum.inl (Fin.cases (tags 0) start b))).parallel
        (scanTags w n (.inl zero) (.inl one) (fun j => Sum.inl (tags j.succ)) (fun b => Sum.inr b))).seq
          (.wires (fun p => Fin.cases (.inl p.2) (fun j => .inr (j,p.2)) p.1))

theorem scanTags_size {I : Type} (w n : ℕ) (zero one : I) (tags : Fin n → I) (start : Fin w → I) :
    (scanTags w n zero one tags start).size = n*(19*w) := by
  induction n generalizing I with
  | zero => simp [scanTags,size]
  | succ n ih => simp [scanTags,keep,size,ih,bumpWord_size,Nat.succ_mul,Nat.add_comm]

def decodeTag (w : ℕ) (row : Fin (w+1) → Bool) : Bool × ℕ :=
  (row 0,wordValue w (fun j => row j.succ))

theorem scanTags_rows {I : Type} (w n : ℕ) (zero one : I) (tags : Fin n → I)
    (start : Fin w → I) (x : I → Bool) (hz : x zero = false) (ho : x one = true) :
    (List.ofFn (fun j b => (scanTags w n zero one tags start).eval x (j,b))).map (decodeTag w) =
      scanValues w (wordValue w (x ∘ start)) (List.ofFn (x ∘ tags)) := by
  induction n generalizing I with
  | zero => simp [scanValues]
  | succ n ih =>
    let state := Sum.elim x ((bumpWord w zero one (tags 0) start).eval x)
    rw [List.ofFn_succ,List.map_cons,List.ofFn_succ (f := x ∘ tags),scanValues]
    congr 1
    have h := ih (I := I ⊕ Fin w) (.inl zero) (.inl one) (fun j => .inl (tags j.succ)) (fun b => Sum.inr b)
      state hz ho
    change _ = scanValues w (nextCount w (wordValue w (x ∘ start)) (x (tags 0))) _ 
    rw [← bumpWord_eval w zero one (tags 0) start x hz ho]
    exact h

def markerHits (w a : ℕ) : List Bool → List ℕ
  | [] => []
  | t::ts => if t then a :: markerHits w 0 ts else markerHits w ((a+1)%2^w) ts

theorem scanValues_markers (w a : ℕ) (ts : List Bool) :
    ((scanValues w a ts).filter Prod.fst).map Prod.snd = markerHits w a ts := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [scanValues,nextCount,markerHits,ih]

theorem markerHits_group (w a c : ℕ) (rest : List Bool) (h : a+c < 2^w) :
    markerHits w a (List.replicate c false ++ true::rest) = (a+c)::markerHits w 0 rest := by
  induction c generalizing a with
  | zero => simp [markerHits]
  | succ c ih =>
    simp only [List.replicate_succ,List.cons_append,markerHits,Bool.false_eq_true,ite_false]
    rw [Nat.mod_eq_of_lt (by omega),ih _ (by omega)]
    congr 1 <;> omega

def flaggedBlocks (hist : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => flaggedBlocks hist k ++ (List.replicate (hist k) false ++ [true])

theorem keyBlocks_flags (hist : ℕ → ℕ) (k : ℕ) :
    (keyBlocks hist k).map (fun z => z.testBit 0) = flaggedBlocks hist k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [keyBlocks,List.map_append,ih,flaggedBlocks]
    simp [List.append_assoc,Nat.testBit_zero,Nat.add_mod]

theorem flags_yield_counts (w k : ℕ) (hist : ℕ → ℕ) (h : ∀ j < k, hist j < 2^w)
    (rest : List Bool) :
    markerHits w 0 (flaggedBlocks hist k ++ rest) =
      (List.range k).map hist ++ markerHits w 0 rest := by
  induction k generalizing rest with
  | zero => simp [flaggedBlocks]
  | succ k ih =>
    rw [flaggedBlocks,List.append_assoc,ih (fun j hj => h j (by omega))]
    simp only [List.append_assoc,List.singleton_append,markerHits_group w 0 (hist k) rest (by simpa using h k (by omega)),
      Nat.zero_add,List.range_succ,List.map_append,List.map_singleton]

theorem tag_is_low (w : ℕ) (row : Fin (w+1) → Bool) :
    (wordValue (w+1) row).testBit 0 = row 0 := by
  cases h : row 0 <;> simp [wordValue,h,Nat.testBit_zero,Nat.add_mod]

theorem sortedKeys_tags {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) :
    List.ofFn (fun j => (sortedKeys w zero one pins).eval x (j,0)) =
      flaggedBlocks (fun j => (labelsOf w pins x).count j) (2^w) := by
  have h := congrArg (List.map (fun z : ℕ => z.testBit 0)) (sortedKeys_values w zero one pins x hz ho)
  simpa only [List.map_map,List.map_ofFn,Function.comp_def,tag_is_low,keyBlocks_flags] using h

def histogramNet {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I) :
    BooleanNet I (Fin (2^w) × Fin (w+1)) :=
  (keep (sortedKeys w zero one pins)).seq <|
    (keep (scanTags (w+1) (2^(w+1)) (.inl zero) (.inl one) (fun j => .inr (j,0))
      (fun _ => .inl zero))).seq <|
    (splitBit (w+1) (w+2) (.inl (.inl zero)) 0 (fun j b => .inr (j,b))).seq
      (.wires (fun p => (upperHalf w p.1,p.2.succ)))

theorem mapped_split {w : ℕ} (xs : List (Fin (w+1) → Bool)) :
    (stableSplit (fun v => v 0) xs).map (decodeTag w) =
      stableSplit Prod.fst (xs.map (decodeTag w)) := by
  simp only [stableSplit,List.map_append,List.filter_map,decodeTag,Function.comp_def]

theorem scanValues_length (w a : ℕ) (ts : List Bool) : (scanValues w a ts).length = ts.length := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => simp [scanValues,ih]

theorem histogramNet_eval {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) (j : Fin (2^w)) :
    wordValue (w+1) (fun b => (histogramNet w zero one pins).eval x (j,b)) =
      (labelsOf w pins x).count j.val := by
  let N := 2^(w+1)
  let B := 2^w
  let hist := fun i => (labelsOf w pins x).count i
  let s₁ : I ⊕ (Fin N × Fin (w+1)) → Bool := Sum.elim x ((sortedKeys w zero one pins).eval x)
  let tags : Fin N → I ⊕ (Fin N × Fin (w+1)) := fun i => .inr (i,0)
  let scan := scanTags (w+1) N (Sum.inl zero) (Sum.inl one) tags (fun _ => Sum.inl zero)
  let s₂ := Sum.elim s₁ (scan.eval s₁)
  let scanRows := List.ofFn (fun i b => scan.eval s₁ (i,b))
  let pairs := scanValues (w+1) 0 (flaggedBlocks hist B)
  have ht : List.ofFn (s₁ ∘ tags) = flaggedBlocks hist B := sortedKeys_tags _ _ _ _ _ hz ho
  have hs : scanRows.map (decodeTag (w+1)) = pairs := by
    have h := scanTags_rows (w+1) N (Sum.inl zero) (Sum.inl one) tags (fun _ => Sum.inl zero)
      s₁ hz ho
    change _ = scanValues _ (wordValue _ (fun _ => x zero)) _ at h
    rw [hz,wordValue_zero,ht] at h
    exact h
  let finalRows := fun i b =>
    (splitBit (w+1) (w+2) (.inl (.inl zero)) 0 (fun i t => .inr (i,t))).eval s₂ (i,b)
  have hf : (List.ofFn finalRows).map (decodeTag (w+1)) = stableSplit Prod.fst pairs := by
    have ht' : List.ofFn finalRows = stableSplit (fun v => v 0) scanRows :=
      splitBit_rows _ _ _ _ _ s₂ hz
    rw [ht',mapped_split,hs]
  have hsmall : ∀ i < B, hist i < 2^(w+1) := by
    intro i _
    have hh := List.count_le_length (a := i) (l := labelsOf w pins x)
    simp only [labelsOf,List.length_ofFn] at hh
    change (labelsOf w pins x).count i < _
    have hp : 0 < 2^w := by positivity
    rw [pow_succ]
    unfold labelsOf
    omega
  have hmarks : (pairs.filter Prod.fst).map Prod.snd = (List.range B).map hist := by
    rw [show pairs = scanValues (w+1) 0 (flaggedBlocks hist B) from rfl,scanValues_markers]
    simpa [markerHits] using flags_yield_counts (w+1) B hist hsmall []
  have nmarks : (pairs.filter Prod.fst).length = B := by
    simpa using congrArg List.length hmarks
  have nall : pairs.length = N := by
    simpa [scanRows] using (congrArg List.length hs).symm
  have noff : (pairs.filter (fun p => !p.1)).length = B := by
    have h := List.length_eq_length_filter_add (l := pairs) Prod.fst
    have hn : N = B+B := by dsimp [N,B]; rw [pow_succ]; omega
    omega
  have hl : (((List.ofFn finalRows).map (decodeTag (w+1))).drop B).map Prod.snd =
      (List.range B).map hist := by
    rw [hf,stableSplit,← noff,List.drop_left,hmarks,noff]
  have hj : j.val < ((((List.ofFn finalRows).map (decodeTag (w+1))).drop B).map Prod.snd).length := by
    rw [hl,List.length_map,List.length_range]; exact j.isLt
  have he : ((((List.ofFn finalRows).map (decodeTag (w+1))).drop B).map Prod.snd)[j.val] = hist j.val := by
    have ht := congrArg (fun l : List ℕ => l[j.val]?) hl
    have hr : j.val < ((List.range B).map hist).length := by simpa only [List.length_map,List.length_range] using j.isLt
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hr] at ht
    simpa only [Option.some.injEq,List.getElem_map,List.getElem_range] using ht
  simp only [List.getElem_map,List.getElem_drop,List.getElem_ofFn,decodeTag] at he
  exact he

theorem histogramNet_size {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I) :
    (histogramNet w zero one pins).size = (w+1)*splitCost (w+1) (w+1) +
      2^(w+1)*(19*(w+1)) + splitCost (w+1) (w+2) := by
  simp [histogramNet,sortedKeys,size,keep,radixNet_size,scanTags_size,splitBit_size,Nat.add_assoc]

theorem splitCost_bound (d w : ℕ) : splitCost d w ≤ 2^d*(w+1)*80*(d+1)^2 := by
  unfold splitCost
  have hp := packCost_bound w d
  have hw : 2^d*w*(4*(d+1)+3) ≤ 2^d*(w+1)*(7*(d+1)^2) := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
    nlinarith [Nat.zero_le (d^2)]
  calc
    _ ≤ 2^d+2*(2^d*(w+1)*32*(d+1)^2)+2^d*(w+1)*(7*(d+1)^2) := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (2^d*w),Nat.zero_le (2^d*d),Nat.zero_le (2^d*d^2),
      Nat.zero_le (2^d*w*d),Nat.zero_le (2^d*w*d^2)]

theorem histogramNet_bound {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I) :
    (histogramNet w zero one pins).size ≤ 4000 * 2^w * (w+1)^4 := by
  rw [histogramNet_size]
  have h0 := Nat.mul_le_mul_left (w+1) (splitCost_bound (w+1) (w+1))
  have h1 := splitCost_bound (w+1) (w+2)
  apply (Nat.add_le_add (Nat.add_le_add_right h0 _) h1).trans
  rw [pow_succ (2:ℕ) w]
  generalize 2^w = b
  ring_nf
  gcongr <;> omega

def label (w : ℕ) (bits : Fin w → Bool) : Fin (2^w) :=
  ⟨wordValue w bits, wordValue_lt w bits⟩

theorem label_bits (w : ℕ) (j : Fin (2^w)) : label w (fun b => j.val.testBit b.val) = j :=
  Fin.ext (wordValue_bits w j j.isLt)

theorem bits_label (w : ℕ) (x : Fin w → Bool) (b : Fin w) :
    (label w x).val.testBit b.val = x b := by
  let unpack := fun (i : Fin (2^w)) (j : Fin w) => i.val.testBit j.val
  have right : Function.RightInverse unpack (label w) := label_bits w
  have card : Fintype.card (Fin w → Bool) = Fintype.card (Fin (2^w)) := by simp
  have inj : Function.Injective (label w) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨right.surjective,card⟩ |>.injective
  exact congrFun (inj (right (label w x))) b

theorem count_rows (n : ℕ) (f : Fin n → ℕ) (v : ℕ) :
    (List.ofFn f).count v = ∑ i, if f i = v then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    by_cases h : f 0 = v <;> simp [h,Nat.add_comm]

theorem histogram_counts {I : Type} (w : ℕ) (zero one : I) (pins : Fin (2^w) → Fin w → I)
    (x : I → Bool) (hz : x zero = false) (ho : x one = true) (j : Fin (2^w)) :
    (∑ b : Fin (w+1), if (histogramNet w zero one pins).eval x (j,b) then 2^b.val else 0) =
      ((Finset.univ : Finset (Fin (2^w))).filter (fun i => label w (x ∘ pins i) = j)).card := by
  rw [← wordValue_sum,histogramNet_eval _ _ _ _ _ hz ho,labelsOf,count_rows]
  simp [label,Fin.ext_iff,Finset.sum_boole]

theorem histogramCircuit_zero {W : Type} [DecidableEq W] {k w : ℕ}
    (ops : List (RevGate W)) (out : Fin k → Fin w → W) (z : Fin k → unitary ℂ)
    (ψ : Ket W) (x : W → Bool) (h : ψ x = 0) :
    runCircuit (histogramCircuit ops out z) ψ x = 0 := by
  unfold histogramCircuit
  rw [run_append,compile_revRun,List.reverse_reverse,run_append,phaseCircuit_apply,
    compile_revRun,revRun_cancel,h,mul_zero]

/-- Realization on physical wires. Input indices may repeat, which permits padding
    a short batch with copies of the constant-zero label. -/
theorem diagonal_of_numbering {W : Type} [DecidableEq W] (w base : ℕ)
    (zero one : Fin base) (distinct : zero ≠ one)
    (pins : Fin (2^w) → Fin w → Fin base) (notOne : ∀ i b, pins i b ≠ one)
    (wire : ℕ → W) (z : (Fin w → Bool) → unitary ℂ)
    (inj : ∀ i < base + 4000*2^w*(w+1)^4, ∀ j < base + 4000*2^w*(w+1)^4,
      wire i = wire j → i = j) :
    ∃ gates : List (Gate W), gates.countP Gate.isCnot ≤ 20*(2*(4000*2^w*(w+1)^4)+1) ∧
      (∀ (ψ : Ket W) (x : W → Bool), ψ x = 0 → runCircuit gates ψ x = 0) ∧
      ∀ (ψ : Ket W) (x : W → Bool), x (wire zero) = false → x (wire one) = false →
        (∀ i, base ≤ i → i < base + 4000*2^w*(w+1)^4 → x (wire i) = false) →
        runCircuit gates ψ x = (∏ j, (z (fun b => x (wire (pins j b))) : ℂ))*ψ x := by
  let net := histogramNet w zero one pins
  let cap := 4000*2^w*(w+1)^4
  have small : net.size ≤ cap := histogramNet_bound _ _ _ _
  have inj' : ∀ i < base+net.size, ∀ j < base+net.size, wire i = wire j → i = j :=
    fun i hi j hj => inj i (by change i < base+cap; omega) j (by change j < base+cap; omega)
  obtain ⟨ops, cost, correct⟩ := compile_net net Fin.val base Fin.isLt wire inj'
  let out := fun j b => wire (net.outputWires Fin.val base (j,b))
  let phases := fun j : Fin (2^w) => z (fun b => j.val.testBit b.val)
  let full := RevGate.invert (wire one) :: ops
  refine ⟨histogramCircuit full out phases, (histogramCircuit_cost ..).trans ?_,
    histogramCircuit_zero full out phases,?_⟩
  · apply Nat.mul_le_mul_left
    change ops.length+1 ≤ 2*cap+1
    omega
  · intro ψ x hzero hone clean
    let y := (RevGate.invert (wire one)).act x
    have hdiff (i : Fin base) (h : i ≠ one) : wire i ≠ wire one := fun he =>
      h (Fin.ext (inj' _ (by have := i.isLt; omega) _ (by have := one.isLt; omega) he))
    have unflipped (i : Fin base) (h : i ≠ one) : y (wire i) = x (wire i) := by
      simp [y,RevGate.act,Function.update_of_ne (hdiff i h)]
    have init : ∀ i, base ≤ i → i < base+net.size → y (wire i) = false := by
      intro i hi hi'
      have hne : wire i ≠ wire one := fun he => by
        have he' := inj' _ hi' _ (by have := one.isLt; omega) he
        have := one.isLt
        omega
      simpa [y,RevGate.act,Function.update_of_ne hne] using
        clean i hi (by change i < base+cap; omega)
    let input : Fin base → Bool := fun i => y (wire i)
    have hz : input zero = false := (unflipped zero distinct).trans hzero
    have ho : input one = true := by simp [input,y,RevGate.act,hone]
    have bits (j b) : input (pins j b) = x (wire (pins j b)) := unflipped _ (notOne j b)
    let labels := fun j => label w (input ∘ pins j)
    have hc (j b) : revRun full x (out j b) = net.eval input (j,b) := correct y init _
    rw [histogramCircuit_action full out phases ψ x labels (fun j => by
      simp_rw [hc]
      exact histogram_counts w zero one pins input hz ho j)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have hb : (fun b : Fin w => (labels j).val.testBit b.val) =
        fun b => x (wire (pins j b)) := funext fun b => (bits_label w _ b).trans (bits j b)
    exact congrArg (fun v => (z v : ℂ)) hb

def scratchCount (w : ℕ) := 4000*2^w*(w+1)^4

noncomputable def batchWire (D : Type) [Fintype D] (w n : ℕ) : D ⊕ Fin (2+scratchCount w) :=
  if h : n < Fintype.card D then .inl ((Fintype.equivFin D).symm ⟨n,h⟩)
  else .inr ⟨(n-Fintype.card D) % (2+scratchCount w), Nat.mod_lt _ (by omega)⟩

theorem batchWire_inj (D : Type) [Fintype D] (w i j : ℕ)
    (hi : i < Fintype.card D+2+scratchCount w) (hj : j < Fintype.card D+2+scratchCount w)
    (h : batchWire D w i = batchWire D w j) : i = j := by
  unfold batchWire at h
  split at h <;> split at h
  · exact congrArg Fin.val ((Fintype.equivFin D).symm.injective (Sum.inl.inj h))
  · contradiction
  · contradiction
  · have he := congrArg Fin.val (Sum.inr.inj h)
    simp only at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega

theorem batchWire_aux (D : Type) [Fintype D] (w : ℕ)
    (x : D ⊕ Fin (2+scratchCount w) → Bool) (h : ∀ k, x (.inr k) = false)
    (n : ℕ) (hn : Fintype.card D ≤ n) : x (batchWire D w n) = false := by
  simp [batchWire,show ¬n < Fintype.card D by omega,h]

noncomputable def batchPin {D : Type} [Fintype D] (p : Option D) : Fin (Fintype.card D+2) :=
  match p with
  | none => ⟨Fintype.card D, by omega⟩
  | some q => ⟨(Fintype.equivFin D q).val, by have := (Fintype.equivFin D q).isLt; omega⟩

theorem batchPin_eval {D : Type} [Fintype D] (w : ℕ) (p : Option D)
    (x : D ⊕ Fin (2+scratchCount w) → Bool) (h : ∀ k, x (.inr k) = false) :
    x (batchWire D w (batchPin p)) = p.elim false (fun q => x (.inl q)) := by
  cases p with
  | none => exact batchWire_aux D w x h _ (le_refl _)
  | some q => simp [batchPin,batchWire,(Fintype.equivFin D q).isLt]

theorem padded_phase {D : Type} [Fintype D] [DecidableEq D] (w : ℕ)
    (pins : Fin (2^w) → Fin w → Option D) (z : (Fin w → Bool) → unitary ℂ) :
    ∃ gates : List (Gate (D ⊕ Fin (2+scratchCount w))),
      gates.countP Gate.isCnot ≤ 20*(2*scratchCount w+1) ∧
      (∀ ψ x, ψ x = 0 → runCircuit gates ψ x = 0) ∧
      ∀ ψ x, (∀ k, x (.inr k) = false) →
        runCircuit gates ψ x = (∏ i, (z (fun b => (pins i b).elim false (fun q => x (.inl q))) : ℂ))*ψ x := by
  let base := Fintype.card D + 2
  let one : Fin base := ⟨Fintype.card D+1,by dsimp [base]; omega⟩
  have hne (p : Option D) : batchPin p ≠ one := by
    intro h
    have hv := congrArg Fin.val h
    cases p with
    | none => change Fintype.card D = Fintype.card D + 1 at hv; omega
    | some q =>
      change (Fintype.equivFin D q).val = Fintype.card D + 1 at hv
      have := (Fintype.equivFin D q).isLt
      omega
  obtain ⟨g,hcost,hs,hg⟩ := diagonal_of_numbering w base (batchPin (D := D) none) one
    (hne none) (fun i b => batchPin (pins i b)) (fun i b => hne _) (batchWire D w) z
    (fun i hi j hj => batchWire_inj D w i j hi hj)
  refine ⟨g,hcost,hs,?_⟩
  intro ψ x clean
  rw [hg ψ x (batchWire_aux D w x clean _ (le_refl _))
    (batchWire_aux D w x clean _ (Nat.le_succ _))
    (fun i hi _ => batchWire_aux D w x clean i (by dsimp [base] at hi; omega))]
  simp_rw [batchPin_eval w _ x clean]

def extendClean {D : Type} (a : ℕ) (f : Ket D) : Ket (D ⊕ Fin a) := fun x =>
  if ∀ k, x (.inr k) = false then f (x ∘ Sum.inl) else 0

def cleanDiagonal {D : Type} [DecidableEq D] {a : ℕ}
    (g : List (Gate (D ⊕ Fin a))) (phase : Ket D) : Prop :=
  ∀ f, runCircuit g (extendClean a f) = extendClean a (fun x => phase x * f x)

theorem cleanDiagonal_nil {D : Type} [DecidableEq D] (a : ℕ) :
    cleanDiagonal (a := a) (D := D) [] (fun _ => 1) := by
  intro f
  simp [runCircuit]

theorem cleanDiagonal_append {D : Type} [DecidableEq D] {a : ℕ}
    {g h : List (Gate (D ⊕ Fin a))} {u v : Ket D}
    (hg : cleanDiagonal g u) (hh : cleanDiagonal h v) :
    cleanDiagonal (g++h) (fun x => u x * v x) := by
  intro f
  rw [run_append,hg,hh]
  congr 1
  funext x
  ring

theorem padded_clean {D : Type} [Fintype D] [DecidableEq D] (w : ℕ)
    (pins : Fin (2^w) → Fin w → Option D) (z : (Fin w → Bool) → unitary ℂ) :
    ∃ g : List (Gate (D ⊕ Fin (2+scratchCount w))), g.countP Gate.isCnot ≤ 20*(2*scratchCount w+1) ∧
      cleanDiagonal g (fun x => ∏ i, (z (fun b => (pins i b).elim false x) : ℂ)) := by
  obtain ⟨g,c,hzero,h⟩ := padded_phase w pins z
  refine ⟨g,c,fun f => funext fun x => ?_⟩
  by_cases hc : ∀ k, x (.inr k) = false
  · simp [h _ _ hc,extendClean,hc,Function.comp_def]
  · rw [hzero _ _ (by simp [extendClean,hc])]
    simp [extendClean,hc]

theorem diagonal_product {D : Type} [DecidableEq D] {a : ℕ} (n cost : ℕ) (p : Fin n → Ket D)
    (build : ∀ i, ∃ g : List (Gate (D ⊕ Fin a)), g.countP Gate.isCnot ≤ cost ∧ cleanDiagonal g (p i)) :
    ∃ g : List (Gate (D ⊕ Fin a)), g.countP Gate.isCnot ≤ n*cost ∧
      cleanDiagonal g (fun x => ∏ i, p i x) := by
  induction n with
  | zero => exact ⟨[],by simp,by simpa using cleanDiagonal_nil (D := D) a⟩
  | succ n ih =>
    obtain ⟨g,c,h⟩ := build 0
    obtain ⟨gs,cs,hs⟩ := ih (fun i => p i.succ) (fun i => build i.succ)
    refine ⟨g++gs,?_,?_⟩
    · rw [List.countP_append,Nat.succ_mul]; omega
    · simpa only [Fin.prod_univ_succ] using cleanDiagonal_append h hs

noncomputable def scalarMatrix (z : unitary ℂ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun _ => (z : ℂ)), Matrix.diagonal_mem_unitary.mpr
    (Pi.mem_unitary_iff.mpr (fun _ => z.property))⟩

theorem scalar_apply {W : Type} [DecidableEq W] (q : W) (z : unitary ℂ) (ψ : Ket W) (x : W → Bool) :
    (Gate.single q (scalarMatrix z)).apply ψ x = (z : ℂ)*ψ x := by
  change (∑ b : Bool, Matrix.diagonal _ (x q) b * ψ (Function.update x q b)) = _
  rw [Fintype.sum_eq_single (x q)]
  · simp [Function.update_eq_self]
  · intro b hb
    simp [Matrix.diagonal_apply_ne _ hb.symm]

theorem scalar_clean {D : Type} [DecidableEq D] {a : ℕ} (q : D ⊕ Fin a) (z : unitary ℂ) :
    cleanDiagonal [Gate.single q (scalarMatrix z)] (fun _ => (z : ℂ)) := by
  intro f
  funext x
  change (Gate.single q (scalarMatrix z)).apply _ x = _
  rw [scalar_apply]
  unfold extendClean
  split <;> simp

theorem prod_padded (r n : ℕ) (hn : r ≤ n) (f : Fin r → ℂ) :
    (∏ i : Fin n, if h : i.val < r then f ⟨i,h⟩ else 1) = ∏ i, f i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Fin.prod_univ_add]
  simp

def slabPin (w r k : ℕ) (j : Fin k) (i : Fin (2^w)) (b : Fin w) : Option (Fin r × Fin w) :=
  let t := (finProdFinEquiv (j,i)).val
  if h : t < r then some (⟨t,h⟩,b) else none

theorem slab_product (w r k : ℕ) (h : r ≤ k*2^w)
    (z : (Fin w → Bool) → unitary ℂ) (hz : z (fun _ => false) = 1) (x : (Fin r × Fin w) → Bool) :
    (∏ j : Fin k, ∏ i : Fin (2^w),
      (z (fun b => (slabPin w r k j i b).elim false x) : ℂ)) =
      ∏ i : Fin r, (z (fun b => x (i,b)) : ℂ) := by
  let f := fun i : Fin r => (z (fun b => x (i,b)) : ℂ)
  let F := fun t : Fin (k*2^w) => if ht : t.val < r then f ⟨t.val,ht⟩ else 1
  calc
    _ = ∏ j : Fin k, ∏ i : Fin (2^w), F (finProdFinEquiv (j,i)) := by
      apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      intro i _
      by_cases ht : (finProdFinEquiv (j,i)).val < r
      · simp only [slabPin,F,f,dif_pos ht,Option.elim_some]
      · simp only [slabPin,F,f,dif_neg ht,Option.elim_none,hz,OneMemClass.coe_one]
    _ = ∏ i : Fin (k*2^w), F i := by
      exact (Fintype.prod_prod_type (fun ij : Fin k × Fin (2^w) => F (finProdFinEquiv ij))).symm.trans (finProdFinEquiv.prod_comp F)
    _ = _ := prod_padded r _ h f

theorem all_copy_phase (w r : ℕ) (z : (Fin w → Bool) → unitary ℂ) :
    ∃ g : List (Gate (Wire w r (2+scratchCount w))),
      g.countP Gate.isCnot ≤ 160020*(w+1)^4*(r+2^w) ∧
      cleanDiagonal g (fun x => ∏ i : Fin r, (z (fun b => x (i,b)) : ℂ)) := by
  let B := 2^w
  let k := r/B+1
  let u := z (fun _ => false)
  let v := fun b => z b * u⁻¹
  have hv : v (fun _ => false) = 1 := by simp [v,u]
  have bp : 0 < B := by dsimp [B]; positivity
  have kr : r ≤ k*B := by
    dsimp [k]
    have hm := Nat.mod_lt r bp
    have hd := Nat.mod_add_div r B
    rw [Nat.succ_mul,Nat.mul_comm (r/B) B]
    omega
  let p := fun (j : Fin k) (x : (Fin r × Fin w) → Bool) =>
    ∏ i : Fin (2^w), (v (fun b => (slabPin w r k j i b).elim false x) : ℂ)
  obtain ⟨g,c,hg⟩ := diagonal_product (a := 2+scratchCount w) k (20*(2*scratchCount w+1)) p
    (fun j => padded_clean w (slabPin w r k j) v)
  let q : Wire w r (2+scratchCount w) := .inr ⟨0, by omega⟩
  refine ⟨g++[Gate.single q (scalarMatrix (u^r))],?_,?_⟩
  · simpa only [List.countP_append,List.countP_cons,List.countP_nil,Gate.isCnot,reduceIte,
      Bool.false_eq_true,ite_false,Nat.add_zero] using c.trans (show
        k*(20*(2*scratchCount w+1)) ≤ 160020*(w+1)^4*(r+B) by
          have hkb : k*B ≤ r+B := by
            dsimp [k]; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
          have h₁ : 1 ≤ B*(w+1)^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
          calc
            _ ≤ k*(160020*(w+1)^4*B) := by
              apply Nat.mul_le_mul_left
              change 20*(2*(4000*B*(w+1)^4)+1) ≤ _
              nlinarith
            _ = 160020*(w+1)^4*(k*B) := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hkb)
  · have he := cleanDiagonal_append hg (scalar_clean q (u^r))
    have eqp (x : Fin r × Fin w → Bool) :
        (∏ j, p j x) * ((u^r : unitary ℂ) : ℂ) = ∏ i : Fin r, (z (fun b => x (i,b)) : ℂ) := by
      rw [show (∏ j,p j x) = _ from slab_product w r k kr v hv x]
      change (∏ i : Fin r, ((z (fun b => x (i,b)) * u⁻¹ : unitary ℂ) : ℂ)) * _ = _
      rw [← SubmonoidClass.coe_finset_prod,← SubmonoidClass.coe_finset_prod]
      have hu : (∏ i : Fin r, z (fun b => x (i,b))*u⁻¹)*u^r = ∏ i : Fin r, z (fun b => x (i,b)) := by simp [Finset.prod_mul_distrib,mul_assoc]
      exact congrArg (fun a : unitary ℂ => (a : ℂ)) hu
    simpa only [eqp] using he

def tensorFun {m r : ℕ} (f : Fin r → Ket (Fin m)) : Ket (Fin r × Fin m) :=
  fun x => ∏ i, f i (fun b => x (i,b))

theorem one_row {m r a : ℕ} (j : Fin r) (q : Fin m) (U : Matrix.unitaryGroup Bool ℂ)
    (f : Fin r → Ket (Fin m)) :
    (Gate.single (Sum.inl (j,q) : Wire m r a) U).apply (extendClean a (tensorFun f)) =
      extendClean a (tensorFun (Function.update f j ((Gate.single q U).apply (f j)))) := by
  classical
  funext x
  let row := fun (i : Fin r) (b : Fin m) => x (.inl (i,b))
  let rest := ∏ i ∈ Finset.univ.erase j, f i (row i)
  let u := fun b => Function.update x (.inl (j,q)) b
  have anc (b : Bool) (k : Fin a) : u b (.inr k) = x (.inr k) := by simp [u]
  by_cases clean : ∀ k, x (.inr k) = false
  · have restEq (b : Bool) : extendClean a (tensorFun f) (u b) =
        f j (Function.update (row j) q b)*rest := by
      have hc : ∀ k, u b (.inr k) = false := fun k => (anc b k).trans (clean k)
      simp only [extendClean,hc,implies_true,ite_true,tensorFun,Function.comp_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · congr 1
        funext t
        by_cases h : t = q <;> simp [u,row,h,Function.update_apply]
      · apply Finset.prod_congr rfl
        intro i hi
        have hn := (Finset.mem_erase.mp hi).1
        simp [u,row,Function.update_apply,hn]
    have rhs : extendClean a (tensorFun (Function.update f j ((Gate.single q U).apply (f j)))) x =
        (Gate.single q U).apply (f j) (row j)*rest := by
      simp only [extendClean,clean,implies_true,ite_true,tensorFun,Function.comp_apply]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [rhs]
    change (∑ b : Bool, U.val (x (.inl (j,q))) b * extendClean a (tensorFun f) (u b)) = _
    simp_rw [restEq,← mul_assoc]
    rw [← Finset.sum_mul]
    rfl
  · have dirty (b : Bool) : ¬∀ k, u b (.inr k) = false := by simpa only [anc] using clean
    change (∑ b : Bool, U.val (x (.inl (j,q))) b * extendClean a (tensorFun f) (u b)) = _
    simp [extendClean,dirty,clean]

theorem row_gates {m r a : ℕ} (q : Fin m) (U : Matrix.unitaryGroup Bool ℂ) (f : Ket (Fin m)) :
    ∃ g : List (Gate (Wire m r a)), g.countP Gate.isCnot = 0 ∧
      runCircuit g (extendClean a (tensorFun (fun _ => f))) =
        extendClean a (tensorFun (fun _ => (Gate.single q U).apply f)) := by
  classical
  let F := fun (n : ℕ) (i : Fin r) => if i.val < n then (Gate.single q U).apply f else f
  have build (n : ℕ) (hn : n ≤ r) :
      ∃ g : List (Gate (Wire m r a)), g.countP Gate.isCnot = 0 ∧
        runCircuit g (extendClean a (tensorFun (fun _ => f))) = extendClean a (tensorFun (F n)) := by
    induction n with
    | zero => exact ⟨[],rfl,by simp [F,runCircuit]⟩
    | succ n ih =>
      obtain ⟨g,c,hg⟩ := ih (by omega)
      let j : Fin r := ⟨n,by omega⟩
      refine ⟨g++[.single (.inl (j,q)) U],by simp [Gate.isCnot,c],?_⟩
      rw [run_append,hg]
      change (Gate.single (Sum.inl (j,q) : Wire m r a) U).apply _ = _
      rw [one_row]
      congr 2
      funext i
      by_cases h : i = j
      · subst i
        simp [F,j]
      · have hn' : i.val ≠ n := fun e => h (Fin.ext e)
        simp only [Function.update_of_ne h,F]
        by_cases hi : i.val < n <;> simp [hi,show i.val < n+1 ↔ i.val < n by omega]
  simpa [F] using build r (le_refl r)

theorem phase_tensor (m r : ℕ) (z : (Fin m → Bool) → unitary ℂ) (f : Ket (Fin m)) :
    ∃ g : List (Gate (Wire m r (2+scratchCount m))),
      g.countP Gate.isCnot ≤ 160020*(m+1)^4*(r+2^m) ∧
      runCircuit g (extendClean _ (tensorFun (fun _ => f))) =
        extendClean _ (tensorFun (fun _ x => (z x : ℂ)*f x)) := by
  obtain ⟨g,c,h⟩ := all_copy_phase m r z
  refine ⟨g,c,?_⟩
  rw [h]
  apply congrArg (extendClean _)
  funext x
  simp [tensorFun,Finset.prod_mul_distrib]

noncomputable def phaseOf (z : ℂ) : unitary ℂ := by
  by_cases h : z = 0
  · exact 1
  · let c := z / (‖z‖ : ℂ)
    have hc : ‖c‖ = 1 := by simp [c,norm_div,h,Real.norm_eq_abs,abs_of_nonneg]
    have he : c * star c = 1 := by
      change c * (starRingEnd ℂ) c = 1
      rw [Complex.mul_conj']
      simp [hc]
    exact ⟨c,Unitary.mem_iff.mpr ⟨(mul_comm ..).trans he,he⟩⟩

theorem phaseOf_mul (z : ℂ) : (phaseOf z : ℂ)*(‖z‖ : ℂ) = z := by
  by_cases h : z = 0
  · simp [h]
  · simp [phaseOf,h,div_mul_cancel₀,show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h]

noncomputable def pairValue {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) : ℂ :=
  ⟨‖f (Function.update x q false)‖, ‖f (Function.update x q true)‖⟩

noncomputable def collapse {m : ℕ} (q : Fin m) (f : Ket (Fin m)) : Ket (Fin m) :=
  fun x => if x q then 0 else (‖pairValue q f x‖ : ℂ)

noncomputable def splitPhase {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) : unitary ℂ :=
  phaseOf (if x q then (starRingEnd ℂ) (pairValue q f x) else pairValue q f x)

noncomputable def finishPhase {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) : unitary ℂ :=
  phaseOf (if x q then f x / Complex.I else f x)

theorem pairValue_update {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) (b : Bool) :
    pairValue q f (Function.update x q b) = pairValue q f x := by simp [pairValue]

theorem had_collapse {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) :
    (Gate.single q hadMatrix).apply (collapse q f) x = hadFactor*(‖pairValue q f x‖ : ℂ) := by
  simp [had_apply,collapse,pairValue_update]

theorem middle_split {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) :
    (splitPhase q f x : ℂ) * (Gate.single q hadMatrix).apply (collapse q f) x =
      hadFactor * (if x q then (starRingEnd ℂ) (pairValue q f x) else pairValue q f x) := by
  rw [had_collapse,mul_left_comm]
  congr 1
  unfold splitPhase
  cases h : x q with
  | false => simp [phaseOf_mul]
  | true => simpa only [ite_true,Complex.norm_conj] using phaseOf_mul ((starRingEnd ℂ) (pairValue q f x))

theorem split_one_row {m : ℕ} (q : Fin m) (f : Ket (Fin m)) (x : Fin m → Bool) :
    (finishPhase q f x : ℂ) * (Gate.single q hadMatrix).apply
      (fun y => (splitPhase q f y : ℂ)*(Gate.single q hadMatrix).apply (collapse q f) y) x = f x := by
  simp_rw [middle_split]
  rw [had_apply]
  simp only [Function.update_self,pairValue_update,Bool.false_eq_true,ite_false,ite_true]
  let c := pairValue q f x
  have hs : hadFactor*(hadFactor*c) + hadFactor*(hadFactor*((starRingEnd ℂ) c)) = (c.re : ℂ) := by
    rw [show hadFactor*(hadFactor*c) + hadFactor*(hadFactor*((starRingEnd ℂ) c)) =
      hadFactor^2*(c+(starRingEnd ℂ) c) by ring,hadFactor_sq,Complex.add_conj]
    push_cast
    ring
  have hd : hadFactor*(hadFactor*c) + -hadFactor*(hadFactor*((starRingEnd ℂ) c)) = (c.im : ℂ)*Complex.I := by
    rw [show hadFactor*(hadFactor*c) + -hadFactor*(hadFactor*((starRingEnd ℂ) c)) =
      hadFactor^2*(c-(starRingEnd ℂ) c) by ring,hadFactor_sq,Complex.sub_conj]
    push_cast
    ring
  have hself (b : Bool) (hb : x q = b) : Function.update x q b = x := by
    subst b; exact Function.update_eq_self q x
  cases hb : x q with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [← show c = pairValue q f x from rfl,hs]
    change (phaseOf (if x q then f x / Complex.I else f x) : ℂ) * (‖f (Function.update x q false)‖ : ℂ) = _
    rw [hb,if_neg (by decide),hself _ hb,phaseOf_mul]
  | true =>
    simp only [ite_true]
    rw [← show c = pairValue q f x from rfl,hd]
    change (phaseOf (if x q then f x / Complex.I else f x) : ℂ) * ((‖f (Function.update x q true)‖ : ℂ)*Complex.I) = _
    rw [hb,if_pos rfl,hself _ hb,← mul_assoc]
    have hnorm : ‖f x / Complex.I‖ = ‖f x‖ := by simp [norm_div]
    rw [← hnorm,phaseOf_mul,div_mul_cancel₀ _ Complex.I_ne_zero]

def toggleEquiv {m : ℕ} (q : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun x := Function.update x q (!(x q))
  invFun x := Function.update x q (!(x q))
  left_inv x := by simp [Function.update_eq_self]
  right_inv x := by simp [Function.update_eq_self]

theorem collapse_mass {m : ℕ} (q : Fin m) (f : Ket (Fin m)) :
    (∑ x, Complex.normSq (collapse q f x)) = ∑ x, Complex.normSq (f x) := by
  classical
  let A := fun x : Fin m → Bool => if x q then 0 else Complex.normSq (f x)
  let B := fun x : Fin m → Bool => if x q then Complex.normSq (f x) else 0
  have h (x : Fin m → Bool) : Complex.normSq (collapse q f x) = A x + B (toggleEquiv q x) := by
    cases hb : x q with
    | true => simp [collapse,A,B,toggleEquiv,hb]
    | false =>
      have hu : Function.update x q false = x := by rw [← hb]; exact Function.update_eq_self q x
      simp only [collapse,hb,Bool.false_eq_true,ite_false,Complex.normSq_ofReal,A,B,toggleEquiv,
        Equiv.coe_fn_mk,Bool.not_false,Function.update_self,ite_true]
      rw [← sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp [pairValue,hu,Complex.normSq_eq_norm_sq,pow_two]
  simp_rw [h]
  rw [Finset.sum_add_distrib,(toggleEquiv q).sum_comp B,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hb : x q <;> simp [A,B,hb]

def supportedBelow {m : ℕ} (n : ℕ) (f : Ket (Fin m)) : Prop :=
  ∀ x (q : Fin m), n ≤ q.val → x q = true → f x = 0

theorem collapse_support {m n : ℕ} (hn : n < m) (f : Ket (Fin m)) (h : supportedBelow (n+1) f) :
    supportedBelow n (collapse ⟨n,hn⟩ f) := by
  intro x q hq hx
  let t : Fin m := ⟨n,hn⟩
  by_cases he : q = t
  · subst q; change (if x t then 0 else _) = 0; rw [if_pos hx]
  · have hgt : n+1 ≤ q.val := by have hne : q.val ≠ n := fun hh => he (Fin.ext hh); omega
    have hz (b : Bool) : f (Function.update x t b) = 0 :=
      h _ q hgt (by simpa [Function.update_of_ne he] using hx)
    have hp : pairValue t f x = 0 := by apply Complex.ext <;> simp [pairValue,hz]
    change (if x t then 0 else (‖pairValue t f x‖ : ℂ)) = 0
    simp [hp]

theorem restore_row {m r : ℕ} (q : Fin m) (f : Ket (Fin m)) :
    ∃ g : List (Gate (Wire m r (2+scratchCount m))),
      g.countP Gate.isCnot ≤ 2*(160020*(m+1)^4*(r+2^m)) ∧
      runCircuit g (extendClean _ (tensorFun (fun _ => collapse q f))) =
        extendClean _ (tensorFun (fun _ => f)) := by
  let a := 2+scratchCount m
  let f₁ := (Gate.single q hadMatrix).apply (collapse q f)
  let f₂ := fun x => (splitPhase q f x : ℂ)*f₁ x
  let f₃ := (Gate.single q hadMatrix).apply f₂
  obtain ⟨g₁,c₁,h₁⟩ := row_gates (a := a) (r := r) q hadMatrix (collapse q f)
  obtain ⟨g₂,c₂,h₂⟩ := phase_tensor m r (splitPhase q f) f₁
  obtain ⟨g₃,c₃,h₃⟩ := row_gates (a := a) (r := r) q hadMatrix f₂
  obtain ⟨g₄,c₄,h₄⟩ := phase_tensor m r (finishPhase q f) f₃
  refine ⟨((g₁++g₂)++g₃)++g₄,by simp only [List.countP_append]; omega,?_⟩
  rw [run_append,run_append,run_append,h₁,h₂,h₃,h₄]
  have he : (fun x => (finishPhase q f x : ℂ)*f₃ x) = f := funext (split_one_row q f)
  rw [he]

theorem zero_tensor (m r a : ℕ) :
    extendClean a (tensorFun (fun _ : Fin r => zeroKet (Fin m))) = zeroKet (Wire m r a) := by
  classical
  funext x
  by_cases h : ∀ i, x i = false
  · simp [extendClean,zeroKet,tensorFun,h,Function.comp_def]
  · simp only [zeroKet,if_neg h]
    by_cases hc : ∀ k, x (.inr k) = false
    · simp only [extendClean,if_pos hc,tensorFun,Function.comp_apply]
      obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      cases i with
      | inl pair =>
        rcases pair with ⟨j,b⟩
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        unfold zeroKet
        rw [if_neg (fun he => hi (he b))]
      | inr k => exact (hi (hc k)).elim
    · simp [extendClean,hc]

theorem prepare_supported (m r n : ℕ) (hn : n ≤ m) (f : Ket (Fin m))
    (hf : ∑ x, Complex.normSq (f x) = 1) (hs : supportedBelow n f) :
    ∃ g : List (Gate (Wire m r (2+scratchCount m))),
      g.countP Gate.isCnot ≤ (2*n+1)*(160020*(m+1)^4*(r+2^m)) ∧
      runCircuit g (zeroKet _) = extendClean _ (tensorFun (fun _ => f)) := by
  classical
  induction n generalizing f with
  | zero =>
    let o : Fin m → Bool := fun _ => false
    have support (x : Fin m → Bool) (hx : x ≠ o) : f x = 0 := by
      have hh : ¬∀ q, x q = false := fun h => hx (funext h)
      obtain ⟨q,hq⟩ := Classical.not_forall.mp hh
      exact hs x q (Nat.zero_le _) (by cases hb : x q <;> simp_all)
    have hm : Complex.normSq (f o) = 1 := by
      rwa [Fintype.sum_eq_single o (fun x hx => by simp [support x hx])] at hf
    have hn' : ‖f o‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at hm; nlinarith [norm_nonneg (f o)]
    let u := phaseOf (f o)
    have hu : (u : ℂ) = f o := by simpa [u,hn'] using phaseOf_mul (f o)
    have he : (fun x => (u : ℂ)*zeroKet (Fin m) x) = f := by
      funext x
      by_cases hx : x = o
      · subst x; simp [zeroKet,o,hu]
      · have hh : ¬∀ q, x q = false := fun h => hx (funext h)
        simp [zeroKet,hh,support x hx]
    obtain ⟨g,c,hg⟩ := phase_tensor m r (fun _ => u) (zeroKet (Fin m))
    refine ⟨g,by simpa using c,?_⟩
    rw [zero_tensor,he] at hg
    exact hg
  | succ n ih =>
    let q : Fin m := ⟨n,by omega⟩
    obtain ⟨g,c,hg⟩ := ih (by omega) (collapse q f) ((collapse_mass q f).trans hf)
      (collapse_support (by omega) f hs)
    obtain ⟨t,c',ht⟩ := restore_row (r := r) q f
    refine ⟨g++t,?_,by rw [run_append,hg,ht]⟩
    rw [List.countP_append]
    calc
      _ ≤ (2*n+1)*(160020*(m+1)^4*(r+2^m)) + 2*(160020*(m+1)^4*(r+2^m)) := Nat.add_le_add c c'
      _ = _ := by ring

end BooleanNet

open BooleanNet in
theorem prepare_copies (m r : ℕ) (ψ : PureState m) :
    ∃ a : ℕ, ∃ g : List (Gate (Wire m r a)),
      runCircuit g (zeroKet _) = cleanCopyKet ψ r a ∧
      g.countP Gate.isCnot ≤ 320040*(m+1)^5*(r+2^m) := by
  obtain ⟨g,c,h⟩ := prepare_supported m r m (le_refl m) ψ.amplitude ψ.normalized
    (fun _ q hq _ => (Nat.not_le_of_gt q.isLt hq).elim)
  refine ⟨_,g,h,c.trans ?_⟩
  have hb : 2*m+1 ≤ 2*(m+1) := by omega
  calc
    _ ≤ (2*(m+1))*(160020*(m+1)^4*(r+2^m)) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

end QuantumMassProduction

open QuantumMassProduction in
theorem uniform_polynomial_amortized_cnot_cost :
    ∃ K d : ℕ, ∀ (m : ℕ) (ψ : PureState m),
      Filter.limsup (fun r : ℕ => cnotCost ψ (r + 1) / (↑(r + 1) : ℝ≥0∞)) Filter.atTop ≤
        ↑(K * (m + 1) ^ d) := by
  refine ⟨320041,5,?_⟩
  apply uniform_bound_of_circuits 320040 5
  intro m ψ
  refine ⟨320040*(m+1)^5*2^m,?_⟩
  intro r
  obtain ⟨a,g,h,c⟩ := prepare_copies m (r+1) ψ
  exact ⟨a,g,h,by simpa only [Nat.mul_add] using c⟩

