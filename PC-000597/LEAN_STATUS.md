# Lean verification status — PC-000597

2026-12-04. **Partial formalization only.**

## Last verified baseline

- Commit: `cffa559e6203fd1a0b8c50e960c1ec38cc4b1521`
- [GitHub Actions run 47314744031](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47314744031)
- Lean 4.35.0, pinned official Mathlib revision.
- `lake build`: successful (9049 jobs).
- `axiom-audit`: 41 declarations audited; all within the allowlist `propext, Classical.choice, Quot.sound`.
- Explicit `#print axioms`: 20 named auxiliary theorems depend only on those three axioms.

The verified declarations include finite nuclear charge selection, zero vector potential, logical reduction, spin-sign antisymmetry and density factorization, pointwise/integrated variational kinetic bounds, negative-expectation selection, background cancellation, and finite subdivision and particle-number selection.

## New source awaiting build results

- `227fa473e1f289c307bea7409f0fb318ea1dff4c`: inverse-square integral, coarse linear kinetic bound and kinetic finiteness, paired coefficient partition function and marginal weights.
- `39c5be1f439292e309d2b37e556d411fc08f4afa`: independent nuclear probability measure, coordinate marginals, almost-sure distinctness, integration of functions of one/two nuclear positions, self-energy correction.

The coarse bound replaces the optimized square-root upper estimate by `(2/pi)(normSq + derivativeForm)`, which still suffices because the average derivative form remains bounded for fixed subdivision as N tends to infinity, whereas the negative Coulomb coefficient grows without bound as subdivision increases.

## Open formal obligations

Construction of smooth orbitals and the scaled Coulomb integrals; actual normalized symmetrized tensor states and their one- and two-body matrix elements; evaluation of the limiting paired-state energy; full Fubini and integrability argument for discrete nuclear energy; construction of all official form-domain witnesses.

The verified theorem `refute_of_uniform_discrete_collapse` is an implication whose premise is the unproved analytic existence proposition `UniformDiscreteCollapse`. It does not constitute the unconditional negation of the official stability claim. The original checker accepts the affirmative claim only. No official verification level or expert acceptance is claimed.
