# PC-597 negative formalization — stage 1

Source draft, 2026-12-04. This is not a successful Lean verification.
The project pins the Lean and mathlib revisions recorded in the official problem package. The official definitions are retained, and the affirmative statement is represented as a proposition, not as a theorem with a placeholder proof. No changes are made to the official energy definition.

The stage-1 source provides the finite nuclear count construction, admissibility of zero magnetic potential, reduction of the exact stability proposition to a finite-system negative energy witness, scalar trial identity and sign of the pairing coefficient.

The essential analytic construction (trial orbitals, fixed-number correlated states, spin lift, Coulomb estimates, kinetic integral and nuclear-position averaging) remains to be formalized. In particular, UniformDiscreteCollapse is a named proposition, not a theorem or an axiom; refute_of_uniform_discrete_collapse is a conditional implication, not a proof of the unconditional negation.

To reproduce with the pinned toolchain:

```sh
cd PC-000597/lean
lake update
lake exe cache get
lake build
lake env lean CounterexampleCore.lean
```

Record the actual compiler exit status and printed axiom dependencies. Until then, all source files are unverified drafts. The official checker tests the positive proposition, so a negative target needs an appropriate separate review or checker.
