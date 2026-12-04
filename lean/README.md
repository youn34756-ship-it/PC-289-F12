# PC-597 negative formalization — verified

Verified on 2026-12-04 at commit `1c830cc7bb173aecaaee298b634547a5bc6825a5`.

The Lean and Mathlib revisions are pinned to those of the supplied problem package. Official definitions and the affirmative proposition are retained in OfficialDefinitions.lean. CounterexampleCore.lean proves the finite-system construction and its unconditional consequence:

```lean
theorem pc597_refutation : ¬ StabilityClaim :=
  PC000597.refute_of_uniform_discrete_collapse PC000597.uniform_discrete_collapse
```

Both final theorems depend only on propext, Classical.choice and Quot.sound. The [successful CI run](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655) built the entire project, ran the independent Lean execution and audited 502 declarations. The geometric construction uses two separated bumps and the kinetic estimate uses a coarse linear bound; these suffice for the exact official negative conclusion. The spin lift retains a positive normalization factor, which is permitted by the homogeneous official statement.

To reproduce with the pinned toolchain, check out the verified commit and run:

```sh
cd PC-000597/lean
lake update
lake exe cache get
lake build
lake env lean CounterexampleCore.lean
```

See [verification record](../LEAN_STATUS.md). The original official checker tests the positive proposition; no official comparator verdict or L3/L4 level is claimed.
