# Lean verification status — PC-000597

2026-12-04. **Complete machine-verified negative resolution of the supplied stability proposition.**

- Verified proof commit: `1c830cc7bb173aecaaee298b634547a5bc6825a5`.
- [Successful GitHub Actions run 47337993655](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655).
- Lean 4.35.0, Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- `lake build`: successful (9049 jobs).
- Axiom audit: 502 declarations audited, all within the allowlist.
- Explicit print-axioms checks: 244 distinct declarations.
- Final independent Lean execution: successful.

## Unconditional final theorem

```lean
theorem pc597_refutation : ¬ StabilityClaim :=
  PC000597.refute_of_uniform_discrete_collapse PC000597.uniform_discrete_collapse
```

Both `PC000597.uniform_discrete_collapse` and `pc597_refutation` have exactly the permitted axiom dependencies:

```text
[propext, Classical.choice, Quot.sound]
```

The former premise UniformDiscreteCollapse is now proved, not assumed. The proof constructs the normalized spatial paired state, its smooth compactly supported orbitals and exact energy limits, selects finite negative-energy parameters, discretizes the background with atomless sampling of distinct finite point nuclei, and lifts to the official fermionic wave function and energy domain. It uses a coarse verified kinetic upper bound and a two-bump zero-integral orbital construction.

## Reproduce

From the verified commit, in PC-000597/lean, run:

```sh
lake build
lake env lean CounterexampleCore.lean
```

The last two print-axioms checks report the unconditional collapse theorem and the refutation. The full audit is also run by the repository workflow.

## Scope

The official supplied checker targets the affirmative proposition. Our result proves the negation of that proposition, not the affirmative theorem, and requires a separate negative-target checker or organizer review for official acceptance. This independent CI success is not an official PC verification level, peer review, or priority guarantee. Nuclear charges may be arbitrarily small positive real numbers and spin multiplicity may grow, exactly as permitted by the supplied statement.

## Standalone submission verification

`submission/Solution.lean` contains the unchanged official definitions and the complete negation proof. [Run 47339156395](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47339156395) successfully built `Solution` (9051 jobs), and its final `#print axioms pc597_refutation` reports `[propext, Classical.choice, Quot.sound]`. The independent modular audit also passed all 502 declarations. The full standalone verification transcript is in `check_output.txt`. This is not a verdict of the official affirmative-only comparator.
