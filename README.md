# PC-000597 — A Lean-verified counterexample to spin-multiplicity-independent relativistic Coulomb stability

**Public working proof — 2026-12-04.** AI-assisted mathematical investigation published by the repository owner. The unconditional negative resolution has passed independent Lean CI. Independent expert review and official acceptance remain pending.

## Result

For every positive coupling alpha and every positive mixed-condition constant c, the proof constructs a finite nonmagnetic Coulomb system with q=N, equal positive nuclear charges Z=N/M, distinct nuclear positions, and a normalized smooth compactly supported antisymmetric wave function of strictly negative energy. The constraints alpha Z <= 2/pi and q alpha (pi alpha Z/2)^2 < c hold simultaneously. The formal theorem negates the supplied universal stability proposition.

- [Complete mathematical proof](PROOF.md)
- [Audit and limitations](AUDIT.md)
- [Lean verification record](LEAN_STATUS.md)
- [Verified source and reproduction instructions](lean/README.md)
- [Official problem PC-000597](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000597)
- [AIM problem 1039](https://github.com/MColbrook/AIM/blob/main/problems/1039-a-coupling-bound-independent-of-spin-multiplicity-for-relativistic-matter.md)

## Verification status

The unconditional theorem `pc597_refutation : ¬ StabilityClaim` passed `lake build` and independent `#print axioms` at [verified commit 1c830cc7bb17](https://github.com/youn34756-ship-it/PC-289-F12/tree/1c830cc7bb173aecaaee298b634547a5bc6825a5/PC-000597/lean). [Successful CI run 47337993655](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47337993655) audited 502 declarations and printed 244 dependency checks. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. See [LEAN_STATUS.md](LEAN_STATUS.md) for reproduction and scope. The supplied official checker targets the affirmative theorem rather than its negation; no official L3/L4 status or acceptance is claimed. The bounded novelty search does not establish absolute priority.

The construction uses arbitrarily small positive real nuclear charges, expressly allowed by the original question; it does not assert instability for physical integer nuclear charges or fixed spin multiplicity.

## Standalone submission

This dedicated submission branch uses the official root layout: `submission/Solution.lean`, `check_output.txt`, `log.md`, and `README.md`.

The standalone file passed [independent CI run 47339156395](https://github.com/youn34756-ship-it/PC-289-F12/actions/runs/47339156395). Reproduce from the branch root with `cd lean && lake build Solution && lake env lean ../submission/Solution.lean` using the pinned toolchain and Mathlib. The full CI transcript is in `check_output.txt`. The registered positive theorem and the proven negative theorem have different truth values; this is a negative solution submitted for review, not an official comparator pass.
