# PC-000597 — A proposed counterexample to spin-multiplicity-independent relativistic Coulomb stability

**Public working proof — 2026-12-04.** AI-assisted mathematical investigation published by the repository owner. Independent expert review and Lean formal verification remain pending.

## Result

For every positive coupling alpha and every positive mixed-condition constant c, the proof constructs a finite nonmagnetic Coulomb system with q=N, equal positive nuclear charges Z=N/M, distinct nuclear positions, and a normalized smooth compactly supported antisymmetric wave function of strictly negative energy. The constraints alpha Z <= 2/pi and q alpha (pi alpha Z/2)^2 < c hold simultaneously. If correct, this negates the universal stability conjecture exactly as stated.

- [Complete mathematical proof](PROOF.md)
- [Audit and limitations](AUDIT.md)
- [Official problem PC-000597](https://openrsi.foundation/openrsi-physics/#commons/p/PC-000597)
- [AIM problem 1039](https://github.com/MColbrook/AIM/blob/main/problems/1039-a-coupling-bound-independent-of-spin-multiplicity-for-relativistic-matter.md)

## Verification status

The mathematical argument is presented for review; no Lean checker success, L3/L4 status, or official acceptance is claimed. The supplied official checker targets an affirmative theorem rather than its negation. The intended formal target is the negation of the unchanged official proposition. The bounded novelty search does not establish absolute priority.

The construction uses arbitrarily small positive real nuclear charges, expressly allowed by the original question; it does not assert instability for physical integer nuclear charges or fixed spin multiplicity.
