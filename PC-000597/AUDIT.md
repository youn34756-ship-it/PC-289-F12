# PC-597 audit record (2026-12-04)

- Original task: PC-000597.zip, instruction.md, environment/task/files/lean/Challenge.lean, tests/verifier/problem.yaml and check.py inspected.
- Mathematical target: universal affirmative stability for all positive real nuclear charges and all positive spin multiplicities. Counterexample proof uses alpha arbitrary, q=N, Z=N/M, A=0, smooth compactly supported normalized antisymmetric states. The existential quantifiers are negated by choosing alpha=c_0/2 and c=c_1.
- Fixed finite L is chosen first, then finite N, then finite M; the limits in the argument are not substituted for actual admissible parameters.
- Pair calculation: four-zero terms, two-zero direct/exchange/pair terms, odd-zero parity exclusions, and bounded all-excited terms exhaust the projected Coulomb matrix. The sign of the coefficient beta is explicit.
- Point nuclei: independence yields an exact finite-M expectation with (1-1/M) for the nuclear repulsion. Absolute continuity gives distinct positions almost surely. Every singular expectation is integrable.
- Formal definition: the variational kinetic infimum is bounded using scalar multiples of the smooth trial state. No alteration of the official definitions is needed mathematically.
- Formal checking: not run. The original comparator accepts only the affirmative theorem with an identical type, so it does not check counterexamples. Local Lean environment was not available in the inspected runtime. No claim of successful `lake build`, `#print axioms`, L3 or L4.
- Novelty: official GitHub issue queries for both spellings and selected repository searches returned no relevant solutions on 2026-12-04. Public literature/web searches were bounded; no claim of guaranteed priority. Related work is cited in PROOF.md.
- Review status: proof checked within this investigation, not independently reviewed. The result is a proposed negative resolution of the research question, not an official accepted solution.
