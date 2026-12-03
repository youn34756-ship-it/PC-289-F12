# [PC-289] Challenge to the registered Lean verification direction

The registered theorem asks whether every composite satisfying the stated assumptions embeds into quantum theory with all selected reversible maps implemented by unitary conjugation. The published verifier registers only the affirmative theorem, `quantumEmbedding_of_reversibleCorrelation`. Please review the negative statement for this revision and consider registering a target for a disproof.

**Revision.** Hugging Face dataset `OpenPhysics-Bench/physics-commons-tasks`, commit `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`, task `PC-000289`. The verifier's `Challenge.lean` has SHA-256 `204f6d016a71b02fb2f0843b0dd6f1723d9ce645aaa483f26717d1b4e3b3529b`.

**Witness.** Both local systems are ordinary complex qubits with their unitary conjugations. The joint states are ordinary two-qubit densities. Take the joint group of invertible real-linear maps that preserve the set of these densities in both directions. It includes local unitary conjugations, CNOT, and the full matrix transpose in the computational basis. CNOT produces a Bell state from a product input.

**Obstruction.** A candidate embedding preserves products on all Hermitian inputs by linearity and spanning. Each selected joint transformation must preserve the ordered trace of the product of three image matrices. Full transpose applied to the three Pauli inputs on the first qubit forces its local ordered three-Pauli trace to vanish. Hence the joint ordered trace for the triple `XX, YY, ZZ` also vanishes. Inverse Bell conjugation transforms this triple into `ZI, -ZZ, IZ`. The resulting trace is strictly negative by positivity on the computational-basis projectors and injectivity. This contradiction allows arbitrary finite target dimensions.

**Proposed review target.** Keep the published definitions and take the negation of the full universally quantified type of `quantumEmbedding_of_reversibleCorrelation`. The proof declaration is `PC289Proof.refutes_registered_PC289`. Its model and the proof that the model meets the hypotheses are part of the formalization. This uses the state-and-dynamics embedding in the task package.

**Local verification.** The standalone file compiled with exit code 0 using Lean 4.35.0 (release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Lean reported exactly `propext`, `Classical.choice`, and `Quot.sound` for the final theorem. The reproducibly generated file has SHA-256 `a4f1d0c18bc580a8569482a108af4805331252e0f4772d3e1b221d72126e34c1`.

The current scoring target and the proposed negative target have opposite types. The submission form's negative-result category does not change the comparator configuration.
