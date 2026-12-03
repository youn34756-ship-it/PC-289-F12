# A formal counterexample to the registered PC-289 conjecture

Both local systems are standard qubits. Their composite admits CNOT and full matrix transposition in the computational basis. Its states and reversible dynamics cannot be mapped into finite-dimensional complex quantum theory while preserving products and implementing every selected transformation by unitary conjugation. The obstruction uses ordered traces of three Pauli products and works in arbitrary target dimensions.

The [entry point submitted for recheck](../submission/Solution.lean) proves `PC289Proof.two_qubit_counterexample` in a standalone public model. Its four conclusions cover compact local dynamics, pure-state transitivity, correlation creation and non-embeddability. Both local systems are identical. The composite record also proves the product-state, product-effect and local-dynamics conditions.

The [package-based proof](PC289/Counterexample.lean) proves `PC289Proof.refutes_registered_PC289` against the definitions extracted from the exact registered task. The [verification record](verification.txt) gives the toolchain, hash and axioms. The checker registers only the affirmative theorem. A maintainer can independently review the disproof by rebuilding from the official task package.

## Reproduce the package-based result

Use the task package at Hugging Face revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9`. From this directory, with Lean 4.35.0 installed, run the following commands.

```sh
python prepare_official.py /path/to/PC-000289/tests/verifier/lean/Challenge.lean
python bundle.py .lake/exact/Solution.lean
lake exe cache get
lake env lean -j1 .lake/exact/Solution.lean
lake env lean -j1 ../submission/Solution.lean
```

The first command checks the SHA-256 of the task file and stages the auxiliary F12 lemmas from this repository. The second generates the full local proof file for the registered types. Its SHA-256 is `a4f1d0c18bc580a8569482a108af4805331252e0f4772d3e1b221d72126e34c1`. The public entry point can also be regenerated with `python bundle.py ../submission/Solution.lean --public`.

See the [mathematical proof in Chinese](proof.zh.md), [English review note](checker-review.md), [Physics Commons task package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks) and [original IQOQI problem](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems/).
