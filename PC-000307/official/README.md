# PC-307 · Exact preparation of many copies with polynomial amortized CNOT cost

Jing-Hong Han, College of Science, China Agricultural University

For any normalized pure state on $m$ qubits, the circuit in `prepare_copies` prepares $r$ exact copies from the all-zero ket with at most $320040(m+1)^5(r+2^m)$ CNOTs. Every ancilla ends in the all-zero state. The registered theorem `uniform_polynomial_amortized_cnot_cost` takes $m$ fixed and the copy count to infinity. Its explicit witnesses are $K=320041$ and $d=5$, uniformly over the target state. The local run of the official checker returned L4 and full score. [Lean source](submission/Solution.lean) · [Checker output](check_output.txt)

## Construction

Batch the copies in groups of $2^m$. For each group, tag every computational-basis label and add one marker per possible label. A stable radix sort orders the data and markers, and a binary counter records each label's multiplicity on its marker. A second stable partition places the markers in label order. Phase gates on the count bits apply the desired phase once per occurrence of a label. Reversing the computation restores the workspace. The construction handles a short final group by zero padding and correcting the scalar phase.

To prepare a state, combine each pair of amplitudes on one target bit into a single amplitude of the same total squared norm. Reverse this reduction using two layers of Hadamards and two diagonal phase functions per bit. The proof counts the CNOTs after lowering the Boolean circuits to the allowed gates. The earlier [written argument](../README.md) uses bitonic sorting and gives a fourth-degree estimate. The checked radix-sort construction gives the fifth-degree estimate above.

## Reproduction

Use the PC-000307 Linux environment from revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9` of the official dataset. Set `PC307_MATERIALS` to the absolute path of this package. From the PC-000307 task directory, run the following command. [Official task dataset](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks)

```sh
PC_SUBMISSION="$PC307_MATERIALS/submission" PC_VERIFIER_LOGS="$(mktemp -d)" python3 -I tests/run_check.py
```

## Sources and tools

The result addresses the unrestricted-copy CNOT question in the Physics Commons model. Kretschmer studied quantum mass production in a finite-copy regime. Related sources include the original product-preparation question and later work on batched lookup circuits. [Kretschmer, TQC 2023](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TQC.2023.10) · [IQOQI Vienna, Problem 16](https://oqp.iqoqi.oeaw.ac.at/complexity-of-product-preparations/) · [Productionizing Quantum Mass Production](https://arxiv.org/abs/2506.00132)

OpenAI Codex (GPT-6) assisted with the construction, formalization, and local verification. [Work log](log.md)
