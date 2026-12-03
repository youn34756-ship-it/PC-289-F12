# PC-307 work log

1. Started with a paper construction that groups equal labels before applying a diagonal phase. The first partial Lean file omitted the registered theorem and received no credit.
2. Proved exact reversible gate synthesis and built a NAND circuit compiler with explicit workspace and CNOT bounds. Formalized stable radix sorting, histogram counts, and phase application for batches of arbitrary bit width.
3. Proved correctness for padded batches, restoration of the clean ancillas, and exact preparation from pairs of complex amplitudes. Combined the finite-copy count with the limiting argument, including the zero-qubit case.
4. Ran the original task's `tests/run_check.py` in the pinned Lean 4.35.0 environment. The comparator accepted the registered theorem in 67 seconds. The [complete output](check_output.txt) records the result. The tested source has SHA-256 `74ea6e12b14766c1be2e9c8f0ceb88e95c6fe859d264976def89090dba472309`.
5. Compared the task's verifier files byte for byte against their Git blob identifiers from the downloaded dataset snapshot.
