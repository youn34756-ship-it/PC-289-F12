# Verification log

Read the public Physics Commons PC-289 statement and IQOQI Vienna Problem 42. Compared the requirements to the construction and the explicit two-effect obstruction in the author's working paper. The public catalogue names a Lean statement. The official task files required authenticated dataset access, so the formal target and checker verdict remain unverified.

Verified each checksum in the supplied v1.0.1 source package. Compared the extracted text of its 15-page PDF with the author's designated revised PDF. The whitespace-normalized text matched. Preserved the author's separately supplied PDF byte for byte. Its SHA-256 is `3ac992893947647e65111cfa7ec081f239cb16fb5b019073d458a8fab53dfd3f`.

Ran `python submission/f12_checks.py` with Python 3.13.7 and SymPy 1.14.0. All reported algebraic checks passed. The initial isolated-mode invocation could not use the environment's user-installed dependencies. The ordinary invocation reproduced the accompanying output.

## Lean formalization

On 3 December 2026, Codex (GPT-6) formalized the manuscript's six main claims in Lean 4.36.0 with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The three normalized systems and their order units, local dynamics, tensor product, unrestricted effects, CNOT and nonembedding obstruction are explicit in the library. The verification commands are in [lean/README.md](lean/README.md). The manuscript theorem, Section 7 theorem and product-effect separation theorem each report only `propext`, `Classical.choice` and `Quot.sound`.

Retrieved all 19 files of the gated Physics Commons PC-289 package from Hugging Face at revision `d7cc5a3a65a28bb5ae9d34a018a42f370c3436a9` and verified their repository object hashes. The example and verifier copies of the challenge have the same SHA-256, `204f6d016a71b02fb2f0843b0dd6f1723d9ce645aaa483f26717d1b4e3b3529b`. The checker requests an affirmative state-and-dynamics theorem. The manuscript addresses a state-and-effect obstruction. Running `python3 -I <task>/tests/verifier/check.py submission` returned the [recorded response](check_output.txt) at the input-file check. It did not evaluate the manuscript proof. The official package is available under the dataset's access terms.
