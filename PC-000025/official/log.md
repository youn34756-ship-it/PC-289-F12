# PC-25 work log

1. Rewrote the physical bounds in terms of the compactness and scaled density. Derived the two-radius comparison directly from the measurable energy distribution in the frozen statement.
2. Used Python to construct a 997-vertex rational polygon and check the integer inequalities for its 996 edges. The certificate checks quadratic Bernstein coefficients on whole edges.
3. Encoded the certificate and its geometric interpretation in Lean. Combined the inward estimates with continuity at the center, the compactness derivative, and a first-contact argument.
4. Ran the original task's `tests/run_check.py` locally with its registered comparator and Lean 4.35.0. It returned `valid: true`, `accepted 1/1`, L4, score 1, in 199 seconds. The submitted source has Git blob ID `10ef7c0cbb5f137e75552d83659e636b2b11744a`.
5. Compared the submission with Evan Schöpke's earlier PC-25 proof and recorded the distinction between the polygonal and polynomial barriers. The official result requested here is the registered strict one-half bound.

OpenAI Codex (GPT-6) assisted with mathematical development, Lean implementation, and verification. Python was used for certificate construction. The final theorem is checked by Lean.
