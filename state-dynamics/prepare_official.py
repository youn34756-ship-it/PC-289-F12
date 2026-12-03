"""Extract the unmodified definitions and the registered proposition from the local task."""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
if len(sys.argv) != 2:
    raise SystemExit("Pass the path to the task package's verifier/lean/Challenge.lean")
source = Path(sys.argv[1])
data = source.read_bytes()
if sha256(data).hexdigest() != "204f6d016a71b02fb2f0843b0dd6f1723d9ce645aaa483f26717d1b4e3b3529b":
    raise SystemExit("Unrecognized Challenge.lean revision")
definitions, signature = data.decode().split("open PC000289 in\ntheorem quantumEmbedding_of_reversibleCorrelation\n")
binders, conclusion = signature.split(" :\n    EmbedsIntoQuantum AB := by sorry")
if conclusion.strip():
    raise ValueError("Unexpected trailing declarations")
generated = definitions + "open PC000289 in\ndef RegisteredPC289Claim : Prop := ∀\n"
generated += binders + ",\n    EmbedsIntoQuantum AB\n"
(root / "PC289/Official.lean").write_text(generated, encoding="utf-8", newline="\n")

# The shared F12 lemmas were written for mathlib 4.36. Stage their 4.35
# equivalents inside this project's build directory, leaving the F12 repository intact.
support = root / ".lake/pc289-support/F12"
support.mkdir(parents=True, exist_ok=True)
for path in (root.parent / "lean/F12").glob("*.lean"):
    code = path.read_text(encoding="utf-8")
    if path.name == "Geometry.lean":
        code = code.replace(".isClosed_of_finiteDimensional", ".closed_of_finiteDimensional")
    if path.name == "Cones.lean":
        code = code.replace("exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl",
                            "exact (convex_convexHull ℝ ((S ∩ P) ∪ (S ∩ Q))) (subset_convexHull ℝ _ (Or.inl")
    (support / path.name).write_text(code, encoding="utf-8", newline="\n")
