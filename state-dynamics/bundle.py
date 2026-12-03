"""Emit the standalone counterexample file for checking with the task's Lean toolchain."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
out = Path(sys.argv[1])
public = "--public" in sys.argv[2:]
visited = set()
chunks = []
imports = set()
def include(module):
    if module in visited:
        return
    visited.add(module)
    if public and module == "PC289.Official":
        module = "PC289.PublicModel"
    src = root if module.startswith("PC289.") else root / ".lake/pc289-support"
    code = (src / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
    if public and module == "PC289.Counterexample":
        code = code.split("theorem refutes_registered_PC289", 1)[0] + """
theorem two_qubit_counterexample :
    HasCompactReversibles qubitSystem ∧ PureStateTransitive qubitSystem ∧
    CreatesCorrelations qubitComposite ∧ ¬ EmbedsIntoQuantum qubitComposite :=
  ⟨qubit_compact_group, qubit_pure_transitive, qubit_correlates, no_quantum_embedding⟩

end PC289Proof
"""
    for dependency in re.findall(r"^import ([\w.]+)$", code, re.M):
        if dependency.startswith(("F12.", "PC289.")):
            include(dependency)
        elif dependency.startswith("Mathlib."):
            imports.add(dependency)
        elif dependency != "Mathlib":
            raise ValueError(dependency)
    code = re.sub(r"^import [\w.]+\n", "", code, flags=re.M).strip()
    sections = sum(bool(re.fullmatch(r"(?:noncomputable )?section(?: \w+)?|namespace [\w.]+", s))
                   - bool(re.fullmatch(r"end(?: [\w.]+)?", s)) for s in code.splitlines())
    if sections not in (0, 1):
        raise ValueError(f"{module}: unexpected section balance {sections}")
    chunks.append(f"\n/- {module} -/\nsection\n{code}\n" + "end\n" * (sections + 1))

include("PC289.Counterexample")
theorem = "two_qubit_counterexample" if public else "refutes_registered_PC289"
chunks.append(f"\n#print axioms PC289Proof.{theorem}\n")
out.parent.mkdir(parents=True, exist_ok=True)
header = "".join(f"import {module}\n" for module in sorted(imports))
out.write_text(header + "".join(chunks), encoding="utf-8", newline="\n")
