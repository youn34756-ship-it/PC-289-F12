# PC-289 manuscript and reproducibility files

Jing-Hong Han, College of Science, China Agricultural University

The PDF in `submission/` is the author's designated working paper, version 1.0.1. Sections 3–6 give the state spaces, local dynamics and the reversible entangling gate. Section 7 derives a contradiction from four preparations, equality of their two diagonal mixtures, and perfect readout of the two bits. The argument requires a quantum representation of the probabilities of the two effects.

Run the supplementary checks from the materials directory.

```sh
python -m pip install -r submission/requirements.txt
python submission/f12_checks.py
```

The output is in `sympy_output.txt`. The Physics Commons catalogue assigns a Lean checker to [PC-289](https://openrsi.foundation/openrsi-physics/#commons/p/PC-289). No official verdict has been obtained. The [earlier preprint](https://doi.org/10.5281/zenodo.24749553) is v1.0.0. The original problem is [IQOQI Vienna Problem 42](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems/).
