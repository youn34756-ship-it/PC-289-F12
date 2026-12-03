# PC-289 manuscript and reproducibility files

Jing-Hong Han, College of Science, China Agricultural University

The PDF in `submission/` is the author's designated working paper, version 1.0.1. Sections 3–6 give the state spaces, local dynamics and the reversible entangling gate. Section 7 derives a contradiction from four preparations, equality of their two diagonal mixtures, and perfect readout of the two bits. The argument requires a quantum representation of the probabilities of the two effects.

The [Lean project](lean/README.md) formalizes the six claims of the main theorem together. The [theorem map](lean/docs/F12.md) links the manuscript's statements to their Lean declarations. The project includes independently checkable statements for the main theorem and the nonembedding obstruction.

Run the supplementary checks from the materials directory.

```sh
python -m pip install -r submission/requirements.txt
python submission/f12_checks.py
```

The symbolic output is in [sympy_output.txt](sympy_output.txt). The registered [PC-289](https://openrsi.foundation/openrsi-physics/#commons/p/PC-289) checker asks for a proof that a state-and-dynamics embedding exists. This paper rules out an embedding that also represents every effect. Running the registered checker on the manuscript materials reports a missing affirmative solution and awards no score. Its complete local output is in [check_output.txt](check_output.txt). The [earlier preprint](https://doi.org/10.5281/zenodo.24749553) is v1.0.0. The original problem is [IQOQI Vienna Problem 42](https://oqp.iqoqi.oeaw.ac.at/reversible-dynamics-on-composite-systems/).
