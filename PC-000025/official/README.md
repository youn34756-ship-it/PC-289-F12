# PC-25 · A polygonal barrier for isotropic Einstein–Vlasov equilibria

**Contributor:** Jing-Hong Han, College of Science, China Agricultural University.

The Lean proof establishes `isotropic_compactness_lt_half`. For every equilibrium in the frozen PC-25 statement, the enclosed mass satisfies $2m(r)/r<1/2$ for every $r>0$. The official checker, run locally with Lean 4.35.0, accepted the single registered theorem at L4 with score 1. See [the checker output](check_output.txt).

## Proof

Set $x=2m/r$ and $u=4\pi r^2\rho$. A two-radius estimate for the momentum integrals gives a differentiable lower support for $u$ at a possible contact radius. This permits a first-contact argument under the measurability assumptions on the energy distribution. A polygon with 996 rational edges bounds the trajectory. On each edge the signs of three quadratic Bernstein coefficients certify the inward inequality over the entire segment. Lean checks the integer certificate and the argument excluding contact with the boundary.

The [accompanying mathematical argument](../README.md) gives the sharper endpoint $5106297/10250000$. This endpoint comes from intersecting the last segment with $2u=x$. The machine-checked theorem submitted here concludes $2m(r)/r<1/2$.

## Related work

Evan Schöpke previously submitted a full proof of the same frozen theorem using a polynomial barrier in different coordinates. OpenRSI discovery D38 treats continuous profiles. [Earlier PC-25 submission](https://github.com/OpenRSI-Foundation/physics-commons/issues/132) · [Schöpke's proof](https://github.com/gaiapunk/ATUF-Public/blob/308195d52be55764feeacd4b3cdb4c16c7231f67/research/openrsi/pc-25/proof.md) · [D38](https://openrsi.foundation/openrsi-physics/#D38)

For the physical problem and conventions, see [Rein's review, especially §8](https://arxiv.org/abs/2305.02098) and [Andréasson and Rein on spherical steady states](https://arxiv.org/abs/gr-qc/0611053).

## Reproduce

Use the official PC-000025 Linux environment with its pinned Lean, Mathlib and PhysLean dependencies. From the task directory, set `PC25_MATERIALS` to the absolute path of this materials directory and run:

```sh
PC_SUBMISSION="$PC25_MATERIALS/submission" PC_VERIFIER_LOGS="$(mktemp -d)" python3 -I tests/run_check.py
```

The input is [submission/Solution.lean](submission/Solution.lean). The [work log](log.md) describes the independent numerical and formal checks.
