#!/usr/bin/env python3
"""Exact finite-dimensional checks accompanying the F12 working paper.

This script checks selected algebraic identities used in the manuscript.
It does NOT prove cone irreducibility, convex-composite validity, local
Tomography, or the general quantum non-embeddability theorem. Those are
proved analytically in the paper.
"""

import sympy as sp
from sympy import I, Matrix, eye, pi, sqrt, symbols, simplify
from sympy.physics.quantum import TensorProduct


def kron(a, b):
    return TensorProduct(a, b).doit()


def assert_zero(matrix, message):
    if any(sp.simplify(entry) != 0 for entry in matrix):
        raise AssertionError(message)


# ---------------------------------------------------------------------------
# 1. Four distinguished pure states of K = D^2 x D^2.
# Homogeneous real coordinates: (t, Re z, Im z, Re w, Im w).
# ---------------------------------------------------------------------------

def k_state(a, b):
    z = 2 * a - 1
    w = 2 * b - 1
    return Matrix([1, z, 0, w, 0])

k00 = k_state(0, 0)
k01 = k_state(0, 1)
k10 = k_state(1, 0)
k11 = k_state(1, 1)

assert_zero(k00 + k11 - k01 - k10,
            "The four K-states must satisfy the parallelogram identity.")

# First-outcome effects of two binary measurements on K.
eK = Matrix([[sp.Rational(1, 2), sp.Rational(1, 2), 0, 0, 0]])
fK = Matrix([[sp.Rational(1, 2), 0, 0, sp.Rational(1, 2), 0]])
expected = {
    (0, 0): (0, 0),
    (0, 1): (0, 1),
    (1, 0): (1, 0),
    (1, 1): (1, 1),
}
for a in (0, 1):
    for b in (0, 1):
        state = k_state(a, b)
        values = (sp.simplify((eK * state)[0]),
                  sp.simplify((fK * state)[0]))
        assert values == expected[(a, b)], (
            f"Incorrect deterministic effect values for k_{a}{b}: {values}"
        )

# ---------------------------------------------------------------------------
# 2. CNOT identities on the two internal qubits.
# ---------------------------------------------------------------------------
I2 = eye(2)
I4 = eye(4)
X = Matrix([[0, 1], [1, 0]])

CNOT = Matrix([
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
])

assert CNOT.T * CNOT == I4, "CNOT must be unitary (real orthogonal)."
assert CNOT**2 == I4, "CNOT must be an involution."
assert CNOT * I4 * CNOT.T == I4
assert CNOT * kron(X, I2) * CNOT.T == kron(X, X), (
    "CNOT must conjugate X tensor I to X tensor X."
)

# Product input |+> tensor |0> is sent to the Bell state |Phi+>.
plus = Matrix([1, 1]) / sqrt(2)
zero = Matrix([1, 0])
psi_in = kron(plus, zero)
psi_out = CNOT * psi_in
phi_plus = Matrix([1, 0, 0, 1]) / sqrt(2)
assert psi_out == phi_plus, "CNOT(|+>|0>) must equal |Phi+>."

# ---------------------------------------------------------------------------
# 3. A continuous unitary path from identity to CNOT.
# Since CNOT is a Hermitian involution, its +/- spectral projections are
# P_+=(I+CNOT)/2 and P_-=(I-CNOT)/2.
# U(t)=P_+ + exp(-i*pi*t) P_- is unitary for real t and U(1)=CNOT.
# ---------------------------------------------------------------------------
P_plus = (I4 + CNOT) / 2
P_minus = (I4 - CNOT) / 2
assert P_plus**2 == P_plus
assert P_minus**2 == P_minus
assert P_plus * P_minus == sp.zeros(4)
assert P_plus + P_minus == I4
assert P_plus - P_minus == CNOT

u = symbols("u", real=True)
Uu = P_plus + sp.exp(-I * pi * u) * P_minus
Uu_dag = P_plus + sp.exp(I * pi * u) * P_minus
assert_zero(Uu_dag * Uu - I4,
            "The proposed unitary path must be unitary for real parameter u.")
assert_zero((Uu.subs(u, 0) - I4), "The path must start at identity.")
assert_zero((Uu.subs(u, 1) - CNOT), "The path must end at CNOT.")

# ---------------------------------------------------------------------------
# 4. Real vector-space dimensions and Hermitian tensor-product basis.
# ---------------------------------------------------------------------------
I2 = eye(2)
Y = Matrix([[0, -I], [I, 0]])
Z = Matrix([[1, 0], [0, -1]])
paulis = [I2, X, Y, Z]
product_basis = [kron(p, q) for p in paulis for q in paulis]
flattened = Matrix.hstack(*[Matrix(m).reshape(16, 1) for m in product_basis])
assert flattened.rank() == 16, (
    "Pauli tensor products must form a real basis of Herm(4)."
)

dim_K = 5
dim_qubit = 4
dim_two_qubit = 16
dim_A = dim_K * dim_qubit
dim_B = dim_qubit
dim_AB = dim_K * dim_two_qubit
assert (dim_A, dim_B, dim_AB) == (20, 4, 80)
assert dim_AB == dim_A * dim_B

print("F12 exact algebraic checks: PASS")
print("Four-state affine identity: PASS")
print("Binary-measurement outcomes on the four selected preparations: PASS")
print("CNOT unitarity, involution, and Pauli conjugation: PASS")
print("Bell-state output: PASS")
print("Continuous unitary path endpoint and unitarity: PASS")
print("Real dimensions (K, A, B, AB):", dim_K, dim_A, dim_B, dim_AB)
print("Herm(4) Pauli-product basis rank:", flattened.rank())
print("Scope: symbolic checks only; analytic cone and embedding proofs are in the paper.")
