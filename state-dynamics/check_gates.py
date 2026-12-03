"""Exact source-matrix checks for the PC-289 counterexample."""
from sympy import I, Matrix, Rational, diag, eye, kronecker_product as kron, sqrt, zeros


def check():
    identity = eye(2)
    x = Matrix([[0, 1], [1, 0]])
    y = Matrix([[0, -I], [I, 0]])
    z = diag(1, -1)
    h = (x + z) / sqrt(2)
    cnot = eye(4)
    cnot.row_swap(2, 3)
    bell = cnot * kron(h, identity)
    assert bell.H * bell == eye(4)
    for p, sign in ((x, 1), (y, -1), (z, 1)):
        assert kron(p, identity).T == sign * kron(p, identity)
    for p, expected in ((x, kron(z, identity)), (y, -kron(z, z)), (z, kron(identity, z))):
        assert bell.H * kron(p, p) * bell == expected
    product_input = kron((identity + x)/2, (identity + z)/2)
    output = cnot * product_input * cnot.H
    assert output.rank() == 1 and output.trace() == 1
    marginal = Matrix(2, 2, lambda a,b: sum(output[2*a+j,2*b+j] for j in range(2)))
    assert marginal == Rational(1,2)*identity
    paulis = (identity, x, y, z)
    products = [kron(a,b).reshape(16,1) for a in paulis for b in paulis]
    assert Matrix.hstack(*products).rank() == 16
    print("PASS: transpose signs, all three Bell conjugations, correlated product input, Pauli basis rank 16")


if __name__ == "__main__":
    check()
