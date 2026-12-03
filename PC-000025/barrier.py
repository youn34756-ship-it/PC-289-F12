"""Generate a polygon and certify its inward-pointing inequalities over Q."""
from fractions import Fraction as Q
from math import isqrt


def sqrt_lower(t):
    scale = 10**9
    return Q(isqrt((t.numerator * scale**2) // t.denominator), scale)


def verify_segment(x, u, y, v):
    assert 0 < x < y < 1 and min(u, v) > 0
    slope = (v - u) / (y - x)
    left, right = sqrt_lower(2*x*u), sqrt_lower(2*y*v)

    def polynomial(t):
        a, b = x + t*(y-x), u + t*(v-u)
        chord = left + t*(right-left)
        return (1-a)*(slope*(2*b-a)-2*b) + b*(3*a/2+b/3+chord)

    # The geometric mean is concave, so its chord gives a lower bound.
    # Positivity of all three degree-two Bernstein coefficients is sufficient.
    p0, p1, pm = polynomial(0), polynomial(1), polynomial(Q(1, 2))
    assert min(p0, p1, 2*pm-(p0+p1)/2) > 0, (x, u, slope)


def certificate():
    h = Q(1, 2000)
    x, u = h, 3*h/2
    for count in range(1, 1001):
        assert 2*u > x and x < Q(1, 2)
        loss = 3*x/2 + u/3 + sqrt_lower(2*x*u)
        derivative = u*(2-loss/(1-x))/(2*u-x)
        # Round upward on a fixed slope grid. Cap steep negative slopes.
        slope = max(Q(-20), Q((derivative*1000).__floor__()+2, 1000))
        y = x+h
        v = u+slope*h
        verify_segment(x, u, y, v)
        if 2*v <= y:
            endpoint = x+(2*u-x)/(1-2*slope)
            assert endpoint < Q(1, 2)
            return count, endpoint
        x, u = y, v
    raise AssertionError("no closing segment")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all certificate checks execute.")
    count, endpoint = certificate()
    print(count, "segments; endpoint", endpoint, "=", float(endpoint))
