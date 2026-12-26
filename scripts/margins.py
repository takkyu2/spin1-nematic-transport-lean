#!/usr/bin/env python3
"""Independent rational check of the last interpolation, reading the Lean data.

This program starts AFTER the positive forms, stationarity identities, and
variational bounds. Their validity is checked by Lean. No output of this
program is used in a proof. All comparisons use exact fractions.
"""

from fractions import Fraction as F
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "Nematic"
END = F(1, 4)
DEN = 2**90
DIPOLE = (F(4, 125), F(161, 1000))


def read(name):
    return (ROOT / (name + ".lean")).read_text(encoding="utf-8")


def require(test, reason):
    if not test:
        raise ValueError(reason)


def entries(module, name):
    row, = re.findall(rf"^def {name} .*? := (.+)$", module, re.M)
    return [int(t) for t in re.findall(r"-?\d+", row)]


def price(e):
    s = 1 - 4*e
    return (F(1, 80) + F(1, 4)*s + F(7, 36)*s**2)/20


def upper(name, anchor):
    data = read(name + "Aim")
    unit, t, p, base, low, high, mass, loss = entries(data, "claim")
    require(entries(data, "correction") == [0]*4, "Unexpected additional correction")
    require(mass > 0 and loss >= 0, "Invalid mass or tolerance")
    proof = read(name + "Bound")
    (bins, budget), = re.findall(r"\(n:=(\d+)\) \(budget:=(\d+)\)", proof)
    require(int(bins)*int(budget) == loss, "Wrong total residual cost")
    require([int(i) for i in re.findall(r"Audit.tolerance h hv vat(\d+)", proof)]
            == list(range(int(bins))), "Incomplete check of the bins")
    f, u, w = (F(15*x, 8*10**12*DEN) for x in (base, low, high))
    constant = F(unit+loss, DEN) + F(t+p, 3*DEN) + f
    slope_c = (w-u)/2
    slope_d = (u+w)/2
    c = 5 + F(5*(t+p), DEN) + slope_d + anchor*slope_c
    d = 3*anchor + F(3*(p-t), DEN) + slope_c + anchor*slope_d
    # 0 <= cBond <= 1/4 and 0 <= dBond <= 1/2.
    intercept = constant + max(F(0), c)/4 + max(F(0), d)/2
    rate = F(30*mass, DEN)
    print(f"{name} at eta={anchor}     upper {intercept + rate*price(anchor)}")
    print(f"  residual allowances      c {float(c):+.3e}   d {float(d):+.3e}")
    print(f"  slope without drift      {float(slope_c):.10f} c + {float(slope_d):.10f} d")
    print(f"  mass and allowance       {float(rate):.10f}    {F(loss, DEN)}")
    return (lambda e: intercept + rate*price(e)), slope_c, slope_d, intercept, rate


def trial(name):
    gain = read(name + "Bound").split("theorem gain ", 1)[1]
    a, b = re.search(r"(\d+)/10000000000 \+ \(1\+2\*J\)\*\((\d+)/10000000000\)", gain).groups()
    print(f"{name} lower             ({a} + {b} eta)/10^10")
    return lambda e: (int(a) + int(b)*e)/10**10


def cubic(fn, a, b):
    """Bernstein coefficients on [a,b] from four distinct values."""
    m, n = fn(a), fn(b)
    u = 27*fn((2*a+b)/3) - 8*m - n
    v = 27*fn((a+2*b)/3) - m - 8*n
    return m, (2*u-v)/18, (2*v-u)/18, n


def verify_interval(source="MainWindow", end=END):
    window = read(source)
    left, right = re.findall(r"^      (\w+)\.claim\.bound .*? e c d B I L", window, re.M)
    x, u, v, base, z = upper(left, F(0))
    y, j, k, last, w = upper(right, END)
    names = sorted(set(re.findall(r"Quilt\.(\w+)\.gain", window)))
    lines = [(name, trial(name)) for name in names]
    a, b = u-j, v-k
    require(a <= 1 and 0 < end <= END, "Sign of the gain coefficient")
    # The common stationary correction cancels in the weighted sum.
    origin = 20*(max(g(F(0)) for _, g in lines)-base)/z
    require(origin >= F(457, 1000), "Insufficient bound at the origin")
    print(f"Tensor intensity at eta=0  >= {origin}  ({float(origin):.10f})")

    terminal = 20*(max(g(END) for _, g in lines)-last)/w
    require(terminal >= F(631, 50000), "Insufficient bound at the terminal coupling")
    print(f"Tensor intensity at eta=1/4 >= {terminal}  ({float(terminal):.10f})")

    def gap(e, g, d):
        drift = a*(g(e)-3*e*d)/5 + b*d
        return g(e) - (1-4*e)*x(e) - 4*e*y(e) - e*(1-4*e)*drift

    def check(l, r, depth=0):
        # Pick the most effective variational line for this interval.
        # A cubic is bounded below by its least Bernstein coefficient.
        lower, name = max(
            (min(min(cubic(lambda e: gap(e, g, d), l, r)) for d in DIPOLE), name)
            for name, g in lines
        )
        require(isinstance(lower, F), "Inexact arithmetic")
        if lower > 0:
            print(f"[{l}, {r}]  {name}   gap >= {lower}  ({float(lower):.8g})")
            return lower
        require(depth < 24, f"Interval unresolved at {l}, {r}")
        mid = (l+r)/2
        return min(check(l, mid, depth+1), check(mid, r, depth+1))

    print("Minimum certified margin  ", check(F(0), end))


if __name__ == "__main__":
    verify_interval()
