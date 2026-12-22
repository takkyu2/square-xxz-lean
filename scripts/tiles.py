"""Prepare frequency certificates and exact row invoices from the archived rates.

The floating-point root solve only proposes two integer factors. Each residual
coefficient is checked with integer arithmetic and the proof rechecks all
inequalities in the kernel.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import math
from pathlib import Path

import numpy as np

from panels import encode, require, save, setup, start, tables

INPUTS = {
    "axis9500": "a2eba06fbd776648c1049c8ca8b43fc3c802d5948b626812fef2aad5e834afb0",
    "singlet": "f631369fee91113674826eda96dde807d2bbca24eeb5edd0f7c2985cbbc57b67",
    "a1002": "83217b7c91f9ab1e337abf88158e968b515346fd0881aec30d210003c8279683",
    "a1010": "d6e4486e070f524775a239aff1a26ca0a81901f90bd938181917555436a1ea1c",
    "a1020": "dbb70f7a8c51afc51126ea2e1a76f6c2c755b7ffb47785aaa56b5b885274ad9b",
    "a1040": "94105304c8c06cc7b2047ab8eaa6a1850292b3f693d6ea4ed39abf4697906935",
    "a1070": "6f33f333c2203aab02b932892073f2a0e61ff78c12888725eeeeb30756b421ce",
    "a1100": "3ce0df2a2b3bf46e34b24760adc3d3916c977566d396d54bd4b2f85365cb59bb",
    "a1190": "5c5845b95ee934db8f6bc21bb05023b46905b06d60f3ffb0a54e6964a5ca0db5",
}
SOURCES = {
    "poleproof": "6dda7dd9626ab7a2a34d71a6457f8bd921521cb3696de481730ed3f18acb4440",
    "orbit_spin": "fc93b4cfaafb20fa7263acf37c46c7163ee1a5f0a9de0b65c2536cdf1e081635",
    "stieltjes": "177cf030c8d3c97389409284866b25619b7e93461231c169376799936a27c2e8",
    "spatial_dual": "dc432572fd4de13af4574d88e09389e2325f2fb8fafb9024c4cfe5e2a94f5f0a",
}
H = 1 << 112
DEN = 2 * (36*H)**2
MEAN = 2 * (285848166854250*H)**2
SHIFT = 1 << 20
TARGET = 1 << 52
SCALE = 1 << 24


def load(path):
    from spatial_dual import header, _dict
    from poleproof import prices, basis
    h = header(path)
    with np.load(path, allow_pickle=False) as data:
        rates = data["low"].astype(object) + (data["high"].astype(object) << 56)
        der, poles = prices([(Fraction(d), s, g, r, f, data[f"wave{k}"], 1)
                             for k, (d, s, g, r, f, *_) in enumerate(h["thermal"])])
    v = _dict(h["even"])
    for k, c in der.items():
        v[k] = v.get(k, 0) + c
    weights = [{r[:2]: e for (t, r), e in v.items() if t == i and e} for i in (0, 2, 4)]
    weights.extend({r[:2]: e for r, e in row.items() if e} for row in poles.values())
    ds = tuple(poles)
    assert ds == tuple(Fraction(a*a, b*b) for a, b in [(31, 100), (19, 25), (31, 20), (57, 20)])
    assert rates.shape == (55075, 4)
    assert all(0 <= j <= i <= 25 for row in weights for i, j in row)
    return rates, weights, ds, basis(ds)[2]


def residual(x, goal):
    err = [a*SCALE**2 for a in goal]
    for i in range(15):
        for j in range(i, 15, 2):
            k = (i + j) // 2
            err[k] -= x[i]*x[j] * (1 if i == j else 2) * (-1)**(k+i)
    return err


def factors(co):
    # Split P(-s^2) by taking one square root of each conjugate pair.
    goal = [c-TARGET for c in co]
    roots = np.roots(np.array(goal[::-1], float)).astype(complex)
    y = np.poly(-np.sqrt(-roots))[::-1] * math.sqrt(goal[-1]) * SCALE
    x = [round(float(z.real)) for z in y]
    for _ in range(10):
        err = residual(x, goal)
        if min(err) >= -TARGET*SCALE**2:
            return [(-1)**(i//2)*z for i, z in enumerate(x)]
        jac = [[2.0*x[2*k-i]*(-1)**(k+i) if 0 <= 2*k-i <= 14 else 0.0
                for i in range(15)] for k in range(15)]
        dz = np.linalg.solve(jac, np.array(err, float))
        x = [x[i]+round(float(dz[i])) for i in range(15)]
    raise ArithmeticError("Integer refinement failed")


def record(r, v, ds, fac):
    from poleproof import polynomial
    poly = polynomial(r, ds, v)
    assert all(c % d == 0 for c, d in zip(poly, fac, strict=True))
    x = factors([c // d for c, d in zip(poly, fac)])
    raw = encode(88, [r[0]] + [k+(1 << 87) for k in [*r[1:], *v]])
    even = encode(96, [k+(1 << 95) for k in x[::2]])
    odd = encode(96, [k+(1 << 95) for k in x[1::2]+[0]])
    return raw | (even << 968) | (odd << 1736)


def envelope(n, i, j):
    from quadrature import cosine
    l = 2*H - cosine(i, 1 << n)[1] - cosine(j, 1 << n)[1]
    h = 2*H - cosine(i+1, 1 << n)[0] - cosine(j+1, 1 << n)[0]
    assert 0 < l <= h
    a, b, f, m = 2*l, 2*h, 4*H, l+h
    if n >= 10:
        return [(a+b-f)*f, f*f, 0, 0], 8*a*b
    u = m-f
    return [(a*b+u*u)*(m+u)*f, (a*b+2*m*u+3*u*u)*f*f, (m+3*u)*f**3,
            f**4], 8*m*m*a*b


def integral(n, i, j, r):
    x, y = [np.asarray(tables(n, t)[2], object) for t in (i, j)]
    total = [x.T @ r[:, k].reshape(5, 5) @ y for k in range(4)]
    folded = sum(int(total[k][a, b]) << (480 * (24*b+4*a+k))
                 for k in range(4) for a in range(6) for b in range(6))
    q, den = envelope(n, i, j)
    t = total[0] + total[0].T
    c = (16*q[0]*t[0, 0] + 16*q[1]*t[1, 0] + 4*q[2]*(t[0, 0]+t[2, 0]+2*t[1, 1])
         + q[3]*(9*t[1, 0]+t[3, 0]+6*t[2, 1]))
    num = (10**21)*c + 80*sum(map(abs, q))*sum(r[:, 0])*MEAN
    return folded, -((-num) // (16*(10**21)*den))


def series(name, coeffs):
    return f"def {name} : Rows\n" + "".join(
        f"  | {i} => 0x{z:x}\n" for i, z in enumerate(coeffs)) + "  | _ => 0\n\n"


def signed(z):
    return f"0x{z:x}" if z >= 0 else f"(-0x{-z:x})"


def pair(x, y):
    return f"({signed(x)},{signed(y)})"


def bank_lines(weights):
    from spectral_tiles import harm_error
    e, g = [], []
    for n in range(6, 25):
        balances = [sum(abs(v)*harm_error(i, j, 1 << n) for (i, j), v in t.items())
                    for t in weights]
        e.append([-(-b.numerator // b.denominator) for b in balances])
    for p in weights:
        a = np.zeros((26, 26), object)
        for (i, j), v in p.items():
            a[i, j] = int(v)
        g.append(a)
    return e, g


def parameters(root, ns, e, g, check):
    lines = [start(["BandsRow"], ns)]
    lines.append(series("original", [encode(88, [a[i, j]+(1 << 87) for a in g for j in range(26)])
                                     for i in range(26)]))
    lines.append(series("paired", [encode(352, [a[i, j]+a[j, i]+(1 << 87)
                                                 for a in g for j in range(26)])
                                   for i in range(26)]))
    lines.append("def coefficients := source original\n\n")
    lines.append("theorem matrix_eq : Paired coefficients paired := paired_of_test (by decide +kernel)\n\n")
    for n in range(6, 25):
        lines.append(series(f"e{n}", e[n-6]))
        lines.append(f"theorem funded{n} : Funded coefficients {n} e{n} := "
                     "funded_of_test (by decide +kernel)\n\n")
    save(root, ns+"Matrix", lines, ns, check)

def row(n, i, mat, e, g, ds, fac, ns, lines):
    cells = []
    folded = cost = 0
    left = np.asarray(tables(n, i)[1], object)
    u = [left @ (p+p.T) for p in g]
    for j in range(i+1):
        right = np.asarray(tables(n, j)[1], object)
        grid = np.stack([e[k]-(-(a @ right.T) // DEN) for k, a in enumerate(u)], axis=2)
        r = mat[j].copy()
        r[:, 0] += SHIFT
        r[:, 3] += SHIFT
        records = [record(list(map(int, p)), list(map(int, v)), ds, fac)
                   for p, v in zip(r, grid.reshape(25, 7), strict=True)]
        cells.append(encode(2504, records))
        f, c = integral(n, i, j, r)
        folded += (1 if i == j else 2) * f
        cost += (1 if i == j else 2) * c
    label = f"{n}_{i}"
    lines.append(series(f"data{label}", cells))
    lines.append(f"def fee{label} : Note := {pair(folded, cost)}\n\n")
    lines.append(f"theorem row{label} : RowPaid (program coefficients) {n} {i} fee{label} :=\n"
                 f"  row_checked (Z:=data{label}) Cache.b{n} matrix_eq funded{n}\n"
                 "    (by unfold Within; decide) (by decide) (by decide +kernel)\n\n")
    return folded, cost


def groups():
    for n in range(6, 25):
        if n == 6:
            for i in range(2, 64):
                yield n, i
        else:
            for i in [2, 3]:
                yield n, i


def collect(root, ns, results, check):
    refs = sorted(results)
    assert refs == sorted(groups())
    imports = ["BandsSeries"] + [f"Tiled.{ns}N{n}R{i}" for n, i in refs]
    lines = [start(imports, ns)]
    lines.append("theorem screen_bound : Reachable coefficients := reachable_of_test "
                 "(by decide +kernel)\n\n")
    lines.append("theorem normalization : 0 < strength (program coefficients) := "
                 "strength_pos (by decide +kernel)\n\n")
    for n in range(6, 25):
        lines.append(f"def line{n} : ℕ → Note\n")
        for i in range(2, 64 if n == 6 else 4):
            lines.append(f"  | {i} => fee{n}_{i}\n")
        lines.append("  | _ => 0\n\n")
    total, cost = 0, 0
    for ell in range(23):
        n = max(6, ell+2)
        s = 1 << (n-ell-1)
        d = 1 << (24-n)
        for i in range(s, 2*s):
            a, b = results[n, i]
            total += d*d*a
            cost += d*d*b
        lines.append(f"theorem shell{ell} : paid (program coefficients) {n} {s} "
                     f"(segment {s} line{n}) := by\n  apply by_lines\n  intro i hi\n"
                     "  interval_cases i\n")
        for i in range(s, 2*s):
            lines.append(f"  · exact row{n}_{i}\n")
        lines.append("\n")
    lines.append(f"def result : Note := {pair(total, cost)}\n\n")
    lines.append("theorem bound : Pays Bank (program coefficients) (finalBill result) := by\n"
                 "  have a0 := start_account screen_bound\n")
    last = "a0"
    for ell in reversed(range(23)):
        n = max(6, ell+2)
        d = 1 << (24-n)
        step = f"a{23-ell}"
        lines.append(f"  have {step} := {last}.advance (d:={d}) shell{ell} (by decide) "
                     "(by decide) (by decide) (by decide)\n")
        last = step
    lines.append(f"  exact close_series {last} (by decide +kernel)\n")
    save(root, ns+"Bounds", lines, ns, check)


def load_rows(root, ns):
    import re
    result = {}
    for n, i in groups():
        path = root / f"{ns}N{n}R{i}.lean"
        data = path.read_text()
        fee = data.split(f"def fee{n}_{i} : Note :=", 1)[1].splitlines()[0]
        a, b = re.findall(r"-?0x[0-9a-f]+", fee)
        result[n, i] = (int(a, 0), int(b, 0))
    return result


def waves(root, ns, path, check):
    from spatial_dual import _dict, header
    h = header(path)
    v = _dict(h["even"])
    names = ("w2", "w4")
    lines = [start(["BandsRayPay", f"Tiled.{ns}Matrix"], ns), "open Rays\n\n"]
    for k, label in enumerate(names, 1):
        values = [encode(88, [v.get((2*k, (i, j, 0)), 0) + (1 << 87)
                              for j in range(26)]) for i in range(26)]
        lines.append(series(label, values))
    lines.append("def terms := Rays.base coefficients w2 w4\n\n")
    with np.load(path, allow_pickle=False) as data:
        for a, (d, sign, gap, r, f, *branch) in enumerate(h["thermal"]):
            assert not branch or branch == [1]
            k = gap // 2 if gap else (3 + a//2)
            target = [0, 0, 0, Fraction(31, 100), Fraction(19, 25),
                      Fraction(31, 20), Fraction(57, 20)][k]
            assert Fraction(d) == target**2 and gap == (2*k if k < 3 else 0)
            wave = data[f"wave{a}"]
            assert (r, f) == (5, 6) and wave.shape[0] == 5*(7-sign) and wave.shape[1] <= 16
            matrix = np.zeros((5, 7, 16), dtype=object)
            matrix[:, sign:, :wave.shape[1]] = wave.reshape(5, 7-sign, -1)
            rows = [encode(32, [int(z)+(1 << 31) for z in row])
                    for row in matrix.reshape(35, 16)]
            lines.append(series(f"r{k}_{sign}", rows))
    for k in range(1, 7):
        lines.append(f"theorem ok{k} : Rays.compare coefficients terms {k} r{k}_0 r{k}_1 := "
                     "by decide +kernel\n")
    lines.append("\ntheorem backs : Backs coefficients terms := by\n"
                 "  intro k\n  fin_cases k\n  · left; intro i j; rfl\n")
    for k in range(1, 7):
        lines.append(f"  · exact Or.inr ⟨_,_,ok{k}⟩\n")
    save(root, ns+"Waves", lines, ns, check)


def run(args):
    setup(args.sources)
    for key, digest in SOURCES.items():
        require(args.sources / (key + ".py"), digest)
    path = args.inputs / f"{args.name}.npz"
    require(path, INPUTS[args.name])
    rates, weights, ds, fac = load(path)
    e, g = bank_lines(weights)
    root = args.output
    ns = args.name.capitalize()
    if not args.check:
        root.mkdir(parents=True, exist_ok=True)
    if args.phase in ("all", "waves"):
        waves(root, ns, path, args.check)
    if args.phase == "waves":
        return
    if args.phase == "collect":
        collect(root, ns, load_rows(root, ns), args.check)
        return
    if args.phase in ("all", "matrix"):
        parameters(root, ns, e, g, args.check)
    if args.phase == "matrix":
        return
    rows = {}
    pos = 0
    for ell in range(23):
        n = max(6, ell+2)
        width = 1 << (n-ell)
        for i in range(width//2, width):
            count = (i+1)*25
            rows[n, i] = rates[pos:pos+count].reshape(i+1, 25, 4)
            pos += count
    assert pos == len(rates) and set(rows) == set(groups())
    result = {}
    for n, i in groups():
        if args.row and [n, i] != args.row:
            continue
        cache = 0 if n == 6 else (n-7)//6+1
        lines = [start([f"Tiled.Abscissas{cache}", f"Tiled.{ns}Matrix"], ns)]
        result[n, i] = row(n, i, rows[n, i], e[n-6], g, ds, fac, ns, lines)
        save(root, f"{ns}N{n}R{i}", lines, ns, args.check)
    if not args.row:
        collect(root, ns, result, args.check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("name", choices=INPUTS)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--phase", choices=["all", "matrix", "rows", "collect", "waves"], default="all")
    parser.add_argument("--row", type=int, nargs=2)
    run(parser.parse_args())


if __name__ == "__main__":
    main()
