#!/usr/bin/env python3
"""Compile the degree-five time moments for the two spin directions.

Pass --checks to locate the extracted regeneration witness directory and --out for an
independent regeneration directory. First generate Tiled via tiles.py.
Coordinates, integer products, coefficients and all motions are rechecked
in Lean. The independent Python expansion is a generation-time check.
"""
from collections import Counter
from functools import lru_cache
import dots
from orbit_spin import canonical, radii

OUT = dots.ROOT / "XXZ/SpinData" if dots.OUT == dots.ROOT / "XXZ/Spatial" else dots.OUT
OR = 330


def grid(k):
    return [
        OR + i + 32 * j for i in range(-k, k + 1) for j in range(-k, k + 1) if abs(i) + abs(j) <= k
    ]


def plan(k):
    return sorted({(j, b) for i in grid(k) for b in [False, True] for j in [i, i - (32 if b else 1)]})


def dye(a, v):
    return (0 if a == 3 else v, 0 if a == 1 else v)


def sig(x):
    return -1 if x.bit_count() & 1 else 1


def multiply(pair, x, z, i, w):
    for u, v, j, t in pair:
        y = (sig(v & x) - sig(z & u)) * t
        if y:
            yield (u ^ x, v ^ z, j + i), w * y


def pair(i, b):
    j = i + (32 if b else 1)
    for a in [1, 2, 3]:
        x, z = dye(a, (1 << i) + (1 << j))
        yield x, z, int(a == 3), (-1 if a == 2 else 1)


@lru_cache(None)
def col(n, a):
    if n == 0:
        return [(*dye(a, 1 << OR), 0, 1)]
    u = Counter()
    p = [s for i, b in plan(n - 1) for s in pair(i, b)]
    for x, z, i, w in col(n - 1, a):
        for k, v in multiply(p, x, z, i, w):
            u[k] += v
    return [(x, z, k, v) for (x, z, k), v in sorted(u.items(), key=lambda e: e[0][::-1]) if v]


def unpack(x, z):
    a = []
    q = x | z
    while q:
        t = q & -q
        i = t.bit_length() - 1
        q -= t
        a.append((i % 32 - 10, i // 32 - 10, 0, (3 if not t & x else 2 if t & z else 1)))
    return tuple(sorted(a))


def site(x, y):
    assert -10 <= x <= 21 and -10 <= y <= 21, (x, y)
    return OR + x + 32 * y


def label(w):
    return len(w) + sum(
        (site(x, y) + ((a - 1) << 10)) << (4 + 12 * j) for j, (x, y, l, a) in enumerate(w)
    )


def align(u, v):
    if not u:
        return 32 * 8 + 32 * 512, 0, False
    x = min(t[0] for t in v)
    y = min(t[1] for t in v)
    for r in range(8):
        a, b = (1, 0) if r & 4 else (0, 1)
        sx, sy = (-1 if r & 1 else 1), (-1 if r & 2 else 1)
        i = x - min(sx * t[a] for t in u)
        j = y - min(sy * t[b] for t in u)
        if not (-32 <= i < 32 and -32 <= j < 32):
            continue
        for e in [False, True]:
            p = [(i + sx * t[a], j + sy * t[b], 0, (3 - t[3] if e and t[3] != 3 else t[3])) for t in u]
            if tuple(sorted(p)) == v:
                z = sum(site(x, y) << (10 * k) for k, (x, y, l, a) in enumerate(p))
                return r + 8 * (32 + i) + 512 * (32 + j), z, e
    raise ValueError((u, v))


class Space:
    def __init__(self):
        self.idx = {(): 0}
        self.alias = {}
        self.tags = []

    def call(self, x, z):
        r = x, z
        if r in self.alias:
            return self.alias[r]
        w = unpack(x, z)
        assert (x & z).bit_count() % 2 == 0 and x.bit_count() % 2 == 0
        k = canonical(w, False)
        i = self.idx.setdefault(k, len(self.idx))
        assert i < 1 << 20
        a, t, e = align(k, w)
        j = len(self.tags)
        self.tags.append(i + (int(e) << 20) + (a << 21) + (t << 36))
        self.alias[r] = (j, i, (-1 if (x & z).bit_count() & 2 else 1))
        return self.alias[r]

    def row(self, n, a, i, j):
        l, r = col(n // 2, a), col((n + 1) // 2, a)
        v = i + 32 * j
        lines = []
        for x, z, k, c in l:
            subs = Counter()
            hints = []
            for u, t, h, b in r:
                y = x ^ (u << v)
                w = z ^ (t << v)
                if (y & w).bit_count() & 1:
                    continue
                tag, at, s = self.call(y, w)
                hints.append(tag)
                subs[at + ((k + h) << 20)] += s * c * b * sig(z & x) * sig(z & (u << v))
            lines.append((hints, subs))
        return lines


def all_rows(S, ns=range(6)):
    for n in ns:
        for i, j, l in radii([18, 1, 8, 3, 3, 5][n], False):
            for a in [1, 3]:
                yield (n, i, j, a), S.row(n, a, i, j)


def emit(name, deps, text):
    OUT.mkdir(exist_ok=True)
    imports = "\n".join("public import XXZ." + d for d in deps)
    (OUT / (name + ".lean")).write_text(
        f"""module

{imports}

/-!
Pauli words, their exact spatial motions and time moments.
-/

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Prism.Polys

open Bands

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000

{text.strip()}

end XY.Square.Dots.Prism.Polys
"""
    )


def tree(leaves, fn):
    if len(leaves) == 1:
        return leaves[0]
    n = len(leaves) // 2
    return fn(tree(leaves[:n], fn), tree(leaves[n:], fn))


def makeTags(S, size=960):
    emit("Dictionary", ["PrismSummed"], dots.reader("coords", [label(w) for w in S.idx]))
    imports = []
    leaves = []
    for i in range(0, len(S.tags), size):
        data = S.tags[i : i + size]
        key = str(i // size)
        imports.append("SpinData.Set" + key)
        leaves.append("tags" + key)
        body = dots.reader("cards" + key, data)
        body += f"""
def tags{key} : Tickets coords :=
  ⟨cards{key},{len(data)},scanned (by decide +kernel)⟩
"""
        emit("Set" + key, ["SpinData.Dictionary"], body)
    emit(
        "Labels",
        imports,
        "def tags : Tickets coords :=\n  "
        + tree(leaves, lambda a, b: f"(Atlas.Checked.join {a} {b})"),
    )


def short(u):
    vs = [(j, c) for j, c in sorted(u.items()) if c]
    text = []
    for i in range(0, len(vs), 48):
        s = vs[i : i + 48]
        assert all(0 <= j < 1 << 23 and -1 << 24 <= c < 1 << 24 for j, c in s)
        x = sum((j + ((c + (1 << 24)) << 23)) << (48 * l) for l, (j, c) in enumerate(s))
        text.append(f"shortList {len(s)} {hex(x)}")
    return " ++\n  ".join(text) or "[]"


def pieces(key, lines):
    n, i, j, a = key
    size = len(col((n + 1) // 2, a))
    part = []
    cnt = 0
    for row in lines:
        if part and ((len(part) + 1) * size > 12600 or cnt + len(row[0]) > 2000):
            yield part
            part = []
            cnt = 0
        part.append(row)
        cnt += len(row[0])
    if part:
        yield part


def suffix(key):
    n, i, j, a = key
    return f"P{a}t{n}x{i}y{j}"


def poly(key, lines, small=False):
    n, i, j, a = key
    name = suffix(key)
    disp = i + 32 * j
    q = "true" if a == 3 else "false"
    base = "zRows" if a == 3 else "xRows"
    left = base + str(n // 2)
    right = base + str((n + 1) // 2)
    dst = f"(moved {disp} {right})"
    deps = ["PrismTidy", "PrismZ" if a == 3 else "PrismX", "SpinData.Labels"]
    loc = []
    segments = list(pieces(key, lines))
    offset = 0
    merged = Counter()
    defs = []
    proof = []
    terms = []
    for k, part in enumerate(segments):
        sym = name + "c" + str(k)
        f = []
        g = []
        y = Counter()
        for hints, vs in part:
            g.append(len(f))
            f.extend(hints)
            y.update(vs)
        merged.update(y)
        span = len(part)
        l = left if len(segments) == 1 else f"(({left}.drop {offset}).take {span})"
        decl = dots.reader("h" + sym, f or [0], n=32) + dots.reader("a" + sym, g, n=32)
        decl += f"""
def v{sym} : Spins.Terms :=
  {short(y)}

theorem ok{sym} : Compiled coords {l} {dst} v{sym} :=
  tabulate tags h{sym} a{sym} {l} {dst} 0 _ (by decide +kernel)
"""
        if len(segments) > 1:
            root = "Panel" + sym
            loc.append("SpinData." + root)
            emit(root, deps, decl)
            tail = "(by decide +kernel)" if k == len(segments) - 1 else ""
            op = "last" if tail else "cons"
            proof.append(f"(Compiled.{op} {left} {dst} {offset} {span} {tail} ok{sym}")
        else:
            defs.append(decl)
            proof.append("ok" + sym)
        terms.append("v" + sym)
        offset += span
    assert offset == len(lines)
    if len(segments) > 1:
        defs.append(f"def v{name} : Spins.Terms :=\n  {short(merged)}")
        lemma = "\n    ".join(proof) + ")" * len(proof)
        defs.append(
            f"""theorem ready{name} : Compiled coords {left} {dst} v{name} := by
  have h := {lemma}
  rw [List.drop_zero] at h
  exact h.group (by decide +kernel)
"""
        )
        data = "v" + name
        result = "ready" + name
    else:
        data = terms[0]
        result = proof[0]
    box = "[" + ",".join(map(str, grid((n + 1) // 2))) + "]"
    defs.append(
        f"""theorem expanded{name} : Expanded coords {q} {n} ({i},{j}) {data} :=
  moments_expanded (s:={box}) (b:={disp}) {left}_ok {right}_ok
    (by decide +kernel) (by decide +kernel) {result}

theorem bound{name} : MBound {data} := check_bound _ (by decide +kernel)
"""
    )
    text = "\n\n".join(defs)
    if small:
        return text
    emit(("Final" if loc else "Flat") + name, loc or deps, text)


def all_poly():
    S = Space()
    A = dict(all_rows(S))
    print(len(S.idx), len(S.tags))
    early = []
    for key, lines in A.items():
        if key[0] < 4:
            early.append(poly(key, lines, True))
        else:
            poly(key, lines)
    for i in range(0, len(early), 24):
        emit(
            "FlatLow" + str(i // 24),
            ["PrismTidy", "PrismX", "PrismZ", "SpinData.Labels"],
            "\n\n".join(early[i : i + 24]),
        )
    print("panels", len(list(OUT.glob("Panel*.lean"))))
    print("max", max((p.stat().st_size, p.name) for p in OUT.glob("Panel*.lean")))


def seven(x):
    r = sum(((x >> (231 + 32 * i)) & 127) << (7 * i) for i in range(7))
    assert x == sum(((r >> (7 * i)) & 127) << (231 + 32 * i) for i in range(7))
    return r


def generate_columns(a):
    s = "module\n\npublic import XXZ.PrismUnpack\n\n/-!\n# Transverse monomials through the third derivative\n-/\n\n@[expose] public section\nnoncomputable section\n\nopen Classical Filter Topology\nopen scoped ComplexConjugate Matrix\n\nnamespace XY.Square.Dots.Prism\n\nopen Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands\nopen scoped ComplexOrder\n\nvariable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}\n\nvariable {x y z u v : ℕ} {p : ℕ → Cell}\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 200000000\nset_option Elab.async false\n\n"
    if a == 3:
        s = s.replace("Transverse monomials", "Longitudinal monomials")
    pre = "xRows" if a == 1 else "zRows"
    b = "true" if a == 3 else "false"
    s += f"def {pre}0 := pointRow 330 {b}\n\ntheorem {pre}0_ok : Column 330 {b} 0 {pre}0 := begin_row (by decide) _\n"
    for n in (1, 2, 3):
        ls = col(n, a)
        text = []
        for j in range(0, len(ls), 16):
            v = ls[j : j + 16]
            assert all(-2048 <= c < 2048 for x, z, k, c in v)
            h = sum(
                (seven(x) + (seven(z) << 49) + (k << 98) + ((c + 2048) << 100)) << (112 * l)
                for l, (x, z, k, c) in enumerate(v)
            )
            text.append(f"records {len(v)} {hex(h)}")
        s += (
            f"\ndef {pre}{n} :=\n  "
            + " ++\n  ".join(text)
            + f"\n\ntheorem {pre}{n}_ok : Column 330 {b} {n} {pre}{n} :=\n  certified {pre}{n-1}_ok valid{n-1} (by decide +kernel) (by decide +kernel)\n"
        )
    return s + "\nend XY.Square.Dots.Prism\n"


def compare():
    from spatial_dual import variable, terms

    S = Space()
    model = variable(False)
    count = 0
    for (n, i, j, a), rows in all_rows(S):
        C = Counter()
        for h, v in rows:
            C.update(v)
        y = {
            S.idx[w] + (k << 20): z * (1 << n) * (-1) ** (i + j)
            for w, t in model.moment(n, (i, j, 0), a).items()
            for k, z in terms(t, n)
        }
        C = {k: z for k, z in C.items() if z}
        if C != y:
            print((n, i, j, a), len(C), len(y), list(C.items())[:8], list(y.items())[:8])
            raise ValueError()
        count += len(C)
    print("exact", count)


def make_lib():
    S = Space()
    l = list(all_rows(S))
    items = []
    imports = set()
    for k in range(0, len(l), 2):
        (n, i, j, _), a = l[k]
        args = []
        values = []
        for m in [k, k + 1]:
            key, line = l[m]
            name = suffix(key)
            small = len(list(pieces(key, line))) == 1
            values.append("v" + name + ("c0" if small else ""))
            args.append(name)
            imports.add(
                "SpinData."
                + ("FlatLow" + str(m // 24) if n <= 3 else ("Flat" if small else "Final") + name)
            )
        items.append((k // 2, n, i, j, values, args))

    def block(ls):
        body = []
        base = "library" + str(ls[0][0])
        proof = "Library.nil coords"
        for k, n, i, j, v, args in reversed(ls):
            body.append(
                f"""def item{k} : Item := ⟨{k},{n},{i},{j},{v[0]},{v[1]}⟩
theorem held{k} : Item.sound coords item{k} :=
  ⟨by decide,by decide,by decide,expanded{args[0]},expanded{args[1]},bound{args[0]},bound{args[1]}⟩"""
            )
            proof = f"Library.cons held{k} (\n    {proof})"
        body.reverse()
        body.append("def " + base + " := [" + ",".join(f"item{k}" for k, *_ in ls) + "]")
        body.append(f"theorem ok{base} : Library coords {base} :=\n  " + proof)
        return base, "\n\n".join(body)

    blocks = [block(items[i : i + 24]) for i in range(0, len(items), 24)]
    names = [k for k, v in blocks]
    data = tree(names, lambda a, b: f"({a} ++ {b})")
    proof = tree(["ok" + k for k in names], lambda a, b: f"(Library.append {a} {b})")
    text = (
        "\n\n".join(v for k, v in blocks)
        + f"\n\ndef library := {data}\n\ntheorem catalog : Library coords library :=\n  {proof}"
    )
    emit("Catalogue", ["PrismTotal"] + sorted(imports), text)


import re
import hashlib
from fractions import Fraction as Q
from spatial_dual import header, _dict
from orbit_spin import orbit
from tiles import INPUTS, MEAN

names = ["axis9500", "singlet", "a1002", "a1010", "a1020", "a1040", "a1070", "a1100", "a1190"]


def data(name):
    directory = dots.SQ / "order_proofs" if name.startswith("axis") else dots.DEC / "inputs"
    p = directory / (name + ".npz")
    assert hashlib.sha256(p.read_bytes()).hexdigest() == INPUTS[name]
    h = header(p)
    path = dots.ROOT / "XXZ" / "Tiled" / (name.capitalize() + "Bounds.lean")
    text = path.read_text()
    result = text.split("def result : Note :=")[1].splitlines()[0]
    z, fee = (int(a, 0) for a in re.findall(r"-?0x[0-9a-f]+", result))

    def at(k, i, j):
        return ((z >> (480 * (k + 4 * i + 24 * j))) + (1 << 479)) % (1 << 480) - (1 << 479)

    den = 25 * MEAN * (1 << 48)
    u = _dict(h["even"])
    v = {k: 65536 * c for k, c in u.items()}
    r, s = (round(Q(y, 1 << 24)) for y in h["corner"])
    for k, w in enumerate([r * r, 2 * r * s, s * s], start=1):
        d = 2 * k - 1
        for pts in radii(d, False):
            i, j, _ = pts
            v[d, pts] = ((-(at(k, i, j) + at(k, j, i)) // den) * 65536 - (-1) ** (i + j) * w) * len(
                orbit(pts)
            )
    mix = Q(h.get("fraction", "1/3")) * 3000
    assert mix.denominator == 1
    return h, v, r, s, int(mix), (Q(fee, den) + 30000000) / (1 << 64) + Q(1, 50000)


def tariffs():
    pts = [(n, p) for n, r in enumerate([18, 1, 8, 3, 3, 5]) for p in radii(r, False)]
    for name in names:
        h, v, r, s, z, tax = data(name)
        assert not set(v).difference(pts)
        a = [v.get(k, 0) for k in pts]
        print(name, len(a), max(abs(x) for x in a).bit_length(), r, s, z, float(tax))
        ns = name.capitalize()
        f = "tariff" + ns
        assert max(abs(x) for x in a) < 1 << 95
        code = dots.reader("raw" + ns, [x + (1 << 95) for x in a], bits=96)
        body = f"""open Bands.Ledger Filter
{code}
def {f} (i : ℕ) : ℤ := Int.sub (Int.ofNat (raw{ns} i)) (Int.ofNat {1<<95})

theorem pay{ns} : checks {ns}.terms (Ledger.unroll {ns}.result.1) ({r}) ({s}) library {f} := by
  decide +kernel

theorem diff{ns} :
    ∀ᶠ w in large, ∀ d, suma (totalChange library {z} {f}) (mon coords w d) =
      (scaleNet:ℝ)*(net {ns}.terms (Ledger.unroll {ns}.result.1) ({r}) ({s}) (channel w d (mix {z})) -
      net {ns}.terms (Ledger.unroll {ns}.result.1) ({r}) ({s}) (Spins.profile w)) :=
  catalog.change pay{ns} _
"""
        emit(
            "Price" + ns,
            ["SpinData.Catalogue", "Tiled." + ns + "Bounds", "Tiled." + ns + "Waves"],
            body,
        )


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    for a, s in [(1, "X"), (3, "Z")]:
        (OUT.parent / ("Prism" + s + ".lean")).write_text(generate_columns(a))
    compare()
    space = Space()
    for _ in all_rows(space):
        pass
    makeTags(space)
    all_poly()
    make_lib()
    tariffs()


if __name__ == "__main__":
    main()
