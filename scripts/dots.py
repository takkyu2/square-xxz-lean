#!/usr/bin/env python3
"""Translate the checked spatial certificate into pure Lean integer inputs.

The independent checker supplies geometry, matchings, and candidate contractions.
Lean checks the contractions, all symmetries, Gram factors and the signed remainder.
"""
import argparse
import hashlib
import sys
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument(
    "--checks",
    type=Path,
    required=True,
    help="Directory containing extracted regeneration witnesses",
)
cli.add_argument("--out", type=Path, default=ROOT / "XXZ" / "Spatial")
args = cli.parse_args()
SQ = args.checks / "square_heisenberg_neel"
DEC = args.checks / "bm_onsite_s1s4_decisive"
sys.path[:0] = [str(SQ), str(DEC)]
from dotcore import layouts, match, algebra, adjacent
from orbit_spin import Model
from spatial_dual import header, _word

OUT = args.out
OUT.mkdir(parents=True, exist_ok=True)
UNIT = 1 << 46
RADIX = 1 << 128


def dataof(name):
    path = DEC / "inputs" / (name + ".npz")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest == "16f1ccd9f7874c84bd9e951ec58eaf4177caafb6aeb67872974042cde5312710"
    print("source", name, digest)
    h = header(path)
    spec = SimpleNamespace(extra=h["extra"], rp=h["rp"])
    a = np.load(path, allow_pickle=False)
    return h, a, list(layouts(Model(1), spec))


def sig(a, b, u, v):
    l, m = len(u), len(v)
    same = tuple((i, l + v.index(x)) for i, x in enumerate(u) if x in v)
    return l, m, a, b, same


def lab(k):
    l, m, a, b, same = k
    rt = list(range(l))
    tr = {j: i for i, j in same}
    n = l
    for j in range(l, l + m):
        if j not in tr:
            tr[j] = n
            n += 1
        rt.append(tr[j])
    expr = [
        (tuple((rt[i], rt[j]) for i, j in zip(seq[::2], seq[1::2])), c) for seq, c in algebra(*k)
    ]
    return (a, tuple(rt[:l])), (b, tuple(rt[l:])), expr


def motions(tag, h, d):
    if tag == "rp":
        return [0, 2]
    return [0, 1, 2, 3, 8, 9, 10, 11] if d else [0, 1, 2, 3]


def move(x, t):
    a, b, c = x
    if t & 8:
        a, b = b, a
    if t & 2:
        b = -b
    if t & 1:
        a = -a
    return (a, b, c)


def fmt(seq):
    return "[" + ",".join(map(str, seq)) + "]"


def render(k):
    (a, u), (b, v), exp = lab(k)
    rs = fmt(f"({fmt(key)},{c})" for key, c in exp)
    return f"⟨({a},{fmt(u)}),({b},{fmt(v)}),{rs}⟩".replace(" ", "")


def flat(k):
    return tuple(x for pair in k for x in pair)


def pixel(x):
    i, j, z = x
    assert -16 <= i < 16 and -16 <= j < 16 and z == 0
    return (j + 16) * 32 + i + 16


def packed(u):
    return sum(pixel(x) << (10 * i) for i, x in enumerate(u))


def raw(u):
    assert len(u) % 2 == 0
    return len(u) // 2 + 16 * packed(u)


def tile(u):
    k, pt = u
    return k + 8 * (len(pt) + 16 * packed(pt))


def transporter(u, v):
    from dotcore import canon

    if not u:
        return 0
    for i in [0, 1, 2, 3, 8, 9, 10, 11]:
        w = [move(x, i) for x in v]
        dx = min(x[0] for x in u) - min(x[0] for x in w)
        dy = min(x[1] for x in u) - min(x[1] for x in w)
        if canon(tuple((x + dx, y + dy, z) for x, y, z in w)) == canon(u):
            return (i & 3) + (i >> 3) * 4 + 8 * pixel((dx, dy, 0))
    raise RuntimeError(u, v)


def alias_data(words):
    nn = match(((0, 0, 0), (1, 0, 0)))
    reps = sorted(set(match(u) for u in words) - {(), nn})
    keys = [(), nn, *reps]
    assert len(keys) < 4096
    idx = {k: i for i, k in enumerate(keys)}
    names = []
    for u in words:
        k = match(u)
        names.append((raw(u) << 25) + (transporter(u, flat(k)) << 12) + idx[k])
    return [raw(flat(k)) for k in keys], names


def reader(name, values, bits=None, n=64, group=8):
    bits = bits or max(1, max(values).bit_length())
    assert all(v >= 0 and v.bit_length() <= bits for v in values)
    size = len(values)
    parts = [
        sum(x << (i * bits) for i, x in enumerate(values[j : j + n])) for j in range(0, size, n)
    ]
    defs = []

    def build(a, b):
        if a + 1 == b:
            return hex(parts[a])
        mid = (a + b) // 2
        z = f"(bif Nat.ble k {mid*n-1} then {build(a,mid)} else {build(mid,b)})"
        if b - a >= group // 2:
            sym = f"{name}P{a}_{b}"
            if b - a <= group or b - a > group * group // 2:
                defs.append(f"def {sym} (k : Nat) : Nat := {z}")
                return f"({sym} k)"
        return z

    val = build(0, len(parts))
    defs.append(
        f"def {name} (k : Nat) : Nat := Nat.land {(1<<bits)-1} (Nat.shiftRight {val} (Nat.mul {bits} (Nat.mod k {n})))"
    )
    return "\n\n".join(defs) + "\n"


def orient(x):
    i, j, z = x
    return -i, j, z


def edgeList(u):
    """A positive-axis edge exactly once, even with both ends in the support."""
    edges = {tuple(sorted((a, b))) for a in u for b in adjacent(a, False)}
    return sorted(edges)


def alpha(x):
    return "true" if x else "false"


class Input:
    def __init__(self):
        self.words = {}
        self.signatures = {}
        self.blocks = []
        self.stations = []
        self.reports = []
        self.eval = Counter()
        self.cost = 0
        self.calls = 0

    def call(self, u, v, c):
        # A rule address occupies 9 bits, followed by 10 bits per distinct site.
        # Each scalar matching returned by the rule has a 16-bit spatial image.
        (a, U), (b, V) = u, v
        k = sig(a, b, U, V)
        tag = self.signatures.setdefault(k, len(self.signatures))
        assert tag < 512
        D = U + V
        ab = tuple(dict.fromkeys(D))
        args = packed(ab)
        for j, (path, m) in enumerate(algebra(*k)):
            w = tuple(D[i] for i in path)
            id = self.words.setdefault(w, len(self.words))
            assert id < 65536
            args += id << (10 * len(ab) + 16 * j)
            self.eval[match(w)] += m * c
            self.cost += abs(m * c)
        hint = tag + (args << 9)
        self.calls += 1
        return hint

    def block(self, mode, V, F):
        tag, vec, h, d = mode
        rp = tag == "rp"
        group = motions(tag, h, d)
        if rp:
            name = f".half {alpha(h)}"
            assert h in (0, 2)
        elif d:
            name = f".both {alpha(h)} {alpha(d<0)}"
            assert h in (0, 3)
        else:
            name = ".skew"
            assert h == 1
        labels = [(a, tuple(map(orient, U)) if rp else U) for ((a, U), col) in V]
        weights = [[int(z) * len(col) for z in row] for (_, col), row in zip(V, F, strict=True)]
        out = []
        for i, (a, U) in enumerate(labels):
            hints = []
            for j, (b, V0) in enumerate(labels[: i + 1]):
                g = sum(x * y for x, y in zip(weights[i], weights[j]))
                c = g * (1 if i == j else 2) * (8 // len(group))
                if rp and (len(U) + len(V0)) % 2:
                    hints.extend([0] * len(group))
                    continue
                for t in group:
                    w = tuple(move(x, t) for x in V0)
                    sign = (-1) ** ((h & t).bit_count()) * (d if t & 8 else 1)
                    if rp:
                        w = tuple((-1 - x, y, z) for x, y, z in w)
                        sign *= (-1) ** len(U)
                    hints.append(self.call((a, U), (b, w), c * sign))
            out.append((tile((a, U)), weights[i], hints))
        looks = []
        for b, V0 in labels:
            turns = []
            for t in group:
                w = tuple(move(x, t) for x in V0)
                sign = (-1) ** ((h & t).bit_count()) * (d if t & 8 else 1)
                if rp:
                    w = tuple((-1 - x, b, c) for x, b, c in w)
                turns.append((tile((b, w)), sign))
            looks.append((len(V0) % 2, turns))
        self.blocks.append((name, len(group), out, looks))

    def station(self, u, y):
        C = 8 * UNIT * y
        row = []
        for a, b in edgeList(u):
            hint = self.call((0, (a, b)), (3, u), C)
            row.append((pixel(a), a[0] == b[0], hint))
        self.stations.append((tile((3, u)), C, row))

    def process(self, h, data, blocks):
        assert h["center"] == "1" and h["bi"] is None
        f = data["factors"].astype(object)
        offset = 0

        def report(factor):
            part = self.eval.copy()
            part.subtract(before)
            part = {k: v // factor for k, v in part.items() if v}
            self.reports.append((part, (self.cost - init) // factor))

        for (mode, V), r in zip(blocks, data["rank"], strict=True):
            end = offset + int(r) * len(V)
            before, init = self.eval.copy(), self.cost
            self.block(mode, V, f[offset:end].reshape(len(V), int(r)))
            report(8 // self.blocks[-1][1])
            offset = end
        assert offset == len(f)
        before, init = self.eval.copy(), self.cost
        for seq, y in h["station"]:
            self.station(_word(seq), y)
        report(1)
        self.keys, self.names = alias_data(self.words)
        assert len(self.eval) == len(self.keys)
        self.frac = 8 * UNIT**2
        nn = match(((0, 0, 0), (1, 0, 0)))
        self.eval[nn] -= self.frac // 4
        bound = self.eval[()] + sum(abs(v) * 3 ** len(k) for k, v in self.eval.items() if k)
        print(
            "rows",
            sum(len(b[2]) for b in self.blocks),
            "stations",
            len(self.stations),
            "templates",
            len(self.signatures),
            "calls",
            self.calls,
            "images",
            len(self.words),
            "keys",
            len(self.keys),
        )
        print("upper", bound, "/", self.frac, "cost", self.cost)
        assert bound * 1000000 <= 342084 * self.frac
        assert self.cost * 4 < RADIX


def upper():
    W = Input()
    W.process(*dataof("upper"))
    return W


def mod(name, deps, body):
    imports = "\n".join("public import XXZ." + s for s in deps)
    code = f"""module

{imports}

/-!
Generated by scripts/dots.py from the spatial integer certificate.
-/

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Spatial

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

{body.strip()}

end XY.Square.Dots.Spatial
"""
    (OUT / (name + ".lean")).write_text(code)


def chunks(n, k):
    return [(i, min(n, i + k)) for i in range(0, n, k)]


def joined(parts, F):
    if len(parts) == 1:
        return parts[0][2]
    j = len(parts) // 2
    a = parts[0][0]
    b = parts[j][0]
    c = parts[-1][1]
    return f"(@Verified.join {F} {a} {b-a} {c-b}\n  {joined(parts[:j],F)}\n  {joined(parts[j:],F)})"


def tokenData(W, emit=mod, directory="Spatial."):
    emit("Book", ["DotsEntry"], reader("codes", W.keys) + "\n" + reader("images", W.names))
    F = "(consistent codes ∘ images)"
    parts = []
    deps = []
    for a, b in chunks(len(W.words), 1792):
        text = []
        hs = []
        for i in range(a, b, 64):
            j = min(i + 64, b)
            text.append(
                f"theorem okImage{i} : Verified {F} {i} {j-i} :=\n  scanned (by decide +kernel)\n"
            )
            hs.append((i, j, f"okImage{i}"))
        text.append(f"theorem checkImage{a} : Verified {F} {a} {b-a} :=\n  {joined(hs,F)}")
        name = f"Names{a}"
        deps.append(directory + name)
        parts.append((a, b, f"checkImage{a}"))
        emit(name, [directory + "Book"], "\n".join(text))
    emit("Names", deps, f"def names : Names := ⟨codes,images,{len(W.words)},\n  {joined(parts,F)}⟩")


def templateData(W, emit=mod, directory="Spatial."):
    deps = []
    keys = list(W.signatures)
    for a, b in chunks(len(keys), 32):
        text = []
        for i in range(a, b):
            key = keys[i]
            n = key[0] + key[1] - len(key[4])
            text.extend(
                [
                    f"def t{i} : Template := {render(key)}",
                    f"theorem okT{i} : t{i}.check := by decide +kernel",
                    f"theorem fitT{i} : t{i}.sized {n} := by decide +kernel",
                    f"def rule{i} : Rule := ⟨t{i},{n},okT{i},fitT{i}⟩\n",
                ]
            )
        name = f"Products{a}"
        deps.append(directory + name)
        emit(name, ["DotsEntry"], "\n".join(text))

    def tree(i, j):
        if i + 1 == j:
            return f"rule{i}"
        k = (i + j) // 2
        return f"(bif Nat.ble n {k-1} then {tree(i,k)}\n    else {tree(k,j)})"

    emit("Library", deps, "def rules (n : Nat) : Rule :=\n  " + tree(0, len(keys)))


def huge(v):
    """Chunk hex digits to avoid quadratic elaboration of giant numerals."""

    def nat(z):
        width = z.bit_length()
        if width <= 4096:
            return hex(z)
        half = width // 2
        return f"(Nat.add {nat(z%(1<<half))} (Nat.shiftLeft {nat(z>>half)} {half}))"

    return ("-" if v < 0 else "") + f"Int.ofNat {nat(abs(v))}"


def report(W, i):
    items, cost = W.reports[i]
    idx = {x: j for j, x in enumerate(W.keys)}
    v = sum(z << (128 * idx[raw(flat(k))]) for k, z in items.items())
    return f"def result{i} : Report := ⟨true,\n  {huge(v)},\n  {cost}⟩\n"


def gramData(W):
    for i, (name, width, rows, looks) in enumerate(W.blocks):
        text = []
        items = []
        for j, ((key, weight, hints), (parity, turns)) in enumerate(zip(rows, looks, strict=True)):
            rowsym = f"v{i}_{j}"
            hint = f"hint{i}_{j}"
            # The diagonal is first. Previous rows are visited in reverse order.
            seq = [
                hints[k + u] for k in range(len(hints) - width, -1, -width) for u in range(width)
            ]
            text.append(reader(hint, seq, n=24))
            text.append(
                f"def {rowsym} : Column := ⟨{key},{alpha(parity)},\n  {fmt(turns)},\n  {fmt(weight)}⟩\n"
            )
            items.insert(0, f"({rowsym},{hint})")
        text.append(f"def data{i} : Data :=\n  {fmt(items)}\n")
        text.append(report(W, i))
        text.append(
            f"theorem gram{i} : Positive codes result{i} :=\n  (block_ok names rules ({name}) data{i}).replace (by decide +kernel)"
        )
        mod(f"Gram{i}", ["DotsEquations", "Spatial.Names", "Spatial.Library"], "\n".join(text))


def stationaryData(W):
    text = []
    for i, (t, c, row) in enumerate(W.stations):
        l = fmt(f"⟨{x},{alpha(b)},{h}⟩" for x, b, h in row)
        text.append(f"def station{i} : Equation := ⟨{t},{c},\n  {l}⟩\n")
    text.append(
        "def constraints : List Equation :=\n  "
        + fmt("station" + str(k) for k in range(len(W.stations)))
        + "\n"
    )
    text.append(report(W, 14))
    text.append(
        "theorem gram14 : Positive codes result14 :=\n  (equations_ok names rules constraints).replace (by decide +kernel)"
    )
    mod("Gram14", ["DotsEquations", "Spatial.Names", "Spatial.Library"], "\n".join(text))


def conclusion(W):
    h = header(DEC / "inputs" / "upper.npz")
    [(dot, row, y)] = h["point"]
    point = match(((0, 0, 0), (9, 10, 0)))
    assert dot and row[0][1] == -1 and match(_word(row[0][0][0])) == point
    ix = W.keys.index(raw(flat(point)))
    K = 8 * UNIT * y
    B = 3 * W.frac // 4
    z = Counter({k: 3 * v for k, v in W.eval.items()})
    z[point] -= K
    coeffs = {raw(flat(k)): v for k, v in z.items()}
    norm = sum(abs(v) * 3 ** len(k) for k, v in z.items())
    from fractions import Fraction

    bound = Fraction(norm, 4 * B)
    print("upper verified input", bound)
    vs = [coeffs[m] + (1 << 98) for m in W.keys]
    assert all(0 <= v < 1 << 99 for v in vs)
    lines = [
        reader("biased", vs, n=32),
        "def remainder (i : Nat) : Int := Int.sub (Int.ofNat (biased i)) (Int.ofNat 316912650057057350374175801344)\n",
    ]
    scales = [8 // width for _, width, _, _ in W.blocks] + [1]
    val, proof = "result14", "gram14"
    for i in reversed(range(14)):
        val = f"sumR (mulR {scales[i]} result{i}) (\n  {val})"
        proof = f"(gram{i}.multiple {scales[i]}).add (\n  {proof})"
    lines.extend(
        [
            f"def aggregate : Report :=\n  {val}\n",
            f"theorem positive : Positive codes aggregate :=\n  {proof}\n",
        ]
    )
    lines.append(
        f"""theorem cancellation :
    finish aggregate {ix} {K} {B} remainder {len(vs)} := by decide +kernel

theorem exact_norm : normSum codes remainder {len(vs)} = {norm} := by decide +kernel

open Filter

theorem estimate : ∀ᶠ w in large, w.Iso →
    target w ≤ {bound.numerator}/{bound.denominator} := by
  have he := pressure_test positive cancellation (by decide +kernel) (by decide +kernel)
  filter_upwards [he] with w hw hi
  specialize hw hi
  rw [exact_norm] at hw
  norm_num at hw ⊢
  linarith only [hw]

theorem upper {{t : ℝ}} (ht : 0 < t) :
    pressure t (2*t) (2*(2*t)) ≤
      t*(1+4*({bound.numerator}/{bound.denominator})) :=
  to_pressure estimate ht
"""
    )
    mod("Upper", ["DotsBound"] + [f"Spatial.Gram{i}" for i in range(15)], "\n".join(lines))


if __name__ == "__main__":
    data = upper()
    templateData(data)
    tokenData(data)
    gramData(data)
    stationaryData(data)
    conclusion(data)
