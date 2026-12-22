#!/usr/bin/env python3
"""Write the packed height-nine matrix and the column certificates."""
import argparse
from math import isqrt
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
opts = argparse.ArgumentParser()
opts.add_argument(
    "--checks", type=Path, required=True, help="Directory containing extracted regeneration witnesses"
)
opts.add_argument("--out", type=Path, default=ROOT / "XXZ")
args = opts.parse_args()
B = args.out / "Lace"
B.mkdir(parents=True, exist_ok=True)


def integral():
    with np.load(
        args.checks / "bm_onsite_s1s4_decisive/inputs/band.npz", allow_pickle=False
    ) as f:
        assert tuple(int(f[key].item()) for key in ("w", "D", "neg")) == (9, 19, 10)
        s = [i for i in range(512) if not i & (2 * i)]
        M = np.zeros((1691, 1691), dtype=np.int64)
        u, v = np.triu_indices(1691)
        M[u, v] = f["M"]
        M[v, u] = M[u, v]
        M = M.astype(object).reshape(89, 19, 89, 19).transpose(0, 2, 1, 3)
        R = f["R"].astype(object)
    sign = np.array([1] * 9 + [-1] * 10, dtype=object)
    L = sign[:, None] * R * sign
    D = R * (1 << 64)
    for x in range(89):
        for y in range(89):
            if s[x] & s[y]:
                assert not M[x, y].any()
            else:
                D[x] -= M[x, y] @ L[y] @ M[y, x]
    return s, M, R, L, D


def cholesky(A, b):
    B = (1 << 32) * A
    G = np.zeros((19, 19), dtype=object)
    for i in range(19):
        B[i, i] -= 1 << b
        for j in range(i + 1):
            x = B[i, j] - sum(G[i, k] * G[j, k] for k in range(j))
            G[i, j] = isqrt(x) if j == i else (x + G[j, j] // 2) // G[j, j]
    assert abs(G @ G.T - B).max() * 19 <= 1 << b
    assert abs(G).max() < 1 << 63
    return G


def pack(B, w):
    assert abs(B).max() < (1 << (w - 1))
    return [
        sum((int(y) + (1 << (w - 1))) << (i * w) for i, y in enumerate(row))
        for row in B
    ]


def trial(s, M, R, L, D):
    W = [int(x) for x in s]
    a = [pack(B, 50) for B in R]
    b = [pack(B, 50) for B in L]
    c = [[pack(B, 32) for B in Mi] for Mi in M]
    g = [pack(cholesky(B, 56), 64) for B in R]
    h = [pack(cholesky(B, 88), 64) for B in D]
    return W, a, b, c, g, h


def tree(items, lo=0, var="i"):
    if len(items) == 1:
        return items[0]
    n = len(items) // 2
    return f"(bif Nat.ble {var} {lo+n-1} then {tree(items[:n],lo,var)} else {tree(items[n:],lo+n,var)})"


def packed(X, w):
    return hex(sum(int(row) << (i * w * 19) for i, row in enumerate(X)))


def module(name, imports, body):
    p = "module\n\n" + "".join(f"public import XXZ.{s}\n" for s in imports)
    p += "\n/-! Height-nine data produced by scripts/loom.py. -/\n\n@[expose] public section\nnoncomputable section\nnamespace XY.Square.Weld.Loom.Lace\nopen SquareBand.Strip.Lanes\nset_option Elab.async false\nset_option maxHeartbeats 200000000\nset_option maxRecDepth 32768\n\n"
    (B / (name + ".lean")).write_text(p + body + "\nend XY.Square.Weld.Loom.Lace\n")


data = integral()
W, R, L, M, G, H = trial(*data)


def tables():
    ls = []
    for k in range(9):
        code = ""
        for i in range(10 * k, min(10 * k + 10, 89)):
            code += (
                "def block"
                + str(i)
                + " (j : ℕ) : ℕ := "
                + tree(
                    [
                        packed(X, 32) if not W[i] & W[j] else "0"
                        for j, X in enumerate(M[i])
                    ],
                    var="j",
                )
                + "\n"
            )
        name = f"Input{k}"
        module(name, ["LoomSum"], code)
        ls.append("Lace." + name)
    code = "def bits (i : ℕ) : ℕ := " + tree(list(map(str, W))) + "\n"
    code += (
        "def moves (i j : ℕ) : ℕ := " + tree([f"block{i} j" for i in range(89)]) + "\n"
    )
    for label, T in [("left", L), ("right", R)]:
        code += (
            f"def {label} (i : ℕ) := splitRows 50 19 19 "
            + tree([packed(X, 50) for X in T])
            + "\n"
        )
    code += "def jump (i j : ℕ) := let t := moves i j; bif Nat.beq t 0 then [] else splitRows 32 19 19 t\n"
    code += "def board : Board := ⟨bits,right,left,jump⟩\n"
    module("Grid", ls, code)


tables()


def statistics():
    _, _, A, E, D = data
    a = (E @ A).trace(axis1=1, axis2=2)
    d = (E @ D).trace(axis1=1, axis2=2)
    code = "def node (i : ℕ) : ℤ := " + tree([str(x) for x in a]) + "\n"
    code += "def loss (i : ℕ) : ℤ := " + tree([str(x) for x in d]) + "\n"
    module("Measure", ["Lace.Grid", "LoomTrace"], code)
    for i in range(89):
        c = packed(pack(A[i] * (1 << 64) - D[i], 144), 144)
        code = f"""def total{i} := splitRows 144 19 19 {c}

theorem receipt{i} : board.Read {i} (node {i}) (loss {i}) :=
  board.read {i} (splitRows 64 19 19 {packed(G[i],64)})
    (splitRows 64 19 19 {packed(H[i],64)}) total{i} _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        module(f"Receipt{i}", ["Lace.Measure"], code)


statistics()


def close():
    module(
        "Tally",
        ["Lace.Measure", "LoomTotals"],
        """theorem tally : board.tallied node loss := by decide +kernel
""",
    )

    def span(i, j):
        if i + 1 == j:
            return f"(Board.Portion.one (u:=node) (v:=loss) (i:={i}) receipt{i})"
        k = (i + j) // 2
        return f"(Board.Portion.join {span(i,k)}\n    {span(k,j)})"

    code = f"""theorem allRead : board.Portion node loss 0 89 :=
  {span(0,89)}

def system := board.bundle allRead.accepted

theorem ready : system.Ready := (allRead.statistics tally).1

theorem permitted : system.Allowed board.display 8 := allRead.exclusion

theorem norm_le : system.Z ≤ 1.00000006 := (allRead.statistics tally).2.1

theorem particles : 1.91625787 ≤ system.population board.display 8 :=
  (allRead.statistics tally).2.2

theorem bound (h : system.Ledger board.display 8 2.6535044) :
    1.273432 < Csquare :=
  system.height_nine board.display ready permitted norm_le particles h
"""
    module("Strip", ["Lace.Tally"] + [f"Lace.Receipt{i}" for i in range(89)], code)


close()

unit = 10**12


def directions(data):
    from functools import lru_cache

    W, M, R, L, D = data
    sign = np.array([1] * 9 + [-1] * 10, dtype=object)

    @lru_cache(None)
    def left(a, i):
        return M[a, i] @ L[i]

    def env(a, x):
        return sum(
            left(a, i) @ M[i, x] for i, w in enumerate(W) if not (W[a] | W[x]) & w
        )

    def line(k, H):
        bit = (1 << k) * (1 if H else 3)
        pairs = [
            (i, W.index(w ^ bit))
            for i, w in enumerate(W)
            if w & bit == 1 << k and w ^ bit in W
        ]
        n = len(pairs)
        E = [env(y, x) for x, y in pairs]
        F = [a * sign[:, None] * sign for a in E]
        if H:
            X = [[f @ M[i, b] for j, b in pairs] for f, (i, a) in zip(F, pairs)]
            q = [
                sum((row[j] * X[j][i].T).sum() for j in range(n))
                for i, row in enumerate(X)
            ]
        else:
            q = [(f * a).sum() for f, a in zip(F, E)]
        amount = (2 * unit * sum(q)) // (1 << (294 if H else 230))
        l = ("H" if H else "V") + str(k)
        print(l, n, amount / float(unit), flush=True)
        name = "List" + l
        code = f"def line{l} : Board.Line :=\n  ⟨"
        for G in zip(*pairs):
            code += "(fun i => " + tree([f"({j} : Site)" for j in G]) + "),\n    "
        for T in E, F:
            code += (
                "(fun i => splitRows 144 19 19 "
                + tree([packed(pack(a, 144), 144) for a in T])
                + "),\n    "
            )
        code = code[:-6] + "⟩\n"
        if H:
            code += f"def sum{l} (i : ℕ) : ℤ := " + tree([f"({v})" for v in q]) + "\n"
        module(name, ["Lace.Grid", "LoomRange"], code)
        deps = ["Lace.Strip"]

        def parts(prefix, f, size):
            leaves = []
            for j in range(0, n, size):
                m = min(j + size, n)
                label = f"{prefix}{l}At{j}"
                module(
                    label,
                    ["Lace." + name],
                    f"""theorem ok{label} : Board.Piece ({f}) {j} {m} :=
  Board.Piece.part (by decide +kernel)
""",
                )
                deps.append("Lace." + label)
                leaves.append("ok" + label)

            def glue(xs):
                if len(xs) == 1:
                    return xs[0]
                t = len(xs) // 2
                return f"(Board.Piece.glue {glue(xs[:t])}\n    {glue(xs[t:])})"

            return glue(leaves)

        ok = parts("Check", f"board.fits line{l}", 4)
        if H:
            value = parts("Fee", f"board.matchPrice line{l} {n} sum{l}", 4)
            pay = f"""  board.payH line{l} allRead.accepted (by decide) valid{l} (by decide +kernel)
    sum{l} (board.charged line{l} {value})"""
        else:
            pay = f"""  board.payV line{l} allRead.accepted (q:={sum(q)})
    (by decide) valid{l} (by decide +kernel) (by decide +kernel)"""
        proof = (
            f"(by rw [show addUp {n} sum{l} = {sum(q)} by decide +kernel]; norm_num)"
            if H
            else "(by norm_num)"
        )
        code = f"""theorem valid{l} : board.checkLine line{l} {n} :=
  board.line_ok line{l} {ok}
    (by decide +kernel)

set_option exponentiation.threshold 512 in
theorem pay{l} : system.Bond (n:={3 if H else 2}) board.display (Bundle.bulk{l[0]} {k})
    ({amount}/{unit}) :=
{pay} {proof}
"""
        module("Pay" + l, deps, code)
        return amount

    horizontal = [line(k, True) for k in range(1, 8)]
    vertical = [line(k, False) for k in range(1, 7)]
    print("total", sum(horizontal + vertical) / unit)
    return horizontal, vertical


amounts = directions(data)


def collect(amounts):
    h, v = amounts
    deps = []
    body = "open Finset\n\n"
    for label, values, n in [("H", h, 3), ("V", v, 2)]:
        d = len(values) + 1
        name = f"internal{label}"
        refs = [f"Pay{label}{i}" for i in range(1, d)]
        deps.extend(["Lace." + item for item in refs])
        expr = (
            "".join(
                f"if k = {i} then {z}/{unit} else " for i, z in enumerate(values, 1)
            )
            + "0"
        )
        body += f"""def {name} (k : ℕ) : ℝ := {expr}

theorem interior{label} (k : ℕ) (hk : k ∈ Ico 1 {d}) :
    system.Bond (n:={n}) board.display (Bundle.bulk{label} k) ({name} k) := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  interval_cases k
"""
        for i in range(1, d):
            body += f"  · simpa [{name}] using pay{label}{i}\n"
        body += "\n"
    subtotal = sum(h + v)
    body += f"""theorem internal_sum :
    (∑ k ∈ Ico 1 8, internalH k) + (∑ k ∈ Ico 1 7, internalV k) =
      {subtotal}/{unit} := by
  norm_num [show Ico 1 8 = ({{1,2,3,4,5,6,7}}:Finset ℕ) by decide,
    show Ico 1 7 = ({{1,2,3,4,5,6}}:Finset ℕ) by decide,internalH,internalV]

theorem with_seams (x y : ℕ → ℝ)
    (hx : system.Across board.display 0 (x 0)) (ht : system.Across board.display 8 (x 8))
    (hy : system.Into board.display 0 1 (y 0)) (hu : system.Into board.display 8 7 (y 8))
    (hp : {2653504400000-subtotal}/{unit} ≤ x 0 + x 8 + y 0 + y 8) :
    1.273432 < Csquare := by
  refine bound ⟨internalH,internalV,x,y,interiorH,interiorV,hx,ht,hy,hu,?_⟩
  change 2.6535044 ≤ ((∑ k ∈ Ico 1 8, internalH k) + x 0 + x 8) +
    ((∑ k ∈ Ico 1 7, internalV k) + y 0 + y 8)
  linarith only [hp,internal_sum]
"""
    module("Interior", deps, body)


collect(amounts)


def mirror(X):
    z = np.array([1] * 9 + [-1] * 10, dtype=object)
    return z[:, None] * X * z


def channel(A, E, k, u, labels):
    W, M = A[:2]
    out = []
    for x, y in labels:
        z = np.zeros((19, 19), dtype=object)
        for j, w in enumerate(W):
            if (w >> k) & 1 == u and not (W[x] | W[y]) & w:
                z += M[x, j] @ E[j] @ M[j, y]
        out.append(z)
    return out


def pieces(root, fn, count, dep, size=4):
    refs = []
    imports = []
    for i in range(0, count, size):
        end = min(i + size, count)
        label = f"{root}Part{i}"
        module(
            label,
            dep,
            f"""set_option exponentiation.threshold 1024 in
theorem ok{label} : Board.Piece ({fn}) {i} {end} :=
  Board.Piece.part (by decide +kernel)
""",
        )
        refs.append("ok" + label)
        imports.append("Lace." + label)

    def glue(xs):
        if len(xs) == 1:
            return xs[0]
        n = len(xs) // 2
        return f"(Board.Piece.glue {glue(xs[:n])}\n    {glue(xs[n:])})"

    return imports, glue(refs)


def cols(label, dep, T, a, add=""):
    key = f"stack{label}"
    code = add + f"def {key} : Board.Double :=\n  ⟨"
    for S in (T, [mirror(x) for x in T]):
        code += (
            f"(fun i => splitRows {a} 19 19 "
            + tree([packed(pack(x, a), a) for x in S])
            + "),\n    "
        )
    code = code[:-6] + "⟩\n"
    module("Rows" + label, dep, code)
    return key


def dual(label, T, a, k, u, prev=None, fg=None, add=""):
    dep = ["LoomStep", "Lace.Strip"] if prev is None else ["Lace.Stage" + prev]
    if fg is not None:
        dep.append(f"Lace.Moves{k}")
    key = cols(label, dep, T, a, add)
    z = "board.left" if prev is None else f"stack{prev}.signed"
    pair = "Board.tab Board.tab" if fg is None else fg
    fn = f"Board.checkDouble {a} (board.channel {z} {a-96} {k} ({u}:ℤ)) {pair} {key}"
    im, r = pieces("Beam" + label, fn, len(T), ["Lace.Rows" + label])
    ps = "board.packed_L allRead.accepted" if prev is None else "ok" + prev + ".turn"
    if prev is None:
        f = f"near system board.display {k} {u}"
    elif a == 242:
        f = f"middle system board.display {k} {prev[-1]} {u}"
    else:
        l = f"({prev[-2]},{prev[-1]},{u})"
        f = f"bounce system board.display {k} {u} (middle system board.display {k} {prev[-2]} {prev[-1]})"
    kind = (
        f"Board.Diag {51+64*((a-50)//96)} {a}"
        if fg is None
        else f"Board.Tagged 243 {a} {len(T)} {pair}"
    )
    module(
        "Stage" + label,
        im,
        f"""set_option exponentiation.threshold 1024 in
theorem ok{label} : {kind} {key}
    ({f}) :=
  board.project_ok allRead.accepted (a:={a-96}) (k:={k}) (u:={u})
    (by decide) ({ps}) {r}
""",
    )


def diagonal():
    return list(zip(range(89), range(89)))


def nearTables(data, write=True):
    arms = {}
    for k in [0, 8]:
        for u in [0, 1]:
            key = f"N{k}{u}"
            T = channel(data, data[3], k, u, diagonal())
            arms[key] = T
            if write:
                dual(key, T, 146, k, u)
    return arms


words3 = [(0, 0), (0, 1), (1, 0)]


def horizontalSources(data, k):
    W = data[0]
    poses = [w for w in W if (w >> k) & 1]
    return [(W.index(w ^ (1 << k)), W.index(w)) for w in poses]


def sourceCode(data, k):
    G, F = zip(*horizontalSources(data, k))
    key = f"move{k}"
    code = f"def {key} : Board.Line :=\n  ⟨"
    for vals in (F, G):
        code += "(fun i => " + tree([f"({x} : Site)" for x in vals]) + "),\n    "
    code += "(fun _ => []),(fun _ => [])⟩\n"
    return key, code


def stages(data, arms, make=True):
    for k in [0, 8]:
        key, code = sourceCode(data, k)
        if make:
            module(f"Moves{k}", ["LoomStep", "Lace.Strip"], code)
        for u, v in words3:
            prev = f"N{k}{u}"
            name = f"B{k}{u}{v}"
            E = channel(data, [mirror(x) for x in arms[prev]], k, v, diagonal())
            arms[name] = E
            if make:
                dual(name, E, 242, k, v, prev)
            for mark in ["D", "F"]:
                fg = None
                Z = diagonal()
                if mark == "F":
                    fg = f"{key}.toCol {key}.fromCol"
                    Z = horizontalSources(data, k)
                out = channel(data, [mirror(x) for x in E], k, 0, Z)
                label = f"{mark}{k}{u}{v}"
                arms[label] = out
                if make:
                    dual(label, out, 338, k, 0, name, fg)
    return arms


def projected(data, arms):
    W, M, R, L, D = data
    for k in [0, 8]:
        pairs = horizontalSources(data, k)
        for u, v in words3:
            z = f"{k}{u}{v}"
            E = [mirror(x) for x in arms["D" + z]]
            T = channel(data, E, k, 1, diagonal())
            arms["P" + z] = T
            U = [mirror(x) for x in arms["F" + z]]
            Y = []
            for a, i in pairs:
                r = np.zeros((19, 19), dtype=object)
                for j, ((b, f), g) in enumerate(zip(pairs, U)):
                    if not (W[i] & W[b] or W[f] & W[a]):
                        r += M[i, b] @ g @ M[f, a]
                Y.append(r)
            arms["A" + z] = Y


def charges(data, arms):
    projected(data, arms)
    W, M, R, L, D = data
    m = (L @ D).trace(axis1=1, axis2=2).sum()
    out = {"m": int(m)}
    signed = lambda X: [mirror(x) for x in X]
    for k in [0, 8]:
        for i, (x, y) in enumerate(words3):
            l = f"{k}{x}{y}"
            for j, (u, v) in enumerate(words3):
                r = f"{k}{u}{v}"
                tag = f"{k}{i}{j}"
                P = sum(
                    (a * b.T).sum()
                    for (a, b, w) in zip(arms["P" + l], signed(arms["D" + r]), W)
                    if not (w >> k) & 1
                )
                A = sum(
                    (a * b.T).sum()
                    for (a, b) in zip(arms["A" + l], signed(arms["F" + r]))
                )
                V = [
                    sum(
                        (a * b.T).sum()
                        for (a, b, w) in zip(signed(arms["D" + l]), arms["D" + r], W)
                        if (w >> k) & 1 == s
                    )
                    for s in [0, 1]
                ]
                out[tag] = (P, A, V)
    return out


def emitProjected(data, arms):
    for k in [0, 8]:
        for u, v in words3:
            z = f"{k}{u}{v}"
            for mark in ["P", "A"]:
                label = mark + z
                key = "panel" + label
                ref = ("D" if mark == "P" else "F") + z
                T = arms[label]
                count = len(T)
                table = tree(
                    [
                        (
                            packed(pack(x, 434), 434)
                            if mark != "P" or not ((data[0][i] >> k) & 1)
                            else "0"
                        )
                        for i, x in enumerate(T)
                    ]
                )
                module(
                    "Panel" + label,
                    ["LoomLengths", "Lace.Stage" + ref],
                    f"def {key} (i : ℕ) := splitRows 434 19 19 {table}\n",
                )
                expr = (
                    f"board.testP {k}"
                    if mark == "P"
                    else f"board.testA move{k} {count}"
                )
                expr += f" stack{ref} {key}"
                deps, proof = pieces(
                    "Bar" + label, expr, count, ["Lace.Panel" + label], 6
                )
                module(
                    "Total" + label,
                    deps,
                    f"""theorem ok{label} : Board.Piece ({expr}) 0 {count} :=
  {proof}
""",
                )


def choose(out):
    from fractions import Fraction as F

    scale = 1 << 550
    bad = 8 * out["m"] * (1 << (550 - 166))
    r = {}
    for k in [0, 8]:
        total = 0
        for i in range(3):
            for j in range(3):
                tag = f"{k}{i}{j}"
                P, A, V = out[tag]
                Q = out[f"{k}{j}{i}"][0]
                scale0 = 10**10
                tw = isqrt((Q + bad) * (scale0**2) // (P + bad))
                t = F(tw, scale0)
                w = ((P + bad) * t + (Q + bad) / t) / 2
                rw = (2 * A * scale0) // w
                step = F(rw, scale0)
                earn = 2 * step * A - step**2 * w / 2
                cost = (earn * 10**12) // scale
                r[tag] = tw, rw, cost
                total += cost
        print(k, total, total / 2e12, flush=True)
    return r


def witnesses(data, out, choice):
    unit = 10**12
    module(
        "Payment",
        ["LoomWitness", "Lace.Strip"],
        f"""theorem m_eq : system.m = combined {out['m']} :=
  combine_loss allRead (by decide +kernel)
""",
    )
    totals = []
    for k in [0, 8]:
        n = len(horizontalSources(data, k))
        body = f"""theorem rules{k} : board.rules move{k} {n} {k} := by decide +kernel
"""
        for i, (a, b) in enumerate(words3):
            j = data[0].index(a << k)
            z = data[0].index(b << k)
            body += f"""
theorem present{k}{i} : board.inhabited {k} (words {i}) :=
  board.inhabit (a:={j}) (b:={z}) (c:=0) (words {i}) (by decide +kernel)
"""
        module(f"Rules{k}", [f"Lace.Moves{k}", "Lace.Payment"], body)
        numerators = []
        refs = []
        keys = []
        for i, (x, y) in enumerate(words3):
            row = []
            for j, (u, v) in enumerate(words3):
                tag = f"{k}{i}{j}"
                l = f"{k}{x}{y}"
                r = f"{k}{u}{v}"
                P, A, V = out[tag]
                tw, rw, cost = choice[tag]
                row.append(f"({cost}/{unit})")
                numerators.append(cost)
                refs.append(f"Lace.Bank{tag}")
                keys.append(tag)
                dep = [
                    f"Lace.TotalP{l}",
                    f"Lace.TotalA{l}",
                    f"Lace.StageD{r}",
                    f"Lace.StageF{r}",
                    "Lace.Payment",
                ]
                code = f"""set_option exponentiation.threshold 1024

theorem weight{tag} :
    massH system board.display {k} (words {i}) (words {j}) 1 0 = Board.rate {P} :=
  board.proved_weight allRead.accepted (k:={k}) (l:=words {i}) (r:=words {j})
    okD{l} okD{r} okP{l} (by decide +kernel)

theorem gain{tag} :
    board.earns allRead.accepted move{k} {n} {k} (words {i}) (words {j}) = Board.rate {A} :=
  board.proved_gain allRead.accepted move{k} (n:={n}) (k:={k}) (l:=words {i}) (r:=words {j})
    (by decide) okF{l} okF{r} okA{l} (by decide +kernel)
"""
                for w in (0, 1):
                    code += f"""
theorem density{tag}At{w} :
    massV system board.display {k} (words {i}) (words {j}) {w} = ((2:ℝ)^486)⁻¹ * ({V[w]}:ℤ) :=
  board.proved_mass allRead.accepted (k:={k}) (l:=words {i}) (r:=words {j})
    (P:={V[w]}) okD{l} okD{r} (by decide +kernel)
"""
                module("Bank" + tag, dep, code)
        cells = []
        amounts = []
        for tag in keys:
            _, i, j = tag
            tw, rw, cost = choice[tag]
            amounts.append(f"({cost}/{unit})")
            cells.append(
                f"""theorem along{tag} :
    system.Cell board.display {k} (hop {k}) (hop {k}) (rowH (words {i}) (words {j}) 1 0)
      ({cost}/{unit}) :=
  board.selected move{k} allRead.accepted (n:={n}) (k:={k}) (l:=words {i}) (r:=words {j})
    (t:={tw}/10000000000) (z:={rw}/10000000000)
    ready (by decide) (by decide) rules{k} present{k}{i} present{k}{j} m_eq
    weight{tag} weight{k}{j}{i} gain{tag} (by norm_num)
    (by norm_num [Board.sentCost,weigh,Board.rate,combined])
"""
            )
        table = (
            "!["
            + ",\n    ".join(
                "![" + ",".join(amounts[i * 3 : i * 3 + 3]) + "]" for i in range(3)
            )
            + "]"
        )
        answer = sum(numerators)
        totals.append(answer)
        code = (
            "set_option exponentiation.threshold 1024\n\n"
            + "\n".join(cells)
            + f"""
def amount{k} (p : Fin 3 × Fin 3) : ℝ :=
  {table} p.1 p.2

theorem horizontal{k} : system.Across board.display {k} ({answer}/{2*unit}) := by
  refine across_words system board.display {k} words words_inj amount{k} _ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j
"""
            + "".join(f"    · exact along{tag}\n" for tag in keys)
            + f"""  rw [full]
  norm_num [amount{k}]
"""
        )
        module(f"Horizontal{k}", [f"Lace.Rules{k}"] + refs, code)
    limit = 2 * 425154885685 - sum(totals)
    print("Y threshold", limit / (2 * unit), flush=True)
    module(
        "Across",
        ["Lace.Interior", "Lace.Horizontal0", "Lace.Horizontal8"],
        f"""def edges (k : ℕ) : ℝ :=
  if k = 0 then {totals[0]}/{2*unit} else {totals[1]}/{2*unit}

theorem with_vertical (x y : ℝ)
    (hx : system.Into board.display 0 1 x) (hy : system.Into board.display 8 7 y)
    (hc : {limit}/{2*unit} ≤ x+y) : 1.273432 < Csquare := by
  refine with_seams edges (fun i => if i = 0 then x else y) horizontal0 horizontal8 hx hy ?_
  norm_num [edges]
  linarith
""",
    )


arms = stages(data, nearTables(data))
out = charges(data, arms)
emitProjected(data, arms)
choice = choose(out)
witnesses(data, out, choice)
