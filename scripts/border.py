#!/usr/bin/env python3
"""Regenerate Lace (by importing loom) and Weft in the chosen XXZ directory.

Use --checks and --out as for loom.py. Only the integer arrays j and v are
read from inward.npz. Lean verifies their entries independently.
"""
import hashlib
import numpy as np
from loom import ROOT, args, words3, pack, packed, tree, mirror, data, out


from itertools import product
import time

S = [x for x in range(16) if not x & (2 * x)]
T = [x << 4 for x in range(32) if not x & (2 * x)]


def physical(k, x):
    return x if k == 0 else int(f"{x:09b}"[::-1], 2)


def index(data, k):
    W = data[0]

    def num(l, h):
        x = physical(k, l + h)
        return W.index(x) if x in W else -1

    return np.array([[num(l, h) for h in T] for l in S])


def tails(i):
    return [
        (a, b)
        for a, b in product(range(8), repeat=2)
        if (S[a] & 1) == words3[i][1] and not S[b] & 1 and not S[a] & S[b]
    ]


def branches(i):
    return [(m, a, b) for m in range(8) for a, b in tails(i) if not S[m] & S[b]]


def compute_roots(data, k, u):
    W, M, R, L, D = data
    idx = index(data, k)
    E = {}
    for a, b in product(range(8), repeat=2):
        if a > b:
            continue
        for h in range(13):
            x, y = idx[a, h], idx[b, h]
            Z = np.zeros((19, 19), dtype=object)
            if min(x, y) >= 0:
                for z, w in enumerate(W):
                    if w >> k & 1 == u and not (W[x] | W[y]) & w:
                        Z += M[x, z] @ L[z] @ M[z, y]
            Q = mirror(Z)
            E[a, b, h] = Q
            E[b, a, h] = Q.T
    return E


def compute_forks(data, k, i, E):
    W, M, R, L, D = data
    idx = index(data, k)
    F = {}
    for j, (a, b) in enumerate(tails(i)):
        for z, (c, d) in enumerate(tails(i)[: j + 1]):
            for h in range(13):
                x, y = idx[b, h], idx[d, h]
                Z = np.zeros((19, 19), dtype=object)
                if min(x, y) >= 0:
                    for l in range(13):
                        u, v = idx[a, l], idx[c, l]
                        if min(u, v) >= 0 and not ((W[x] & W[u]) | (W[v] & W[y])):
                            Z += M[x, u] @ E[a, c, l] @ M[v, y]
                Q = mirror(Z)
                F[j, z, h] = Q
                F[z, j, h] = Q.T
    return F


def compute_leaves(data, k, i, F):
    W, M, R, L, D = data
    idx = index(data, k)
    labels = branches(i)
    N = len(labels)
    G = np.zeros((N, N, 13, 19, 19), dtype=np.int64)
    start = time.time()
    for j, (m, a, b) in enumerate(labels):
        if j % 10 == 0:
            print("leaf", k, i, j, N, round(time.time() - start, 1), flush=True)
        ix = tails(i).index((a, b))
        for z, (n, c, d) in enumerate(labels[: j + 1]):
            iy = tails(i).index((c, d))
            for h in range(13):
                x, y = idx[m, h], idx[n, h]
                if min(x, y) < 0:
                    continue
                Z = np.zeros((19, 19), dtype=object)
                for l in range(13):
                    u, v = idx[b, l], idx[d, l]
                    if min(u, v) >= 0 and not ((W[x] & W[u]) | (W[v] & W[y])):
                        Z += M[x, u] @ F[ix, iy, l] @ M[v, y]
                G[j, z, h] = Z >> 174
                G[z, j, h] = G[j, z, h].T
    return G


def weft(name, imports, body):
    subdir = args.out / "Weft"
    subdir.mkdir(parents=True, exist_ok=True)
    code = "module\n\n" + "".join(f"public import XXZ.{s}\n" for s in imports)
    code += """
/-! Height-nine certificates produced by scripts/border.py. -/
@[expose] public section
noncomputable section

namespace XY.Square.Weld.Loom.Weft
open SquareBand.Strip.Lanes Lace Board
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

"""
    (subdir / (name + ".lean")).write_text(
        code + body.rstrip() + "\n\nend XY.Square.Weld.Loom.Weft\n"
    )


def unite(names, thm="Board.Piece.glue"):
    if len(names) == 1:
        return names[0]
    n = len(names) // 2
    return f"({thm} {unite(names[:n],thm)}\n    {unite(names[n:],thm)})"


def blocks(prefix, fn, count, dep, size, start=0):
    refs = []
    imports = []
    for i in range(start, start + count, size):
        end = min(i + size, start + count)
        label = f"{prefix}Part{i}"
        weft(
            label,
            dep,
            f"""theorem ok{label} : Board.Piece ({fn}) {i} {end} :=
  Board.Piece.part (by decide +kernel)
""",
        )
        refs.append("ok" + label)
        imports.append("Weft." + label)
    return imports, unite(refs)


def chart_code(data):
    code = ""
    for k in [0, 8]:
        idx = index(data, k)
        values = []
        for a in range(8):
            for j in range(13):
                t = idx[a, j]
                values.append(
                    f"Sum.inl ({t}:Site)"
                    if t >= 0
                    else f"Sum.inr ({physical(k,S[a]+T[j])}:Fin 512)"
                )
        code += f"def map{k} (x : Small) (h : High) : Wide :=\n  let i := x.val*13+h.val\n  {tree(values)}\n"
    for i in [0, 1, 2]:
        A = tails(i)
        B = branches(i)
        labels = [f"({x},{y})" for x, y in A]
        code += f"\ndef tails{i} (i : ℕ) : Tail := {tree(labels)}\n"
        lookup = [
            str(A.index((x, y))) if (x, y) in A else "0"
            for x in range(8)
            for y in range(8)
        ]
        code += f"def idx{i} (x : Tail) : ℕ :=\n  let i := x.1.val*8+x.2.val\n  {tree(lookup)}\n"
        labels = [f"({x},{A.index((y,z))})" for x, y, z in B]
        code += f"def prev{i} (i : ℕ) : Small × Fin {len(A)} := {tree(labels)}\n"
        code += (
            f"def label{i} (i : ℕ) : Branch := ((prev{i} i).1,tails{i} (prev{i} i).2)\n"
        )
    weft("Charts", ["LoomScan", "Lace.Strip"], code)


def raw_table(name, vals, imports, size=72):
    names, links = [], []
    for i in range(0, len(vals), size):
        file = f"Pack{name}At{i}"
        part = vals[i : i + size]
        code = f"def raw{name}At{i} (i : ℕ) : ℕ := {tree(part,i)}\n"
        weft(file, imports, code)
        names.append("Weft." + file)
        links.append(f"raw{name}At{i} i")
    return names, f"def raw{name} (i : ℕ) := {tree(links,var=f'(i/{size})')}\n"


def formula(name, entry, N, w):
    z = packed(pack(np.zeros((19, 19), dtype=object), w), w)
    vals = []
    for x, y, h in product(range(N), range(N), range(13)):
        F = entry(x, y, h)
        vals.append(packed(pack(F, w), w) if F.any() else "0")
    names, code = raw_table(name, vals, ["Weft.Charts"])
    code += f"""def values{name} (i j : ℕ) (h : High) :=
  let v := raw{name} ((i*{N}+j)*13+h.val)
  splitRows {w} 19 19 (bif Nat.beq v 0 then {z} else v)
"""
    return names, code


def saw_roots(k, u, E):
    name = f"Root{k}{u}"
    n = 8
    imports, code = formula(name, lambda x, y, h: E[x, y, h], n, 146)
    ident = f"root{k}{u}"
    code += f"def {ident} : Roots := fun x y => values{name} x.val y.val\n"
    weft("Table" + name, imports, code)
    deps, proof = blocks(
        "Bind" + name,
        f"Lace.board.rootTest {k} {u} map{k} {ident}",
        n * n * 13,
        ["Weft.Table" + name],
        8,
    )
    weft(
        "Sound" + name,
        deps,
        f"""theorem ok{name} : ∀ x y i, Lace.board.Rooted allRead.accepted {k} {u} map{k} {ident} x y i :=
  Lace.board.all_roots allRead.accepted (k:={k}) (u:={u}) (f:=map{k}) (R:={ident})
    {proof}
""",
    )


def saw_forks(k, i, F):
    name = f"Fork{k}{i}"
    u = words3[i][0]
    n = len(tails(i))
    imports, code = formula(name, lambda a, b, r: F[a, b, r], n, 242)
    ident = f"fork{k}{i}"
    code += f"def {ident} : Forks := fun x y => values{name} (idx{i} x) (idx{i} y)\n"
    weft("Table" + name, imports, code)
    deps, proof = blocks(
        "Bind" + name,
        f"Lace.board.forkTest {n} tails{i} map{k} root{k}{u} {ident}",
        n * n * 13,
        ["Weft.Table" + name, f"Weft.TableRoot{k}{u}"],
        20,
    )
    weft(
        "Sound" + name,
        [*deps, f"Weft.SoundRoot{k}{u}"],
        f"""theorem ok{name} : ∀ x y : Fin {n}, ∀ r,
    Lace.board.Forked allRead.accepted {k} {u} map{k} {ident} (tails{i} x) (tails{i} y) r :=
  Lace.board.all_forks allRead.accepted (n:={n}) (k:={k}) (u:={u}) (T:=tails{i}) (f:=map{k}) (F:={ident}) okRoot{k}{u}
    {proof}
""",
    )


def saw_leaves(k, i, G, cap=8):
    B = branches(i)
    n = len(B)
    t = f"{k}{i}"
    name = f"Leaf{t}"
    ident = f"leaf{t}"
    assert G.shape == (n, n, 13, 19, 19)
    mask = np.uint64(1 << 63)

    def packed64(v):
        if not v.any():
            return "0"
        return hex(
            int.from_bytes(
                (v.view(np.uint64) ^ mask).astype("<u8", copy=False).tobytes(),
                byteorder="little",
            )
        )

    values = [
        packed64(G[x, y, h]) for x in range(n) for y in range(x + 1) for h in range(13)
    ]
    names, code = raw_table(name, values, ["Weft.Charts", "LoomLeaves"], 208)
    z = hex(
        int.from_bytes(np.full(361, mask, dtype="<u8").tobytes(), byteorder="little")
    )
    code += f"""def {ident} (j l : ℕ) (r : High) :=
  let v := raw{name} ((j*(j+1)/2+l)*13+r.val)
  splitRows 64 19 19 (bif Nat.beq v 0 then {z} else v)
"""
    weft("Table" + name, names, code)
    stops = [0]
    remain = 0
    for x in range(n):
        for y in range(x + 1):
            if remain >= cap:
                stops.append((x * n + y) * 13)
                remain = 0
            remain += 1
    stops.append(n * n * 13)
    refs = []
    deps = []
    fn = f"Lace.board.leafTest {n} label{i} map{k} fork{t} {ident}"
    for lo, end in zip(stops, stops[1:]):
        label = f"Bind{name}Part{lo}"
        weft(
            label,
            ["Weft.Table" + name, "Weft.TableFork" + t],
            f"""theorem ok{label} : Board.Piece ({fn}) {lo} {end} :=
  Board.Piece.part (by decide +kernel)
""",
        )
        refs.append("ok" + label)
        deps.append("Weft." + label)
    if len(refs) > 32:
        proofs = []
        imports = []
        for j in range(0, len(refs), 32):
            label = f"Batch{name}At{j}"
            weft(
                label,
                deps[j : j + 32],
                f"""theorem ok{label} : Board.Piece ({fn}) {stops[j]} {stops[min(j+32,len(refs))]} :=
  {unite(refs[j:j+32])}
""",
            )
            proofs.append("ok" + label)
            imports.append("Weft." + label)
        refs, deps = proofs, imports
    u = words3[i][0]
    weft(
        "Sound" + name,
        [*deps, f"Weft.SoundFork{t}"],
        f"""theorem ok{name} : Lace.board.ReadLeg allRead.accepted {k} {u} {n} label{i} map{k} {ident} :=
  Lace.board.all_leaves allRead.accepted (n:={n}) (k:={k}) (u:={u}) (T:=tails{i}) (f:=map{k}) (F:=fork{t})
    (X:={ident}) prev{i} okFork{t} {unite(refs)}
""",
    )


def profile(i, j):
    Q = branches(i)
    R = branches(j)
    old = [
        (m, u, v)
        for m in range(8)
        for u, p in enumerate(Q)
        if p[0] == m
        for v, q in enumerate(R)
        if q[0] == m
    ]
    M = sorted(range(8), key=lambda b: S[b] & 1)
    steps = []
    places = {}
    z = []
    for m in M:
        P = [u for u, p in enumerate(Q) if p[0] == m]
        V = [v for v, q in enumerate(R) if q[0] == m]
        step = (m, len(z), P, V)
        for u, v in product(P, V):
            places[(m, u, v)] = len(z)
            z.append((m, u, v))
        steps.append(step)
    perm = np.array([old.index(x) for x in z])
    return steps, z, perm


def reduced_integers(i, j, L, R):
    steps, z, perm = profile(i, j)
    n = len(z)
    A = np.zeros((n, n), dtype=object)
    coeff = np.array([1] * 9 + [-1] * 10, dtype=np.float64)
    sig = np.tile(np.outer(coeff, coeff).reshape(-1), 13)

    def layer(Y, a):
        W = Y >> (a * 16)
        if a < 3:
            W = W & 65535
        return W.astype(np.float64)

    for m, b, P, Q in steps:
        for t, a, U, V in steps:
            if b < a:
                continue
            X = L[np.ix_(P, U)].reshape(len(P) * len(U), -1)
            Y = R[np.ix_(Q, V)].reshape(len(Q) * len(V), -1)
            xs = [layer(X, j) for j in range(4)]
            ys = [layer(Y, j) * sig for j in range(4)]
            Z = 0
            for h in reversed(range(7)):
                tt = sum(xs[j] @ ys[h - j].T for j in range(4) if 0 <= h - j < 4)
                assert np.max(np.abs(tt)) < 2**53
                Z = Z * 65536 + tt.astype(np.int64).astype(object)
            H = (
                Z.reshape(len(P), len(U), len(Q), len(V))
                .transpose(0, 2, 1, 3)
                .reshape(len(P) * len(Q), -1)
            )
            A[b : b + H.shape[0], a : a + H.shape[1]] = H
            A[a : a + H.shape[1], b : b + H.shape[0]] = H.T
    return A


def tree_uneven(labels, starts):
    if len(labels) == 1:
        return labels[0]
    n = len(labels) // 2
    return f"(bif Nat.blt i {starts[n]} then {tree_uneven(labels[:n],starts[:n])} else {tree_uneven(labels[n:],starts[n:])})"


def first_layout(i, j):
    steps, z, _ = profile(i, j)
    suffix = f"{i}{j}"
    bym = sorted(steps)
    labels = [f"⟨{start},{len(P)},{len(Q)},{P[0]},{Q[0]}⟩" for m, start, P, Q in bym]
    loc = [
        f"⟨{m},(i-{start})/{len(Q)},(i-{start})%{len(Q)}⟩" for m, start, P, Q in steps
    ]
    left = [f"{P[0]}+(i-{start})/{len(Q)}" for m, start, P, Q in steps]
    right = [f"{Q[0]}+(i-{start})%{len(Q)}" for m, start, P, Q in steps]
    starts = [s for m, s, P, Q in steps]
    code = f"""def groups{suffix} (i : ℕ) : BlockPlan := {tree(labels)}

def at{suffix} (i : ℕ) : Location := {tree_uneven(loc,starts)}

def plan{suffix} : Plan := ⟨groups{suffix},at{suffix}⟩

def left{suffix} : StripLabels :=
  ⟨label{i},fun i => {tree_uneven(left,starts)}⟩

def right{suffix} : StripLabels :=
  ⟨label{j},fun i => {tree_uneven(right,starts)}⟩

theorem good{suffix} : SquareBand.Strip.Test.each {len(z)} (plan{suffix}.good left{suffix} right{suffix}) :=
  by decide +kernel

theorem fitsL{suffix} : left{suffix}.fits {len(z)} {len(branches(i))} :=
  by decide +kernel

theorem fitsR{suffix} : right{suffix}.fits {len(z)} {len(branches(j))} :=
  by decide +kernel

theorem same{suffix} : SquareBand.Strip.Test.each {len(z)} (left{suffix}.same right{suffix}) :=
  by decide +kernel
"""
    weft("Plan" + suffix, ["LoomPanels", "Weft.Charts"], code)


def blade(k, i):
    t = f"{k}{i}"
    z = hex(
        int.from_bytes(np.full(361, 1 << 63, dtype="<u8").tobytes(), byteorder="little")
    )
    weft(
        "Blade" + t,
        ["LoomPanels", f"Weft.TableLeaf{t}"],
        f"""
def blade{t} (j l : ℕ) (r : High) :=
  let v := rawLeaf{t} ((j*(j+1)/2+l)*13+r.val)
  bif Nat.beq v 0 then {z} else v

theorem blade{t}_eq : Contraction.rows blade{t} = leaf{t} := rfl
""",
    )


def mat_code(k, i, j, A):
    t = f"{k}{i}{j}"
    n = len(A)
    vals = []
    for row in range(n):
        v = (A[row, : row + 1] >> 69).astype(np.int64)
        vals.append(
            hex(
                int.from_bytes(
                    (v.view(np.uint64) ^ np.uint64(1 << 63))
                    .astype("<u8", copy=False)
                    .tobytes(),
                    "little",
                )
            )
        )
    names, code = raw_table("Contact" + t, vals, ["LoomPanels", "Weft.Charts"], 40)
    weft("Matrix" + t, names, code)


def rectangular_code(k, i, j):
    t = f"{k}{i}{j}"
    suffix = f"{i}{j}"
    refs = (
        [f"Weft.Blade{k}{i}"]
        + ([f"Weft.Blade{k}{j}"] if i != j else [])
        + [f"Weft.Plan{suffix}", "Weft.Matrix" + t]
    )
    steps = sorted(profile(i, j)[0])
    outputs = []
    rows = []
    for m, _, P, Q in steps:
        for l, _, U, V in steps:
            if l > m:
                outputs.append("  · exact absurd h (by decide +kernel)")
                continue
            limitX = len(P) * len(U)
            limitY = len(Q) * len(V)
            ident = t + f"{m}{l}"
            label = "Area" + ident
            cap = 48 if l == m else 60
            deps = []
            across = []
            expr = f"blade{k}{i} blade{k}{j} rawContact{t} (plan{suffix}.cell {m}) (plan{suffix}.cell {l})"

            def batches(top):
                parts = (top + cap - 1) // cap
                return [
                    (t * top // parts, (t + 1) * top // parts) for t in range(parts)
                ]

            for x, y in batches(limitX):
                down = []
                for a, b in batches(limitY):
                    key = f"Tile{ident}From{x}By{a}"
                    weft(
                        key,
                        refs,
                        f"""theorem ok{key} :
    Area (planeTest {expr}) {x} {y} {a} {b} :=
  Area.part (by decide +kernel)
""",
                    )
                    deps.append("Weft." + key)
                    down.append("ok" + key)
                across.append(unite(down, "Area.cols"))
            weft(
                label,
                deps,
                f"""theorem ok{label} : Panel {expr} :=
  {unite(across,"Area.rows")}
""",
            )
            rows.append("Weft." + label)
            outputs.append(f"  · exact ok{label}")
    weft(
        "Panels" + t,
        rows,
        f"""theorem checked{t} :
    Panels blade{k}{i} blade{k}{j} rawContact{t} plan{suffix} := by
  intro i j h
  fin_cases i <;> fin_cases j
"""
        + "\n".join(outputs),
    )
    N = len(profile(i, j)[1])
    weft(
        "Reduced" + t,
        ["Weft.Panels" + t, f"Weft.SoundLeaf{k}{i}"]
        + ([f"Weft.SoundLeaf{k}{j}"] if i != j else []),
        f"""theorem reduced{t} :
    Nearby (Lace.board.contact allRead.accepted {k} map{k} (words {i}) (words {j})
      left{suffix} right{suffix} {N}) rawContact{t} := by
  refine Lace.board.resolved allRead.accepted ready fitsL{suffix} fitsR{suffix} same{suffix}
    good{suffix} ?_ ?_ checked{t}
  · rw [blade{k}{i}_eq]; exact okLeaf{k}{i}
  · rw [blade{k}{j}_eq]; exact okLeaf{k}{j}
""",
    )


from fractions import Fraction as Exact


def score_bounds(H, J, a, b, tn, td, plus, C, B, den0, den1, mass):
    n = len(J)
    assert n <= 1500 and np.max(np.abs(J)) <= 1 << 26
    A = H >> 69
    assert np.max(np.abs(A)) < 2**63
    plusCount = int(sum(plus))
    floor = n - plusCount
    Jminus = np.ascontiguousarray(J[:floor].T)
    Jplus = np.ascontiguousarray(J[floor:].T)
    assert n * (1 << 52) < (1 << 63)
    weight = (Jminus @ Jminus.T).astype(object) * (tn**2) + (Jplus @ Jplus.T).astype(
        object
    ) * (td**2)
    row = (A * weight).sum(axis=1)
    S = int(row.sum())
    X = int(A[(C != 0) & plus[:, None]].sum())
    Y = int(A[(B != 0) & plus[:, None]].sum())
    tx = Exact(tn, td)
    sy = Exact(a, b)
    denom = (
        tx * (Exact(den1, 2**486) + 7 * Exact(mass, 2**166))
        + (Exact(den0, 2**486) + 7 * Exact(mass, 2**166)) / tx
    ) / 2
    loss = Exact(S, (1 << 69) * 2 * (a * b) ** 2 * tn * td)
    adj = Exact(31, 10**20)
    first = (
        sy * (Exact(X, 1 << 69) - n**2 * adj) + (Exact(Y, 1 << 69) - n**2 * adj) / sy
    )
    upper = loss + 16 * n**3 * adj
    r = round((first / denom) * 10**10)
    rate = Exact(r, 10**10)
    gain = rate * first - (rate**2 * denom + upper) / 2
    cost = int(gain * 10**12)
    print(
        "check",
        n,
        rate,
        float(denom),
        float(first),
        float(loss),
        float(gain),
        cost,
        flush=True,
    )
    return dict(
        S=S, X=X, Y=Y, r=r, cost=cost, n=n, a=a, b=b, tn=tn, td=td, cut=floor, row=row
    )


def extract(i, j):
    z = profile(i, j)[1]
    B = branches(i)
    T = branches(j)
    n = len(z)
    view = [(S[m], B[u][1:], T[v][1:]) for m, u, v in z]
    indices = {a: h for h, a in enumerate(view)}
    joined = np.zeros((n, n), np.int64)
    removed = joined.copy()
    plus = np.array([bool(m & 1) for m, u, v in view])
    for h, (m, u, v) in enumerate(view):
        if not (m & 1):
            continue
        for shift, D in [(3, joined), (1, removed)]:
            k = indices.get((m ^ shift, u, v))
            if k is not None:
                D[h, k] = 1
                D[k, h] = 1
    return plus, joined, removed


def partners(D):
    assert np.all(D == D.T)
    assert np.all((D == 0) | (D == 1))
    assert np.max(D.sum(axis=1)) == 1
    return np.where(D.any(axis=1), np.argmax(D, axis=1), len(D))


def draw_moves(i, j, C, B):
    t = f"{i}{j}"
    n = len(C)
    code = ""
    for name, W in [("inward", C), ("remove", B)]:
        code += f"""def {name}{t} (i : ℕ) : ℕ :=
  {tree(list(map(str,partners(W))))}

"""
    weft("Moves" + t, ["LoomGram", "Weft.Charts"], code)


def draw_bid(k, i, j, F, J):
    suffix = f"{i}{j}"
    t = f"{k}{suffix}"
    n = len(J)

    def hex27(col):
        digs = ((col.astype(np.int64) + (1 << 26))[:, None] >> np.arange(27)) & 1
        return hex(
            int.from_bytes(
                np.packbits(digs.astype(np.uint8), bitorder="little").tobytes(),
                "little",
            )
        )

    values = list(map(hex27, J.T))
    names, code = raw_table("Trial" + t, values, ["LoomGram", "Weft.Charts"], 56)
    w = tree(list(map(lambda x: f"({x})", F["row"])))
    pars = ",".join(str(F[field]) for field in ("a", "b", "tn", "td", "cut", "r"))
    code += f"""
def bid{t} : Bid {n} :=
  ⟨{pars},inward{suffix},remove{suffix},rawTrial{t},rawContact{t}⟩
"""
    weft("Offer" + t, names + ["Weft.Moves" + suffix, "Weft.Matrix" + t], code)
    weft(
        "Scores" + t,
        ["Weft.Offer" + t],
        f"""
def scores{t} (i : ℕ) : ℤ :=
  {w}
""",
    )
    weft(
        "Skew" + t,
        ["Weft.Offer" + t],
        f"""
theorem fits{t} : bid{t}.Fits := by decide +kernel

theorem opp{t} : bid{t}.Opposite :=
  Bid.opposite_test fits{t} (by decide +kernel)
""",
    )


def draw_charts(k):
    weft(
        f"Valid{k}",
        ["LoomDeposit", "Weft.Charts"],
        f"""
theorem split{k} : Separated map{k} := by
  unfold Separated
  decide +kernel

theorem paint{k} : Lace.board.Painted {k} map{k} := by
  unfold Painted
  decide +kernel
""",
    )


def draw_slots(i, j):
    t = f"{i}{j}"
    z = profile(i, j)[1]
    n = len(z)
    W = [0] * 8
    X = branches(i)
    Y = branches(j)
    for x, (m, u, v) in enumerate(z):
        a, b = X[u][1:]
        c, d = Y[v][1:]
        step = 64 * (8 * a + b) + 8 * c + d
        W[m] += x << (11 * step)
    cut = sum(1 for m, u, v in z if S[m] & 1 == 0)
    weft(
        "Unique" + t,
        ["LoomDeposit", "Weft.Plan" + t, "Weft.Moves" + t],
        f"""
def inverse{t} (i : ℕ) : ℕ :=
  {tree(list(map(hex,W)))}

theorem injective{t} : Function.Injective (assigned left{t} right{t} {n}) :=
  unique_ok (W:=inverse{t}) (by decide +kernel)

theorem motion{t} : Paired {n} {cut} inward{t} := paired_test (by decide +kernel)
theorem vacancy{t} : Paired {n} {cut} remove{t} := paired_test (by decide +kernel)
""",
    )


def location(k, i, j):
    t = f"{k}{i}{j}"
    label = f"{i}{j}"
    into = 1 if k == 0 else 7
    decl = ""
    for flip in range(1 + (i != j)):
        if flip:
            l, r, y, z, m, inj = (
                j,
                i,
                "right",
                "left",
                f"{k}{j}{i}",
                f"(inj_reverse same{label} injective{label})",
            )
        else:
            l, r, y, z, m, inj = i, j, "left", "right", t, f"injective{label}"
        decl += f"""
theorem place{m} : Lace.board.Placement {k} {into} map{k} (words {l}) (words {r})
    {y}{label} {z}{label} bid{t} :=
  ⟨{inj},by decide +kernel,by decide +kernel,by decide +kernel⟩
"""
    weft("Location" + t, ["Weft.Unique" + label, "Weft.Offer" + t], decl)


def draw_grant(k, i, j, F):
    t = f"{k}{i}{j}"
    suffix = f"{i}{j}"
    n, X, Y, W, cost = (F[x] for x in ("n", "X", "Y", "S", "cost"))
    weft(
        "Grant" + t,
        ["Weft.Unique" + suffix, "Weft.Scores" + t, "Weft.Skew" + t, "Lace.Bank" + t],
        f"""
def cash{t} : ℝ := {cost}/10^12

theorem grant{t} (ht : Piece (bid{t}.scoreTest scores{t}) 0 {n}) :
    bid{t}.Paid
      (Lace.board.reserve allRead.accepted {k} (words {i}) (words {j}) 1)
      (Lace.board.reserve allRead.accepted {k} (words {i}) (words {j}) 0) cash{t} := by
  refine Bid.paid (X:={X}) (Y:={Y}) (W:={W}) fits{t} motion{suffix} vacancy{suffix}
    opp{t} (by decide +kernel) (by decide +kernel) ht (by decide +kernel) ?_
  simp only [reserve,show Lace.board.bundle allRead.accepted = system from rfl,
    density{t}At1,density{t}At0,m_eq]
  norm_num [cash{t},Bid.gain,Bid.rate,Bid.tau,Bid.sigma,Bid.debit,Bid.gamma,bid{t},credit,
    precision,weigh,combined]
""",
    )


def bill_size(n):
    if n > 1200:
        return 20
    if n > 750:
        return 28
    return 36


def assure_code(k, i, j, F, cap):
    t = f"{k}{i}{j}"
    n = F["n"]
    fn = f"bid{t}.scoreTest scores{t}"
    files = []
    thms = []
    for a in range(0, n, 32 * cap):
        b = min(n, a + 32 * cap)
        dep, proof = blocks("Bill" + t, fn, b - a, ["Weft.Scores" + t], cap, start=a)
        name = "Sum" + t + "At" + str(a)
        weft(
            name,
            dep,
            f"""theorem ok{name} : Piece ({fn}) {a} {b} :=
  {proof}
""",
        )
        files.append("Weft." + name)
        thms.append("ok" + name)
    weft(
        "Checked" + t,
        files,
        f"""theorem okTotal{t} : Piece ({fn}) 0 {n} :=
  {unite(thms)}
""",
    )


def settle(k, i, j):
    t = f"{k}{i}{j}"
    suffix = f"{i}{j}"
    into = 1 if k == 0 else 7
    code = ""
    for l, r in [(i, j)] + ([(j, i)] if i != j else []):
        tag = f"{k}{l}{r}"
        last = f"""    (grant{t} okTotal{t}) reduced{t}"""
        if l != i:
            last = f"""    ?_ ?_
  · rw [Lace.board.reserve_flip _ _ (words {l}) (words {r}) 1,
      Lace.board.reserve_flip _ _ (words {l}) (words {r}) 0]
    exact grant{t} okTotal{t}
  rw [Lace.board.contact_flip _ (same_reverse same{suffix})]
  exact reduced{t}"""
        code += f"""
theorem cell{tag} : strip.Cell Lace.board.readAll {k} (send {k} {into} center)
    (mark {k} (-center)) (rowV (words {l}) (words {r}) 1) cash{t} := by
  refine Lace.board.deposit allRead.accepted (k:={k}) (j:={into}) ready permitted
    (by decide) (by decide) (by decide) split{k} paint{k}
    present{k}{l} present{k}{r} place{tag}
{last}
"""
    weft(
        "Cell" + t,
        [
            "LoomCloth",
            "Weft.Valid" + str(k),
            "Weft.Location" + t,
            "Weft.Reduced" + t,
            "Weft.Grant" + t,
            "Weft.Checked" + t,
        ],
        code,
    )


def realize(k):
    into = 1 if k == 0 else 7
    tags = [f"{k}{i}{j}" for i in range(3) for j in range(i + 1)]
    amounts = ",\n    ".join(
        "![" + ",".join(f"cash{k}{max(i,j)}{min(i,j)}" for j in range(3)) + "]"
        for i in range(3)
    )
    cases = "\n".join(
        f"    · exact cell{k}{i}{j}" for i, j in product(range(3), repeat=2)
    )
    weft(
        "Vertical" + str(k),
        ["Weft.Cell" + t for t in tags],
        f"""def total{k} (p : Fin 3 × Fin 3) : ℝ :=
  ![{amounts}] p.1 p.2

theorem into{k} : strip.Into Lace.board.readAll {k} {into} (price {k}) := by
  refine into_words strip Lace.board.readAll {k} words words_inj total{k} {into} _ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j
{cases}
  rw [full]
  norm_num [total{k},price,{','.join('cash'+t for t in tags)}]
""",
    )


def conclude():
    weft(
        "HeightNine",
        ["Weft.Vertical0", "Weft.Vertical8"],
        """
theorem strict : 1.273432 < Csquare := lower into0 into8
""",
    )


def write_ends(k, inputs):
    # Each four-bit pattern sees all thirteen high words. Incompatible joins
    # carry a distinct letter of zero weight.
    L = {}
    for u in [0, 1]:
        E = compute_roots(data, k, u)
        saw_roots(k, u, E)
        for i, (a, _) in enumerate(words3):
            if a != u:
                continue
            F = compute_forks(data, k, i, E)
            saw_forks(k, i, F)
            L[i] = compute_leaves(data, k, i, F)
            saw_leaves(k, i, L[i])
            blade(k, i)
    draw_charts(k)
    total = 0
    for i in range(3):
        for j in range(i + 1):
            tag = f"{k}{i}{j}"
            print("vertical", tag, flush=True)
            A = reduced_integers(i, j, L[i], L[j])
            assert (A.T == A).all()
            plus, C, B = extract(i, j)
            if k == 0:
                first_layout(i, j)
                draw_moves(i, j, C, B)
                draw_slots(i, j)
            J = inputs["j" + tag].astype(np.int64)
            a, b, tn, td = map(int, inputs["v" + tag])
            assert J.shape == C.shape and np.all(J + J.T == 2 * (a * a * C - b * b * B))
            assert np.max(np.abs(J)) < 1 << 26
            F = score_bounds(A, J, a, b, tn, td, plus, C, B, *out[tag][2], out["m"])
            total += F["cost"] * (1 + (i != j))
            mat_code(k, i, j, A)
            rectangular_code(k, i, j)
            draw_bid(k, i, j, F, J)
            location(k, i, j)
            assure_code(k, i, j, F, bill_size(F["n"]))
            draw_grant(k, i, j, F)
            settle(k, i, j)
    assert total == {0: 132421244128, 8: 132309243658}[k]
    realize(k)


if __name__ == "__main__":
    witness = ROOT / "inputs" / "inward.npz"
    assert (
        hashlib.sha256(witness.read_bytes()).hexdigest()
        == "c8a363b523e1eb0b4b540794c1caadec5df077bd1aad2521c6b3bc407c17e7d7"
    )
    chart_code(data)
    with np.load(witness, allow_pickle=False) as inputs:
        for k in [0, 8]:
            write_ends(k, inputs)
    conclude()
