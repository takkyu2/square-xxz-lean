#!/usr/bin/env python3
"""Emit Lean inputs for the two alternating square-lattice strip trials.

Lean checks the column defects, drift and auxiliary matrices by integer arithmetic.
The archived contraction supplies integers. Lean verifies the transfers, their
rounding errors and the projected contractions before using either affine bound.
"""
from pathlib import Path
import numpy as np
from math import isqrt
import hashlib, argparse

M = 2**50


def wrap(name, ns, imps, body):
    head = (
        "module\n\n" + "\n".join("public import XXZ." + i for i in imps.split()) + "\n"
    )
    head += """
@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576
"""
    fname = out / (ns + name + ".lean")
    fname.write_text(
        head
        + "\nnamespace SquareBand.Input."
        + ns
        + "\n\n"
        + body.strip()
        + "\n\nend SquareBand.Input."
        + ns
        + "\n"
    )


def number(z):
    z = int(z)
    if z.bit_length() <= 3072:
        return hex(z)
    k = (z.bit_length() + 1) // 2
    return f"(({number(z>>k)} <<< {k}) + {number(z%2**k)})"


def signed(xs, w):
    bias = 1 << (w - 1)
    v = [int(x) + bias for x in xs]
    assert all(0 <= x < 2 * bias for x in v)
    return sum(x << (i * w) for i, x in enumerate(v))


def natlist(xs):
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def rows(xs, w):
    return "[\n  " + ",\n  ".join(number(signed(x, w)) for x in xs) + "]"


def columns(ns, t):
    r = len(t["p0"])
    d = (r - 1).bit_length()
    body = ""
    for i in range(2):
        body += f"""
def p{i} : List ℕ := {natlist(t[f'p{i}'])}
def roots{i} : List ℕ := {natlist([isqrt(x) for x in t[f'p{i}']])}
theorem len{i} : p{i}.length = {r} := rfl
theorem level{i} : level {r} ((2^30)^2) p{i} = true := by decide +kernel
theorem rootsOk{i} : roots {r} p{i} roots{i} = true := by decide +kernel
def rho{i} := diagonal (prob {r} (↑((2^30)^2:ℕ)) p{i})
"""
    for i, c in enumerate("ab"):
        u = t[c].transpose(1, 0, 2)
        j = 1 - i
        arr = "[\n" + ",\n".join(rows(x, 52) for x in u) + "]"
        body += f"""
def raw{i} : Slices := {arr}

theorem raw{i}_length : raw{i}.length = {len(u)} := rfl
theorem raw{i}_shape : raw{i}.all (fun x => x.length == {r}) = true := by decide +kernel
def layers{i} : Bundle := ⟨raw{i},[gramPayload 52 184 {r} {d} raw{i}],
  [pushPayload 52 184 {r} {d} p{i} raw{i}]⟩
theorem consistent{i} : Consistent {r} 52 184 p{i} layers{i} :=
  of_products (d := {d}) (by decide) (by decide) (by decide) raw{i}_shape
    len{i} (level_bound level{i}) (by rw [raw{i}_length]; decide)
    (by rw [raw{i}_length]; decide) rfl rfl

theorem defect{i} : defect {r} 184 (2^50) (10^12) layers{i}.input = true := by decide +kernel
theorem drift{i} : drift {r} 184 (2^50) (10^10) layers{i}.output p{j} roots{j} = true := by decide +kernel
def tensor{i} := column {r} 52 {len(u)} (↑(2^50:ℕ)) raw{i}
theorem station{i} :
    Check tensor{i} rho{i} (prob {r} (↑((2^30)^2:ℕ)) p{j})
      (lowerRoot {r} (2^30) roots{j}) (1 / (↑(10^12:ℕ))) (1 / (↑(10^10:ℕ)))
      (9999999999/10000000000) := by
  apply valid consistent{i} raw{i}_length (by decide) (by decide)
    (by decide) (by decide) level{i} level{j} rootsOk{j} defect{i} drift{i}
  all_goals norm_num
"""
    wrap("Columns", ns, "Sheet.Strip.TestSound", body)


def isometry(ns, t, i):
    u = t[f"u{i}"]
    n = len(u)
    d = n.bit_length() - 1
    body = f"""
def u{i} : List ℕ := {rows(u,52)}
theorem uLen{i} : u{i}.length = {n} := rfl
def gu{i} := partialGram 52 128 {n} {d} {d} u{i}
theorem guard{i} : within 128 128 {n} ((↑(2^50:ℕ):ℤ)^2) gu{i} = true := by decide +kernel
theorem contraction{i} :
    (1 - (realRect {n} {n} 52 (2^50) u{i})ᴴ * realRect {n} {n} 52 (2^50) u{i}).PosSemidef := by
  have h : Matches {n} 52 128 u{i} gu{i} :=
    Matches.part (d := {d}) (k := {d}) (by decide) (by decide) (by decide)
      (by rw [uLen{i}]; decide) (by rw [uLen{i}]; decide) rfl
  exact h.contraction (by decide) (by decide) (by decide) uLen{i}
    (by rw [uLen{i}]; decide) guard{i}

def weights{i} : List ℕ := {natlist(t[f'w{i}'])}
theorem wLen{i} : weights{i}.length = {n} := rfl
theorem wOk{i} : weightTest (2^52) weights{i} = true := by decide +kernel
"""
    wrap(f"Unit{i}", ns, "Sheet.Strip.Rounding Sheet.Strip.TestSound", body)


def aux(ns, t, i, a):
    j = str(i) + str(a)
    c = t[f"q{i}"][a]
    w = t[f"w{i}"]
    n = len(w)
    d = n.bit_length() - 1
    neg = "true" if a == 2 else "false"
    z = ((c * w) @ c.T) // ((w[:, None] + w[None, :]) * M)
    tri = [list(2 * c[r, :r]) + [c[r, r]] for r in range(n)]
    body = f"""
def tri{j} : List ℕ := {rows(tri,56)}
def q{j} := Lanes.reflect 56 58 {n} {d} {neg} tri{j}
theorem qShape{j} : q{j}.length = {n} ∧
    (matrix {n} {n} 58 q{j})ᵀ = parity {neg} • matrix {n} {n} 58 q{j} :=
  reflect_parity (w := 56) (d := {d}) (t := tri{j}) (by decide) (by decide) (by decide) (by decide) rfl
theorem qSize{j} : within 58 80 {n} (22 * (↑(2*(2^50):ℕ):ℤ))
    (expanded 58 80 {d} {n} q{j}) = true := by decide +kernel
theorem qBound{j} (k : Fin {n}) : ∑ l, |matrix {n} {n} 58 q{j} k l| ≤ 22 * (↑(2*(2^50):ℕ):ℤ) :=
  expanded_bound (by decide) (by decide) (by decide) qShape{j}.1 (by decide) qSize{j} k
def round{j} : List ℕ := {rows(z,58)}
def num{j} := weightedPart 58 192 {n} {d} 0 {n} weights{i} q{j}
theorem floor{j} : checkRows 192 58 (2^50) {neg} weights{i} num{j}
    (weights{i}.drop 0) round{j} = true := by decide +kernel
theorem cap{j} : within 58 80 {n} (44 * (↑(2^50:ℕ):ℤ))
    (expanded 58 80 {d} {n} round{j}) = true := by decide +kernel
theorem bound{j} : Interval {n} 58 58 (2^50) weights{i} q{j} 0 {n} round{j} :=
  Interval.chunk (b := 192) (d := {d}) (y := num{j}) (r := 80) (neg := {neg})
    (by decide) (by decide) (by decide) (by decide) (by decide)
    wLen{i} wOk{i} qShape{j}.1 (by decide) (by decide) (by decide) qShape{j}.2
    rfl rfl floor{j} cap{j}
"""
    wrap("Port" + j, ns, "SheetData." + ns + "Unit" + str(i), body)


def assemble(ns, t):
    w, _, r, _ = t["shape"]
    n = 1 + 2 * r
    d = len(t["p0"])
    m = len(t["w0"])
    body = f"""
open SquareBand.Film

def table (b : Bool) : Col {w} → SquareBand.Bath.Mat (Fin {d}) :=
  tensor {w} {d} (if b then raw1 else raw0)

def probIn (b : Bool) := prob {d} (↑((2^30)^2:ℕ)) (if b then p1 else p0)

theorem table_ok : Good table probIn := by
  intro b
  cases b
  · refine ⟨lowerRoot {d} (2^30) roots1,?_⟩
    have ht := check_relabel (columnCode {w}) station0
    simpa only [rho0,rho1,table,tensor,probIn,amp,Function.comp_def,Bool.false_eq_true,ite_true,ite_false,\n      Bool.not_true,Bool.not_false,Nat.cast_pow,Nat.cast_ofNat] using! ht
  · refine ⟨lowerRoot {d} (2^30) roots0,?_⟩
    have ht := check_relabel (columnCode {w}) station1
    simpa only [rho0,rho1,table,tensor,probIn,amp,Function.comp_def,Bool.false_eq_true,ite_true,ite_false,\n      Bool.not_true,Bool.not_false,Nat.cast_pow,Nat.cast_ofNat] using! ht

def code : Row {n} ≃ Fin {m} := boundaryCode {r}

"""
    imps = "FilmPackage SheetData." + ns + "Columns"
    for i in range(4):
        for a in range(3):
            j = str(i) + str(a)
            imps += " SheetData." + ns + "Port" + j
            body += f"""def pack{j} : Package {n} :=
  makePort (by decide) code contraction{i} wLen{i} wOk{i} qShape{j}.2 qBound{j} bound{j}
"""
    body += "\n"
    for i in range(4):
        body += f"def face{i} := triple pack{i}0 pack{i}1 pack{i}2\n"
    body += f"""
def plates (d b : Bool) : Axis → Package {n} :=
  if shift d {r} then (if b then face3 else face2) else (if b then face1 else face0)
"""
    wrap("Table", ns, imps, body)


def bit(x):
    return str(bool(x)).lower()


def labels(ns, t):
    w, _, r, _ = t["shape"]
    d = len(t["p0"])
    body = "open SquareBand.Film\n"
    for s in range(2):
        body += f"""
theorem tag{s} : Labeled {d} raw{s} (table {bit(s)}) (initial {w}) :=
  labeled (by decide) (by decide +kernel) raw{s}_length (table_ok.capacity {bit(s)})
def inlet{s} := inlet {d} p{s}
theorem enter{s} : Seed true rho{s} inlet{s} := seed_in level{s}
"""
    body += f"""
def exitRows := outlet {d}
theorem exitOk : Seed false (1 : SquareBand.Bath.Mat (Fin {d})) exitRows := seed_out {d}
"""
    wrap("Labels", ns, "FilmSides SheetData." + ns + "Table", body)


def wings(ns, t, j, left):
    w, _, r, _ = t["shape"]
    d = len(t["p0"])
    s = (j // 2 + r) % 2
    b = bit(j % 2)
    e = bit(left)
    side = "L" if left else "R"
    full = (
        f"(leftPart table {bit(s)} {r})" if left else f"(rightPart table {bit(s)} {r})"
    )
    rho = f"rho{s}" if left else "1"
    v = f"{side}{j}p"
    body = "open SquareBand.Film\n"
    for k in range(r + 1):
        seq = full
        for _ in range(r + left - k):
            seq = f"(dropEdge {e} {seq})"
        title = f"theorem tape{v}{k} : Tape {e} {b} {seq}\n    {seq} {rho} {v}{k} :="
        if not k:
            pp, proof = (f"inlet{s}", f"enter{s}") if left else ("exitRows", "exitOk")
            body += f"""
def {v}0 := {pp}
{title}
  Tape.zero {proof}
"""
            continue
        g = (d * 4 ** (k - 1) - 1).bit_length()
        a = (s + k - 1) % 2
        x = f"(openLetters {d} {e} {b} raw{a} (initial {w}))"
        body += f"""
def {v}{k} := quartet {d} {k-1} {g} {v}{k-1}
  {x} {x}
{title}
  Tape.advance (g := {g}) tape{v}{k-1} tag{a} tag{a} (by decide) (by decide) (by decide +kernel)
"""
    wrap(f"Wing{side}{j}", ns, f"SheetData.{ns}Labels", body)


def centre(ns, t, j, a):
    w, _, r, _ = t["shape"]
    d = len(t["p0"])
    b = bit(j % 2)
    ph = j // 2
    s = (ph + r) % 2
    g = (d * 4**r - 1).bit_length()
    lp = f"L{j}p{r}"
    name = f"{j}{a}"
    axis = "none" if a == 3 else f"(some {a})"
    first = f"(initial {w})"
    second = first if a == 3 else f"(toggle {a} (tip {w} {b}) {first})"
    pr = f"tag{ph}" if a == 3 else f"(tag{ph}.hit {a} (tip {w} {b}))"
    args = f"{d} {r} {g} {lp}\n  (openLetters {d} true {b} raw{ph} {first}) (openLetters {d} true {b} raw{ph} {second})"
    body = f"""
open SquareBand.Film
def centre{name} := quartet {args}

theorem paid{name} : approved {args} = true := by decide +kernel

theorem middle{name} :
    Tape true {b} (leftPart table {bit(s)} {r}) (leftHit table {bit(s)} {b} {r} {axis})
      rho{s} centre{name} :=
  last_tape (a := {axis}) tape{lp} tag{ph} {pr} (by decide) (by decide) paid{name}
"""
    imports = f"SheetData.{ns}WingL{j}"
    # Lake's sandboxed export rebuilds cold objects independently of the verifier.
    # Connect each row to the previous payment in one of three parallel sequences.
    prior = 4 * j + a - 3
    if ns == "Plane" and prior >= 0:
        imports += f" SheetData.PlanePayment{prior // 4}{prior % 4}"
    wrap("Centre" + name, ns, imports, body)


def external(t, j):
    from square_strip import advance, exposed, act, pair

    w, _, r, _ = t["shape"]
    d = len(t["p0"])
    ph, side = divmod(j, 2)
    cols = [t["a"], t["b"]]
    ex = [exposed(x, 2, side) for x in cols]
    l = np.diag(t[f"p{(ph+r)%2}"] * 2**24)[None]
    h = np.eye(d, dtype=object)[None] * 2**84
    for i in range(r, 0, -1):
        x = ex[(ph + i) % 2]
        l = advance(l, x, x) // M**2
        y = x.transpose(3, 1, 2, 0)
        h = advance(h, y, y) // M**2
    n = r * 2 + 1
    perm = (*range(0, 2 * n, 2), *range(1, 2 * n, 2))
    u, wg, q = (t[f"{k}{j}"] for k in "uwq")
    score = {}
    for a in [3, 0, 1, 2]:
        x = ex[ph]
        y = x if a == 3 else exposed(act(cols[ph], side * (w - 1), a), 2, side)
        z = advance(l, x, y) // M**2
        g = z.reshape(-1, d * d) @ h.reshape(-1, d * d).T
        p = g.reshape([2] * (2 * n)).transpose(*perm).reshape(2**n, 2**n)
        v = u.T @ p @ u
        if a == 3:
            for k, c in enumerate(q):
                cost = ((c * wg) @ c.T) // ((wg[:, None] + wg[None, :]) * M)
                score[f"e{k}"] = pair(cost, v)
        else:
            score[f"a{a}"] = pair(2 * q[a], v)
    return score


def interior_data(t):
    from square_strip import act, pair

    w = t["shape"][0]
    d = len(t["p0"])
    result = {}
    I = np.eye(d, dtype=object) * 2**84
    for s in range(2):
        a, b = [t[z] for z in ("ba" if s else "ab")]
        ap = a * (t[f"p{s}"] * 2**24)[:, None, None]
        for k in range(3):
            for i in range(w):
                x = act(a, i, k)
                if i + 1 < w:
                    z = ap.reshape(-1, d).T @ act(x, i + 1, k).reshape(-1, d) // M**2
                    result[f"v{s}{k}{i}"] = pair(z, I)
                left = ap.reshape(-1, d).T @ x.reshape(-1, d) // M**2
                right = b.reshape(d, -1) @ act(b, i, k).reshape(d, -1).T * 2**84 // M**2
                result[f"h{s}{k}{i}"] = pair(left, right)
    return result


def payment(ns, t, j, a, score):
    w, _, r, _ = t["shape"]
    d = len(t["p0"])
    s = (j // 2 + r) % 2
    b = bit(j % 2)
    name = f"{j}{a}"
    n = 2 ** (1 + 2 * r)
    axis = "none" if a == 3 else f"(some {a})"
    body = f"""
open SquareBand.Film
def cross{name} := contractRow {d} {r} centre{name} R{j}p{r}
theorem crossed{name} :
    Accurate {r} cross{name} (viewMat table (fun b => diagonal (probIn b)) {bit(s)} {b}
      (centerBit {r}) {axis}) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle{name} tapeR{j}p{r}
    (by decide) (by decide) rfl

"""
    if a == 3:
        items = [
            f"charge {n} cross{name} u{j} round{j}{k} = {score['e'+str(k)]}"
            for k in range(3)
        ]
    else:
        items = [f"charge {n} cross{name} u{j} q{name} = {score['a'+str(a)]}"]
    body += (
        f"theorem pay{name} :\n    "
        + " ∧\n    ".join(items)
        + " := by decide +kernel\n"
    )
    wrap(
        "Payment" + name,
        ns,
        f"FilmCharge SheetData.{ns}Centre{name} SheetData.{ns}WingR{j}",
        body,
    )


def net(score, a):
    n = score[f"a{a}"] - 2 * score[f"e{a}"]
    return f"({n*10**10//2**319-1}/10^10)"


def end_scores(ns, t, j, score):
    w, _, r, _ = t["shape"]
    s = bit((j // 2 + r) % 2)
    b = bit(j % 2)
    body = "open SquareBand.Film\nset_option exponentiation.threshold 1024\n"
    imps = "FilmRate"
    for a in range(4):
        imps += f" SheetData.{ns}Payment{j}{a}"
    for a in range(3):
        name = f"{j}{a}"
        path = [".1", ".2.1", ".2.2"][a]
        body += f"""
theorem allowance{name} :
    {net(score,a)} ≤ -raw table (fun u => diagonal (probIn u)) {s}
      (actual {w} (centerBit {r}) {b} {a} (pack{name}.approximate) (pack{name}.attach)) :=
  boundary_gain (table_ok.prior {s}).2 (by decide) (by decide)
    crossed{name} crossed{j}3 uLen{j} qShape{name}.1 (by rfl)
    pack{name} rfl rfl pay{name} pay{j}3{path} (by norm_num)
"""
    wrap(f"Ends{j}", ns, imps, body)


def value(z):
    return f"({z}/10^10)"


def bulk(ns, t, s, gains):
    w = t["shape"][0]
    d = len(t["p0"])
    body = "open SquareBand.Film SquareBand.Strip.Transfer\n"
    for code, z in gains.items():
        if int(code[1]) != s:
            continue
        a = int(code[2])
        i = int(code[3])
        vert = code[0] == "v"
        num = value(z * 10**10 // 2**168 - 1)
        start = f"inlet{s}"
        for side in "AB":
            left = side == "A"
            if vert and not left:
                continue
            idx = s if left else 1 - s
            tag = f"tag{idx}"
            f = f"(initial {w})"
            insert = f"(table {bit(idx)})"
            for j in [i + 1, i] if vert else [i]:
                tag = f"({tag}.hit {a} {j})"
                f = f"(toggle {a} {j} {f})"
                insert = f"(hit {a} {j} {insert})"
            actual = (
                f"send (table {bit(idx)}) {insert} rho{s}"
                if left
                else f"receive (table {bit(idx)}) {insert} 1"
            )
            raw = f"{d} {bit(left)} {start if left else 'exitRows'} raw{idx} {f}"
            method = "go_in" if left else "go_out"
            seed = f"enter{idx}" if left else "exitOk"
            body += f"""
def {side}{code} := closedStep {raw}
theorem read{side}{code} : Reading {bit(left)} 1 ({actual}) {side}{code} :=
  {method} tag{idx} {tag} {seed} (by decide) (by decide +kernel)
"""
        B = "exitRows" if vert else "B" + code
        Bproof = "exitOk.read" if vert else "readB" + code
        pr = "across_trace" if vert else "along_trace"
        op = (
            f"dot (0 : Fin 1) {i} {a} * dot 0 {i+1} {a}"
            if vert
            else f"dot (0 : Fin 2) {i} {a} * dot 1 {i} {a}"
        )
        body += f"""
theorem sum{code} : price {d} A{code} {B} = {z} := by decide +kernel

theorem bond{code} :
    {num} ≤ raw table (fun b => diagonal (probIn b)) {bit(s)} ({op}) := by
  rw [{pr} _ (table_ok.prior {bit(s)}).2]
  exact Reading.bound readA{code} {Bproof} (by decide) (by decide) (by decide) sum{code} (by norm_num)
"""
    wrap("Bulk" + str(s), ns, f"FilmReading SheetData.{ns}Labels", body)


def evaluate_trial(t, scores, gains):
    from fractions import Fraction as F

    w, _, r, _ = t["shape"]
    amp = F(9999999999, 10**10)
    kept = amp**2 * (1 - F(1, 10**12))

    def discount(n, c, num):
        return amp ** (2 * n) * F(num[1:-1].replace("10^10", "10000000000")) - c * (
            1 - kept**n
        )

    amounts = []
    for a in range(3):
        v = sum(
            discount(1 if key[0] == "v" else 2, 1, value(z * 10**10 // 2**168 - 1))
            for key, z in gains.items()
            if int(key[2]) == a
        )
        for j in range(4):
            v += discount(2 * r + 1, 68, net(scores[j], a)) - F(1, 10**12)
        amounts.append(v / (16 * w))
    lo = (amounts[1] + amounts[2], amounts[0])
    return tuple(x * 10**9 // 1 for x in lo)


def proof(ns, t, scores, gains):
    w, _, r, _ = t["shape"]
    n = 2 * r + 1
    lo, hi = evaluate_trial(t, scores, gains)

    def atval(q, s, a, i):
        if q == "o":
            return net(scores[2 * ((s + r) % 2) + i], a)
        if q == "v" and w == 1:
            return "0"
        z = gains[f"{q}{s}{a}{i}"]
        return value(z * 10**10 // 2**168 - 1)

    def expr(q, s, a):
        if q == "o":
            return "if b then " + atval(q, s, a, 1) + " else " + atval(q, s, a, 0)
        if q == "h" and w == 2:
            return "if i = 0 then " + atval(q, s, a, 0) + " else " + atval(q, s, a, 1)
        return atval(q, s, a, 0)

    def fn(q, s):
        out = [expr(q, s, a) for a in range(3)]
        return f"(if a = 0 then ({out[0]}) else\n      if a = 1 then ({out[1]}) else ({out[2]}))"

    body = "open SquareBand.Film\n"
    body += f"\ndef minimums : Gains {w} where\n"
    for q, name, var in [
        ("v", "across", "_"),
        ("h", "along", "i" if w == 2 else "_"),
        ("o", "outer", "b"),
    ]:
        body += f"  {name} s a {var} := if s then\n    {fn(q,1)} else\n    {fn(q,0)}\n"
    body += f"""
theorem scores_ok : Audit table (fun b => diagonal (probIn b)) (centerBit {r}) plates minimums := by
  constructor
"""
    for q, count in [("v", w - 1), ("h", w), ("o", 2)]:
        if not count:
            body += "  · intro _ _ i; exact Fin.elim0 i\n"
            continue
        body += (
            "  · intro s a i\n    cases s <;> fin_cases a <;> "
            + ("cases i" if q == "o" else "fin_cases i")
            + "\n"
        )
        for s in range(2):
            for a in range(3):
                for i in range(count):
                    key = (
                        f"allowance{2*((s+r)%2)+i}{a}"
                        if q == "o"
                        else f"bond{q}{s}{a}{i}"
                    )
                    body += f"    · exact {key}\n"
    body += f"""
theorem line {{t K : ℝ}} (ht : 0 ≤ t) (hk : 0 ≤ K) :
    4*t*({lo}/10^9) + 2*K*({hi}/10^9) ≤ XY.Square.pressure t K (2*K) - K/2 := by
  apply scores_ok.pressure table_ok ht hk
  all_goals
    norm_num [Gains.total,Gains.amount,minimums,Span,Fin.sum_univ_succ,Fintype.sum_bool,
      debit,amp,kept,tol]
"""
    wrap(
        "Lower",
        ns,
        "FilmGains "
        + " ".join(
            f"SheetData.{ns}{c}"
            for c in ["Bulk0", "Bulk1", "Ends0", "Ends1", "Ends2", "Ends3"]
        ),
        body,
    )


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--checks",
        type=Path,
        required=True,
        help="Directory containing extracted regeneration witnesses",
    )
    cli.add_argument("--out", type=Path, default=root / "XXZ" / "SheetData")
    args = cli.parse_args()
    import sys

    sys.path.insert(0, str(args.checks / "bm_onsite_s1s4_decisive"))
    out = args.out
    out.mkdir(exist_ok=True, parents=True)
    for ns, expected in [
        ("High", "02e6426a47d7496d5b2f99cc390052a16596508122cdbfd9fb7be848ea08310f"),
        ("Plane", "1253db06114745e8bdba9a0db1327e2a435393fa1db45b09eb04e665525834ea"),
    ]:
        src = args.checks / "bm_onsite_s1s4_decisive" / "inputs" / (ns.lower() + ".npz")
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        if digest != expected:
            raise ValueError(f"unexpected source {src}: {digest}")
        print(ns, digest)
        with np.load(src, allow_pickle=False) as data:
            t = {k: a.astype(object) for k, a in data.items()}
        columns(ns, t)
        for i in range(4):
            isometry(ns, t, i)
            for a in range(3):
                aux(ns, t, i, a)
        assemble(ns, t)
        labels(ns, t)
        gains = interior_data(t)
        for s in (0, 1):
            bulk(ns, t, s, gains)
        scores = []
        for j in range(4):
            print(ns, "end", j, flush=True)
            for left in (0, 1):
                wings(ns, t, j, left)
            score = external(t, j)
            scores.append(score)
            for a in range(4):
                centre(ns, t, j, a)
                payment(ns, t, j, a, score)
            end_scores(ns, t, j, score)
        print(ns, "lower coefficients x 10^9", *evaluate_trial(t, scores, gains))
        proof(ns, t, scores, gains)
