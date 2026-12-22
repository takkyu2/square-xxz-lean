"""Exact dyadic tables shared by all the four-frequency certificates."""
import argparse
from functools import lru_cache
import hashlib
from pathlib import Path
import sys

MODULES = {
    "extension_verify": "05ce34f2edba64765fa7bd68363b120f400a88d9f2cdce3e56c299860e0982ef",
    "spectral_tiles": "9c1ec47339cdfe379c6d60d6e44292a86e7be5781bef7994887b255169e6bc74",
    "quadrature": "8a9cdb3761165ac86b7ba19962fc6b316a75a92ff464538271b55d9c521b8f20",
}


def require(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Unexpected input {path}")


def setup(path):
    for name, digest in MODULES.items():
        require(path / (name + ".py"), digest)
    sys.path.insert(0, str(path.resolve()))


def encode(width, values):
    z = 0
    for x in reversed(values):
        x = int(x)
        if not 0 <= x < 1 << width:
            raise ArithmeticError(f"Overflow at width {width}")
        z = (z << width) | x
    return z


@lru_cache(None)
def tables(n, i):
    from quadrature import cosine
    from spectral_tiles import averaging, row_int
    from extension_verify import bernstein_weights

    def vector(d, count, base, rules):
        def at(k, j):
            return cosine(k * (i*d+j), d << n)[0]

        assert all(base % den == 0 for _, den in rules)
        return [[sum(v * at(k, j) for j, v in enumerate(a)) * (base // den)
                 for k in range(count)] for a, den in rules]

    x = vector(4, 26, 36, [row_int(row) for row in bernstein_weights(4)])
    y = vector(16, 6, 285848166854250, averaging())
    u = encode(128, [v + (1 << 127) for r in x for v in r])
    v = encode(164, [v + (1 << 163) for r in y for v in r])
    return u | (v << 16640), x, y


def start(imports, ns):
    lines = "".join(f"public import XXZ.{m}\n" for m in imports)
    return f"""module

{lines}
@[expose] public section
noncomputable section

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace XY.Square.Bands.Ledger.{ns}

"""


def save(root, name, lines, ns, check):
    text = "".join(lines) + f"\nend XY.Square.Bands.Ledger.{ns}\n"
    path = root / f"{name}.lean"
    if check:
        if path.read_text() != text:
            raise ValueError(f"Mismatch in {path}")
    else:
        path.write_text(text)


def entries(n):
    return 64 if n == 6 else 4


def generate(root, check):
    for g, group in enumerate([range(6, 7), range(7, 13), range(13, 19), range(19, 25)]):
        ns = "Cache"
        lines = [start(["BandsRow"], ns)]
        for n in group:
            count = entries(n)
            lines.append(f"def q{n} : Rows\n")
            for i in range(count):
                z = tables(n, i)[0]
                lines.append(f"  | {i} => 0x{z:x}\n")
            lines.append("  | _ => 0\n\n")
            for i in range(count):
                lines.append(f"theorem t{n}_{i} : Cached {n} {i} (q{n} {i}) := "
                             "cache_of_test (by decide +kernel)\n")
            lines.append(f"\ntheorem b{n} : books {n} q{n} := by\n  intro i hi\n")
            arg = "hi.2.2.1" if n == 6 else "hi.2.2.2.resolve_left (by decide)"
            lines.append(f"  have h : i < {count} := {arg}\n  interval_cases i\n")
            for i in range(count):
                lines.append(f"  · exact t{n}_{i}\n")
            lines.append("\n")
        save(root, f"Abscissas{g}", lines, ns, check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    setup(args.sources)
    if not args.check:
        args.output.mkdir(exist_ok=True, parents=True)
    generate(args.output, args.check)


if __name__ == "__main__":
    main()
