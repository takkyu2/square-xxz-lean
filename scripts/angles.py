"""Encode the checked one-dimensional cosine bounds for exponents 0 through 28."""
from pathlib import Path
import hashlib
import sys


def row(n):
    from quadrature import cosine, PRECISE
    assert PRECISE == 2**112
    size = 2**n + 1 if n <= 10 else 401
    total = 0
    for j in range(size):
        lo, hi = cosine(j, 2**n)
        assert 0 <= hi-lo <= 2**20 and -PRECISE <= lo <= hi <= PRECISE
        total |= (lo + PRECISE + ((hi-lo) << 114)) << (136*j)
    return total


def main():
    path = Path(sys.argv[1]) / "quadrature.py"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == (
        "8a9cdb3761165ac86b7ba19962fc6b316a75a92ff464538271b55d9c521b8f20")
    sys.path.insert(0, str(path.parent.resolve()))
    print("""module

public import XXZ.BandsRows

/-!
# The certified dyadic cosine bounds, encoded by scripts/angles.py
-/

@[expose] public section

namespace XY.Square.Bands.Seeds

def a0 : Nat := initial

theorem h0 : Valid 0 a0 := valid_zero

set_option maxHeartbeats 2400000
""")
    for n in range(1,29):
        print(f"def a{n} : Nat := 0x{row(n):x}")
        print(f"theorem h{n} : Valid {n} a{n} := h{n-1}.next (by decide +kernel)\n")
    print("def bank : Nat → Nat")
    for n in range(29):
        print(f"  | {n} => a{n}")
    print("  | _ => 0\n")
    print("theorem certified (n : Nat) (hn : n ≤ 28) : Valid n (bank n) := by")
    print("  interval_cases n")
    for n in range(29):
        print(f"  · exact h{n}")
    print("\nend XY.Square.Bands.Seeds")


if __name__ == "__main__":
    main()
