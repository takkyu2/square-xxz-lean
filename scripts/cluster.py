"""Reproduce the 12-site local pressure witness with integer arithmetic.

The search only generates a vector. Lean checks positivity and the row
inequality on all 4096 inputs and proves cancellation of the diagonal terms.
Run with python3 -B scripts/cluster.py from the project root, redirect to a
temporary file, then compare it with XXZ/ClusterInput.lean.
"""

from collections import defaultdict

SITES = [(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1),
         (0, 2), (1, 2), (2, 2), (3, 2), (1, 3), (2, 3)]
SIZE = 1 << len(SITES)
ROWS = range(SIZE)
TARGET = 1143
SHIFT = 2048


def classes():
    # Each class has a total weight on each displacement vector.
    # Diagonal displacements are represented with positive first component.
    groups = defaultdict(list)
    for i, (x, y) in enumerate(SITES):
        for j, (a, b) in enumerate(SITES):
            if (x, y) >= (a, b):
                continue
            d = sorted([abs(a - x), abs(b - y)])
            outside = sum(u in (0, 3) for u in (x, y, a, b))
            if d == [0, 1]:
                groups[f'near{outside}'].append((i, j))
            elif d == [1, 1]:
                groups[f'diag{outside}'].append((i, j))
            elif d == [1, 2]:
                groups[f'wide{outside}'].append((i, j))
    return groups


# Entries are (off-diagonal, positive charge, negative charge) per bond.
# The diagonal is 2*(positive-negative) on unequal bits plus a constant -800.
WEIGHTS = {'near0': (96, 113, 0), 'near1': (52, 40, 0),
           'near2': (0, 7, 0), 'diag0': (0, 40, 0),
           'diag1': (0, 0, 1), 'diag2': (0, 0, 18),
           'wide1': (0, 21, 0), 'wide2': (0, 0, 21)}


def bonds():
    groups = classes()
    assert set(WEIGHTS) == set(groups)
    return [(i, j, w, p, n) for label, (w, p, n) in WEIGHTS.items()
            for i, j in groups[label]]


def witness():
    diag = [SHIFT - 800] * SIZE
    neighbors = [[] for _ in ROWS]
    for i, j, w, p, n in bonds():
        mask = (1 << i) + (1 << j)
        for k in ROWS:
            if k & mask not in (0, mask):
                diag[k] += 2 * (p - n)
                if w:
                    neighbors[k].append((2 * w, k ^ mask))
    assert min(diag) > 0
    v = [1] * SIZE
    count = [k.bit_count() for k in ROWS]
    for _ in range(5000):
        y = [diag[k]*v[k] + sum(a*v[j] for a, j in neighbors[k]) for k in ROWS]
        if all(y[k] <= (TARGET + SHIFT)*v[k] for k in ROWS):
            return v
        scale = [0]*13
        for s, value in zip(count, y):
            scale[s] = max(scale[s], value)
        v = [max(1, y[k]*((1 << 30) - 1)//scale[count[k]]) for k in ROWS]
    raise ArithmeticError("no witness")


def lookup(v, lo, hi):
    if hi - lo == 256:
        return '0x' + ''.join(f'{u:08x}' for u in reversed(v[lo:hi]))
    m = (lo + hi)//2
    return (f'(bif Nat.ble k {m - 1} then {lookup(v, lo, m)}'
            f' else {lookup(v, m, hi)})')


def generate():
    v = witness()
    print('''module

/-!
# Packed positive vector on the twelve-site cross
-/

@[expose] public section
namespace XY.Square.Cluster

def block (k : Nat) : Nat :=''')
    print('  ' + lookup(v, 0, SIZE))
    print('''
def witness (k : Nat) : Nat :=
  Nat.land (Nat.shiftRight (block k) (Nat.mul 32 (Nat.mod k 256))) 4294967295

end XY.Square.Cluster''')


if __name__ == '__main__':
    generate()
