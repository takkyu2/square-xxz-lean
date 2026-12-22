module

public import XXZ.Sheet.Strip.Lanes

/-!
# Moving packed lanes by parallel binary splits

Each copy has two payloads of size m. The low payload stays in place
while the upper is moved from offset u to offset v within the copy.
The same primitive implements widening, compaction and interleaving.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram

def move (m u v p c x : ℕ) : ℕ :=
  let z := mask m p c
  (x &&& z) ||| (((x >>> u) &&& z) <<< v)

theorem move_lo {m v p c q j : ℕ} (hm : m ≤ v) (hp : v+m ≤ p)
    (hq : q < c) (hj : j < m) (u x : ℕ) :
    (move m u v p c x).testBit (q*p+j) = x.testBit (q*p+j) := by
  have hz : (((x >>> u) &&& mask m p c) <<< v).testBit (q*p+j) = false := by
    rw [Nat.testBit_shiftLeft, Nat.testBit_and]
    cases q with
    | zero => simp [show ¬v ≤ j by omega]
    | succ q =>
      rw [show (q+1)*p+j-v = q*p+(p-v+j) by rw [Nat.succ_mul]; omega,
        mask_test (by omega : m ≤ p) (by omega : q < c) (by omega : p-v+j < p),
        decide_eq_false (by omega : ¬p-v+j < m), Bool.and_false, Bool.and_false]
  rw [move, Nat.testBit_or, hz, Bool.or_false, Nat.testBit_and,
    mask_test (by omega : m ≤ p) hq (by omega : j < p), decide_eq_true hj, Bool.and_true]

theorem move_hi {m v p c q j : ℕ} (hm : m ≤ v) (hp : v+m ≤ p)
    (hq : q < c) (hj : j < m) (u x : ℕ) :
    (move m u v p c x).testBit (q*p+v+j) = x.testBit (q*p+u+j) := by
  have hz := mask_test (by omega : m ≤ p) hq (by omega : v+j < p)
  rw [decide_eq_false (by omega : ¬v+j < m), ← add_assoc] at hz
  rw [move, Nat.testBit_or, Nat.testBit_and, hz, Bool.and_false, Bool.false_or,
    Nat.testBit_shiftLeft, decide_eq_true (by omega : q*p+v+j ≥ v), Bool.true_and,
    show q*p+v+j-v = q*p+j by omega, Nat.testBit_and,
    mask_test (by omega : m ≤ p) hq (by omega : j < p), decide_eq_true hj, Bool.and_true,
    Nat.testBit_shiftRight]
  congr 1
  ring

def spread (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, c, x =>
    let u := (1 <<< d) * a
    let v := (1 <<< d) * b
    spread a b d (2*c) (move u u v (2*v) c x)

def collectLanes (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, c, x =>
    let u := (1 <<< d) * a
    let v := (1 <<< d) * b
    move u v u (2*v) c (collectLanes a b d (2*c) x)

theorem lane_bound {b i n j : ℕ} (hi : i < n) (hj : j < b) :
    i*b+j < n*b := by
  have h := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at h
  omega

theorem spread_test {a b d c q i j : ℕ} (hab : a ≤ b) (hq : q < c)
    (hi : i < 2^d) (hj : j < a) (x : ℕ) :
    (spread a b d c x).testBit ((q*2^d+i)*b+j) =
      x.testBit (q*(2^d*b)+(i*a+j)) := by
  induction d generalizing c q i x with
  | zero =>
    have h : i = 0 := by simpa using hi
    simp [spread,h]
  | succ d ih =>
    have h := Nat.mul_le_mul_left (2^d) hab
    simp only [spread, Nat.shiftLeft_eq, one_mul]
    rw [pow_succ] at hi ⊢
    rcases lt_or_ge i (2^d) with he | he
    · rw [show q*(2^d*2)+i = (2*q)*2^d+i by ring, ih (by omega) he,
        show 2*q*(2^d*b) = q*(2*(2^d*b)) by ring, move_lo h (by omega) hq (lane_bound he hj)]
      congr 1
      ring
    · let z := i-2^d
      have hz : z < 2^d := by unfold z; omega
      have hi' : i = 2^d+z := by unfold z; omega
      rw [show q*(2^d*2)+i = (2*q+1)*2^d+z by rw [hi']; ring, ih (by omega) hz,
        show (2*q+1)*(2^d*b) = q*(2*(2^d*b))+2^d*b by ring, move_hi h (by omega) hq
          (lane_bound hz hj)]
      congr 1
      rw [hi']
      ring

theorem collect_test {a b d c q i j : ℕ} (hab : a ≤ b) (hq : q < c)
    (hi : i < 2^d) (hj : j < a) (x : ℕ) :
    (collectLanes a b d c x).testBit (q*(2^d*b)+(i*a+j)) =
      x.testBit ((q*2^d+i)*b+j) := by
  induction d generalizing c q i with
  | zero =>
    have h : i = 0 := by simpa using hi
    simp [collectLanes,h]
  | succ d ih =>
    have h := Nat.mul_le_mul_left (2^d) hab
    simp only [collectLanes, Nat.shiftLeft_eq, one_mul]
    rw [pow_succ] at hi ⊢
    rcases lt_or_ge i (2^d) with he | he
    · rw [show 2^d*2*b = 2*(2^d*b) by ring,
        move_lo le_rfl (by omega) hq (lane_bound he hj),
        show q*(2*(2^d*b)) = 2*q*(2^d*b) by ring, ih (by omega) he]
      congr 1
      ring
    · let z := i-2^d
      have hz : z < 2^d := by unfold z; omega
      have hi' : i = 2^d+z := by unfold z; omega
      rw [show q*(2^d*2*b)+(i*a+j) = q*(2*(2^d*b))+2^d*a+(z*a+j) by rw [hi']; ring,
        move_hi le_rfl (by omega) hq (lane_bound hz hj),
        show q*(2*(2^d*b))+2^d*b = (2*q+1)*(2^d*b) by ring, ih (by omega) hz]
      congr 1
      rw [hi']
      ring

end Strip.Lanes

end SquareBand
