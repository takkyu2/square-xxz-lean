module

public import XXZ.DotsPacked

/-!
# Checking the spatial equivalence of scalar-product labels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Index := ℕ → ℕ

def toggle (g : Cell → Cell) (b : Bool) := if b then g else id

def action (a : ℕ) :=
  plus (pixel ((a/8)%1024)) ∘ toggle flipX (a.testBit 0) ∘
    toggle flipY (a.testBit 1) ∘ toggle diag (a.testBit 2)

theorem toggled {g : Cell → Cell} (h : Motion w g) (b) : Motion w (toggle g b) := by
  cases b
  · exact Motion.id _
  exact h

theorem moved (w a) : Motion w (action a) :=
  (Motion.translate w _).comp ((toggled (Motion.horizontal w) _).comp
    ((toggled (Motion.vertical w) _).comp (toggled (Motion.diagonal w) _)))

def source (a : ℕ) := Nat.shiftRight a 25
def address (a : ℕ) := Nat.land a 4095
def value (D : Index) (w : World) (i : ℕ) := moment w (unpack (D i))

def consistent (D : Index) (a : ℕ) : Bool :=
  let u := unpack (source a)
  let v := carry (action (Nat.shiftRight a 12)) (unpack (D (address a)))
  decide (flat u).Nodup && (u.map order).isPerm (v.map order)

theorem alias_ok {D a} (h : consistent D a) :
    ∀ᶠ w in large, moment w (unpack (source a)) = value D w (address a) := by
  simp only [consistent,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at h
  filter_upwards [perm_moment h.2 h.1] with w hw
  rw [hw,(moved w _).carry_ev]; rfl

def scan (f : ℕ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (Nat.add i n) && scan f i n

def Verified (f : ℕ → Bool) (i n : ℕ) := ∀ j, i ≤ j → j < i+n → f j = true

theorem scanned {f i n} (h : scan f i n = true) : Verified f i n := by
  induction n with
  | zero => intro j hj he; omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    intro j hj he
    rcases Nat.eq_or_lt_of_le (show j ≤ i+n by omega) with rfl|hlt
    · exact h.1
    exact ih h.2 _ hj hlt

theorem Verified.join {f i n m} (a : Verified f i n) (b : Verified f (i+n) m) :
    Verified f i (n+m) := by
  intro j hj he
  by_cases ht : j < i+n
  · exact a _ hj ht
  exact b _ (by omega) (by omega)

structure Names where
  D : Index
  key : Index
  size : ℕ
  valid : Verified (consistent D ∘ key) 0 size

theorem Names.eq {d : Names} {i : ℕ} (h : i < d.size) :
    ∀ᶠ w in large, moment w (unpack (source (d.key i))) = value d.D w (address (d.key i)) :=
  alias_ok (d.valid _ (Nat.zero_le _) (by omega))

end XY.Square.Dots
