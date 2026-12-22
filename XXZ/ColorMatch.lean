module

public import XXZ.ColorZSplit

/-!
# Subdividing the invariant matching expansion into adjacent pages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Bands.Spins

variable {D E : Index} {c e : ℤ} {A : Test} {l r z : Terms} {q : Bool} {k : ℕ}

open Atlas hiding Terms

variable {P Q : Pages} {s : Slice} {f : ℕ → ℝ}

def matching (b : Handbook) (E : Index) (s : Slice) (i : ℕ) : ℕ → Page
  | 0 => Prism.none
  | n+1 => Prism.join (matchLine b E s (i+n) (Atlas.span s (i+n))) (matching b E s i n)

theorem matching_start (b E s n) : matchGroup b E s n = matching b E s 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matchGroup,matching,zero_add,ih]

theorem matching_append (b E s i n k) :
    matching b E s i (n+k) =
      Prism.join (matching b E s (i+n) k) (matching b E s i n) := by
  induction k with
  | zero => simp [matching,Prism.none,Prism.join]
  | succ k ih =>
    rw [← Nat.add_assoc,matching,ih,matching,Nat.add_assoc]
    simp [Prism.join,Bool.and_assoc]

structure PostedFlat (m : ℕ) (v : Page) (P : Pages) : Prop where
  ready : v.ok
  statement : normalized m v.items P

theorem match_split {b E s i n k}
    (h : PostedFlat m (matching b E s (i+n) k) P)
    (t : PostedFlat m (matching b E s i n) Q) :
    PostedFlat m (matching b E s i (n+k)) (Atlas.join P Q) := by
  rw [matching_append]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.ready,t.ready⟩,h.statement.add t.statement⟩

theorem match_whole {b E s n}
    (h : PostedFlat m (matching b E s 0 n) P) :
    PostedFlat m (matchGroup b E s n) P := by
  rwa [matching_start]

end XY.Square.Dots.Prism
