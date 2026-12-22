module

public import XXZ.ColorSplit

/-!
# Keeping the stationarity error bound when joining disjoint pieces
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

theorem z_append (B : Handbook) (g : Index) (l r : List Equation) (i : ℕ) :
    zGroup B g (l++r) i =
      Prism.join (zGroup B g l i) (zGroup B g r (i+l.length)) := by
  induction l generalizing i with
  | nil => simp [zGroup,Prism.none,Prism.join]
  | cons a l ih =>
    simp only [List.cons_append,zGroup,ih,cond_eq_ite,List.length_cons,Prism.join,
      show Nat.succ i+l.length = i+(l.length+1) by omega]
    split <;> simp [Bool.and_assoc]

structure Posted (m : ℕ) (v : Page) (P : Pages) : Prop where
  ready : v.ok
  statement : Shifted m v.items P

theorem posted_split {a b : Page} (h : Posted m a P) (g : Posted m b Q) :
    Posted m (Prism.join a b) (Atlas.join P Q) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨h.ready,g.ready⟩,h.statement.add g.statement⟩

theorem z_split {B : Handbook} {v : List Equation} {g : Index} {i : ℕ} (n : ℕ) (hn : n ≤ v.length)
    (h : Posted m (zGroup B g (v.take n) i) P)
    (t : Posted m (zGroup B g (v.drop n) (i+n)) Q) :
    Posted m (zGroup B g v i) (Atlas.join P Q) := by
  have he := z_append B g (v.take n) (v.drop n) i
  rw [List.take_append_drop,List.length_take,min_eq_left hn] at he
  rw [he]
  exact posted_split h t

def zeroesFrom (a : Index) (weight : ℕ → ℤ) (i : ℕ) : ℕ → Terms
  | 0 => []
  | n+1 => prod (weight (i+n)) (zeroItems (a (i+n))) ++ zeroesFrom a weight i n

theorem from_start (a weight n) : offsetting a weight n = zeroesFrom a weight 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [offsetting,zeroesFrom,zero_add,ih]

theorem zeroes_append (a weight i n k) :
    zeroesFrom a weight i (n+k) =
      zeroesFrom a weight (i+n) k ++ zeroesFrom a weight i n := by
  induction k with
  | zero => simp [zeroesFrom]
  | succ k ih => rw [← Nat.add_assoc,zeroesFrom,ih,zeroesFrom,List.append_assoc,Nat.add_assoc]

theorem zeroes_split {a weight i n k}
    (h : normalized m (zeroesFrom a weight (i+n) k) P)
    (t : normalized m (zeroesFrom a weight i n) Q) :
    normalized m (zeroesFrom a weight i (n+k)) (Atlas.join P Q) := by
  rw [zeroes_append]
  exact h.add t

theorem zeroes_whole {a weight n} (h : normalized m (zeroesFrom a weight 0 n) P) :
    normalized m (offsetting a weight n) P := by
  rwa [from_start]

end XY.Square.Dots.Prism
