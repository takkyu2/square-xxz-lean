module

public import XXZ.FilmPicture

/-!
# Advancing inward from either end of the strip
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


def action (e b : Bool) (T U : StripSeq w d n) (σ : Mat d) (x y : Row n) :=
  Strip.Transfer.shift e (narrow b T x) (narrow b U y) σ

def outEdge (e : Bool) (n : ℕ) : Fin (n+1) :=
  if e then Fin.last n else 0

def dropEdge (e : Bool) (T : StripSeq w d (n+1)) : StripSeq w d n :=
  fun i => T (if e then i.castSucc else i.succ)

def pieces (e : Bool) (n : ℕ) := if e then front n else rear n

theorem narrow_add (T : StripSeq w d (n+m)) (b : Bool) (x : Row n) (y : Row m) :
    narrow b T (Fin.append x y) ∘ (Fin.appendEquiv n m) =
      Strip.join (narrow b (fun i => T (Fin.castAdd m i)) x)
        (narrow b (fun i => T (Fin.natAdd n i)) y) := by
  funext u
  change sweep _ (Fin.append u.1 u.2) = _
  rw [sweep_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem narrow_last (T : StripSeq w d (n+1)) (b : Bool) (x : Row (n+1)) :
    narrow b T x ∘ (Fin.snocEquiv (fun _ : Fin (n+1) => Hidden w)) =
      fun v => narrow b (dropEdge true T) (front n x).1 v.2 *
        shown b (front n x).2 (T (Fin.last n)) v.1 := by
  funext v
  change sweep _ (Fin.snoc v.2 v.1) = _
  rw [sweep,List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp
  rfl

theorem narrow_first (T : StripSeq w d (n+1)) (b : Bool) (x : Row (n+1)) :
    narrow b T x ∘ (Fin.consEquiv (fun _ : Fin (n+1) => Hidden w)) =
      fun v => shown b (rear n x).2 (T 0) v.1 * narrow b (dropEdge false T) (rear n x).1 v.2 := by
  funext v
  change sweep _ (Fin.cons v.1 v.2) = _
  rw [sweep,List.ofFn_succ,List.prod_cons]
  simp
  rfl

theorem action_step (e b : Bool) (T U : StripSeq w d (n+1)) (σ : Mat d)
    (x y : Row (n+1)) :
    action e b T U σ x y = Strip.Transfer.shift e
      (shown b (pieces e n x).2 (T (outEdge e n)))
      (shown b (pieces e n y).2 (U (outEdge e n)))
      (action e b (dropEdge e T) (dropEdge e U) σ (pieces e n x).1 (pieces e n y).1) := by
  cases e
  · rw [action,Strip.Transfer.shift]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [← receive_rename (Fin.consEquiv (fun _ : Fin (n+1) => Hidden w)),
      narrow_first,narrow_first]
    exact receive_join _ _ _ _ _
  · rw [action,Strip.Transfer.shift]
    simp only [↓reduceIte]
    let h := Fin.snocEquiv (fun _ : Fin (n+1) => Hidden w)
    rw [← send_rename h,narrow_last,narrow_last,← send_rename (Equiv.prodComm _ _)]
    exact send_join _ _ _ _ _

theorem action_zero (e b : Bool) (T U : StripSeq w d 0) (σ : Mat d) (x y : Row 0) :
    action e b T U σ x y = σ := by
  cases e <;> simp [action,Strip.Transfer.shift,narrow,sweep,send,receive]

def beginWith (n m : ℕ) (T : StripSeq w d (n+m)) : StripSeq w d n :=
  fun i => T (Fin.castAdd m i)

def endWith (n m : ℕ) (T : StripSeq w d (n+m)) : StripSeq w d m :=
  fun i => T (Fin.natAdd n i)

theorem picture_parts (b : Bool) (T U : StripSeq w d (n+m)) (σ : Mat d)
    (x y : Row n) (p q : Row m) :
    picture b T U σ (Fin.append x p) (Fin.append y q) =
      Strip.Transfer.inner
        (action true b (beginWith n m T) (beginWith n m U) σ x y)
        (action false b (endWith n m T) (endWith n m U) 1 p q) := by
  rw [picture,Matrix.of_apply,← send_rename (Fin.appendEquiv n m),narrow_add,narrow_add,
    join_trace]
  rfl

end SquareBand.Film
