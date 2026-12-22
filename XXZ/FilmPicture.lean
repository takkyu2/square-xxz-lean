module

public import XXZ.FilmExpose

/-!
# Effective auxiliary matrix at the marked site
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


abbrev StripSeq (w : ℕ) (d : Type) (n : ℕ) := Fin n → Col w → Mat d

def narrow (b : Bool) (T : StripSeq w d n) (x : Row n) :=
  sweep (fun i => shown b (x i) (T i))

def picture (b : Bool) (T U : StripSeq w d n) (σ : Mat d) : Mat (Row n) :=
  Matrix.of fun x y => (send (narrow b T x) (narrow b U y) σ).trace

def route (V : Bool → Col w → Mat d) (s : Bool) (n : ℕ) : StripSeq w d n :=
  fun j => V (Strip.shift s j.val)

theorem narrow_eq (b : Bool) (T : StripSeq w d n) (x : Row n) (u : Quiet w n) :
    sweep T (expose b w n (x,u)) = narrow b T x u := rfl

theorem picture_formula (b : Bool) (T U : StripSeq w d n) (σ : Mat d) (hs : σ.PosSemidef)
    (M : Mat (Row n)) (A : Mat (Board w n))
    (he : ∀ (x : Row n) (u : Quiet w n),
      act A (sweep T) (expose b w n (x,u)) = ∑ y, M x y • sweep U (expose b w n (y,u))) :
    (Strip.density (sweep T) σ * A).trace = Strip.Transfer.inner (picture b T U σ) M := by
  rw [act_trace _ hs, ← (expose b w n).sum_comp,Fintype.sum_prod_type,inner_eq]
  refine sum_congr rfl fun x _ => ?_
  simp only [he,narrow_eq,Finset.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,
    picture,Matrix.of_apply,send,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

def stamp (i : Fin w) (a : Option Axis) (t : Col w → Mat d) :=
  match a with
  | none => t
  | some j => hit j i t

def stampAt (z : Fin n) (i : Fin w) (a : Option Axis) (T : StripSeq w d n) : StripSeq w d n :=
  fun j => if j = z then stamp i a (T j) else T j

variable [NeZero w]

def viewMat (V : Bool → Col w → Mat d) (ρ : Bool → Mat d) (s : Bool) (b : Bool) (z : Fin n)
    (a : Option Axis) : Mat (Row n) :=
  picture b (route V s n) (stampAt z (tip w b) a (route V s n)) (ρ s)

theorem out_raw (s b : Bool) (hs : (ρ s).PosSemidef) (z : Fin n) (a : Axis)
    (D A : Mat (Row n)) :
    -raw V ρ s (actual w z b a D A) =
      Strip.Transfer.inner (viewMat V ρ s b z (some a)) A -
      Strip.Transfer.inner (viewMat V ρ s b z none) D := by
  have h₀ : stampAt z (tip w b) none (route V s n) = route V s n := by
    funext j; simp [stampAt,stamp]
  rw [raw,actual,Matrix.mul_sub,trace_sub,neg_sub,viewMat,viewMat,h₀]
  congr 1
  · apply picture_formula _ _ _ _ hs
    intro x u
    rw [act_joint]
    simp only [act_sweep]
    rfl
  · exact picture_formula _ _ _ _ hs D _ (act_outside b D _)

end SquareBand.Film
