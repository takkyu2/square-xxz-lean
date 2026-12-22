module

public import XXZ.DotsNormalize

/-!
# Expansion of a tensor product into formal Pauli monomials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

abbrev Label := Shape ℕ
abbrev Poly := List Product

def unitOp (w : World) (p : ℕ → Cell) (z : Product) :=
  Complex.I ^ z.1 • run w (place p z.2)

def evaluate (w : World) (p : ℕ → Cell) (u : Poly) := total u (unitOp w p)

def mono (u : List ℕ) (a : Bool × Tint) : Product :=
  (Nat.add (u.length % 2) (if a.1 then 2 else 0),u.zip a.2)

def lines (A : Label) (c : Dye) : Poly := (row A.1 A.2.length c).map (mono A.2)

theorem mono_phase (u : List ℕ) (a : Bool × Tint) :
    Complex.I^(mono u a).1 = twist u.length * sgn a.1 := by
  simp only [mono,Nat.add_eq,pow_add,twist,sgn]
  have h : u.length % 2 < 2 := Nat.mod_lt _ (by decide)
  cases a.1 <;> interval_cases u.length % 2 <;> simp [Complex.I_sq]

theorem line_art (w : World) (p : ℕ → Cell) (u : List ℕ) (s : Pattern) :
    evaluate w p (s.map (mono u)) = art w (u.map p) s := by
  induction s with
  | nil => simp [evaluate,art,draw]
  | cons a s ih =>
    change unitOp w p (mono u a) + evaluate w p (s.map (mono u)) = _
    rw [ih,unitOp,mono_phase,art,art,draw,List.length_map,smul_add,smul_smul,List.zip_map_left]
    rfl

theorem lines_part (w p) (A : Label) (c) :
    evaluate w p (lines A c) = part w (push p A) c := by
  simp only [part,push,List.length_map,lines,line_art]

def cross (x y : Product) : Product :=
  (Nat.add (Nat.mul 3 x.1) y.1,x.2.reverse ++ y.2)

def innerPoly (u v : Poly) : Poly := u.flatMap fun x => v.map (cross x)

theorem star_I_pow (n : ℕ) : conj (Complex.I^n) = Complex.I ^ (3*n) := by
  rw [map_pow,Complex.conj_I,pow_mul,show Complex.I^3 = -Complex.I by
    rw [pow_succ,Complex.I_sq,neg_one_mul]]

theorem cross_eval (w p) (x y) :
    unitOp w p (cross x y) = (unitOp w p x)ᴴ * unitOp w p y := by
  simp only [unitOp,cross,conjTranspose_smul,Complex.star_def,star_I_pow,run_adj,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,place,List.map_append,List.map_reverse,
    run_append,Nat.add_eq,Nat.mul_eq,pow_add]
  rw [mul_comm]

theorem inner_eval (w p) (u v : Poly) :
    evaluate w p (innerPoly u v) = (evaluate w p u)ᴴ * evaluate w p v := by
  induction u with
  | nil => simp [evaluate,innerPoly]
  | cons a u ih =>
    simp only [evaluate,innerPoly,List.flatMap_cons,total_append,total_map,cross_eval,
      total_cons,conjTranspose_add,Matrix.add_mul,total_mul] at ih ⊢
    rw [ih]

def product (A B : Label) : Poly :=
  innerPoly (lines A .x) (lines B .x) ++
  innerPoly (lines A .y) (lines B .y) ++
  innerPoly (lines A .z) (lines B .z)

theorem evaluate_add (w p) (u v : Poly) :
    evaluate w p (u++v) = evaluate w p u + evaluate w p v := total_append ..

theorem product_eval (w p A B) :
    (ev w.ψ (evaluate w p (product A B))).re = full w (push p A) (push p B) := by
  simp only [product,evaluate_add,inner_eval,lines_part,ev_add,Complex.add_re,full,gram]

end XY.Square.Dots
