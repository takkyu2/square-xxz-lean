module

public import XXZ.FilmInner

/-!
# Separating one row of auxiliary bits from spectator coordinates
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


abbrev Hidden (w : ℕ) := Row w × Bool
abbrev Quiet (w n : ℕ) := Fin n → Hidden w

def peek (b : Bool) (x : Bool) (u : Hidden w) : Col w :=
  (u.1, if b then (u.2,x) else (x,u.2))

def expose (b : Bool) (w n : ℕ) : (Row n × Quiet w n) ≃ Board w n where
  toFun p i := peek b (p.1 i) (p.2 i)
  invFun x := (fun i => if b then (x i).2.2 else (x i).2.1,
    fun i => ((x i).1, if b then (x i).2.1 else (x i).2.2))
  left_inv p := by cases b <;> rfl
  right_inv x := by cases b <;> rfl

def shown (b : Bool) (x : Bool) (U : Col w → Mat d) := U ∘ peek b x

theorem outside_indices (b : Bool) (M : Mat (Row n)) (x y : Row n) (u v : Quiet w n) :
    outside w b M (expose b w n (x,u)) (expose b w n (y,v)) =
      if u = v then M x y else 0 := by
  cases b <;> simp [outside,expose,peek,rail,View.op_apply,View.each,View.comp,View.side,
    View.first,View.last,funext_iff,Prod.ext_iff]

omit [Fintype d] [DecidableEq d] in
theorem act_outside (b : Bool) (M : Mat (Row n)) (v : Board w n → Mat d) (x : Row n)
    (u : Quiet w n) :
    act (outside w b M) v (expose b w n (x,u)) =
      ∑ y, M x y • v (expose b w n (y,u)) := by
  rw [act,← (expose b w n).sum_comp,Fintype.sum_prod_type]
  simp [outside_indices,ite_smul]

omit [Fintype d] [DecidableEq d] in
theorem act_joint (b : Bool) (M : Mat (Row n)) (v : Board w n → Mat d) (x : Row n)
    (u : Quiet w n) (p : Fin n) (i : Fin w) (a : Axis) :
    act (dot p i a * outside w b M) v (expose b w n (x,u)) =
      ∑ y, M x y • act (dot p i a) v (expose b w n (y,u)) := by
  let z : Quiet w n := Function.update u p
    (Function.update (u p).1 i (turnBit a ((u p).1 i)),(u p).2)
  have ht (t : Row n) :
      trigger a p i (expose b w n (t,u)) = expose b w n (t,z) := by
    funext j
    by_cases hj : j = p
    · subst j; simp [z,trigger,alter,peek,expose]
    simp [z,trigger,peek,expose,hj]
  rw [act_mul,act_dot,ht,act_outside,Finset.smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [act_dot,ht,smul_comm]
  rfl

theorem prod_mark (p : Fin n) (v : Fin n → Mat d) (c : ℝ) :
    (List.ofFn (fun i => if i = p then c • v i else v i)).prod =
      c • (List.ofFn v).prod := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    cases p using Fin.cases with
    | zero => simp
    | succ p =>
      simp only [Ne.symm (Fin.succ_ne_zero p),Fin.succ_inj,↓reduceIte]
      rw [ih p (fun j => v j.succ),Matrix.mul_smul]

theorem act_sweep (p : Fin n) (i : Fin w) (a : Axis) (A : Fin n → Col w → Mat d)
    (x : Board w n) :
    act (dot p i a) (sweep A) x = sweep (fun j => if j = p then hit a i (A j) else A j) x := by
  rw [act_dot,sweep,sweep,← prod_mark p]
  congr 2
  funext j
  by_cases hj : j = p
  · subst j; simp [trigger,hit]
  simp [hj,trigger]

end SquareBand.Film
