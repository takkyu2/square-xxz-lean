module

public import XXZ.FilmAct
public import XXZ.Sheet.Strip.Fiber

/-!
# Evaluation of bonds entirely in the physical part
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


def sweep (A : Fin n → X → Mat d) (x : Fin n → X) :=
  (List.ofFn fun i => A i (x i)).prod

def two (X : Type) : X × X ≃ (Fin 2 → X) where
  toFun p j := if j = 0 then p.1 else p.2
  invFun x := (x 0,x 1)
  left_inv p := by simp
  right_inv x := by funext j; fin_cases j <;> rfl

omit [Fintype X] [DecidableEq X] in
theorem sweep_add (A : Fin (n+m) → X → Mat d) (x : Fin n → X) (y : Fin m → X) :
    sweep A (Fin.append x y) = sweep (fun i => A (Fin.castAdd m i)) x *
      sweep (fun i => A (Fin.natAdd n i)) y := by
  simp [sweep,List.ofFn_add]
  rfl

theorem scheme_one (s : Bool) (x : Board w 1) :
    Strip.scheme V s 1 x = V s (x 0) := by simp [Strip.scheme,List.ofFn_succ]

theorem scheme_two (s : Bool) (x : Board w 2) :
    Strip.scheme V s 2 x = V s (x 0) * V (!s) (x 1) := by
  simp [Strip.scheme,List.ofFn_succ]

theorem across_trace (s : Bool) (h : (ρ s).PosSemidef) (a : Axis) (i j : Fin w) :
    raw V ρ s (dot (0 : Fin 1) i a * dot 0 j a) =
      Strip.Transfer.inner (send (V s) (hit a i (hit a j (V s))) (ρ s)) 1 := by
  rw [raw,act_trace _ h,act_mul,← trace_inner,send,trace_sum,← (Strip.singleton (Col w)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp only [act_dot,scheme_one,trigger,Function.update_self,hit]
  rfl

theorem along_trace (s : Bool) (h : (ρ s).PosSemidef) (a : Axis) (i : Fin w) :
    raw V ρ s (dot (0 : Fin 2) i a * dot 1 i a) =
      Strip.Transfer.inner (send (V s) (hit a i (V s)) (ρ s))
        (receive (V (!s)) (hit a i (V (!s))) 1) := by
  rw [raw,act_trace _ h,act_mul,← join_trace,send,trace_sum,← (two (Col w)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp [act_dot,scheme_two,trigger,two,hit,Strip.join]
  ring

omit [DecidableEq X] [DecidableEq Y] [DecidableEq d] in
theorem send_rename (e : X ≃ Y) (T U : Y → Mat d) (Z : Mat d) :
    send (T ∘ e) (U ∘ e) Z = send T U Z :=
  e.sum_comp fun i => (T i)ᴴ * Z * U i

omit [DecidableEq X] [DecidableEq Y] [DecidableEq d] in
theorem receive_rename (e : X ≃ Y) (T U : Y → Mat d) (Z : Mat d) :
    receive (T ∘ e) (U ∘ e) Z = receive T U Z :=
  e.sum_comp fun i => T i * Z * (U i)ᴴ

end SquareBand.Film
