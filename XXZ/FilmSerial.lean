module

public import XXZ.FilmRun

/-!
# Interleaved pairs of boundary words in a virtual batch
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


def shuffle : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r+1, x, y => shuffle r (x/2) (y/2) * 4 + (x%2*2 + y%2)

theorem shuffle_lt (r x y : ℕ) : shuffle r x y < 4^r := by
  induction r generalizing x y with
  | zero => simp [shuffle]
  | succ r ih =>
    rw [shuffle,pow_succ]
    have := ih (x/2) (y/2)
    omega

def twin (x y : Bool) : Fin 4 :=
  Strip.Lanes.address (finTwoEquiv.symm x) (finTwoEquiv.symm y)

def serial (e : Bool) (x y : Row n) : Fin (4^n) :=
  ⟨shuffle n (bits (!e) n x) (bits (!e) n y),shuffle_lt _ _ _⟩

theorem bits_val (e : Bool) (x : Row (n+1)) :
    (bits (!e) (n+1) x).val =
      (bits (!e) n (pieces e n x).1).val * 2 + (finTwoEquiv.symm (pieces e n x).2).val := by
  cases e <;> rw [bits] <;> change _ + 2 * _ = _ <;> rw [Nat.add_comm,Nat.mul_comm] <;> rfl

theorem serial_succ (e : Bool) (x y : Row (n+1)) :
    serial e x y = Fin.cast (pow_succ 4 n).symm
      (Strip.Lanes.address (serial e (pieces e n x).1 (pieces e n y).1)
        (twin (pieces e n x).2 (pieces e n y).2)) := by
  apply Fin.ext
  simp only [serial,Fin.val_cast,Strip.Lanes.address,twin,shuffle,bits_val]
  have h₁ := (finTwoEquiv.symm (pieces e n x).2).isLt
  have h₂ := (finTwoEquiv.symm (pieces e n y).2).isLt
  congr 3 <;> omega

def locate (n m x y : ℕ) :=
  (shuffle n (x / 2^m) (y / 2^m), shuffle m (x % 2^m) (y % 2^m))

theorem boundary_val (r : ℕ) (x : Row (r+1)) (p : Row r) :
    (boundaryCode r (Fin.append x p)).val =
      (bits false (r+1) x).val * 2^r + (bits true r p).val := by
  let E := @Fin.appendEquiv Bool (r+1) r
  change (finProdFinEquiv (((bits false (r+1)).prodCongr (bits true r))
    (E.symm (E (x,p))))).val = _
  rw [Equiv.symm_apply_apply]
  change _ + 2^r * _ = _
  rw [Nat.add_comm,Nat.mul_comm]
  rfl

theorem locate_val (r : ℕ) (x y : Row (r+1)) (p q : Row r) :
    locate (r+1) r (boundaryCode r (Fin.append x p)) (boundaryCode r (Fin.append y q)) =
      ((serial true x y).val,(serial false p q).val) := by
  have hc (x : Row (r+1)) (p : Row r) :
      (boundaryCode r (Fin.append x p)).val / 2^r = (bits false (r+1) x).val ∧
      (boundaryCode r (Fin.append x p)).val % 2^r = (bits true r p).val := by
    rw [boundary_val,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (bits true r p).isLt,Nat.zero_add,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (bits true r p).isLt]
    exact ⟨rfl,rfl⟩
  rw [locate,(hc x p).1,(hc x p).2,(hc y q).1,(hc y q).2]
  rfl

end SquareBand.Film
