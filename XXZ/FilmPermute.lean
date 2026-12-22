module

public import XXZ.FilmCross

/-!
# Reading a square matrix in certificate order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


abbrev squareSize (k : ℕ) := 2^(k+1)*2^k

def choosePair (k : ℕ) (zs : Rows) (i j : ℕ) :=
  let t := locate (k+1) k i j
  Gram.digit 208 (zs[t.1]?.getD 0) t.2

def permute (k : ℕ) (zs : Rows) :=
  (List.range (squareSize k)).map fun i =>
    sections 208 1 ((List.range (squareSize k)).map (choosePair k zs i))

def decoded (k : ℕ) (zs : Rows) : Mat (Row (k+1+k)) :=
  Matrix.of fun x y => (matrix (squareSize k) (squareSize k) 208 zs
    (boundaryCode k x) (boundaryCode k y) : ℝ) / 2^168

theorem permute_length (k : ℕ) (zs : Rows) : (permute k zs).length = squareSize k :=
  by simp [permute]

theorem permute_val (k : ℕ) (zs : Rows) (i j : Fin (squareSize k)) :
    Strip.Lanes.val 208 (permute k zs) i j =
      Strip.Lanes.val 208 zs (locate (k+1) k i j).1 (locate (k+1) k i j).2 := by
  have hi : i.val < (List.range (squareSize k)).length := by simp
  have hj : j.val < (List.range (squareSize k)).length := by simp
  have h := sections_digit (show j.val <
    ((List.range (squareSize k)).map (choosePair k zs i)).length by simp) (by decide : 0 < 1) 208
  simp only [Nat.mul_one,Nat.add_zero,List.getElem?_map,List.getElem?_eq_getElem hj,
    Option.map_some,Option.getD_some,List.getElem_range] at h
  simp only [permute,Strip.Lanes.val,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some,List.getElem_range,Strip.Lanes.scalar,h]
  rw [choosePair,Gram.digit, Nat.mul_zero, Nat.shiftRight_zero, Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ (by positivity)

def contractRow (r k : ℕ) (p q : Rows) :=
  permute k (contract r (4^(k+1)) (4^k) p q)

theorem decoded_value (hr : r ≤ 32) (hk : k ≤ 3) (hp : p.length = r) (hq : q.length = r)
    (x y : Row (k+1)) (u v : Row k) :
    decoded k (contractRow r k p q) (Fin.append x u) (Fin.append y v) =
      Strip.Transfer.inner (environment r (4^(k+1)) p (serial true x y))
        (environment r (4^k) q (serial false u v)) := by
  rw [contract_read hr (show 4^k ≤ 64 from Nat.pow_le_pow_right (by decide) hk) hp hq]
  let z := contract r (4^(k+1)) (4^k) p q
  change (Strip.Lanes.val 208 (permute k z) (boundaryCode k (Fin.append x u))
    (boundaryCode k (Fin.append y v)) : ℝ) / 2^168 = _
  rw [permute_val k z (boundaryCode k (Fin.append x u)) (boundaryCode k (Fin.append y v)),
    locate_val]
  rfl

def Accurate (k : ℕ) (zs : Rows) (M : Mat (Row (k+1+k))) : Prop :=
  zs.length = squareSize k ∧ ∀ x y, |decoded k zs x y - M x y| ≤ 1/10^18

theorem Tape.accurate {w : ℕ} [NeZero w] {W : Bool → Col w → Mat (Fin r)}
    {ρ : Bool → Mat (Fin r)} {s b : Bool} {a : Option Axis} {zs : Rows}
    (h : Tape true b (leftPart W s k) (leftHit W s b k a) (ρ s) p)
    (j : Tape false b (rightPart W s k) (rightPart W s k) 1 q)
    (hr : r ≤ 32) (hk : k ≤ 3) (hz : contractRow r k p q = zs) :
    Accurate k zs (viewMat W ρ s b (centerBit k) a) := by
  subst zs
  refine ⟨permute_length _ _,fun x y => ?_⟩
  obtain ⟨⟨x,u⟩,rfl⟩ := (Fin.appendEquiv (k+1) k).surjective x
  obtain ⟨⟨y,v⟩,rfl⟩ := (Fin.appendEquiv (k+1) k).surjective y
  have hj : Tape false b (endWith (k+1) k (route W s (k+1+k)))
      (endWith (k+1) k (puncture W s b k a)) 1 q := by
    rw [right_plain]; exact j
  change |decoded k _ (Fin.append x u) (Fin.append y v) - _| ≤ _
  rw [decoded_value hr hk h.length j.length]
  exact Tape.close (T := route W s (k+1+k)) (U := puncture W s b k a)
    h hj (by omega) (by omega) x y u v

end SquareBand.Film
