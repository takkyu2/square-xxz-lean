module

public import XXZ.DikePulse

/-!
# Sensitivity of the sampled corner to a single time or space step
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {j k : Pulse n r}

theorem at_time (hp : Sleet.Fits p n (8*r)) (h : point p j z ≠ point p j (time z)) :
    residue p.t z.1 + clock j + 1 = p.t.width := by
  apply one_change p.t _ (hp.time.symm ▸ clock_lt j)
  intro he
  apply h
  simp only [point,loc,zone,offset_eq,Brook.time,Prod.fst_add,Prod.snd_add]
  rw [add_right_comm z.1 1,he]

theorem at_space (hp : Sleet.Fits p n (8*r)) (b : Bool)
    (h : point p j z ≠ point p j (space b z)) :
    (if b then residue p.y z.2.2 else residue p.x z.2.1) + row j + 1 = 8*r := by
  cases b
  · have ht (x : Site L) : tip (x,false) = (x.1+1,x.2) := by ext <;> simp [tip,XY.step,project]
    refine Eq.trans (coord_change p.x z.2.1 (hp.x.symm ▸ row_lt j) ?_) hp.x
    intro he
    apply h
    simp only [point,loc,zone,offset_eq,Brook.space,ht,Prod.fst_add,Prod.snd_add]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact he.trans (congrArg (fun x : Coord L => Region.index p.x x)
      (add_right_comm z.2.1 (row j : Coord L) 1))
  have ht (x : Site L) : tip (x,true) = (x.1,x.2+1) := by ext <;> simp [tip,XY.step,project]
  refine Eq.trans (coord_change p.y z.2.2 (hp.y.symm ▸ row_lt j) ?_) hp.y
  intro he
  apply h
  simp only [point,loc,zone,offset_eq,Brook.space,ht,Prod.fst_add,Prod.snd_add]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact he.trans (congrArg (fun x : Coord L => Region.index p.y x)
    (add_right_comm z.2.2 (row j : Coord L) 1))

end XY.Square.Dike
