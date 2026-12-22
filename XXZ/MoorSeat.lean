module

public import XXZ.MoorCharge

/-!
# Cells and time bands supporting the charge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {w : Fin z}
  {P : Mark L N → Prop} {v : Mark L N}

abbrev Seats (p : Layout L N) (z : ℕ) := p.Blocks × Fin z

def seats (h : p.t.width=z*H) (M : Board L N) (u : Story L N) (P : Mark L N → Prop) :=
  univ.filter (fun x : Seats p z => Nonempty (Job h M u x.1 x.2 P))

theorem Job.seen (D : Job h M u j w P) (hp : Sleet.Fits p M.n B)
    (hb : 2 ≤ B) : Moor.active p j u D.tick := by
  have hd := touch hp (NeZero.pos _) hb D.follows D.active
  have ht := (zone_eq (p:=p) (i:=D.tick) (x:=D.origin.2) (j:=j)).mpr
    ⟨run_inside h j w _ D.inside,(loc_eq.mp D.home).2⟩
  rwa [ht] at hd

theorem Job.same (D D' : Job h M u j w P) (hp : Sleet.Fits p M.n B)
    (hb : 2 ≤ B) : D.tick = D'.tick :=
  D.test.one D.inside D'.inside (D.seen hp hb) (D'.seen hp hb)

def chair (h : p.t.width=z*H) (M : Board L N) (u : Story L N) (P : Mark L N → Prop)
    (x : Seats p z) : Finset (Mark L N) :=
  if he : Nonempty (Job h M u x.1 x.2 P) then
    let i := (Classical.choice he).tick
    ({i,i+1} : Finset (Fin N)) ×ˢ ground p x.1
  else ∅

end XY.Square.Moor
