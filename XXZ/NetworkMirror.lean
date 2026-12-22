module

public import XXZ.NetworkSymmetry

/-!
# Reflection of the second coordinate on arbitrary periodic squares
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources Matrix

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}
variable {L : ℕ}

def reflect (L : ℕ) : Equiv.Perm (Site L) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)

theorem reflect_point (x : Site L) : reflect L x = (x.1,-x.2) := rfl

def start (L : ℕ) (b : Bool) : Equiv.Perm (Site L) :=
  if b then (reflect L).trans (Equiv.addRight (-project L (step true))) else reflect L

theorem rev (L : ℕ) (x : Site L) :
    reflect L (x + project L (step true)) = start L true x := by
  simp only [start,ite_true,Equiv.trans_apply,Equiv.coe_addRight,reflect_point]
  ext <;> simp [project,step,add_comm]

theorem fwd (L : ℕ) (x : Site L) :
    reflect L (x + project L (step false)) = reflect L x + project L (step false) := by
  ext <;> simp [project,step,reflect_point]

theorem tip (L : ℕ) (x : Site L) :
    start L true x + project L (step true) = reflect L x := by
  simp [start]

theorem reflect_hop (x : Site L) (b : Bool) :
    MovesOp (reflect L) (bond L x b + (bond L x b)ᴴ)
      (bond L (start L b x) b + (bond L (start L b x) b)ᴴ) := by
  rw [bond,bond,hop_adj,hop_adj]
  cases b
  · rw [show start L false = reflect L by simp [start],← fwd]
    exact MovesOp.add (.edge _ _ _) (.edge _ _ _)
  rw [tip,← rev,add_comm (hop (reflect L _) _)]
  exact MovesOp.add (.edge _ _ _) (.edge _ _ _)

theorem reflect_count (x : Site L) (b : Bool) :
    MovesOp (reflect L) (densityBond L x b) (densityBond L (start L b x) b) := by
  simp only [densityBond]
  cases b
  · rw [show start L false = reflect L by simp [start],← fwd]
    exact MovesOp.mul (.edge _ _ _) (.edge _ _ _)
  rw [tip,← rev,occupation_commute (reflect L _) _]
  exact MovesOp.mul (.edge _ _ _) (.edge _ _ _)

theorem reflect_sym (L : ℕ) : Sym (reflect L) := by
  intro t K μ
  have hh : MovesOp (reflect L) (∑ x, ∑ a, (bond L x a + (bond L x a)ᴴ))
      (∑ x, ∑ a, (bond L x a + (bond L x a)ᴴ)) := by
    rw [sum_comm]
    refine MovesOp.sum (Equiv.refl Bool) fun a => MovesOp.sum (start L a) fun x => ?_
    exact reflect_hop _ _
  have hd : MovesOp (reflect L) (interaction L) (interaction L) := by
    rw [interaction,sum_comm]
    refine MovesOp.sum (Equiv.refl Bool) fun a => MovesOp.sum (start L a) fun x => ?_
    exact reflect_count _ _
  rw [hamiltonian,sum_sub_distrib,← smul_sum,← smul_sum]
  refine MovesOp.add (MovesOp.sub (.smul _ hh) (.smul _ ?_)) (.smul _ hd)
  exact MovesOp.sum (reflect L) fun x => MovesOp.edge _ _ _

theorem exchange_sym (L : ℕ) : Sym (exchangeAxes L) := fun _ _ _ => move_H (square_steps L) _ _ _

theorem shift_sym (x : Site L) : Sym (Equiv.addLeft x) := by
  have h : PreservesSteps (Equiv.addLeft x) (Equiv.refl Bool) := fun _ _ => (add_assoc ..).symm
  exact fun _ _ _ => move_H h _ _ _

end XY.Square.Network
