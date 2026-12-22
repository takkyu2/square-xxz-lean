module

public import XXZ.DriveTriangle

/-!
# Pulses for a bend along any three marked cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem x_add (d : Clock l) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (i j : Cell) (hc : 0 ≤ a) :
    Under d (fun n v => a * mass ((px l i n+px l j n) *ᵥ v)) := by
  apply under_plus hc ((bx l i).add (bx l j)) (fun _ => (Aim.herm_x _).add (Aim.herm_x _))
    (fun _ => (active_x _).add (active_x _))
  intro α h
  simpa only [add_mulVec,mulVec_add] using (clear_x ht ha h i).add (clear_x ht ha h j)

theorem x_sub (d : Clock l) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (i j : Cell) (hc : 0 ≤ a) :
    Under d (fun n v => a * mass ((px l i n-px l j n) *ᵥ v)) :=
  under_plus hc (bsub (bx l i) (bx l j)) (fun _ => (Aim.herm_x _).sub (Aim.herm_x _))
    (fun _ => (active_x _).sub (active_x _)) (fun _ h => fixed_x d ht ha i j _ h.1)

theorem w_bend (d : Clock l) (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2)
    (i j k : Cell) (hc : 0 ≤ a) :
    Under d (fun n v => -a * mass (bend (l.loc i n) (l.loc j n) (l.loc k n) *ᵥ v)) := by
  have hb := bsub (bsub (bw l i) (bw l j)) (bsub (bw l j) (bw l k))
  apply under_minus hc hb
    (fun _ => ((Ray.W_h _).sub (Ray.W_h _)).sub ((Ray.W_h _).sub (Ray.W_h _)))
  · intro n
    simp only [pw,smul_sub]
    exact ((active_w _).sub (active_w _)).sub ((active_w _).sub (active_w _))
  intro α h
  simpa only [sub_mulVec,mulVec_sub] using (fixed_w d ht ha i j _ h).sub (fixed_w d ht ha j k _ h)

def Joined (d : Clock l) (i j : Cell) := ∀ a : ℝ, 0 ≤ a →
  Under d (fun n v => a * chord (l.loc i n) (l.loc j n) v)

theorem Joined.symm (h : Joined d i j) : Joined d j i :=
  fun a ha => (h a ha).eq fun _ _ => by rw [chord_symm]

theorem Joined.trans {k : Cell} (h : Joined d i j) (g : Joined d j k)
    (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) : Joined d i k := by
  intro a hc
  have hu : 0 ≤ 2*a := by positivity
  have h₁ := ((h _ hu).add (g _ hu)).add (x_add d ht ha i j hu)
  have h₂ := ((h₁.add (x_add d ht ha j k hu)).add (x_sub d ht ha i k hc)).add (w_bend d ht ha i j k hc)
  exact (h₂.add (under_code (code_const d (-16*a)))).eq fun n v => triangle _ _ _ v a

end XY.Square.Drive
