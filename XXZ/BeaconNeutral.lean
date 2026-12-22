module

public import XXZ.BeaconWitness

/-!
# Neutral words evolve autonomously in the limiting imaginary-time equations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

open Expansion

def masked (f : State) : State := fun w => if XY.diff w = 0 then f w else 0

theorem mask_layer (c : Weights) (hc : Expansion.Neutral c) (f : State) :
    Expansion.layer c (masked f) = masked (Expansion.layer c f) := by
  funext w
  change _ = if XY.diff w = 0 then Expansion.layer c f w else 0
  by_cases hw : XY.diff w = 0
  · rw [ite_eq_left hw]
    exact hc.layer_congr w fun v hv => ite_eq_left (hv.trans hw)
  rw [ite_eq_right hw]
  refine (hc.layer_congr (f:=masked f) (g:=0) w (fun v hv => ite_eq_right (hv.trans_ne hw))).trans ?_
  simpa using Time.layer_sub c f f w

theorem cut {F : ℝ → State} (h : Time.Solution (field t K μ 0) F) :
    Time.Solution (field t K μ 0) (fun s => masked (F s)) where
  small w s hs := by
    unfold masked
    split
    · exact h.small w s hs
    simp
  deriv w s hs := by
    rw [mask_layer _ (field_neutral t K μ)]
    by_cases hw : XY.diff w = 0
    · simpa only [masked,ite_eq_left hw] using h.deriv w s hs
    simp only [masked,ite_eq_right hw,neg_zero]
    exact hasDerivWithinAt_const ..

theorem agrees {F G : Time.TableFlow} (hf : Euclidean t K μ ω F)
    (hg : Euclidean t K μ η G) (ha : Selection.Agrees ω η)
    (l r : Word Cell) (hl : XY.diff l = 0) (hr : XY.diff r = 0) (hu : 0 ≤ u) :
    F l u r = G l u r := by
  have hz : masked (F l 0) = masked (G l 0) := by
    funext w
    simp only [masked,hf.1,hg.1]
    by_cases hw : XY.diff w = 0
    · rw [ite_eq_left hw,ite_eq_left hw]
      exact ha _ (show XY.diff _ = 0 by rw [diff_add,hl,hw,add_zero])
    rw [ite_eq_right hw,ite_eq_right hw]
  have ht := Time.unique (cut (Time.eqn hf l)) (cut (Time.eqn hg l))
    (field_within _ _ _ ⟨le_rfl,zero_le_one⟩) (B_pos ..) hz hu
  simpa only [masked,ite_eq_left hr] using congrFun ht r

end XY.Square.Beacon
