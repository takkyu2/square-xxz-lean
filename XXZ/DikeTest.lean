module

public import XXZ.DikeCover

/-!
# A test on an arbitrary subfamily with a common budget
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

variable (S : Finset p.Blocks) [NeZero n]

def announce (p : Layout L N) (S : Finset p.Blocks) :=
  label p S ∘ loc p

def allowance (L r : ℕ) (a d v : ℝ) :=
  estimate L (8*r) a d (27*v) (54*v)

theorem test (hs : Sound ho (1/2) (1+d) β a N) (hp : Sleet.Fits p n (8*r))
    (ht : Sleet.Tempo β N n) (hb : 0 < β) (hd : 0 ≤ d) (ha : 0 ≤ a)
    {v : ℝ} (hv : (S.card : ℝ) ≤ v) :
    Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (allowance L r a d v) (fun u => 2*(a*r)*(Shoal.marked u (announce p S)).card) := by
  have hc : ((around p S).card : ℝ) ≤ 27*v :=
    (show ((around p S).card:ℝ) ≤ 27*S.card by exact_mod_cast around_size p S).trans
      (by gcongr)
  refine cell_cross (A:=thick p S) hs hp ht hb hd ha (by positivity) (label p S) hc ?_ (ramp S hp ht ha)
  intro j
  have hj := jump_out p (around p S) (f:=label p S) (y:=some true)
    (fun i hi => (high p S).mpr (fun h => hi ((around_mem p S).mpr h))) j
  have hn : (Brook.tally (Brook.jump p (label p S) j):ℝ) ≤ 2*(around p S).card := by exact_mod_cast hj
  linarith

end XY.Square.Dike
