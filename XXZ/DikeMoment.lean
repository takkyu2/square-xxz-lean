module

public import XXZ.DikeLong

/-!
# Exponential cost of all distinct loops escaping a prescribed collection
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

theorem long_test (hs : Sound ho (1/2) (1+d) β a N) (hp : Sleet.Fits p n (8*r))
    (ht : Sleet.Tempo β N n) (hb : 0 < β) (hd : 0 < d) (ha : 0 ≤ a)
    {v : ℝ} (hv : (S.card : ℝ) ≤ v) :
    Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (allowance L r a d v) (fun u => 2*(a*r)*((long p S u).card * (1/(2:ℝ)^28))) := by
  have hw := fun u : Story L N => (Crown.weight_pos
    (by norm_num : (0:ℝ)<1/2) (by linarith : 2*((1:ℝ)/2)<1+d) (dtpos hb N) u).le
  refine mixture (F:=fun f u => ((detected p S u f).card:ℝ)) hw (fun f => ?_)
    (by positivity) (fun u => count_mean (long p S u) (detected p S u)
      (fun _ h => chance p S u h))
  exact Dike.test (chosen p S f) hs hp ht hb hd.le ha
    ((show (↑(chosen p S f).card:ℝ) ≤ S.card by
      exact_mod_cast card_le_card (filter_subset (fun i => f i = true) S)).trans hv)

end XY.Square.Dike
