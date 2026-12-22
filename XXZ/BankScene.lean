module

public import XXZ.BankBill

/-!
# Joint hypotheses for the dyadic tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bank

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

structure Scene (p q : Layout L N) (ho : 2 ∣ L+3) (n B k : ℕ) (d β : ℝ) : Prop where
  fine : Sleet.Fits p n B
  coarse : Sleet.Fits q n (B^2)
  ht : Sleet.Tempo β N n
  hb : 0 < β
  hd : 0 < d
  shell : d*B^2 ≤ 4
  size : B = 2^k
  pos : 0 < B
  even : Even B
  sound : Sound ho (1/2) (1+d) β (1/B) N

def Meets (L N : ℕ) [NeZero N] (d β t : ℝ) (F : Story L N → ℝ) :=
  Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L) t F

def patch (A : p.Blocks → Prop) (f g : p.Blocks → Bool) :=
  Reef.defect A f g Facet.val

def mask (S : Finset p.Blocks) (g : p.Blocks → Bool) (i : p.Blocks) :=
  if i ∈ S then Facet.val (g i) else 0

theorem val_bounded (x : Bool) : |Facet.val x| ≤ 1 := by cases x <;> norm_num [Facet.val]

omit [NeZero N] in
theorem patch_le (A : p.Blocks → Prop) (f g : p.Blocks → Bool) (i : p.Blocks) :
    |patch (p:=p) A f g i| ≤ 2 := by
  rw [patch,Reef.defect]
  split
  · exact (abs_sub ..).trans ((add_le_add (val_bounded _) (val_bounded _)).trans_eq (by norm_num))
  norm_num

end XY.Square.Bank
