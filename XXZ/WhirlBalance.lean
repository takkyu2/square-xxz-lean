module

public import XXZ.WhirlCurl

/-!
# Discrete Stokes identity with no boundary charge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Whirl

open Finset XY.Square.Tile SwapTail Cut

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}
  {a b d : ℝ}

def work (P : Point → Prop) (j : ℕ) (A : ℕ → ℝ) :=
  ∑ x ∈ range (rim j-1), ∑ y ∈ range (rim j), rightward P j (x+1) y * A y

def tab (n : ℕ) (P : Point → Prop) (f : Point → ℝ) (A : ℕ → ℝ) :=
  (∑ y ∈ range (n+1), ∑ x ∈ range n, Cut.edge P f (A y) (x,y) (x+1,y)) +
    ∑ x ∈ range (n+1), ∑ y ∈ range n, Cut.edge P f 0 (x,y) (x,y+1)

theorem tab_nn (n : ℕ) (P : Point → Prop) (f : Point → ℝ) (A : ℕ → ℝ) :
    0 ≤ tab n P f A :=
  add_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Cut.edge_pos ..)))
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Cut.edge_pos ..)))

theorem balance (h : AllClear P j) (he : rim j = n+1) (A : ℕ → ℝ) (f : Point → ℝ) :
    work P j A ≤ tab n P f A := by
  have hx (y : ℕ) :
      (∑ x ∈ range n, rightward P j (x+1) y*A y) +
        ∑ x ∈ range (n+1), f (x,y)*(rightward P j (x+1) y - rightward P j x y) ≤
        ∑ x ∈ range n, Cut.edge P f (A y) (x,y) (x+1,y) := by
    have hs := lateral h y
    rw [he] at hs
    rw [parts n (fun x => rightward P j x y) (fun x => f (x,y)),hs.1,hs.2,zero_mul,zero_mul,
      add_zero,sub_zero,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← mul_add,← add_sub_assoc]
    exact discount (rightward_le ..) rightward_clear
  have hy (x : ℕ) :
      ∑ y ∈ range (n+1), f (x,y)*(upward P j x (y+1)-upward P j x y) ≤
        ∑ y ∈ range n, Cut.edge P f 0 (x,y) (x,y+1) := by
    have hs := caps h x
    rw [he] at hs
    rw [parts n (upward P j x) (fun y => f (x,y)),hs.1,hs.2,zero_mul,zero_mul,add_zero,sub_zero]
    apply sum_le_sum
    intro y _
    rw [Cut.edge,zero_add]
    exact discount (upward_le ..) upward_clear
  apply le_trans _ (add_le_add (sum_le_sum (s:=range (n+1)) (fun y _ => hx y))
    (sum_le_sum (s:=range (n+1)) (fun x _ => hy x)))
  rw [work,he,Nat.add_sub_cancel,sum_comm,sum_add_distrib,add_assoc,le_add_iff_nonneg_right,
    sum_comm]
  simp only [← sum_add_distrib,← mul_add,incompressible,mul_zero,sum_const_zero,le_refl]

end XY.Square.Whirl
