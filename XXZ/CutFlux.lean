module

public import XXZ.CutHeight

/-!
# A divergence-free current whose flux across each column is the crossing quota
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

def flux (P : Point → Prop) (j : ℕ) (x y : Point) : ℝ :=
  altitude P j y - (altitude P j x : ℝ)

theorem flux_le (P : Point → Prop) (j : ℕ) (h : radius x y ≤ 1) :
    |flux P j x y| ≤ 1 := by
  have hv : radius y x ≤ 1 := by rwa [flip]
  have hx := (altitude_step P j h).trans (Nat.add_le_add_left (max_toll P x) _)
  have hy := (altitude_step P j hv).trans (Nat.add_le_add_left (max_toll P y) _)
  rw [flux,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast hx),sub_le_iff_le_add'.mpr (by exact_mod_cast hy)⟩

theorem good (h : radius x y ≤ 1) (hf : flux P j x y ≠ 0)
    (hx : radius x i ≤ 1) (hy : radius y i ≤ 1) : P i := by
  by_contra hn
  have h₁ : toll P x = 0 := by
    exact ite_eq_right (fun hi => hn (hi i (inside.mpr hx)))
  have h₂ : toll P y = 0 := by
    exact ite_eq_right (fun hi => hn (hi i (inside.mpr hy)))
  have hu := altitude_step P j h
  have hv := altitude_step P j (show radius y x ≤ 1 by rwa [flip])
  rw [h₁] at hu
  rw [h₂] at hv
  exact hf (sub_eq_zero.mpr (by exact_mod_cast (show altitude P j y = altitude P j x by omega)))

def east (P : Point → Prop) (j x y : ℕ) := flux P j (x,y) (x,y+1)
def north (P : Point → Prop) (j x y : ℕ) := flux P j (x+1,y) (x,y)

theorem east_le (P : Point → Prop) (j x y : ℕ) : |east P j x y| ≤ 1 :=
  flux_le _ _ (by rw [radius_le]; dsimp; omega)

theorem north_le (P : Point → Prop) (j x y : ℕ) : |north P j x y| ≤ 1 :=
  flux_le _ _ (by rw [radius_le]; dsimp; omega)

theorem east_good (h : east P j (n+1) m ≠ 0) : P (n,m) ∧ P (n+1,m) := by
  constructor <;> apply good _ h <;> rw [radius_le] <;> dsimp <;> omega

theorem north_good (h : north P j n (m+1) ≠ 0) : P (n,m) ∧ P (n,m+1) := by
  constructor <;> apply good _ h <;> rw [radius_le] <;> dsimp <;> omega

theorem east_edge (h : east P j n m ≠ 0) : P (n,m) :=
  good (by rw [radius_le]; dsimp; omega) h (by simp) (by rw [radius_le]; dsimp; omega)

theorem divergence (P : Point → Prop) (j x y : ℕ) :
    east P j (x+1) y - east P j x y + (north P j x (y+1) - north P j x y) = 0 := by
  simp only [east,north,flux]
  ring

theorem column (h : OpenCut P j) (hx : n ≤ len j) :
    ∑ y ∈ range (len j), east P j n y = (quota j:ℝ) := by
  unfold east flux
  rw [sum_range_sub (fun y => (altitude P j (n,y):ℝ)),top h,bottom P j hx,Nat.cast_zero,sub_zero]

theorem sides (h : OpenCut P j) (hx : n < len j) :
    north P j n 0 = 0 ∧ north P j n (len j) = 0 := by
  simp only [north,flux,bottom P j hx.le,bottom P j hx,top h,sub_self,and_self]

end XY.Square.Cut
