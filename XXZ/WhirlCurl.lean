module

public import XXZ.WhirlHeight

/-!
# A divergence-free flow vanishing normally on all four sides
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

def curl (P : Point → Prop) (j : ℕ) (x y : Point) : ℝ :=
  lift P j y - lift P j x

theorem curl_le (P : Point → Prop) (j : ℕ) (h : radius x y ≤ 1) :
    |curl P j x y| ≤ 1 := by
  have hv : radius y x ≤ 1 := by rwa [Cut.flip]
  have hx := (depth_step P j h).trans (Nat.add_le_add_left (max_toll P x) _)
  have hy := (depth_step P j hv).trans (Nat.add_le_add_left (max_toll P y) _)
  rw [curl,lift,lift,sub_sub_sub_cancel_left,abs_sub_comm,abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast hx),sub_le_iff_le_add'.mpr (by exact_mod_cast hy)⟩

theorem clear (h : radius x y ≤ 1) (hf : curl P j x y ≠ 0)
    (hx : radius x i ≤ 1) (hy : radius y i ≤ 1) : P i := by
  by_contra hn
  have h₁ : toll P x = 0 := by
    exact ite_eq_right (fun hi => hn (hi i (Cut.inside.mpr hx)))
  have h₂ : toll P y = 0 := by
    exact ite_eq_right (fun hi => hn (hi i (Cut.inside.mpr hy)))
  have hu := depth_step P j h
  have hv := depth_step P j (show radius y x ≤ 1 by rwa [Cut.flip])
  rw [h₁] at hu
  rw [h₂] at hv
  apply hf
  rw [curl,lift,lift,show depth P j y = depth P j x by omega,sub_self]

def rightward (P : Point → Prop) (j x y : ℕ) := curl P j (x,y) (x,y+1)
def upward (P : Point → Prop) (j x y : ℕ) := curl P j (x+1,y) (x,y)

theorem rightward_le (P : Point → Prop) (j x y : ℕ) : |rightward P j x y| ≤ 1 :=
  curl_le _ _ (by rw [radius_le]; dsimp; omega)

theorem upward_le (P : Point → Prop) (j x y : ℕ) : |upward P j x y| ≤ 1 :=
  curl_le _ _ (by rw [radius_le]; dsimp; omega)

theorem rightward_clear (h : rightward P j (n+1) m ≠ 0) : P (n,m) ∧ P (n+1,m) := by
  constructor <;> apply clear _ h <;> rw [radius_le] <;> dsimp <;> omega

theorem upward_clear (h : upward P j n (m+1) ≠ 0) : P (n,m) ∧ P (n,m+1) := by
  constructor <;> apply clear _ h <;> rw [radius_le] <;> dsimp <;> omega

theorem rightward_edge (h : rightward P j n m ≠ 0) : P (n,m) :=
  clear (by rw [radius_le]; dsimp; omega) h (by simp) (by rw [radius_le]; dsimp; omega)

theorem incompressible (P : Point → Prop) (j x y : ℕ) :
    rightward P j (x+1) y - rightward P j x y + (upward P j x (y+1) - upward P j x y) = 0 := by
  simp only [rightward,upward,curl]
  ring


theorem lateral (hp : AllClear P j) (n : ℕ) :
    rightward P j 0 n = 0 ∧ rightward P j (rim j) n = 0 := by
  unfold rightward curl
  constructor <;> rw [outside hp (by simp),outside hp (by simp),sub_self]

theorem caps (hp : AllClear P j) (n : ℕ) :
    upward P j n 0 = 0 ∧ upward P j n (rim j) = 0 := by
  unfold upward curl
  constructor <;> rw [outside hp (by simp),outside hp (by simp),sub_self]

end XY.Square.Whirl
