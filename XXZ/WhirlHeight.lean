module

public import XXZ.WhirlChance

/-!
# Compactly supported Lipschitz potentials with a flat central plateau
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

def available (P : Point → Prop) (j : ℕ) (x : Point) (a : ℕ) :=
  a = quota j ∨ ∃ i ∈ hub j ×ˢ hub j, Travel P i x a

theorem attain (P : Point → Prop) (j : ℕ) (x : Point) :
    ∃ a, available P j x a := ⟨_,Or.inl rfl⟩

def depth (P : Point → Prop) (j : ℕ) (x : Point) := Nat.find (attain P j x)

theorem depth_step (P : Point → Prop) (j : ℕ) (h : radius x y ≤ 1) :
    depth P j y ≤ depth P j x + toll P x := by
  have hc : depth P j y ≤ quota j := Nat.find_min' (attain ..) (Or.inl rfl)
  have hh : available P j x (depth P j x) := Nat.find_spec (attain ..)
  rcases hh with he|⟨i,hi,ht⟩
  · omega
  apply Nat.find_min' (attain ..)
  exact Or.inr ⟨i,hi,ht.add (by simpa using (Travel.move (P:=P) h (.rest y)))⟩


theorem depth_le (P : Point → Prop) (j : ℕ) (x : Point) : depth P j x ≤ quota j :=
  Nat.find_min' (attain ..) (Or.inl rfl)

def lift (P : Point → Prop) (j : ℕ) (x : Point) := (quota j:ℝ) - depth P j x

theorem lift_nn (P : Point → Prop) (j : ℕ) (x : Point) : 0 ≤ lift P j x :=
  sub_nonneg.mpr (Nat.cast_le.mpr (depth_le ..))

theorem centre (P : Point → Prop) (hi : i ∈ hub j ×ˢ hub j) : lift P j i = quota j := by
  have hh : depth P j i = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (attain ..) (Or.inr ⟨i,hi,.rest _⟩))
  rw [lift,hh,Nat.cast_zero,sub_zero]

def rim (j : ℕ) := 3*len j

theorem outside (hp : AllClear P j)
    (hi : i.1 = 0 ∨ rim j ≤ i.1 ∨ i.2 = 0 ∨ rim j ≤ i.2) : lift P j i = 0 := by
  rw [lift,sub_eq_zero,Nat.cast_inj]
  apply le_antisymm _ (depth_le ..)
  rcases Nat.find_spec (attain P j i) with ha | ⟨y,hy,ht⟩
  · exact ha.ge
  apply (hp y hy).cost ht
  simp only [mem_product,hub,mem_Ico] at hy
  unfold rim at hi
  unfold radius; omega

end XY.Square.Whirl
