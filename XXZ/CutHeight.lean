module

public import XXZ.CutCharge

/-!
# A dual potential flat on bad cells and carrying a fixed fraction of the height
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

theorem fan_big (j : ℕ) : 64*(2:ℕ)^j ≤ fan j := by
  have hl : j/2+1 ≤ pace j := binary _
  rw [show 64*2^j=2^(6+j) by rw [pow_add]; rfl,fan]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem quota_large (j : ℕ) : (2^j+1)*len j ≤ 2^(j+1)*quota j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [quota,len,units,show units fan j = len j from rfl]
    have ht : (2^(j+1)+1)*fan j ≤ 2*(fan j-13)*(2^j+1) := by
      have := fan_big j
      have := binary j
      rw [pow_succ]
      set b := fan j
      have he : b = b-13 + 13 := by omega
      conv_lhs => rw [he]
      linarith only [show 2*13*(2^j+1) ≤ b-13+13 by omega]
    calc
      _ = (2^(j+1)+1)*fan j*len j := by ring
      _ ≤ 2*(fan j-13)*(2^j+1)*len j := Nat.mul_le_mul_right _ ht
      _ ≤ 2*(fan j-13)*(2^(j+1)*quota j) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ _ (j+1)]; ring

theorem quota_half (j : ℕ) : len j ≤ 2*quota j := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  have := quota_large j
  rw [pow_succ,add_mul,one_mul,mul_assoc] at this
  omega

def OpenCut (P : Point → Prop) (j : ℕ) :=
  ∀ a ≤ len j, Clear P j (a,0)

def attained (P : Point → Prop) (j : ℕ) (x : Point) (a : ℕ) :=
  a = quota j ∨ ∃ i ≤ len j, Travel P (i,0) x a

theorem exists_height (P : Point → Prop) (j : ℕ) (x : Point) :
    ∃ a, attained P j x a := ⟨_,Or.inl rfl⟩

def altitude (P : Point → Prop) (j : ℕ) (x : Point) := Nat.find (exists_height P j x)

theorem altitude_step (P : Point → Prop) (j : ℕ) (h : radius x y ≤ 1) :
    altitude P j y ≤ altitude P j x + toll P x := by
  have hc : altitude P j y ≤ quota j := Nat.find_min' (exists_height ..) (Or.inl rfl)
  have hh : attained P j x (altitude P j x) := Nat.find_spec (exists_height ..)
  rcases hh with he|⟨i,hi,ht⟩
  · omega
  apply Nat.find_min' (exists_height ..)
  exact Or.inr ⟨i,hi,ht.add (by simpa using (Travel.move (P:=P) h (.rest y)))⟩

theorem top (h : OpenCut P j) (n : ℕ) : altitude P j (n,len j) = quota j := by
  apply le_antisymm (Nat.find_min' (exists_height ..) (Or.inl rfl))
  rcases Nat.find_spec (exists_height P j (n,len j)) with he|⟨i,hi,ht⟩
  · exact he.ge
  exact (h i hi).cost ht (by unfold radius; simp)

theorem bottom (P : Point → Prop) (j : ℕ) (ha : n ≤ len j) : altitude P j (n,0) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (exists_height ..) (Or.inr ⟨n,ha,.rest _⟩))

end XY.Square.Cut
