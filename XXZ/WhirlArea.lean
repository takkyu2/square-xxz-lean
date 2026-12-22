module

public import XXZ.WhirlBalance

/-!
# An area lower bound for the work of a linear shear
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

theorem len_pos (j : ℕ) : 0 < len j := by rw [len,heights]; positivity

theorem rim_eq (j : ℕ) : rim j = rim j-1+1 := by
  have := len_pos j
  unfold rim; omega

def kernel (j : ℕ) := Ico (len j-1) (2*len j-1)

theorem kernel_size (j : ℕ) : (kernel j).card = len j := by
  have := len_pos j
  rw [kernel,Nat.card_Ico]; omega

theorem kernel_shift (hi : n ∈ kernel j) : n+1 ∈ hub j := by
  have := len_pos j
  rw [kernel,mem_Ico] at hi
  rw [hub,mem_Ico]; omega

theorem kernel_in (he : rim j = n+1) : kernel j ⊆ range n := by
  intro i hi
  rw [kernel,mem_Ico] at hi
  unfold rim at he
  rw [mem_range]; omega

def shape (j : ℕ) (b : ℝ) (y : ℕ) := b*(1-y/(8*(len j:ℝ)))

theorem work_shape (h : AllClear P j) (he : rim j = n+1) (b : ℝ) :
    work P j (shape j b) =
      (∑ x ∈ range n, ∑ y ∈ range n, lift P j (x+1,y+1)) * (b/(8*len j)) := by
  rw [work,he,Nat.add_sub_cancel,sum_mul]
  apply sum_congr rfl
  intro x _
  have h₁ : lift P j (x+1,n+1) = 0 := outside h (by simp [he])
  have h₂ : lift P j (x+1,0) = 0 := outside h (by simp)
  simp only [rightward,curl,mul_comm (_ - _) (shape j b _)]
  rw [parts n (fun y => lift P j (x+1,y)) (shape j b),h₁,h₂,zero_mul,zero_mul,
    add_zero,sub_zero,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [shape,shape,Nat.cast_add_one]
  ring

theorem work_ge (h : AllClear P j) (he : rim j = n+1) (hb : 1 ≤ b) (f : Point → ℝ) :
    (len j:ℝ)^2 ≤ 16*tab n P f (shape j b) := by
  have hl : 0 < (len j:ℝ) := by exact_mod_cast len_pos j
  have hh : (len j:ℝ) ≤ 2*quota j := by exact_mod_cast quota_half j
  have hu : (len j:ℝ)^2*quota j ≤ ∑ x ∈ range n, ∑ y ∈ range n, lift P j (x+1,y+1) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (kernel_in he)
      (fun _ _ _ => sum_nonneg fun _ _ => lift_nn ..))
    rw [sq,mul_assoc]
    have hk : ∀ x ∈ kernel j, (len j:ℝ)*quota j ≤ ∑ y ∈ range n, lift P j (x+1,y+1) := by
      intro x hx
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (kernel_in he) (fun _ _ _ => lift_nn ..))
      rw [sum_congr rfl (fun _ hy => centre P
        (mem_product.mpr ⟨kernel_shift hx,kernel_shift hy⟩)),sum_const,nsmul_eq_mul,kernel_size]
    exact le_trans (by rw [sum_const,nsmul_eq_mul,kernel_size]) (sum_le_sum hk)
  apply le_trans _ (mul_le_mul_of_nonneg_left (balance h he _ f) (by norm_num : (0:ℝ) ≤ 16))
  rw [work_shape h he,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ha := mul_le_mul_of_nonneg_right hh (sq_nonneg (len j:ℝ))
  have hx := hu.trans (le_mul_of_one_le_right (hu.trans' (by positivity)) hb)
  linarith only [ha,hx]

end XY.Square.Whirl
