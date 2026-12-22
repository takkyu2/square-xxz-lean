module

public import XXZ.Bridges

/-!
# The stripe trial vector and its exact defect count
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Blocks Finset
open scoped Fin.CommRing
variable {m : ℕ}

def coeff (u : Bridge m → ℝ) (σ : Config (Panel m)) : ℝ :=
  if h : σ ∈ Set.range drawing then u h.choose else 0

def wave (u : Bridge m → ℝ) : Wave (Panel m) := fun σ => coeff u σ

theorem coeff_at (u : Bridge m → ℝ) (p : Bridge m) : coeff u (drawing p) = u p := by
  have he : drawing p ∈ Set.range drawing := ⟨p,rfl⟩
  rw [coeff,dite_eq_left he,drawing_injective he.choose_spec]

theorem coeff_sum (u : Bridge m → ℝ) (f : Config (Panel m) → ℝ → ℝ)
    (h : ∀ σ, f σ 0 = 0) : ∑ σ, f σ (coeff u σ) = ∑ p, f (drawing p) (u p) := by
  rw [← sum_subset (s₁ := univ.image drawing) (subset_univ _) (by
    intro σ _ hσ
    have he : σ ∉ Set.range drawing := by simpa [Set.mem_range] using hσ
    rw [coeff,dite_eq_right he,h]), sum_image drawing_injective.injOn]
  simp_rw [coeff_at]

theorem wave_mass (u : Bridge m → ℝ) : mass (wave u) = ∑ p, u p ^ 2 := by
  simp only [mass,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact coeff_sum u (fun _ r => r^2) (by simp)

theorem wave_positive {u : Bridge m → ℝ} (hu : ∀ p, 0 ≤ u p) : positive (wave u) := by
  intro σ
  refine ⟨coeff u σ,?_,rfl⟩
  unfold coeff
  split
  · apply hu
  exact le_rfl

theorem wave_number (u : Bridge m → ℝ) (x : Panel m) :
    pair (pureMoments (wave u)) x x =
      ∑ p, (if drawing p x then 1 else 0 : ℝ)*u p^2 := by
  rw [number_pair]
  simp only [wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,ite_mul,one_mul,zero_mul]
  exact coeff_sum u (fun σ a => if σ x then a^2 else 0) (by simp)

theorem wave_empty (u : Bridge m → ℝ) {x : Panel m} (h : ∀ p : Bridge m, drawing p x = false) :
    pureMoments (wave u) [(x,true),(x,false)] = 0 := by
  rw [pureMoments,hop_word,ev]
  refine sum_eq_zero fun σ _ => ?_
  rw [number_action]
  by_cases he : σ ∈ Set.range drawing
  · obtain ⟨p,rfl⟩ := he
    simp [h p]
  simp [wave,coeff,he]

theorem wave_forbidden (u : Bridge m → ℝ) {x y : Panel m}
    (h : ∀ p : Bridge m, drawing p x = true → drawing p y = false) :
    joint (pureMoments (wave u)) x y = 0 := by
  rw [joint_number]
  refine sum_eq_zero fun σ _ => ?_
  by_cases he : σ ∈ Set.range drawing
  · obtain ⟨p,rfl⟩ := he
    by_cases hx : drawing p x = true
    · simp [hx,h p hx]
    simp [hx]
  simp [wave,coeff,he]

theorem row_mass (s : ℕ) (hs : s+2 < W m) :
    2 * ∑ x : Fin (W m), (if bit s x.val then 1 else 0 : ℝ) = (W m:ℝ)-1 := by
  let f (x : Fin (W m)) : ℝ := if bit s x.val then 1 else 0
  let a : Fin (W m) := ⟨s,by omega⟩
  have he (x : Fin (W m)) : f x + f (x+1) = 1 - if x=a then 1 else 0 := by
    have hw : 1 < W m := by unfold W; omega
    have hv : (x+1).val = if x.val+1 < W m then x.val+1 else 0 := by
      rw [Fin.val_add,show (1:Fin (W m)).val = 1 from rfl]
      split
      · exact Nat.mod_eq_of_lt ‹_›
      rename_i h
      rw [show x.val+1 = W m by omega,Nat.mod_self]
    unfold f
    simp only [hv,Fin.ext_iff]
    dsimp only [a,bit]
    simp only [decide_eq_true_eq]
    unfold W at *
    split_ifs <;> norm_num <;> omega
  have hv := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  have hh : (∑ x : Fin (W m), f (x+1)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight 1) f
  rw [sum_add_distrib,hh,← two_mul,sum_sub_distrib] at hv
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_ite_eq',
    mem_univ,ite_true] using hv

theorem drawing_mass (p : Bridge m) :
    2 * (∑ x : Panel m, (if drawing p x then 1 else 0 : ℝ)) = H m * ((W m:ℝ)-1) := by
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply Eq.trans (b := ∑ _y : Fin (H m), ((W m:ℝ)-1))
  · exact sum_congr rfl fun y _ => row_mass (m := m) (height p.val y.val) (height_bound p.val y.val)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

variable [NeZero m]

theorem defect_count {u : Bridge m → ℝ} (hu : mass (wave u) = 1) :
    defect (avg (wave u)) * (Fintype.card (Panel m):ℝ) = m := by
  have he : 2 * (∑ x : Panel m, pair (pureMoments (wave u)) x x) = H m * ((W m:ℝ)-1) := by
    simp only [wave_number]
    rw [sum_comm,mul_sum]
    simp_rw [← sum_mul,← mul_assoc,drawing_mass]
    rw [← mul_sum,← wave_mass,hu,mul_one]
  rw [defect,avg_rho,sub_mul,div_mul_cancel₀ _ (by positivity)]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  unfold H at *
  push_cast at *
  linarith

end XY.Square.Stripe
