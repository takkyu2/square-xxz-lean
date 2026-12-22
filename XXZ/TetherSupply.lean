module

public import XXZ.TetherCommutator

/-!
# Transferring word bounds to the Perron ratio tail
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}

def supply (t a : ℝ) (C : ℕ → ℝ) (n : ℕ) :=
  let d := 6*(8*a+1)
  (3^n*d*C (2*n+6) + expense d n * 3 * C (2*n+6)) / t

theorem control_of_budget (ht : 0 < t) (ht' : t ≤ z.1) (ha : Near.magnitude z.1 z.2.1 z.2.2 ≤ a)
    (hf : Size F 1 1) (hr : Rays (base z L + F) x l r) (hc : ∀ n, Budget l r n (C n)) :
    Control l r (supply t a C) := by
  have hz := ht.le.trans ht'
  have hd : 0 ≤ 6*(8*a+1) := by
    have := (Near.positive ..).le.trans ha
    positivity
  refine ⟨hr.left,hr.right,?_⟩
  intro n q hq e b hb
  obtain ⟨D,hD,he⟩ := (step_bound ha hf e).upper
  obtain ⟨E,hE,hq'⟩ := (route_bound hd (step_bound ha hf) hq).upper
  have h₁ := hr.tail (field_metzler hz hf.nn) hz (field_bond hz hf.nn e)
    (flip_exchange e) hb.le (perm_nn q) hD.nn he hE.nn hq'
  have h₂ := (hq.size.mul hD).bound hr.left.nn hr.right.nn (hc _)
  have h₃ := (hE.mul (size_step e)).bound hr.left.nn hr.right.nn (hc _)
  rw [show 2*n+4+2=2*n+6 by omega] at h₃
  unfold supply
  rw [le_div_iff₀ ht,mul_comm _ t,← mul_assoc]
  refine le_trans ?_ (h₁.trans (add_le_add h₂ h₃))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hb.le))
    (pos_products (row_nn (perm_nn _) hr.left.nn) (excess_nn _ _ _))

theorem budget_flip (h : Budget l r n a) : Budget r l n a := by
  have hh (d : Word (Site L)) : ∃ e : Word (Site L),
      e.length = d.length ∧ (word d)ᵀ = word e := by
    induction d with
    | nil => exact ⟨[],rfl,by simp [word]⟩
    | cons i d ih =>
      obtain ⟨e,he,ht⟩ := ih
      refine ⟨e++[(i.1,!i.2)],by simp [he],?_⟩
      rw [word_cat,show word (i::d)=atom i.1 i.2 * word d by simp [word],transpose_mul,
        atom_transpose,ht]
      simp [word]
  intro d hd
  obtain ⟨e,he,ht⟩ := hh d
  have hh' := h e (he.trans_le hd)
  rw [← ht,avg,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec] at hh'
  exact hh'

theorem flip_rays (hr : Rays (base z L + F) x l r) : Rays (base z L + Fᵀ) x r l := by
  have he : (base z L + F)ᵀ = base z L + Fᵀ := by rw [transpose_add,(base_symm z L).eq]
  rw [← he]
  exact ⟨hr.right,hr.left,(dotProduct_comm ..).trans hr.unit,
    (mulVec_transpose ..).trans hr.row,(vecMul_transpose ..).trans hr.col⟩

theorem Size.flip (h : Size A n a) : Size Aᵀ n a := by
  refine ⟨h.cost,fun i j => h.nn j i,?_⟩
  intro l r b hl hr hh
  rw [avg,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec]
  exact h.bound hr hl (budget_flip hh)

end XY.Square.Tether
