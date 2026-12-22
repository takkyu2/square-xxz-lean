module

public import XXZ.TetherTrial
public import XXZ.TetherSupply

/-!
# Total energy and exchange losses for the geometric mean state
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

def state (l r : SwapTail.Test (Site L)) := Perron.lift (root l r)

theorem root_bound (ht : 0 < z.1) (hf : Size F 1 s) (hr : Rays (base z L + F) x l r) :
    x ≤ avg (root l r) (root l r) (base z L) + s := by
  refine (hr.upper (field_metzler ht.le hf.nn)).trans ?_
  rw [avg_add]
  have hu := (root_full hr.left hr.right).nn
  exact add_le_add le_rfl ((hf.bound hu hu (budget_unit hr.root_unit _)).trans_eq (mul_one _))

theorem trial (ht : 0 < z.1) (hf : Size F 1 s) (hr : Rays (base z L + F) x l r) :
    mass (state l r) = 1 ∧ energy z.1 z.2.1 z.2.2 L (state l r) +
      boxPressure z.1 z.2.1 z.2.2 L * volume L ≤ s := by
  refine ⟨(mass_lift _).trans hr.root_unit,?_⟩
  have h := (eigen_nonneg ht hf.nn hr).trans (root_bound ht hf hr)
  rw [base_value hr.root_unit] at h
  unfold state
  linarith only [h]

theorem excess_bound (ht : 0 < z.1) (hf : Size F 1 s) (hr : Rays (base z L + F) x l r)
    (e : Edge L) : z.1 * ∑ i, gap l r i (stepAt e i) ≤ 2*s := by
  refine (Perron.loss hr.left hr.right (base_symm z L) (base_metzler ht.le L) (base_bond ht.le e)).trans ?_
  have he := hr.value
  rw [avg_add] at he
  have hn : 0 ≤ avg l r F := pos_products hr.left.nn (col_nn hf.nn hr.right.nn)
  linarith only [he,hn,root_bound ht hf hr]

theorem defect_sq (ht : 0 < t) (ht' : t ≤ z.1) (hf : Size F 1 s) (hr : Rays (base z L + F) x l r)
    (hc : Budget l r 2 b) (e : Edge L) : t * Perron.charge l r (stepAt e) ^ 2 ≤ 24 * b * s := by
  have hb := (size_step e).bound hr.left.nn hr.right.nn hc
  have hn : 0 ≤ b := hc.pos hr.left.nn hr.right.nn
  have hz := ht.trans_le ht'
  have hv := (charge_sq hr.left hr.right (stepAt e)).trans
    (mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => gap_nn hr.left hr.right _ _)))
  refine (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hv hz.le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (excess_bound hz hf hr e) hn]

end XY.Square.Tether
