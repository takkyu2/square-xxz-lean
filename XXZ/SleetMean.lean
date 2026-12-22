module

public import XXZ.SleetTile

/-!
# Uniform means in product coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

theorem take_product (f : I × J → ℝ) :
    uniform f = uniform (fun i => uniform (fun j => f (i,j))) := by
  simp only [uniform,Fintype.sum_prod_type,← Finset.sum_div,Fintype.card_prod,Nat.cast_mul]
  rw [div_right_comm,← div_mul_eq_div_div]

theorem via (e : I × J ≃ X) (f : X → ℝ) :
    uniform f = uniform (fun i => uniform (fun j => f (e (i,j)))) := by
  refine Eq.trans ?_ (take_product (f ∘ e))
  simp only [uniform,Function.comp_apply,Equiv.sum_comp,Fintype.card_congr e]

theorem uniform_abs (f : I → ℝ) : |uniform f| ≤ uniform (fun i => |f i|) := by
  rw [uniform,abs_div,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem sq_dist {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^2-y^2| ≤ 2*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le x y]) (abs_nonneg _)

theorem norm_one [Nonempty I] {f : I → ℝ} (h : ∀ i, |f i| ≤ 1) : |uniform f| ≤ 1 :=
  (uniform_abs f).trans ((uniform_le (g:=fun _ => 1) h).trans_eq (uniform_const _))

end XY.Square.Sleet
