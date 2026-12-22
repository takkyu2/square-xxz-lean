module

public import XXZ.CapeForward

/-!
# Vanishing flux on a constant region without temporal winding
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : Brook.Loop u} {F G : Mark L N → ℝ}

theorem same_flux (ho : 2 ∣ L+3) (δ : ℝ)
    (hf : ∀ z, loopAt u z = l → F z = G z) :
    Brook.flux ho u δ l F = Brook.flux ho u δ l G :=
  sum_congr rfl fun z hz => congrArg _ (hf z (mem_filter.mp hz).2)

theorem flux_sub (ho : 2 ∣ L+3) (δ : ℝ) (l : Brook.Loop u) (F G : Mark L N → ℝ) :
    Brook.flux ho u δ l (fun z => F z - G z) =
      Brook.flux ho u δ l F - Brook.flux ho u δ l G := by
  simp only [Brook.flux,mul_sub,sum_sub_distrib]

theorem constant_zero (hw : winding ho (Region.turns u) l 0 = 0)
    (hf : ∀ z, loopAt u z = l → F z = c) (δ : ℝ) :
    Brook.flux ho u δ l F = 0 := by
  rw [same_flux (G:=fun _ => c) ho δ hf,Brook.flux,Brook.orbit,sum_filter,Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  have hv : winding ho (Region.turns u) l i = 0 := (winding_fixed ho _ l i).trans hw
  have he : (↑(winding ho (Region.turns u) l i):ℝ) = 0 := by rw [hv,Int.cast_zero]
  refine Eq.trans ?_ (show δ*(↑(winding ho (Region.turns u) l i):ℝ)*c=0 by rw [he,mul_zero,zero_mul])
  simp only [winding,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,Finset.mul_sum,Finset.sum_mul,
    mul_ite,ite_mul,mul_zero,zero_mul]
  rfl

end XY.Square.Cape
