module

public import XXZ.TideExit

/-!
# A strand that never reaches a face has zero signed duration
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem first {n B l : ℕ} (h : hits n B (drift ho u z l)) :
    ∃ i ≤ l, Run n B ho u z i := by
  have he : ∃ i, hits n B (drift ho u z i) := ⟨l,h⟩
  exact ⟨Nat.find he,Nat.find_min' he h,Nat.find_spec he,fun _ => Nat.find_min he⟩

theorem revisit (ho : 2 ∣ L+3) (u : Story L N) (z : Mark L N) :
    ∃ l, 0 < l ∧ visit ho u z l = z := by
  exact ⟨orderOf (Coil.forward ho u),orderOf_pos _,by rw [visit,pow_orderOf_eq_one];rfl⟩

theorem closed (h : Wide L N n B) {l : ℕ} (he : visit ho u z l = z)
    (hh : ¬hits n B (drift ho u z l)) (δ : ℝ) :
    value ho u z l (fun y => dur ho y δ) = 0 := by
  have hx := congrArg Prod.fst ((shifted ho u z l).trans he)
  have hd : |drift ho u z l none| < normBound n B none :=
    lt_of_not_ge (fun h => hh ⟨none,h⟩)
  have hb : normBound n B none ≤ N := by
    rw [normBound,rate]
    exact_mod_cast (show n*B ≤ N by have := h.1; omega)
  have hz : drift ho u z l none = 0 := slide_fixed (x:=z.1) hx (hd.trans_le hb)
  have hv := clock ho u z l δ
  rw [he,hz,Int.cast_zero,mul_zero,zero_add,sub_self] at hv
  linarith

end XY.Square.Tide
