module

public import XXZ.RillStrip
public import XXZ.RillRigidity

/-!
# The overlap is a Lipschitz potential with exact linear shear near the origin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

theorem share_step (H : ℕ) (z : Coord L) :
    |share H (z+1)-share H z| ≤ 1 := by
  have he : share H (z+1)-share H z = mark H ((H:Coord L)+z)-mark H z := by
    rw [share,share,← sum_sub_distrib]
    have hh := sum_range_sub (fun i => mark H (((i:ℕ):Coord L)+z)) H
    simp only [Nat.cast_add_one,Nat.cast_zero,zero_add,add_right_comm (_:Coord L) 1 z,add_assoc] at hh
    exact hh
  rw [he,mark,mark]
  split <;> split <;> norm_num

theorem gentle (hL : H ≤ L) : mild (overlap (strip L H)) (H:ℝ)⁻¹ := by
  rintro ⟨x,u⟩
  rw [overlap_eq hL,overlap_eq hL,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H)]
  suffices hs : |share H (tip (x,u)).2 - share H x.2| ≤ 1 by
    simpa only [one_div] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) H)
  cases u
  · simp [tip,step,project]
  simpa [tip,step,project] using share_step H x.2

theorem share_eq (hL : 2*H ≤ L) (hj : j ≤ H) :
    share H (j:Coord L) = (H:ℝ)-j := by
  have he (i : ℕ) (hi : i ∈ range H) :
      mark H ((i:Coord L)+(j:Coord L)) = if i ∈ range (H-j) then (1:ℝ) else 0 := by
    have hv := mem_range.mp hi
    rw [mark,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]
    exact if_congr (by rw [mem_range]; omega) rfl rfl
  have hg : (range H).filter (fun i => i ∈ range (H-j)) = range (H-j) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [share,sum_congr rfl he,← sum_filter,hg,sum_const,nsmul_eq_mul,mul_one,card_range,
    Nat.cast_sub hj]

theorem shear (hn : 0 < n) (hL : 2*heightN n k ≤ L) :
    Profile (overlap (strip L (heightN n k))) n k := by
  refine ⟨gentle (by omega),?_⟩
  intro x j hj he
  have hl := Whirl.len_pos k
  have hv : n*j ≤ heightN n k := by
    rw [heightN,mul_comm 8,mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold Whirl.rim at hj; omega)
  rw [overlap_eq (by omega),he,share_eq hL hv,heightN,Whirl.shape]
  push_cast
  field_simp

end XY.Square.Rill
