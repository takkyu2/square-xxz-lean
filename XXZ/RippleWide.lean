module

public import XXZ.RippleMoment

/-!
# Every fixed displacement sees unit overlap in the wide strip limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ripple

open Finset Matrix Expansion Rill Jet
open scoped ComplexOrder

variable {L H n m k : ℕ} {t K μ h E ν D : ℝ}
  {ψ : Wave (Site L)} {G : Finset (Site L)} {x y : Site L}
  {c d : Weights} {r s : Cell → ℂ} {f g : State} {w : Word Cell}

theorem share_diff (L H : ℕ) (j : ℤ) :
    |share H (j:Coord L) - share H (0:Coord L)| ≤ j.natAbs := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast]
    rw [Int.cast_natCast,Int.natAbs_natCast] at ih
    have he : ((n:ℤ)+1).natAbs = n+1 := by omega
    rw [he,Nat.cast_add_one]
    exact (abs_sub_le _ (share H (n:Coord L)) _).trans
      (by linarith only [ih,share_step H (n:Coord L)])
  | pred n ih =>
    have hs := share_step H (((-(n:ℤ)-1:ℤ):Coord L))
    rw [Int.cast_sub,Int.cast_one,sub_add_cancel,abs_sub_comm] at hs
    rw [Int.cast_sub,Int.cast_one]
    have he : (-(n:ℤ)-1).natAbs = (-(n:ℤ)).natAbs+1 := by omega
    rw [he,Nat.cast_add_one]
    exact (abs_sub_le _ (share H (↑(-(n:ℤ)):Coord L)) _).trans (by linarith only [ih,hs])

theorem error (hH : 0 < H) (hL : 2*H ≤ L) (x : Cell) :
    ‖profile (strip L H) x-1‖ ≤ (x.2.natAbs:ℝ)/H := by
  have he : share H (0:Coord L) = (H:ℝ) := by simpa using share_eq hL (Nat.zero_le H)
  have hf : (0:ℝ) < H := by exact_mod_cast hH
  have hh := share_diff L H x.2
  rw [he] at hh
  rw [profile,overlap_eq (by omega),← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,div_sub_one hf.ne',abs_div,abs_of_pos hf]
  exact div_le_div_of_nonneg_right hh hf.le

theorem wide {ω H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (hL : ∀ᶠ i in atTop, 2*H i ≤ ω i) :
    Tendsto (fun i => profile (strip (ω i) (H i))) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun i => (x.2.natAbs:ℝ) / (H i:ℝ))
  · filter_upwards [hL,hH.eventually (eventually_gt_atTop 0)] with i hl hh
    exact error hh hl x
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hH)

end XY.Square.Ripple
