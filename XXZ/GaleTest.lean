module

public import XXZ.GalePair

/-!
# Choosing a band count which makes failed local tests rare
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

def threshold (K a : ℝ) (B : ℕ) := 729*(2*a+4) + 64*K*B^2 + Real.log B

variable {g d : ℕ} [NeZero B] [NeZero g]

theorem clear_rare (hw : law t K δ L N Z) (ht : 0 < t) (hk : 2*t < K)
    (hd : 0 < δ) (ha : 0 ≤ a) (hp : Sleet.Fits p n B) (h : p.t.width=g*B*d)
    (hu : (g:ℝ)*d*δ ≤ 2) (he : threshold K a B ≤ Real.log g) :
    Rare (Crown.weight t K δ) Z a (fun i u => ¬clear h i u) := by
  have hg : 1 ≤ (g:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne g)
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne B)
  have hs := Real.log_nonneg hg
  have hy (j : p.Blocks) (w k : Fin (g*B)) :
      2*(Real.exp (Real.log g)-1)*intensity t K δ (watch p j (twins h j w k)) ≤ 64*K*B^2 := by
    apply short_price hp ht hk hd j _ hg
    have hj : ((twins h j w k).card:ℝ) ≤ 2*d := by exact_mod_cast twins_size h j w k
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity :
      (0:ℝ) ≤ g)) hd.le]
  unfold threshold at he
  have hh : 0 ≤ 2*a+4 := by linarith
  have hx := alarms hw ht hk hd hs hh (ends h) (fun j _ => twins_inside h j _ _)
    (fun j _ => hy j _ _) (y:=1) (by simp;linarith [Real.log_nonneg hb])
  have hz := alarms hw ht hk hd hs hh (pair h) (fun j _ => twins_inside h j _ _)
    (fun j _ => hy j _ _) (y:=2) (by
      rw [Fintype.card_fin,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      linarith)
  have hw' (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hr := hw.nn ht hk hd
  exact (hx.either hz hw' hr hh).restrict hw' hr
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (fun _ _ h => not_not.mp h)

end XY.Square.Gale
