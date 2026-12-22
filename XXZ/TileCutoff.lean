module

public import XXZ.TileRange

/-!
# Rare exchanges are negligible at a cutoff linear in the logarithmic scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}
  {d l w R : ℕ} {C : ℝ}

def cutoff (m : ℕ) := 512*m
def multiplier (l : ℕ) := (2:ℝ)^(64*l)

theorem Level.cutoff_le (hs : Level m l k) :
    2*(cutoff m:ℝ)+1 ≤ (2:ℝ)^(4*l) := by
  have hu := hs.top
  have hl := hs.high
  have he : 2*cutoff m + 1 ≤ 2^10*4^(l+1) := by unfold cutoff; omega
  have he' : 2*cutoff m + 1 ≤ 2^(4*l) := by
    apply he.trans
    rw [show 4=(2:ℕ)^2 from rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he'

theorem Level.mode (hs : Level m l k) {D : ℝ} (ht : 0 < t) (_hd : 0 ≤ D)
    (hb : D ≤ 2^l*t) : SwapTail.loss D (cutoff m) ≤ multiplier l * t := by
  have h₁ := hs.cutoff_le
  have h₂ : (cutoff m:ℝ)+1 ≤ 2^(4*l) := by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff m)]
  rw [SwapTail.loss]
  calc
    _ ≤ 16*(2^l*t)*((2:ℝ)^(4*l))^3*2^(4*l) := by gcongr
    _ = (2:ℝ)^4*2^l*(2^(4*l))^3*2^(4*l)*t := by ring
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add,multiplier]
      have := hs.high
      gcongr
      · norm_num
      · omega

theorem Level.prob (hs : Level m l k) {D : ℝ} (ht : 0 < t) (hd : 0 ≤ D)
    (hb : D ≤ 2^l*t) :
    SwapTail.charge D t (cutoff m) ≤ ((2:ℝ)^(512*m))⁻¹ := by
  have h₁ := hs.cutoff_le
  have h₂ : (cutoff m:ℝ)+1 ≤ 2^(4*l) := by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff m)]
  have ha : 2+4*l+l+4*l+512*m ≤ 2*cutoff m := by
    unfold cutoff
    have := hs.large
    have := hs.budget
    omega
  rw [SwapTail.charge]
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),← one_div,
     div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 4*2^(4*l)*(2^l*t)*2^(4*l)*2^(512*m) := by gcongr
    _ = t*(2:ℝ)^2*2^(4*l)*2^l*2^(4*l)*2^(512*m) := by ring
    _ = t*(2:ℝ)^(2+4*l+l+4*l+512*m) := by simp only [pow_add]; ring
    _ ≤ _ := by
      rw [one_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul]
      gcongr
      norm_num

end XY.Square.Tile
