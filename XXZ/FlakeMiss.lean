module

public import XXZ.FlakeBound

/-!
# Either coherent deviation forces a change in the average square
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

variable {γ ε H : ℝ} {n : ℕ}

variable {B : ℕ} {m e : ℝ} {p : Layout L N}

theorem Fits.low (q : Fits p n B) (he : 0 < e) (v : Film L N)
    (hv : ∀ i, p.hit (p.below m e) i v) :
    e^2 ≤ |m^2 - pinSq ho (n*B) B (pin p) v| := by
  have hh (i : p.Blocks) : mild ho (n*B) B v (pin p i)^2 ≤ m^2-e^2 := by
    rw [mild_mag p q.time q.x q.y]
    have hl : |magnet (p.view i v)| < m-e := hv i
    nlinarith [abs_nonneg (magnet (p.view i v)),sq_abs (magnet (p.view i v))]
  have hs := uniform_le (g:=fun _ => m^2-e^2) hh
  rw [uniform_const] at hs
  refine le_trans ?_ (le_abs_self _)
  rw [le_sub_comm]
  exact hs

theorem Fits.high (q : Fits p n B) (he : 0 < e) (hm : 0 < m) (v : Film L N)
    (hv : ∀ i, p.hit (p.above m e) i v) :
    e^2 ≤ |m^2 - pinSq ho (n*B) B (pin p) v| := by
  have hh (i : p.Blocks) : m^2+e^2 ≤ mild ho (n*B) B v (pin p i)^2 := by
    rw [mild_mag p q.time q.x q.y]
    have hl : m+e < |magnet (p.view i v)| := hv i
    nlinarith [sq_abs (magnet (p.view i v))]
  have hs := uniform_le (f:=fun _ => m^2+e^2) hh
  rw [uniform_const] at hs
  rw [abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [le_sub_iff_add_le',pinSq]
  exact hs

end XY.Square.Sleet
