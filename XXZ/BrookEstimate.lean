module

public import XXZ.BrookDimer

/-!
# A coarse estimate expressed solely by the active cells and their faces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def estimate (L B : ℕ) (a d v s : ℝ) :=
  3*volume L+1 + (48*a^2+64*d)*(B:ℝ)^3*v + 66*(B:ℝ)^2*s

theorem grid_bill (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n)
    (hb : 0 < β) (hd : 0 ≤ d) {v : ℝ}
    (A : p.Blocks → Prop) (f : p.Blocks → α)
    (hv : ↑(tally A) ≤ v) (hs : ∀ j, ↑(tally (jump p f j)) ≤ s) :
    bill (A ∘ loc p) (f ∘ loc p) (dt N*β) a d ≤ estimate L B a d v s := by
  have h₀ : (tv (f ∘ loc p):ℝ) ≤ s*(B:ℝ)^2 := by
    have h := time_le p f
    rw [hp.x,hp.y,← sq] at h
    exact le_trans (by exact_mod_cast h : (tv (f ∘ loc p):ℝ) ≤
      tally (jump p f none) * (B:ℝ)^2) (mul_le_mul_of_nonneg_right (hs _) (sq_nonneg _))
  have h₁ : dt N*β*tally (A ∘ loc p) ≤ 2*(B:ℝ)^3*v :=
    (duration A hp ht hb).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have h₂ (b : Bool) : dt N*β*sv (f ∘ loc p) b ≤ 2*(B:ℝ)^2*s :=
    (horizontal f hp ht hb b).trans (mul_le_mul_of_nonneg_left (hs _) (by positivity))
  unfold bill estimate
  linear_combination 2*h₀ + (24*a^2+32*d)*h₁ + 16*h₂ true + 16*h₂ false

end XY.Square.Brook
