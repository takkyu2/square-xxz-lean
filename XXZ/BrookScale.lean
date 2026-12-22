module

public import XXZ.BrookDirections

/-!
# Volume and face factors in physical time units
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

variable (A : p.Blocks → Prop) (f : p.Blocks → α)

theorem duration (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n) (hb : 0 < β) :
    dt N*β*tally (A ∘ loc p) ≤ 2*(B:ℝ)^3*tally A := by
  have hs : (tally (A ∘ loc p):ℝ) ≤ tally A * (Fintype.card p.Inner:ℝ) :=
    by exact_mod_cast active_count p A
  rw [inner_card hp] at hs
  have hl := ht.duration 1
  rw [Nat.mul_one,Nat.cast_one,mul_one] at hl
  have hd := dtpos hb N
  linear_combination dt N * β * hs + ((B:ℝ)^3*tally A)*hl

theorem horizontal (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n) (hb : 0 < β)
    (b : Bool) :
    dt N*β*sv (f ∘ loc p) b ≤ 2*(B:ℝ)^2*tally (jump p f (some b)) := by
  have hs : (sv (f ∘ loc p) b:ℝ) ≤
      tally (jump p f (some b)) * ((n*B:ℕ):ℝ) * B := by
    rw [mul_assoc,← Nat.cast_mul]
    cases b
    · exact_mod_cast (show _ ≤ _ from (x_le p f).trans_eq (by rw [hp.time,hp.y]))
    exact_mod_cast (show _ ≤ _ from (y_le p f).trans_eq (by rw [hp.time,hp.x]))
  have hd := dtpos hb N
  linear_combination dt N * β * hs + ((B:ℝ)*tally (jump p f (some b)))*ht.duration B

end XY.Square.Brook
