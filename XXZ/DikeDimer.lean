module

public import XXZ.DikeBounds

/-!
# Preservation of the horizontal dimer matching
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

theorem shift_left (ho : 2 ∣ L+3) {b : ℕ} (hb : 2 ∣ b) (hx : left x) :
    left (x + ((b:Coord L),(b:Coord L))) := by
  have h (a : ℕ) (ha : 2 ∣ a) : 2 ∣ a % (L+3) := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub ha (dvd_mul_of_dvd_left ho _)
  change 2 ∣ (x.1 + (b:Coord L)).val
  rw [ZMod.val_add,ZMod.val_natCast]
  exact h _ (dvd_add hx (h _ hb))

theorem dimers (hp : Sleet.Fits p n (8*r)) (S : Finset p.Blocks) (a : ℝ)
    (i : Fin N) : Dimer (field p S n r a i) := by
  intro x hx
  unfold field voltage weight
  apply congrArg (a/n * ·)
  refine sum_congr rfl fun j _ => congrArg (vertex p S) ?_
  have hh : Even p.x.width := by
    rw [hp.x]; exact (show Even 8 by decide).mul_right _
  have ht : tip (x,false) + ((row j:Coord L),(row j:Coord L)) =
      tip (x + ((row j:Coord L),(row j:Coord L)),false) := by
    simp only [tip]; abel
  rw [point,point,offset_eq]
  change zone p (i+clock j • (1:Fin N)) (x + ((row j:Coord L),(row j:Coord L))) =
    zone p (i+clock j • (1:Fin N)) (tip (x,false) + ((row j:Coord L),(row j:Coord L)))
  rw [ht]
  exact zone_dimer p hh _ _ (shift_left p.parity (show 2 ∣ row j from dvd_mul_right _ _) hx)

end XY.Square.Dike
