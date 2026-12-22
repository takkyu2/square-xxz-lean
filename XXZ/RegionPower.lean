module

public import XXZ.RegionTotal

/-!
# A uniform chemical-potential test for a fixed block side
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {D : Finset p.Blocks} {n B : ℕ} {h : ℝ}

omit [NeZero N] in
theorem inner_card (hp : Fits p n B) :
    (Fintype.card p.Inner:ℝ) = n * (B:ℝ)^3 := by
  simp only [Layout.Inner,Facet.Grid,Fintype.card_prod,Fintype.card_fin,hp.time,hp.x,hp.y,
    Nat.cast_mul]
  ring

theorem energy_cost (hp : Fits p n B) (ht : Tempo β N n) (hb : 0 < β) (he : Even B)
    (hu : UniformOut p D v) (hs : StillOut p D v) (hv : Crown.Valid u v) :
    β * |particle (dye ho (v 0))| ≤ (B:ℝ)^3 * amount p D := by
  have hx := total_bound (ho:=ho) hu hs (by rw [hp.x]; exact he) hv
  rw [inner_card hp] at hx
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos _
  apply le_of_mul_le_mul_left _ hn
  linear_combination β/2*hx + ((B:ℝ)^3 * amount p D / 2) * ht.high

theorem charge_test [NeZero B] (hp : Fits p n B) (ht : Tempo β N n)
    (hb : 0 < β) (he : Even B) (hu : UniformOut p D v) (hs : StillOut p D v)
    (hv : Crown.Valid u v) (hh : |h| ≤ 1/(B:ℝ)^3) :
    β*h*particle (dye ho (v 0)) ≤ amount p D := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos _
  have hx := energy_cost (ho:=ho) hp ht hb he hu hs hv
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hb,mul_right_comm]
  calc
    _ ≤ ((B:ℝ)^3 * amount p D) * (1/(B:ℝ)^3) := by gcongr
    _ = _ := by field_simp

end XY.Square.Region
