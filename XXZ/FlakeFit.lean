module

public import XXZ.FlakeSum

/-!
# Refining an even rectangular partition at all dyadic scales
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

variable {B : ℕ} {p : Layout L N}

structure Fits (p : Layout L N) (n B : ℕ) : Prop where
  time : p.t.width = n*B
  x : p.x.width = B
  y : p.y.width = B

def Room (L N n B : ℕ) := 2*(n*B) ∣ N ∧ 2*B ∣ L+3

theorem Fits.place (h : Fits p n B) : Tiling (n*B) B (pin p) :=
  tiled p h.time h.x h.y

omit [NeZero N] in
theorem Fits.room (h : Fits p n B) : Room L N n B := by
  constructor
  · rw [← h.time]
    conv_rhs => rw [p.t.size]
    exact mul_dvd_mul (even_iff_two_dvd.mp p.t.even) dvd_rfl
  rw [← h.x]
  conv_rhs => rw [p.x.size]
  exact mul_dvd_mul (even_iff_two_dvd.mp p.x.even) dvd_rfl

omit [NeZero N] in
theorem Room.refine (h : Room L N n B) (hd : R ∣ B) : Room L N n R :=
  ⟨dvd_trans (mul_dvd_mul dvd_rfl (mul_dvd_mul dvd_rfl hd)) h.1,
   dvd_trans (mul_dvd_mul dvd_rfl hd) h.2⟩

omit [NeZero N] in
theorem Room.layout (h : Room L N n B) : ∃ p : Layout L N, Fits p n B := by
  obtain ⟨⟨d,hd⟩,⟨b,hb⟩⟩ := h
  let tp : Facet.Partition N := ⟨2*d,n*B,even_two.mul_right _,by rw [hd]; ring⟩
  let sp : Facet.Partition (L+3) := ⟨2*b,B,even_two.mul_right _,by rw [hb]; ring⟩
  exact ⟨⟨tp,sp,sp⟩,rfl,rfl,rfl⟩

end XY.Square.Sleet
