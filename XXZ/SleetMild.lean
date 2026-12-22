module

public import XXZ.SleetMean

/-!
# Sliding and pinned mean-square magnetizations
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

variable {D : ℕ} {o : I → Mark L N}

def mild (ho : 2 ∣ L+3) (D R : ℕ) (v : Film L N) (z : Mark L N) :=
  uniform (fun j : Facet.Grid D R R => mark ho v (z + span L N j))

def slideSq (ho : 2 ∣ L+3) (D R : ℕ) (v : Film L N) :=
  uniform (fun z => mild ho D R v z ^ 2)

def pinSq (ho : 2 ∣ L+3) (D R : ℕ) (o : I → Mark L N) (v : Film L N) :=
  uniform (fun i => mild ho D R v (o i) ^ 2)

theorem mild_mag (p : Layout L N) (ht : p.t.width = D) (hx : p.x.width = R)
    (hy : p.y.width = R) (v : Film L N) (i : p.Blocks) :
    mild ho D R v (pin p i) = magnet (p.view i v) := by
  have hf : uniform (fun j : p.Inner => mark ho v (pin p i + span L N j)) =
      magnet (p.view i v) := by
    simp_rw [pin_add]
    rfl
  refine Eq.trans ?_ hf
  unfold Layout.Inner
  rw [ht,hx,hy]; rfl

theorem mild_bound [NeZero D] [NeZero R] (v : Film L N) (z : Mark L N) :
    |mild ho D R v z| ≤ 1 :=
  norm_one fun _ => (read_abs _ _ _).le

end XY.Square.Sleet
