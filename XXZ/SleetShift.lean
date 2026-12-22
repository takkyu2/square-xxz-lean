module

public import XXZ.SleetMild

/-!
# Compression of an arbitrary sign choice on translated blocks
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

variable {D : ℕ} {o : I → Mark L N} {w : Film L N → ℝ} {q : Mark L N}

def changeAt (ho : 2 ∣ L+3) (D R : ℕ) (o : I → Mark L N)
    (z q : Mark L N) (v : Film L N) (i : I) :=
  mild ho D R v (o i+z) - mild ho D R v (o i+z+q)

theorem compress (h : Tiling D R o) (ho : 2 ∣ L+3) (d : I → Bool)
    (z q : Mark L N) (v : Film L N) :
    signed (fun u => d ((h.perm z).symm u).1) (diff ho q v) =
      signed d (changeAt ho D R o z q v) := by
  unfold signed
  rw [via (h.perm z)]
  simp only [Equiv.symm_apply_apply]
  simp only [h.eval,changeAt,mild,← uniform_sub,uniform_scale,diff]
  simp only [add_right_comm (o _ + z) (span _ _ _) q]

theorem throughout (hw : ∀ v, 0 ≤ w v) (hz : 0 ≤ Z)
    (h : Tiling D R o) (hd : Drift w Z c ho a q) (z : Mark L N) :
    Cost w Z (c + Fintype.card I) (fun v => a * spread (changeAt ho D R o z q v)) := by
  refine spread_bound hw hz fun d => ?_
  simpa only [compress] using hd (fun u => d ((h.perm z).symm u).1)

end XY.Square.Sleet
