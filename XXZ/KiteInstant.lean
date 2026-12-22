module

public import XXZ.KiteMix

/-!
# Time slice analogue of the change of spatial scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable [NeZero n] [NeZero B] {M : Board L N}

theorem fixed (h : Scale L N n B β d a) (hp : Sleet.Fits p n B)
    (k : p.Blocks → Fin p.t.width) :
    event (Frost.law (1/2) (1+d) β N)
      (fun v => ∀ j, p.hit (fails (choice p (k j)) a) j v) ≤
      Crown.moment (1/2) (1+d) 0 β L * Real.exp (-(4*rate B a*size p)) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hb := Sleet.blend (fun v => cycle_nn ht hk (dtpos h.heat N).le v)
    (fun i => arrival_cost h hp (fun j => probeAt p (k j) i))
  simp only [uniform_scale] at hb
  refine tail h hp hb ?_
  intro v hv
  have he := uniform_le (f:=fun _ : p.Blocks => a) (fun j => lower (hv j))
  rw [uniform_const,uniform_scale,uniform_outer] at he
  unfold spread
  linarith only [he,h.low]

end XY.Square.Kite
