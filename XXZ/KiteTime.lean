module

public import XXZ.KiteLayers

/-!
# Simultaneous exponential bound for one time displacement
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

omit [NeZero n] in
theorem arrival_cost (h : Scale L N n B β d a) (hp : Sleet.Fits p n B) (k : p.Blocks → Fin p.t.width) :
    Cost (Frost.law (1/2) (1+d) β N) (Crown.moment (1/2) (1+d) 0 β L)
      (Sleet.price β L 64 (3*probe B a*B) + size p)
      (fun v => β*volume L*probe B a*spread (fun j => arrival p (k j) v j)) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hy : 0 < probe B a := by have := h.low; have := NeZero.pos B; unfold probe; positivity
  have he := varied_cost (ho:=p.parity) ht hk h.heat (by norm_num : 128*(1/2:ℝ) ≤ 64)
    hy h.short (D:=p.t.width) (by rw [hp.time]; exact h.tempo)
    (tiled p rfl hp.x hp.y) 0 k
  simp_rw [arrives hp]
  exact he

end XY.Square.Kite
