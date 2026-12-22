module

public import XXZ.KiteTail

/-!
# Chessboard estimate on any subfamily of blocks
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

def oddity (p : Layout L N) (F : I → Y → p.Inner) (a : ℝ)
    (i : p.Blocks) (u : Story L N) := moved F a (p.assignment u i)

omit [Fintype I] in
theorem lift (h : Scale L N n B β d a) {F : I → Y → p.Inner}
    (hs : p.Symmetric (fails F a))
    (hh : event (Frost.law (1/2) (1+d) β N) (fun v => ∀ i, p.hit (fails F a) i v) ≤
      Crown.moment (1/2) (1+d) 0 β L * Real.exp (-(3*rate B a*size p))) :
    Rare (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (rate B a) (oddity p F a) := by
  have ht : (0:ℝ) < 1/2 := by norm_num
  have hk : 2*(1/2:ℝ) < 1+d := by linarith [h.axis]
  have hd := dtpos h.heat N
  have hr : 0 ≤ rate B a := by unfold rate; positivity
  have hv : event (cycle (1/2) (1+d) (dt N*β)) (fun v => ∀ i, p.hit (fails F a) i v) ≤
      Crown.moment (1/2) (1+d) 0 (N*(dt N*β)) L *
        Real.exp (-(3*rate B a*Fintype.card p.Blocks)) := by
    rw [time_total]; exact hh
  have hc := p.remove _ hs ht hk hd (by positivity) hv (1/2)
  rw [time_total] at hc
  refine hc.restrict (fun u => (Crown.weight_pos ht hk hd u).le)
    (Crown.moment_pos ..).le ?_ (fun i u hu => probable hu)
  unfold rate
  linarith [h.large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end XY.Square.Kite
