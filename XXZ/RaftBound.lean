module

public import XXZ.RaftScale

/-!
# Uniform rate for the loss in any descendant
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

theorem lag_rare (t : Tower k p q) (hp : Sleet.Fits p M.n B)
    (hb : 0 < B) (hh : band M B k a c) (hc : 2 ≤ c) :
    Rare M.weight M.norm c (lag t a) := by
  induction t generalizing B c with
  | unit p =>
    apply trivial_rare M.hz M.total
    rintro _ u ⟨z,rfl,x,hx⟩
    simpa using hx
  | @next p q r k h t ih =>
    have hv : Sleet.Fits q M.n (2*B) := by
      refine ⟨h.t.trans ?_,h.x.trans (by rw [hp.x]),h.y.trans (by rw [hp.y])⟩
      rw [hp.time]; ring
    have he := ih hv (by omega) (sub_band hh) (by linarith)
    have hu := he.either (routed t h hp hb hh hc) M.hw M.hz (by linarith)
    exact hu.restrict M.hw M.hz
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (fun i _ => lag_next h t i)

end XY.Square.Raft
