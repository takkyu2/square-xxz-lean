module

public import XXZ.MastOptions

/-!
# Two costs in the event of many simultaneous escapes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

def witness (M : Board L N) (A : Finset M.r.Blocks) (u : Story L N) :=
  if h : seize M A u then h.choose else ∅

theorem record (h : seize M A u) : Raid M A u (witness M A u) := by
  rw [witness,dite_eq_left h]
  exact h.choose_spec

def proceeds (D : Stock M) (A : Finset M.r.Blocks) (u : Story L N) :=
  D.earn u (witness M A u) (field M A)

theorem paid (hf : Dawn.free M.r A) (hr : D.Recovery y) :
    Ridge.Limit M.weight M.norm (seize M A)
      (fun u => y*M.d*proceeds D A u - fee M.R*A.card) := by
  refine Ridge.shift.mpr ((hr (seize M A) (field M A) (witness M A) (options M A)
    (fun _ hu => (record hu).room) (fun _ hu _ _ he => list (record hu) he)).trans ?_)
  exact all_options hf (by exact_mod_cast M.scene.pos.trans_le D.order)

theorem loss (hx : D.Frequent x C) (hc : 0 ≤ C) (A : Finset M.r.Blocks) :
    Ridge.Limit M.weight M.norm (seize M A) (fun u =>
      x*M.d*((D.R:ℝ)^3*(D.defects (Dike.around M.r A) u).card)-27*C*A.card) := by
  have he : ((Dike.around M.r A).card:ℝ) ≤ 27*A.card := by exact_mod_cast Dike.around_size ..
  refine Ridge.off M.hw ((hx _).raise M.hz ?_) _
  linarith only [mul_le_mul_of_nonneg_left he hc]

end XY.Square.Mast
