module

public import XXZ.PortSparse

/-!
# The charge estimate on a prescribed support and sign field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def Supply (M : Board L N) (a C : ℝ) :=
  ∀ W : Finset M.r.Blocks, volume L+1 ≤ W.card → ∀ H f, M.legal W H f →
    M.testOn W H f C (fun u => a*M.d*M.load W f u)

theorem by_layer {b : ℝ} (h : 2^30 ≤ M.B) (hf : frequent M c) (hs : Supply M b C)
    (hC : Board.unit ≤ C) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ha'' : a*(C+c) ≤ c/2)
    (hw : volume L+1 ≤ W.card) (hc : M.legal W H f) :
    event (fun u => M.weight u * Real.exp (field M (a*b) u)) (M.layer W H f) ≤
      M.norm*Real.exp (2*C*W.card) * Real.exp (-(c*M.B/2)*H.card) := by
  rw [mul_assoc,← Real.exp_add]
  by_cases he : ∃ u, M.layer W H f u
  · obtain ⟨u,hu⟩ := he
    have hh := Ridge.Limit.mix (share h hc hu hC hb hb' (hs W hw H f hc))
      (rarity hf W H f) M.hw ha (sub_nonneg.mpr ha') (by ring)
    exact Ridge.shift.mp (hh.le M.hw (fun _ h => h) (fun x _ =>
      reduced ((by unfold Board.unit; norm_num : 0 ≤ Board.unit).trans hC) hw ha ha' ha'' x))
  push Not at he
  have := M.hz
  simp only [event,ite_eq_right (he _),sum_const_zero]
  positivity

end XY.Square.Port
