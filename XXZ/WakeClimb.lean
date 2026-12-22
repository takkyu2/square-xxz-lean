module

public import XXZ.WakeCore

/-!
# Iterating over the full range of lower scales
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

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

variable {i j h₀ : ℕ}

theorem climb (h : Setup M l i y) (hr : radius l i ≤ M.B)
    (hq : Sleet.Fits q M.n (radius l i)) (D : Tower j q M.p) :
    ∃ F : Keel.Test L N, (∀ u U z, 0 ≤ F u U z) ∧ Rebate M F y ∧
      Rare M.weight M.norm (rank i) (breaks M q (radius l i) (pay i) (need M.m M.e i) F) := by
  induction i generalizing q j with
  | zero =>
    rw [show pay 0 = 1 by norm_num [pay],show need M.m M.e 0 = M.m-19*M.e by
      rw [need,pow_zero];ring]
    exact h.seed q hq j D
  | succ i ih =>
    have ht := h.scale hr
    rw [radius_next] at hq hr ⊢
    have hk : radius l i ≤ M.B :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^span i)) hr
    obtain ⟨p,hp,⟨t⟩⟩ := Tower.refine_layout hq
    obtain ⟨F,hf,hy,hx⟩ := ih h.down hk hp (Shore.join t D)
    exact ⟨F,hf,hy,Raft.step t hp (by unfold radius; positivity)
      hq (h.wide.mono hr) (by linarith [at_least (i+1)]) ht hx (entropy i) (allowance i)
      (by linarith [pay_lo i]) hf (need_step h.low _ i) (pay_step i)⟩

end XY.Square.Wake
