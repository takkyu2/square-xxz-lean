module

public import XXZ.KeelMerge

/-!
# Including the neighborhood of cells with small component fraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Keel

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

def cloud (p : Layout L N) (P : p.Blocks → Story L N → Prop)
    (i : p.Blocks) (u : Story L N) :=
  i ∈ Dike.around p (univ.filter fun j => P j u)

def bad (M : Board L N) (p : Layout L N) (P : p.Blocks → Story L N → Prop)
    (B : ℕ) (a : ℝ) (F : Test L N) (i : p.Blocks) (u : Story L N) :=
  cloud p P i u ∨ missed M p B a F i u

theorem cost (hs : 2*l ≤ M.k) (he : 0 < M.e) (hu : M.e ≤ 1)
    (hp : Priced M.weight M.norm (tiny M.k) (credit M.e/2*(M.d*((2^l:ℕ):ℝ)^3)) P)
    (hr : Rare M.weight M.norm (scaleRate M.k) (missed M p (2^l) a F)) :
    Priced M.weight M.norm (27*tiny M.k) (effort M.e*(M.d*((2^l:ℕ):ℝ)^3))
      (bad M p P (2^l) a F) := by
  have ha := effort_pos he
  have hd := M.scene.hd
  refine union M.hw (by positivity) ?_ (from_rare M.hw M.hz hr ?_)
  · rw [show 2*(effort M.e*(M.d*((2^l:ℕ):ℝ)^3)) =
        (credit M.e/2*(M.d*((2^l:ℕ):ℝ)^3))/27 by unfold effort;ring]
    exact Priced.nearby (M:=M) (p:=p) hp (Real.exp_pos _).le (by unfold credit; positivity)
  refine le_trans (b:=tiny M.k) (Real.exp_le_exp.mpr ?_)
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  unfold scaleRate
  linarith only [level hs hu he,Nat.cast_nonneg (α:=ℝ) M.k]

end XY.Square.Keel
