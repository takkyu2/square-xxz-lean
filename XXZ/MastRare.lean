module

public import XXZ.MastEstimate

/-!
# Rarity of simultaneous long crossings away from the dominant component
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

def enough (b d s C : ℝ) (R : ℕ) := 2*charge s + fee R + 27*C ≤ b*d*R

theorem mass (hf : Dawn.free M.r A) (hp : D.Passage a) (hx : D.Frequent x C)
    (hr : D.Recovery y) (ha : 0 < a) (hc : 0 ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ x) (hb'' : b ≤ a*y)
    (hh : enough b M.d s C M.R) :
    event M.weight (seize M A) ≤ M.norm*Real.exp (-(charge s*A.card)) := by
  have he := (paid hf hr).mix (loss hx hc A) M.hw (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine he.tail M.hw (fun _ h => h) ?_
  intro u hu
  have ht := total (record hu) hf hp ha.le
  rw [mul_assoc a] at ht
  have hv := estimate ha hb hb' hb'' (show 1 ≤ (D.R:ℝ) by exact_mod_cast D.pos)
    M.scene.hd.le (earn_nn D A u) (Nat.cast_nonneg _) ht
  unfold enough at hh
  linarith only [hv,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem rare (hp : D.Passage a) (hx : D.Frequent x C)
    (hr : D.Recovery y) (ha : 0 < a) (hc : 0 ≤ C) (hs : 0 ≤ s)
    (hb : 0 ≤ b) (hb' : b ≤ x) (hb'' : b ≤ a*y)
    (hh : enough b M.d s C M.R) :
    Rare M.weight M.norm s (lost M) :=
  cut hs (fun _ hf => mass hf hp hx hr ha hc hb hb' hb'' hh)

end XY.Square.Mast
