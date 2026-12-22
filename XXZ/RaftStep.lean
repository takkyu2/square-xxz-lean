module

public import XXZ.RaftRun

/-!
# One induction step for passages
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

theorem step (D : Tower k p q) (hp : Sleet.Fits p M.n B) (hb : 0 < B)
    (hq : Sleet.Fits q M.n (Dawn.scale B k)) (hw : Wide L N M.n (Dawn.scale B k))
    (hg : 4 ≤ G) (hh : band M B k a (100*G))
    (h : Rare M.weight M.norm H (breaks M p B A x F))
    (hc : 16*(8:ℝ)^k ≤ H) (ho : 100*G+1 ≤ H/2*o)
    (ha : 0 ≤ A) (hf : ∀ u U z, 0 ≤ F u U z)
    (hy : x + k*a ≤ y) (hA : b*2^k ≤ ((2:ℝ)^k-27*o)*A) :
    Rare M.weight M.norm G (breaks M q (Dawn.scale B k) b y F) := by
  refine (halo D hp hb hg hh h hc ho).restrict M.hw M.hz le_rfl ?_
  rintro _ u ⟨U,hU,z,rfl,l,hr,he,hn⟩
  by_contra hv
  have hx := earn D hp hq hw ha hf hy hv hU hr he
  rw [Dawn.scale] at hn
  push_cast at hn
  linarith only [hx,hn,mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) B)]

end XY.Square.Raft
