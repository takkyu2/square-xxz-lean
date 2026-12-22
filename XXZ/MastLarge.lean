module

public import XXZ.MastEscape

/-!
# Uniform conditions on the two outer scales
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

open Dock

def overhead (C : ℝ) :=
  let s := demand (C+432)
  1+s+quota s+padRate (quota s)

structure Large (b c C d : ℝ) (B R k : ℕ) : Prop where
  size : 2^30 ≤ B
  thin : 8*Real.exp (-(c*B/2))*8^k ≤ 1
  first : overhead C ≤ c*B/2
  last : Mast.enough b d (pairRate (demand (C+432))) C R

def calm (M : Board L N) (c : ℝ) :=
  Rare M.weight M.norm (c*M.R/27 - Real.log 2) (fault M.m M.e M.G)

theorem reduce (hc : 0 < c) (hC : 0 ≤ C)
    (h : Large b c C M.d M.B M.R (M.j+M.k)) (ho : M.B ≤ M.R) :
    Dock.enough M c (C+432) ∧
    quota (demand (C+432))+1 ≤ c*M.B/2 ∧
    quota (demand (C+432)) ≤ c*M.R/27 - Real.log 2 := by
  have he := h.first
  have hh := demand_nn (show 0 ≤ C+432 by positivity)
  have hq := quota_nn hh
  have hp := pad_nonneg hq
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ho) hc.le
  simp only [overhead] at he
  refine ⟨⟨h.thin,by linarith⟩,by linarith,?_⟩
  unfold padRate at *
  linarith

end XY.Square.Mast
