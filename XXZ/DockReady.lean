module

public import XXZ.DockQuiet

/-!
# Quantitative sufficient conditions for a linear field interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dock

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

def fraction (c C : ℝ) := c/(2*(C+c))

theorem fraction_pos (h : 0 < c) (h' : 0 ≤ C) : 0 < fraction c C := by
  unfold fraction; positivity

theorem fraction_le (h : 0 < c) (h' : 0 ≤ C) : fraction c C ≤ 1 :=
  div_le_one_of_le₀ (by linarith) (by positivity)

theorem trade (h : 0 < c) (h' : 0 ≤ C) : fraction c C*(C+c) ≤ c/2 := by
  unfold fraction
  apply le_of_eq
  field_simp

structure Ready (M : Board L N) (b c C : ℝ) : Prop where
  large : 2^30 ≤ M.B
  small : enough M c C
  fine : frequent M c
  coarse : Rare M.weight M.norm (demand C) (escape M)
  force : Supply M b C

def coeff (b c C : ℝ) := fraction c C*b/4

theorem finish {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hc : 0 < c)
    (hC : Board.unit ≤ C) (h : Ready M b c C) :
    Ridge.Works (1/2) (1+M.d) M.β (coeff b c C*M.d) M.r := by
  have he := (by unfold Board.unit; norm_num : 0 ≤ Board.unit).trans hC
  exact Port.works (a:=fraction c C) (b:=b) (c:=c) ⟨h.large,h.fine,h.force,hC,hb.le,hb',
    (fraction_pos hc he).le,fraction_le hc he,trade hc he,h.small.1⟩
    (outer h.small hc he h.fine h.coarse)

end XY.Square.Dock
