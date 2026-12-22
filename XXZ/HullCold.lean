module

public import XXZ.HullBound

/-!
# Passing to the ground state on each admissible periodic box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Hull

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail Mast
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {m e x y : ℝ} {g T : ℕ}

theorem cold (h : Constants m e a x y c C d k)
    (hp : localRange m e a x y C d k)
    (hb : Ice.Calm (1/2) (1+d) m e c (2^k))
    (hr : Ice.Calm (1/2) (1+d) m e c ((2^k)^4)) :
    Cold (1/2) (1+d) (slope a x y c C*d) ((2^k)^4) := by
  obtain ⟨b,_,hb⟩ := hb
  obtain ⟨r,_,hr⟩ := hr
  filter_upwards [hp,hb,hr,eventually_ge_atTop (4*(2^k)^4)] with L hp hb hr hL
  intro hd
  refine ((big_time ((2^k)^4) L).and_eventually
    ((hp.and (eventually_ge_atTop b)).and (eventually_ge_atTop r))).mono ?_
  rintro β ⟨⟨T,rfl,hT,ht,hl,hv⟩,⟨⟨g,hg,he⟩,h₁⟩,h₂⟩
  exact Hull.bound h hd (by omega) hT ht hl hv hg he (hb T h₁) (hr T h₂)

theorem slope_pos (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hC : Board.unit+1 ≤ C) : 0 < slope a x y c C := by
  have he := (by unfold Board.unit; norm_num : 0 ≤ Board.unit+1).trans hC
  have hv := Dock.fraction_pos hc (show 0 ≤ C+432 by positivity)
  have hs := Stock.positive ha hx hy
  unfold slope Dock.coeff
  positivity

end XY.Square.Hull
