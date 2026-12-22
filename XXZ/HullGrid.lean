module

public import XXZ.HullTower

/-!
# One finite record grid with the uniform width coefficient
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

def slope (a x y c C : ℝ) := Dock.coeff (Stock.share a x y) c (C+432)

structure Constants (m e a x y c C d : ℝ) (k : ℕ) : Prop where
  acc : 0 < a
  cost : 0 < x
  earn : 0 < y
  speed : 0 < c
  fee : Board.unit+1 ≤ C
  sep : 2*e < m
  big : 30 ≤ k
  band : Shell d k
  ready : Mast.Large (Stock.share a x y) c C d (2^k) ((2^k)^4) (2*k+k)

variable [NeZero n]
theorem at_grid (h : Constants m e a x y c C d k)
    (hh : Sleet.Fits r n ((2^k)^4)) (hβ : 0 < β) (ht : Tempo β N n)
    (hw : Wide L N n ((2^k)^4)) (hl : 4 ≤ r.t.count)
    (hv : volume L+1 ≤ r.t.count) (hd : g ∣ n) (hδ : dt N*β*n = 1)
    (hs : Pier.Sound r.parity (1/2) (1+d) β (1/(2^k:ℕ)) N)
    (hf : Hull.sample m e c d β L (2^k) N) (ho : Hull.sample m e c d β L ((2^k)^4) N)
    (hp : localTest m e a x y C d k L β g N) :
    Works (1/2) (1+d) β (slope a x y c C*d) r := by
  obtain ⟨q,hq,⟨w⟩,p,hp',⟨s⟩⟩ := tower hh
  obtain ⟨he,_,hz⟩ := sizes h.big
  have hc := hf n ht p hp'
  have he' : Even r.x.width := by rw [hh.x]; exact he.pow_of_ne_zero (by decide)
  let M : Board L N := ⟨p,q,r,k,2*k,2^k,(2^k)^4,n,m,e,d,β,s,w,
    Ice.chosen n ((2^k)^4) e r,h.sep,inferInstance,
    ⟨hp',hq,ht,hβ,h.band.1,h.band.2.2.2,rfl,by positivity,he,hs⟩,
    hh,he',hl,hv,hz,Sun.total_le hc⟩
  obtain ⟨D,ha,hx,hy⟩ := hp M rfl rfl rfl rfl rfl rfl rfl hd hδ hw
  have hg : Mast.calm M c := Dawn.fault_rare hh M.hw M.hz
    (by have := h.speed; positivity) (ho n ht r hh)
  exact Dock.finish (M:=M) (C:=C+432) (Stock.positive h.acc h.cost h.earn) Stock.upper h.speed
    (by linarith [h.fee]) (Mast.ready (M:=M) (D:=D) h.ready h.fee h.speed hc hg ha hx hy h.acc h.cost h.earn)

end XY.Square.Hull
