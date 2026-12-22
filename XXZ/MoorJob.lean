module

public import XXZ.MoorSample

/-!
# The local data for one insertion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {w : Fin z}
  {P : Mark L N → Prop} {e : Edge L}

structure Job (h : p.t.width=z*H) (M : Board L N) (u : Story L N)
    (j : p.Blocks) (w : Fin z) (P : Mark L N → Prop) where
  origin : Mark L N
  edge : Edge L
  tick : Fin N
  timing : origin.1 = tick ∨ origin.1 = tick+1
  moving : Site L
  fixed : Site L
  home : loc p origin = j
  wanted : P origin
  inside : tick ∈ run h j w
  active : u tick = some (edge,true)
  follows : Spar.touches origin.2 edge
  nextTo : Spar.near origin.2 moving
  keeps : fixed ∈ ground p j
  free : ¬Walls.incident edge moving
  safe : ¬Walls.incident edge fixed
  diff : fixed ≠ moving
  line : loopAt u (tick,moving) = loopAt u origin
  owner : node u (beat h j w 0) fixed = M.owner u (loc M.p origin)
  test : clear h j u

def ready (h : p.t.width=z*H) (M : Board L N) (P : Mark L N → Prop)
    (j : p.Blocks) (u : Story L N) := ∃ w, Nonempty (Job h M u j w P)

theorem prepare (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B)
    (hh : 100*M.e < M.m) (he : 3 < M.e*B^2) (hr : 0 < M.e)
    {v : Mark L N} (ha : ¬shallow h M.e (loc p v) u)
    (hc : localClear h (loc p v) u) (hv : Spar.place u v) (hP : P v)
    (hs : Keel.hit M p (M.m-19*M.e) u v) :
    (∃ w, ∃ D : Job h M u (loc p v) w P, D.origin = v) := by
  obtain ⟨i,e,x,ht,hu,hd,hx,hf,hl⟩ := hv
  have hi := touch hp (NeZero.pos _) hb hd hu
  have hj : zone p i v.2 = loc p v := locate hi ht hc
  have hk := (zone_eq.mp hj).1
  obtain ⟨w,b,hw⟩ := band h hk
  obtain ⟨y,hy,hf',hd',ho⟩ := side hp hh he hr hs ha w e x
  exact ⟨w,⟨v,e,i,ht,x,y,rfl,hP,hw ▸ beat_mem h _ w b,hu,hd,hx,hy,hf,hf',
    hd',hl,ho,hc _ (Dawn.self ..)⟩,rfl⟩

end XY.Square.Moor
