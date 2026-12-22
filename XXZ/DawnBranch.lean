module

public import XXZ.DawnPass

/-!
# Two separated visits inside a fourfold spatial and temporal refinement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

structure Spans (p : Layout L N) (u : Story L N) (a : Component u) (i : p.Blocks) : Prop where
  start : ∃ x, atMark u x = a ∧ loc p x = i
  finish : ∃ y, atMark u y = a ∧ ¬Close p i (loc p y)

def Inside (h : Split p q) (g : Split q r) (i : p.Blocks) (j : r.Blocks) :=
  ∀ k, Close p i k → Close r j (g.up (h.up k))

variable {i j : p.Blocks} {a : Component u} {b : r.Blocks} {h : Split p q} {d : Split q r}

theorem Inside.center (hi : Inside h d i b) : Close r b (d.up (h.up i)) :=
  hi i (self ..)

theorem Inside.spans (hi : Inside h d i b) (hs : Spans r u a b)
    (ha : ∃ x, atMark u x = a ∧ loc p x = i) : Spans p u a i := by
  obtain ⟨y,hy,hz⟩ := hs.finish
  refine ⟨ha,y,hy,fun he => hz ?_⟩
  have hh := hi _ he
  rwa [h.up_loc,d.up_loc] at hh

theorem Inside.inherit (hi : Inside h d i b) {c : r.Blocks} (hj : Inside h d j c)
    (hm : meet p i j) : meet r b c := by
  obtain ⟨k,hk,hl⟩ := hm
  exact ⟨_,hi _ hk,hj _ hl⟩

theorem branches (h : Split p q) (d : Split q r) (hs : Spans r u a b) :
    ∃ i j, Inside h d i b ∧ Inside h d j b ∧ ¬meet p i j ∧ Spans p u a i ∧ Spans p u a j := by
  obtain ⟨x,hx,rfl⟩ := hs.start
  obtain ⟨y,hy,he⟩ := hs.finish
  have hi : Inside h d (loc p x) (loc r x) := by
    intro k hk
    simpa only [h.up_loc,d.up_loc] using d.near_up (h.near_up hk)
  have hn : ¬meet p (loc p x) (loc p y) := by
    rintro ⟨k,hk,hl⟩
    exact he (by simpa only [h.up_loc,d.up_loc] using d.near_up (h.join hk hl.swap))
  obtain ⟨z,hz,hno,i,⟨k,hk,hl⟩,hh⟩ :=
    passes (meet p (loc p x)) (meet_self ..) hn (hx.trans hy.symm)
  have hj : Inside h d (loc p z) (loc r x) := by
    intro j hq
    simpa only [h.up_loc,d.up_loc] using d.join (h.join hk hl.swap) (h.join hh hq)
  exact ⟨_,_,hi,hj,hno,hi.spans hs ⟨x,hx,rfl⟩,hj.spans hs ⟨z,hz.symm.trans hx,rfl⟩⟩

end XY.Square.Dawn
