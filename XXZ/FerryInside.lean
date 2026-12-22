module

public import XXZ.FerryMark

/-!
# Every neighbor of an active cell remains in the footprint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

theorem neighbors_inside (h : M.layer W H f u) (hz : mark M W f u z ≠ 0)
    {x : M.p.Blocks} (hx : Region.Close M.p (loc M.p z) x) :
    M.inner W x := by
  obtain ⟨hi,_,he⟩ := active hz
  by_contra h'
  have hn := Shore.next_out h.1 hi h' (M.a.close (M.s.close hx))
  have hg := (M.safe u).tie (loc M.p z) (fun hh => hn (Dike.inside M.r _ hh))
  have hl := (M.bound u).own (loopAt u z) (M.a.up (M.s.up (loc M.p z)))
    ⟨hn,z,by rw [M.s.at_mark,M.a.at_mark],rfl⟩
  apply he
  rw [h.2.2 _ hi,hg,Board.hue,Function.comp_apply,hl]

theorem owner_near (h : M.layer W H f u) (hz : mark M W f u z ≠ 0)
    (hn : loc M.p z ∉ Dike.around M.p H) :
    ∀ i, Region.Close M.p (loc M.p z) i → M.owner u (loc M.p z) = M.owner u i := by
  have hh (i) (hi : Region.Close M.p (loc M.p z) i) : ¬M.trouble u i := by
    intro he
    apply hn
    rw [h.2.1]
    have hb := neighbors_inside h hz hi
    rw [Board.inner,Board.outer,Bay.inner_eq] at hb
    exact (Dike.around_mem ..).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hb,he⟩,hi⟩
  exact (Dawn.neighbors M.scene.fine (u:=u) (m:=M.m) (e:=M.e) hh).onward

end XY.Square.Ferry
