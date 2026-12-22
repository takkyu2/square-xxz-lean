module

public import XXZ.SparStuck

/-!
# Every tick crossed on a trapped segment is free of turns at the starting site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spar

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Tide Sail Keel Walls Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {j k l : ℕ} {a b c w : Site L} {f : Edge L} {r : Fin N}

theorem tick_one (i : Fin N) : Tide.slide i 1 = i+1 := by simp [Tide.slide]

theorem once (i : Fin N) (hn : 3 ≤ N) : i+1 ≠ i := by
  intro h
  have hh := slide_fixed ((tick_one i).trans h) (by norm_num; omega)
  omega

theorem twice (i : Fin N) (hn : 3 ≤ N) : i+1+1 ≠ i := by
  intro h
  rw [← tick_one,← tick_one,slide_add] at h
  have hh := slide_fixed h (by norm_num; omega)
  omega

theorem vertical.unique {a b : Fin N} (h : vertical i a b) (g : vertical r a b) (hn : 3 ≤ N) :
    i=r := by
  rcases h with h|h <;> rcases g with g|g
  · exact h.1.symm.trans g.1
  · have hx := h.1.symm.trans g.1
    have hy := h.2.symm.trans g.2
    exact (twice i hn (by rw [hy,← hx])).elim
  · have hx := h.2.symm.trans g.2
    have hy := h.1.symm.trans g.1
    exact (twice i hn (by rw [hy,← hx])).elim
  exact h.2.symm.trans g.2

theorem stuck.cross (hs : stuck ho u z l) (hj : j < l)
    (hv : vertical i (visit ho u z j).1 (visit ho u z (j+1)).1) (hn : 3 ≤ N) :
    ∀ e, u i = some (e,true) → ¬incident e z.2 := by
  have h := move ho u (visit ho u z j)
  rw [← visit_succ] at h
  rcases h with ⟨t,ht,_,hh⟩|⟨t,e,_,he',_⟩
  · obtain rfl := hv.unique ht hn
    exact quiet (hs _ hj) (hv.imp And.left And.left) hh (hs.holds hj.le).1
  rcases hv with h|h
  · exact (once i hn (h.2.symm.trans (he'.trans h.1))).elim
  exact (once i hn (h.1.symm.trans (he'.symm.trans h.2))).elim

end XY.Square.Spar
