module

public import XXZ.RegionNear

/-!
# Distant contacts and local agreement give consistent loop colors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {A : Finset p.Blocks} {G : p.Blocks → Component u}

structure Consensus (p : Layout L N) (A : Finset p.Blocks) (u : Story L N)
    (G : p.Blocks → Component u) : Prop where
  cap : ∀ i, i ∉ A → Captured p u i (G i)
  agree : ∀ i j, i ∉ A → Close p i j → G i = G j

theorem Consensus.coherent (h : Consensus p A u G) (hn : 4 ≤ p.t.count) :
    Consistent ho p A u G := by
  constructor
  · rintro r i j ⟨hi,x,hx,hs⟩ ⟨hj,y,hy,ht⟩
    by_cases he : Close p i j
    · exact h.agree i j hi he
    have hr := hs.trans ht.symm
    have hu := h.cap i hi x y hx hr (by rwa [hy])
    have hv := h.cap j hj y x hy hr.symm (by rw [hx]; exact fun hh => he hh.swap)
    exact hu.symm.trans ((same_record hr).trans hv)
  rintro r i ⟨hi,x,hx,hs⟩ hw
  obtain ⟨j,hj⟩ := escape hn i.1
  obtain ⟨y,hy⟩ := winding_meets ho (turns u) r hw (slot p.t.size (j,0))
  have he : ¬Close p i (loc p (slot p.t.size (j,0),y)) := by
    intro hb
    have hu : near i.1 (index p.t (slot p.t.size (j,0))) := hb.1
    rw [index_eq] at hu
    exact hj hu
  have hv := h.cap i hi x (slot p.t.size (j,0),y) hx (hs.trans hy.symm) he
  rw [← hs,parent_at,hv]

end XY.Square.Region
