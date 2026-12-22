module

public import XXZ.LoftMap

/-!
# Embedding the ground square with four extra rows on each side
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Loft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Helm

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {x y a b c d r s t : Site L} {e f g : Edge L}
  {σ τ η ξ : Config (Site L)} {X : Finset (Site L)}
  {w w' : List (Record L)} {Q : Config (Site L) → Prop}

variable {o : Site L} {i j k l m : ℕ}
open scoped Fin.CommRing

variable {b' : p.Blocks}
open Tide

def pinBefore (q : Facet.Partition N) (j : Fin q.count) := Tide.slide (slot q.size (j,0)) (-4)
def org (p : Layout L N) (b : p.Blocks) : Site L := (pinBefore p.x b.2.1,pinBefore p.y b.2.2)

def area (p : Layout L N) (b : p.Blocks) (B : ℕ) := grid (org p b) 0 (B+7)

theorem base_slot (q : Facet.Partition N) (j : Fin q.count) (i : Fin q.width) :
    Tide.slide (pinBefore q j) (↑(i.val+4 : ℕ)) = slot q.size (j,i) := by
  rw [pinBefore,slide_add,show (-4:ℤ)+(↑(i.val+4 : ℕ))=i.val by omega,slide_slot]

omit [NeZero N] in
theorem origin (hp : Sleet.Fits p n B) (hx : x ∈ ground p b') :
    x ∈ grid (org p b') 4 (B+3) := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
  have h₁ := hp.x
  have h₂ := hp.y
  have hv : land p b' (i,j) = pt (org p b') (i.val+4) (j.val+4) :=
    Prod.ext (base_slot p.x _ i).symm (base_slot p.y _ j).symm
  rw [hv]
  exact pt_mem _ (by omega) (by omega) (by omega) (by omega)

theorem widen (hx : x ∈ grid o k n) (hk : i ≤ k) (hn : n ≤ j) :
    x ∈ grid o i j := by
  obtain ⟨a,b,ha,ha',hb,hb',rfl⟩ := from_grid hx
  exact pt_mem _ (hk.trans ha) (ha'.trans hn) (hk.trans hb) (hb'.trans hn)

end XY.Square.Loft
