module

public import XXZ.LoftPad

/-!
# Every record meeting the padding is in the adjacent cells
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

theorem near_pin (q : Facet.Partition N) (j : Fin q.count) (hq : q.width=B)
    (hb : 64 ≤ B) (hi : i ≤ B+7) {a : ℤ} (ha : |a| ≤ 1) :
    Region.near j (index q (Tide.slide (Tide.slide (pinBefore q j) i) a)) := by
  rw [abs_le] at ha
  let l : Fin q.width := ⟨8,by omega⟩
  have hh := Tide.near_shift q (x:=slot q.size (j,l)) (a:=(i:ℤ)+a-12)
    (y:=Tide.slide (Tide.slide (pinBefore q j) i) a) (by
      rw [← Tide.slide_slot q j l,pinBefore,Tide.slide_add,Tide.slide_add,Tide.slide_add]
      congr 1; change (8:ℤ)+_=_;omega) (by rw [abs_le];omega)
  rwa [index_eq] at hh

theorem near_cell (hp : Sleet.Fits p n B) (hb : 64 ≤ B) (ho : 2 ∣ L+3)
    (hx : x ∈ area p b' B) (hy : Spar.near x y) {r : Fin N} (hr : index p.t r = b'.1) :
    Region.Close p b' (zone p r y) := by
  obtain ⟨i,j,_,hi,_,hj,rfl⟩ := from_grid hx
  obtain ⟨a,b,ha,hb',rfl⟩ := lift ho hy
  exact ⟨.inl hr.symm,near_pin p.x b'.2.1 hp.x hb hi ha,near_pin p.y b'.2.2 hp.y hb hj hb'⟩

end XY.Square.Loft
