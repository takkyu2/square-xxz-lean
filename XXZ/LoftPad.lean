module

public import XXZ.LoftGround

/-!
# One spatial step uses at most one padding row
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

theorem lift {x y : Site L} (ho : 2 ∣ L+3) (h : Spar.near x y) :
    ∃ a b : ℤ, |a| ≤ 1 ∧ |b| ≤ 1 ∧
      (Tide.slide x.1 a,Tide.slide x.2 b) = y := by
  obtain ⟨v,hv,hb⟩ := Spar.near.lift (z':=((0:Fin 1),y)) (z:=((0:Fin 1),x)) (by
    rcases h with he|⟨f,hx,hy⟩
    · exact .inl he.symm
    exact .inr ⟨f,hy,hx⟩) ho
  exact ⟨_,_,hb (some false),hb (some true),hv⟩

theorem pad (ho : 2 ∣ L+3) (hx : x ∈ grid o (k+1) n) (h : Spar.near x y) :
    y ∈ grid o k (n+1) := by
  obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := from_grid hx
  obtain ⟨a,b,ha,hb,rfl⟩ := lift ho h
  rw [abs_le] at ha hb
  have he : (Tide.slide (pt o i j).1 a,Tide.slide (pt o i j).2 b) =
      pt o (i+a).toNat (j+b).toNat := by
    simp only [pt,Int.toNat_of_nonneg (show 0 ≤ (i:ℤ)+a by omega),
      Int.toNat_of_nonneg (show 0 ≤ (j:ℤ)+b by omega)]
    exact Prod.ext (Tide.slide_add o.1 i a) (Tide.slide_add o.2 j b)
  rw [he]
  exact pt_mem _ (by omega) (by omega) (by omega) (by omega)

end XY.Square.Loft
