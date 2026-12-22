module

public import XXZ.HelmBudget

/-!
# Local grid in the periodic lattice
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

def pt (o : Site L) (i j : ℕ) : Site L :=
  (Tide.slide o.1 i,Tide.slide o.2 j)

def grid (o : Site L) (a b : ℕ) :=
  ((Icc a b) ×ˢ (Icc a b)).image (fun ij => pt o ij.1 ij.2)

theorem pt_mem (o : Site L) (hi : k ≤ i) (hi' : i ≤ n) (hj : k ≤ j) (hj' : j ≤ n) :
    pt o i j ∈ grid o k n :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_Icc.mpr ⟨hi,hi'⟩,mem_Icc.mpr ⟨hj,hj'⟩⟩,rfl⟩

theorem from_grid (hx : x ∈ grid o k n) :
    ∃ i j, k ≤ i ∧ i ≤ n ∧ k ≤ j ∧ j ≤ n ∧ pt o i j = x := by
  obtain ⟨⟨i,j⟩,ha,he⟩ := mem_image.mp hx
  obtain ⟨hh,hv⟩ := mem_product.mp ha
  exact ⟨i,j,(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,(mem_Icc.mp hv).1,(mem_Icc.mp hv).2,he⟩

theorem inj (hn : n < L+3) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) (hl : l ≤ n)
    (he : pt o i j = pt o k l) : i=k ∧ j=l := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  exact ⟨Int.ofNat_inj.mp (Tide.slide_inj hx (by rw [abs_lt];omega)),
    Int.ofNat_inj.mp (Tide.slide_inj hy (by rw [abs_lt];omega))⟩

end XY.Square.Loft
