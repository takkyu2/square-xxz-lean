module

public import XXZ.LoftWall

/-!
# Avoiding two holes by a choice of three rays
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

theorem choice3 (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (x y : Site L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a ∈ without X x y ∨ b ∈ without X x y ∨ c ∈ without X x y := by
  simp only [without,mem_filter,ha,hb,hc,true_and]
  by_contra! h
  by_cases hx : x = a
  · subst x; exact hbc ((h.2.1 hab).symm.trans (h.2.2 hac))
  have hy := h.1 hx
  subst y
  by_cases hx' : x = b
  · subst x;exact hac (h.2.2 hbc)
  exact hab (h.2.1 hx')

theorem ray (hn : n < L+3) (hi : i ≤ n) (hj : j ≤ n) (ha : pt o i j ∈ rim o n x y) :
    (∀ k, 0 ≤ k → k ≤ i → pt o k j ∈ rim o n x y) ∨
    (∀ l, i ≤ l → l ≤ n → pt o l j ∈ rim o n x y) ∨
    (∀ m, 0 ≤ m → m ≤ j → pt o i m ∈ rim o n x y) := by
  by_contra! h
  obtain ⟨⟨k,hk,hk',ha'⟩,⟨l,hl,hl',hb'⟩,m,hm,hm',hc'⟩ := h
  have hk₁ : k ≠ i := by rintro rfl;contradiction
  have hl₁ : i ≠ l := by rintro rfl;contradiction
  have hki := hk'.trans hi
  exact (choice3 (pt_mem o hk hki (Nat.zero_le _) hj)
    (pt_mem o (Nat.zero_le _) hl' (Nat.zero_le _) hj)
    (pt_mem o (Nat.zero_le _) hi hm (hm'.trans hj)) x y
    (fun h => by have := (inj hn hki hj hl' hj h).1;omega)
    (fun h => hk₁ (inj hn hki hj hi (hm'.trans hj) h).1)
    (fun h => hl₁ (inj hn hi (hm'.trans hj) hl' hj h.symm).1)).elim ha' (fun h => h.elim hb' hc')

end XY.Square.Loft
