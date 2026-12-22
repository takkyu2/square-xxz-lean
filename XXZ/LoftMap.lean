module

public import XXZ.LoftVia

/-!
# Uniform routing budget for a padded square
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

theorem map (o : Site L) (hn : n < L+3) :
    Helm.Map (inner o n) (grid o 0 n) (6*n) where
  sub := by
    intro x hx
    obtain ⟨i,j,_,hi,_,hj,rfl⟩ := from_grid hx
    exact pt_mem _ (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
  path := fun _ hx _ hy => ((inner_way hx).rev.join (inner_way hy)).mono (by omega)
  route := fun _ hx _ hy _ ha _ hb => ((via hn hx hy ha).rev.join (via hn hx hy hb)).mono (by omega)
  spare := by
    intro a ha x y
    obtain ⟨i,j,hi,hi',hj,hj',rfl⟩ := from_grid ha
    have hi₁ : i+1 ≤ n := by omega
    have hi₂ : i-1 ≤ n := by omega
    have hj₁ : j+1 ≤ n := by omega
    have hi₀ : i ≤ n := by omega
    have hj₀ : j ≤ n := by omega
    rcases choice3 (pt_mem o (Nat.zero_le _) hi₁ (Nat.zero_le _) hj₀)
        (pt_mem o (Nat.zero_le _) hi₂ (Nat.zero_le _) hj₀)
        (pt_mem o (Nat.zero_le _) hi₀ (Nat.zero_le _) hj₁) x y
        (fun h => by have := (inj hn hi₁ hj₀ hi₂ hj₀ h).1; omega)
        (fun h => by have := (inj hn hi₁ hj₀ hi₀ hj₁ h).1; omega)
        (fun h => by have := (inj hn hi₂ hj₀ hi₀ hj₁ h).1; omega) with h|h|h
    · exact ⟨_,_,(east ..).symm,h⟩
    · have he := east o (i-1) j
      rw [Nat.sub_add_cancel hi] at he
      exact ⟨_,_,he,h⟩
    exact ⟨_,_,(north ..).symm,h⟩

end XY.Square.Loft
