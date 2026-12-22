module

public import XXZ.GaleBend

/-!
# An unchanged time column across a band with at most one incident turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {j : p.Blocks} {T : Times N}

def single (p : Layout L N) (j : p.Blocks) (u : Story L N) (T : Times N) :=
  ∀ i ∈ T, ∀ k ∈ T, bend p j u i → bend p j u k → i=k

def flat (p : Layout L N) (j : p.Blocks) (u : Story L N) (T : Times N) :=
  ∀ i ∈ T, ¬ bend p j u i

theorem away (hp : Sleet.Fits p n B) (hb : 2 ≤ B) (hs : single p j u T) :
    ∃ x ∈ ground p j, ∀ i ∈ T, node u i x = node u (i+1) x := by
  have hl : 2 < (ground p j).card := by rw [ground_card hp];nlinarith
  by_cases hh : flat p j u T
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (ground p j).card by omega)
    exact ⟨x,hx,fun i hi => steady hx (hh i hi)⟩
  unfold flat at hh
  push Not at hh
  obtain ⟨i,hi,hb'⟩ := hh
  obtain ⟨⟨e,b⟩,he,hb'',hmem⟩ := hb'
  have hu : ({e.1,tip e} : Finset (Site L)).card ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  obtain ⟨x,hx,hz⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt hl)
  refine ⟨x,hx,?_⟩
  intro k hk
  by_cases hf : bend p j u k
  · have h : i=k := hs _ hi _ hk ⟨_,he,hb'',hmem⟩ hf
    subst k
    refine (nodes u).mpr fun v hv => ?_
    have hm := hv i
    change b = true at hb''
    simp only [he,Paired,hb'',ite_true] at hm
    exact hm.2.2 x (by simpa only [mem_insert,mem_singleton,Walls.incident] using hz)
  exact steady hx hf

end XY.Square.Gale
