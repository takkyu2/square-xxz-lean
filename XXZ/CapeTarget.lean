module

public import XXZ.CapeGuard

/-!
# Two kinds of identifiable loops under local changes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cape

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Pier Walls Disk Bank Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {l : Brook.Loop u} {A : q.Blocks → Prop} {g : q.Blocks → Bool}
  {f : p.Blocks → Bool} {s : Tower k p q} {b : Brook.Loop u → Bool}

def target (q : Layout L N) (A : q.Blocks → Prop) (g : q.Blocks → Bool) (u : Story L N) :=
  univ.filter fun l : Brook.Loop u =>
    (∃ x : Site L, loopAt u (0,x) = l) ∨
    ∃ x y : Mark L N, loopAt u x = l ∧ loopAt u y = l ∧ loc q x ∈ Reef.border q A g ∧
      loc q y ∉ halo q {loc q x} 3

theorem retained {l' : Brook.Loop v} (h : l ∈ target q A g u)
    (hv : ∀ x, loopAt u x = l → ∃ y, loopAt v y = l' ∧ Region.Close q (loc q x) (loc q y))
    (ht : ∀ x, loopAt u (0,x) = l → loopAt v (0,x) = l') :
    (∃ x : Site L, loopAt v (0,x) = l') ∨ l' ∈ offers q A g v := by
  rcases (mem_filter.mp h).2 with ⟨x,hx⟩|⟨x,y,hx,hy,hb,he⟩
  · exact .inl ⟨x,ht _ hx⟩
  obtain ⟨x',hx',cx⟩ := hv x hx
  obtain ⟨y',hy',cy⟩ := hv y hy
  have ha : loc q x' ∈ Dike.around q (Reef.border q A g) :=
    (Dike.around_mem q _).mpr ⟨_,hb,cx.swap⟩
  refine .inr (mem_filter.mpr ⟨mem_univ _,x',y',hx',hy',ha,fun hc => he ?_⟩)
  exact halo_le (halo_le (halo_le (j:=0) (mem_singleton_self _) cx) hc) cy.swap

end XY.Square.Cape
