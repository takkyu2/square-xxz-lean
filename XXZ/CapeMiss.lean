module

public import XXZ.CapeTarget

/-!
# A missed loop either contributes zero or stays near the coarse interface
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

theorem void_flux (ho : 2 ∣ L+3) (h : Guard q A g u b)
    (ht : l ∉ target q A g u)
    (hn : ∀ z, loopAt u z = l → loc q z ∉ Reef.border q A g) (δ : ℝ) :
    Brook.flux ho u δ l (err q A g (b l)) = 0 := by
  have hw : winding ho (Region.turns u) l 0 = 0 := by
    by_contra hh
    obtain ⟨x,hx⟩ := winding_meets ho _ l hh 0
    exact ht (mem_filter.mpr ⟨mem_univ _,.inl ⟨x,hx⟩⟩)
  obtain ⟨z,hz⟩ : ∃ z, loopAt u z = l := Quotient.exists_rep l
  refine constant_zero (c:=err q A g (b l) z) hw (fun w he => ?_) δ
  refine Coil.travel ho (hz.trans he.symm) (P:=fun y =>
    err q A g (b l) y = err q A g (b l) z) rfl ?_
  intro y hy hs
  have hy' := hy.symm.trans hz
  exact (err_link h hy' ((Coil.loop_step ho u y).symm.trans hy') (hn y hy')
    (link q ho u y)).symm.trans hs

theorem stays (ht : l ∉ target q A g u) (hx : loopAt u z = l)
    (hb : loc q z ∈ Reef.border q A g) (hy : loopAt u z' = l) :
    loc q z' ∈ halo q (Reef.border q A g) 3 := by
  refine halo_single (x:=loc q z) ?_ hb
  by_contra he
  exact ht (mem_filter.mpr ⟨mem_univ _,.inr ⟨z,z',hx,hy,hb,he⟩⟩)

end XY.Square.Cape
