module

public import XXZ.SunProbes

/-!
# Every component represented in a cell has an inspected mark
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {j : p.Blocks} {x : Site L}

theorem seed (p : Layout L N) (j : p.Blocks) (u : Story L N) (hx : x ∈ ground p j)
    (k : Fin p.t.width) :
    ∃ y ∈ probes p j u, atMark u y = node u (tickAt p j k) x := by
  refine iterate (P:=fun k => ∃ y ∈ probes p j u, atMark u y = node u (tickAt p j k) x)
    ⟨(tickAt p j 0,x),mem_product.mpr ⟨mem_insert_self ..,hx⟩,rfl⟩ ?_ k
  intro i q he h
  rw [tick_succ j he]
  by_cases hh : Gale.bend p j u (tickAt p j i)
  · obtain ⟨m,hm,_,hi⟩ := hh
    have hz : tickAt p j i ∈ marks (window p j) u := by
      exact mem_filter.mpr ⟨mem_univ _,m,hm,watch_mem.mpr
        ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,hi⟩⟩
    exact ⟨(tickAt p j i+1,x),mem_product.mpr
      ⟨mem_insert_of_mem (mem_image.mpr ⟨_,hz,rfl⟩),hx⟩,rfl⟩
  obtain ⟨y,hy,he'⟩ := h
  exact ⟨y,hy,he'.trans (steady hx hh)⟩

theorem reaches {z : Mark L N} (hx : loc p z = j) (u : Story L N) :
    ∃ y ∈ probes p j u, atMark u y = atMark u z := by
  obtain ⟨hi,hx'⟩ := loc_eq.mp hx
  obtain ⟨k,hk⟩ := tick_iff.mp hi
  obtain ⟨y,hy,he⟩ := seed p j u hx' k
  rw [hk] at he
  exact ⟨y,hy,he⟩

end XY.Square.Sun
