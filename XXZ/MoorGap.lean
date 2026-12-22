module

public import XXZ.MoorRare

/-!
# A clean pair of bands has at most one record
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero z] {h : p.t.width=z*H} {w k : Fin z} {f : Record L} {r : Fin N}

def active (p : Layout L N) (j : p.Blocks) (u : Story L N) (i : Fin N) :=
  ∃ m, u i = some m ∧ Region.Close p j (zone p i m.1.1)

theorem active.see (ha : active p j u i) (hi : i ∈ T) : seen (watch p j T) u i := by
  obtain ⟨m,hm,hx⟩ := ha
  exact ⟨m,hm,watch_mem.mpr ⟨hi,hx⟩⟩

theorem clear.free (hc : clear h j u) (hi : i ∈ ends h j ()) : ¬active p j u i :=
  fun ha => hc (.inl ⟨(),seen_one (ha.see hi)⟩)

theorem clear.unique (hc : clear h j u) (hi : i ∈ Gale.pair h j w)
    (hr : r ∈ Gale.pair h j w) (ha : active p j u i) (hb : active p j u r) : i=r :=
  seen_unique (lt_of_not_ge (fun h => hc (.inr ⟨w,h⟩))) (ha.see hi) (hb.see hr)

theorem clear.one (hc : clear h j u) (hi : i ∈ run h j w)
    (hr : r ∈ run h j w) (ha : active p j u i) (hb : active p j u r) : i=r :=
  hc.unique (mem_union_left _ hi) (mem_union_left _ hr) ha hb

end XY.Square.Moor
