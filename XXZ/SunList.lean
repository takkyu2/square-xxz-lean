module

public import XXZ.SunSeed

/-!
# Enumeration of the candidates using the turn record only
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

variable {j : p.Blocks} {M : ℕ}

omit [NeZero N] in
theorem count_turns (p : Layout L N) (j : p.Blocks) (u : Story L N) :
    count p j (Region.turns u) ≤ count p j u := by
  apply card_le_card
  intro i hi
  obtain ⟨hu,m,hm,hx⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hu,m,?_,hx⟩
  simp only [Region.turns,Function.comp_apply,Region.plain] at hm
  cases he : u i with
  | none => simp [he] at hm
  | some k =>
    by_cases hh : k.2=true
    · simpa [he,hh] using hm
    simp [he,hh] at hm

def point (p : Layout L N) (j : p.Blocks) (u : Story L N) (i : Fin M) : Mark L N :=
  if h : i.val < Fintype.card (probes p j u) then
    ((Fintype.equivFin (probes p j u)).symm ⟨i.val,h⟩).val else 0

theorem list_full {z : Mark L N} (hx : loc p z = j) (u : Story L N)
    (hm : (probes p j u).card ≤ M) :
    ∃ i : Fin M, atMark u (point p j u i) = atMark u z := by
  obtain ⟨y,hy,he⟩ := reaches hx u
  let k := Fintype.equivFin (probes p j u) ⟨y,hy⟩
  have hh := k.isLt
  have hl : k.val < M := hh.trans_le (by rwa [Fintype.card_coe])
  refine ⟨⟨k.val,hl⟩,?_⟩
  rw [point,dite_eq_left hh]
  change atMark u ((Fintype.equivFin (probes p j u)).symm k).val = _
  simpa [k] using he

end XY.Square.Sun
