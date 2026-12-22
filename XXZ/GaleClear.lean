module

public import XXZ.GaleAway

/-!
# What endpoint and adjacent-band tests guarantee for the turn record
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

variable {z d : ℕ} [NeZero z] {h : p.t.width=z*d} {j : p.Blocks} {D : Mask L N}

omit [NeZero N] in
theorem clear.edges (hc : clear h j (rub D u)) (hd : weak D) :
    flat p j u (run h j 0) ∧ flat p j u (run h j (last z)) := by
  have hh : flat p j u (ends h j ()) := by
    intro i hi he
    exact hc (Or.inl ⟨(),seen_one (he.seen hd hi)⟩)
  exact ⟨fun i hi => hh i (mem_union_left _ hi),fun i hi => hh i (mem_union_right _ hi)⟩

omit [NeZero N] in
theorem clear.two (hc : clear h j (rub D u)) (hd : weak D) (w : Fin z) :
    single p j u (pair h j w) := by
  intro i hi k hk hv hu
  have hh : Crown.hits (watch p j (pair h j w)) (rub D u) < 2 :=
    lt_of_not_ge fun hh => hc (Or.inr ⟨w,hh⟩)
  exact seen_unique hh (hv.seen hd hi) (hu.seen hd hk)

omit [NeZero N] in
theorem clear.one (hc : clear h j (rub D u)) (hd : weak D) (w : Fin z) :
    single p j u (run h j w) := fun _ hi _ hk =>
  hc.two hd w _ (mem_union_left _ hi) _ (mem_union_left _ hk)

omit [NeZero N] in
theorem clear.after (hc : clear h j (rub D u)) (hd : weak D) {w k : Fin z}
    (hk : k.val = w.val+1) (hn : ¬flat p j u (run h j w)) :
    flat p j u (run h j k) := by
  unfold flat at hn
  push Not at hn
  obtain ⟨i,hi,hb⟩ := hn
  intro a ha hh
  have hg : i=a := hc.two hd w i (mem_union_left _ hi) a
    (mem_union_right _ (by rwa [next_eq hk])) hb hh
  have hh' := run_unique hi (hg.symm ▸ ha)
  omega

end XY.Square.Gale
