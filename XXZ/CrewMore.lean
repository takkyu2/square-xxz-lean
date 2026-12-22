module

public import XXZ.CrewBase

/-!
# Filling one further prescription
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

omit [NeZero N] in
theorem Fill.absent (h : Fill u J v) (ha : a ∉ J) (hf : fresh u (insert a J))
    (hh : apart (insert a J)) (hi : i ∈ a.2) : v i ≠ some a.1 := by
  intro he
  have hu : u i ≠ v i := fun ht => hf _ (mem_insert_self ..) _ hi (ht.trans he)
  obtain ⟨b,hb,hj,hv⟩ := h.only _ hu
  have hab := hh a (mem_insert_self ..) b (mem_insert_of_mem hb) i hi hj
    (Option.some.inj (he.symm.trans hv))
  exact ha (hab.symm ▸ hb)

omit [NeZero N] in
theorem Fill.more (h : Fill u J v) (ha : a ∉ J) (hf : fresh u (insert a J))
    (hh : apart (insert a J)) (hi : i ∈ a.2) (hv : v i = none) :
    Fill u (insert a J) (change v i (some a.1)) := by
  constructor
  · intro r m he
    have ht := h.keeps r m he
    have hn : r ≠ i := by rintro rfl; simp [hv] at ht
    rw [change_other hn,ht]
  · intro r hn
    by_cases hr : r=i
    · subst r
      exact ⟨_,mem_insert_self ..,hi,change_self ..⟩
    rw [change_other hr] at hn
    obtain ⟨b,hb,hj,he⟩ := h.only r hn
    exact ⟨_,mem_insert_of_mem hb,hj,by rw [change_other hr,he]⟩
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · refine ⟨i,⟨hi,change_self ..⟩,?_⟩
    rintro r ⟨hr,he⟩
    by_contra hn
    rw [change_other hn] at he
    exact h.absent ha hf hh hr he
  obtain ⟨r,⟨hr,he⟩,hu⟩ := h.once b hb
  refine ⟨r,⟨hr,by rw [change_other (show r ≠ i by rintro rfl; simp [hv] at he),he]⟩,?_⟩
  rintro k ⟨hk,hk'⟩
  by_cases hi' : k=i
  · subst k
    rw [change_self] at hk'
    have hab := hh a (mem_insert_self ..) b (mem_insert_of_mem hb) i hi hk (Option.some.inj hk')
    exact (ha (hab.symm ▸ hb)).elim
  rw [change_other hi'] at hk'
  exact hu k ⟨hk,hk'⟩

end XY.Square.Crew
