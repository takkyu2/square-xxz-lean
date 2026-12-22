module

public import XXZ.CordCombine

/-!
# Reduction to the local deterministic insertion program
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

variable [NeZero B] [NeZero G] [NeZero D]

theorem deal (k : Bench M B G D) (hp : Sleet.Fits p M.n B)
    (h : program (k.frame hp) M G D) :
    Buoy.deal (k.frame hp) M (Crew.per B G) (Moor.room B G) := by
  intro S hs w I
  refine ⟨decode M I (k.frame hp) S w,?_⟩
  intro u T hu A ha
  have hx : Dawn.free p A := fun i hi j hj =>
    hs i (mem_filter.mp (ha hi)).1 j (mem_filter.mp (ha hj)).1
  obtain ⟨F,hF,hv⟩ := h u T I w A hx (fun j hj => (mem_filter.mp (ha hj)).2.2)
  obtain ⟨st,bu⟩ := combine hp ((by decide : 2 ≤ 64).trans k.size.wide) (NeZero.pos _) hs ha hF
  refine ⟨_,Crew.payment k hp bu ?_,fun v hf => st.undo hf k.amount hu (hv v hf)⟩
  rintro ⟨j,hj⟩
  exact (mem_filter.mp (ha hj)).2.1

def plans (B G : ℕ) [NeZero B] [NeZero G] :=
  ∀ {L N : ℕ} [NeZero N] {M : Board L N} {D : ℕ} [NeZero D]
    (k : Bench M B G D) {p : Layout L N} (hp : Sleet.Fits p M.n B)
    {j : ℕ} (_ : Reef.Tower j p M.p),
    program (k.frame hp) M G D

theorem recover (h : ∀ B : ℕ, ∀ [NeZero B], 64 ≤ B → ∃ G, ∃ _ : NeZero G, plans B G) :
    Moor.recover := by
  intro B _ hb
  obtain ⟨G,hG,hp⟩ := h B hb
  have ht : Buoy.terms B G (Crew.per B G) := by
    intro L N _ M D _ k p hf j t
    exact deal k hf (hp k hf t)
  exact ⟨G,hG,_,Buoy.shrink_pos (half_pos (Crew.per_pos B G)),
    Buoy.cash ht (Crew.per_pos ..) (Crew.per_le ..)⟩

end XY.Square.Cord
