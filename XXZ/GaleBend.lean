module

public import XXZ.GaleCount

/-!
# Changes along a time column require an incident turn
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

def bend (p : Layout L N) (j : p.Blocks) (u : Story L N) (i : Fin N) :=
  ∃ m, u i = some m ∧ m.2 = true ∧ m ∈ incident p j

variable {j : p.Blocks} {T : Times N} {D : Mask L N} {x : Site L}

omit [NeZero N] in
theorem bend.seen (hb : bend p j u i) (hd : weak D) (hi : i ∈ T) :
    Gale.seen (watch p j T) (rub D u) i := by
  obtain ⟨m,hm,he,hx⟩ := hb
  have hn : (i,m) ∉ D := fun h => Bool.noConfusion (he.symm.trans (hd _ h))
  exact ⟨m,by simp [rub,hm,hn],watch_mem.mpr ⟨hi,hx⟩⟩

theorem steady (hx : x ∈ ground p j) (hn : ¬bend p j u i) :
    node u i x = node u (i+1) x := by
  apply (nodes u).mpr
  intro v hv
  have hh := hv i
  cases he : u i with
  | none => rw [he,Paired] at hh; rw [hh]
  | some m =>
    obtain ⟨e,b⟩ := m
    rw [he,Paired] at hh
    cases b
    · exact congrFun hh.2.2 x
    refine hh.2.2 x (fun hi => hn ⟨_,he,rfl,incident_mem.mpr ?_⟩)
    rcases hi with rfl|rfl
    · exact Or.inl hx
    exact Or.inr hx

end XY.Square.Gale
