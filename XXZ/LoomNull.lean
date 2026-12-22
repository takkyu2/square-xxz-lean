module

public import XXZ.LoomPad

/-!
# Row weights are unchanged after adjoining zero matrix blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Bundle

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable {β : Type} [Fintype β] {n : ℕ}


def embedRows (β : Type) (s : Rail α n) : Rail (α ⊕ β) n := Sum.inl ∘ s

omit [Fintype α] [Fintype β] in
theorem embed_injective : Function.Injective (embedRows (α:=α) (n:=n) β) := by
  intro s t h; funext i; exact Sum.inl.inj (congrFun h i)

theorem extendForm (s t : Rail α n) :
    (p.extend β).localForm (embedRows β s) (embedRows β t) = p.localForm s t := rfl

theorem extendSupport (g : p.Ready) (s : Rail (α ⊕ β) n)
    (h : (p.extend β).localForm s s ≠ 0) : s ∈ Set.range (embedRows β) := by
  let q := p.extend β
  have hq : q.Ready := p.extendReady g
  have hx : (q.repaired hq).mix n (normal s) (normal s) ≠ 0 := by
    rw [q.normal_mix hq rfl rfl]
    exact h
  have he : ∀ i, ∃ x : α, Sum.inl x = s i := by
    intro i
    have hi : q.R (s i) ≠ 0 := (q.repaired hq).used hx i
    cases hu : s i with
    | inl a => exact ⟨a,rfl⟩
    | inr b => rw [hu] at hi; exact False.elim (hi rfl)
  choose t ht using he
  exact ⟨t,funext ht⟩

variable (b : α → ℕ → ℤ) (d : β → ℕ → ℤ)

theorem extendUpper (g : p.Ready) (k) (z : Rail ℤ n) :
    (p.extend β).upper (Sum.elim b d) k z = p.upper b k z := by
  rw [upper,upper,extendMass]
  congr 1
  symm
  apply Fintype.sum_of_injective _ (embed_injective (n:=n) (α:=α) (β:=β))
  · intro s hs
    have he := not_not.mp (mt (p.extendSupport g s) hs)
    rw [he,ite_self]
  intro i; rfl

theorem extendBond {r} {u : Tape (Bar (n+1))} (h : p.Bond b u r) :
    (p.extend β).Bond (Sum.elim b d) u r := by
  obtain ⟨z,h₁,h₂,hl,hs,he⟩ := h
  refine (p.extend β).of_pairs _ (z:=z)
    (a:=embedRows β ∘ Prod.fst) (d:=embedRows β ∘ Prod.snd)
    (embed_injective.injOn.comp h₁ (Set.mapsTo_univ _ _))
    (embed_injective.injOn.comp h₂ (Set.mapsTo_univ _ _)) ?_ hs he
  intro i hi
  exact ⟨congrArg Sum.inl (hl i hi).1,congrArg Sum.inl (hl i hi).2⟩

theorem extendCell (g : p.Ready) {r k} {u w : Tape (Bar (n+1))} {z}
    (h : p.Cell b k u w z r) : (p.extend β).Cell (Sum.elim b d) k u w z r := by
  obtain ⟨C,J,ic,ij,dj,a,v,s,q,D,E,t,σ,x,K,ha,hk,hd,he,hz,hq,ht,hσ,hK,hr⟩ := h
  refine ⟨C,J,ic,ij,dj,embedRows β ∘ a,v,embedRows β s,q,D,E,t,σ,x,K,
    embed_injective.comp ha,?_,⟨hd.source,hd.shape,hd.changeAt⟩,
    ⟨he.source,he.shape,he.changeAt⟩,hz,hq,ht,hσ,hK,?_⟩
  · intro c i j
    exact ⟨congrArg Sum.inl (hk c i j).1,congrArg Sum.inl (hk c i j).2⟩
  rw [p.extendUpper b d g,p.extendUpper b d g]
  exact hr

theorem extendAcross (g : p.Ready) {r k} (h : p.Across b k r) :
    (p.extend β).Across (Sum.elim b d) k r := by
  obtain ⟨Z,A,hz,he⟩ := h
  exact ⟨Z,A,fun z h => p.extendCell b d g (hz z h),he⟩

end XY.Square.Weld.Bundle
