module

public import XXZ.LoomNull
public import XXZ.LoomWitness

/-!
# The five visible low patterns and the five independent high parts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I]
variable (p : XY.Square.Weld.Bundle α I)

open XY.Square.Weld.Frame
variable (b : α → ℕ → ℤ) (k : ℕ)


abbrev Small := Fin 8
abbrev High := Fin 13
abbrev Tail := Small × Small
abbrev Branch := Small × Tail
abbrev Visible := Small × Tail × Tail

variable {β : Type} [Fintype β] (f : Small → High → α ⊕ β)

abbrev Hidden (b : α → ℕ → ℤ) (k : ℕ) (u : ℤ) :=
  Letter b k u × High × High

abbrev Surround (b : α → ℕ → ℤ) (k : ℕ) (l r : Wing ℤ) :=
  High × Hidden b k l.1 × Hidden b k r.1

variable {b k} {u : ℤ} {l r : Wing ℤ}

def traceSide (x : Tail) (c : Hidden b k u) : Wing (α ⊕ β) :=
  (Sum.inl c.1.1, f x.1 c.2.1, f x.2 c.2.2)

def seen (x : Visible) (c : Surround b k l r) :=
  rowV (traceSide f x.2.1 c.2.1) (traceSide f x.2.2 c.2.2) (f x.1 c.1)

def Separated := ∀ a i b j, f a i = f b j → a = b ∧ i = j

omit [Fintype α] [Fintype β] in
theorem side_separated (hf : Separated f) {x y : Tail} {c e : Hidden b k u}
    (he : traceSide f x c = traceSide f y e) : x = y ∧ c = e := by
  simp only [traceSide,Prod.mk.injEq,Sum.inl.injEq] at he
  obtain ⟨h₁,h₂⟩ := hf _ _ _ _ he.2.1
  obtain ⟨h₃,h₄⟩ := hf _ _ _ _ he.2.2
  exact ⟨Prod.ext h₁ h₃,Prod.ext (Subtype.ext he.1) (Prod.ext h₂ h₄)⟩

omit [Fintype α] [Fintype β] in
theorem separated (hf : Separated f) {x y : Visible} {c e : Surround b k l r}
    (he : seen f x c = seen f y e) : x = y ∧ c = e := by
  obtain ⟨h₁,h₂,h₃⟩ := rowV_inj he
  obtain ⟨ha,hb⟩ := hf _ _ _ _ h₁
  obtain ⟨hx,hc⟩ := side_separated f hf h₂
  obtain ⟨hy,hd⟩ := side_separated f hf h₃
  exact ⟨Prod.ext ha (Prod.ext hx hy),Prod.ext hb (Prod.ext hc hd)⟩

variable {J : Type} (a : J → Visible)

def windowV (s : Surround b k l r × J) := seen f (a s.2) s.1

omit [Fintype α] [Fintype β] in
theorem window_keeps : Keeps (windowV (b:=b) (k:=k) (l:=l) (r:=r) f a) := by
  intro c i j
  exact ⟨rfl,rfl⟩

omit [Fintype α] [Fintype β] in
theorem window_inj (hf : Separated f) (ha : Function.Injective a) :
    Function.Injective (windowV (b:=b) (k:=k) (l:=l) (r:=r) f a) := by
  rintro ⟨c,i⟩ ⟨e,j⟩ h
  obtain ⟨h₁,h₂⟩ := separated f hf (b:=b) (k:=k) (l:=l) (r:=r)
    (x:=a i) (y:=a j) (c:=c) (e:=e) h
  exact Prod.ext h₂ (ha h₁)

end XY.Square.Weld.Loom
