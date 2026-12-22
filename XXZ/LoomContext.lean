module

public import XXZ.LoomProj

/-!
# Two configurations at each horizontal boundary move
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

variable {A : Type} {l r : Wing ℤ} {b k} {f g : A → α}


abbrev Context (A : Type) (b : α → ℕ → ℤ) (k : ℕ) (l r : Wing ℤ) :=
  (A × A) × Port b k l × Port b k r

def centerH (f g : A → α) (s : Context A b k l r × Bool) :=
  rowH (spread s.1.2.1) (spread s.1.2.2)
    (if s.2 then f s.1.1.1 else g s.1.1.1)
    (if s.2 then g s.1.1.2 else f s.1.1.2)

def hop (k : ℕ) := mark k (right (3:Fin 7).castSucc)

structure Lower (b : α → ℕ → ℤ) (k : ℕ) (f g : A → α) : Prop where
  first : Function.Injective f
  last : Function.Injective g
  one : ∀ i, b (f i) k = 1
  shift : ∀ i, HShift b k (f i) (g i)

variable (h : Lower b k f g)

omit [Fintype α] in
theorem Lower.zero (h : Lower b k f g) (i : A) : b (g i) k = 0 := by
  simp [h.shift i k,h.one]

omit [Fintype α] in
theorem Lower.center_inj (h : Lower b k f g) :
    Function.Injective (centerH (b:=b) (k:=k) (l:=l) (r:=r) f g) := by
  rintro ⟨⟨⟨i,j⟩,a,c⟩,s⟩ ⟨⟨⟨m,n⟩,d,e⟩,t⟩ he
  obtain ⟨⟨hu,hv⟩,ha,hc⟩ := rowH_inj he
  have ht : s = t := by
    have hw := congrArg (fun x => b x k) hu
    cases s <;> cases t <;> simp [h.one,h.zero] at hw ⊢
  subst t
  dsimp only at ha hc
  rw [spread_inj ha,spread_inj hc]
  cases s <;> simp [h.first.eq_iff,h.last.eq_iff] at hu hv <;> rw [hu,hv]

omit [Fintype α] in
theorem Lower.source (h : Lower b k f g) (c : Context A b k l r) :
    rowAt b k (centerH f g (c,true)) = rowH l r 1 0 := by
  simp [centerH,readH,paint_spread,h.one,h.zero]

omit [Fintype α] in
theorem Lower.change (h : Lower b k f g) (c : Context A b k l r) :
    showRow b (centerH f g (c,false)) = showRow b (centerH f g (c,true)) + hop k := by
  funext i j
  fin_cases j <;> simp [showRow,centerH,rowH,hop,right,mark,ite_apply,XY.Square.Weld.dot,
    h.shift c.1.1 i,h.shift c.1.2 i,Fin.castSucc]
  split <;> omega

end XY.Square.Weld.Loom
