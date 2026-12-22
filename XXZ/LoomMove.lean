module

public import XXZ.LoomSpan

/-!
# Injective moves specified by just the middle columns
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


variable {A : Type}

def threeRows (f : A → α) (s : A × α × α) : Rail α 2 := ![s.2.1, f s.1,s.2.2]

def fourRows (f g : A → α) (s : (A × A) × α × α) : Rail α 3 :=
  ![s.2.1,f s.1.1,g s.1.2,s.2.2]

omit [Fintype α] in
theorem three_inj {f : A → α} (hf : Function.Injective f) : Function.Injective (threeRows f) := by
  rintro ⟨i,u,v⟩ ⟨j,w,z⟩ he
  have h₁ : i = j := hf (congrFun he 1)
  have h₂ : u = w := congrFun he 0
  have h₃ : v = z := congrFun he 2
  rw [h₁,h₂,h₃]

omit [Fintype α] in
theorem four_inj {f g : A → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (fourRows f g) := by
  rintro ⟨⟨i,j⟩,u,v⟩ ⟨⟨l,m⟩,w,z⟩ he
  have h₁ : i = l := hf (congrFun he 1)
  have h₂ : j = m := hg (congrFun he 2)
  have h₃ : u = w := congrFun he 0
  have h₄ : v = z := congrFun he 3
  rw [h₁,h₂,h₃,h₄]

def VShift (b : α → ℕ → ℤ) (k : ℕ) (x y : α) :=
   ∀ i, b y i = b x i + ((if i = k then -1 else 0) + (if i = k+1 then 1 else 0))

def HShift (b : α → ℕ → ℤ) (k : ℕ) (x y : α) :=
   ∀ i, b y i = b x i + (if i = k then -1 else 0)

variable {b : α → ℕ → ℤ} {k : ℕ} {f g : A → α}

omit [Fintype α] in
theorem vertical_move (hm : ∀ i, VShift b k (f i) (g i)) (s : A × α × α) :
    showRow b (threeRows g s) = showRow b (threeRows f s) + Bundle.bulkV k := by
  funext i j
  fin_cases j <;> simp [showRow,threeRows,Bundle.bulkV,send,mark,ite_apply,XY.Square.Weld.dot,
    hm s.1 i,Fin.castSucc]

omit [Fintype α] in
theorem horizontal_move (hm : ∀ i, HShift b k (f i) (g i)) (s : (A × A) × α × α) :
    showRow b (fourRows g f s) = showRow b (fourRows f g s) + Bundle.bulkH k := by
  funext i j
  fin_cases j <;> simp [showRow,fourRows,Bundle.bulkH,right,mark,ite_apply,XY.Square.Weld.dot,
    hm s.1.1 i,hm s.1.2 i,Fin.castSucc]
  split <;> omega

end XY.Square.Weld.Loom
