module

public import XXZ.SwapWire

/-!
# Chains of intersecting or adjacent connected sets
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ}

def Diameter {X : Type} (R : X → X → Prop) (n : ℕ) (P : X → Prop) :=
  ∀ x y, P x → P y → Chain R n x y

def Touch {X : Type} (R : X → X → Prop) (P Q : X → Prop) :=
  ∃ x y, P x ∧ Q y ∧ R x y

theorem through {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}
    {U : Y → X → Prop} {i j : Y} (h : Chain S n i j)
    (hs : ∀ a b, S a b → Diameter R m (U a) ∧ Touch R (U a) (U b))
    (hd : Diameter R m (U j)) :
    ∀ x y, U i x → U j y → Chain R (n*(m+1)+m) x y := by
  induction h with
  | stop i => exact fun x y hx hy => (hd x y hx hy).increase (by omega)
  | @put n i j k hij _ ih =>
    intro x y hx hy
    obtain ⟨ha,a,b,hi,hj,hr⟩ := hs i j hij
    apply ((ha x a hx hi).cat (.put hr (ih hd b y hj hy))).increase
    rw [Nat.succ_mul]
    omega

abbrev Point := ℕ × ℕ

def Grid (n : ℕ) (i : Point) := i.1 < n ∧ i.2 < n
def grid (n : ℕ) := range n ×ˢ range n

@[simp] theorem mem_grid {i : Point} : i ∈ grid n ↔ Grid n i := by simp [grid,Grid]

@[simp] theorem grid_card (n : ℕ) : (grid n).card = n*n := by simp [grid]

def Near (x y : Point) :=
  x.1 ≤ y.1+1 ∧ y.1 ≤ x.1+1 ∧ x.2 ≤ y.2+1 ∧ y.2 ≤ x.2+1

def Adj (n : ℕ) (x y : Point) :=
  (x.1 = y.1 ∧ (x.2 = y.2 ∨ x.2+n = y.2 ∨ y.2+n = x.2)) ∨
  (x.2 = y.2 ∧ (x.1 = y.1 ∨ x.1+n = y.1 ∨ y.1+n = x.1))

def Steps (P : Point → Prop) (x y : Point) := P x ∧ P y ∧ Adj 1 x y

theorem line {P : Point → Prop} (f : ℕ → Point) (hp : ∀ i < n, P (f i))
    (hf : ∀ i j, i ≤ j+1 → j ≤ i+1 → Adj 1 (f i) (f j))
    {u v : ℕ} (hu : u < n) (hv : v < n) : Chain (Steps P) n (f u) (f v) := by
  suffices ∀ k i, i < n → i ≤ v+k → v ≤ i+k → Chain (Steps P) k (f i) (f v) from
    this n u hu (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro i _ h g
    rw [show i=v by omega]
    exact .stop _
  | succ k ih =>
    intro i hi h g
    let j := if i < v then i+1 else i-1
    by_cases he : i = v
    · subst i
      exact .stop _
    have hj : j < n ∧ i ≤ j+1 ∧ j ≤ i+1 ∧ j ≤ v+k ∧ v ≤ j+k := by
      unfold j; split <;> omega
    exact .put ⟨hp _ hi,hp _ hj.1,hf i j hj.2.1 hj.2.2.1⟩
      (ih j hj.1 hj.2.2.2.1 hj.2.2.2.2)

end XY.Square.Tile
