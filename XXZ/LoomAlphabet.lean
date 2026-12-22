module

public import XXZ.LoomSwap

/-!
# Matrix entries on the extended alphabet of four plus five bits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

abbrev Wide := Site ⊕ Fin 512
abbrev Chart := Small → High → Wide

def hiddenBit (x : Fin 512) (k : ℕ) : ℤ :=
  if Nat.blt k 9 && x.val.testBit k then 1 else 0

def readAll : Wide → ℕ → ℤ := Sum.elim p.display hiddenBit

theorem extraBits (x : Fin 512) (i) : hiddenBit x i = 0 ∨ hiddenBit x i = 1 := by
  rw [hiddenBit]; split <;> simp

theorem extraCut (x : Fin 512) (i) (hi : 8 < i) : hiddenBit x i = 0 := by
  simp [hiddenBit,Nat.blt_eq,show ¬ i < 9 by omega]

variable (h : ∀ i : Site, p.Suitable i)

def large := (p.bundle h).extend (Fin 512)

def jumpAll : Wide → Wide → Rows
  | .inl x, .inl y => p.jump x y
  | _, _ => []

include h in
theorem sizeOver (x y : Wide) : sized (p.jumpAll x y) := by
  cases x <;> cases y
  · exact p.sized_jump h _ _
  all_goals simp [jumpAll,sized]

theorem over_eq (x y : Wide) : (p.large h).M x y = packReal 32 (link 19 (p.jumpAll x y)) := by
  cases x <;> cases y
  · rfl
  all_goals
    change (0 : RM 19) = packReal 32 (link 19 [])
    ext; simp [packReal,link,liftInt]

def walk (f g : ℕ → Wide) (E : ℕ → Rows) (n a : ℕ) (x y : Wide) :=
  finish (a+96) 19 (combine 19 n fun i =>
    sheet a (p.jumpAll x (f i)) (E i) (p.jumpAll (g i) y))

theorem walk_ok (f g : ℕ → Wide) (E : ℕ → Rows) (hb : budget a) (hn : n ≤ 89)
    (hs : ∀ i : Fin n, sized (E i)) (x y : Wide) :
    Packs (a+96) (d+64) (p.walk f g E n a x y)
      (∑ i : Fin n, (p.large h).M x (f i) * packReal d (asBlock a (E i)) *
        (p.large h).M (g i) y) := by
  have ht := assemble hb hn
    (fun i => sheet a (p.jumpAll x (f i)) (E i) (p.jumpAll (g i) y))
    (fun i => link 19 (p.jumpAll x (f i)) * asBlock a (E i) * link 19 (p.jumpAll (g i) y))
    (fun i => sheet_ok hb (p.sizeOver h x (f i)) (hs i) (p.sizeOver h (g i) y))
  refine ⟨ht.1,?_⟩
  simp only [p.over_eq h,packReal_mul,packReal_sum]
  rw [walk,ht.2,show 32 + d + 32 = d+64 by omega]

end Board

end XY.Square.Weld.Loom
